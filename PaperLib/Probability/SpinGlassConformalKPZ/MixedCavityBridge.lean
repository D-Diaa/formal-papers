module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedRuelleEval

import PaperLib.Probability.SpinGlassConformalKPZ.OverlapCloning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mixed $p$-Spin Cavity Polynomial Bridge and Ruelle–CRP Lower Bound

Combines `MixedDyadicBridge` and `MixedRuelleEval` to prove the finite-truncation mixed $p$-spin
Ruelle–CRP Parisi lower bound `parisiVariationalInf_le_integral_mixedCavityPolyMap_add`,
showing that `parisiVariationalInf (pSpinTruncWeights M β) h` is bounded above by the integral of
`mixedCavityPolyMap M β h L Pz Py` against any exchangeable unit-diagonal PSD Ghirlanda–Guerra
overlap law `μ` plus Weierstrass and Gaussian-tail truncation errors.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal Matrix Polynomial

namespace ProbabilityTheory

section MixedCavityLowerBridge

/-- **Mixed-$p$-spin Ruelle–CRP Parisi lower bound**: for any finite truncation `M`, any
exchangeable unit-diagonal PSD Ghirlanda–Guerra overlap law `μ`, `parisiVariationalInf
(pSpinTruncWeights M β) h` is bounded above by `∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂μ` plus
the Weierstrass and Gaussian-tail truncation error. -/
theorem parisiVariationalInf_le_integral_mixedCavityPolyMap_add (M : ℕ) (β : ℕ → ℝ) (h : ℝ)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy)
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    let vZ := pSpinCovDeriv (pSpinTruncWeights M β) 1
    let vY := pSpinCovTheta (pSpinTruncWeights M β) 1
    parisiVariationalInf (pSpinTruncWeights M β) h ≤
      (∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂(μ : Measure OverlapArray)) +
        (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
          8 * Real.exp (-L / 2 + 9 / 2 * vY)) := by
  classical
  dsimp only
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let βM := pSpinTruncWeights M β
  let hβM : IsAdmissiblePSpinWeights βM := isAdmissiblePSpinWeights_pSpinTruncWeights_self M β
  let vZ := pSpinCovDeriv βM 1
  let vY := pSpinCovTheta βM 1
  have hvZ0 : 0 ≤ vZ := by
    dsimp only [vZ]; rw [pSpinCovDeriv_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hvY0 : 0 ≤ vY := by
    dsimp only [vY]; rw [pSpinCovTheta_trunc_eq_sum]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * vZ) +
    8 * Real.exp (-L / 2 + 9 / 2 * vY)
  let D := max Pz.natDegree Py.natDegree
  let Ccoeff : ℝ := 1 + ∑ r ∈ Finset.Ico 1 (D + 1), (|Pz.coeff r| + |Py.coeff r|)
  have hC : 1 ≤ Ccoeff :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
  let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
  let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
  have hfz : Continuous fz := by fun_prop
  have hfy : Continuous fy := by fun_prop
  have hfz_bdd : ∀ z, |fz z| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm' := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm'.1])]
    exact hm'.2
  have hfy_bdd : ∀ y, |fy y| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  have hη' : 0 < η / (4 * Ccoeff) := by positivity
  let s := Finset.Ico 1 (D + 1)
  have hz_all : ∀ r ∈ s, ∃ δr > 0,
      ∀ A B : Matrix (Fin r) (Fin r) ℝ,
        A.PosSemidef → (∀ i j, |A i j| ≤ vZ + 1) →
        B.PosSemidef → (∀ i j, |B i j| ≤ vZ + 1) →
        (∀ i j, |A i j - B i j| < δr) →
        |gaussProdExpect fz r A - gaussProdExpect fz r B| < η / (4 * Ccoeff) :=
    fun r _ ↦ exists_delta_gaussProdExpect hfz (by positivity) hfz_bdd r (vZ + 1) hη'
  have hy_all : ∀ r ∈ s, ∃ δr > 0,
      ∀ A B : Matrix (Fin r) (Fin r) ℝ,
        A.PosSemidef → (∀ i j, |A i j| ≤ vY + 1) →
        B.PosSemidef → (∀ i j, |B i j| ≤ vY + 1) →
        (∀ i j, |A i j - B i j| < δr) →
        |gaussProdExpect fy r A - gaussProdExpect fy r B| < η / (4 * Ccoeff) :=
    fun r _ ↦ exists_delta_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r (vY + 1) hη'
  choose δz hδz_pos hδz using hz_all
  choose δy hδy_pos hδy using hy_all
  let δ : ℝ := if hs_ne : s.attach.Nonempty then
    min (s.attach.inf' hs_ne fun r ↦ δz r.1 r.2) (s.attach.inf' hs_ne fun r ↦ δy r.1 r.2)
  else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hs_ne
    · exact lt_min ((Finset.lt_inf'_iff _).mpr fun r _ ↦ hδz_pos r.1 r.2)
        ((Finset.lt_inf'_iff _).mpr fun r _ ↦ hδy_pos r.1 r.2)
    · exact zero_lt_one
  have hδ_le_z (r : ℕ) (hr : r ∈ s) : δ ≤ δz r hr := by
    dsimp only [δ]
    have hs_ne : s.attach.Nonempty := ⟨⟨r, hr⟩, Finset.mem_attach s ⟨r, hr⟩⟩
    simp only [hs_ne, ↓reduceDIte]
    exact (min_le_left _ _).trans
      (Finset.inf'_le (fun u : s ↦ δz u.1 u.2) (Finset.mem_attach s ⟨r, hr⟩))
  have hδ_le_y (r : ℕ) (hr : r ∈ s) : δ ≤ δy r hr := by
    dsimp only [δ]
    have hs_ne : s.attach.Nonempty := ⟨⟨r, hr⟩, Finset.mem_attach s ⟨r, hr⟩⟩
    simp only [hs_ne, ↓reduceDIte]
    exact (min_le_right _ _).trans
      (Finset.inf'_le (fun u : s ↦ δy u.1 u.2) (Finset.mem_attach s ⟨r, hr⟩))
  let L_lip : ℝ := pSpinCovSecondDeriv βM 1
  have hL_lip_nn : 0 ≤ L_lip := pSpinCovSecondDeriv_nonneg zero_le_one
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((L_lip + 1) / δ)
  let n : ℕ := max k₀ 1
  have hn : max k₀ 1 < 2 ^ n := Nat.lt_two_pow_self
  let k : ℕ := 2 ^ n
  have hk : 1 ≤ k := Nat.one_le_pow n 2 two_pos
  have hk_lt : (L_lip + 1) / (k : ℝ) < δ := by
    have hk_gt : (L_lip + 1) / δ < (k : ℝ) :=
      hk₀.trans (by exact_mod_cast (le_max_left k₀ 1).trans_lt hn)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hk)).mpr
      ((div_lt_iff₀ hδ_pos).mp hk_gt |>.trans_eq (mul_comm _ _))
  let q := unifGrid k
  have hq : Monotone q := monotone_unifGrid k
  have hq0 : q 0 = 0 := unifGrid_zero k
  have hq1 : q (Fin.last k) = 1 := unifGrid_last hk
  have hq_mem (t : Fin (k + 1)) : q t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq0 ▸ hq (Fin.zero_le t), hq1 ▸ hq (Fin.le_last t)⟩
  let quantPoly (Q : OverlapArray) : ℝ :=
    (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
      gaussProdExpect fz r
        (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) -
    (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      gaussProdExpect fy r
        (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  have hae_unit : ∀ᵐ Q ∂μ0, Q ∈ unitPsdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_unitPsdOverlapCone.measurableSet).mpr hunit
  have hae_ultra : ∀ᵐ Q ∂μ0, Q ∈ ultrametricCone :=
    (mem_ae_iff_prob_eq_one isClosed_ultrametricCone.measurableSet).mpr
      ((ultrametricSet012_measure_eq_one_iff_ultrametricCone
          (isReplicaOverlapLaw_iff.mp hrep).1 (isReplicaOverlapLaw_iff.mp hrep).2).mp
        (hasUltrametricSupport_iff.mp (hasUltrametricSupport_of_replica_gg μ hrep hgg)))
  have hae_nonneg : ∀ᵐ Q ∂μ0, ∀ u v : ℕ, 0 ≤ overlapCoord u v Q :=
    ae_nonneg_overlapCoord_all hrep hunit hgg
  have hae_quant_close : ∀ᵐ Q ∂μ0, |mixedCavityPolyMap M β h L Pz Py Q -
      quantPoly Q| ≤ η / 2 := by
    filter_upwards [hae_unit, hae_ultra, hae_nonneg] with Q hQu hQU hQnn
    have hQpsd : Q ∈ psdOverlapCone := (mem_unitPsdOverlapCone_iff.mp hQu).1
    have hQ_raw := mixedCavityPolyMap_eq_raw M β h hL Pz Py hQpsd
    rw [hQ_raw, mixedCavityPolyRaw_def]
    have hdiff_tri :
        |((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            gaussProdExpect fz r (mixedCovDerivMat M β (principalMat r Q))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            gaussProdExpect fy r (mixedCovThetaMat M β (principalMat r Q)))) -
          quantPoly Q| ≤
        |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          (gaussProdExpect fz r (mixedCovDerivMat M β (principalMat r Q)) -
            gaussProdExpect fz r
              (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| +
        |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          (gaussProdExpect fy r (mixedCovThetaMat M β (principalMat r Q)) -
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| := by
      dsimp only [quantPoly]
      have h0 : ∀ a b c d e f : ℝ, ((a + b) - (c + d)) - ((a + e) - (c + f)) =
          (b - e) - (d - f) := fun _ _ _ _ _ _ ↦ by ring
      rw [h0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
        exact le_of_eq (congrArg abs (Finset.sum_congr rfl fun _ _ ↦ by ring))
    have hQ_ultra (r : ℕ) :
        IsUltrametricOn (Finset.univ : Finset (Fin r))
          (fun i j : Fin r ↦ arrayDepth k Q i j) := by
      have hsymm : ∀ u v, Q (u, v) = Q (v, u) := (mem_psdOverlapCone_iff.mp hQpsd).1
      have hdiag := (mem_unitPsdOverlapCone_iff.mp hQu).2
      refine ⟨fun i _ j _ ↦ ?_, fun i _ ↦ ?_, fun i _ w _ j _ ↦ ?_⟩
      · change quantDepth k (overlapCoord i j Q) = quantDepth k (overlapCoord j i Q)
        rw [overlapCoord_apply, overlapCoord_apply, hsymm i j]
      · change quantDepth k (overlapCoord i i Q) = Fin.last k
        rw [hdiag i]
        exact quantDepth_one hk
      · have hq_ineq : min (overlapCoord i w Q) (overlapCoord w j Q) ≤ overlapCoord i j Q := by
          by_cases hiw : (i : ℕ) = (w : ℕ)
          · rw [hiw, hdiag w]; exact min_le_right _ _
          · by_cases hwj : (w : ℕ) = (j : ℕ)
            · rw [hwj, hdiag j]; exact min_le_left _ _
            · by_cases hij : (i : ℕ) = (j : ℕ)
              · rw [hij, hdiag j, overlapCoord_apply]
                exact (min_le_left _ _).trans (Q (j, w)).2.2
              · have hm := (mem_ultrametricCone_iff.mp hQU).2 i j w hij hiw (Ne.symm hwj)
                rw [hsymm j w] at hm
                simp only [overlapCoord_apply]
                exact (min_le_iff.mp hm).elim
                  (fun h1 ↦ min_le_of_left_le (Subtype.coe_le_coe.mpr h1))
                  (fun h1 ↦ min_le_of_right_le (Subtype.coe_le_coe.mpr h1))
        calc min (arrayDepth k Q i w) (arrayDepth k Q w j)
            = quantDepth k (min (overlapCoord i w Q) (overlapCoord w j Q)) :=
              ((quantDepth_mono k).map_min).symm
          _ ≤ quantDepth k (overlapCoord i j Q) := quantDepth_mono k hq_ineq
    have hz_term (r : ℕ) (hr : r ∈ Finset.Ico 1 (Pz.natDegree + 1)) :
        |Pz.coeff r * (gaussProdExpect fz r (mixedCovDerivMat M β (principalMat r Q)) -
          gaussProdExpect fz r
            (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          |Pz.coeff r| * (η / (4 * Ccoeff)) := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_left _ _))⟩
      have hA_psd := posSemidef_mixedCovDerivMat M β (posSemidef_principalMat (r := r) hQpsd)
      have hB_psd := posSemidef_mixedCovDerivMat M β
        (posSemidef_ultrametric_matrix (hQ_ultra r) hq (by rw [hq0]))
      have hA_bnd (i j : Fin r) :
          |(mixedCovDerivMat M β (principalMat r Q)) i j| ≤ vZ + 1 := by
        rw [mixedCovDerivMat_apply]
        exact (abs_pSpinCovDeriv_trunc_le M β (abs_principalMat_le r Q i j)).trans (by linarith)
      have hB_bnd (i j : Fin r) :
          |(mixedCovDerivMat M β (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| ≤
            vZ + 1 := by
        rw [mixedCovDerivMat_apply, Matrix.of_apply]
        have hqm : |q (arrayDepth k Q i j)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hq_mem (arrayDepth k Q i j)).1],
            (hq_mem (arrayDepth k Q i j)).2⟩
        exact (abs_pSpinCovDeriv_trunc_le M β hqm).trans (by linarith)
      have hAB (i j : Fin r) :
          |(mixedCovDerivMat M β (principalMat r Q)) i j -
            (mixedCovDerivMat M β (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| <
            δz r hrs := by
        rw [mixedCovDerivMat_apply, mixedCovDerivMat_apply, Matrix.of_apply, principalMat_apply]
        have hqm : |q (arrayDepth k Q i j)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hq_mem (arrayDepth k Q i j)).1],
            (hq_mem (arrayDepth k Q i j)).2⟩
        have hlip := abs_pSpinCovDeriv_trunc_sub_le M β
          (abs_principalMat_le r Q i j) hqm
        have hqdiff := abs_sub_unifGrid_quantDepth_le hk (hQnn i j)
          (abs_le.mp (abs_principalMat_le r Q i j)).2
        calc |pSpinCovDeriv βM (overlapCoord i j Q) - pSpinCovDeriv βM (q (arrayDepth k Q i j))|
            ≤ L_lip * |overlapCoord i j Q - q (arrayDepth k Q i j)| := hlip
          _ ≤ L_lip * (1 / k) := mul_le_mul_of_nonneg_left hqdiff hL_lip_nn
          _ ≤ (L_lip + 1) / k := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
          _ < δ := hk_lt
          _ ≤ δz r hrs := hδ_le_z r hrs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hδz r hrs _ _ hA_psd hA_bnd hB_psd hB_bnd hAB).le (abs_nonneg _)
    have hy_term (r : ℕ) (hr : r ∈ Finset.Ico 1 (Py.natDegree + 1)) :
        |Py.coeff r * (gaussProdExpect fy r (mixedCovThetaMat M β (principalMat r Q)) -
          gaussProdExpect fy r
            (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          |Py.coeff r| * (η / (4 * Ccoeff)) := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_right _ _))⟩
      have hA_psd := posSemidef_mixedCovThetaMat M β (posSemidef_principalMat (r := r) hQpsd)
      have hB_psd := posSemidef_mixedCovThetaMat M β
        (posSemidef_ultrametric_matrix (hQ_ultra r) hq (by rw [hq0]))
      have hA_bnd (i j : Fin r) :
          |(mixedCovThetaMat M β (principalMat r Q)) i j| ≤ vY + 1 := by
        rw [mixedCovThetaMat_apply]
        exact (abs_pSpinCovTheta_trunc_le M β (abs_principalMat_le r Q i j)).trans (by linarith)
      have hB_bnd (i j : Fin r) :
          |(mixedCovThetaMat M β (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| ≤
            vY + 1 := by
        rw [mixedCovThetaMat_apply, Matrix.of_apply]
        have hqm : |q (arrayDepth k Q i j)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hq_mem (arrayDepth k Q i j)).1],
            (hq_mem (arrayDepth k Q i j)).2⟩
        exact (abs_pSpinCovTheta_trunc_le M β hqm).trans (by linarith)
      have hAB (i j : Fin r) :
          |(mixedCovThetaMat M β (principalMat r Q)) i j -
            (mixedCovThetaMat M β (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| <
            δy r hrs := by
        rw [mixedCovThetaMat_apply, mixedCovThetaMat_apply, Matrix.of_apply, principalMat_apply]
        have hqm : |q (arrayDepth k Q i j)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hq_mem (arrayDepth k Q i j)).1],
            (hq_mem (arrayDepth k Q i j)).2⟩
        have hlip := abs_pSpinCovTheta_trunc_sub_le' M β
          (abs_principalMat_le r Q i j) hqm
        have hqdiff := abs_sub_unifGrid_quantDepth_le hk (hQnn i j)
          (abs_le.mp (abs_principalMat_le r Q i j)).2
        calc |pSpinCovTheta βM (overlapCoord i j Q) - pSpinCovTheta βM (q (arrayDepth k Q i j))|
            ≤ L_lip * |overlapCoord i j Q - q (arrayDepth k Q i j)| := hlip
          _ ≤ L_lip * (1 / k) := mul_le_mul_of_nonneg_left hqdiff hL_lip_nn
          _ ≤ (L_lip + 1) / k := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
          _ < δ := hk_lt
          _ ≤ δy r hrs := hδ_le_y r hrs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hδy r hrs _ _ hA_psd hA_bnd hB_psd hB_bnd hAB).le (abs_nonneg _)
    have hz_sum :
        |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          (gaussProdExpect fz r (mixedCovDerivMat M β (principalMat r Q)) -
            gaussProdExpect fz r
              (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          η / 4 := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            |Pz.coeff r * (gaussProdExpect fz r (mixedCovDerivMat M β (principalMat r Q)) -
              gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), |Pz.coeff r| * (η / (4 * Ccoeff)) :=
            Finset.sum_le_sum hz_term
        _ = (∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), |Pz.coeff r|) * (η / (4 * Ccoeff)) := by
            rw [← Finset.sum_mul]
        _ ≤ Ccoeff * (η / (4 * Ccoeff)) := by
            refine mul_le_mul_of_nonneg_right ?_ hη'.le
            calc ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), |Pz.coeff r|
                ≤ ∑ r ∈ s, |Pz.coeff r| := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (le_max_left _ _)))
                    fun _ _ _ ↦ abs_nonneg _
              _ ≤ ∑ r ∈ s, (|Pz.coeff r| + |Py.coeff r|) :=
                  Finset.sum_le_sum fun r _ ↦ le_add_of_nonneg_right (abs_nonneg _)
              _ ≤ Ccoeff := by linarith
        _ = η / 4 := by field_simp [show Ccoeff ≠ 0 by linarith]
    have hy_sum :
        |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          (gaussProdExpect fy r (mixedCovThetaMat M β (principalMat r Q)) -
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          η / 4 := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            |Py.coeff r * (gaussProdExpect fy r (mixedCovThetaMat M β (principalMat r Q)) -
              gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), |Py.coeff r| * (η / (4 * Ccoeff)) :=
            Finset.sum_le_sum hy_term
        _ = (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), |Py.coeff r|) * (η / (4 * Ccoeff)) := by
            rw [← Finset.sum_mul]
        _ ≤ Ccoeff * (η / (4 * Ccoeff)) := by
            refine mul_le_mul_of_nonneg_right ?_ hη'.le
            calc ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), |Py.coeff r|
                ≤ ∑ r ∈ s, |Py.coeff r| := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (le_max_right _ _)))
                    fun _ _ _ ↦ abs_nonneg _
              _ ≤ ∑ r ∈ s, (|Pz.coeff r| + |Py.coeff r|) :=
                  Finset.sum_le_sum fun r _ ↦ le_add_of_nonneg_left (abs_nonneg _)
              _ ≤ Ccoeff := by linarith
        _ = η / 4 := by field_simp [show Ccoeff ≠ 0 by linarith]
    exact hdiff_tri.trans (by linarith)
  let m₀ : Fin k → ℝ := arrayCrpWeights k μ
  have hm₀ : ∀ r, 0 ≤ m₀ r ∧ m₀ r ≤ 1 := arrayCrpWeights_mem_Icc k μ
  have hm₀_mono : Monotone m₀ := monotone_arrayCrpWeights k μ
  let quantPolyCRP (m' : Fin k → ℝ) : ℝ :=
    (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        crpProb k m' Finset.univ d *
        gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
    (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        crpProb k m' Finset.univ d *
        gaussProdExpect fy r
          (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))
  have hquant_int_eq : ∫ Q, quantPoly Q ∂μ0 = quantPolyCRP m₀ := by
    have hZ_eval (r : ℕ) (hr : 1 ≤ r) :
        (∫ Q : OverlapArray,
          gaussProdExpect fz r
            (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))) ∂μ0) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            crpProb k m₀ Finset.univ d *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))) := by
      let E (d : Fin r → Fin r → Fin (k + 1)) : Set OverlapArray :=
        {Q | ∀ i j : Fin r, arrayDepth k Q i j = d i j}
      have hE_meas (d : Fin r → Fin r → Fin (k + 1)) : MeasurableSet (E d) := by
        simp only [E, Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          (MeasurableSet.of_discrete (s := {d i j})).preimage (measurable_arrayDepth k i j)
      have hpt :
          (fun Q : OverlapArray ↦
            gaussProdExpect fz r
              (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) =
            fun Q ↦ ∑ d : Fin r → Fin r → Fin (k + 1),
              (E d).indicator (fun _ ↦
                gaussProdExpect fz r
                  (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) Q := by
        ext Q
        let dQ : Fin r → Fin r → Fin (k + 1) := fun i j ↦ arrayDepth k Q i j
        have hmem : Q ∈ E dQ := fun _ _ ↦ rfl
        rw [Finset.sum_eq_single dQ]
        · simp [dQ, hmem]
        · intro d _ hdne
          have hnot : Q ∉ E d := fun h ↦ hdne (funext fun i ↦ funext fun j ↦ (h i j).symm)
          simp [hnot]
        · intro hmem'; exact absurd (Finset.mem_univ dQ) hmem'
      rw [hpt, integral_finsetSum Finset.univ fun d _ ↦
        (integrable_const _).indicator (hE_meas d)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_indicator (hE_meas d), setIntegral_const, smul_eq_mul,
        measureReal_arrayDepth_fin_eq_crpProb k hrep hunit hgg hr d]
    have hY_eval (r : ℕ) (hr : 1 ≤ r) :
        (∫ Q : OverlapArray,
          gaussProdExpect fy r
            (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))) ∂μ0) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            crpProb k m₀ Finset.univ d *
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))) := by
      let E (d : Fin r → Fin r → Fin (k + 1)) : Set OverlapArray :=
        {Q | ∀ i j : Fin r, arrayDepth k Q i j = d i j}
      have hE_meas (d : Fin r → Fin r → Fin (k + 1)) : MeasurableSet (E d) := by
        simp only [E, Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          (MeasurableSet.of_discrete (s := {d i j})).preimage (measurable_arrayDepth k i j)
      have hpt :
          (fun Q : OverlapArray ↦
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) =
            fun Q ↦ ∑ d : Fin r → Fin r → Fin (k + 1),
              (E d).indicator (fun _ ↦
                gaussProdExpect fy r
                  (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) Q := by
        ext Q
        let dQ : Fin r → Fin r → Fin (k + 1) := fun i j ↦ arrayDepth k Q i j
        have hmem : Q ∈ E dQ := fun _ _ ↦ rfl
        rw [Finset.sum_eq_single dQ]
        · simp [dQ, hmem]
        · intro d _ hdne
          have hnot : Q ∉ E d := fun h ↦ hdne (funext fun i ↦ funext fun j ↦ (h i j).symm)
          simp [hnot]
        · intro hmem'; exact absurd (Finset.mem_univ dQ) hmem'
      rw [hpt, integral_finsetSum Finset.univ fun d _ ↦
        (integrable_const _).indicator (hE_meas d)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_indicator (hE_meas d), setIntegral_const, smul_eq_mul,
        measureReal_arrayDepth_fin_eq_crpProb k hrep hunit hgg hr d]
    have hm_Z (r : ℕ) : Measurable (fun Q : OverlapArray ↦
        Pz.coeff r * gaussProdExpect fz r
          (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
      measurable_const.mul ((Measurable.of_discrete
        (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
          gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))))).comp
        (measurable_pi_iff.mpr fun i : Fin r ↦
          measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
    have hm_Y (r : ℕ) : Measurable (fun Q : OverlapArray ↦
        Py.coeff r * gaussProdExpect fy r
          (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
      measurable_const.mul ((Measurable.of_discrete
        (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
          gaussProdExpect fy r
            (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))).comp
        (measurable_pi_iff.mpr fun i : Fin r ↦
          measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
    have hint_Zr (r : ℕ) : Integrable (fun Q : OverlapArray ↦
        Pz.coeff r * gaussProdExpect fz r
          (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
      Integrable.of_bound (hm_Z r).aestronglyMeasurable
        (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun Q ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_gaussProdExpect_le hfz (by positivity) hfz_bdd r _) (abs_nonneg _))
    have hint_Yr (r : ℕ) : Integrable (fun Q : OverlapArray ↦
        Py.coeff r * gaussProdExpect fy r
          (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
      Integrable.of_bound (hm_Y r).aestronglyMeasurable
        (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun Q ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_gaussProdExpect_le hfy (Real.exp_pos _).le hfy_bdd r _) (abs_nonneg _))
    have hint_Z : Integrable (fun Q : OverlapArray ↦ Pz.eval 0 +
        ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r * gaussProdExpect fz r
          (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
      (integrable_const _).add
        (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_Zr r)
    have hint_Y : Integrable (fun Q : OverlapArray ↦ Py.eval 0 +
        ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r * gaussProdExpect fy r
          (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
      (integrable_const _).add
        (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_Yr r)
    change ∫ Q, quantPoly Q ∂μ0 = quantPolyCRP m₀
    rw [integral_sub hint_Z hint_Y,
      integral_add (integrable_const _)
        (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_Zr r),
      integral_add (integrable_const _)
        (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_Yr r),
      integral_const, integral_const, Measure.real_def,
      show μ0 Set.univ = 1 from measure_univ, ENNReal.toReal_one, one_smul, one_smul,
      integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_Zr r,
      integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_Yr r]
    congr 2
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [integral_const_mul, hZ_eval r (Finset.mem_Ico.mp hr).1]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [integral_const_mul, hY_eval r (Finset.mem_Ico.mp hr).1]
  have hquant_close :
      |∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂μ0 - quantPolyCRP m₀| ≤ η / 2 := by
    have hint_map : Integrable (fun Q ↦ mixedCavityPolyMap M β h L Pz Py Q) μ0 :=
      (mixedCavityPolyMap M β h L Pz Py).integrable μ0
    have hint_qp : Integrable quantPoly μ0 := by
      have hm_Z (r : ℕ) : Measurable (fun Q : OverlapArray ↦ Pz.coeff r *
          gaussProdExpect fz r
            (mixedCovDerivMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
        measurable_const.mul ((Measurable.of_discrete
          (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
            gaussProdExpect fz r
              (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))))).comp
          (measurable_pi_iff.mpr fun i : Fin r ↦
            measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
      have hm_Y (r : ℕ) : Measurable (fun Q : OverlapArray ↦ Py.coeff r *
          gaussProdExpect fy r
            (mixedCovThetaMat M β (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
        measurable_const.mul ((Measurable.of_discrete
          (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))).comp
          (measurable_pi_iff.mpr fun i : Fin r ↦
            measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
      exact ((integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        Integrable.of_bound (hm_Z r).aestronglyMeasurable
          (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun Q ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_gaussProdExpect_le hfz (by positivity) hfz_bdd r _) (abs_nonneg _)))).sub
        ((integrable_const _).add (integrable_finsetSum _ fun r _ ↦
          Integrable.of_bound (hm_Y r).aestronglyMeasurable
            (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun Q ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_gaussProdExpect_le hfy (Real.exp_pos _).le hfy_bdd r _) (abs_nonneg _))))
    rw [← hquant_int_eq, ← integral_sub hint_map hint_qp]
    calc |∫ Q, (mixedCavityPolyMap M β h L Pz Py Q - quantPoly Q) ∂μ0|
        ≤ ∫ Q, |mixedCavityPolyMap M β h L Pz Py Q - quantPoly Q| ∂μ0 := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun Q ↦ mixedCavityPolyMap M β h L Pz Py Q - quantPoly Q)
      _ ≤ ∫ _Q, η / 2 ∂μ0 :=
          integral_mono_ae (hint_map.sub hint_qp).abs (integrable_const _) hae_quant_close
      _ = η / 2 := by simp [Measure.real_def]
  let K₀ : ℝ :=
    1 + ∑ r ∈ s, (|Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r) +
      |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r))
  have hK₀ : 1 ≤ K₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦
    add_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (by positivity)))
  have hcrp_lim :
      ∀ r ∈ s, ∀ d : Fin r → Fin r → Fin (k + 1),
        Tendsto (fun ε : ℝ ↦ crpProb k (perturbWeights m₀ ε) Finset.univ d) (𝓝[>] 0)
          (𝓝 (crpProb k m₀ Finset.univ d)) :=
    fun r _ d ↦ tendsto_crpProb_perturbWeights hm₀ hm₀_mono d
  have hcrp_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ idx : (r : Finset.Ico 1 (D + 1)) × (Fin r.1 → Fin r.1 → Fin (k + 1)),
        |crpProb k (perturbWeights m₀ ε) Finset.univ idx.2 - crpProb k m₀ Finset.univ idx.2| <
          η / (8 * K₀) := by
    rw [eventually_all]
    rintro ⟨⟨r, hr⟩, d⟩
    exact (Metric.tendsto_nhds.mp (hcrp_lim r hr d) (η / (8 * K₀)) (by positivity)).mono
      fun _ h ↦ by simpa [Real.dist_eq] using h
  have hIoo_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε_m, hε_m_mem, hε_m_close⟩ := (hIoo_ev.and hcrp_ev).exists
  let m' : Fin k → ℝ := perturbWeights m₀ ε_m
  have hm' : StrictRuelleWeights m' :=
    strictRuelleWeights_perturbWeights hm₀ hm₀_mono hε_m_mem.1 hε_m_mem.2
  have hεB_pos : 0 < min (η / 8) (η / (8 * K₀)) := lt_min (by positivity) (by positivity)
  obtain ⟨B, hB, hpar_close, hcrp_B_close⟩ :=
    exists_posBranching_mixed_ruelle_and_crp_approx_upto M β h hm' hq (by rw [hq0])
      (by rw [hq1]) D hεB_pos
  let polyFromWeights (a : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ) : ℝ :=
    (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        a r d * gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
    (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        a r d * gaussProdExpect fy r
          (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))
  have hdiff_coeff (a b : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ)
      {θ : ℝ} (hθ : 0 ≤ θ) (hab : ∀ r ∈ s, ∀ d, |a r d - b r d| ≤ θ) :
      |polyFromWeights a - polyFromWeights b| ≤ K₀ * θ := by
    have hz_term (r : ℕ) (hr : r ∈ Finset.Ico 1 (Pz.natDegree + 1)) :
        |Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (a r d - b r d) *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))| ≤
          |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r) * θ := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_left _ _))⟩
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) *
                gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))|
          ≤ ∑ d : Fin r → Fin r → Fin (k + 1),
              |(a r d - b r d) *
                gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : Fin r → Fin r → Fin (k + 1), θ * (2 * Real.cosh (L + |h|)) ^ r :=
            Finset.sum_le_sum fun d _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hab r hrs d)
                (abs_gaussProdExpect_le hfz (by positivity) hfz_bdd r _) (abs_nonneg _) hθ
        _ = ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r) * θ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
            rw [← pow_mul]
            ring
    have hy_term (r : ℕ) (hr : r ∈ Finset.Ico 1 (Py.natDegree + 1)) :
        |Py.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (a r d - b r d) * gaussProdExpect fy r
            (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))| ≤
          |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r) * θ := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_right _ _))⟩
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))|
          ≤ ∑ d : Fin r → Fin r → Fin (k + 1),
              |(a r d - b r d) * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d : Fin r → Fin r → Fin (k + 1), θ * (Real.exp L) ^ r :=
            Finset.sum_le_sum fun d _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hab r hrs d)
                (abs_gaussProdExpect_le hfy (Real.exp_pos _).le hfy_bdd r _) (abs_nonneg _) hθ
        _ = ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r) * θ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
            rw [← pow_mul]
            ring
    have hz_sum :
        |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (a r d - b r d) *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))| ≤
          (∑ r ∈ s, |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r)) *
            θ := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            |Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) *
                gaussProdExpect fz r
                  (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
              |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r) * θ :=
            Finset.sum_le_sum hz_term
        _ = (∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
              |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r)) * θ := by
            rw [← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (le_max_left _ _)))
              fun _ _ _ ↦ by positivity) hθ
    have hy_sum :
        |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (a r d - b r d) * gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))| ≤
          (∑ r ∈ s, |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r)) * θ := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            |Py.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
              |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r) * θ :=
            Finset.sum_le_sum hy_term
        _ = (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
              |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r)) * θ := by
            rw [← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.succ_le_succ (le_max_right _ _)))
              fun _ _ _ ↦ by positivity) hθ
    have hsplit : polyFromWeights a - polyFromWeights b =
        (∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (a r d - b r d) *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
        (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (a r d - b r d) * gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) := by
      dsimp only [polyFromWeights]
      have hz_d :
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              a r d * gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              b r d * gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) =
          ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fz r
                (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j))) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun d _ ↦ (sub_mul _ _ _).symm
      have hy_d :
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              a r d * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              b r d * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))) =
          ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun d _ ↦ (sub_mul _ _ _).symm
      rw [sub_sub_sub_comm, hz_d, hy_d]
    rw [hsplit]
    calc |(∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), _) -
            (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), _)|
        ≤ |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) *
                gaussProdExpect fz r
                  (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))| +
          |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j)))| :=
            abs_sub _ _
      _ ≤ (∑ r ∈ s,
            |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r) +
            ∑ r ∈ s, |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r)) * θ := by
          nlinarith
      _ ≤ K₀ * θ := by
          refine mul_le_mul_of_nonneg_right ?_ hθ
          rw [← Finset.sum_add_distrib]
          dsimp only [K₀]
          linarith
  let wB : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ := fun r d ↦
    ∫ ωW : RuelleWeightState k B,
      leafBlockWeight m' B ωW Finset.univ d / (ruelleTotalZ m' B ωW) ^ r
      ∂ruelleWeightMeasure k B
  let wM' : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ := fun _ d ↦
    crpProb k m' Finset.univ d
  let wM₀ : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ := fun _ d ↦
    crpProb k m₀ Finset.univ d
  have hK₀_ne : K₀ ≠ 0 := by linarith
  have hK₀_mul : K₀ * (η / (8 * K₀)) = η / 8 := by field_simp [hK₀_ne]
  have hB_m'_close : |polyFromWeights wB - polyFromWeights wM'| ≤ η / 8 := by
    refine (hdiff_coeff wB wM' (θ := η / (8 * K₀)) (by positivity) fun r hr d ↦ ?_).trans ?_
    · exact (hcrp_B_close r hr d).le.trans (min_le_right _ _)
    · exact hK₀_mul.le
  have hm'_m₀_close : |polyFromWeights wM' - polyFromWeights wM₀| ≤ η / 8 := by
    refine (hdiff_coeff wM' wM₀ (θ := η / (8 * K₀)) (by positivity) fun r hr d ↦ ?_).trans ?_
    · exact (hε_m_close ⟨⟨r, hr⟩, d⟩).le
    · exact hK₀_mul.le
  have htree := ruelle_tree_mixed_cavity_poly_bound hk M β h hm' hB hL hPz hPy
  dsimp only at htree
  have hruelle_poly_eq :
      ((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m' B ωW Finset.univ d / (ruelleTotalZ m' B ωW) ^ r
              ∂ruelleWeightMeasure k B) *
            gaussProdExpect fz r (mixedCovDerivMat M β (Matrix.of fun i j ↦ q (d i j)))) -
        (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m' B ωW Finset.univ d / (ruelleTotalZ m' B ωW) ^ r
              ∂ruelleWeightMeasure k B) *
            gaussProdExpect fy r
              (mixedCovThetaMat M β (Matrix.of fun i j ↦ q (d i j))))) =
        polyFromWeights wB := rfl
  rw [hruelle_poly_eq] at htree
  have hqcrp_m0 : quantPolyCRP m₀ = polyFromWeights wM₀ := rfl
  rw [hqcrp_m0] at hquant_close
  have hinf_le :
      parisiVariationalInf βM h ≤
        parisiCascadeOp m'
          (fun r : Fin k ↦ pSpinCovDeriv βM (q r.succ) - pSpinCovDeriv βM (q r.castSucc)) h -
        (1 / 2 : ℝ) * ∑ r : Fin k,
          m' r * (pSpinCovTheta βM (q r.succ) - pSpinCovTheta βM (q r.castSucc)) := by
    simpa only [k, q] using
      parisiVariationalInf_le_dyadicFunctional hβM h n
        (fun r ↦ ⟨(hm'.1 r).1.le, (hm'.1 r).2.le⟩) hm'.2.monotone
  let treeVal : ℝ := ∫ ω : RuelleState k B,
    (Real.log (ruelleTreeZ m' (mixedInc M β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
      Real.log (ruelleTreeZ m' (mixedInc M β q) B (fun _ ↦ 1) h ω)) -
    (Real.log (ruelleTreeZ m' (mixedRadInc M β q) B Real.exp 0 ω) -
      Real.log (ruelleTreeZ m' (mixedRadInc M β q) B (fun _ ↦ 1) 0 ω))
    ∂ruelleMeasure k B
  have hpar_le :
      |treeVal - (parisiCascadeOp m'
        (fun r : Fin k ↦ pSpinCovDeriv βM (q r.succ) - pSpinCovDeriv βM (q r.castSucc)) h -
        (1 / 2 : ℝ) * ∑ r : Fin k,
          m' r * (pSpinCovTheta βM (q r.succ) - pSpinCovTheta βM (q r.castSucc)))| ≤ η / 8 :=
    hpar_close.le.trans (min_le_left _ _)
  have htree' : |polyFromWeights wB - treeVal| ≤ err := by
    simpa only [treeVal, err, q, vZ, vY, βM] using htree
  have hquant_close' :
      |∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂(μ : Measure OverlapArray) -
        polyFromWeights wM₀| ≤ η / 2 := hquant_close
  calc parisiVariationalInf βM h
      ≤ parisiCascadeOp m'
          (fun r : Fin k ↦ pSpinCovDeriv βM (q r.succ) - pSpinCovDeriv βM (q r.castSucc)) h -
        (1 / 2 : ℝ) * ∑ r : Fin k,
          m' r * (pSpinCovTheta βM (q r.succ) - pSpinCovTheta βM (q r.castSucc)) := hinf_le
    _ ≤ treeVal + η / 8 := by linarith [(abs_le.mp hpar_le).1]
    _ ≤ polyFromWeights wB + err + η / 8 := by linarith [(abs_le.mp htree').1]
    _ ≤ polyFromWeights wM' + err + η / 4 := by linarith [(abs_le.mp hB_m'_close).2]
    _ ≤ polyFromWeights wM₀ + err + 3 * η / 8 := by linarith [(abs_le.mp hm'_m₀_close).2]
    _ ≤ (∫ Q, mixedCavityPolyMap M β h L Pz Py Q ∂(μ : Measure OverlapArray)) +
        err + η := by linarith [(abs_le.mp hquant_close').1]

end MixedCavityLowerBridge

end ProbabilityTheory
