module

public import PaperLib.Probability.SpinGlassConformalKPZ.CavityBridge
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleEval
import PaperLib.Probability.SpinGlassConformalKPZ.RuellePolyEval

/-!
# Ruelle–CRP Variational Lower Bound for Mixed $p$-Spin Cavity Polynomials

Proves `parisiVariationalInf_le_integral_pspinCavityPolyMap_add`: for every exchangeable,
unit-diagonal PSD, Ghirlanda–Guerra overlap law `μ` on `OverlapArray`, the truncated mixed
$p$-spin Parisi variational infimum `parisiVariationalInf (βTrunc K β) h` is bounded above by
`∫ pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py ∂μ` plus the polynomial
and Gaussian-tail truncation error.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped Topology ENNReal Matrix Polynomial

namespace ProbabilityTheory

section PSpinCavityLowerBound

private lemma pSpinCovSecondDeriv_le_one' {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
  refine (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 k) (by positivity))
    (hβ.summable_covSecondDeriv (by norm_num))

private lemma abs_pSpinCovDeriv_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pSpinCovDeriv β x - pSpinCovDeriv β y| ≤ pSpinCovSecondDeriv β 1 * |x - y| := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β t) (Set.Icc 0 1) t :=
    fun t ht ↦
      (hasDerivAt_pSpinCovDeriv hβ (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖pSpinCovSecondDeriv β t‖ ≤ pSpinCovSecondDeriv β 1 :=
    fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pSpinCovSecondDeriv_nonneg ht.1)]
      exact pSpinCovSecondDeriv_le_one' hβ ht
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hy hx

private lemma abs_pSpinCovTheta_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |pSpinCovTheta β x - pSpinCovTheta β y| ≤ pSpinCovSecondDeriv β 1 * |x - y| := by
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (pSpinCovTheta β) (t * pSpinCovSecondDeriv β t) (Set.Icc 0 1) t := by
    intro t ht
    have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hd := ((hasDerivAt_id t).mul (hasDerivAt_pSpinCovDeriv hβ htabs)).sub
      (hasDerivAt_pSpinCovSeries hβ htabs)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq]; ring
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖t * pSpinCovSecondDeriv β t‖ ≤ pSpinCovSecondDeriv β 1 :=
    fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 (pSpinCovSecondDeriv_nonneg ht.1))]
      calc t * pSpinCovSecondDeriv β t ≤ 1 * pSpinCovSecondDeriv β 1 :=
            mul_le_mul ht.2 (pSpinCovSecondDeriv_le_one' hβ ht)
              (pSpinCovSecondDeriv_nonneg ht.1) zero_le_one
        _ = pSpinCovSecondDeriv β 1 := one_mul _
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hy hx

private lemma abs_pspinCovMatZ_apply_le {β : ℕ → ℝ} {K r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin r) :
    |pspinCovMatZ (pspinCoeffZ β K) M i j| ≤ pSpinCovDeriv (βTrunc K β) 1 := by
  rw [pspinCovMatZ_apply]
  calc |∑ l : Fin K, pspinCoeffZ β K l * (M i j) ^ (l.1 + 1)|
      ≤ ∑ l : Fin K, |pspinCoeffZ β K l * (M i j) ^ (l.1 + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin K, pspinCoeffZ β K l * 1 ^ (l.1 + 1) :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_of_nonneg (pspinCoeffZ_nonneg β K l), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM i j) _)
            (pspinCoeffZ_nonneg β K l)
    _ = pspinCovMatZ (pspinCoeffZ β K) (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0 := by
        simp [pspinCovMatZ_apply]
    _ = pSpinCovDeriv (βTrunc K β) 1 := by
        simpa using @pspinCovMatZ_eq_pSpinCovDeriv K 1 β (Matrix.of fun _ _ ↦ 1) 0 0

private lemma abs_pspinCovMatY_apply_le {β : ℕ → ℝ} {K r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin r) :
    |pspinCovMatY (pspinCoeffY β K) M i j| ≤ pSpinCovTheta (βTrunc K β) 1 := by
  rw [pspinCovMatY_apply]
  calc |∑ l : Fin K, pspinCoeffY β K l * (M i j) ^ (l.1 + 2)|
      ≤ ∑ l : Fin K, |pspinCoeffY β K l * (M i j) ^ (l.1 + 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin K, pspinCoeffY β K l * 1 ^ (l.1 + 2) :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_of_nonneg (pspinCoeffY_nonneg β K l), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM i j) _)
            (pspinCoeffY_nonneg β K l)
    _ = pspinCovMatY (pspinCoeffY β K) (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0 := by
        simp [pspinCovMatY_apply]
    _ = pSpinCovTheta (βTrunc K β) 1 := by
        simpa using @pspinCovMatY_eq_pSpinCovTheta K 1 β (Matrix.of fun _ _ ↦ 1) 0 0

/-- **Mixed $p$-Spin Ruelle–CRP Parisi lower bound**: for every exchangeable unit-diagonal PSD
Ghirlanda–Guerra overlap law `μ` on `OverlapArray`, `parisiVariationalInf (βTrunc K β) h` is
bounded above by the `μ`-expectation of `pspinCavityPolyMap` plus the Weierstrass and
Gaussian-tail truncation error. -/
theorem parisiVariationalInf_le_integral_pspinCavityPolyMap_add {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (K : ℕ) (h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy)
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    parisiVariationalInf (βTrunc K β) h ≤
      (∫ Q, pspinCavityPolyMap (pspinCoeffZ β K) (pspinCoeffY β K) h L Pz Py Q
        ∂(μ : Measure OverlapArray)) +
        (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * pSpinCovDeriv (βTrunc K β) 1) +
          8 * Real.exp (-L / 2 + 9 / 2 * pSpinCovTheta (βTrunc K β) 1)) := by
  classical
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let βK := βTrunc K β
  have hβK := hβ.βTrunc K
  let cZ := pspinCoeffZ β K
  let cY := pspinCoeffY β K
  let VZ : ℝ := pSpinCovDeriv βK 1
  let VY : ℝ := pSpinCovTheta βK 1
  let L_lip : ℝ := pSpinCovSecondDeriv βK 1
  have hL_nn : 0 ≤ L_lip := pSpinCovSecondDeriv_nonneg zero_le_one
  have hVZ_nn : 0 ≤ VZ := by
    calc (0 : ℝ) ≤ |pspinCovMatZ cZ (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0| :=
          abs_nonneg _
      _ ≤ VZ := abs_pspinCovMatZ_apply_le (fun _ _ ↦ by norm_num) 0 0
  have hVY_nn : 0 ≤ VY := by
    calc (0 : ℝ) ≤ |pspinCovMatY cY (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) 0 0| :=
          abs_nonneg _
      _ ≤ VY := abs_pspinCovMatY_apply_le (fun _ _ ↦ by norm_num) 0 0
  let err : ℝ := εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * VZ) +
    8 * Real.exp (-L / 2 + 9 / 2 * VY)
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
        A.PosSemidef → (∀ i j, |A i j| ≤ VZ + 1) →
        B.PosSemidef → (∀ i j, |B i j| ≤ VZ + 1) →
        (∀ i j, |A i j - B i j| < δr) →
        |gaussProdExpect fz r A - gaussProdExpect fz r B| < η / (4 * Ccoeff) :=
    fun r _ ↦ exists_delta_gaussProdExpect hfz (by positivity) hfz_bdd r (VZ + 1) hη'
  have hy_all : ∀ r ∈ s, ∃ δr > 0,
      ∀ A B : Matrix (Fin r) (Fin r) ℝ,
        A.PosSemidef → (∀ i j, |A i j| ≤ VY + 1) →
        B.PosSemidef → (∀ i j, |B i j| ≤ VY + 1) →
        (∀ i j, |A i j - B i j| < δr) →
        |gaussProdExpect fy r A - gaussProdExpect fy r B| < η / (4 * Ccoeff) :=
    fun r _ ↦ exists_delta_gaussProdExpect hfy (Real.exp_pos _).le hfy_bdd r (VY + 1) hη'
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
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (max ((L_lip + 1) / δ) (8 * L_lip / η))
  let k := 2 ^ n
  have hk : 1 ≤ k := Nat.one_le_two_pow
  have hn_lt_k : (n : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have hk_lt : (L_lip + 1) / (k : ℝ) < δ := by
    have hk_gt : (L_lip + 1) / δ < (k : ℝ) := (le_max_left _ _).trans_lt (hn_gt.trans hn_lt_k)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hk)).mpr
      ((div_lt_iff₀ hδ_pos).mp hk_gt |>.trans_eq (mul_comm _ _))
  have hL_lip_k : L_lip / (k : ℝ) ≤ η / 8 := by
    have hk_gt : 8 * L_lip / η < (k : ℝ) := (le_max_right _ _).trans_lt (hn_gt.trans hn_lt_k)
    have hmul : 8 * L_lip < (k : ℝ) * η := (div_lt_iff₀ hη).mp hk_gt
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hk) (by norm_num)]
    linarith
  let q := unifGrid k
  have hq : Monotone q := monotone_unifGrid k
  have hq0 : q 0 = 0 := unifGrid_zero k
  have hq1 : q (Fin.last k) = 1 := unifGrid_last hk
  have hq_mem (t : Fin (k + 1)) : q t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq0 ▸ hq (Fin.zero_le t), hq1 ▸ hq (Fin.le_last t)⟩
  let quantPoly (Q : OverlapArray) : ℝ :=
    (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
      gaussProdExpect fz r
        (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) -
    (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      gaussProdExpect fy r
        (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  have hae_unit : ∀ᵐ Q ∂μ0, Q ∈ unitPsdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_unitPsdOverlapCone.measurableSet).mpr hunit
  have hae_ultra : ∀ᵐ Q ∂μ0, Q ∈ ultrametricCone :=
    (mem_ae_iff_prob_eq_one isClosed_ultrametricCone.measurableSet).mpr
      (ultrametricCone_eq_one_of_replica_gg hrep hgg)
  have hae_nonneg : ∀ᵐ Q ∂μ0, ∀ u v : ℕ, 0 ≤ overlapCoord u v Q :=
    ae_nonneg_overlapCoord_all hrep hunit hgg
  have hae_quant_close : ∀ᵐ Q ∂μ0,
      |pspinCavityPolyMap cZ cY h L Pz Py Q - quantPoly Q| ≤ η / 2 := by
    filter_upwards [hae_unit, hae_ultra, hae_nonneg] with Q hQu hQU hQnn
    have hQpsd : Q ∈ psdOverlapCone := (mem_unitPsdOverlapCone_iff.mp hQu).1
    have hQ_raw := pspinCavityPolyMap_eq_raw (pspinCoeffZ_nonneg β K)
      (pspinCoeffY_nonneg β K) h hL Pz Py hQpsd
    rw [hQ_raw, pspinCavityPolyRaw_def]
    have hdiff_tri :
        |((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r Q))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            gaussProdExpect fy r (pspinCovMatY cY (principalMat r Q)))) -
          quantPoly Q| ≤
        |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          (gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r Q)) -
            gaussProdExpect fz r
              (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| +
        |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          (gaussProdExpect fy r (pspinCovMatY cY (principalMat r Q)) -
            gaussProdExpect fy r
              (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| := by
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
        |Pz.coeff r * (gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r Q)) -
          gaussProdExpect fz r
            (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          |Pz.coeff r| * (η / (4 * Ccoeff)) := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_left _ _))⟩
      have hA_psd := posSemidef_pspinCovMatZ (pspinCoeffZ_nonneg β K)
        (posSemidef_principalMat (r := r) hQpsd)
      have hB_psd := posSemidef_pspinCovMatZ (pspinCoeffZ_nonneg β K)
        (posSemidef_ultrametric_matrix (hQ_ultra r) hq (by rw [hq0]))
      have hA_bnd (i j : Fin r) : |(pspinCovMatZ cZ (principalMat r Q)) i j| ≤ VZ + 1 :=
        (abs_pspinCovMatZ_apply_le (fun a b ↦ abs_principalMat_le r Q a b) i j).trans
          (by linarith)
      have hB_bnd (i j : Fin r) :
          |(pspinCovMatZ cZ (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| ≤
            VZ + 1 :=
        (abs_pspinCovMatZ_apply_le (fun a b ↦ by
          rw [Matrix.of_apply, abs_of_nonneg (hq_mem _).1]; exact (hq_mem _).2) i j).trans
          (by linarith)
      have hAB (i j : Fin r) :
          |(pspinCovMatZ cZ (principalMat r Q)) i j -
            (pspinCovMatZ cZ (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| <
            δz r hrs := by
        have hQ_mem : overlapCoord i j Q ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hQnn i j, (abs_le.mp (abs_principalMat_le r Q i j)).2⟩
        have hq_mem' : q (arrayDepth k Q i j) ∈ Set.Icc (0 : ℝ) 1 := hq_mem _
        have hA_eq : (pspinCovMatZ cZ (principalMat r Q)) i j =
            pSpinCovDeriv βK (overlapCoord i j Q) := by
          dsimp only [cZ, βK]
          rw [@pspinCovMatZ_eq_pSpinCovDeriv K r β (principalMat r Q) i j, principalMat_apply]
        have hB_eq : (pspinCovMatZ cZ (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j =
            pSpinCovDeriv βK (q (arrayDepth k Q i j)) := by
          dsimp only [cZ, βK]
          rw [@pspinCovMatZ_eq_pSpinCovDeriv K r β _ i j, Matrix.of_apply]
        rw [hA_eq, hB_eq]
        have hqdiff := abs_sub_unifGrid_quantDepth_le hk (hQnn i j) hQ_mem.2
        calc |pSpinCovDeriv βK (overlapCoord i j Q) - pSpinCovDeriv βK (q (arrayDepth k Q i j))|
            ≤ L_lip * |overlapCoord i j Q - q (arrayDepth k Q i j)| :=
              abs_pSpinCovDeriv_sub_le hβK hQ_mem hq_mem'
          _ ≤ L_lip * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hqdiff hL_nn
          _ ≤ (L_lip + 1) / (k : ℝ) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
          _ < δ := hk_lt
          _ ≤ δz r hrs := hδ_le_z r hrs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hδz r hrs _ _ hA_psd hA_bnd hB_psd hB_bnd hAB).le (abs_nonneg _)
    have hy_term (r : ℕ) (hr : r ∈ Finset.Ico 1 (Py.natDegree + 1)) :
        |Py.coeff r * (gaussProdExpect fy r (pspinCovMatY cY (principalMat r Q)) -
          gaussProdExpect fy r
            (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          |Py.coeff r| * (η / (4 * Ccoeff)) := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_right _ _))⟩
      have hA_psd := posSemidef_pspinCovMatY (pspinCoeffY_nonneg β K)
        (posSemidef_principalMat (r := r) hQpsd)
      have hB_psd := posSemidef_pspinCovMatY (pspinCoeffY_nonneg β K)
        (posSemidef_ultrametric_matrix (hQ_ultra r) hq (by rw [hq0]))
      have hA_bnd (i j : Fin r) : |(pspinCovMatY cY (principalMat r Q)) i j| ≤ VY + 1 :=
        (abs_pspinCovMatY_apply_le (fun a b ↦ abs_principalMat_le r Q a b) i j).trans
          (by linarith)
      have hB_bnd (i j : Fin r) :
          |(pspinCovMatY cY (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| ≤
            VY + 1 :=
        (abs_pspinCovMatY_apply_le (fun a b ↦ by
          rw [Matrix.of_apply, abs_of_nonneg (hq_mem _).1]; exact (hq_mem _).2) i j).trans
          (by linarith)
      have hAB (i j : Fin r) :
          |(pspinCovMatY cY (principalMat r Q)) i j -
            (pspinCovMatY cY (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j| <
            δy r hrs := by
        have hQ_mem : overlapCoord i j Q ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hQnn i j, (abs_le.mp (abs_principalMat_le r Q i j)).2⟩
        have hq_mem' : q (arrayDepth k Q i j) ∈ Set.Icc (0 : ℝ) 1 := hq_mem _
        have hA_eq : (pspinCovMatY cY (principalMat r Q)) i j =
            pSpinCovTheta βK (overlapCoord i j Q) := by
          dsimp only [cY, βK]
          rw [@pspinCovMatY_eq_pSpinCovTheta K r β (principalMat r Q) i j, principalMat_apply]
        have hB_eq : (pspinCovMatY cY (Matrix.of fun a b : Fin r ↦ q (arrayDepth k Q a b))) i j =
            pSpinCovTheta βK (q (arrayDepth k Q i j)) := by
          dsimp only [cY, βK]
          rw [@pspinCovMatY_eq_pSpinCovTheta K r β _ i j, Matrix.of_apply]
        rw [hA_eq, hB_eq]
        have hqdiff := abs_sub_unifGrid_quantDepth_le hk (hQnn i j) hQ_mem.2
        calc |pSpinCovTheta βK (overlapCoord i j Q) - pSpinCovTheta βK (q (arrayDepth k Q i j))|
            ≤ L_lip * |overlapCoord i j Q - q (arrayDepth k Q i j)| :=
              abs_pSpinCovTheta_sub_le hβK hQ_mem hq_mem'
          _ ≤ L_lip * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hqdiff hL_nn
          _ ≤ (L_lip + 1) / (k : ℝ) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
          _ < δ := hk_lt
          _ ≤ δy r hrs := hδ_le_y r hrs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hδy r hrs _ _ hA_psd hA_bnd hB_psd hB_bnd hAB).le (abs_nonneg _)
    have hz_sum :
        |∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          (gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r Q)) -
            gaussProdExpect fz r
              (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          η / 4 := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            |Pz.coeff r * (gaussProdExpect fz r (pspinCovMatZ cZ (principalMat r Q)) -
              gaussProdExpect fz r
                (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| :=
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
          (gaussProdExpect fy r (pspinCovMatY cY (principalMat r Q)) -
            gaussProdExpect fy r
              (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| ≤
          η / 4 := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            |Py.coeff r * (gaussProdExpect fy r (pspinCovMatY cY (principalMat r Q)) -
              gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))| :=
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
        gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
    (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        crpProb k m' Finset.univ d *
        gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))
  have hquant_int_eq : ∫ Q, quantPoly Q ∂μ0 = quantPolyCRP m₀ := by
    have hZ_eval (r : ℕ) (hr : 1 ≤ r) :
        (∫ Q : OverlapArray,
          gaussProdExpect fz r
            (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))) ∂μ0) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            crpProb k m₀ Finset.univ d *
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))) := by
      let E (d : Fin r → Fin r → Fin (k + 1)) : Set OverlapArray :=
        {Q | ∀ i j : Fin r, arrayDepth k Q i j = d i j}
      have hE_meas (d : Fin r → Fin r → Fin (k + 1)) : MeasurableSet (E d) := by
        simp only [E, Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          (MeasurableSet.of_discrete (s := {d i j})).preimage (measurable_arrayDepth k i j)
      have hpt :
          (fun Q : OverlapArray ↦
            gaussProdExpect fz r
              (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) =
            fun Q ↦ ∑ d : Fin r → Fin r → Fin (k + 1),
              (E d).indicator (fun _ ↦
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) Q := by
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
            (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))) ∂μ0) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            crpProb k m₀ Finset.univ d *
            gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))) := by
      let E (d : Fin r → Fin r → Fin (k + 1)) : Set OverlapArray :=
        {Q | ∀ i j : Fin r, arrayDepth k Q i j = d i j}
      have hE_meas (d : Fin r → Fin r → Fin (k + 1)) : MeasurableSet (E d) := by
        simp only [E, Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          (MeasurableSet.of_discrete (s := {d i j})).preimage (measurable_arrayDepth k i j)
      have hpt :
          (fun Q : OverlapArray ↦
            gaussProdExpect fy r
              (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) =
            fun Q ↦ ∑ d : Fin r → Fin r → Fin (k + 1),
              (E d).indicator (fun _ ↦
                gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) Q := by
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
        Pz.coeff r *
          gaussProdExpect fz r
            (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
      measurable_const.mul ((Measurable.of_discrete
        (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
          gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))))).comp
        (measurable_pi_iff.mpr fun i : Fin r ↦
          measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
    have hm_Y (r : ℕ) : Measurable (fun Q : OverlapArray ↦
        Py.coeff r * gaussProdExpect fy r
          (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
      measurable_const.mul ((Measurable.of_discrete
        (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
          gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))).comp
        (measurable_pi_iff.mpr fun i : Fin r ↦
          measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
    have hint_Zr (r : ℕ) : Integrable (fun Q : OverlapArray ↦
        Pz.coeff r *
          gaussProdExpect fz r
            (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j))))
        μ0 :=
      Integrable.of_bound (hm_Z r).aestronglyMeasurable
        (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun Q ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_gaussProdExpect_le hfz (by positivity) hfz_bdd r _) (abs_nonneg _))
    have hint_Yr (r : ℕ) : Integrable (fun Q : OverlapArray ↦
        Py.coeff r * gaussProdExpect fy r
          (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
      Integrable.of_bound (hm_Y r).aestronglyMeasurable
        (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun Q ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_gaussProdExpect_le hfy (Real.exp_pos _).le hfy_bdd r _) (abs_nonneg _))
    have hint_Z : Integrable (fun Q : OverlapArray ↦ Pz.eval 0 +
        ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          gaussProdExpect fz r
            (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
      (integrable_const _).add
        (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_Zr r)
    have hint_Y : Integrable (fun Q : OverlapArray ↦ Py.eval 0 +
        ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          gaussProdExpect fy r
            (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) μ0 :=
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
      |∫ Q, pspinCavityPolyMap cZ cY h L Pz Py Q ∂μ0 - quantPolyCRP m₀| ≤ η / 2 := by
    have hint_map : Integrable (fun Q ↦ pspinCavityPolyMap cZ cY h L Pz Py Q) μ0 :=
      (pspinCavityPolyMap cZ cY h L Pz Py).integrable μ0
    have hint_qp : Integrable quantPoly μ0 := by
      have hm_Z (r : ℕ) : Measurable (fun Q : OverlapArray ↦ Pz.coeff r *
          gaussProdExpect fz r
            (pspinCovMatZ cZ (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
        measurable_const.mul ((Measurable.of_discrete
          (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
            gaussProdExpect fz r
              (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))))).comp
          (measurable_pi_iff.mpr fun i : Fin r ↦
            measurable_pi_iff.mpr fun j : Fin r ↦ measurable_arrayDepth k i j))
      have hm_Y (r : ℕ) : Measurable (fun Q : OverlapArray ↦ Py.coeff r *
          gaussProdExpect fy r
            (pspinCovMatY cY (Matrix.of fun i j : Fin r ↦ q (arrayDepth k Q i j)))) :=
        measurable_const.mul ((Measurable.of_discrete
          (f := fun d : Fin r → Fin r → Fin (k + 1) ↦
            gaussProdExpect fy r
              (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))).comp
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
    calc |∫ Q, (pspinCavityPolyMap cZ cY h L Pz Py Q - quantPoly Q) ∂μ0|
        ≤ ∫ Q, |pspinCavityPolyMap cZ cY h L Pz Py Q - quantPoly Q| ∂μ0 := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun Q ↦ pspinCavityPolyMap cZ cY h L Pz Py Q - quantPoly Q)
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
  have hm'_Icc : ∀ r, m' r ∈ Set.Icc (0 : ℝ) 1 :=
    fun r ↦ ⟨(hm'.1 r).1.le, (hm'.1 r).2.le⟩
  have hεB_pos : 0 < min (η / 8) (η / (8 * K₀)) := lt_min (by positivity) (by positivity)
  obtain ⟨B, hB, hpar_close, hcrp_B_close⟩ :=
    exists_posBranching_ruelle_pspin_and_crp_approx_upto β K h hm' hq (by rw [hq0]) D hεB_pos
  let polyFromWeights (a : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ) : ℝ :=
    (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        a r d * gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
    (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
      ∑ d : Fin r → Fin r → Fin (k + 1),
        a r d *
        gaussProdExpect fy r (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))
  have hdiff_coeff (a b : (r : ℕ) → (Fin r → Fin r → Fin (k + 1)) → ℝ)
      {θ : ℝ} (hθ : 0 ≤ θ) (hab : ∀ r ∈ s, ∀ d, |a r d - b r d| ≤ θ) :
      |polyFromWeights a - polyFromWeights b| ≤ K₀ * θ := by
    have hz_term (r : ℕ) (hr : r ∈ Finset.Ico 1 (Pz.natDegree + 1)) :
        |Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (a r d - b r d) *
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))| ≤
          |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r) * θ := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_left _ _))⟩
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) *
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))|
          ≤ ∑ d : Fin r → Fin r → Fin (k + 1),
              |(a r d - b r d) *
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))| :=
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
            (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))| ≤
          |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r) * θ := by
      have hrs : r ∈ s := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
        Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2).trans (le_max_right _ _))⟩
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))|
          ≤ ∑ d : Fin r → Fin r → Fin (k + 1),
              |(a r d - b r d) * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))| :=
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
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))| ≤
          (∑ r ∈ s, |Pz.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (2 * Real.cosh (L + |h|)) ^ r)) *
            θ := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
            |Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) *
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))| :=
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
              (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))| ≤
          (∑ r ∈ s, |Py.coeff r| * ((k + 1 : ℝ) ^ (r * r) * (Real.exp L) ^ r)) * θ := by
      calc _ ≤ ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
            |Py.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))| :=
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
              gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
        (∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (a r d - b r d) * gaussProdExpect fy r
              (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) := by
      dsimp only [polyFromWeights]
      have hz_d :
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              a r d * gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              b r d * gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) =
          ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) *
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j))) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun d _ ↦ (sub_mul _ _ _).symm
      have hy_d :
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              a r d * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              b r d * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))) =
          ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))) := by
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
                gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))| +
          |∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (a r d - b r d) * gaussProdExpect fy r
                (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j)))| := abs_sub _ _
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
    refine (hdiff_coeff wM' wM₀ (θ := η / (8 * K₀))
      (by positivity) fun r hr d ↦ ?_).trans ?_
    · exact (hε_m_close ⟨⟨r, hr⟩, d⟩).le
    · exact hK₀_mul.le
  have htree := ruelle_tree_pspin_cavity_poly_bound hk β K h hm' hB hL hPz hPy
  dsimp only at htree
  have hruelle_poly_eq :
      ((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m' B ωW Finset.univ d / (ruelleTotalZ m' B ωW) ^ r
              ∂ruelleWeightMeasure k B) *
            gaussProdExpect fz r (pspinCovMatZ cZ (Matrix.of fun i j ↦ q (d i j)))) -
        (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m' B ωW Finset.univ d / (ruelleTotalZ m' B ωW) ^ r
              ∂ruelleWeightMeasure k B) *
            gaussProdExpect fy r
              (pspinCovMatY cY (Matrix.of fun i j ↦ q (d i j))))) =
        polyFromWeights wB := rfl
  rw [hruelle_poly_eq] at htree
  have hqcrp_m0 : quantPolyCRP m₀ = polyFromWeights wM₀ := rfl
  rw [hqcrp_m0] at hquant_close
  have hinf_le : parisiVariationalInf βK h ≤
      pspinDiscreteFunctional β K h k m' q + L_lip / (k : ℝ) := by
    simpa [βK, k, q] using
      parisiVariationalInf_le_pspinDiscreteFunctional_add hβ K h n hm'.2.monotone hm'_Icc
  let treeVal : ℝ := ∫ ω : RuelleState k B,
    (Real.log (ruelleTreeZ m' (pspinInc β K q) B (fun y ↦ 2 * Real.cosh y) h ω) -
      Real.log (ruelleTreeZ m' (pspinInc β K q) B (fun _ ↦ 1) h ω)) -
    (Real.log (ruelleTreeZ m' (pspinRadInc β K q) B Real.exp 0 ω) -
      Real.log (ruelleTreeZ m' (pspinRadInc β K q) B (fun _ ↦ 1) 0 ω))
    ∂ruelleMeasure k B
  have hpar_le : |treeVal - pspinDiscreteFunctional β K h k m' q| ≤ η / 8 :=
    hpar_close.le.trans (min_le_left _ _)
  have htree' : |polyFromWeights wB - treeVal| ≤ err := by
    simpa only [treeVal, err, q, VZ, VY] using htree
  have hquant_close' :
      |∫ Q, pspinCavityPolyMap cZ cY h L Pz Py Q ∂(μ : Measure OverlapArray) -
        polyFromWeights wM₀| ≤ η / 2 := hquant_close
  calc parisiVariationalInf βK h
      ≤ pspinDiscreteFunctional β K h k m' q + L_lip / (k : ℝ) := hinf_le
    _ ≤ pspinDiscreteFunctional β K h k m' q + η / 8 := by linarith [hL_lip_k]
    _ ≤ treeVal + η / 4 := by linarith [(abs_le.mp hpar_le).1]
    _ ≤ polyFromWeights wB + err + η / 4 := by linarith [(abs_le.mp htree').1]
    _ ≤ polyFromWeights wM' + err + 3 * η / 8 := by linarith [(abs_le.mp hB_m'_close).2]
    _ ≤ polyFromWeights wM₀ + err + η / 2 := by linarith [(abs_le.mp hm'_m₀_close).2]
    _ ≤ (∫ Q, pspinCavityPolyMap cZ cY h L Pz Py Q ∂(μ : Measure OverlapArray)) +
        err + η := by linarith [(abs_le.mp hquant_close').1]

end PSpinCavityLowerBound

end ProbabilityTheory
