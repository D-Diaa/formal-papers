module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmundBad
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Convergence and Pairing Bounds for the Calderón–Zygmund Bad Sum on $\mathbb{H}^n$

This module proves uniform Schwartz seminorm pairing bounds for the local bad distributions
`PaperLib.CRHeisenberg.czBadPiece` and constructs their unconditionally convergent sum
$b = \sum_{i \in I} b_i \in \mathcal{S}'(\mathbb{H}^n)$ whenever $V(\Omega_\lambda) < \infty$
(Folland–Stein 1982, Theorem 3.30, pp. 104–114):

1. `PaperLib.CRHeisenberg.exists_norm_czBadPiece_le_radius_pow`: general pairing bound
   $|b_i(\varphi)| \le C\,R_0^{4N}\,\lambda\,r_i^Q\,\|\varphi\|_{2N}$ for $r_i \le R_0$.
2. `PaperLib.CRHeisenberg.exists_norm_czBadPiece_le_radius_pow_taylor`: Taylor-improved pairing
   bound $|b_i(\varphi)| \le C\,\lambda\,r_i^{Q+s+1}\,\|\varphi\|_{2(N+s+1)}$ for $r_i \le 1/2$.
3. `PaperLib.CRHeisenberg.summable_radius_pow_of_measure_lt_top`,
   `PaperLib.CRHeisenberg.radius_le_of_measure_lt_top`, and
   `PaperLib.CRHeisenberg.summable_norm_czBadPiece`: Whitney radius summability and absolute
   pairing summability.
4. `PaperLib.CRHeisenberg.czBadSum`, `PaperLib.CRHeisenberg.czBadSum_apply`, and
   `PaperLib.CRHeisenberg.hasSum_czBadPiece`: unconditional convergence $b = \sum_i b_i$ in
   `TemperedDist n`.

## References

* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes,
  Vol. 28, Princeton University Press, Princeton, NJ, 1982, Chapter 3, Theorem 3.30, pp. 104–114.
  ISBN: 978-0-691-08295-0; DOI: `10.1515/9780691222455`.

## Tags

Heisenberg group, Hardy space, Calderon-Zygmund decomposition, bad distribution,
tempered distribution convergence
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

/-! ### 4. Schwartz Pairing Bounds and Unconditional Bad Sum `czBadSum` -/

section BadSum

/-- General pairing bound for `czBadPiece n s W f i φ` when `W.radius i ≤ R₀` (with `1 ≤ R₀`):
`‖b_i φ‖ ≤ C * R₀ ^ (4 * N) * λ * r_i ^ Q * sup_{Iic (2N, 2N)} seminorm(φ)`. -/
theorem exists_norm_czBadPiece_le_radius_pow (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx) {R₀ : ℝ},
          1 ≤ R₀ → W.radius i ≤ R₀ → ∀ φ : SchwartzSpace n,
            ‖czBadPiece n s W f i φ‖ ≤
              C * R₀ ^ (4 * N) * lam * (W.radius i) ^ homogDim n *
                (Finset.Iic (2 * N, 2 * N)).sup
                  (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ := by
  obtain ⟨Cp, hCp, hCp_bnd⟩ := exists_czPoly_norm_bound n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  let vol1 : ℝ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
    (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  let K₁ : ℝ := (2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * (4 : ℝ) ^ (2 * N)
  let C₁ : ℝ := Crec * ((2 : ℝ) ^ N * K₁ * Cpou)
  let C₂ : ℝ := Cp * ((2 : ℝ) ^ homogDim n * vol1)
  refine ⟨C₁ + C₂, by
    have : 0 < C₁ := by dsimp [C₁, K₁]; positivity
    have : 0 ≤ C₂ := by dsimp [C₂]; positivity
    linarith, fun {f} {lam} hlam W i {R₀} hR₀ hr_le φ ↦ ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  let S := (Finset.Iic (2 * N, 2 * N)).sup (schwartzSeminormFamily ℂ (Euc n) ℂ) φ
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  have hsn2N : heisenbergSchwartzNorm n (2 * N) φ ≤ (4 : ℝ) ^ (2 * N) * S :=
    heisenbergSchwartzNorm_le_finset_sup n (2 * N) φ
  -- Term 1: `‖f (φ * η_i)‖` via re-centering at `(x_star, r)`
  obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i
  have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
    not_lt.mp (mem_grandLevelSet_iff.not.mp hx_star_not)
  let L := (leftMulCLM (W.center i)).comp (dilationCLM n r)
  have hL_norm : ‖L‖ ≤ (2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 * R₀ ^ 2 := by
    have h1 : ‖leftMulCLM (W.center i)‖ ≤
        (2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 := by
      refine (norm_leftMulCLM_le (W.center i)).trans ?_
      have hk : (0 : ℝ) ≤ koranyiNorm (W.center i) := koranyiNorm_nonneg _
      have hsq : (1 + koranyiNorm (W.center i)) ≤ (1 + koranyiNorm (W.center i)) ^ 2 := by nlinarith
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h2 : ‖dilationCLM n r‖ ≤ R₀ ^ 2 := by
      refine (norm_dilationCLM_le n r).trans ?_
      rw [abs_of_pos hr]
      exact max_le (by nlinarith) (pow_le_pow_left₀ hr.le hr_le 2)
    calc ‖L‖ ≤ ‖leftMulCLM (W.center i)‖ * ‖dilationCLM n r‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2) * R₀ ^ 2 :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  let g : Euc n → ℂ := fun v ↦ (φ : Euc n → ℂ) (L v + euclidCoords n (W.center i))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := (φ.smooth ⊤).comp (L.contDiff.add contDiff_const)
  have hfun_eq : (fun v : Euc n ↦
        schwartzEval (schwartzMulPouCLM W i φ)
          (W.center i * dilation r ((euclidCoords n).symm v))) =
      fun v : Euc n ↦ g v * (W.rescaledPou i ((euclidCoords n).symm v) : ℂ) := by
    funext v
    simp only [schwartzEval_schwartzMulPouCLM, g]
    rw [W.rescaledPou_def, schwartzEval_def]
    congr 2
    rw [euclidCoords_mul_left, euclidCoords_dilation, (euclidCoords n).apply_symm_apply]
    rfl
  have hg_bnd : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
      ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖ ≤ K₁ * R₀ ^ (4 * N) * S := by
    intro k hk w hw
    have h1 := norm_iteratedFDeriv_comp_affine_le (φ.smooth ⊤) L (euclidCoords n (W.center i)) k
      (euclidCoords n w)
    let y : CRHeisenberg n := W.center i * dilation r w
    have hpt : L (euclidCoords n w) + euclidCoords n (W.center i) = euclidCoords n y := by
      rw [euclidCoords_mul_left, euclidCoords_dilation]; rfl
    rw [hpt] at h1
    have hy_rel : 1 + koranyiNorm (W.center i) ≤ 3 * R₀ * (1 + koranyiNorm y) := by
      have hkn_dw : koranyiNorm (dilation r w) ≤ 2 * R₀ := by
        rw [koranyiNorm_dilation, abs_of_pos hr]; nlinarith
      have htri : koranyiNorm (W.center i) ≤ koranyiNorm y + 2 * R₀ := by
        have hmul : W.center i = y * (dilation r w)⁻¹ := by simp [y]
        calc koranyiNorm (W.center i)
            = koranyiNorm (y * (dilation r w)⁻¹) := by rw [hmul]
          _ ≤ koranyiNorm y + koranyiNorm (dilation r w)⁻¹ := koranyiNorm_mul_le _ _
          _ = koranyiNorm y + koranyiNorm (dilation r w) := by rw [koranyiNorm_inv]
          _ ≤ koranyiNorm y + 2 * R₀ := by linarith
      nlinarith [koranyiNorm_nonneg y]
    have hLk : ‖L‖ ^ k ≤
        (2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * R₀ ^ (4 * N) * (1 + koranyiNorm y) ^ (2 * N) := by
      have hbase_ge1 : (1 : ℝ) ≤ (2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 * R₀ ^ 2 := by
        have ha : (1 : ℝ) ≤ 2 * n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hb : (1 : ℝ) ≤ (1 + koranyiNorm (W.center i)) ^ 2 :=
          one_le_pow₀ (by linarith [koranyiNorm_nonneg (W.center i)])
        have hc : (1 : ℝ) ≤ R₀ ^ 2 := one_le_pow₀ hR₀
        have hab : (1 : ℝ) ≤ (2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 := by nlinarith
        nlinarith
      have hpow1 : ‖L‖ ^ k ≤
          ((2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 * R₀ ^ 2) ^ N :=
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm k).trans (pow_le_pow_right₀ hbase_ge1 hk)
      have hpow2 : ((1 + koranyiNorm (W.center i)) ^ 2) ^ N ≤
          (3 : ℝ) ^ (2 * N) * R₀ ^ (2 * N) * (1 + koranyiNorm y) ^ (2 * N) := by
        rw [← pow_mul]
        calc (1 + koranyiNorm (W.center i)) ^ (2 * N)
            ≤ (3 * R₀ * (1 + koranyiNorm y)) ^ (2 * N) :=
              pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg (W.center i)]) hy_rel _
          _ = (3 : ℝ) ^ (2 * N) * R₀ ^ (2 * N) * (1 + koranyiNorm y) ^ (2 * N) := by
              rw [mul_pow, mul_pow]
      have hR4 : (R₀ ^ 2) ^ N * R₀ ^ (2 * N) = R₀ ^ (4 * N) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc ‖L‖ ^ k
          ≤ ((2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 * R₀ ^ 2) ^ N := hpow1
        _ = (2 * n + 2 : ℝ) ^ N * ((1 + koranyiNorm (W.center i)) ^ 2) ^ N * (R₀ ^ 2) ^ N := by
            rw [mul_pow, mul_pow]
        _ ≤ (2 * n + 2 : ℝ) ^ N *
              ((3 : ℝ) ^ (2 * N) * R₀ ^ (2 * N) * (1 + koranyiNorm y) ^ (2 * N)) *
              (R₀ ^ 2) ^ N := by gcongr
        _ = (2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * ((R₀ ^ 2) ^ N * R₀ ^ (2 * N)) *
              (1 + koranyiNorm y) ^ (2 * N) := by ring
        _ = (2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * R₀ ^ (4 * N) *
              (1 + koranyiNorm y) ^ (2 * N) := by rw [hR4]
    have hφ_le : (1 + koranyiNorm y) ^ (2 * N) *
        ‖iteratedFDeriv ℝ k (φ : Euc n → ℂ) (euclidCoords n y)‖ ≤ (4 : ℝ) ^ (2 * N) * S := by
      have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
        funext (schwartzEval_comp_euclidCoords_symm φ)
      have hle := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (show k ≤ 2 * N by omega) φ y
      rw [hfun] at hle
      exact hle.trans hsn2N
    calc ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖
        ≤ ‖iteratedFDeriv ℝ k (φ : Euc n → ℂ) (euclidCoords n y)‖ * ‖L‖ ^ k := h1
      _ ≤ ‖iteratedFDeriv ℝ k (φ : Euc n → ℂ) (euclidCoords n y)‖ *
            ((2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * R₀ ^ (4 * N) *
              (1 + koranyiNorm y) ^ (2 * N)) :=
          mul_le_mul_of_nonneg_left hLk (norm_nonneg _)
      _ = (2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * R₀ ^ (4 * N) *
            ((1 + koranyiNorm y) ^ (2 * N) *
              ‖iteratedFDeriv ℝ k (φ : Euc n → ℂ) (euclidCoords n y)‖) := by ring
      _ ≤ (2 * n + 2 : ℝ) ^ N * (3 : ℝ) ^ (2 * N) * R₀ ^ (4 * N) * ((4 : ℝ) ^ (2 * N) * S) := by
          gcongr
      _ = K₁ * R₀ ^ (4 * N) * S := by dsimp [K₁]; ring
  have hsupp : ∀ y : CRHeisenberg n, 2 * r ≤ dist y (W.center i) →
      schwartzEval (schwartzMulPouCLM W i φ) y = 0 := fun y hy ↦ by
    rw [schwartzEval_schwartzMulPouCLM,
      W.pou_eq_zero_of_notMem i (by simpa [Metric.mem_ball, not_lt] using hy),
      Complex.ofReal_zero, mul_zero]
  have hsn := hrec (W.center i) x_star hr hx_star_dist (schwartzMulPouCLM W i φ) hsupp
    (B := (2 : ℝ) ^ N * (K₁ * R₀ ^ (4 * N) * S) * Cpou) (by dsimp [K₁]; positivity)
    (fun k hk w hw ↦ by
      rw [hfun_eq]
      exact norm_iteratedFDeriv_prod_pou_le W i hg_cd (by dsimp [K₁]; positivity) hCpou.le
        hg_bnd (hpou _ W i) hk w hw)
  have hterm1 : ‖f (schwartzMulPouCLM W i φ)‖ ≤ C₁ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S := by
    have hpair := enorm_apply_le_grandMaximalFn N f x_star hr (schwartzMulPouCLM W i φ)
    have hle_e : ‖f (schwartzMulPouCLM W i φ)‖ₑ ≤
        ENNReal.ofReal (C₁ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S) := by
      calc ‖f (schwartzMulPouCLM W i φ)‖ₑ
          ≤ ENNReal.ofReal (r ^ homogDim n *
              heisenbergSchwartzNorm n N (recenterSchwartz x_star hr (schwartzMulPouCLM W i φ))) *
              grandMaximalFn n N f x_star := hpair
        _ ≤ ENNReal.ofReal (r ^ homogDim n *
              (Crec * ((2 : ℝ) ^ N * (K₁ * R₀ ^ (4 * N) * S) * Cpou))) *
              ENNReal.ofReal lam := by gcongr
        _ = ENNReal.ofReal (C₁ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S) := by
            rw [← ENNReal.ofReal_mul (by dsimp [K₁]; positivity)]
            congr 1; dsimp [C₁]; ring
    rw [← ofReal_norm] at hle_e
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [C₁, K₁]; positivity)).mp hle_e
  -- Term 2: `‖∫ P_i * φ * η_i dμ‖`
  have hterm2 : ‖∫ y : CRHeisenberg n, czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ)
        ∂μ‖ ≤ C₂ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S := by
    have hφ0 : ∀ y : CRHeisenberg n, ‖schwartzEval φ y‖ ≤ S := fun y ↦ by
      have hle := norm_schwartzEval_le_seminorm φ y
      have hsup : SchwartzMap.seminorm ℂ 0 0 φ ≤ S :=
        Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ (Euc n) ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩))) φ
      exact hle.trans hsup
    have hint_lhs : Integrable
        (fun y ↦ ‖czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ)‖) μ :=
      (integrable_mul_pou W i
        ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
          (continuous_schwartzEval φ))).norm
    have hint_pou : Integrable (W.pou i) μ := by
      have hc : Integrable (fun y ↦ ((1 : ℝ) : ℂ) * (W.pou i y : ℂ)) μ :=
        integrable_mul_pou W i continuous_const
      exact hc.re.congr (.of_forall fun y ↦ by simp)
    have hpt : ∀ y : CRHeisenberg n,
        ‖czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ)‖ ≤
          (Cp * lam * S) * W.pou i y := fun y ↦ by
      by_cases hy : y ∈ Metric.ball (W.center i) (2 * r)
      · have hP : ‖czPoly n s W f i y‖ ≤ Cp * lam :=
          hCp_bnd hlam W i y (le_of_lt (Metric.mem_ball.mp hy))
        have hη : ‖(W.pou i y : ℂ)‖ = W.pou i y := by
          rw [Complex.norm_real, Real.norm_of_nonneg (W.pou_nonneg i y)]
        simp only [norm_mul, hη]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hP (hφ0 y) (norm_nonneg _) (by positivity)) (W.pou_nonneg i y)
      · rw [W.pou_eq_zero_of_notMem i hy, Complex.ofReal_zero, mul_zero, norm_zero, mul_zero]
    have hvol : ∫ y : CRHeisenberg n, W.pou i y ∂μ ≤ (2 * r) ^ homogDim n * vol1 := by
      let B := Metric.ball (W.center i) (2 * r)
      have h2r : 0 < 2 * r := mul_pos two_pos hr
      have hB_fin : μ B < ⊤ := by
        rw [haarMeasure_ball (W.center i) h2r]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono Metric.ball_subset_closedBall).trans_lt
            (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top)
      have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrableOn_const hB_fin.ne).integrable_indicator Metric.isOpen_ball.measurableSet
      calc ∫ y, W.pou i y ∂μ
          ≤ ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂μ :=
            integral_mono hint_pou hint_ind fun y ↦ by
              by_cases hy : y ∈ B
              · simp only [Set.indicator_of_mem hy]; exact W.pou_le_one i y
              · simp only [Set.indicator_of_notMem hy, W.pou_eq_zero_of_notMem i hy]; rfl
        _ = (μ B).toReal := by
            rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
              Measure.real]
        _ = (2 * r) ^ homogDim n * vol1 := by
            rw [haarMeasure_ball (W.center i) h2r, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (pow_nonneg h2r.le _)]
    have hR4 : (1 : ℝ) ≤ R₀ ^ (4 * N) := one_le_pow₀ hR₀
    calc ‖∫ y, czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ) ∂μ‖
        ≤ ∫ y, ‖czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Cp * lam * S) * W.pou i y ∂μ :=
          integral_mono hint_lhs (hint_pou.const_mul _) hpt
      _ = (Cp * lam * S) * ∫ y, W.pou i y ∂μ := integral_const_mul _ _
      _ ≤ (Cp * lam * S) * ((2 * r) ^ homogDim n * vol1) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = C₂ * 1 * lam * r ^ homogDim n * S := by rw [mul_pow]; dsimp [C₂]; ring
      _ ≤ C₂ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S := by
          have hnn : 0 ≤ C₂ * lam * r ^ homogDim n * S := by dsimp [C₂]; positivity
          nlinarith
  rw [czBadPiece_apply]
  calc ‖f (schwartzMulPouCLM W i φ) -
          ∫ y, czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ) ∂μ‖
      ≤ ‖f (schwartzMulPouCLM W i φ)‖ +
          ‖∫ y, czPoly n s W f i y * schwartzEval φ y * (W.pou i y : ℂ) ∂μ‖ := norm_sub_le _ _
    _ ≤ C₁ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S +
          C₂ * R₀ ^ (4 * N) * lam * r ^ homogDim n * S := add_le_add hterm1 hterm2
    _ = (C₁ + C₂) * R₀ ^ (4 * N) * lam * r ^ homogDim n * S := by ring

/-- Taylor-improved pairing bound for `czBadPiece n s W f i φ` when `W.radius i ≤ 1 / 2`:
`‖b_i φ‖ ≤ C * λ * r_i ^ (Q + s + 1) * sup_{Iic (2(N+s+1), 2(N+s+1))} seminorm(φ)`. -/
theorem exists_norm_czBadPiece_le_radius_pow_taylor (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx),
          W.radius i ≤ 1 / 2 → ∀ φ : SchwartzSpace n,
            ‖czBadPiece n s W f i φ‖ ≤
              C * lam * (W.radius i) ^ (homogDim n + s + 1) *
                (Finset.Iic (2 * (N + s + 1), 2 * (N + s + 1))).sup
                  (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ := by
  obtain ⟨Ctay, hCtay, htay⟩ := exists_iteratedFDeriv_taylorRem_dilation_bound n s N
  obtain ⟨Cp, hCp, hCp_bnd⟩ := exists_czPoly_norm_bound n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  let M₀ : ℕ := N + s + 1
  let vol1 : ℝ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
    (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  let K₁ : ℝ := (2 * n + 2 : ℝ) ^ M₀ * (3 : ℝ) ^ (2 * M₀) * (4 : ℝ) ^ (2 * M₀)
  let C₁ : ℝ := Crec * ((2 : ℝ) ^ N * (Ctay * K₁) * Cpou)
  let C₂ : ℝ := Cp * (Ctay * K₁) * ((2 : ℝ) ^ homogDim n * vol1)
  refine ⟨C₁ + C₂, by
    have : 0 < C₁ := by dsimp [C₁, K₁]; positivity
    have : 0 ≤ C₂ := by dsimp [C₂, K₁]; positivity
    linarith, fun {f} {lam} hlam W i hr_half φ ↦ ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  let S := (Finset.Iic (2 * M₀, 2 * M₀)).sup (schwartzSeminormFamily ℂ (Euc n) ℂ) φ
  have hS_nn : 0 ≤ S := apply_nonneg _ _
  have hsn : heisenbergSchwartzNorm n (2 * M₀) φ ≤ (4 : ℝ) ^ (2 * M₀) * S :=
    heisenbergSchwartzNorm_le_finset_sup n (2 * M₀) φ
  let F : CRHeisenberg n → ℂ := fun u ↦ schwartzEval φ (W.center i * u)
  have hF_comp : F ∘ (euclidCoords n).symm =
      fun v : Euc n ↦ (φ : Euc n → ℂ) (leftMulCLM (W.center i) v + euclidCoords n (W.center i)) :=
        by
    funext v; simp only [Function.comp_apply, F, schwartzEval_def]
    congr 1; rw [euclidCoords_mul_left, (euclidCoords n).apply_symm_apply]
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (F ∘ (euclidCoords n).symm) := by
    rw [hF_comp]; exact (φ.smooth ⊤).comp ((leftMulCLM (W.center i)).contDiff.add contDiff_const)
  have hF_bnd : ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 → ∀ m ≤ M₀,
      ‖iteratedFDeriv ℝ m (F ∘ (euclidCoords n).symm) (euclidCoords n w)‖ ≤ K₁ * S := by
    intro w hw m hm
    rw [hF_comp]
    have h1 := norm_iteratedFDeriv_comp_affine_le (φ.smooth ⊤) (leftMulCLM (W.center i))
      (euclidCoords n (W.center i)) m (euclidCoords n w)
    let y : CRHeisenberg n := W.center i * w
    have hpt : leftMulCLM (W.center i) (euclidCoords n w) + euclidCoords n (W.center i) =
        euclidCoords n y := (euclidCoords_mul_left (W.center i) w).symm
    rw [hpt] at h1
    have hy_rel : 1 + koranyiNorm (W.center i) ≤ 3 * (1 + koranyiNorm y) := by
      have hmul : W.center i = y * w⁻¹ := by simp [y]
      have htri : koranyiNorm (W.center i) ≤ koranyiNorm y + 2 := by
        calc koranyiNorm (W.center i)
            = koranyiNorm (y * w⁻¹) := by rw [hmul]
          _ ≤ koranyiNorm y + koranyiNorm w⁻¹ := koranyiNorm_mul_le _ _
          _ = koranyiNorm y + koranyiNorm w := by rw [koranyiNorm_inv]
          _ ≤ koranyiNorm y + 2 := by linarith
      linarith [koranyiNorm_nonneg y]
    have hL_le : ‖leftMulCLM (W.center i)‖ ≤
        (2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 := by
      refine (norm_leftMulCLM_le (W.center i)).trans ?_
      have hk : (0 : ℝ) ≤ koranyiNorm (W.center i) := koranyiNorm_nonneg _
      have hsq : (1 + koranyiNorm (W.center i)) ≤ (1 + koranyiNorm (W.center i)) ^ 2 := by nlinarith
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hbase_ge1 : (1 : ℝ) ≤ (2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2 := by
      have ha : (1 : ℝ) ≤ 2 * n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hb : (1 : ℝ) ≤ (1 + koranyiNorm (W.center i)) ^ 2 :=
        one_le_pow₀ (by linarith [koranyiNorm_nonneg (W.center i)])
      nlinarith
    have hLm : ‖leftMulCLM (W.center i)‖ ^ m ≤
        (2 * n + 2 : ℝ) ^ M₀ * (3 : ℝ) ^ (2 * M₀) * (1 + koranyiNorm y) ^ (2 * M₀) := by
      calc ‖leftMulCLM (W.center i)‖ ^ m
          ≤ ((2 * n + 2 : ℝ) * (1 + koranyiNorm (W.center i)) ^ 2) ^ M₀ :=
            (pow_le_pow_left₀ (norm_nonneg _) hL_le m).trans (pow_le_pow_right₀ hbase_ge1 hm)
        _ = (2 * n + 2 : ℝ) ^ M₀ * (1 + koranyiNorm (W.center i)) ^ (2 * M₀) := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (2 * n + 2 : ℝ) ^ M₀ * (3 * (1 + koranyiNorm y)) ^ (2 * M₀) := by
            gcongr; linarith [koranyiNorm_nonneg (W.center i)]
        _ = (2 * n + 2 : ℝ) ^ M₀ * (3 : ℝ) ^ (2 * M₀) * (1 + koranyiNorm y) ^ (2 * M₀) := by
            rw [mul_pow]; ring
    have hφ_le : (1 + koranyiNorm y) ^ (2 * M₀) *
        ‖iteratedFDeriv ℝ m (φ : Euc n → ℂ) (euclidCoords n y)‖ ≤ (4 : ℝ) ^ (2 * M₀) * S := by
      have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
        funext (schwartzEval_comp_euclidCoords_symm φ)
      have hle := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm
        (show m ≤ 2 * M₀ by omega) φ y
      rw [hfun] at hle
      exact hle.trans hsn
    calc ‖iteratedFDeriv ℝ m (fun v ↦
            (φ : Euc n → ℂ) (leftMulCLM (W.center i) v + euclidCoords n (W.center i)))
            (euclidCoords n w)‖
        ≤ ‖iteratedFDeriv ℝ m (φ : Euc n → ℂ) (euclidCoords n y)‖ *
            ‖leftMulCLM (W.center i)‖ ^ m := h1
      _ ≤ ‖iteratedFDeriv ℝ m (φ : Euc n → ℂ) (euclidCoords n y)‖ *
            ((2 * n + 2 : ℝ) ^ M₀ * (3 : ℝ) ^ (2 * M₀) * (1 + koranyiNorm y) ^ (2 * M₀)) :=
          mul_le_mul_of_nonneg_left hLm (norm_nonneg _)
      _ = (2 * n + 2 : ℝ) ^ M₀ * (3 : ℝ) ^ (2 * M₀) *
            ((1 + koranyiNorm y) ^ (2 * M₀) *
              ‖iteratedFDeriv ℝ m (φ : Euc n → ℂ) (euclidCoords n y)‖) := by ring
      _ ≤ (2 * n + 2 : ℝ) ^ M₀ * (3 : ℝ) ^ (2 * M₀) * ((4 : ℝ) ^ (2 * M₀) * S) := by gcongr
      _ = K₁ * S := by dsimp [K₁]; ring
  let Q_T : CRHeisenberg n → ℂ := fun y ↦ homogTaylorPolyAtOne s F ((W.center i)⁻¹ * y)
  have hQ_T_mem : Q_T ∈ homogPolySubmodule n s :=
    leftTranslate_mem_homogPolySubmodule (homogTaylorPolyAtOne_mem s F) (W.center i)⁻¹
  rw [czBadPiece_sub_poly n s W f i φ hQ_T_mem]
  let g : Euc n → ℂ := fun v ↦
    schwartzEval φ (W.center i * dilation r ((euclidCoords n).symm v)) -
      Q_T (W.center i * dilation r ((euclidCoords n).symm v))
  have hg_eq : g =
      (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation r) ∘ (euclidCoords n).symm) := by
    funext v; simp [g, F, Q_T]
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [hg_eq]
    have hsub_cd : ContDiff ℝ (⊤ : ℕ∞)
        ((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ (euclidCoords n).symm) :=
      hF_cd.sub (contDiff_of_mem_homogPolySubmodule (homogTaylorPolyAtOne_mem s F))
    have hcomp : (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation r) ∘
          (euclidCoords n).symm) =
        ((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ (euclidCoords n).symm) ∘
          dilationCLM n r := by
      funext v; simp only [Function.comp_apply]
      have h1 : dilation r ((euclidCoords n).symm v) =
          (euclidCoords n).symm (dilationCLM n r v) := by
        apply (euclidCoords n).injective
        rw [euclidCoords_dilation, (euclidCoords n).apply_symm_apply,
          (euclidCoords n).apply_symm_apply]
      rw [h1]
    rw [hcomp]; exact hsub_cd.comp (dilationCLM n r).contDiff
  have hg_bnd : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
      ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖ ≤ Ctay * (K₁ * S) * r ^ (s + 1) := by
    intro k hk w hw
    rw [hg_eq]
    exact htay F (K₁ * S) (by dsimp [K₁]; positivity) (hF_cd.of_le (by simp)) hF_bnd hr hr_half
      w hw k hk
  obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i
  have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
    not_lt.mp (mem_grandLevelSet_iff.not.mp hx_star_not)
  let ψ_rem : SchwartzSpace n :=
    schwartzMulPou W i (fun y ↦ schwartzEval φ y - Q_T y)
      ((by
        have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
          funext (schwartzEval_comp_euclidCoords_symm φ)
        exact (hfun ▸ φ.smooth ⊤).sub (contDiff_of_mem_homogPolySubmodule hQ_T_mem)))
  have hsupp : ∀ y : CRHeisenberg n, 2 * r ≤ dist y (W.center i) →
      schwartzEval ψ_rem y = 0 := fun y hy ↦ by
    rw [schwartzEval_schwartzMulPou,
      W.pou_eq_zero_of_notMem i (by simpa [Metric.mem_ball, not_lt] using hy),
      Complex.ofReal_zero, mul_zero]
  have hrem_eq : (fun v : Euc n ↦
        schwartzEval ψ_rem (W.center i * dilation r ((euclidCoords n).symm v))) =
      fun v : Euc n ↦ g v * (W.rescaledPou i ((euclidCoords n).symm v) : ℂ) := by
    funext v; simp only [ψ_rem, schwartzEval_schwartzMulPou, g]; rw [W.rescaledPou_def]
  have hsn_rem := hrec (W.center i) x_star hr hx_star_dist ψ_rem hsupp
    (B := (2 : ℝ) ^ N * (Ctay * (K₁ * S) * r ^ (s + 1)) * Cpou) (by dsimp [K₁]; positivity)
    (fun k hk w hw ↦ by
      rw [hrem_eq]
      exact norm_iteratedFDeriv_prod_pou_le W i hg_cd (by dsimp [K₁]; positivity) hCpou.le hg_bnd
        (hpou _ W i) hk w hw)
  have hterm1 : ‖f ψ_rem‖ ≤ C₁ * lam * r ^ (homogDim n + s + 1) * S := by
    have hpair := enorm_apply_le_grandMaximalFn N f x_star hr ψ_rem
    have hpow : r ^ homogDim n * r ^ (s + 1) = r ^ (homogDim n + s + 1) := by
      rw [← pow_add]; congr 1
    have hle_e : ‖f ψ_rem‖ₑ ≤ ENNReal.ofReal (C₁ * lam * r ^ (homogDim n + s + 1) * S) := by
      calc ‖f ψ_rem‖ₑ
          ≤ ENNReal.ofReal (r ^ homogDim n *
              heisenbergSchwartzNorm n N (recenterSchwartz x_star hr ψ_rem)) *
              grandMaximalFn n N f x_star := hpair
        _ ≤ ENNReal.ofReal (r ^ homogDim n *
              (Crec * ((2 : ℝ) ^ N * (Ctay * (K₁ * S) * r ^ (s + 1)) * Cpou))) *
              ENNReal.ofReal lam := by gcongr
        _ = ENNReal.ofReal (C₁ * lam * (r ^ homogDim n * r ^ (s + 1)) * S) := by
            rw [← ENNReal.ofReal_mul (by dsimp [K₁]; positivity)]
            congr 1; dsimp [C₁]; ring
        _ = ENNReal.ofReal (C₁ * lam * r ^ (homogDim n + s + 1) * S) := by rw [hpow]
    rw [← ofReal_norm] at hle_e
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [C₁, K₁]; positivity)).mp hle_e
  have hterm2 : ‖∫ y : CRHeisenberg n,
        czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖ ≤
      C₂ * lam * r ^ (homogDim n + s + 1) * S := by
    let Mrem : ℝ := Ctay * (K₁ * S) * r ^ (s + 1)
    have hint_lhs : Integrable
        (fun y ↦ ‖czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ)‖) μ :=
      (integrable_mul_pou W i
        ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
          ((continuous_schwartzEval φ).sub (continuous_of_mem_homogPolySubmodule hQ_T_mem)))).norm
    have hint_pou : Integrable (W.pou i) μ := by
      have hc : Integrable (fun y ↦ ((1 : ℝ) : ℂ) * (W.pou i y : ℂ)) μ :=
        integrable_mul_pou W i continuous_const
      exact hc.re.congr (.of_forall fun y ↦ by simp)
    have hpt : ∀ y : CRHeisenberg n,
        ‖czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ)‖ ≤
          (Cp * lam * Mrem) * W.pou i y := fun y ↦ by
      by_cases hy : y ∈ Metric.ball (W.center i) (2 * r)
      · have hP : ‖czPoly n s W f i y‖ ≤ Cp * lam :=
          hCp_bnd hlam W i y (le_of_lt (Metric.mem_ball.mp hy))
        let w : CRHeisenberg n := dilation r⁻¹ ((W.center i)⁻¹ * y)
        have hw_norm : koranyiNorm w ≤ 2 := by
          rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
          have hd : koranyiNorm ((W.center i)⁻¹ * y) < 2 * r := by
            have h1 := Metric.mem_ball.mp hy; rwa [dist_comm, dist_def] at h1
          calc r⁻¹ * koranyiNorm ((W.center i)⁻¹ * y)
              ≤ r⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left hd.le (inv_nonneg.mpr hr.le)
            _ = 2 := by field_simp [hr.ne']
        have hw_eq : W.center i * dilation r w = y := by
          simp [w, dilation_dilation, mul_inv_cancel₀ hr.ne']
        have hrem0 : ‖schwartzEval φ y - Q_T y‖ ≤ Mrem := by
          have h0 := hg_bnd 0 (Nat.zero_le N) w hw_norm
          rw [norm_iteratedFDeriv_zero] at h0
          dsimp only [g] at h0
          rw [(euclidCoords n).symm_apply_apply, hw_eq] at h0
          exact h0
        have hη : ‖(W.pou i y : ℂ)‖ = W.pou i y := by
          rw [Complex.norm_real, Real.norm_of_nonneg (W.pou_nonneg i y)]
        simp only [norm_mul, hη]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hP hrem0 (norm_nonneg _) (by positivity)) (W.pou_nonneg i y)
      · rw [W.pou_eq_zero_of_notMem i hy, Complex.ofReal_zero, mul_zero, norm_zero, mul_zero]
    have hvol : ∫ y : CRHeisenberg n, W.pou i y ∂μ ≤ (2 * r) ^ homogDim n * vol1 := by
      let B := Metric.ball (W.center i) (2 * r)
      have h2r : 0 < 2 * r := mul_pos two_pos hr
      have hB_fin : μ B < ⊤ := by
        rw [haarMeasure_ball (W.center i) h2r]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono Metric.ball_subset_closedBall).trans_lt
            (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top)
      have hint_ind : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrableOn_const hB_fin.ne).integrable_indicator Metric.isOpen_ball.measurableSet
      calc ∫ y, W.pou i y ∂μ
          ≤ ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂μ :=
            integral_mono hint_pou hint_ind fun y ↦ by
              by_cases hy : y ∈ B
              · simp only [Set.indicator_of_mem hy]; exact W.pou_le_one i y
              · simp only [Set.indicator_of_notMem hy, W.pou_eq_zero_of_notMem i hy]; rfl
        _ = (μ B).toReal := by
            rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
              Measure.real]
        _ = (2 * r) ^ homogDim n * vol1 := by
            rw [haarMeasure_ball (W.center i) h2r, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (pow_nonneg h2r.le _)]
    have hpow : r ^ homogDim n * r ^ (s + 1) = r ^ (homogDim n + s + 1) := by
      rw [← pow_add]; congr 1
    calc ‖∫ y, czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖
        ≤ ∫ y, ‖czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Cp * lam * Mrem) * W.pou i y ∂μ :=
          integral_mono hint_lhs (hint_pou.const_mul _) hpt
      _ = (Cp * lam * Mrem) * ∫ y, W.pou i y ∂μ := integral_const_mul _ _
      _ ≤ (Cp * lam * Mrem) * ((2 * r) ^ homogDim n * vol1) :=
          mul_le_mul_of_nonneg_left hvol (by dsimp [Mrem, K₁]; positivity)
      _ = C₂ * lam * (r ^ homogDim n * r ^ (s + 1)) * S := by
          rw [mul_pow]; dsimp [C₂, Mrem]; ring
      _ = C₂ * lam * r ^ (homogDim n + s + 1) * S := by rw [hpow]
  calc ‖f ψ_rem - ∫ y, czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖
      ≤ ‖f ψ_rem‖ +
          ‖∫ y, czPoly n s W f i y * (schwartzEval φ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖ :=
        norm_sub_le _ _
    _ ≤ C₁ * lam * r ^ (homogDim n + s + 1) * S + C₂ * lam * r ^ (homogDim n + s + 1) * S :=
        add_le_add hterm1 hterm2
    _ = (C₁ + C₂) * lam * r ^ (homogDim n + s + 1) * S := by ring

/-- Summability and volume bound for `i ↦ W.radius i ^ homogDim n` when `μ Ω < ⊤`. -/
theorem summable_radius_pow_of_measure_lt_top {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω)
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω < ⊤) :
    Summable (fun i : W.idx ↦ (W.radius i) ^ homogDim n) ∧
      ∑' i : W.idx, (W.radius i) ^ homogDim n ≤
        ((4 : ℝ) ^ homogDim n /
          (HomogeneousGroup.haarMeasure (CRHeisenberg n)
            (Metric.ball (1 : CRHeisenberg n) 1)).toReal) *
          (HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω).toReal := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let vol1 : ℝ := (μ (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have h1pos : 0 < μ (Metric.ball (1 : CRHeisenberg n) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨1, Metric.mem_ball_self zero_lt_one⟩
  have h1top : μ (Metric.ball (1 : CRHeisenberg n) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top
  have hvol1_pos : 0 < vol1 := ENNReal.toReal_pos h1pos.ne' h1top.ne
  have hsum_e := W.tsum_measure_ball_le
  have hterm : ∀ i : W.idx,
      μ (Metric.ball (W.center i) (W.radius i)) =
        ENNReal.ofReal ((W.radius i) ^ homogDim n * vol1) := fun i ↦ by
    rw [haarMeasure_ball (W.center i) (W.radius_pos i),
      ENNReal.ofReal_mul (pow_nonneg (W.radius_pos i).le _),
      ENNReal.ofReal_toReal h1top.ne]
  have hsumm_mul : Summable (fun i : W.idx ↦ (W.radius i) ^ homogDim n * vol1) := by
    refine summable_of_sum_le
      (fun i ↦ mul_nonneg (pow_nonneg (W.radius_pos i).le _) hvol1_pos.le)
      (c := (4 : ℝ) ^ homogDim n * (μ Ω).toReal) fun F ↦ ?_
    have hF_e : ENNReal.ofReal (∑ i ∈ F, (W.radius i) ^ homogDim n * vol1) ≤
        ENNReal.ofReal ((4 : ℝ) ^ homogDim n * (μ Ω).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun i _ ↦ mul_nonneg (pow_nonneg (W.radius_pos i).le _) hvol1_pos.le),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hΩ.ne]
      calc ∑ i ∈ F, ENNReal.ofReal ((W.radius i) ^ homogDim n * vol1)
          = ∑ i ∈ F, μ (Metric.ball (W.center i) (W.radius i)) := by simp_rw [← hterm]
        _ ≤ ∑' i : W.idx, μ (Metric.ball (W.center i) (W.radius i)) := sum_le_tsum F
        _ ≤ ENNReal.ofReal ((4 : ℝ) ^ homogDim n) * μ Ω := hsum_e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hF_e
  have hsumm : Summable (fun i : W.idx ↦ (W.radius i) ^ homogDim n) := by
    simpa [mul_inv_cancel_right₀ hvol1_pos.ne'] using hsumm_mul.mul_right vol1⁻¹
  refine ⟨hsumm, ?_⟩
  have htsum_le : ∑' i : W.idx, (W.radius i) ^ homogDim n * vol1 ≤
      (4 : ℝ) ^ homogDim n * (μ Ω).toReal := by
    have hle_e : ENNReal.ofReal (∑' i : W.idx, (W.radius i) ^ homogDim n * vol1) ≤
        ENNReal.ofReal ((4 : ℝ) ^ homogDim n * (μ Ω).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun i ↦ mul_nonneg (pow_nonneg (W.radius_pos i).le _) hvol1_pos.le) hsumm_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hΩ.ne]
      simp_rw [← hterm]; exact hsum_e
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_e
  rw [tsum_mul_right] at htsum_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hvol1_pos]
  exact htsum_le

/-- Uniform upper bound on every Whitney radius `W.radius i` when `μ Ω < ⊤`. -/
theorem radius_le_of_measure_lt_top {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω)
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω < ⊤) (i : W.idx) :
    W.radius i ≤
      (((4 : ℝ) ^ homogDim n /
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.ball (1 : CRHeisenberg n) 1)).toReal) *
        (HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω).toReal) ^
          (1 / (homogDim n : ℝ)) := by
  obtain ⟨hsumm, hle⟩ := summable_radius_pow_of_measure_lt_top W hΩ
  have hQ_pos : (0 : ℝ) < (homogDim n : ℝ) := by rw [homogDim]; positivity
  have hi_le : (W.radius i) ^ homogDim n ≤
      ((4 : ℝ) ^ homogDim n /
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)
          (Metric.ball (1 : CRHeisenberg n) 1)).toReal) *
        (HomogeneousGroup.haarMeasure (CRHeisenberg n) Ω).toReal :=
    (Summable.le_tsum hsumm i fun j _ ↦ pow_nonneg (W.radius_pos j).le _).trans hle
  have hpow := Real.rpow_le_rpow (pow_nonneg (W.radius_pos i).le _) hi_le (by positivity :
    0 ≤ 1 / (homogDim n : ℝ))
  rwa [← Real.rpow_natCast (W.radius i) (homogDim n),
    ← Real.rpow_mul (W.radius_pos i).le, mul_one_div_cancel hQ_pos.ne', Real.rpow_one] at hpow

/-- Absolute summability of `i ↦ czBadPiece n s W f i φ` when `μ (grandLevelSet n N f lam) < ⊤`. -/
theorem summable_norm_czBadPiece (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
    (φ : SchwartzSpace n) :
    Summable (fun i : W.idx ↦ ‖czBadPiece n s W f i φ‖) := by
  obtain ⟨C, hC, hC_bnd⟩ := exists_norm_czBadPiece_le_radius_pow n s N
  obtain ⟨hsumm, _⟩ := summable_radius_pow_of_measure_lt_top W hΩ
  let R₀ : ℝ := max 1
    ((((4 : ℝ) ^ homogDim n /
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) 1)).toReal) *
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (grandLevelSet n N f lam)).toReal) ^ (1 / (homogDim n : ℝ)))
  let S := (Finset.Iic (2 * N, 2 * N)).sup (schwartzSeminormFamily ℂ (Euc n) ℂ) φ
  have hmaj : Summable (fun i : W.idx ↦
      (C * R₀ ^ (4 * N) * lam * S) * (W.radius i) ^ homogDim n) :=
    hsumm.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hmaj
  have h1 := hC_bnd hlam W i (le_max_left 1 _)
    ((radius_le_of_measure_lt_top W hΩ i).trans (le_max_right 1 _)) φ
  linarith [show C * R₀ ^ (4 * N) * lam * (W.radius i) ^ homogDim n * S =
    C * R₀ ^ (4 * N) * lam * S * (W.radius i) ^ homogDim n by ring]

/-- The total Calderón–Zygmund bad distribution $b = \sum_{i \in I} b_i \in
  \mathcal{S}'(\mathbb{H}^n)$
when $V(\Omega_\lambda) < \infty$. -/
def czBadSum (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤) :
    TemperedDist n :=
  let hC_ex := exists_norm_czBadPiece_le_radius_pow n s N
  let C := hC_ex.choose
  let R₀ : ℝ := max 1
    ((((4 : ℝ) ^ homogDim n /
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (Metric.ball (1 : CRHeisenberg n) 1)).toReal) *
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)
        (grandLevelSet n N f lam)).toReal) ^ (1 / (homogDim n : ℝ)))
  let Msum : ℝ := ∑' i : W.idx, (W.radius i) ^ homogDim n
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) (SchwartzSpace n) ℂ <|
    SchwartzMap.mkCLMtoNormedSpace
      (fun φ : SchwartzSpace n ↦ ∑' i : W.idx, czBadPiece n s W f i φ)
      (fun φ ψ ↦ by
        have h1 : Summable (fun i : W.idx ↦ czBadPiece n s W f i φ) :=
          (summable_norm_czBadPiece n s N hlam W hΩ φ).of_norm
        have h2 : Summable (fun i : W.idx ↦ czBadPiece n s W f i ψ) :=
          (summable_norm_czBadPiece n s N hlam W hΩ ψ).of_norm
        simpa only [map_add] using h1.tsum_add h2)
      (fun c φ ↦ by
        simp only [map_smul, smul_eq_mul]
        exact tsum_mul_left)
      ⟨Finset.Iic (2 * N, 2 * N), C * R₀ ^ (4 * N) * lam * Msum,
        mul_nonneg (mul_nonneg (mul_nonneg hC_ex.choose_spec.1.le
          (pow_nonneg (zero_le_one.trans (le_max_left (1 : ℝ) _)) _)) hlam.le)
          (tsum_nonneg fun i ↦ pow_nonneg (W.radius_pos i).le _),
        fun φ ↦ by
          have hsumm_norm := summable_norm_czBadPiece n s N hlam W hΩ φ
          have hsumm_r := (summable_radius_pow_of_measure_lt_top W hΩ).1
          let S := (Finset.Iic (2 * N, 2 * N)).sup (schwartzSeminormFamily ℂ (Euc n) ℂ) φ
          have hle_pt : ∀ i : W.idx, ‖czBadPiece n s W f i φ‖ ≤
              (C * R₀ ^ (4 * N) * lam * S) * (W.radius i) ^ homogDim n := fun i ↦ by
            have h1 := hC_ex.choose_spec.2 hlam W i (le_max_left 1 _)
              ((radius_le_of_measure_lt_top W hΩ i).trans (le_max_right 1 _)) φ
            linarith [show C * R₀ ^ (4 * N) * lam * (W.radius i) ^ homogDim n * S =
              C * R₀ ^ (4 * N) * lam * S * (W.radius i) ^ homogDim n by ring]
          calc ‖∑' i : W.idx, czBadPiece n s W f i φ‖
              ≤ ∑' i : W.idx, ‖czBadPiece n s W f i φ‖ := norm_tsum_le_tsum_norm hsumm_norm
            _ ≤ ∑' i : W.idx, (C * R₀ ^ (4 * N) * lam * S) * (W.radius i) ^ homogDim n :=
                hsumm_norm.tsum_le_tsum hle_pt (hsumm_r.mul_left _)
            _ = (C * R₀ ^ (4 * N) * lam * S) * Msum := tsum_mul_left
            _ = C * R₀ ^ (4 * N) * lam * Msum * S := by ring⟩

theorem czBadSum_apply (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤)
    (φ : SchwartzSpace n) :
    czBadSum n s N hlam W hΩ φ = ∑' i : W.idx, czBadPiece n s W f i φ := by
  unfold czBadSum; rfl

/-- Unconditional convergence of `∑ i, czBadPiece n s W f i = czBadSum n s N hlam W hΩ` in
`TemperedDist n`. -/
theorem hasSum_czBadPiece (n s N : ℕ) {f : TemperedDist n} {lam : ℝ} (hlam : 0 < lam)
    (W : WhitneyCover n (grandLevelSet n N f lam))
    (hΩ : HomogeneousGroup.haarMeasure (CRHeisenberg n) (grandLevelSet n N f lam) < ⊤) :
    HasSum (fun i : W.idx ↦ czBadPiece n s W f i) (czBadSum n s N hlam W hΩ) := by
  rw [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro φ
  rw [czBadSum_apply]
  have hsum : HasSum (fun i : W.idx ↦ czBadPiece n s W f i φ)
      (∑' i : W.idx, czBadPiece n s W f i φ) :=
    (summable_norm_czBadPiece n s N hlam W hΩ φ).of_norm.hasSum
  have heq : (fun F : Finset W.idx ↦ (∑ i ∈ F, czBadPiece n s W f i) φ) =
      fun F : Finset W.idx ↦ ∑ i ∈ F, czBadPiece n s W f i φ := by
    funext F
    exact map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ)
      (fun i ↦ czBadPiece n s W f i) F
  rw [heq]
  exact hsum

end BadSum

end PaperLib.CRHeisenberg
