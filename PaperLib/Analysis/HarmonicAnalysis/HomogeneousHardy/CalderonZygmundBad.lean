module

public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.CalderonZygmundCross
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Calderón–Zygmund Bad Pieces and Pointwise Radial Maximal Bounds on $\mathbb{H}^n$

This module constructs the local bad distributions $b_i \in \mathcal{S}'(\mathbb{H}^n)$ and proves
their pointwise near-ball and far-ball radial maximal bounds in the Calderón–Zygmund decomposition
of $H^p(\mathbb{H}^n)$ (Folland–Stein 1982, Theorem 3.30, pp. 104–114):

1. `PaperLib.CRHeisenberg.czBadPiece`: $b_i(\varphi) = f(\varphi\eta_i) - \int P_i\varphi\eta_i\,dV$
   with moment cancellation `PaperLib.CRHeisenberg.czBadPiece_sub_poly`.
2. `PaperLib.CRHeisenberg.exists_norm_distConv_czBadPiece_le_of_three_radius_lt` and
   `PaperLib.CRHeisenberg.exists_radialMaximalFn_czBadPiece_near`: for $x \in B(x_i, 4 r_i)$,
   $|(b_i * \Phi_t)(x)| \le C\,\lambda$ when $t > 3 r_i$ and
   $M_\Phi b_i(x) \le C\,M_N f(x) + C\,\lambda$.
3. `PaperLib.CRHeisenberg.exists_radialMaximalFn_czBadPiece_far`: for $x \notin B(x_i, 4 r_i)$,
   $M_\Phi b_i(x) \le C\,\lambda\,(r_i / (r_i + d(x, x_i)))^{Q + s + 1}$.

## References

* G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes,
  Vol. 28, Princeton University Press, Princeton, NJ, 1982, Chapter 3, Theorem 3.30, pp. 104–114.
  ISBN: 978-0-691-08295-0; DOI: `10.1515/9780691222455`.

## Tags

Heisenberg group, Hardy space, Calderon-Zygmund decomposition, bad distribution,
radial maximal function
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

private lemma euclidCoords_inv {n : ℕ} (u : CRHeisenberg n) :
    euclidCoords n u⁻¹ = -euclidCoords n u := by
  ext i; simp only [euclidCoords_apply, PiLp.neg_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coords_re]
  · simp [coords_im]
  · rw [coords_vert, coords_vert]; rfl

/-! ### 1. Definition and Moment Cancellation of Bad Pieces -/

section BadPieceDef

/-- Continuous linear map on `SchwartzSpace n` multiplying by the smooth Whitney partition-of-unity
function `W.pou i`. -/
def schwartzMulPouCLM {n : ℕ} {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) (i : W.idx) :
    SchwartzSpace n →L[ℂ] SchwartzSpace n :=
  SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ)
    (schwartzMulPou W i (fun _ ↦ (1 : ℂ)) contDiff_const)

theorem schwartzEval_schwartzMulPouCLM {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i : W.idx) (φ : SchwartzSpace n) (x : CRHeisenberg n) :
    schwartzEval (schwartzMulPouCLM W i φ) x = schwartzEval φ x * (W.pou i x : ℂ) := by
  unfold schwartzMulPouCLM
  rw [schwartzEval_def, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, ← schwartzEval_def, ← schwartzEval_def, schwartzEval_schwartzMulPou, one_mul,
    mul_comm]

theorem schwartzMulPouCLM_eq_schwartzMulPou {n : ℕ} {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (i : W.idx) (φ : SchwartzSpace n) :
    schwartzMulPouCLM W i φ =
      schwartzMulPou W i (schwartzEval φ)
        (by
          have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
            funext (schwartzEval_comp_euclidCoords_symm φ)
          rw [hfun]; exact φ.smooth ⊤) := by
  apply schwartzEval_injective; funext x
  rw [schwartzEval_schwartzMulPouCLM, schwartzEval_schwartzMulPou]

/-- The $i$-th local Calderón–Zygmund bad distribution
$b_i(\varphi) = f(\varphi \eta_i) - \int P_i \varphi \eta_i\,dV$. -/
def czBadPiece (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (f : TemperedDist n) (i : W.idx) : TemperedDist n :=
  PointwiseConvergenceCLM.precomp (𝕜₃ := ℂ) ℂ (schwartzMulPouCLM W i) f -
  toTemperedDistOfIntegrable (fun x ↦ czPoly n s W f i x * (W.pou i x : ℂ))
    (integrable_mul_pou W i (continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)))

theorem czBadPiece_apply (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (f : TemperedDist n) (i : W.idx) (φ : SchwartzSpace n) :
    czBadPiece n s W f i φ =
      f (schwartzMulPouCLM W i φ) -
        ∫ x : CRHeisenberg n,
          czPoly n s W f i x * schwartzEval φ x * (W.pou i x : ℂ)
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  unfold czBadPiece
  rw [sub_apply]
  change f (schwartzMulPouCLM W i φ) -
    toTemperedDistOfIntegrable (fun x ↦ czPoly n s W f i x * (W.pou i x : ℂ)) _ φ = _
  rw [toTemperedDistOfIntegrable_apply]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- **Moment cancellation**: subtracting any polynomial $Q \in \mathcal{P}_s(\mathbb{H}^n)$ from
the test function $\varphi$ leaves $b_i(\varphi)$ unchanged. -/
theorem czBadPiece_sub_poly (n s : ℕ) {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω)
    (f : TemperedDist n) (i : W.idx) (φ : SchwartzSpace n)
    {Q : CRHeisenberg n → ℂ} (hQ : Q ∈ homogPolySubmodule n s) :
    czBadPiece n s W f i φ =
      f (schwartzMulPou W i (fun x ↦ schwartzEval φ x - Q x)
        ((by
          have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
            funext (schwartzEval_comp_euclidCoords_symm φ)
          exact (hfun ▸ φ.smooth ⊤).sub (contDiff_of_mem_homogPolySubmodule hQ)))) -
      ∫ x : CRHeisenberg n,
        czPoly n s W f i x * (schwartzEval φ x - Q x) * (W.pou i x : ℂ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hsch : schwartzMulPou W i (fun x ↦ schwartzEval φ x - Q x)
        ((by
          have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
            funext (schwartzEval_comp_euclidCoords_symm φ)
          exact (hfun ▸ φ.smooth ⊤).sub (contDiff_of_mem_homogPolySubmodule hQ))) =
      schwartzMulPouCLM W i φ -
        schwartzMulPou W i Q (contDiff_of_mem_homogPolySubmodule hQ) := by
    apply schwartzEval_injective; funext x
    rw [schwartzEval_schwartzMulPou, schwartzEval_sub, schwartzEval_schwartzMulPouCLM,
      schwartzEval_schwartzMulPou]
    ring
  have hint1 : Integrable (fun x ↦ czPoly n s W f i x * schwartzEval φ x * (W.pou i x : ℂ)) μ :=
    integrable_mul_pou W i
      ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
        (continuous_schwartzEval φ))
  have hint2 : Integrable (fun x ↦ czPoly n s W f i x * Q x * (W.pou i x : ℂ)) μ :=
    integrable_mul_pou W i
      ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
        (continuous_of_mem_homogPolySubmodule hQ))
  have hint_sub : ∫ x, czPoly n s W f i x * (schwartzEval φ x - Q x) * (W.pou i x : ℂ) ∂μ =
      (∫ x, czPoly n s W f i x * schwartzEval φ x * (W.pou i x : ℂ) ∂μ) -
        ∫ x, czPoly n s W f i x * Q x * (W.pou i x : ℂ) ∂μ := by
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [czBadPiece_apply, hsch, map_sub, hint_sub, integral_czPoly_mul_pou n s W f i hQ]
  ring

theorem czBadPiece_eq_zero_of_eq_zero_on_ball (n s : ℕ) {Ω : Set (CRHeisenberg n)}
    (W : WhitneyCover n Ω) (f : TemperedDist n) (i : W.idx) (φ : SchwartzSpace n)
    (hzero : ∀ x ∈ Metric.ball (W.center i) (2 * W.radius i), schwartzEval φ x = 0) :
    czBadPiece n s W f i φ = 0 := by
  rw [czBadPiece_apply]
  have hsch0 : schwartzMulPouCLM W i φ = 0 := by
    apply schwartzEval_injective; funext x
    rw [schwartzEval_schwartzMulPouCLM, schwartzEval_zero]
    by_cases hx : x ∈ Metric.ball (W.center i) (2 * W.radius i)
    · rw [hzero x hx, zero_mul]
    · rw [W.pou_eq_zero_of_notMem i hx, Complex.ofReal_zero, mul_zero]
  have hint0 : ∫ x : CRHeisenberg n,
      czPoly n s W f i x * schwartzEval φ x * (W.pou i x : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Pi.zero_apply]
    by_cases hx : x ∈ Metric.ball (W.center i) (2 * W.radius i)
    · rw [hzero x hx, mul_zero, zero_mul]
    · rw [W.pou_eq_zero_of_notMem i hx, Complex.ofReal_zero, mul_zero]
  rw [hsch0, map_zero, hint0, sub_zero]

end BadPieceDef

/-! ### 2. Auxiliary Estimates for `koranyiMollifier` and `heisenbergSchwartzNorm` -/

section AuxBounds

private lemma norm_iteratedFDeriv_le_heisenbergSchwartzNorm_zero {n : ℕ} (M : ℕ)
    (φ : SchwartzSpace n) {k : ℕ} (hk : k ≤ M) (u : CRHeisenberg n) :
    ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n u)‖ ≤
      heisenbergSchwartzNorm n M φ := by
  have h1 := mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm hk φ u
  have hge1 : (1 : ℝ) ≤ (1 + koranyiNorm u) ^ M :=
    one_le_pow₀ (by linarith [koranyiNorm_nonneg u])
  calc ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n u)‖
      = 1 * ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n u)‖ :=
        (one_mul _).symm
    _ ≤ (1 + koranyiNorm u) ^ M *
          ‖iteratedFDeriv ℝ k (schwartzEval φ ∘ (euclidCoords n).symm) (euclidCoords n u)‖ :=
        mul_le_mul_of_nonneg_right hge1 (norm_nonneg _)
    _ ≤ heisenbergSchwartzNorm n M φ := h1

/-- Uniform bound on `heisenbergSchwartzNorm n M φ` by a finite supremum of standard Euclidean
Schwartz seminorms. -/
theorem heisenbergSchwartzNorm_le_finset_sup (n M : ℕ) (φ : SchwartzSpace n) :
    heisenbergSchwartzNorm n M φ ≤
      (4 : ℝ) ^ M *
        (Finset.Iic (M, M)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (2 * n + 1))) ℂ) φ := by
  rw [heisenbergSchwartzNorm_def]
  refine ciSup_le fun k ↦ ciSup_le fun u ↦ ?_
  have hk : (k : ℕ) ≤ M := Nat.le_of_lt_succ k.isLt
  have hfun : schwartzEval φ ∘ (euclidCoords n).symm = (φ : Euc n → ℂ) :=
    funext (schwartzEval_comp_euclidCoords_symm φ)
  rw [hfun]
  have h1 : (1 + koranyiNorm u) ^ M ≤ (2 : ℝ) ^ M * (1 + ‖euclidCoords n u‖) ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg u])
      (one_add_koranyiNorm_le_two_mul_one_add_norm_euclidCoords u) M
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (M, M))
    (le_rfl : M ≤ M) hk φ (euclidCoords n u)
  calc (1 + koranyiNorm u) ^ M * ‖iteratedFDeriv ℝ (k : ℕ) (φ : Euc n → ℂ) (euclidCoords n u)‖
      ≤ ((2 : ℝ) ^ M * (1 + ‖euclidCoords n u‖) ^ M) *
          ‖iteratedFDeriv ℝ (k : ℕ) (φ : Euc n → ℂ) (euclidCoords n u)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ M * ((1 + ‖euclidCoords n u‖) ^ M *
          ‖iteratedFDeriv ℝ (k : ℕ) (φ : Euc n → ℂ) (euclidCoords n u)‖) := by ring
    _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ M *
          (Finset.Iic (M, M)).sup (schwartzSeminormFamily ℂ (Euc n) ℂ) φ) :=
        mul_le_mul_of_nonneg_left hsem (by positivity)
    _ = (4 : ℝ) ^ M * (Finset.Iic (M, M)).sup (schwartzSeminormFamily ℂ (Euc n) ℂ) φ := by
        rw [← mul_assoc, ← mul_pow]; norm_num

theorem integral_norm_schwartzConvKernel_koranyiMollifier (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x : CRHeisenberg n) :
    ∫ y : CRHeisenberg n,
        ‖schwartzEval (schwartzConvKernel (koranyiMollifier n) ht x) y‖
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 1 := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Φ := koranyiMollifier n
  have h1 : ∀ y : CRHeisenberg n,
      ‖schwartzEval (schwartzConvKernel (koranyiMollifier n) ht x) y‖ =
        t ^ (-(homogDim n : ℝ)) * (schwartzEval Φ (dilation t⁻¹ (y⁻¹ * x))).re := fun y ↦ by
    rw [schwartzEval_schwartzConvKernel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
    congr 1
    have hnn := koranyiMollifier_real_nonneg n (dilation t⁻¹ (y⁻¹ * x))
    rw [Complex.norm_def, Complex.normSq_apply, hnn.2, mul_zero, add_zero, ← sq,
      Real.sqrt_sq hnn.1]
  simp_rw [h1]
  rw [integral_const_mul]
  have hvar : ∫ y : CRHeisenberg n, (schwartzEval Φ (dilation t⁻¹ (y⁻¹ * x))).re ∂μ =
      ∫ u : CRHeisenberg n, (schwartzEval Φ (dilation t⁻¹ u)).re ∂μ := by
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := μ)
      (fun u ↦ (schwartzEval Φ (dilation t⁻¹ u)).re) x]
    exact MeasureTheory.integral_inv_eq_self (μ := μ)
      (fun u ↦ (schwartzEval Φ (dilation t⁻¹ (u * x))).re)
  rw [hvar]
  have hdil := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) (inv_pos.mpr ht)
    (fun u ↦ (schwartzEval Φ u).re)
  simp_rw [homogeneousGroup_dilation_eq (inv_pos.mpr ht).le, homDim_eq, smul_eq_mul] at hdil
  rw [hdil]
  have hrpow : t ^ (-(homogDim n : ℝ)) * (t⁻¹) ^ (-(homogDim n : ℝ)) = 1 := by
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg, ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero]
  rw [← mul_assoc, hrpow, one_mul]
  have hre : ∫ u : CRHeisenberg n, (schwartzEval Φ u).re ∂μ =
      (∫ u : CRHeisenberg n, schwartzEval Φ u ∂μ).re := by
    exact Complex.reCLM.integral_comp_comm (integrable_schwartzEval Φ)
  rw [hre, integral_koranyiMollifier n, Complex.one_re]

private lemma norm_integral_czPoly_mul_convKernel_le (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx)
          (x : CRHeisenberg n) {t : ℝ} (ht : 0 < t),
          ‖∫ y : CRHeisenberg n,
            czPoly n s W f i y *
              schwartzEval (schwartzConvKernel (koranyiMollifier n) ht x) y *
              (W.pou i y : ℂ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ ≤ C * lam := by
  obtain ⟨Cp, hCp, hCp_bnd⟩ := exists_czPoly_norm_bound n s N
  refine ⟨Cp, hCp, fun {f} {lam} hlam W i x {t} ht ↦ ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let ψ := schwartzConvKernel (koranyiMollifier n) ht x
  have hint_lhs : Integrable
      (fun y ↦ ‖czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)‖) μ :=
    (integrable_mul_pou W i
      ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
        (continuous_schwartzEval ψ))).norm
  have hint_rhs : Integrable (fun y ↦ (Cp * lam) * ‖schwartzEval ψ y‖) μ :=
    (integrable_schwartzEval ψ).norm.const_mul _
  have hpt : ∀ y : CRHeisenberg n,
      ‖czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)‖ ≤
        (Cp * lam) * ‖schwartzEval ψ y‖ := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (W.center i) (2 * W.radius i)
    · have hP : ‖czPoly n s W f i y‖ ≤ Cp * lam :=
        hCp_bnd hlam W i y (le_of_lt (Metric.mem_ball.mp hy))
      have hη : ‖(W.pou i y : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (W.pou_nonneg i y)]
        exact W.pou_le_one i y
      simp only [norm_mul]
      calc ‖czPoly n s W f i y‖ * ‖schwartzEval ψ y‖ * ‖(W.pou i y : ℂ)‖
          ≤ (Cp * lam) * ‖schwartzEval ψ y‖ * 1 := by gcongr
        _ = (Cp * lam) * ‖schwartzEval ψ y‖ := mul_one _
    · rw [W.pou_eq_zero_of_notMem i hy, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
  calc ‖∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ) ∂μ‖
      ≤ ∫ y, ‖czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, (Cp * lam) * ‖schwartzEval ψ y‖ ∂μ := integral_mono hint_lhs hint_rhs hpt
    _ = (Cp * lam) * ∫ y, ‖schwartzEval ψ y‖ ∂μ := integral_const_mul _ _
    _ = Cp * lam := by
        rw [integral_norm_schwartzConvKernel_koranyiMollifier n ht x, mul_one]

theorem norm_iteratedFDeriv_prod_pou_le {n N : ℕ}
    {Ω : Set (CRHeisenberg n)} (W : WhitneyCover n Ω) (i : W.idx)
    {g : EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {Bg Cpou : ℝ} (hBg : 0 ≤ Bg) (hCpou : 0 ≤ Cpou)
    (hg_bnd : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
      ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖ ≤ Bg)
    (hpou_bnd : ∀ m ≤ N, ∀ v : EuclideanSpace ℝ (Fin (2 * n + 1)),
      ‖iteratedFDeriv ℝ m (W.rescaledPou i ∘ (euclidCoords n).symm) v‖ ≤ Cpou)
    {k : ℕ} (hk : k ≤ N) (w : CRHeisenberg n) (hw : koranyiNorm w ≤ 2) :
    ‖iteratedFDeriv ℝ k
      (fun v : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        g v * (W.rescaledPou i ((euclidCoords n).symm v) : ℂ))
      (euclidCoords n w)‖ ≤ (2 : ℝ) ^ N * Bg * Cpou := by
  let f₂ : Euc n → ℂ := fun v ↦ (W.rescaledPou i ((euclidCoords n).symm v) : ℂ)
  have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
    Complex.ofRealCLM.contDiff.comp (W.contDiff_rescaledPou i)
  have hleib := norm_iteratedFDeriv_mul_le hg hf₂_cd (euclidCoords n w) (n := k) (by simp)
  have h2_bnd : ∀ m ≤ N, ‖iteratedFDeriv ℝ m f₂ (euclidCoords n w)‖ ≤ Cpou := fun m hm ↦ by
    have hcomp : f₂ = Complex.ofRealCLM ∘ (W.rescaledPou i ∘ (euclidCoords n).symm) := rfl
    have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    calc ‖iteratedFDeriv ℝ m f₂ (euclidCoords n w)‖
        ≤ ‖Complex.ofRealCLM‖ *
            ‖iteratedFDeriv ℝ m (W.rescaledPou i ∘ (euclidCoords n).symm)
              (euclidCoords n w)‖ := by
          rw [hcomp]
          exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
            (W.contDiff_rescaledPou i).contDiffAt (by simp)
      _ ≤ 1 * Cpou := mul_le_mul hofReal (hpou_bnd m hm _) (norm_nonneg _) zero_le_one
      _ = Cpou := one_mul _
  calc ‖iteratedFDeriv ℝ k (fun v ↦ g v * f₂ v) (euclidCoords n w)‖
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j g (euclidCoords n w)‖ *
          ‖iteratedFDeriv ℝ (k - j) f₂ (euclidCoords n w)‖ := hleib
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Bg * Cpou := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := hg_bnd j (hj_le.trans hk) w hw
        have h2 := h2_bnd (k - j) (by omega)
        have hmul := mul_le_mul h1 h2 (norm_nonneg _) hBg
        have hch : (0 : ℝ) ≤ (k.choose j : ℝ) := Nat.cast_nonneg _
        nlinarith
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * (Bg * Cpou) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (2 : ℝ) ^ k * (Bg * Cpou) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ N * (Bg * Cpou) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hBg hCpou)
    _ = (2 : ℝ) ^ N * Bg * Cpou := by ring

end AuxBounds

/-! ### 3. Pointwise Near and Far Radial Maximal Bounds for `czBadPiece` -/

section RadialMaximalBounds

/-- **Large-scale near-ball convolution bound for a bad piece**: for $x \in B(x_i, 4 r_i)$ and
scale $t > 3 r_i$, $|(b_i * \Phi_t)(x)| \le C\,\lambda$. -/
theorem exists_norm_distConv_czBadPiece_le_of_three_radius_lt (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx) (x : CRHeisenberg n),
          x ∈ Metric.ball (W.center i) (4 * W.radius i) →
            ∀ {t : ℝ} (ht : 0 < t), 3 * W.radius i < t →
              ‖distConv (czBadPiece n s W f i) (koranyiMollifier n) ht x‖ₑ ≤
                ENNReal.ofReal (C * lam) := by
  obtain ⟨Cp, hCp, hCp_int⟩ := norm_integral_czPoly_mul_convKernel_le n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  let Φ := koranyiMollifier n
  let MΦ : ℝ := heisenbergSchwartzNorm n N Φ + 1
  have hMΦ_pos : 0 < MΦ := by dsimp [MΦ]; linarith [heisenbergSchwartzNorm_nonneg n N Φ]
  let Lbig : ℝ := 2 * (1 + 2 : ℝ)
  have hLbig_ge1 : 1 ≤ Lbig := by dsimp [Lbig]; norm_num
  let Cbig : ℝ := Crec * ((2 : ℝ) ^ N * (MΦ * Lbig ^ N) * Cpou)
  refine ⟨Cbig + Cp, by dsimp [Cbig]; positivity, fun {f} {lam} hlam W i x hx {t} ht hgt ↦ ?_⟩
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  let ψ := schwartzConvKernel Φ ht x
  rw [distConv_def, czBadPiece_apply]
  have htri : ‖f (schwartzMulPouCLM W i ψ) -
      ∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ ≤
      ‖f (schwartzMulPouCLM W i ψ)‖ₑ + ENNReal.ofReal (Cp * lam) := by
    calc ‖f (schwartzMulPouCLM W i ψ) -
            ∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ
        ≤ ‖f (schwartzMulPouCLM W i ψ)‖ₑ +
            ‖∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ := eNorm_sub_le
      _ ≤ ‖f (schwartzMulPouCLM W i ψ)‖ₑ + ENNReal.ofReal (Cp * lam) := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hCp_int hlam W i x ht)
  obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i
  have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
    not_lt.mp (mem_grandLevelSet_iff.not.mp hx_star_not)
  let c : CRHeisenberg n := dilation t⁻¹ ((W.center i)⁻¹ * x)
  have hc_norm : koranyiNorm c < 2 := by
    rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht)]
    have hd : koranyiNorm ((W.center i)⁻¹ * x) < 4 * r := by
      have h1 : dist x (W.center i) < 4 * r := Metric.mem_ball.mp hx
      rwa [dist_comm, dist_def] at h1
    calc t⁻¹ * koranyiNorm ((W.center i)⁻¹ * x)
        < t⁻¹ * (4 * r) := mul_lt_mul_of_pos_left hd (inv_pos.mpr ht)
      _ < t⁻¹ * (2 * t) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr ht)
      _ = 2 := by field_simp [ht.ne']
  let ε : ℝ := r / t
  have hε_pos : 0 < ε := div_pos hr ht
  have hε_lt : ε < 1 / 3 := by
    rw [div_lt_div_iff₀ ht (by norm_num : (0 : ℝ) < 3)]; linarith
  let L := (rightMulCLM c).comp ((dilationCLM n ε).comp (-ContinuousLinearMap.id ℝ (Euc n)))
  have hL_norm : ‖L‖ ≤ Lbig := by
    have h1 : ‖rightMulCLM c‖ ≤ 2 * (1 + 2 : ℝ) :=
      (norm_rightMulCLM_le c).trans (by linarith)
    have h2 : ‖dilationCLM n ε‖ ≤ 1 := by
      refine (norm_dilationCLM_le n ε).trans ?_
      rw [abs_of_pos hε_pos]
      exact max_le (by linarith) (by nlinarith)
    have h3 : ‖-ContinuousLinearMap.id ℝ (Euc n)‖ ≤ 1 := by
      rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
    calc ‖L‖ ≤ ‖rightMulCLM c‖ * ‖(dilationCLM n ε).comp (-ContinuousLinearMap.id ℝ (Euc n))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖rightMulCLM c‖ * (‖dilationCLM n ε‖ * ‖-ContinuousLinearMap.id ℝ (Euc n)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (2 * (1 + 2 : ℝ)) * (1 * 1) := by
          refine mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ = Lbig := by dsimp [Lbig]; ring
  let g : Euc n → ℂ := fun v ↦
    ((t ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * (Φ : Euc n → ℂ) (L v + euclidCoords n c)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.mul ((Φ.smooth ⊤).comp (L.contDiff.add contDiff_const))
  have hfun_eq : (fun v : Euc n ↦
        schwartzEval (schwartzMulPouCLM W i ψ)
          (W.center i * dilation r ((euclidCoords n).symm v))) =
      fun v : Euc n ↦ g v * (W.rescaledPou i ((euclidCoords n).symm v) : ℂ) := by
    funext v
    simp only [schwartzEval_schwartzMulPouCLM, ψ, schwartzEval_schwartzConvKernel, g]
    rw [W.rescaledPou_def]
    congr 2
    let u := (euclidCoords n).symm v
    have hcoord : L v + euclidCoords n c = euclidCoords n (dilation ε u⁻¹ * c) := by
      rw [euclidCoords_mul_right, euclidCoords_dilation ε u⁻¹, euclidCoords_inv]
      simp only [L, u, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, (euclidCoords n).apply_symm_apply]
    rw [hcoord, ← schwartzEval_def]
    congr 1
    have harg : (W.center i * dilation r u)⁻¹ * x =
        (dilation r u)⁻¹ * ((W.center i)⁻¹ * x) := by group
    rw [harg, map_mul, map_inv, dilation_dilation]
    have hε_eq : t⁻¹ * r = ε := by dsimp [ε]; ring
    rw [hε_eq, map_inv]
  have hg_bnd : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
      ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖ ≤
        t ^ (-(homogDim n : ℝ)) * (MΦ * Lbig ^ N) := by
    intro k hk w _
    have hsmul : g = (t ^ (-(homogDim n : ℝ))) •
        ((Φ : Euc n → ℂ) ∘ fun v ↦ L v + euclidCoords n c) := by
      funext v; simp [g, Complex.real_smul]
    rw [hsmul, iteratedFDeriv_const_smul_apply
      (((Φ.smooth ⊤).comp (L.contDiff.add contDiff_const)).of_le (by simp)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht _).le
    have h1 := norm_iteratedFDeriv_comp_affine_le (Φ.smooth ⊤) L (euclidCoords n c) k
      (euclidCoords n w)
    have h2 : ‖iteratedFDeriv ℝ k (Φ : Euc n → ℂ) (L (euclidCoords n w) + euclidCoords n c)‖ ≤
        MΦ := by
      let y := (euclidCoords n).symm (L (euclidCoords n w) + euclidCoords n c)
      have hfun : schwartzEval Φ ∘ (euclidCoords n).symm = (Φ : Euc n → ℂ) :=
        funext (schwartzEval_comp_euclidCoords_symm Φ)
      have hle := norm_iteratedFDeriv_le_heisenbergSchwartzNorm_zero N Φ hk y
      rw [hfun, (euclidCoords n).apply_symm_apply] at hle
      dsimp [MΦ]; linarith
    have hLk : ‖L‖ ^ k ≤ Lbig ^ N :=
      (pow_le_pow_left₀ (norm_nonneg _) hL_norm k).trans (pow_le_pow_right₀ hLbig_ge1 hk)
    exact h1.trans (mul_le_mul h2 hLk (pow_nonneg (norm_nonneg _) _) hMΦ_pos.le)
  have hsupp : ∀ y : CRHeisenberg n, 2 * r ≤ dist y (W.center i) →
      schwartzEval (schwartzMulPouCLM W i ψ) y = 0 := fun y hy ↦ by
    rw [schwartzEval_schwartzMulPouCLM,
      W.pou_eq_zero_of_notMem i (by simpa [Metric.mem_ball, not_lt] using hy),
      Complex.ofReal_zero, mul_zero]
  have hsn := hrec (W.center i) x_star hr hx_star_dist (schwartzMulPouCLM W i ψ) hsupp
    (B := (2 : ℝ) ^ N * (t ^ (-(homogDim n : ℝ)) * (MΦ * Lbig ^ N)) * Cpou) (by positivity)
    (fun k hk w hw ↦ by
      rw [hfun_eq]
      exact norm_iteratedFDeriv_prod_pou_le W i hg_cd (by positivity) hCpou.le hg_bnd
        (hpou _ W i) hk w hw)
  have hpair := enorm_apply_le_grandMaximalFn N f x_star hr (schwartzMulPouCLM W i ψ)
  have hpow_le : r ^ homogDim n * t ^ (-(homogDim n : ℝ)) ≤ 1 := by
    rw [← Real.rpow_natCast r (homogDim n), Real.rpow_neg ht.le, ← div_eq_mul_inv,
      ← Real.div_rpow hr.le ht.le]
    exact Real.rpow_le_one (div_nonneg hr.le ht.le) (by linarith) (Nat.cast_nonneg _)
  have hf_le : ‖f (schwartzMulPouCLM W i ψ)‖ₑ ≤ ENNReal.ofReal (Cbig * lam) := by
    calc ‖f (schwartzMulPouCLM W i ψ)‖ₑ
        ≤ ENNReal.ofReal (r ^ homogDim n *
            heisenbergSchwartzNorm n N (recenterSchwartz x_star hr (schwartzMulPouCLM W i ψ))) *
            grandMaximalFn n N f x_star := hpair
      _ ≤ ENNReal.ofReal (r ^ homogDim n *
            (Crec * ((2 : ℝ) ^ N * (t ^ (-(homogDim n : ℝ)) * (MΦ * Lbig ^ N)) * Cpou))) *
            ENNReal.ofReal lam := by gcongr
      _ = ENNReal.ofReal ((r ^ homogDim n * t ^ (-(homogDim n : ℝ))) * Cbig * lam) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [Cbig]; ring
      _ ≤ ENNReal.ofReal (1 * Cbig * lam) := by gcongr
      _ = ENNReal.ofReal (Cbig * lam) := by rw [one_mul]
  calc ‖f (schwartzMulPouCLM W i ψ) -
          ∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ
      ≤ ‖f (schwartzMulPouCLM W i ψ)‖ₑ + ENNReal.ofReal (Cp * lam) := htri
    _ ≤ ENNReal.ofReal (Cbig * lam) + ENNReal.ofReal (Cp * lam) := by gcongr
    _ = ENNReal.ofReal ((Cbig + Cp) * lam) := by
        rw [← ENNReal.ofReal_add (by dsimp [Cbig]; positivity) (by positivity)]
        congr 1; ring

/-- **Near-ball radial maximal bound for a bad piece**: for $x \in B(x_i, 4 r_i)$,
$M_\Phi b_i(x) \le C\,M_N f(x) + C\,\lambda$. -/
theorem exists_radialMaximalFn_czBadPiece_near (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx) (x : CRHeisenberg n),
          x ∈ Metric.ball (W.center i) (4 * W.radius i) →
            radialMaximalFn n (czBadPiece n s W f i) x ≤
              ENNReal.ofReal C * grandMaximalFn n N f x + ENNReal.ofReal (C * lam) := by
  obtain ⟨Cp, hCp, hCp_int⟩ := norm_integral_czPoly_mul_convKernel_le n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  let Φ := koranyiMollifier n
  let MΦ : ℝ := heisenbergSchwartzNorm n N Φ + 1
  have hMΦ_pos : 0 < MΦ := by dsimp [MΦ]; linarith [heisenbergSchwartzNorm_nonneg n N Φ]
  let Lnear : ℝ := (1 + (2 * n + 1 : ℝ) * (1 + 4 : ℝ) ^ 2) * (16 : ℝ)
  have hLnear_ge1 : 1 ≤ Lnear := by
    have h1 : (1 : ℝ) ≤ 1 + (2 * n + 1 : ℝ) * (1 + 4 : ℝ) ^ 2 := by
      linarith [show (0 : ℝ) ≤ (2 * n + 1 : ℝ) * (1 + 4 : ℝ) ^ 2 by positivity]
    dsimp [Lnear]; nlinarith
  let Csmall : ℝ := (2 : ℝ) ^ N * (2 : ℝ) ^ N * MΦ * (Cpou * Lnear ^ N)
  let Lbig : ℝ := (2 * (1 + 1 : ℝ)) * (1 : ℝ)
  have hLbig_ge1 : 1 ≤ Lbig := by dsimp [Lbig]; norm_num
  let Cbig : ℝ := Crec * ((2 : ℝ) ^ N * (MΦ * Lbig ^ N) * Cpou)
  let C : ℝ := max Csmall (Cbig + Cp)
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [Csmall]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {f} {lam} hlam W i x hx ↦ ?_⟩
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  rw [radialMaximalFn_def]
  refine iSup_le fun t_sub ↦ ?_
  let t := t_sub.1
  have ht : 0 < t := t_sub.2
  let ψ := schwartzConvKernel Φ ht x
  rw [distConv_def, czBadPiece_apply]
  have htri : ‖f (schwartzMulPouCLM W i ψ) -
      ∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ ≤
      ‖f (schwartzMulPouCLM W i ψ)‖ₑ + ENNReal.ofReal (Cp * lam) := by
    calc ‖f (schwartzMulPouCLM W i ψ) -
            ∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ
        ≤ ‖f (schwartzMulPouCLM W i ψ)‖ₑ +
            ‖∫ y, czPoly n s W f i y * schwartzEval ψ y * (W.pou i y : ℂ)
              ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)‖ₑ := eNorm_sub_le
      _ ≤ ‖f (schwartzMulPouCLM W i ψ)‖ₑ + ENNReal.ofReal (Cp * lam) := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hCp_int hlam W i x ht)
  refine htri.trans ?_
  by_cases htr : t ≤ 4 * r
  · -- Subcase 1: `t ≤ 4 * r`, re-center `ψ * η_i` at `(x, t)`
    have hpair := enorm_apply_le_grandMaximalFn N f x ht (schwartzMulPouCLM W i ψ)
    let a : CRHeisenberg n := dilation r⁻¹ ((W.center i)⁻¹ * x)
    have ha_norm : koranyiNorm a < 4 := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
      have hd : koranyiNorm ((W.center i)⁻¹ * x) < 4 * r := by
        have h1 : dist x (W.center i) < 4 * r := Metric.mem_ball.mp hx
        rwa [dist_comm, dist_def] at h1
      calc r⁻¹ * koranyiNorm ((W.center i)⁻¹ * x)
          < r⁻¹ * (4 * r) := mul_lt_mul_of_pos_left hd (inv_pos.mpr hr)
        _ = 4 := by field_simp [hr.ne']
    let ρ : ℝ := t / r
    have hρ_pos : 0 < ρ := div_pos ht hr
    have hρ_le : ρ ≤ 4 := (div_le_iff₀ hr).mpr htr
    let L := (leftMulCLM a).comp ((dilationCLM n ρ).comp (-ContinuousLinearMap.id ℝ (Euc n)))
    have hL_norm : ‖L‖ ≤ Lnear := by
      have h1 : ‖leftMulCLM a‖ ≤ 1 + (2 * n + 1 : ℝ) * (1 + 4 : ℝ) ^ 2 := by
        refine (norm_leftMulCLM_le a).trans ?_
        have hsq : (1 + koranyiNorm a) ^ 2 ≤ (1 + 4 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg a]) (by linarith) 2
        nlinarith [Nat.cast_nonneg (α := ℝ) (2 * n + 1)]
      have h2 : ‖dilationCLM n ρ‖ ≤ 16 := by
        refine (norm_dilationCLM_le n ρ).trans ?_
        rw [abs_of_pos hρ_pos]
        exact max_le (by linarith) (by nlinarith)
      have h3 : ‖(-ContinuousLinearMap.id ℝ (Euc n))‖ ≤ 1 := by
        rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      calc ‖L‖ ≤ ‖leftMulCLM a‖ * ‖(dilationCLM n ρ).comp (-ContinuousLinearMap.id ℝ (Euc n))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖leftMulCLM a‖ * (‖dilationCLM n ρ‖ * ‖-ContinuousLinearMap.id ℝ (Euc n)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ (1 + (2 * n + 1 : ℝ) * (1 + 4 : ℝ) ^ 2) * (16 * 1) := by
            refine mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (by norm_num))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = Lnear := by dsimp [Lnear]; ring
    have hrecenter_eq : (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
          (euclidCoords n).symm) =
        fun v : Euc n ↦ ((t ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          ((Φ : Euc n → ℂ) v *
            ((W.rescaledPou i ∘ (euclidCoords n).symm) (L v + euclidCoords n a) : ℂ)) := by
      funext v
      simp only [Function.comp_apply, schwartzEval_recenterSchwartz]
      change schwartzEval (schwartzMulPouCLM W i ψ)
        (x * (dilation t ((euclidCoords n).symm v))⁻¹) = _
      rw [schwartzEval_schwartzMulPouCLM, schwartzEval_schwartzConvKernel]
      let u := (euclidCoords n).symm v
      have harg1 : dilation t⁻¹ ((x * (dilation t u)⁻¹)⁻¹ * x) = u := by
        have h1 : (x * (dilation t u)⁻¹)⁻¹ * x = dilation t u := by group
        rw [h1, dilation_dilation, inv_mul_cancel₀ ht.ne', dilation_one, MonoidHom.id_apply]
      have harg2 : W.rescaledPou i ((euclidCoords n).symm (L v + euclidCoords n a)) =
          W.pou i (x * (dilation t u)⁻¹) := by
        have hcoord : L v + euclidCoords n a = euclidCoords n (a * dilation ρ u⁻¹) := by
          rw [euclidCoords_mul_left, euclidCoords_dilation ρ u⁻¹, euclidCoords_inv]
          simp only [L, u, ContinuousLinearMap.comp_apply, neg_apply,
            ContinuousLinearMap.id_apply, (euclidCoords n).apply_symm_apply]
        rw [hcoord, (euclidCoords n).symm_apply_apply, W.rescaledPou_def]
        congr 1
        rw [map_mul, ← mul_assoc]
        have ha_dil : dilation r a = (W.center i)⁻¹ * x := by
          simp [a, dilation_dilation, mul_inv_cancel₀ hr.ne']
        have hmul_ρ : r * ρ = t := mul_div_cancel₀ t hr.ne'
        change W.center i * dilation r a * dilation r (dilation ρ u⁻¹) = x * (dilation t u)⁻¹
        rw [ha_dil, dilation_dilation, hmul_ρ, mul_inv_cancel_left, map_inv]
      rw [harg1, harg2, schwartzEval_def, (euclidCoords n).apply_symm_apply]
      ring
    have hsn_le : heisenbergSchwartzNorm n N (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ≤
        t ^ (-(homogDim n : ℝ)) * Csmall := by
      rw [heisenbergSchwartzNorm_def]
      refine ciSup_le fun k ↦ ciSup_le fun u ↦ ?_
      have hk : (k : ℕ) ≤ N := Nat.le_of_lt_succ k.isLt
      by_cases hu : koranyiNorm u < 1
      · let f₁ : Euc n → ℂ := fun v ↦ (Φ : Euc n → ℂ) v
        let f₂ : Euc n → ℂ := fun v ↦
          ((W.rescaledPou i ∘ (euclidCoords n).symm) (L v + euclidCoords n a) : ℂ)
        have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ := Φ.smooth ⊤
        have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
          Complex.ofRealCLM.contDiff.comp
            ((W.contDiff_rescaledPou i).comp (L.contDiff.add contDiff_const))
        have hconst_smul : (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
              (euclidCoords n).symm) =
            (t ^ (-(homogDim n : ℝ))) • (fun v ↦ f₁ v * f₂ v) := by
          rw [hrecenter_eq]; funext v; simp [f₁, f₂, Complex.real_smul]
        rw [hconst_smul, iteratedFDeriv_const_smul_apply
          ((hf₁_cd.mul hf₂_cd).of_le (by simp)).contDiffAt, norm_smul,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
        have hleib := norm_iteratedFDeriv_mul_le hf₁_cd hf₂_cd (euclidCoords n u) (n := k) (by simp)
        have hf₁_bnd : ∀ j ≤ N, ‖iteratedFDeriv ℝ j f₁ (euclidCoords n u)‖ ≤ MΦ := fun j hj ↦ by
          have hfun : schwartzEval Φ ∘ (euclidCoords n).symm = f₁ :=
            funext (schwartzEval_comp_euclidCoords_symm Φ)
          have hle := norm_iteratedFDeriv_le_heisenbergSchwartzNorm_zero N Φ hj u
          rw [hfun] at hle
          dsimp [MΦ]; linarith
        have hf₂_bnd : ∀ m ≤ N, ‖iteratedFDeriv ℝ m f₂ (euclidCoords n u)‖ ≤
            Cpou * Lnear ^ N := fun m hm ↦ by
          have hcomp : f₂ = Complex.ofRealCLM ∘
              (fun v : Euc n ↦ (W.rescaledPou i ∘ (euclidCoords n).symm)
                (L v + euclidCoords n a)) := rfl
          have hofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by simp
          have hcd_real : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦
              (W.rescaledPou i ∘ (euclidCoords n).symm) (L v + euclidCoords n a)) :=
            (W.contDiff_rescaledPou i).comp (L.contDiff.add contDiff_const)
          calc ‖iteratedFDeriv ℝ m f₂ (euclidCoords n u)‖
              ≤ ‖Complex.ofRealCLM‖ *
                  ‖iteratedFDeriv ℝ m (fun v ↦
                    (W.rescaledPou i ∘ (euclidCoords n).symm) (L v + euclidCoords n a))
                    (euclidCoords n u)‖ := by
                rw [hcomp]
                exact Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hcd_real.contDiffAt (by simp)
            _ ≤ 1 * (‖iteratedFDeriv ℝ m (W.rescaledPou i ∘ (euclidCoords n).symm)
                  (L (euclidCoords n u) + euclidCoords n a)‖ * ‖L‖ ^ m) :=
                mul_le_mul hofReal (norm_iteratedFDeriv_comp_affine_le (W.contDiff_rescaledPou i)
                  L (euclidCoords n a) m (euclidCoords n u)) (norm_nonneg _) zero_le_one
            _ ≤ Cpou * Lnear ^ N := by
                rw [one_mul]
                have hLk : ‖L‖ ^ m ≤ Lnear ^ N :=
                  (pow_le_pow_left₀ (norm_nonneg _) hL_norm m).trans
                    (pow_le_pow_right₀ hLnear_ge1 hm)
                exact mul_le_mul (hpou _ W i m hm _) hLk (pow_nonneg (norm_nonneg _) _) hCpou.le
        have hderiv_le : ‖iteratedFDeriv ℝ (k : ℕ) (fun v ↦ f₁ v * f₂ v) (euclidCoords n u)‖ ≤
            (2 : ℝ) ^ N * MΦ * (Cpou * Lnear ^ N) := by
          calc ‖iteratedFDeriv ℝ (k : ℕ) (fun v ↦ f₁ v * f₂ v) (euclidCoords n u)‖
              ≤ ∑ j ∈ Finset.range ((k : ℕ) + 1), ((k : ℕ).choose j : ℝ) *
                  ‖iteratedFDeriv ℝ j f₁ (euclidCoords n u)‖ *
                  ‖iteratedFDeriv ℝ ((k : ℕ) - j) f₂ (euclidCoords n u)‖ := hleib
            _ ≤ ∑ j ∈ Finset.range ((k : ℕ) + 1), ((k : ℕ).choose j : ℝ) *
                  MΦ * (Cpou * Lnear ^ N) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hj_le : j ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hmul := mul_le_mul (hf₁_bnd j (hj_le.trans hk))
                  (hf₂_bnd ((k : ℕ) - j) (by omega)) (norm_nonneg _) hMΦ_pos.le
                have hch : (0 : ℝ) ≤ ((k : ℕ).choose j : ℝ) := Nat.cast_nonneg _
                nlinarith
            _ = (∑ j ∈ Finset.range ((k : ℕ) + 1), ((k : ℕ).choose j : ℝ)) *
                  (MΦ * (Cpou * Lnear ^ N)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (2 : ℝ) ^ (k : ℕ) * (MΦ * (Cpou * Lnear ^ N)) := by
                rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ (2 : ℝ) ^ N * (MΦ * (Cpou * Lnear ^ N)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
            _ = (2 : ℝ) ^ N * MΦ * (Cpou * Lnear ^ N) := by ring
        have hwt : (1 + koranyiNorm u) ^ N ≤ (2 : ℝ) ^ N :=
          pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg u]) (by linarith) N
        calc (1 + koranyiNorm u) ^ N * (t ^ (-(homogDim n : ℝ)) *
                ‖iteratedFDeriv ℝ (k : ℕ) (fun v ↦ f₁ v * f₂ v) (euclidCoords n u)‖)
            ≤ (2 : ℝ) ^ N * (t ^ (-(homogDim n : ℝ)) *
                ((2 : ℝ) ^ N * MΦ * (Cpou * Lnear ^ N))) := by gcongr
          _ = t ^ (-(homogDim n : ℝ)) * Csmall := by dsimp [Csmall]; ring
      · have hge1 : 1 ≤ koranyiNorm u := not_lt.mp hu
        have hzero : ∀ v : Euc n, 1 ≤ koranyiNorm ((euclidCoords n).symm v) →
            (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
              (euclidCoords n).symm) v = 0 := fun v hv ↦ by
          rw [hrecenter_eq]
          dsimp only
          have hΦ0 : (Φ : Euc n → ℂ) v = 0 := by
            have := koranyiMollifier_eq_zero_of_one_le n hv
            rwa [schwartzEval_def, (euclidCoords n).apply_symm_apply] at this
          rw [hΦ0, zero_mul, mul_zero]
        by_cases hgt1 : 1 < koranyiNorm u
        · have hopen : IsOpen {v : Euc n | 1 < koranyiNorm ((euclidCoords n).symm v)} := by
            have hkn : Continuous (koranyiNorm : CRHeisenberg n → ℝ) := by
              have hfun : (koranyiNorm : CRHeisenberg n → ℝ) = fun y ↦ dist y 1 :=
                funext fun y ↦ (CRHeisenberg.dist_one_right y).symm
              rw [hfun]; exact continuous_id.dist continuous_const
            exact isOpen_lt continuous_const (hkn.comp (euclidCoords n).symm.continuous)
          have hmem : euclidCoords n u ∈
              {v : Euc n | 1 < koranyiNorm ((euclidCoords n).symm v)} := by
            change 1 < koranyiNorm ((euclidCoords n).symm (euclidCoords n u))
            rwa [(euclidCoords n).symm_apply_apply]
          have hevt : (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
              (euclidCoords n).symm) =ᶠ[𝓝 (euclidCoords n u)] 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun v hv ↦
              hzero v (le_of_lt hv)⟩
          have hd0 : iteratedFDeriv ℝ (k : ℕ)
              (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
                (euclidCoords n).symm) (euclidCoords n u) = 0 := by
            rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hevt (k : ℕ)).eq_of_nhds]
            change iteratedFDeriv ℝ (k : ℕ) (fun _ : Euc n ↦ (0 : ℂ)) _ = 0
            cases hk' : (k : ℕ) with
            | zero => ext _; simp
            | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
          rw [hd0, norm_zero, mul_zero]
          dsimp [Csmall]; positivity
        · -- `koranyiNorm u = 1`: by continuity, limit from `koranyiNorm > 1` is 0
          have heq1 : koranyiNorm u = 1 := le_antisymm (not_lt.mp hgt1) hge1
          have hcd : ContDiff ℝ (⊤ : ℕ∞)
              (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
                (euclidCoords n).symm) := by
            have hfun : (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
                  (euclidCoords n).symm) =
                ((recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) : Euc n → ℂ) :=
              funext (schwartzEval_comp_euclidCoords_symm _)
            rw [hfun]; exact (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)).smooth ⊤
          have hcont := hcd.continuous_iteratedFDeriv (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
          let seq : ℕ → Euc n := fun m ↦ euclidCoords n (dilation (1 + ((m : ℝ) + 1)⁻¹) u)
          have hseq_lim : Tendsto seq atTop (𝓝 (euclidCoords n u)) := by
            have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
              have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
                simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
              simpa using tendsto_const_nhds.add h0
            have h2 : Continuous (fun s : ℝ ↦ euclidCoords n (dilation s u)) := by
              have hfun : (fun s : ℝ ↦ euclidCoords n (dilation s u)) =
                  (EuclideanSpace.equiv (Fin (2 * n + 1)) ℝ).symm ∘
                    fun s j ↦ s ^ coordHomogWeight n j * (euclidCoords n u) j := by
                funext s; ext j
                rw [euclidCoords_dilation s u]
                simpa using dilationCLM_apply s (euclidCoords n u) j
              rw [hfun]
              exact (EuclideanSpace.equiv (Fin (2 * n + 1)) ℝ).symm.continuous.comp
                (continuous_pi fun j ↦ (continuous_pow _).mul continuous_const)
            have h2_1 : euclidCoords n (dilation 1 u) = euclidCoords n u := by simp
            have hcomp := (h2.tendsto 1).comp h1
            rw [h2_1] at hcomp
            exact hcomp
          have hseq_zero : ∀ m : ℕ, iteratedFDeriv ℝ (k : ℕ)
              (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
                (euclidCoords n).symm) (seq m) = 0 := fun m ↦ by
            have hgt : 1 < koranyiNorm (dilation (1 + ((m : ℝ) + 1)⁻¹) u) := by
              have hpos : 0 < 1 + ((m : ℝ) + 1)⁻¹ := by positivity
              rw [koranyiNorm_dilation, abs_of_pos hpos, heq1, mul_one]
              linarith [inv_pos.mpr (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
            have hopen : IsOpen {v : Euc n | 1 < koranyiNorm ((euclidCoords n).symm v)} := by
              have hkn : Continuous (koranyiNorm : CRHeisenberg n → ℝ) := by
                have hfun : (koranyiNorm : CRHeisenberg n → ℝ) = fun y ↦ dist y 1 :=
                  funext fun y ↦ (CRHeisenberg.dist_one_right y).symm
                rw [hfun]; exact continuous_id.dist continuous_const
              exact isOpen_lt continuous_const (hkn.comp (euclidCoords n).symm.continuous)
            have hmem : seq m ∈ {v : Euc n | 1 < koranyiNorm ((euclidCoords n).symm v)} := by
              change 1 < koranyiNorm ((euclidCoords n).symm (seq m))
              dsimp only [seq]; rwa [(euclidCoords n).symm_apply_apply]
            have hevt : (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
                (euclidCoords n).symm) =ᶠ[𝓝 (seq m)] 0 :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun v hv ↦
                hzero v (le_of_lt hv)⟩
            rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hevt (k : ℕ)).eq_of_nhds]
            change iteratedFDeriv ℝ (k : ℕ) (fun _ : Euc n ↦ (0 : ℂ)) _ = 0
            cases hk' : (k : ℕ) with
            | zero => ext _; simp
            | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
          have hd0 : iteratedFDeriv ℝ (k : ℕ)
              (schwartzEval (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ∘
                (euclidCoords n).symm) (euclidCoords n u) = 0 := by
            have hlim := ((hcont.tendsto (euclidCoords n u)).comp hseq_lim).congr fun m ↦
              hseq_zero m
            exact tendsto_nhds_unique hlim tendsto_const_nhds
          rw [hd0, norm_zero, mul_zero]
          dsimp [Csmall]; positivity
    have hprod_le : t ^ homogDim n *
        heisenbergSchwartzNorm n N (recenterSchwartz x ht (schwartzMulPouCLM W i ψ)) ≤ C := by
      have hcancel : t ^ homogDim n * t ^ (-(homogDim n : ℝ)) = 1 := by
        rw [← Real.rpow_natCast t (homogDim n), ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      calc t ^ homogDim n *
              heisenbergSchwartzNorm n N (recenterSchwartz x ht (schwartzMulPouCLM W i ψ))
          ≤ t ^ homogDim n * (t ^ (-(homogDim n : ℝ)) * Csmall) :=
            mul_le_mul_of_nonneg_left hsn_le (pow_nonneg ht.le _)
        _ = (t ^ homogDim n * t ^ (-(homogDim n : ℝ))) * Csmall := by ring
        _ = Csmall := by rw [hcancel, one_mul]
        _ ≤ C := le_max_left _ _
    have hf_le : ‖f (schwartzMulPouCLM W i ψ)‖ₑ ≤ ENNReal.ofReal C * grandMaximalFn n N f x :=
      hpair.trans (by gcongr)
    have hCp_le : Cp * lam ≤ C * lam :=
      mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (by dsimp [Cbig]; positivity)).trans (le_max_right _ _)) hlam.le
    gcongr
  · -- Subcase 2: `4 * r < t`, re-center `ψ * η_i` at `(x_star, r)` with `x_star ∈ Ωᶜ`
    have hgt : 4 * r < t := not_le.mp htr
    obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i
    have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
      not_lt.mp (mem_grandLevelSet_iff.not.mp hx_star_not)
    let c : CRHeisenberg n := dilation t⁻¹ ((W.center i)⁻¹ * x)
    have hc_norm : koranyiNorm c < 1 := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht)]
      have hd : koranyiNorm ((W.center i)⁻¹ * x) < 4 * r := by
        have h1 : dist x (W.center i) < 4 * r := Metric.mem_ball.mp hx
        rwa [dist_comm, dist_def] at h1
      calc t⁻¹ * koranyiNorm ((W.center i)⁻¹ * x)
          < t⁻¹ * (4 * r) := mul_lt_mul_of_pos_left hd (inv_pos.mpr ht)
        _ < t⁻¹ * t := mul_lt_mul_of_pos_left hgt (inv_pos.mpr ht)
        _ = 1 := inv_mul_cancel₀ ht.ne'
    let ε : ℝ := r / t
    have hε_pos : 0 < ε := div_pos hr ht
    have hε_lt : ε < 1 / 4 := by
      rw [div_lt_div_iff₀ ht (by norm_num : (0 : ℝ) < 4)]; linarith
    let L := (rightMulCLM c).comp ((dilationCLM n ε).comp (-ContinuousLinearMap.id ℝ (Euc n)))
    have hL_norm : ‖L‖ ≤ Lbig := by
      have h1 : ‖rightMulCLM c‖ ≤ 2 * (1 + 1 : ℝ) :=
        (norm_rightMulCLM_le c).trans (by linarith)
      have h2 : ‖dilationCLM n ε‖ ≤ 1 := by
        refine (norm_dilationCLM_le n ε).trans ?_
        rw [abs_of_pos hε_pos]
        exact max_le (by linarith) (by nlinarith)
      have h3 : ‖-ContinuousLinearMap.id ℝ (Euc n)‖ ≤ 1 := by
        rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      calc ‖L‖ ≤ ‖rightMulCLM c‖ * ‖(dilationCLM n ε).comp (-ContinuousLinearMap.id ℝ (Euc n))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖rightMulCLM c‖ * (‖dilationCLM n ε‖ * ‖-ContinuousLinearMap.id ℝ (Euc n)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ (2 * (1 + 1 : ℝ)) * (1 * 1) := by
            refine mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
        _ = Lbig := by dsimp [Lbig]; ring
    let g : Euc n → ℂ := fun v ↦
      ((t ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * (Φ : Euc n → ℂ) (L v + euclidCoords n c)
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_const.mul ((Φ.smooth ⊤).comp (L.contDiff.add contDiff_const))
    have hfun_eq : (fun v : Euc n ↦
          schwartzEval (schwartzMulPouCLM W i ψ)
            (W.center i * dilation r ((euclidCoords n).symm v))) =
        fun v : Euc n ↦ g v * (W.rescaledPou i ((euclidCoords n).symm v) : ℂ) := by
      funext v
      simp only [schwartzEval_schwartzMulPouCLM, ψ, schwartzEval_schwartzConvKernel, g]
      rw [W.rescaledPou_def]
      congr 2
      let u := (euclidCoords n).symm v
      have hcoord : L v + euclidCoords n c = euclidCoords n (dilation ε u⁻¹ * c) := by
        rw [euclidCoords_mul_right, euclidCoords_dilation ε u⁻¹, euclidCoords_inv]
        simp only [L, u, ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.id_apply, (euclidCoords n).apply_symm_apply]
      rw [hcoord, ← schwartzEval_def]
      congr 1
      have harg : (W.center i * dilation r u)⁻¹ * x =
          (dilation r u)⁻¹ * ((W.center i)⁻¹ * x) := by group
      rw [harg, map_mul, map_inv, dilation_dilation]
      have hε_eq : t⁻¹ * r = ε := by dsimp [ε]; ring
      rw [hε_eq, map_inv]
    have hg_bnd : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
        ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖ ≤
          t ^ (-(homogDim n : ℝ)) * (MΦ * Lbig ^ N) := by
      intro k hk w _
      have hsmul : g = (t ^ (-(homogDim n : ℝ))) •
          ((Φ : Euc n → ℂ) ∘ fun v ↦ L v + euclidCoords n c) := by
        funext v; simp [g, Complex.real_smul]
      rw [hsmul, iteratedFDeriv_const_smul_apply
        (((Φ.smooth ⊤).comp (L.contDiff.add contDiff_const)).of_le (by simp)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht _).le
      have h1 := norm_iteratedFDeriv_comp_affine_le (Φ.smooth ⊤) L (euclidCoords n c) k
        (euclidCoords n w)
      have h2 : ‖iteratedFDeriv ℝ k (Φ : Euc n → ℂ) (L (euclidCoords n w) + euclidCoords n c)‖ ≤
          MΦ := by
        let y := (euclidCoords n).symm (L (euclidCoords n w) + euclidCoords n c)
        have hfun : schwartzEval Φ ∘ (euclidCoords n).symm = (Φ : Euc n → ℂ) :=
          funext (schwartzEval_comp_euclidCoords_symm Φ)
        have hle := norm_iteratedFDeriv_le_heisenbergSchwartzNorm_zero N Φ hk y
        rw [hfun, (euclidCoords n).apply_symm_apply] at hle
        dsimp [MΦ]; linarith
      have hLk : ‖L‖ ^ k ≤ Lbig ^ N :=
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm k).trans (pow_le_pow_right₀ hLbig_ge1 hk)
      exact h1.trans (mul_le_mul h2 hLk (pow_nonneg (norm_nonneg _) _) hMΦ_pos.le)
    have hsupp : ∀ y : CRHeisenberg n, 2 * r ≤ dist y (W.center i) →
        schwartzEval (schwartzMulPouCLM W i ψ) y = 0 := fun y hy ↦ by
      rw [schwartzEval_schwartzMulPouCLM,
        W.pou_eq_zero_of_notMem i (by simpa [Metric.mem_ball, not_lt] using hy),
        Complex.ofReal_zero, mul_zero]
    have hsn := hrec (W.center i) x_star hr hx_star_dist (schwartzMulPouCLM W i ψ) hsupp
      (B := (2 : ℝ) ^ N * (t ^ (-(homogDim n : ℝ)) * (MΦ * Lbig ^ N)) * Cpou) (by positivity)
      (fun k hk w hw ↦ by
        rw [hfun_eq]
        exact norm_iteratedFDeriv_prod_pou_le W i hg_cd (by positivity) hCpou.le hg_bnd
          (hpou _ W i) hk w hw)
    have hpair := enorm_apply_le_grandMaximalFn N f x_star hr (schwartzMulPouCLM W i ψ)
    have hpow_le : r ^ homogDim n * t ^ (-(homogDim n : ℝ)) ≤ 1 := by
      rw [← Real.rpow_natCast r (homogDim n), Real.rpow_neg ht.le, ← div_eq_mul_inv,
        ← Real.div_rpow hr.le ht.le]
      exact Real.rpow_le_one (div_nonneg hr.le ht.le) (by linarith) (Nat.cast_nonneg _)
    have hf_le : ‖f (schwartzMulPouCLM W i ψ)‖ₑ ≤ ENNReal.ofReal (Cbig * lam) := by
      calc ‖f (schwartzMulPouCLM W i ψ)‖ₑ
          ≤ ENNReal.ofReal (r ^ homogDim n *
              heisenbergSchwartzNorm n N (recenterSchwartz x_star hr (schwartzMulPouCLM W i ψ))) *
              grandMaximalFn n N f x_star := hpair
        _ ≤ ENNReal.ofReal (r ^ homogDim n *
              (Crec * ((2 : ℝ) ^ N * (t ^ (-(homogDim n : ℝ)) * (MΦ * Lbig ^ N)) * Cpou))) *
              ENNReal.ofReal lam := by gcongr
        _ = ENNReal.ofReal ((r ^ homogDim n * t ^ (-(homogDim n : ℝ))) * Cbig * lam) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [Cbig]; ring
        _ ≤ ENNReal.ofReal (1 * Cbig * lam) := by gcongr
        _ = ENNReal.ofReal (Cbig * lam) := by rw [one_mul]
    calc ‖f (schwartzMulPouCLM W i ψ)‖ₑ + ENNReal.ofReal (Cp * lam)
        ≤ ENNReal.ofReal (Cbig * lam) + ENNReal.ofReal (Cp * lam) := by gcongr
      _ = ENNReal.ofReal ((Cbig + Cp) * lam) := by
          rw [← ENNReal.ofReal_add (by dsimp [Cbig]; positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C * lam) := by
          gcongr; exact le_max_right _ _
      _ ≤ ENNReal.ofReal C * grandMaximalFn n N f x + ENNReal.ofReal (C * lam) := le_add_self

/-- **Far-ball radial maximal bound for a bad piece**: for $x \notin B(x_i, 4 r_i)$,
$M_\Phi b_i(x) \le C\,\lambda\,\left(\frac{r_i}{r_i + d(x, x_i)}\right)^{Q + s + 1}$. -/
theorem exists_radialMaximalFn_czBadPiece_far (n s N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : TemperedDist n} {lam : ℝ}, 0 < lam →
        ∀ (W : WhitneyCover n (grandLevelSet n N f lam)) (i : W.idx) (x : CRHeisenberg n),
          x ∉ Metric.ball (W.center i) (4 * W.radius i) →
            radialMaximalFn n (czBadPiece n s W f i) x ≤
              ENNReal.ofReal (C * lam *
                (W.radius i / (W.radius i + dist x (W.center i))) ^ (homogDim n + s + 1)) := by
  obtain ⟨Ctay, hCtay, htay⟩ := exists_iteratedFDeriv_taylorRem_dilation_bound n s N
  obtain ⟨Cp, hCp, hCp_bnd⟩ := exists_czPoly_norm_bound n s N
  obtain ⟨Cpou, hCpou, hpou⟩ := WhitneyCover.exists_rescaledPou_deriv_bound n N
  obtain ⟨Crec, hCrec, hrec⟩ := exists_heisenbergSchwartzNorm_recenter_bound n N
  let Φ := koranyiMollifier n
  let M₀ : ℕ := N + s + 1
  let MΦ : ℝ := heisenbergSchwartzNorm n M₀ Φ + 1
  have hMΦ_pos : 0 < MΦ := by dsimp [MΦ]; linarith [heisenbergSchwartzNorm_nonneg n M₀ Φ]
  let Lfar : ℝ := 2 * (1 + 2 : ℝ)
  have hLfar_ge1 : 1 ≤ Lfar := by dsimp [Lfar]; norm_num
  let Mfar : ℝ := MΦ * Lfar ^ M₀
  have hMfar_pos : 0 < Mfar := by dsimp [Mfar]; positivity
  let vol1 : ℝ := (HomogeneousGroup.haarMeasure (CRHeisenberg n)
    (Metric.ball (1 : CRHeisenberg n) 1)).toReal
  have hvol1_nn : 0 ≤ vol1 := ENNReal.toReal_nonneg
  let Cterm1 : ℝ := Crec * ((2 : ℝ) ^ N * (Ctay * Mfar) * Cpou)
  let Cterm2 : ℝ := Cp * (Ctay * Mfar) * ((2 : ℝ) ^ homogDim n * vol1)
  let C : ℝ := (Cterm1 + Cterm2) * (5 / 2 : ℝ) ^ (homogDim n + s + 1)
  have hC_pos : 0 < C := by
    have h1 : 0 < Cterm1 := by dsimp [Cterm1]; positivity
    have h2 : 0 ≤ Cterm2 := by dsimp [Cterm2]; positivity
    have h3 : 0 < (5 / 2 : ℝ) ^ (homogDim n + s + 1) := by positivity
    dsimp [C]; nlinarith
  refine ⟨C, hC_pos, fun {f} {lam} hlam W i x hx ↦ ?_⟩
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let r := W.radius i
  have hr : 0 < r := W.radius_pos i
  have hdist_ge : 4 * r ≤ dist x (W.center i) := by simpa [Metric.mem_ball, not_lt] using hx
  rw [radialMaximalFn_def]
  refine iSup_le fun t_sub ↦ ?_
  let t := t_sub.1
  have ht : 0 < t := t_sub.2
  let ψ := schwartzConvKernel Φ ht x
  rw [distConv_def]
  by_cases htsmall : t ≤ dist x (W.center i) / 2
  · have hzero : czBadPiece n s W f i ψ = 0 := by
      refine czBadPiece_eq_zero_of_eq_zero_on_ball n s W f i ψ fun y hy ↦ ?_
      rw [schwartzEval_schwartzConvKernel]
      have hge1 : 1 ≤ koranyiNorm (dilation t⁻¹ (y⁻¹ * x)) := by
        rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht)]
        have hy_lt : dist y (W.center i) < 2 * r := Metric.mem_ball.mp hy
        have hd : t ≤ dist y x := by
          have htri := dist_triangle x y (W.center i)
          rw [dist_comm x y] at htri
          linarith
        have hkn : t ≤ koranyiNorm (y⁻¹ * x) := by rwa [dist_def] at hd
        calc (1 : ℝ) = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
          _ ≤ t⁻¹ * koranyiNorm (y⁻¹ * x) := mul_le_mul_of_nonneg_left hkn (inv_nonneg.mpr ht.le)
      rw [koranyiMollifier_eq_zero_of_one_le n hge1, mul_zero]
    rw [hzero, eNorm_zero]
    exact bot_le
  · have ht_gt : dist x (W.center i) / 2 < t := not_le.mp htsmall
    let ε : ℝ := r / t
    have hε_pos : 0 < ε := div_pos hr ht
    have hε_half : ε ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ht two_pos]; linarith
    have hε_ratio : ε ≤ (5 / 2 : ℝ) * (r / (r + dist x (W.center i))) := by
      have hden_pos : 0 < r + dist x (W.center i) := by linarith
      have h1 : r + dist x (W.center i) ≤ (5 / 4 : ℝ) * dist x (W.center i) := by linarith
      have h2 : (r + dist x (W.center i)) ≤ (5 / 2 : ℝ) * t := by linarith
      dsimp [ε]
      rw [mul_div_assoc', div_le_div_iff₀ ht hden_pos]
      nlinarith
    let c : CRHeisenberg n := dilation t⁻¹ ((W.center i)⁻¹ * x)
    have hc_norm : koranyiNorm c < 2 := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht)]
      have hd : koranyiNorm ((W.center i)⁻¹ * x) < 2 * t := by
        have h1 : dist (W.center i) x < 2 * t := by rw [dist_comm]; linarith
        rwa [dist_def] at h1
      calc t⁻¹ * koranyiNorm ((W.center i)⁻¹ * x)
          < t⁻¹ * (2 * t) := mul_lt_mul_of_pos_left hd (inv_pos.mpr ht)
        _ = 2 := by field_simp [ht.ne']
    let F : CRHeisenberg n → ℂ := fun u ↦ schwartzEval Φ (u⁻¹ * c)
    let L := (rightMulCLM c).comp (-ContinuousLinearMap.id ℝ (Euc n))
    have hL_norm : ‖L‖ ≤ Lfar := by
      have h1 : ‖rightMulCLM c‖ ≤ 2 * (1 + 2 : ℝ) :=
        (norm_rightMulCLM_le c).trans (by linarith)
      have h2 : ‖-ContinuousLinearMap.id ℝ (Euc n)‖ ≤ 1 := by
        rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
      calc ‖L‖ ≤ ‖rightMulCLM c‖ * ‖-ContinuousLinearMap.id ℝ (Euc n)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (2 * (1 + 2 : ℝ)) * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
        _ = Lfar := mul_one _
    have hF_comp : F ∘ (euclidCoords n).symm =
        fun v : Euc n ↦ (Φ : Euc n → ℂ) (L v + euclidCoords n c) := by
      funext v
      simp only [Function.comp_apply, F]
      rw [schwartzEval_def]
      congr 1
      rw [euclidCoords_mul_right, euclidCoords_inv]
      simp only [L, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
        (euclidCoords n).apply_symm_apply]
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (F ∘ (euclidCoords n).symm) := by
      rw [hF_comp]; exact (Φ.smooth ⊤).comp (L.contDiff.add contDiff_const)
    have hF_bnd : ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 → ∀ m ≤ M₀,
        ‖iteratedFDeriv ℝ m (F ∘ (euclidCoords n).symm) (euclidCoords n w)‖ ≤ Mfar := by
      intro w _ m hm
      rw [hF_comp]
      have h1 := norm_iteratedFDeriv_comp_affine_le (Φ.smooth ⊤) L (euclidCoords n c) m
        (euclidCoords n w)
      have h2 : ‖iteratedFDeriv ℝ m (Φ : Euc n → ℂ) (L (euclidCoords n w) + euclidCoords n c)‖ ≤
          MΦ := by
        let y := (euclidCoords n).symm (L (euclidCoords n w) + euclidCoords n c)
        have hfun : schwartzEval Φ ∘ (euclidCoords n).symm = (Φ : Euc n → ℂ) :=
          funext (schwartzEval_comp_euclidCoords_symm Φ)
        have hle := norm_iteratedFDeriv_le_heisenbergSchwartzNorm_zero M₀ Φ hm y
        rw [hfun, (euclidCoords n).apply_symm_apply] at hle
        dsimp [MΦ]; linarith
      have hLm : ‖L‖ ^ m ≤ Lfar ^ M₀ :=
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm m).trans (pow_le_pow_right₀ hLfar_ge1 hm)
      exact h1.trans (mul_le_mul h2 hLm (pow_nonneg (norm_nonneg _) _) hMΦ_pos.le)
    let Q_T : CRHeisenberg n → ℂ := fun y ↦
      ((t ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
        homogTaylorPolyAtOne s F (dilation t⁻¹ ((W.center i)⁻¹ * y))
    have hQ_T_mem : Q_T ∈ homogPolySubmodule n s := by
      have h1 : (fun y ↦ homogTaylorPolyAtOne s F (dilation t⁻¹ ((W.center i)⁻¹ * y))) ∈
          homogPolySubmodule n s :=
        leftTranslate_mem_homogPolySubmodule
          (dilation_mem_homogPolySubmodule (homogTaylorPolyAtOne_mem s F) t⁻¹) (W.center i)⁻¹
      exact Submodule.smul_mem _ ((t ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) h1
    rw [czBadPiece_sub_poly n s W f i ψ hQ_T_mem]
    let g : Euc n → ℂ := fun v ↦
      (schwartzEval ψ (W.center i * dilation r ((euclidCoords n).symm v)) -
        Q_T (W.center i * dilation r ((euclidCoords n).symm v)))
    have hg_eq : g = fun v : Euc n ↦ ((t ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) •
        (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation ε) ∘
          (euclidCoords n).symm) v := by
      funext v
      simp only [g, ψ, schwartzEval_schwartzConvKernel, Q_T, F, Function.comp_apply, smul_eq_mul]
      let u := (euclidCoords n).symm v
      have h1 : dilation t⁻¹ ((W.center i * dilation r u)⁻¹ * x) = (dilation ε u)⁻¹ * c := by
        have harg : (W.center i * dilation r u)⁻¹ * x =
            (dilation r u)⁻¹ * ((W.center i)⁻¹ * x) := by group
        rw [harg, map_mul, map_inv, dilation_dilation]
        have hε_eq : t⁻¹ * r = ε := by dsimp [ε]; ring
        rw [hε_eq]
      have h2 : dilation t⁻¹ ((W.center i)⁻¹ * (W.center i * dilation r u)) = dilation ε u := by
        rw [inv_mul_cancel_left, dilation_dilation]
        have hε_eq : t⁻¹ * r = ε := by dsimp [ε]; ring
        rw [hε_eq]
      rw [h1, h2]; ring
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
      have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦
          schwartzEval ψ (W.center i * dilation r ((euclidCoords n).symm v))) := by
        have hfun : (fun v : Euc n ↦
              schwartzEval ψ (W.center i * dilation r ((euclidCoords n).symm v))) =
            (ψ : Euc n → ℂ) ∘ fun v ↦
              (leftMulCLM (W.center i) ∘L dilationCLM n r) v + euclidCoords n (W.center i) := by
          funext v; simp only [Function.comp_apply, schwartzEval_def]
          congr 1
          rw [euclidCoords_mul_left, euclidCoords_dilation, (euclidCoords n).apply_symm_apply]
          rfl
        rw [hfun]
        exact (ψ.smooth ⊤).comp
          (((leftMulCLM (W.center i)).comp (dilationCLM n r)).contDiff.add contDiff_const)
      have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : Euc n ↦
          Q_T (W.center i * dilation r ((euclidCoords n).symm v))) :=
        contDiff_of_mem_homogPolySubmodule
          (dilation_mem_homogPolySubmodule
            (leftTranslate_mem_homogPolySubmodule hQ_T_mem (W.center i)) r)
      exact hψ_cd.sub hQ_cd
    have hg_bnd : ∀ k ≤ N, ∀ w : CRHeisenberg n, koranyiNorm w ≤ 2 →
        ‖iteratedFDeriv ℝ k g (euclidCoords n w)‖ ≤
          t ^ (-(homogDim n : ℝ)) * (Ctay * Mfar * ε ^ (s + 1)) := by
      intro k hk w hw
      have hcd_rem : ContDiff ℝ (⊤ : ℕ∞)
          (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation ε) ∘ (euclidCoords n).symm) := by
        have hsub_cd : ContDiff ℝ (⊤ : ℕ∞)
            ((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ (euclidCoords n).symm) :=
          hF_cd.sub (contDiff_of_mem_homogPolySubmodule (homogTaylorPolyAtOne_mem s F))
        have hcomp : (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation ε) ∘
              (euclidCoords n).symm) =
            ((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ (euclidCoords n).symm) ∘
              dilationCLM n ε := by
          funext v; simp only [Function.comp_apply]
          have h1 : dilation ε ((euclidCoords n).symm v) =
              (euclidCoords n).symm (dilationCLM n ε v) := by
            apply (euclidCoords n).injective
            rw [euclidCoords_dilation, (euclidCoords n).apply_symm_apply,
              (euclidCoords n).apply_symm_apply]
          rw [h1]
        rw [hcomp]; exact hsub_cd.comp (dilationCLM n ε).contDiff
      have hg_smul : g = (t ^ (-(homogDim n : ℝ))) •
          (((fun u ↦ F u - homogTaylorPolyAtOne s F u) ∘ dilation ε) ∘ (euclidCoords n).symm) := by
        rw [hg_eq]; funext v; simp [Complex.real_smul]
      rw [hg_smul, iteratedFDeriv_const_smul_apply (hcd_rem.of_le (by simp)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos ht _).le
      exact htay F Mfar hMfar_pos.le (hF_cd.of_le (by simp)) hF_bnd hε_pos hε_half w hw k hk
    -- Bound term 1: `‖f ((ψ - Q_T) * η_i)‖` via re-centering at `(x_star, r)`
    obtain ⟨x_star, hx_star_not, hx_star_dist⟩ := W.exists_compl_near i
    have hM_le : grandMaximalFn n N f x_star ≤ ENNReal.ofReal lam :=
      not_lt.mp (mem_grandLevelSet_iff.not.mp hx_star_not)
    let ψ_rem : SchwartzSpace n :=
      schwartzMulPou W i (fun y ↦ schwartzEval ψ y - Q_T y)
        ((by
          have hfun : schwartzEval ψ ∘ (euclidCoords n).symm = (ψ : Euc n → ℂ) :=
            funext (schwartzEval_comp_euclidCoords_symm ψ)
          exact (hfun ▸ ψ.smooth ⊤).sub (contDiff_of_mem_homogPolySubmodule hQ_T_mem)))
    have hsupp : ∀ y : CRHeisenberg n, 2 * r ≤ dist y (W.center i) →
        schwartzEval ψ_rem y = 0 := fun y hy ↦ by
      rw [schwartzEval_schwartzMulPou,
        W.pou_eq_zero_of_notMem i (by simpa [Metric.mem_ball, not_lt] using hy),
        Complex.ofReal_zero, mul_zero]
    have hrem_eq : (fun v : Euc n ↦
          schwartzEval ψ_rem (W.center i * dilation r ((euclidCoords n).symm v))) =
        fun v : Euc n ↦ g v * (W.rescaledPou i ((euclidCoords n).symm v) : ℂ) := by
      funext v; simp only [ψ_rem, schwartzEval_schwartzMulPou, g]; rw [W.rescaledPou_def]
    have hsn := hrec (W.center i) x_star hr hx_star_dist ψ_rem hsupp
      (B := (2 : ℝ) ^ N * (t ^ (-(homogDim n : ℝ)) * (Ctay * Mfar * ε ^ (s + 1))) * Cpou)
      (by positivity)
      (fun k hk w hw ↦ by
        rw [hrem_eq]
        exact norm_iteratedFDeriv_prod_pou_le W i hg_cd (by positivity) hCpou.le hg_bnd
          (hpou _ W i) hk w hw)
    have hpair := enorm_apply_le_grandMaximalFn N f x_star hr ψ_rem
    have hpow_ε : r ^ homogDim n * (t ^ (-(homogDim n : ℝ)) * ε ^ (s + 1)) =
        ε ^ (homogDim n + s + 1) := by
      rw [← Real.rpow_natCast r (homogDim n), Real.rpow_neg ht.le, ← mul_assoc,
        ← div_eq_mul_inv, ← Real.div_rpow hr.le ht.le, Real.rpow_natCast, ← pow_add]
      dsimp [ε]; congr 1
    have hterm1 : ‖f ψ_rem‖ₑ ≤ ENNReal.ofReal (Cterm1 * lam * ε ^ (homogDim n + s + 1)) := by
      calc ‖f ψ_rem‖ₑ
          ≤ ENNReal.ofReal (r ^ homogDim n *
              heisenbergSchwartzNorm n N (recenterSchwartz x_star hr ψ_rem)) *
              grandMaximalFn n N f x_star := hpair
        _ ≤ ENNReal.ofReal (r ^ homogDim n *
              (Crec * ((2 : ℝ) ^ N *
                (t ^ (-(homogDim n : ℝ)) * (Ctay * Mfar * ε ^ (s + 1))) * Cpou))) *
              ENNReal.ofReal lam := by gcongr
        _ = ENNReal.ofReal (Cterm1 * lam *
              (r ^ homogDim n * (t ^ (-(homogDim n : ℝ)) * ε ^ (s + 1)))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp [Cterm1]; ring
        _ = ENNReal.ofReal (Cterm1 * lam * ε ^ (homogDim n + s + 1)) := by rw [hpow_ε]
    -- Bound term 2: `‖∫ P_i * (ψ - Q_T) * η_i dμ‖` using `k = 0` bound from `hg_bnd`
    have hterm2_r : ‖∫ y : CRHeisenberg n,
          czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖ ≤
        Cterm2 * lam * ε ^ (homogDim n + s + 1) := by
      let Mrem : ℝ := t ^ (-(homogDim n : ℝ)) * (Ctay * Mfar * ε ^ (s + 1))
      have hint_lhs : Integrable
          (fun y ↦ ‖czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ)‖) μ :=
        (integrable_mul_pou W i
          ((continuous_of_mem_homogPolySubmodule (czPoly_mem n s W f i)).mul
            ((continuous_schwartzEval ψ).sub (continuous_of_mem_homogPolySubmodule hQ_T_mem)))).norm
      have hint_pou : Integrable (W.pou i) μ := by
        have hc : Integrable (fun y ↦ ((1 : ℝ) : ℂ) * (W.pou i y : ℂ)) μ :=
          integrable_mul_pou W i continuous_const
        exact hc.re.congr (.of_forall fun y ↦ by simp)
      have hpt : ∀ y : CRHeisenberg n,
          ‖czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ)‖ ≤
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
          have hrem0 : ‖schwartzEval ψ y - Q_T y‖ ≤ Mrem := by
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
      calc ‖∫ y, czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖
          ≤ ∫ y, ‖czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, (Cp * lam * Mrem) * W.pou i y ∂μ :=
            integral_mono hint_lhs (hint_pou.const_mul _) hpt
        _ = (Cp * lam * Mrem) * ∫ y, W.pou i y ∂μ := integral_const_mul _ _
        _ ≤ (Cp * lam * Mrem) * ((2 * r) ^ homogDim n * vol1) :=
            mul_le_mul_of_nonneg_left hvol (by dsimp [Mrem]; positivity)
        _ = Cterm2 * lam * (r ^ homogDim n * (t ^ (-(homogDim n : ℝ)) * ε ^ (s + 1))) := by
            rw [mul_pow]; dsimp [Cterm2, Mrem]; ring
        _ = Cterm2 * lam * ε ^ (homogDim n + s + 1) := by rw [hpow_ε]
    have hpow_ratio : ε ^ (homogDim n + s + 1) ≤
        (5 / 2 : ℝ) ^ (homogDim n + s + 1) *
          (r / (r + dist x (W.center i))) ^ (homogDim n + s + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hε_pos.le hε_ratio _
    calc ‖f ψ_rem - ∫ y, czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖ₑ
        ≤ ‖f ψ_rem‖ₑ +
            ‖∫ y, czPoly n s W f i y * (schwartzEval ψ y - Q_T y) * (W.pou i y : ℂ) ∂μ‖ₑ :=
          eNorm_sub_le
      _ ≤ ENNReal.ofReal (Cterm1 * lam * ε ^ (homogDim n + s + 1)) +
            ENNReal.ofReal (Cterm2 * lam * ε ^ (homogDim n + s + 1)) := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hterm2_r
      _ = ENNReal.ofReal ((Cterm1 + Cterm2) * lam * ε ^ (homogDim n + s + 1)) := by
          rw [← ENNReal.ofReal_add (by dsimp [Cterm1]; positivity)
            (by dsimp [Cterm2]; positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((Cterm1 + Cterm2) * lam *
            ((5 / 2 : ℝ) ^ (homogDim n + s + 1) *
              (r / (r + dist x (W.center i))) ^ (homogDim n + s + 1))) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hpow_ratio
            (mul_nonneg (add_nonneg (by dsimp [Cterm1]; positivity)
              (by dsimp [Cterm2]; positivity)) hlam.le)
      _ = ENNReal.ofReal (C * lam *
            (r / (r + dist x (W.center i))) ^ (homogDim n + s + 1)) := by
          congr 1; dsimp [C]; ring

end RadialMaximalBounds

end PaperLib.CRHeisenberg
