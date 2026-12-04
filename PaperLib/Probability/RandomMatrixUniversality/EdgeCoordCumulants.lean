module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeTestDerivatives
public import PaperLib.Probability.RandomMatrixUniversality.EdgeGreenUpgrade

/-!
# Edge Green Function Single-Coordinate Cumulant Bounds

Under standard Lean axioms, single-coordinate Stein--Cumulant and `EdgeGreenUpgrade` bounds for
the Wigner--GUE
interpolation derivative at the spectral edge:

1. **Third- and fourth-derivative expectations**: `abs_integral_d3_edgeProductTest_le` (splitting
   off the nonlinear remainder and upgrading the leading linear `Tr((G B)^3)` term via
   `EdgeGreenUpgrade`) and `abs_integral_d4_edgeProductTest_le`.
2. **Off-diagonal and diagonal coordinates**: `abs_integral_offDiag_coord_le` (`L = 4` expansion)
   and `abs_integral_diag_coord_le` (`L = 2` expansion).
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexECC (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

section EdgeCoordCumulants

/-- Upgrade constant combining `edgeUpgradeConst` with the `edgeProductTestPartial_comp_bounds`
constants. -/
def edgeUpgradeFullConst (k : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  let C0 := edgePartialFDerivMax3 k
  let C1 := 10 * (k : ℝ) * edgePartialFDerivMax3 k
  let C2 := 40 * edgePartialFDerivMax3 k
  let C3 := 6 * edgePartialFDerivMax3 k * 256 ^ 3
  let C_gl := 6 * edgePartialFDerivMax3 k * 32 ^ 3
  edgeUpgradeConst c₂ μ * (C0 + C1 * (2 * (k : ℝ)) + C2 + C3 + C0 + C_gl)

theorem edgeUpgradeFullConst_nonneg (k : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) : 0 ≤ edgeUpgradeFullConst k c₂ μ := by
  unfold edgeUpgradeFullConst
  have := edgePartialFDerivMax3_nonneg k; have := edgeUpgradeConst_nonneg hc₂ hμ; positivity

/-- Constant for the `κ_3` (third directional derivative) off-diagonal term. -/
def edgeOffDiagK3 (k : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) +
    (k : ℝ) * (40 * edgePartialFDerivMax3 k + 12 * edgeUpgradeFullConst k c₂ μ)

@[simp] theorem edgeOffDiagK3_zero (c₂ : ℝ) (μ : ℕ → ℝ) : edgeOffDiagK3 0 c₂ μ = 0 := by
  simp [edgeOffDiagK3]

theorem edgeOffDiagK3_nonneg (k : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) : 0 ≤ edgeOffDiagK3 k c₂ μ := by
  unfold edgeOffDiagK3
  have := edgeD3SubConst_nonneg k; have := edgePartialFDerivMax3_nonneg k
  have := edgeUpgradeFullConst_nonneg k hc₂ hμ; positivity

/-- Constant for the `κ_4` (fourth directional derivative) off-diagonal term. -/
def edgeOffDiagK4 (k : ℕ) : ℝ :=
  edgeFdbConst k 4 (by omega) * (1600 + 1600 ^ 4 + 2 * 32 ^ 4)

theorem edgeOffDiagK4_nonneg (k : ℕ) : 0 ≤ edgeOffDiagK4 k := by
  unfold edgeOffDiagK4; have := edgeFdbConst_nonneg k 4 (by omega); positivity

/-- Constant for the `L = 4` (fifth directional derivative) off-diagonal remainder. -/
def edgeOffDiagK5 (k : ℕ) : ℝ := 2 * edgeFdbConst k 5 (by omega) * (256 ^ 5 + 32 ^ 5)

theorem edgeOffDiagK5_nonneg (k : ℕ) : 0 ≤ edgeOffDiagK5 k := by
  unfold edgeOffDiagK5; have := edgeFdbConst_nonneg k 5 (by omega); positivity

/-- Constant for the `L = 2` (second directional derivative) diagonal term. -/
def edgeDiagK2 (k : ℕ) : ℝ := edgeFdbConst k 2 (by omega) * (40 + 40 ^ 2 + 2 * 32 ^ 2)

theorem edgeDiagK2_nonneg (k : ℕ) : 0 ≤ edgeDiagK2 k := by
  unfold edgeDiagK2; have := edgeFdbConst_nonneg k 2 (by omega); positivity

/-- Constant for the `L = 2` (third directional derivative) diagonal remainder. -/
def edgeDiagK3 (k : ℕ) : ℝ := 2 * edgeFdbConst k 3 (by omega) * (256 ^ 3 + 32 ^ 3)

theorem edgeDiagK3_nonneg (k : ℕ) : 0 ≤ edgeDiagK3 k := by
  unfold edgeDiagK3; have := edgeFdbConst_nonneg k 3 (by omega); positivity

private lemma measurable_interp_matrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) :
    Measurable fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω := by
  change Measurable fun ω (i l : Fin N) ↦ (Real.cos θ • A ω + Real.sin θ • G ω) i l
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun l ↦ ?_
  have heq : (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) i l) =
      fun ω ↦ Real.cos θ • A ω i l + Real.sin θ • G ω i l := funext fun ω ↦ by simp
  rw [heq]
  exact ((measurable_const (a := Real.cos θ)).smul (hdata.hA_meas i l)).add
    ((measurable_const (a := Real.sin θ)).smul (hdata.hG_meas i l))

private lemma edgeCoord_basic_setup {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (E₁ E₂ : Fin k → ℝ) {η : ℝ} (hη : 0 < η)
    {δ_G : ℝ} {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    (M : Ω → Matrix (Fin N) (Fin N) ℂ) (hM : M = fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω) :
    B.IsHermitian ∧ (∀ ω, (M ω).IsHermitian) ∧ Measurable M ∧
      (∀ w ∈ edgePts E₁ E₂ η, w.im ≠ 0) ∧
      MeasurableSet {ω | M ω ∈ edgeResolventGood N (edgePts E₁ E₂ η) δ_G} := by
  subst hM
  have hM_meas := measurable_interp_matrix hdata
  have hpts_im : ∀ w ∈ edgePts E₁ E₂ η, w.im ≠ 0 :=
    fun w hw ↦ by rw [edgePts_im E₁ E₂ η hw]; exact hη.ne'
  exact ⟨isHermitian_of_elem hB_elem, fun ω ↦
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint])),
    hM_meas, hpts_im, (measurableSet_edgeResolventGood hpts_im δ_G).preimage hM_meas⟩

/-- Bound on `|E[∂_B^4 (edgeProductTest k ∘ smoothedEdgeCount)(M)]|` for off-diagonal `B`. -/
private lemma abs_integral_d4_edgeProductTest_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {A G : Ω → Matrix (Fin N) (Fin N) ℂ}
    {θ c₂ R : ℝ} {μ : ℕ → ℝ} (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (E₁ E₂ : Fin k → ℝ) {η : ℝ} (hη : 0 < η) {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4)
    (hp0 : 0 ≤ p_bad) (hbad : P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉
      edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad) {a j : Fin N} (haj : a ≠ j)
    {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    |∫ ω, iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 ∂P| ≤
      edgeOffDiagK4 k * (δ_G + η⁻¹ ^ 4 * p_bad) := by
  intro M
  set pts := edgePts E₁ E₂ η
  set E_edge : Set Ω := {ω | M ω ∈ edgeResolventGood N pts δ_G}
  obtain ⟨hB, hM_herm, hM_meas, _, hE_meas⟩ :=
    edgeCoord_basic_setup hdata E₁ E₂ hη (δ_G := δ_G) hB_elem M rfl
  let g4 : Ω → ℝ := fun ω ↦ iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
    (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0
  have hpt (ω : Ω) : |g4 ω| ≤ edgeFdbConst k 4 (by omega) * (1600 + 1600 ^ 4) * δ_G +
      E_edgeᶜ.indicator (fun _ ↦ 2 * edgeFdbConst k 4 (by omega) * 32 ^ 4 * η⁻¹ ^ 4) ω := by
    by_cases hω : ω ∈ E_edge
    · rw [Set.indicator_of_notMem (by simp [hω]), add_zero]
      have hYgood := (mem_edgeResolventGood_of_isHermitian (hM_herm ω)).mp hω
      have hfdb := abs_iteratedDeriv_edgeProductTest_comp_le (k := k) (m := 4) (by omega)
        (f := fun u q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)
        (fun q ↦ (contDiff_smoothedEdgeCount_add_smul (hM_herm ω) hB (E₁ q) (E₂ q) hη).of_le
          (by simp)) 0 (1600 * δ_G) (by positivity) fun q i hi ↦ by
          obtain ⟨hi1, hi4⟩ := Finset.mem_Icc.mp hi
          rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (hM_herm ω) hB
            (E₁ q) (E₂ q) hη hi1 0, abs_mul]
          simp only [zero_smul, add_zero]
          have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
          have hcf : |(-1 : ℝ) ^ i * ((i - 1).factorial : ℝ) / Real.pi| ≤
              ((i - 1).factorial : ℝ) := by
            rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
            exact div_le_self (Nat.cast_nonneg _) hpi
          obtain ⟨hd1, ho1⟩ := hYgood _ (mem_edgePts_left E₁ E₂ η q)
          obtain ⟨hd2, ho2⟩ := hYgood _ (mem_edgePts_right E₁ E₂ η q)
          interval_cases i
          · simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one] at hcf ⊢
            have b1 := abs_im_trace_mul_elem_le_of_edgeResolventGood haj hB_elem
              (ho1 a j haj) (ho1 j a haj.symm)
            have b2 := abs_im_trace_mul_elem_le_of_edgeResolventGood haj hB_elem
              (ho2 a j haj) (ho2 j a haj.symm)
            exact (mul_le_mul hcf (show _ ≤ 4 * δ_G by
              rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith))
              (abs_nonneg _) zero_le_one).trans (by linarith)
          · have b1 := abs_im_trace_mul_elem_sq_le_of_edgeResolventGood haj hB_elem hδ0.le hδ1
              (hd1 a) (hd1 j) (ho1 a j haj) (ho1 j a haj.symm)
            have b2 := abs_im_trace_mul_elem_sq_le_of_edgeResolventGood haj hB_elem hδ0.le hδ1
              (hd2 a) (hd2 j) (ho2 a j haj) (ho2 j a haj.symm)
            have hcf1 : |(-1 : ℝ) ^ 2 * ((2 - 1).factorial : ℝ) / Real.pi| ≤ 1 := by simpa using hcf
            exact (mul_le_mul hcf1 (show _ ≤ 20 * δ_G by
              rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith))
              (abs_nonneg _) zero_le_one).trans (by linarith)
          · have htr3 (w : ℂ) (hw : w ∈ pts) : ‖(((M ω - w • 1)⁻¹ * B) ^ 3).trace‖ ≤ 26 * δ_G := by
              obtain ⟨hdw, how⟩ := hYgood w hw
              have ho_aj := how a j haj; have ho_ja := how j a haj.symm
              rcases hB_elem with rfl | rfl
              · have hsub := norm_trace_mul_symmElementary_cube_sub_le_of_edgeResolventGood haj
                  hδ0.le hδ1 (hdw a) (hdw j) ho_aj ho_ja
                have hlin : ‖(3 : ℂ) * ((M ω - w • 1)⁻¹ a j + (M ω - w • 1)⁻¹ j a)‖ ≤ 6 * δ_G := by
                  rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
                  have hadd : ‖(M ω - w • 1)⁻¹ a j + (M ω - w • 1)⁻¹ j a‖ ≤ 2 * δ_G :=
                    (norm_add_le _ _).trans (by linarith)
                  exact (mul_le_mul_of_nonneg_left hadd (by norm_num)).trans_eq (by ring)
                have htr := norm_le_insert'
                  ((((M ω - w • 1)⁻¹ * Matrix.symmElementary a j) ^ 3).trace)
                  ((3 : ℂ) * ((M ω - w • 1)⁻¹ a j + (M ω - w • 1)⁻¹ j a))
                nlinarith
              · have hsub := norm_trace_mul_skewHermitianElementary_cube_sub_le_of_edgeResolventGood
                  haj hδ0.le hδ1 (hdw a) (hdw j) ho_aj ho_ja
                have hlin : ‖(3 : ℂ) * Complex.I *
                    ((M ω - w • 1)⁻¹ j a - (M ω - w • 1)⁻¹ a j)‖ ≤ 6 * δ_G := by
                  rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I, mul_one]
                  have hsubn : ‖(M ω - w • 1)⁻¹ j a - (M ω - w • 1)⁻¹ a j‖ ≤ 2 * δ_G :=
                    (norm_sub_le _ _).trans (by linarith)
                  exact (mul_le_mul_of_nonneg_left hsubn (by norm_num)).trans_eq (by ring)
                have htr := norm_le_insert'
                  ((((M ω - w • 1)⁻¹ * Matrix.skewHermitianElementary a j) ^ 3).trace)
                  ((3 : ℂ) * Complex.I * ((M ω - w • 1)⁻¹ j a - (M ω - w • 1)⁻¹ a j))
                nlinarith
            have htr_r := htr3 _ (mem_edgePts_right E₁ E₂ η q)
            have htr_l := htr3 _ (mem_edgePts_left E₁ E₂ η q)
            have hcf2 : |(-1 : ℝ) ^ 3 * ((3 - 1).factorial : ℝ) / Real.pi| ≤ 2 := by simpa using hcf
            exact (mul_le_mul hcf2 (show _ ≤ 52 * δ_G from
              (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans (by linarith)))
              (abs_nonneg _) (by norm_num)).trans (by linarith)
          · have b1 := abs_im_trace_mul_elem_pow_four_le_of_edgeResolventGood haj hB_elem hδ0.le hδ1
              (hd1 a) (hd1 j) (ho1 a j haj) (ho1 j a haj.symm)
            have b2 := abs_im_trace_mul_elem_pow_four_le_of_edgeResolventGood haj hB_elem hδ0.le hδ1
              (hd2 a) (hd2 j) (ho2 a j haj) (ho2 j a haj.symm)
            have hcf6 : |(-1 : ℝ) ^ 4 * ((4 - 1).factorial : ℝ) / Real.pi| ≤ 3 := by
              rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_pos Real.pi_pos, show (4 - 1 : ℕ) = 3 by rfl,
                show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat, abs_of_pos (by norm_num),
                div_le_iff₀ Real.pi_pos]
              linarith [Real.two_le_pi]
            exact (mul_le_mul hcf6 (show _ ≤ 512 * δ_G by
              rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith))
              (abs_nonneg _) (by norm_num)).trans (by linarith)
      have hδ4 : δ_G ^ 4 ≤ δ_G := by
        have : δ_G ^ 3 ≤ 1 := pow_le_one₀ hδ0.le (by linarith)
        nlinarith [pow_succ δ_G 3]
      have hmp : (1600 * δ_G) ^ 4 = 1600 ^ 4 * δ_G ^ 4 := mul_pow _ _ _
      have hpoly : 1600 * δ_G + (1600 * δ_G) ^ 4 ≤ (1600 + 1600 ^ 4) * δ_G := by nlinarith
      exact hfdb.trans ((mul_le_mul_of_nonneg_left hpoly
        (edgeFdbConst_nonneg k 4 (by omega))).trans_eq (by ring))
    · rw [Set.indicator_of_mem hω]
      have h0 : 0 ≤ edgeFdbConst k 4 (by omega) * (1600 + 1600 ^ 4) * δ_G := by
        have := edgeFdbConst_nonneg k 4 (by omega); positivity
      have hgl := (abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη hB_elem (hM_herm ω)
        (m := 4) (by omega) (by omega) 0).2
      linarith
  have hm : Measurable g4 := by
    have heq : g4 = fun ω ↦ iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (hermPart (M ω) + u • B) (E₁ q) (E₂ q) η)) 0 :=
      funext fun ω ↦ by dsimp only [g4]; simp_rw [hermPart_eq_self (hM_herm ω)]
    rw [heq]
    exact (continuous_iteratedDeriv_comp_pi
      (fun y q ↦ contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart y) hB (E₁ q) (E₂ q) hη)
      (fun q i ↦ continuous_iteratedDeriv_smoothedEdgeCount_hermPart hB (E₁ q) (E₂ q) hη i)
      4 (edgeProductTest k) (contDiff_edgeProductTest k)).measurable.comp hM_meas
  have hmaj_int : Integrable (fun ω ↦ edgeFdbConst k 4 (by omega) * (1600 + 1600 ^ 4) * δ_G +
      E_edgeᶜ.indicator (fun _ ↦ 2 * edgeFdbConst k 4 (by omega) * 32 ^ 4 * η⁻¹ ^ 4) ω) P :=
    (integrable_const _).add ((integrable_const _).indicator hE_meas.compl)
  have hg4_int : Integrable (fun ω ↦ |g4 ω|) P :=
    hmaj_int.mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt ω)
  refine (abs_integral_le_integral_abs).trans ((integral_mono hg4_int hmaj_int hpt).trans ?_)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas.compl),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas.compl,
    smul_eq_mul]
  have hC := edgeFdbConst_nonneg k 4 (by omega)
  have hpb : P.real E_edgeᶜ * (2 * edgeFdbConst k 4 (by omega) * 32 ^ 4 * η⁻¹ ^ 4) ≤
      p_bad * (2 * edgeFdbConst k 4 (by omega) * 32 ^ 4 * η⁻¹ ^ 4) :=
    mul_le_mul_of_nonneg_right hbad (by positivity)
  have hη4 : 0 ≤ η⁻¹ ^ 4 := pow_nonneg (inv_nonneg.mpr hη.le) 4
  have hfac : (1600 + 1600 ^ 4) * δ_G + p_bad * (2 * 32 ^ 4 * η⁻¹ ^ 4) ≤
      (1600 + 1600 ^ 4 + 2 * 32 ^ 4) * (δ_G + η⁻¹ ^ 4 * p_bad) := by nlinarith
  refine (add_le_add le_rfl hpb).trans ?_
  unfold edgeOffDiagK4
  calc edgeFdbConst k 4 (by omega) * (1600 + 1600 ^ 4) * δ_G +
        p_bad * (2 * edgeFdbConst k 4 (by omega) * 32 ^ 4 * η⁻¹ ^ 4)
      = edgeFdbConst k 4 (by omega) * ((1600 + 1600 ^ 4) * δ_G +
          p_bad * (2 * 32 ^ 4 * η⁻¹ ^ 4)) := by ring
    _ ≤ edgeFdbConst k 4 (by omega) *
          ((1600 + 1600 ^ 4 + 2 * 32 ^ 4) * (δ_G + η⁻¹ ^ 4 * p_bad)) :=
        mul_le_mul_of_nonneg_left hfac hC
    _ = _ := by ring

private lemma abs_integral_edgeProductTestPartial_mul_X3_le {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (hR_small : 32 * R ≤ 1)
    {E₁ E₂ : Fin k → ℝ} (hE₁ : ∀ r, (3 / 2 : ℝ) ≤ E₁ r) (hE₂ : ∀ r, (3 / 2 : ℝ) ≤ E₂ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4) (hp0 : 0 ≤ p_bad)
    (hbad : P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉
      edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad)
    {a j : Fin N} (haj : a ≠ j) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    (r : Fin k) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    |∫ ω, edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η) *
        iteratedDeriv 3 (fun u : ℝ ↦ smoothedEdgeCount (M ω + u • B) (E₁ r) (E₂ r) η) 0 ∂P| ≤
      (40 * edgePartialFDerivMax3 k + 12 * edgeUpgradeFullConst k c₂ μ) *
        (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) := by
  intro M
  set pts := edgePts E₁ E₂ η
  set E_edge : Set Ω := {ω | M ω ∈ edgeResolventGood N pts δ_G}
  obtain ⟨hB, hM_herm, hM_meas, hpts_im, hE_meas⟩ :=
    edgeCoord_basic_setup hdata E₁ E₂ hη (δ_G := δ_G) hB_elem M rfl
  have hη_ge1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  set C0 : ℝ := edgePartialFDerivMax3 k
  set C1 : ℝ := 10 * (k : ℝ) * edgePartialFDerivMax3 k
  set C2 : ℝ := 40 * edgePartialFDerivMax3 k
  set C3 : ℝ := 6 * edgePartialFDerivMax3 k * 256 ^ 3
  set C_gl : ℝ := 6 * edgePartialFDerivMax3 k * 32 ^ 3
  set K_up : ℝ := edgeUpgradeFullConst k c₂ μ
  have hC0_nn : 0 ≤ C0 := edgePartialFDerivMax3_nonneg k
  let ψr : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y ↦
    ((edgeProductTestPartial k r
      (fun q ↦ smoothedEdgeCount (hermPart Y) (E₁ q) (E₂ q) η) : ℝ) : ℂ)
  obtain ⟨hψ_cd, hψ_cont, hψ_dc, hψ_bdd, hψ_db, hψ_w, hψ_d2, hψ_dg, hψ_g, hψ_gl⟩ :=
    edgeProductTestPartial_comp_bounds (N := N) E₁ E₂ hη hη1 r
  have hmeas_ψ : Measurable (fun ω ↦ ψr (M ω)) := by
    have heq : (fun ω ↦ ψr (M ω)) = fun ω ↦ ψr (hermPart (M ω)) :=
      funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]
    rw [heq]; exact hψ_cont.measurable.comp hM_meas
  have htr_gl_bd (ω : Ω) (w : ℂ) (hw : w ∈ pts) :
      ‖(((M ω - w • 1)⁻¹ * B) ^ 3).trace‖ ≤ 8 * η⁻¹ ^ 3 := by
    have hsupp : ∀ p q, (p ≠ a ∨ q ≠ j) → (p ≠ j ∨ q ≠ a) → B p q = 0 :=
      hB_elem.elim (fun h ↦ h ▸ symmElementary_supp_of_ne)
        (fun h ↦ h ▸ skewHermitianElementary_supp_of_ne)
    have hBe : ‖B a j‖ ≤ 1 ∧ ‖B j a‖ ≤ 1 := by
      rcases hB_elem with rfl | rfl <;> simp [haj, haj.symm]
    have hzw : 0 < w.im := by rw [edgePts_im E₁ E₂ η hw]; exact hη
    have hGw : ∀ u v, ‖(M ω - w • 1)⁻¹ u v‖ ≤ η⁻¹ := fun u v ↦ by
      simpa [edgePts_im E₁ E₂ η hw] using norm_resolvent_apply_le_inv_im (hM_herm ω) hzw u v
    have h := norm_trace_mul_rankTwo_pow_le_of_entry_bound (m := 3) (inv_nonneg.mpr hη.le)
      hsupp hBe.1 hBe.2 hGw (by omega)
    simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using h
  have hint_w (w : ℂ) (hw : w ∈ pts) :
      Integrable (fun ω ↦ ψr (M ω) * (((M ω - w • 1)⁻¹ * B) ^ 3).trace) P := by
    let trCLM : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
      (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    have htr_m : Measurable (fun ω ↦ (((M ω - w • 1)⁻¹ * B) ^ 3).trace) := by
      have heq : (fun ω ↦ (((M ω - w • 1)⁻¹ * B) ^ 3).trace) = fun ω ↦
          trCLM (((hermPart (M ω) - w • 1)⁻¹ * B) ^ 3) :=
        funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]; rfl
      rw [heq]
      exact (trCLM.continuous.comp (((continuous_resolvent_hermPart (N := N)
        (hpts_im w hw)).mul continuous_const).pow 3)).measurable.comp hM_meas
    refine (integrable_const (C0 * (8 * η⁻¹ ^ 3))).mono'
      (hmeas_ψ.mul htr_m).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    have hψ_b : ‖ψr (M ω)‖ ≤ C0 := by
      have := hψ_bdd (M ω); rwa [hermPart_eq_self (hM_herm ω)] at this
    exact mul_le_mul hψ_b (htr_gl_bd ω w hw) (norm_nonneg _) hC0_nn
  have hpt (w : ℂ) (hw : w ∈ pts) :
      ‖∫ ω, ψr (M ω) * (((M ω - w • 1)⁻¹ * B) ^ 3).trace ∂P‖ ≤
        (20 * C0 + 6 * K_up) * (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G +
          (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ + η⁻¹ ^ 7 * p_bad) := by
    have hw_im : w.im = η := edgePts_im E₁ E₂ η hw
    have hw_re : 3 / 2 ≤ w.re := edgePts_re_ge hE₁ hE₂ hw
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.pos r
    have hup (u v : Fin N) (huv : u ≠ v) :
        ‖∫ ω, ψr (M ω) * (M ω - w • 1)⁻¹ u v ∂P‖ ≤
          K_up * (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G +
            (N : ℝ)⁻¹ + η⁻¹ ^ 7 * p_bad) := by
      have h4le10 : 4 * (k : ℝ) * C0 ≤ C1 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; dsimp only [C1, C0]; nlinarith
      have hward_up : ∀ ω ∈ E_edge, ∀ l, l ≠ u → ∀ B',
          (B' = Matrix.symmElementary u l ∨ B' = Matrix.skewHermitianElementary u l) →
          ‖deriv (fun t : ℝ ↦ ψr ((Real.cos θ • A ω + Real.sin θ • G ω) + t • B')) 0‖ ≤
            C1 * ∑ w' ∈ pts,
              (‖((Real.cos θ • A ω + Real.sin θ • G ω) - w' • 1)⁻¹ l u‖ +
                ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w' • 1)⁻¹ u l‖) := by
        intro ω _ l hlu B' hB'
        have h1 := hψ_w hlu B' hB' (M ω) (hM_herm ω)
        have hsum : ∑ w' ∈ pts, (‖(M ω - w' • 1)⁻¹ u l‖ + ‖(M ω - w' • 1)⁻¹ l u‖) =
            ∑ w' ∈ pts, (‖(M ω - w' • 1)⁻¹ l u‖ + ‖(M ω - w' • 1)⁻¹ u l‖) :=
          Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
        rw [hsum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h4le10
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hup0 := norm_integral_test_mul_resolvent_offDiag_le (P := P) (A := A) (G := G)
        (θ := θ) (c₂ := c₂) (R := R) (μ := μ) (z := w) (a := u) (k := v) (pts := pts)
        (E_edge := E_edge) (δ_G := δ_G) (C0 := C0) (C1 := C1) (C2 := C2) (C3 := C3)
        (C_gl := C_gl * η⁻¹ ^ 3) hdata hN (by rw [hw_im]; exact hη) hw_re hR_small huv hw
        (fun z hz ↦ by rw [hw_im, edgePts_im E₁ E₂ η hz]) hE_meas hδ0 hδ1
        (fun ω hω z hz i ↦ ((mem_edgeResolventGood_of_isHermitian (hM_herm ω)).mp hω z hz).1 i)
        (fun ω hω z hz i l hil ↦
          ((mem_edgeResolventGood_of_isHermitian (hM_herm ω)).mp hω z hz).2 i l hil)
        hC0_nn (by positivity) (by positivity) (by positivity) (by positivity)
        (fun B' hB' Y ↦ hψ_cd Y B' hB') hψ_cont hψ_dc hψ_bdd hψ_db hward_up
        (fun ω hω l hlu B' hB' ↦ hψ_d2 hlu B' hB' hδ0 hδ1 (M ω) (hM_herm ω) hω)
        (fun ω hω ↦ (hψ_dg u hδ0 hδ1 (M ω) (hM_herm ω) hω).trans (by
          have : 40 * δ_G ≤ 10 := by linarith
          have : 10 * C0 ≤ C1 := by dsimp only [C1, C0]; nlinarith
          nlinarith))
        (fun l B' hB' Y t hG8 m hm1 hm3 ↦ hψ_g u l B' hB' Y t hG8 m hm1 hm3)
        (fun l B' hB' Y t m hm1 hm3 ↦ hψ_gl u l B' hB' Y t m hm1 hm3)
      refine hup0.trans ?_
      rw [hw_im, max_eq_right hη_ge1]
      have hcard : (pts.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast card_edgePts_le E₁ E₂ η
      have hC1_nn : 0 ≤ C1 := by positivity
      have hC2_nn : 0 ≤ C2 := by positivity
      have hC3_nn : 0 ≤ C3 := by positivity
      have hCgl_nn : 0 ≤ C_gl := by positivity
      have h1 : C0 + C1 * (pts.card : ℝ) + C2 + C3 ≤
          C0 + C1 * (2 * (k : ℝ)) + C2 + C3 + C0 + C_gl := by
        have := mul_le_mul_of_nonneg_left hcard hC1_nn; linarith
      have h2 : (C0 + C_gl * η⁻¹ ^ 3) * η⁻¹ ^ 4 * P.real E_edgeᶜ ≤
          (C0 + C1 * (2 * (k : ℝ)) + C2 + C3 + C0 + C_gl) * (η⁻¹ ^ 7 * p_bad) := by
        have hη47 : η⁻¹ ^ 4 ≤ η⁻¹ ^ 7 := pow_le_pow_right₀ hη_ge1 (by omega)
        have h3 : (C0 + C_gl * η⁻¹ ^ 3) * η⁻¹ ^ 4 ≤ (C0 + C_gl) * η⁻¹ ^ 7 := by
          have : C0 * η⁻¹ ^ 4 + C_gl * η⁻¹ ^ 7 ≤ (C0 + C_gl) * η⁻¹ ^ 7 := by nlinarith
          calc (C0 + C_gl * η⁻¹ ^ 3) * η⁻¹ ^ 4 = C0 * η⁻¹ ^ 4 + C_gl * η⁻¹ ^ 7 := by ring
            _ ≤ _ := this
        have h4 : (C0 + C_gl) * η⁻¹ ^ 7 * P.real E_edgeᶜ ≤ (C0 + C_gl) * (η⁻¹ ^ 7 * p_bad) :=
          (mul_le_mul_of_nonneg_left hbad
            (by positivity : 0 ≤ (C0 + C_gl) * η⁻¹ ^ 7)).trans_eq (by ring)
        have h5 : C0 + C_gl ≤ C0 + C1 * (2 * (k : ℝ)) + C2 + C3 + C0 + C_gl := by
          have : 0 ≤ C1 * (2 * (k : ℝ)) := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_right h3 measureReal_nonneg).trans
          (h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
      have hsum_le : (C0 + C1 * (pts.card : ℝ) + C2 + C3) *
            (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹) +
          (C0 + C_gl * η⁻¹ ^ 3) * η⁻¹ ^ 4 * P.real E_edgeᶜ ≤
          (C0 + C1 * (2 * (k : ℝ)) + C2 + C3 + C0 + C_gl) *
            (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
              η⁻¹ ^ 7 * p_bad) :=
        (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) h2).trans_eq (by ring)
      dsimp only [K_up, edgeUpgradeFullConst]
      exact (mul_le_mul_of_nonneg_left hsum_le
        (edgeUpgradeConst_nonneg hdata.hc₂_nonneg hdata.hμ_nonneg)).trans_eq (by ring)
    let lin : Ω → ℂ := fun ω ↦
      if B = Matrix.symmElementary a j then
        (3 : ℂ) * ((M ω - w • 1)⁻¹ a j + (M ω - w • 1)⁻¹ j a)
      else (3 : ℂ) * Complex.I * ((M ω - w • 1)⁻¹ j a - (M ω - w • 1)⁻¹ a j)
    have hint_G (u v : Fin N) : Integrable (fun ω ↦ ψr (M ω) * (M ω - w • 1)⁻¹ u v) P := by
      have hG_meas : Measurable (fun ω ↦ (M ω - w • 1)⁻¹ u v) := by
        have heq : (fun ω ↦ (M ω - w • 1)⁻¹ u v) = fun ω ↦ (hermPart (M ω) - w • 1)⁻¹ u v :=
          funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]
        rw [heq]
        exact (((continuous_apply v).comp ((continuous_apply u).comp
          (continuous_resolvent_hermPart (N := N) (hpts_im w hw)))).measurable).comp hM_meas
      refine (integrable_const (C0 * η⁻¹)).mono' (hmeas_ψ.mul hG_meas).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      have hψ_b : ‖ψr (M ω)‖ ≤ C0 := by
        have := hψ_bdd (M ω); rwa [hermPart_eq_self (hM_herm ω)] at this
      have hzw : 0 < w.im := by rw [hw_im]; exact hη
      have hG_b : ‖(M ω - w • 1)⁻¹ u v‖ ≤ η⁻¹ := by
        simpa [hw_im] using norm_resolvent_apply_le_inv_im (hM_herm ω) hzw u v
      exact mul_le_mul hψ_b hG_b (norm_nonneg _) hC0_nn
    have hlin_int : Integrable (fun ω ↦ ψr (M ω) * lin ω) P := by
      by_cases hBs : B = Matrix.symmElementary a j
      · exact (((hint_G a j).const_mul (3 : ℂ)).add ((hint_G j a).const_mul (3 : ℂ))).congr
          (.of_forall fun ω ↦ by simp only [Pi.add_apply, lin, hBs, ↓reduceIte]; ring)
      · exact (((hint_G j a).const_mul ((3 : ℂ) * Complex.I)).sub
          ((hint_G a j).const_mul ((3 : ℂ) * Complex.I))).congr
          (.of_forall fun ω ↦ by simp only [Pi.sub_apply, lin, hBs, ↓reduceIte]; ring)
    have hrem_int : Integrable (fun ω ↦
        ψr (M ω) * ((((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω)) P :=
      ((hint_w w hw).sub hlin_int).congr (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
    have h3I : ‖(3 : ℂ) * Complex.I‖ = 3 := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
    have hlin_bd : ‖∫ ω, ψr (M ω) * lin ω ∂P‖ ≤
        6 * K_up * (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G +
          (N : ℝ)⁻¹ + η⁻¹ ^ 7 * p_bad) := by
      dsimp only [lin]; split_ifs
      · have heq : (fun ω ↦ ψr (M ω) * ((3 : ℂ) * ((M ω - w • 1)⁻¹ a j + (M ω - w • 1)⁻¹ j a))) =
            fun ω ↦ (3 : ℂ) * (ψr (M ω) * (M ω - w • 1)⁻¹ a j) +
              (3 : ℂ) * (ψr (M ω) * (M ω - w • 1)⁻¹ j a) := funext fun ω ↦ by ring
        rw [heq, integral_add ((hint_G a j).const_mul _) ((hint_G j a).const_mul _),
          integral_const_mul, integral_const_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
        linarith [hup a j haj, hup j a haj.symm]
      · have heq : (fun ω ↦ ψr (M ω) * ((3 : ℂ) * Complex.I *
              ((M ω - w • 1)⁻¹ j a - (M ω - w • 1)⁻¹ a j))) =
            fun ω ↦ ((3 : ℂ) * Complex.I) * (ψr (M ω) * (M ω - w • 1)⁻¹ j a) -
              ((3 : ℂ) * Complex.I) * (ψr (M ω) * (M ω - w • 1)⁻¹ a j) := funext fun ω ↦ by ring
        rw [heq, integral_sub ((hint_G j a).const_mul _) ((hint_G a j).const_mul _),
          integral_const_mul, integral_const_mul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, h3I, norm_mul, h3I]; linarith [hup a j haj, hup j a haj.symm]
    have hrem_pt (ω : Ω) : ‖ψr (M ω) * ((((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω)‖ ≤
        20 * C0 * δ_G ^ 2 + E_edgeᶜ.indicator (fun _ ↦ 20 * C0 * η⁻¹ ^ 7) ω := by
      rw [norm_mul]
      have hψ_le : ‖ψr (M ω)‖ ≤ C0 := by
        have := hψ_bdd (M ω); rwa [hermPart_eq_self (hM_herm ω)] at this
      by_cases hω : ω ∈ E_edge
      · rw [Set.indicator_of_notMem (by simp [hω]), add_zero]
        obtain ⟨hdw, how⟩ := (mem_edgeResolventGood_of_isHermitian (hM_herm ω)).mp hω w hw
        have hdiff : ‖(((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω‖ ≤ 20 * δ_G ^ 2 := by
          rcases hB_elem with rfl | rfl
          · simpa [lin] using norm_trace_mul_symmElementary_cube_sub_le_of_edgeResolventGood
              haj hδ0.le hδ1 (hdw a) (hdw j) (how a j haj) (how j a haj.symm)
          · have hne : Matrix.skewHermitianElementary a j ≠ Matrix.symmElementary a j :=
              fun heq ↦ by have h0 := congrArg Complex.im (congrFun (congrFun heq a) j)
                           simp [haj] at h0
            simpa [lin, hne] using
              norm_trace_mul_skewHermitianElementary_cube_sub_le_of_edgeResolventGood
                haj hδ0.le hδ1 (hdw a) (hdw j) (how a j haj) (how j a haj.symm)
        exact (mul_le_mul hψ_le hdiff (norm_nonneg _) hC0_nn).trans_eq (by ring)
      · rw [Set.indicator_of_mem hω]
        have hzw : 0 < w.im := by rw [hw_im]; exact hη
        have htr_gl := htr_gl_bd ω w hw
        have hlin_gl : ‖lin ω‖ ≤ 6 * η⁻¹ := by
          have h1 : ‖(M ω - w • 1)⁻¹ a j‖ ≤ η⁻¹ := by
            simpa [hw_im] using norm_resolvent_apply_le_inv_im (hM_herm ω) hzw a j
          have h2 : ‖(M ω - w • 1)⁻¹ j a‖ ≤ η⁻¹ := by
            simpa [hw_im] using norm_resolvent_apply_le_inv_im (hM_herm ω) hzw j a
          dsimp only [lin]; split_ifs
          · rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
            have hadd : ‖(M ω - w • 1)⁻¹ a j + (M ω - w • 1)⁻¹ j a‖ ≤ 2 * η⁻¹ :=
              (norm_add_le _ _).trans (by linarith)
            exact (mul_le_mul_of_nonneg_left hadd (by norm_num)).trans_eq (by ring)
          · rw [norm_mul, h3I]
            have hsubn : ‖(M ω - w • 1)⁻¹ j a - (M ω - w • 1)⁻¹ a j‖ ≤ 2 * η⁻¹ :=
              (norm_sub_le _ _).trans (by linarith)
            exact (mul_le_mul_of_nonneg_left hsubn (by norm_num)).trans_eq (by ring)
        have hη17 : η⁻¹ ≤ η⁻¹ ^ 7 := by simpa using pow_le_pow_right₀ hη_ge1 (by omega : 1 ≤ 7)
        have hη37 : η⁻¹ ^ 3 ≤ η⁻¹ ^ 7 := pow_le_pow_right₀ hη_ge1 (by omega)
        have hdiff : ‖(((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω‖ ≤ 20 * η⁻¹ ^ 7 :=
          (norm_sub_le _ _).trans (by nlinarith)
        have h0 : 0 ≤ 20 * C0 * δ_G ^ 2 := by positivity
        have h1 := mul_le_mul hψ_le hdiff (norm_nonneg _) hC0_nn
        linarith
    have hrem_bd : ‖∫ ω, ψr (M ω) * ((((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω) ∂P‖ ≤
        20 * C0 * (δ_G ^ 2 + η⁻¹ ^ 7 * p_bad) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmaj_int : Integrable (fun ω ↦ 20 * C0 * δ_G ^ 2 +
          E_edgeᶜ.indicator (fun _ ↦ 20 * C0 * η⁻¹ ^ 7) ω) P :=
        (integrable_const _).add ((integrable_const _).indicator hE_meas.compl)
      refine (integral_mono hrem_int.norm hmaj_int hrem_pt).trans ?_
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas.compl),
        integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas.compl,
        smul_eq_mul]
      have hpb := mul_le_mul_of_nonneg_right hbad (by positivity : 0 ≤ 20 * C0 * η⁻¹ ^ 7)
      exact (add_le_add le_rfl hpb).trans_eq (by ring)
    have hsplit_w : ∫ ω, ψr (M ω) * (((M ω - w • 1)⁻¹ * B) ^ 3).trace ∂P =
        (∫ ω, ψr (M ω) * lin ω ∂P) +
        ∫ ω, ψr (M ω) * ((((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω) ∂P := by
      rw [← integral_add hlin_int hrem_int]
      exact integral_congr_ae (.of_forall fun ω ↦ by ring)
    rw [hsplit_w]
    have hrem_bd' : ‖∫ ω, ψr (M ω) * ((((M ω - w • 1)⁻¹ * B) ^ 3).trace - lin ω) ∂P‖ ≤
        20 * C0 * (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) :=
      hrem_bd.trans (mul_le_mul_of_nonneg_left
        (by have : 0 ≤ ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ := by positivity
            linarith) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add hlin_bd hrem_bd').trans_eq (by ring))
  let w₁ : ℂ := (E₁ r : ℂ) + Complex.I * (η : ℂ)
  let w₂ : ℂ := (E₂ r : ℂ) + Complex.I * (η : ℂ)
  have hX3_eq (ω : Ω) :
      edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η) *
          iteratedDeriv 3 (fun u : ℝ ↦ smoothedEdgeCount (M ω + u • B) (E₁ r) (E₂ r) η) 0 =
        (-2 / Real.pi) *
          (ψr (M ω) * (((M ω - w₂ • 1)⁻¹ * B) ^ 3).trace -
           ψr (M ω) * (((M ω - w₁ • 1)⁻¹ * B) ^ 3).trace).im := by
    dsimp only [ψr]
    rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (hM_herm ω) hB (E₁ r) (E₂ r) hη
      (by omega) 0, hermPart_eq_self (hM_herm ω)]
    simp only [zero_smul, add_zero, show (3 - 1 : ℕ).factorial = 2 by decide, Nat.cast_ofNat,
      show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul, ← mul_sub, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  simp_rw [hX3_eq]
  have hsub_i : Integrable (fun ω ↦ ψr (M ω) * (((M ω - w₂ • 1)⁻¹ * B) ^ 3).trace -
      ψr (M ω) * (((M ω - w₁ • 1)⁻¹ * B) ^ 3).trace) P :=
    (hint_w w₂ (mem_edgePts_right E₁ E₂ η r)).sub (hint_w w₁ (mem_edgePts_left E₁ E₂ η r))
  have him_comm : ∫ ω, (ψr (M ω) * (((M ω - w₂ • 1)⁻¹ * B) ^ 3).trace -
      ψr (M ω) * (((M ω - w₁ • 1)⁻¹ * B) ^ 3).trace).im ∂P =
      ((∫ ω, ψr (M ω) * (((M ω - w₂ • 1)⁻¹ * B) ^ 3).trace ∂P) -
        ∫ ω, ψr (M ω) * (((M ω - w₁ • 1)⁻¹ * B) ^ 3).trace ∂P).im := by
    rw [← integral_sub (hint_w w₂ (mem_edgePts_right E₁ E₂ η r))
        (hint_w w₁ (mem_edgePts_left E₁ E₂ η r)),
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hsub_i]
    rfl
  rw [integral_const_mul, abs_mul, him_comm]
  have hpi2 : |-2 / Real.pi| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
      div_le_one Real.pi_pos]
    exact Real.two_le_pi
  refine (mul_le_of_le_one_left (abs_nonneg _) hpi2).trans
    ((Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_))
  exact (add_le_add (hpt w₂ (mem_edgePts_right E₁ E₂ η r))
    (hpt w₁ (mem_edgePts_left E₁ E₂ η r))).trans_eq (by ring)

/-- Bound on `|E[∂_B^3 (edgeProductTest k ∘ smoothedEdgeCount)(M)]|` for off-diagonal `B`,
splitting off the nonlinear remainder and upgrading the leading linear `Tr((G B)^3)` term via
`EdgeGreenUpgrade`. -/
private lemma abs_integral_d3_edgeProductTest_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (hR_small : 32 * R ≤ 1)
    {E₁ E₂ : Fin k → ℝ} (hE₁ : ∀ r, (3 / 2 : ℝ) ≤ E₁ r) (hE₂ : ∀ r, (3 / 2 : ℝ) ≤ E₂ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4) (hp0 : 0 ≤ p_bad)
    (hbad : P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉
      edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad)
    {a j : Fin N} (haj : a ≠ j) {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    |∫ ω, iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 ∂P| ≤
      edgeOffDiagK3 k c₂ μ *
        (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) := by
  intro M
  set pts := edgePts E₁ E₂ η
  set E_edge : Set Ω := {ω | M ω ∈ edgeResolventGood N pts δ_G}
  obtain ⟨hB, hM_herm, hM_meas, _, hE_meas⟩ :=
    edgeCoord_basic_setup hdata E₁ E₂ hη (δ_G := δ_G) hB_elem M rfl
  have hη_ge1 : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  set C0 := edgePartialFDerivMax3 k
  set K_up := edgeUpgradeFullConst k c₂ μ
  have hC0_nn : 0 ≤ C0 := edgePartialFDerivMax3_nonneg k
  let X3 : Ω → Fin k → ℝ := fun ω r ↦
    iteratedDeriv 3 (fun u : ℝ ↦ smoothedEdgeCount (M ω + u • B) (E₁ r) (E₂ r) η) 0
  let g3 : Ω → ℝ := fun ω ↦
    iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
      (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0
  let rem3 : Ω → ℝ := fun ω ↦ g3 ω -
    ∑ r : Fin k, edgeProductTestPartial k r
      (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η) * X3 ω r
  have hψ_bdd0 (r : Fin k) (ω : Ω) :
      |edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η)| ≤ C0 := by
    have h0 := norm_iteratedFDeriv_edgeProductTestPartial_le_max3 (i := 0) (by omega) r
      (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η)
    simpa [norm_iteratedFDeriv_zero] using h0
  have hG_gl (ω : Ω) (E : ℝ) (u v : Fin N) :
      ‖(M ω + (0 : ℝ) • B - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤ η⁻¹ := by
    have hz : 0 < ((E : ℂ) + Complex.I * (η : ℂ)).im := by simpa using hη
    simpa using norm_resolvent_apply_le_inv_im (hM_herm ω) hz u v
  have hψX_int (r : Fin k) : Integrable (fun ω ↦
      edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η) * X3 ω r) P := by
    have hψ_m : Measurable (fun ω ↦ edgeProductTestPartial k r
        (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η)) := by
      have heq : (fun ω ↦ edgeProductTestPartial k r
          (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η)) = fun ω ↦
          edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (hermPart (M ω)) (E₁ q) (E₂ q) η) :=
        funext fun ω ↦ by simp_rw [hermPart_eq_self (hM_herm ω)]
      rw [heq]
      exact ((contDiff_edgeProductTestPartial k r).continuous.comp (continuous_pi fun q ↦
        (continuous_smoothedEdgeCount_hermitian (N := N) (E₁ q) (E₂ q) hη).comp
          (continuous_hermPart.subtype_mk isHermitian_hermPart))).measurable.comp hM_meas
    have hX3_m : Measurable (fun ω ↦ X3 ω r) := by
      have heq : (fun ω ↦ X3 ω r) = fun ω ↦ iteratedDeriv 3 (fun u : ℝ ↦
          smoothedEdgeCount (hermPart (M ω) + u • B) (E₁ r) (E₂ r) η) 0 := funext fun ω ↦ by
        dsimp only [X3]; simp_rw [hermPart_eq_self (hM_herm ω)]
      rw [heq]
      exact (continuous_iteratedDeriv_smoothedEdgeCount_hermPart hB (E₁ r) (E₂ r) hη 3).measurable
        |>.comp hM_meas
    refine (integrable_const (C0 * (2 * 2 ^ 4 * η⁻¹ ^ 3))).mono'
      (hψ_m.mul hX3_m).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hX3b := abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound (hM_herm ω) hB hB_elem
      (E₁ r) (E₂ r) hη (inv_nonneg.mpr hη.le) (m := 3) (by omega) 0
      (hG_gl ω (E₁ r)) (hG_gl ω (E₂ r))
    exact mul_le_mul (hψ_bdd0 r ω) (by simpa using hX3b) (abs_nonneg _) hC0_nn
  have hg3_int : Integrable g3 P := by
    have hm : Measurable g3 := by
      have heq : g3 = fun ω ↦ iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (hermPart (M ω) + u • B) (E₁ q) (E₂ q) η)) 0 :=
        funext fun ω ↦ by dsimp only [g3]; simp_rw [hermPart_eq_self (hM_herm ω)]
      rw [heq]
      exact (continuous_iteratedDeriv_comp_pi
        (fun y q ↦ contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart y) hB (E₁ q) (E₂ q) hη)
        (fun q i ↦ continuous_iteratedDeriv_smoothedEdgeCount_hermPart hB (E₁ q) (E₂ q) hη i)
        3 (edgeProductTest k) (contDiff_edgeProductTest k)).measurable.comp hM_meas
    exact (integrable_const (2 * edgeFdbConst k 3 (by omega) * 32 ^ 3 * η⁻¹ ^ 3)).mono'
      hm.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη hB_elem
          (hM_herm ω) (m := 3) (by omega) (by omega) 0).2)
  have hsplit : ∫ ω, g3 ω ∂P = (∫ ω, rem3 ω ∂P) + ∑ r : Fin k, ∫ ω,
      edgeProductTestPartial k r (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η) * X3 ω r ∂P := by
    have hsum_int := integrable_finsetSum Finset.univ fun r _ ↦ hψX_int r
    have hrem_i : Integrable rem3 P := hg3_int.sub hsum_int
    rw [← integral_finsetSum _ fun r _ ↦ hψX_int r, ← integral_add hrem_i hsum_int]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [rem3])
  change |∫ ω, g3 ω ∂P| ≤ _
  rw [hsplit]
  -- (i) Nonlinear remainder `|∫ rem3|`
  have hrem3_le : |∫ ω, rem3 ω ∂P| ≤
      edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * (δ_G ^ 2 + η⁻¹ ^ 7 * p_bad) := by
    have hrem_pt (ω : Ω) : |rem3 ω| ≤
        edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * δ_G ^ 2 +
        E_edgeᶜ.indicator (fun _ ↦
          edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * η⁻¹ ^ 7) ω := by
      have hsub := abs_iteratedDeriv_three_edgeProductTest_comp_sub_le k
        (f := fun u q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)
        (fun q ↦ (contDiff_smoothedEdgeCount_add_smul (hM_herm ω) hB (E₁ q) (E₂ q) hη).of_le
          (by simp)) 0
      simp only [zero_smul, add_zero] at hsub
      set S1 : ℝ := ∑ r : Fin k,
        |deriv (fun u : ℝ ↦ smoothedEdgeCount (M ω + u • B) (E₁ r) (E₂ r) η) 0|
      set S2 : ℝ := ∑ r : Fin k,
        |iteratedDeriv 2 (fun u : ℝ ↦ smoothedEdgeCount (M ω + u • B) (E₁ r) (E₂ r) η) 0|
      have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      by_cases hω : ω ∈ E_edge
      · rw [Set.indicator_of_notMem (by simp [hω]), add_zero]
        have hYgood := (mem_edgeResolventGood_of_isHermitian (hM_herm ω)).mp hω
        have h1_le : S1 ≤ 4 * (k : ℝ) * δ_G := by
          refine (Finset.sum_le_sum (g := fun _ ↦ 4 * δ_G) fun q _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
          rw [← iteratedDeriv_one, iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (hM_herm ω) hB
            (E₁ q) (E₂ q) hη le_rfl 0, abs_mul]
          simp only [zero_smul, add_zero, pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
            mul_one, abs_div, abs_neg, abs_one, abs_of_pos Real.pi_pos]
          obtain ⟨_, ho1⟩ := hYgood _ (mem_edgePts_left E₁ E₂ η q)
          obtain ⟨_, ho2⟩ := hYgood _ (mem_edgePts_right E₁ E₂ η q)
          have b1 := abs_im_trace_mul_elem_le_of_edgeResolventGood haj hB_elem
            (ho1 a j haj) (ho1 j a haj.symm)
          have b2 := abs_im_trace_mul_elem_le_of_edgeResolventGood haj hB_elem
            (ho2 a j haj) (ho2 j a haj.symm)
          have hinv : 1 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
          exact (mul_le_mul hinv (show _ ≤ 4 * δ_G by
            rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2_le : S2 ≤ 20 * (k : ℝ) * δ_G := by
          refine (Finset.sum_le_sum (g := fun _ ↦ 20 * δ_G) fun q _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
          rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (hM_herm ω) hB (E₁ q) (E₂ q) hη
            (by omega) 0, abs_mul]
          simp only [zero_smul, add_zero, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_of_pos Real.pi_pos]
          obtain ⟨hd1, ho1⟩ := hYgood _ (mem_edgePts_left E₁ E₂ η q)
          obtain ⟨hd2, ho2⟩ := hYgood _ (mem_edgePts_right E₁ E₂ η q)
          have b1 := abs_im_trace_mul_elem_sq_le_of_edgeResolventGood haj hB_elem hδ0.le hδ1
            (hd1 a) (hd1 j) (ho1 a j haj) (ho1 j a haj.symm)
          have b2 := abs_im_trace_mul_elem_sq_le_of_edgeResolventGood haj hB_elem hδ0.le hδ1
            (hd2 a) (hd2 j) (ho2 a j haj) (ho2 j a haj.symm)
          have hinv : |((2 - 1).factorial : ℝ)| / Real.pi ≤ 1 := by
            simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, abs_one]
            rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
          exact (mul_le_mul hinv (show _ ≤ 20 * δ_G by
            rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hδ3 : δ_G ^ 3 ≤ δ_G ^ 2 := by nlinarith
        have hc1 : S1 ^ 3 ≤ 64 * (k : ℝ) ^ 3 * δ_G ^ 2 :=
          calc S1 ^ 3 ≤ (4 * (k : ℝ) * δ_G) ^ 3 := pow_le_pow_left₀ hS1_nn h1_le 3
            _ = 64 * (k : ℝ) ^ 3 * δ_G ^ 3 := by ring
            _ ≤ 64 * (k : ℝ) ^ 3 * δ_G ^ 2 := by gcongr
        have hc2 : S1 * S2 ≤ 80 * (k : ℝ) ^ 2 * δ_G ^ 2 :=
          (mul_le_mul h1_le h2_le hS2_nn (by positivity)).trans_eq (by ring)
        exact hsub.trans ((mul_le_mul_of_nonneg_left (show S1 ^ 3 + S1 * S2 ≤
          (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * δ_G ^ 2 by linarith)
          (edgeD3SubConst_nonneg k)).trans_eq (by ring))
      · rw [Set.indicator_of_mem hω]
        have h1_gl : S1 ≤ 4 * (k : ℝ) * η⁻¹ := by
          refine (Finset.sum_le_sum (g := fun _ ↦ 4 * η⁻¹) fun q _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
          rw [← iteratedDeriv_one]
          have h1 := abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound (hM_herm ω) hB hB_elem
            (E₁ q) (E₂ q) hη (inv_nonneg.mpr hη.le) (m := 1) le_rfl 0
            (hG_gl ω (E₁ q)) (hG_gl ω (E₂ q))
          simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one] at h1
          exact h1.trans_eq (by ring)
        have h2_gl : S2 ≤ 8 * (k : ℝ) * η⁻¹ ^ 2 := by
          refine (Finset.sum_le_sum (g := fun _ ↦ 8 * η⁻¹ ^ 2) fun q _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
          have h2 := abs_iteratedDeriv_smoothedEdgeCount_le_of_entry_bound (hM_herm ω) hB hB_elem
            (E₁ q) (E₂ q) hη (inv_nonneg.mpr hη.le) (m := 2) (by omega) 0
            (hG_gl ω (E₁ q)) (hG_gl ω (E₂ q))
          simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul] at h2
          exact h2.trans_eq (by ring)
        have hη37 : η⁻¹ ^ 3 ≤ η⁻¹ ^ 7 := pow_le_pow_right₀ hη_ge1 (by omega)
        have hc1 : S1 ^ 3 ≤ 64 * (k : ℝ) ^ 3 * η⁻¹ ^ 3 :=
          (pow_le_pow_left₀ hS1_nn h1_gl 3).trans_eq (by ring)
        have hc2 : S1 * S2 ≤ 32 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 :=
          (mul_le_mul h1_gl h2_gl hS2_nn (by positivity)).trans_eq (by ring)
        have hgl_le : S1 ^ 3 + S1 * S2 ≤ (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * η⁻¹ ^ 7 := by
          have hnn : 0 ≤ 64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2 := by positivity
          have h1 : 64 * (k : ℝ) ^ 3 * η⁻¹ ^ 3 + 32 * (k : ℝ) ^ 2 * η⁻¹ ^ 3 ≤
              (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * η⁻¹ ^ 3 := by
            nlinarith [pow_nonneg (inv_nonneg.mpr hη.le) 3]
          exact (add_le_add hc1 hc2).trans (h1.trans (mul_le_mul_of_nonneg_left hη37 hnn))
        have h0 : 0 ≤ edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * δ_G ^ 2 := by
          have := edgeD3SubConst_nonneg k; positivity
        have h2 : |rem3 ω| ≤
            edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * η⁻¹ ^ 7 :=
          hsub.trans ((mul_le_mul_of_nonneg_left hgl_le
            (edgeD3SubConst_nonneg k)).trans_eq (by ring))
        linarith
    have hrem_int : Integrable (fun ω ↦ |rem3 ω|) P :=
      (hg3_int.sub (integrable_finsetSum _ fun r _ ↦ hψX_int r)).norm
    have hmaj_int : Integrable (fun ω ↦
        edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * δ_G ^ 2 +
        E_edgeᶜ.indicator (fun _ ↦
          edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * η⁻¹ ^ 7) ω) P :=
      (integrable_const _).add ((integrable_const _).indicator hE_meas.compl)
    refine (abs_integral_le_integral_abs).trans ((integral_mono hrem_int hmaj_int hrem_pt).trans ?_)
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas.compl),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas.compl,
      smul_eq_mul]
    have hnn : 0 ≤ edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) * η⁻¹ ^ 7 := by
      have := edgeD3SubConst_nonneg k; positivity
    have hpb := mul_le_mul_of_nonneg_right hbad hnn
    refine (add_le_add le_rfl hpb).trans_eq (by ring)
  -- (ii) Leading linear term for each `r : Fin k` via `EdgeGreenUpgrade`
  have hsum_lin : |∑ r : Fin k, ∫ ω, edgeProductTestPartial k r
        (fun q ↦ smoothedEdgeCount (M ω) (E₁ q) (E₂ q) η) * X3 ω r ∂P| ≤
      (k : ℝ) * (40 * C0 + 12 * K_up) *
        (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ ↦
      abs_integral_edgeProductTestPartial_mul_X3_le hN hdata hR_small hE₁ hE₂ hη hη1 hδ0 hδ1 hp0
        hbad haj hB_elem r).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine (abs_add_le _ _).trans ?_
  have hpos_mid : 0 ≤ ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ := by positivity
  have hK3_1 : 0 ≤ edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) := by
    have := edgeD3SubConst_nonneg k; positivity
  have hrem3_le' : |∫ ω, rem3 ω ∂P| ≤
      edgeD3SubConst k * (64 * (k : ℝ) ^ 3 + 80 * (k : ℝ) ^ 2) *
        (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) :=
    hrem3_le.trans (mul_le_mul_of_nonneg_left (by linarith) hK3_1)
  exact (add_le_add hrem3_le' hsum_lin).trans_eq
    (by unfold edgeOffDiagK3; dsimp only [C0, K_up]; ring)

private lemma edgeProductTest_deriv_dir_setup {N k : ℕ}
    (E₁ E₂ : Fin k → ℝ) {η : ℝ} (hη : 0 < η)
    {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) :
    let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
      edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
    let f : Matrix (Fin N) (Fin N) ℂ → ℂ :=
      fun Y ↦ ((deriv (fun t : ℝ ↦ H (hermPart Y + t • B)) 0 : ℝ) : ℂ)
    (∀ y, ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ H (hermPart y + t • B))) ∧
    (∀ y (t : ℝ), f (hermPart y + t • B) =
      ((deriv (fun u : ℝ ↦ H (hermPart y + u • B)) t : ℝ) : ℂ)) ∧
    (∀ y (ℓ : ℕ) (t : ℝ), iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart y + s • B)) t =
      ((iteratedDeriv (ℓ + 1) (fun u : ℝ ↦ H (hermPart y + u • B)) t : ℝ) : ℂ)) ∧
    (∀ ℓ : ℕ, Continuous (fun y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0)) ∧
    (∀ ℓ ≤ 4, ∃ K, ∀ y (t : ℝ),
      ‖iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart y + s • B)) t‖ ≤ K) := by
  intro H f
  have hB := isHermitian_of_elem hB_elem
  have hH_cd (y : Matrix (Fin N) (Fin N) ℂ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ H (hermPart y + t • B)) := by
    have heq : (fun t : ℝ ↦ H (hermPart y + t • B)) = fun t ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (hermPart y + t • B) (E₁ q) (E₂ q) η) := funext fun t ↦ by
      dsimp only [H]
      rw [hermPart_eq_self ((isHermitian_hermPart y).add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq]
    exact (contDiff_edgeProductTest k).comp (contDiff_pi.mpr fun q ↦
      contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart y) hB (E₁ q) (E₂ q) hη)
  have hf_shift (y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      f (hermPart y + t • B) = ((deriv (fun u : ℝ ↦ H (hermPart y + u • B)) t : ℝ) : ℂ) := by
    dsimp only [f]; congr 1
    have h1 : (fun s : ℝ ↦ H (hermPart (hermPart y + t • B) + s • B)) =
        fun s ↦ H (hermPart y + (t + s) • B) := funext fun s ↦ by
      rw [hermPart_eq_self ((isHermitian_hermPart y).add (hB.smul (by simp [IsSelfAdjoint]))),
        add_smul, add_assoc]
    rw [h1]
    have hd := ((hH_cd y).differentiable (by simp) (t + 0)).hasDerivAt.comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add t)
    simpa [Function.comp_def] using hd.deriv
  have hiter_f (y : Matrix (Fin N) (Fin N) ℂ) (ℓ : ℕ) (t : ℝ) :
      iteratedDeriv ℓ (fun s : ℝ ↦ f (hermPart y + s • B)) t =
        ((iteratedDeriv (ℓ + 1) (fun u : ℝ ↦ H (hermPart y + u • B)) t : ℝ) : ℂ) := by
    rw [funext (hf_shift y), iteratedDeriv_ofReal_comp ((contDiff_infty_iff_deriv.mp (hH_cd y)).2),
      ← iteratedDeriv_succ']
  refine ⟨hH_cd, hf_shift, hiter_f, fun ℓ ↦ ?_, fun ℓ hℓ4 ↦ ?_⟩
  · have heq : (fun y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ f (hermPart y + t • B)) 0) = fun y ↦
        ((iteratedDeriv (ℓ + 1) (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (hermPart y + u • B) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) := by
      funext y; rw [hiter_f y ℓ 0]; congr 2; funext u; dsimp only [H]
      rw [hermPart_eq_self ((isHermitian_hermPart y).add (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq]
    exact Complex.continuous_ofReal.comp (continuous_iteratedDeriv_comp_pi
      (fun y q ↦ contDiff_smoothedEdgeCount_add_smul (isHermitian_hermPart y) hB (E₁ q) (E₂ q) hη)
      (fun q i ↦ continuous_iteratedDeriv_smoothedEdgeCount_hermPart hB (E₁ q) (E₂ q) hη i)
      (ℓ + 1) (edgeProductTest k) (contDiff_edgeProductTest k))
  · refine ⟨2 * edgeFdbConst k (ℓ + 1) (by omega) * 32 ^ (ℓ + 1) * η⁻¹ ^ (ℓ + 1), fun y t ↦ ?_⟩
    rw [hiter_f y ℓ t, Complex.norm_real, Real.norm_eq_abs]
    have heq : (fun u : ℝ ↦ H (hermPart y + u • B)) = fun u ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (hermPart y + u • B) (E₁ q) (E₂ q) η) := funext fun u ↦ by
      dsimp only [H]; rw [hermPart_eq_self ((isHermitian_hermPart y).add
        (hB.smul (by simp [IsSelfAdjoint])))]
    rw [heq]
    exact (abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη hB_elem
      (isHermitian_hermPart y) (by omega) (by omega) t).2

private lemma edgeProductTest_rem_bound_of_elem {N k : ℕ}
    (E₁ E₂ : Fin k → ℝ) {η θ R : ℝ} (hη : 0 < η) (hR_small : 32 * R ≤ 1)
    {a j : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    {L : ℕ} (hL4 : L ≤ 4) :
    let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
      edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
    let f : Matrix (Fin N) (Fin N) ℂ → ℂ :=
      fun Y ↦ ((deriv (fun t : ℝ ↦ H (hermPart Y + t • B)) 0 : ℝ) : ℂ)
    let K_good : ℝ := 2 * edgeFdbConst k (L + 1) (by omega) * 256 ^ (L + 1)
    let K_bad : ℝ := 2 * edgeFdbConst k (L + 1) (by omega) * 32 ^ (L + 1) * η⁻¹ ^ (L + 1)
    let M_rem : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
      K_good + (goodHermSetAll N (edgePts E₁ E₂ η) (2 * 2))ᶜ.indicator (fun _ ↦ K_bad) Y
    ∀ y (t : ℝ), |t| ≤ R →
      ‖iteratedDeriv L (fun s : ℝ ↦ f (hermPart y + (Real.cos θ * s) • B)) t‖ ≤ M_rem y := by
  intro H f K_good K_bad M_rem y t ht
  have hB := isHermitian_of_elem hB_elem
  have hpts_im : ∀ w ∈ edgePts E₁ E₂ η, w.im ≠ 0 :=
    fun w hw ↦ by rw [edgePts_im E₁ E₂ η hw]; exact hη.ne'
  obtain ⟨hH_cd, hf_shift, -, -, -⟩ := edgeProductTest_deriv_dir_setup E₁ E₂ hη hB_elem
  have hKg_nn : 0 ≤ K_good := by have := edgeFdbConst_nonneg k (L + 1) (by omega); positivity
  have hcomp : (fun s : ℝ ↦ f (hermPart y + (Real.cos θ * s) • B)) =
      fun s ↦ ((deriv (fun u : ℝ ↦ H (hermPart y + u • B)) (Real.cos θ * s) : ℝ) : ℂ) :=
    funext fun s ↦ hf_shift y (Real.cos θ * s)
  have hcd_s : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ deriv (fun u : ℝ ↦ H (hermPart y + u • B)) (Real.cos θ * s)) :=
    ((contDiff_infty_iff_deriv.mp (hH_cd y)).2).comp (contDiff_const.mul contDiff_id)
  rw [hcomp, iteratedDeriv_ofReal_comp hcd_s, Complex.norm_real, Real.norm_eq_abs]
  have h1 := congrFun (iteratedDeriv_comp_const_mul (n := L)
    (((contDiff_infty_iff_deriv.mp (hH_cd y)).2).of_le (by simp)) (Real.cos θ)) t
  simp only [← iteratedDeriv_succ'] at h1
  rw [h1, abs_mul, abs_pow]
  have hL := abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη hB_elem
    (isHermitian_hermPart y) (m := L + 1) (by omega) (by omega) (Real.cos θ * t)
  have heqH : (fun u : ℝ ↦ H (hermPart y + u • B)) = fun u ↦ edgeProductTest k
      (fun q ↦ smoothedEdgeCount (hermPart y + u • B) (E₁ q) (E₂ q) η) := funext fun u ↦ by
    dsimp only [H]; rw [hermPart_eq_self ((isHermitian_hermPart y).add
      (hB.smul (by simp [IsSelfAdjoint])))]
  rw [heqH]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))).trans ?_
  by_cases hy : y ∈ goodHermSetAll N (edgePts E₁ E₂ η) (2 * 2)
  · have h8 := goodHermSetAll_add_smul_of_mem hpts_im hB_elem (M0 := 4) (by norm_num)
      (show 4 * |Real.cos θ * t| * 4 ≤ 1 / 2 by
        rw [abs_mul]
        have := (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans ht
        linarith) (by norm_num at hy; exact hy)
    have h8_entry : ∀ w ∈ edgePts E₁ E₂ η, ∀ u v,
        ‖(hermPart y + (Real.cos θ * t) • B - w • 1)⁻¹ u v‖ ≤ 8 := fun w hw u v ↦ by
      have h := (mem_goodHermSetAll_iff.mp h8) w hw u v
      rw [hermPart_eq_self ((isHermitian_hermPart y).add (hB.smul (by simp [IsSelfAdjoint])))] at h
      norm_num at h; exact h
    have hbd := hL.1 8 h8_entry (by norm_num)
    have hbd' : |iteratedDeriv (L + 1) (fun u ↦ edgeProductTest k
        (fun q ↦ smoothedEdgeCount (hermPart y + u • B) (E₁ q) (E₂ q) η)) (Real.cos θ * t)| ≤
        K_good := by
      simpa [K_good, show (32 : ℝ) * 8 = 256 by norm_num] using hbd
    have hle : K_good ≤ M_rem y := by
      dsimp only [M_rem]; rw [Set.indicator_of_notMem (by simp [hy]), add_zero]
    exact hbd'.trans hle
  · have hle : K_bad ≤ M_rem y := by
      dsimp only [M_rem]; rw [Set.indicator_of_mem (by simp [hy])]; linarith
    exact hL.2.trans hle

/-- Unified `L = 4` Stein--Cumulant + `EdgeGreenUpgrade` bound for a single off-diagonal real or
imaginary coordinate (`a ≠ j`) in the interpolation derivative. -/
theorem abs_integral_offDiag_coord_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (hR_small : 32 * R ≤ 1)
    {E₁ E₂ : Fin k → ℝ} (hE₁ : ∀ r, (3 / 2 : ℝ) ≤ E₁ r) (hE₂ : ∀ r, (3 / 2 : ℝ) ≤ E₂ r)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4) (hp0 : 0 ≤ p_bad)
    (hbad : P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉
      edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad)
    {a j : Fin N} (haj : a ≠ j)
    {X_A X_G : Ω → ℝ} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB_elem : B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j)
    (hXAm : Measurable X_A) (hXGm : Measurable X_G)
    (hXA_ind : IndepFun X_A (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
      (Real.cos θ * X_A ω) • B) P)
    (hXG_ind : IndepFun X_G (fun ω ↦ (Real.cos θ • A ω + Real.sin θ • G ω) -
      (Real.sin θ * X_G ω) • B) P)
    (hXA0 : ∫ ω, X_A ω ∂P = 0) (hXA_var : ∫ ω, X_A ω ^ 2 ∂P = (2 * (N : ℝ))⁻¹)
    (hXAR : ∀ ω, |X_A ω| ≤ R) (hXAmom : ∀ r, ∫ ω, |Real.sqrt N * X_A ω| ^ r ∂P ≤ μ r)
    (hXGlaw : P.map X_G = gaussianReal 0 ⟨(2 * (N : ℝ))⁻¹, by positivity⟩) :
    let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
      edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    |∫ ω, (-Real.sin θ * X_A ω + Real.cos θ * X_G ω) *
        deriv (fun t : ℝ ↦ H (M ω + t • B)) 0 ∂P| ≤
      momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
        (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
          η⁻¹ ^ 7 * p_bad) +
      momentCumulantBound μ 4 * edgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 * (δ_G + η⁻¹ ^ 4 * p_bad) +
      cumulantRemConst 4 μ * edgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 * (1 + η⁻¹ ^ 5 * p_bad) := by
  intro H M
  set pts := edgePts E₁ E₂ η
  have hB := isHermitian_of_elem hB_elem
  have hpts_im : ∀ w ∈ pts, w.im ≠ 0 := fun w hw ↦ by rw [edgePts_im E₁ E₂ η hw]; exact hη.ne'
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := measurable_interp_matrix hdata
  let f : Matrix (Fin N) (Fin N) ℂ → ℂ :=
    fun Y ↦ ((deriv (fun t : ℝ ↦ H (hermPart Y + t • B)) 0 : ℝ) : ℂ)
  obtain ⟨hH_cd, hf_shift, hiter_f, hf_deriv_cont, hf_deriv_bdd⟩ :=
    edgeProductTest_deriv_dir_setup E₁ E₂ hη hB_elem
  set K_good : ℝ := 2 * edgeFdbConst k 5 (by omega) * 256 ^ 5
  set K_bad : ℝ := 2 * edgeFdbConst k 5 (by omega) * 32 ^ 5 * η⁻¹ ^ 5
  have hKg_nn : 0 ≤ K_good := by have := edgeFdbConst_nonneg k 5 (by omega); positivity
  have hKb_nn : 0 ≤ K_bad := by have := edgeFdbConst_nonneg k 5 (by omega); positivity
  obtain ⟨hMrem_meas, hMrem_bdd, hMrem_int⟩ := integral_goodHermAll_indicator_le (P := P)
    (M := M) (X := X_A) (c := Real.cos θ) (R := R) (M0 := 2) hB_elem hpts_im
    (by norm_num) hKg_nn hKb_nn hM_herm hM_meas hXAm
    (fun ω ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
        (hXAR ω)) (by linarith)
  let M_rem : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun Y ↦ K_good + (goodHermSetAll N pts (2 * 2))ᶜ.indicator (fun _ ↦ K_bad) Y
  have hM_rem_bd := edgeProductTest_rem_bound_of_elem E₁ E₂ hη hR_small hB_elem (θ := θ) (L := 4)
    le_rfl
  have hcum := norm_integral_deriv_coord_le (P := P) (X_A := X_A) (X_G := X_G) (M := M) (B := B)
    (f := f) (M_rem := M_rem) (θ := θ) (R := R) (v := ⟨(2 * (N : ℝ))⁻¹, by positivity⟩) (L := 4)
    (by omega) hdata.hR_nonneg hB hM_herm hM_meas hXAm hXGm hXA_ind hXG_ind hXA0 hXA_var hXAR
    hXGlaw (fun y ↦ by rw [funext (hf_shift y)]; exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_infty_iff_deriv.mp (hH_cd y)).2).of_le (by simp))
    (by simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hf_deriv_cont 0)
    (by obtain ⟨K, hK⟩ := hf_deriv_bdd 0 (by omega)
        exact ⟨K, fun y ↦ by simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hK y 0⟩)
    (fun ℓ _ ↦ hf_deriv_cont ℓ)
    (fun ℓ hℓ ↦ hf_deriv_bdd ℓ (by have := (Finset.mem_Ico.mp hℓ).2; omega))
    hMrem_meas ⟨K_good + K_bad, hMrem_bdd⟩ hM_rem_bd
  have hIco : Finset.Ico 2 4 = {2, 3} := by decide
  rw [hIco, Finset.sum_pair (by decide)] at hcum
  have hlhs : ‖∫ ω, (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω)) ∂P‖ =
      |∫ ω, (-Real.sin θ * X_A ω + Real.cos θ * X_G ω) *
        deriv (fun t : ℝ ↦ H (M ω + t • B)) 0 ∂P| := by
    have heq : (fun ω ↦ (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω))) =
        fun ω ↦ (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω) *
          deriv (fun t : ℝ ↦ H (M ω + t • B)) 0 : ℝ) : ℂ) := funext fun ω ↦ by
      dsimp only [f]; rw [hermPart_eq_self (hM_herm ω), Complex.ofReal_mul]
    rw [heq, show (∫ ω, (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω) *
        deriv (fun t : ℝ ↦ H (M ω + t • B)) 0 : ℝ) : ℂ) ∂P) =
        ((∫ ω, (-Real.sin θ * X_A ω + Real.cos θ * X_G ω) *
          deriv (fun t : ℝ ↦ H (M ω + t • B)) 0 ∂P : ℝ) : ℂ) from integral_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
  have hsub2 : {ω | M ω ∉ goodHermSetAll N pts 2} ⊆ {ω | M ω ∉ edgeResolventGood N pts δ_G} :=
    fun ω hω hgood ↦ hω (subset_goodHermSetAll_of_edgeResolventGood (by linarith) hgood)
  have hgood2_le : P.real {ω | M ω ∉ goodHermSetAll N pts 2} ≤ p_bad :=
    (measureReal_mono hsub2).trans hbad
  have hrem4_le : (∫ ω, M_rem (M ω - (Real.cos θ * X_A ω) • B) ∂P) *
      cumulantRemainderCoeff 4 (fun r ↦ ∫ ω, X_A ω ^ r ∂P) (fun r ↦ ∫ ω, |X_A ω| ^ r ∂P) ≤
      cumulantRemConst 4 μ * edgeOffDiagK5 k * (Real.sqrt N)⁻¹ ^ 5 * (1 + η⁻¹ ^ 5 * p_bad) := by
    have hM_le : ∫ ω, M_rem (M ω - (Real.cos θ * X_A ω) • B) ∂P ≤
        edgeOffDiagK5 k * (1 + η⁻¹ ^ 5 * p_bad) := by
      refine hMrem_int.trans ?_
      have h1 : K_good + K_bad * P.real {ω | M ω ∉ goodHermSetAll N pts 2} ≤
          K_good + K_bad * p_bad := by gcongr
      refine h1.trans ?_
      have hC := edgeFdbConst_nonneg k 5 (by omega)
      have hη5 : 0 ≤ η⁻¹ ^ 5 := pow_nonneg (inv_nonneg.mpr hη.le) 5
      have hfac : (256 : ℝ) ^ 5 + 32 ^ 5 * η⁻¹ ^ 5 * p_bad ≤
          (256 ^ 5 + 32 ^ 5) * (1 + η⁻¹ ^ 5 * p_bad) := by nlinarith
      unfold edgeOffDiagK5; dsimp only [K_good, K_bad]
      calc 2 * edgeFdbConst k 5 (by omega) * 256 ^ 5 +
            2 * edgeFdbConst k 5 (by omega) * 32 ^ 5 * η⁻¹ ^ 5 * p_bad
          = 2 * edgeFdbConst k 5 (by omega) * (256 ^ 5 + 32 ^ 5 * η⁻¹ ^ 5 * p_bad) := by ring
        _ ≤ 2 * edgeFdbConst k 5 (by omega) * ((256 ^ 5 + 32 ^ 5) * (1 + η⁻¹ ^ 5 * p_bad)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = _ := by ring
    have hcc := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg hXAmom 4
    have hcc_nn := cumulantRemainderCoeff_nonneg 4 (fun r ↦ ∫ ω, X_A ω ^ r ∂P)
      (m_abs := fun r ↦ ∫ ω, |X_A ω| ^ r ∂P)
      (fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg (X_A ω)) r)
    have hK5 := edgeOffDiagK5_nonneg k
    calc _ ≤ (edgeOffDiagK5 k * (1 + η⁻¹ ^ 5 * p_bad)) *
            (cumulantRemConst 4 μ * (Real.sqrt N)⁻¹ ^ 5) :=
          mul_le_mul hM_le hcc hcc_nn (by positivity)
      _ = _ := by ring
  have hterm2_le :
      ‖(((-Real.sin θ * Real.cos θ ^ 2 *
            momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3 / (Nat.factorial 2 : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P)‖ ≤
        momentCumulantBound μ 3 * edgeOffDiagK3 k c₂ μ * (Real.sqrt N)⁻¹ ^ 3 *
          (δ_G ^ 2 + ((N : ℝ) * η)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹ +
            η⁻¹ ^ 7 * p_bad) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : |-Real.sin θ * Real.cos θ ^ 2 *
        momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3 / (Nat.factorial 2 : ℝ)| ≤
        momentCumulantBound μ 3 * (Real.sqrt N)⁻¹ ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < (Nat.factorial 2 : ℝ))]
      have hsc : |Real.sin θ| * |Real.cos θ| ^ 2 ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) 2) (Real.abs_sin_le_one θ)).trans
          (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
      have hmc := abs_momentCumulant_coord_le hN hdata.hμ_nonneg hXAmom 3
      calc _ ≤ 1 * |momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3| /
              (Nat.factorial 2 : ℝ) := by gcongr
        _ = |momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3| / (Nat.factorial 2 : ℝ) := by ring
        _ ≤ |momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3| :=
            div_le_self (abs_nonneg _) (by norm_num)
        _ ≤ _ := hmc
    have hd3_eq : ‖∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P‖ =
        |∫ ω, iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 ∂P| := by
      have h1 : (fun ω ↦ iteratedDeriv 2 (fun t : ℝ ↦ f (M ω + t • B)) 0) = fun ω ↦
          ((iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
            (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) :=
        funext fun ω ↦ by
          have := hiter_f (M ω) 2 0; rw [hermPart_eq_self (hM_herm ω)] at this
          rw [this]; congr 2; funext u; dsimp only [H]
          rw [hermPart_eq_self ((hM_herm ω).add (hB.smul (by simp [IsSelfAdjoint])))]
      rw [h1, show (∫ ω, ((iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) ∂P) =
          ((∫ ω, iteratedDeriv 3 (fun u : ℝ ↦ edgeProductTest k
            (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 ∂P : ℝ) : ℂ) from
          integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hmc3 := momentCumulantBound_nonneg (B := μ) (L := 3) (fun r _ ↦ hdata.hμ_nonneg r) le_rfl
    have hd3 := abs_integral_d3_edgeProductTest_le hN hdata hR_small hE₁ hE₂ hη hη1 hδ0 hδ1 hp0
      hbad haj hB_elem
    rw [hd3_eq]
    exact (mul_le_mul hcoeff hd3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm3_le :
      ‖(((-Real.sin θ * Real.cos θ ^ 3 *
            momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4 / (Nat.factorial 3 : ℝ) : ℝ) : ℂ) *
          ∫ ω, iteratedDeriv 3 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P)‖ ≤
        momentCumulantBound μ 4 * edgeOffDiagK4 k * (Real.sqrt N)⁻¹ ^ 4 *
          (δ_G + η⁻¹ ^ 4 * p_bad) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcoeff : |-Real.sin θ * Real.cos θ ^ 3 *
        momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4 / (Nat.factorial 3 : ℝ)| ≤
        momentCumulantBound μ 4 * (Real.sqrt N)⁻¹ ^ 4 := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < (Nat.factorial 3 : ℝ))]
      have hsc : |Real.sin θ| * |Real.cos θ| ^ 3 ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) 3) (Real.abs_sin_le_one θ)).trans
          (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
      have hmc := abs_momentCumulant_coord_le hN hdata.hμ_nonneg hXAmom 4
      calc _ ≤ 1 * |momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4| /
              (Nat.factorial 3 : ℝ) := by gcongr
        _ = |momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4| / (Nat.factorial 3 : ℝ) := by ring
        _ ≤ |momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4| :=
            div_le_self (abs_nonneg _) (by norm_num)
        _ ≤ _ := hmc
    have hd4_eq : ‖∫ ω, iteratedDeriv 3 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P‖ =
        |∫ ω, iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 ∂P| := by
      have h1 : (fun ω ↦ iteratedDeriv 3 (fun t : ℝ ↦ f (M ω + t • B)) 0) = fun ω ↦
          ((iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
            (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) :=
        funext fun ω ↦ by
          have := hiter_f (M ω) 3 0; rw [hermPart_eq_self (hM_herm ω)] at this
          rw [this]; congr 2; funext u; dsimp only [H]
          rw [hermPart_eq_self ((hM_herm ω).add (hB.smul (by simp [IsSelfAdjoint])))]
      rw [h1, show (∫ ω, ((iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) ∂P) =
          ((∫ ω, iteratedDeriv 4 (fun u : ℝ ↦ edgeProductTest k
            (fun q ↦ smoothedEdgeCount (M ω + u • B) (E₁ q) (E₂ q) η)) 0 ∂P : ℝ) : ℂ) from
          integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have hmc4 := momentCumulantBound_nonneg (B := μ) (L := 4) (fun r _ ↦ hdata.hμ_nonneg r) le_rfl
    have hd4 := abs_integral_d4_edgeProductTest_le hdata E₁ E₂ hη hδ0 hδ1 hp0 hbad haj hB_elem
    rw [hd4_eq]
    exact (mul_le_mul hcoeff hd4 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← hlhs]
  have htri := norm_le_insert'
    (∫ ω, (((-Real.sin θ * X_A ω + Real.cos θ * X_G ω : ℝ) : ℂ) * f (M ω)) ∂P)
    ((((-Real.sin θ * Real.cos θ ^ 2 *
        momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3 / (Nat.factorial 2 : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P) +
     (((-Real.sin θ * Real.cos θ ^ 3 *
        momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4 / (Nat.factorial 3 : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 3 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P))
  have hadd := norm_add_le
    ((((-Real.sin θ * Real.cos θ ^ 2 *
        momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 3 / (Nat.factorial 2 : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P))
    ((((-Real.sin θ * Real.cos θ ^ 3 *
        momentCumulant (fun r ↦ ∫ ω, X_A ω ^ r ∂P) 4 / (Nat.factorial 3 : ℝ) : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv 3 (fun t : ℝ ↦ f (M ω + t • B)) 0 ∂P))
  linarith [htri, hadd, hcum, hterm2_le, hterm3_le, hrem4_le]

/-- `L = 2` Stein--Cumulant bound for a single diagonal coordinate `a : Fin N`. -/
theorem abs_integral_diag_coord_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 1 ≤ N) {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ) (hR_small : 32 * R ≤ 1)
    (E₁ E₂ : Fin k → ℝ) {η : ℝ} (hη : 0 < η)
    {δ_G p_bad : ℝ} (hδ0 : 0 < δ_G) (hδ1 : δ_G ≤ 1 / 4) (hp0 : 0 ≤ p_bad)
    (hbad : P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉
      edgeResolventGood N (edgePts E₁ E₂ η) δ_G} ≤ p_bad) (a : Fin N) :
    let H : Matrix (Fin N) (Fin N) ℂ → ℝ := fun Y ↦
      edgeProductTest k (fun r ↦ smoothedEdgeCount (hermPart Y) (E₁ r) (E₂ r) η)
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    |∫ ω, ((-Real.sin θ • A ω + Real.cos θ • G ω) a a).re *
        deriv (fun t : ℝ ↦ H (M ω + t • Matrix.symmElementary a a)) 0 ∂P| ≤
      (c₂ + 1) * edgeDiagK2 k * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) +
      cumulantRemConst 2 μ * edgeDiagK3 k * (Real.sqrt N)⁻¹ ^ 3 * (1 + η⁻¹ ^ 3 * p_bad) := by
  intro H M
  set pts := edgePts E₁ E₂ η
  set S := Matrix.symmElementary a a
  have hS : S.IsHermitian := Matrix.isHermitian_symmElementary a a
  have hpts_im : ∀ w ∈ pts, w.im ≠ 0 := fun w hw ↦ by rw [edgePts_im E₁ E₂ η hw]; exact hη.ne'
  have hM_herm (ω : Ω) : (M ω).IsHermitian :=
    ((hdata.hA_herm ω).smul (by simp [IsSelfAdjoint])).add
      ((hdata.hG_herm ω).smul (by simp [IsSelfAdjoint]))
  have hM_meas : Measurable M := measurable_interp_matrix hdata
  let f : Matrix (Fin N) (Fin N) ℂ → ℂ :=
    fun Y ↦ ((deriv (fun t : ℝ ↦ H (hermPart Y + t • S)) 0 : ℝ) : ℂ)
  obtain ⟨hH_cd, hf_shift, hiter_f, hf_deriv_cont, hf_deriv_bdd⟩ :=
    edgeProductTest_deriv_dir_setup E₁ E₂ hη (a := a) (j := a) (Or.inl rfl)
  set K_good : ℝ := 2 * edgeFdbConst k 3 (by omega) * 256 ^ 3
  set K_bad : ℝ := 2 * edgeFdbConst k 3 (by omega) * 32 ^ 3 * η⁻¹ ^ 3
  have hKg_nn : 0 ≤ K_good := by have := edgeFdbConst_nonneg k 3 (by omega); positivity
  have hKb_nn : 0 ≤ K_bad := by have := edgeFdbConst_nonneg k 3 (by omega); positivity
  obtain ⟨hMS_meas, hMS_bdd, hMS_int⟩ := integral_goodHermAll_indicator_le (P := P)
    (M := M) (X := fun ω ↦ (A ω a a).re) (c := Real.cos θ) (R := R) (M0 := 2) (Or.inl rfl) hpts_im
    (by norm_num) hKg_nn hKb_nn hM_herm hM_meas
    (Complex.continuous_re.measurable.comp (hdata.hA_meas a a))
    (fun ω ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
        (hdata.hA_re_bound ω a a)) (by linarith)
  let M_S : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun Y ↦ K_good + (goodHermSetAll N pts (2 * 2))ᶜ.indicator (fun _ ↦ K_bad) Y
  have hMS_bd := edgeProductTest_rem_bound_of_elem E₁ E₂ hη hR_small (a := a) (j := a) (Or.inl rfl)
    (θ := θ) (L := 2) (by omega)
  have hcum := norm_integral_lincomb_mul_diag_sub_expansion_le hdata (-Real.sin θ) (Real.cos θ) a
    (f := f) (M_S := M_S) (L := 2) le_rfl
    (fun y ↦ by rw [funext (hf_shift y)]; exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_infty_iff_deriv.mp (hH_cd y)).2).of_le (by simp))
    (by simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hf_deriv_cont 0)
    (by obtain ⟨K, hK⟩ := hf_deriv_bdd 0 (by omega)
        exact ⟨K, fun y ↦ by simpa only [iteratedDeriv_zero, zero_smul, add_zero] using hK y 0⟩)
    (fun ℓ _ ↦ hf_deriv_cont ℓ)
    (fun ℓ hℓ ↦ hf_deriv_bdd ℓ (by have := (Finset.mem_Ico.mp hℓ).2; omega))
    hMS_meas ⟨K_good + K_bad, hMS_bdd⟩ hMS_bd
  simp only [Finset.Ico_self, Finset.sum_empty, sub_zero] at hcum
  have hlhs : ‖∫ ω, ((-Real.sin θ • A ω + Real.cos θ • G ω) a a) * f (M ω) ∂P‖ =
      |∫ ω, ((-Real.sin θ • A ω + Real.cos θ • G ω) a a).re *
        deriv (fun t : ℝ ↦ H (M ω + t • S)) 0 ∂P| := by
    have heq : (fun ω ↦ ((-Real.sin θ • A ω + Real.cos θ • G ω) a a) * f (M ω)) =
        fun ω ↦ ((((-Real.sin θ • A ω + Real.cos θ • G ω) a a).re *
          deriv (fun t : ℝ ↦ H (M ω + t • S)) 0 : ℝ) : ℂ) := funext fun ω ↦ by
      have himA : (A ω a a).im = 0 := by
        have h := congrArg Complex.im ((hdata.hA_herm ω).apply a a)
        simp at h; linarith
      have himG : (G ω a a).im = 0 := by
        have h := congrArg Complex.im ((hdata.hG_herm ω).apply a a)
        simp at h; linarith
      have him : ((-Real.sin θ • A ω + Real.cos θ • G ω) a a).im = 0 := by
        simp [himA, himG]
      have hre : ((-Real.sin θ • A ω + Real.cos θ • G ω) a a) =
          ((((-Real.sin θ • A ω + Real.cos θ • G ω) a a).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simpa using him)
      dsimp only [f]; conv_lhs => rw [hre]
      rw [hermPart_eq_self (hM_herm ω), Complex.ofReal_mul]
    rw [heq, show (∫ ω, ((((-Real.sin θ • A ω + Real.cos θ • G ω) a a).re *
        deriv (fun t : ℝ ↦ H (M ω + t • S)) 0 : ℝ) : ℂ) ∂P) =
        ((∫ ω, ((-Real.sin θ • A ω + Real.cos θ • G ω) a a).re *
          deriv (fun t : ℝ ↦ H (M ω + t • S)) 0 ∂P : ℝ) : ℂ) from integral_ofReal,
      Complex.norm_real, Real.norm_eq_abs]
  set E_edge : Set Ω := {ω | M ω ∈ edgeResolventGood N pts δ_G}
  have hE_meas : MeasurableSet E_edge :=
    (measurableSet_edgeResolventGood hpts_im δ_G).preimage hM_meas
  have hsub2 : {ω | M ω ∉ goodHermSetAll N pts 2} ⊆ {ω | M ω ∉ edgeResolventGood N pts δ_G} :=
    fun ω hω hgood ↦ hω (subset_goodHermSetAll_of_edgeResolventGood (by linarith) hgood)
  have hgood2_le : P.real {ω | M ω ∉ goodHermSetAll N pts 2} ≤ p_bad :=
    (measureReal_mono hsub2).trans hbad
  have hva_le : |-Real.sin θ * Real.cos θ * (∫ ω, (A ω a a).re ^ 2 ∂P) +
      Real.cos θ * Real.sin θ * (N : ℝ)⁻¹| ≤ (c₂ + 1) * (N : ℝ)⁻¹ := by
    have hvar_nn : 0 ≤ ∫ ω, (A ω a a).re ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hvar_le : ∫ ω, (A ω a a).re ^ 2 ∂P ≤ c₂ / (N : ℝ) := hdata.hA_re_var_diag a
    refine (abs_add_le _ _).trans ?_
    have hinv_nn : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hvar_nn, abs_of_nonneg hinv_nn]
    have hsc : |Real.sin θ| * |Real.cos θ| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (Real.abs_cos_le_one θ)
    have h1 := (mul_le_of_le_one_left hvar_nn hsc).trans hvar_le
    have h2 : |Real.cos θ| * |Real.sin θ| * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ :=
      mul_le_of_le_one_left hinv_nn (by linarith)
    rw [div_eq_mul_inv] at h1; linarith
  have hd1_le : ‖∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P‖ ≤
      edgeDiagK2 k * (δ_G + η⁻¹ ^ 2 * p_bad) := by
    have heq2 (ω : Ω) : deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 =
        ((iteratedDeriv 2 (fun u : ℝ ↦ edgeProductTest k
          (fun q ↦ smoothedEdgeCount (M ω + u • S) (E₁ q) (E₂ q) η)) 0 : ℝ) : ℂ) := by
      have h1 := hiter_f (M ω) 1 0
      rw [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)] at h1
      rw [h1]; congr 2; funext u; dsimp only [H]
      rw [hermPart_eq_self ((hM_herm ω).add (hS.smul (by simp [IsSelfAdjoint])))]
    have hpt (ω : Ω) : ‖deriv (fun t : ℝ ↦ f (M ω + t • S)) 0‖ ≤
        edgeFdbConst k 2 (by omega) * (40 + 40 ^ 2) * δ_G +
        E_edgeᶜ.indicator (fun _ ↦ 2 * edgeFdbConst k 2 (by omega) * 32 ^ 2 * η⁻¹ ^ 2) ω := by
      rw [heq2 ω, Complex.norm_real, Real.norm_eq_abs]
      by_cases hω : ω ∈ E_edge
      · rw [Set.indicator_of_notMem (by simp [hω]), add_zero]
        have hYgood := (mem_edgeResolventGood_of_isHermitian (hM_herm ω)).mp hω
        have hfdb := abs_iteratedDeriv_edgeProductTest_comp_le (k := k) (m := 2) (by omega)
          (f := fun u q ↦ smoothedEdgeCount (M ω + u • S) (E₁ q) (E₂ q) η)
          (fun q ↦ (contDiff_smoothedEdgeCount_add_smul (hM_herm ω) hS (E₁ q) (E₂ q) hη).of_le
            (by simp)) 0 (40 * δ_G) (by positivity) fun q i hi ↦ by
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
            rw [iteratedDeriv_smoothedEdgeCount_eq_sub_trace_pow (hM_herm ω) hS
              (E₁ q) (E₂ q) hη hi1 0, abs_mul]
            simp only [zero_smul, add_zero]
            have hcf : |(-1 : ℝ) ^ i * ((i - 1).factorial : ℝ) / Real.pi| ≤ 1 := by
              rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
              have : ((i - 1).factorial : ℝ) ≤ 1 := by interval_cases i <;> norm_num
              linarith [Real.two_le_pi]
            obtain ⟨hd1, _⟩ := hYgood _ (mem_edgePts_left E₁ E₂ η q)
            obtain ⟨hd2, _⟩ := hYgood _ (mem_edgePts_right E₁ E₂ η q)
            have b1 := abs_im_trace_mul_symmElementary_self_pow_le_of_edgeResolventGood a hi1
              (by omega) hδ0.le hδ1 (hd1 a)
            have b2 := abs_im_trace_mul_symmElementary_self_pow_le_of_edgeResolventGood a hi1
              (by omega) hδ0.le hδ1 (hd2 a)
            exact (mul_le_mul hcf (show _ ≤ 40 * δ_G by
              rw [Complex.sub_im]; exact (abs_sub _ _).trans (by linarith))
              (abs_nonneg _) zero_le_one).trans (by linarith)
        have hδ2 : δ_G ^ 2 ≤ δ_G := by nlinarith
        have hmp : (40 * δ_G) ^ 2 = 40 ^ 2 * δ_G ^ 2 := mul_pow _ _ _
        have hpoly : 40 * δ_G + (40 * δ_G) ^ 2 ≤ (40 + 40 ^ 2) * δ_G := by nlinarith
        exact hfdb.trans ((mul_le_mul_of_nonneg_left hpoly
          (edgeFdbConst_nonneg k 2 (by omega))).trans_eq (by ring))
      · rw [Set.indicator_of_mem hω]
        have h0 : 0 ≤ edgeFdbConst k 2 (by omega) * (40 + 40 ^ 2) * δ_G := by
          have := edgeFdbConst_nonneg k 2 (by omega); positivity
        have h2 := (abs_iteratedDeriv_edgeProductTest_elem_le E₁ E₂ hη
          (a := a) (j := a) (Or.inl rfl) (hM_herm ω) (m := 2) (by omega) (by omega) 0).2
        linarith
    have hm : Measurable (fun ω ↦ deriv (fun t : ℝ ↦ f (M ω + t • S)) 0) := by
      have heq : (fun ω ↦ deriv (fun t : ℝ ↦ f (M ω + t • S)) 0) =
          fun ω ↦ iteratedDeriv 1 (fun t : ℝ ↦ f (hermPart (M ω) + t • S)) 0 :=
        funext fun ω ↦ by rw [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)]
      rw [heq]; exact (hf_deriv_cont 1).measurable.comp hM_meas
    have hmaj_int : Integrable (fun ω ↦ edgeFdbConst k 2 (by omega) * (40 + 40 ^ 2) * δ_G +
        E_edgeᶜ.indicator (fun _ ↦ 2 * edgeFdbConst k 2 (by omega) * 32 ^ 2 * η⁻¹ ^ 2) ω) P :=
      (integrable_const _).add ((integrable_const _).indicator hE_meas.compl)
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (hmaj_int.mono' hm.norm.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt ω))
        hmaj_int hpt).trans ?_)
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas.compl),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas.compl,
      smul_eq_mul]
    have hC := edgeFdbConst_nonneg k 2 (by omega)
    have hpb : P.real E_edgeᶜ * (2 * edgeFdbConst k 2 (by omega) * 32 ^ 2 * η⁻¹ ^ 2) ≤
        p_bad * (2 * edgeFdbConst k 2 (by omega) * 32 ^ 2 * η⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_right hbad (by positivity)
    have hη2 : 0 ≤ η⁻¹ ^ 2 := pow_nonneg (inv_nonneg.mpr hη.le) 2
    have hfac : (40 + 40 ^ 2) * δ_G + p_bad * (2 * 32 ^ 2 * η⁻¹ ^ 2) ≤
        (40 + 40 ^ 2 + 2 * 32 ^ 2) * (δ_G + η⁻¹ ^ 2 * p_bad) := by nlinarith
    refine (add_le_add le_rfl hpb).trans ?_
    unfold edgeDiagK2
    calc edgeFdbConst k 2 (by omega) * (40 + 40 ^ 2) * δ_G +
          p_bad * (2 * edgeFdbConst k 2 (by omega) * 32 ^ 2 * η⁻¹ ^ 2)
        = edgeFdbConst k 2 (by omega) *
            ((40 + 40 ^ 2) * δ_G + p_bad * (2 * 32 ^ 2 * η⁻¹ ^ 2)) := by ring
      _ ≤ edgeFdbConst k 2 (by omega) *
            ((40 + 40 ^ 2 + 2 * 32 ^ 2) * (δ_G + η⁻¹ ^ 2 * p_bad)) :=
          mul_le_mul_of_nonneg_left hfac hC
      _ = _ := by ring
  have hrem2_le : |-Real.sin θ| *
      ((∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P)) ≤
      cumulantRemConst 2 μ * edgeDiagK3 k * (Real.sqrt N)⁻¹ ^ 3 * (1 + η⁻¹ ^ 3 * p_bad) := by
    have hM_nn : 0 ≤ ∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P :=
      integral_nonneg fun ω ↦ by
        change (0 : ℝ) ≤ M_S (M ω - (Real.cos θ * (A ω a a).re) • S)
        dsimp only [M_S]
        by_cases h : M ω - (Real.cos θ * (A ω a a).re) • S ∈ (goodHermSetAll N pts (2 * 2))ᶜ
        · rw [Set.indicator_of_mem h]; linarith [hKg_nn, hKb_nn]
        · rw [Set.indicator_of_notMem h]; linarith [hKg_nn, hKb_nn]
    have hM_le : ∫ ω, M_S (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P ≤
        edgeDiagK3 k * (1 + η⁻¹ ^ 3 * p_bad) := by
      refine hMS_int.trans ?_
      have h1 : K_good + K_bad * P.real {ω | M ω ∉ goodHermSetAll N pts 2} ≤
          K_good + K_bad * p_bad := by gcongr
      refine h1.trans ?_
      have hC := edgeFdbConst_nonneg k 3 (by omega)
      have hη3 : 0 ≤ η⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr hη.le) 3
      have hfac : (256 : ℝ) ^ 3 + 32 ^ 3 * η⁻¹ ^ 3 * p_bad ≤
          (256 ^ 3 + 32 ^ 3) * (1 + η⁻¹ ^ 3 * p_bad) := by nlinarith
      unfold edgeDiagK3; dsimp only [K_good, K_bad]
      calc 2 * edgeFdbConst k 3 (by omega) * 256 ^ 3 +
            2 * edgeFdbConst k 3 (by omega) * 32 ^ 3 * η⁻¹ ^ 3 * p_bad
          = 2 * edgeFdbConst k 3 (by omega) * (256 ^ 3 + 32 ^ 3 * η⁻¹ ^ 3 * p_bad) := by ring
        _ ≤ 2 * edgeFdbConst k 3 (by omega) * ((256 ^ 3 + 32 ^ 3) * (1 + η⁻¹ ^ 3 * p_bad)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = _ := by ring
    have hcc := cumulantRemainderCoeff_coord_le hN hdata.hμ_nonneg (fun r ↦ hdata.hA_re_mom r a a) 2
    have hcc_nn := cumulantRemainderCoeff_nonneg 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
      (m_abs := fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P)
      (fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg ((A ω a a).re)) r)
    have hK3 := edgeDiagK3_nonneg k
    rw [abs_neg]
    refine (mul_le_of_le_one_left (mul_nonneg hM_nn hcc_nn) (Real.abs_sin_le_one θ)).trans ?_
    calc _ ≤ (edgeDiagK3 k * (1 + η⁻¹ ^ 3 * p_bad)) *
            (cumulantRemConst 2 μ * (Real.sqrt N)⁻¹ ^ 3) :=
          mul_le_mul hM_le hcc hcc_nn (by positivity)
      _ = _ := by ring
  rw [← hlhs]
  have htri := norm_le_insert'
    (∫ ω, ((-Real.sin θ • A ω + Real.cos θ • G ω) a a) * f (M ω) ∂P)
    ((((-Real.sin θ * Real.cos θ * (∫ ω, (A ω a a).re ^ 2 ∂P) +
        Real.cos θ * Real.sin θ * (N : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P))
  have hterm1 : ‖(((-Real.sin θ * Real.cos θ * (∫ ω, (A ω a a).re ^ 2 ∂P) +
        Real.cos θ * Real.sin θ * (N : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ ω, deriv (fun t : ℝ ↦ f (M ω + t • S)) 0 ∂P)‖ ≤
      (c₂ + 1) * edgeDiagK2 k * (N : ℝ)⁻¹ * (δ_G + η⁻¹ ^ 2 * p_bad) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul hva_le hd1_le (norm_nonneg _)
      (mul_nonneg (by linarith [hdata.hc₂_nonneg]) (inv_nonneg.mpr (Nat.cast_nonneg N)))
    linarith
  linarith [htri, hcum, hterm1, hrem2_le]

end EdgeCoordCumulants

end ProbabilityTheory
