module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeTrigFlow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Single-Coordinate Edge Green Function Stein--Cumulant Bound

This module combines the trigonometric interpolation flow (`EdgeTrigFlow`), the fifth-order
two-scale cumulant expansion (`EdgeFubiniStein`), the sharp resolvent derivative bounds
(`EdgeDerivBounds`), and the third-order off-diagonal Stein cancellation (`EdgeSteinCancel`) to
prove explicit finite-`n` comparison bounds between `E[bbpECutoff (resolventEdgeIntegral X)]` and
the matching real (`β = 1`) or complex (`β = 2`) Gaussian expectation.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Higher-derivative regularity along single-entry coordinates -/

section HigherDerivRegularity

private lemma continuous_iteratedDeriv_resolventEdgeIntegral_prod {p n : ℕ}
    (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ) {E₁ E₂ η : ℝ} (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k) :
    Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      iteratedDeriv k (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η) q.2 := by
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  have hw₁ : w₁.im ≠ 0 := by simp [w₁, hη.ne']
  have hw₂ : w₂.im ≠ 0 := by simp [w₂, hη.ne']
  have hupd := continuous_singleEntryUpdate_prod (p := p) (n := n) i₀ μ₀ u
  have hblk : ∀ {w : ℂ}, w.im ≠ 0 →
      Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
        Matrix.entryPerturbProd (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) i₀ μ₀ u w := by
    intro w hw
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    simp only [Matrix.entryPerturbProd_def, Matrix.mul_apply, Matrix.resolventBlock2x2_def]
    refine continuous_finsetSum _ fun c _ ↦ continuous_const.mul ?_
    fin_cases c <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      exact (Matrix.continuous_linearizedResolvent_matrix hw _ _).comp hupd
  have htr : ∀ {w : ℂ}, w.im ≠ 0 →
      Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
        (Matrix.entryPerturbProd
          (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) i₀ μ₀ u w ^ k).trace := by
    intro w hw
    have hp : Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
        Matrix.entryPerturbProd (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) i₀ μ₀ u w ^ k :=
      (hblk hw).pow k
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum _ fun a _ ↦
      (continuous_apply a).comp ((continuous_apply a).comp hp)
  have heq : (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      iteratedDeriv k (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η) q.2) =
      fun q ↦ ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) / Real.pi) *
        ((Matrix.entryPerturbProd (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) i₀ μ₀ u w₂ ^ k).trace -
          (Matrix.entryPerturbProd
            (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) i₀ μ₀ u w₁ ^ k).trace).im :=
    funext fun q ↦ Matrix.iteratedDeriv_resolventEdgeIntegral q.1 i₀ μ₀ u hη k hk q.2
  rw [heq]
  exact continuous_const.mul (Complex.continuous_im.comp ((htr hw₂).sub (htr hw₁)))

private lemma norm_linearizedResolvent_le_edgeM {p n : ℕ} {E₁ E₂ η : ℝ} (hη : 0 < η)
    (B : Matrix (Fin p) (Fin n) ℂ) (x y : Fin p ⊕ Fin n) :
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
    ‖Matrix.linearizedResolvent B w₁ x y‖ ≤ M ∧ ‖Matrix.linearizedResolvent B w₂ x y‖ ≤ M := by
  intro w₁ w₂ M
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  constructor
  · refine (Matrix.norm_linearizedResolvent_apply_le B hw₁ x y).trans ?_
    rw [show w₁.im = η from by simp [w₁]]
    exact (div_le_div_of_nonneg_right
      (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) hη.le).trans
      (le_max_right _ _)
  · refine (Matrix.norm_linearizedResolvent_apply_le B hw₂ x y).trans ?_
    rw [show w₂.im = η from by simp [w₂]]
    exact (div_le_div_of_nonneg_right
      (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))) hη.le).trans
      (le_max_right _ _)

/-- Joint continuity, `C⁴` smoothness, and coarse global bounds for the first-derivative coordinate
map `F r t = deriv (bbpECutoff ∘ Y_u r) t` and its derivatives through order 3 (i.e. orders
`1, 3, 4` of `bbpECutoff ∘ Y_u r`). -/
private lemma regularity_edgeCutoff_deriv_coord {p n : ℕ}
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η CF : ℝ} (hη : 0 < η) (hCF : 1 ≤ CF)
    (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) :
    let g : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r t ↦
      bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u t) E₁ E₂ η)
    let F : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r t ↦ deriv (g r) t
    let M : ℝ := max 1 (max 1 (max ‖(E₁ : ℂ) + (η : ℂ) * I‖ ‖(E₂ : ℂ) + (η : ℂ) * I‖) / η)
    Measurable (Function.uncurry F) ∧
    Measurable (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦ iteratedDeriv 2 (F q.1) q.2) ∧
    Measurable (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦ iteratedDeriv 3 (F q.1) q.2) ∧
    (∀ r, ContDiff ℝ 4 (F r)) ∧
    (∀ r t, |F r t| ≤ 4 * CF * M) ∧
    (∀ r t, |iteratedDeriv 2 (F r) t| ≤ 110 * CF * M ^ 4) ∧
    (∀ r t, |iteratedDeriv 3 (F r) t| ≤ 2000 * CF * M ^ 4) := by
  intro g F M
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_le : ∀ (A : Matrix (Fin p) (Fin n) ℂ) (x y : Fin p ⊕ Fin n),
      ‖Matrix.linearizedResolvent A w₁ x y‖ ≤ M ∧ ‖Matrix.linearizedResolvent A w₂ x y‖ ≤ M :=
    fun A x y ↦ norm_linearizedResolvent_le_edgeM hη A x y
  have hcd_g : ∀ (r : Matrix (Fin p) (Fin n) ℂ) (m : ℕ), ContDiff ℝ m (g r) := fun r m ↦
    bbp_cd_eCut.comp (Matrix.contDiff_resolventEdgeIntegral r i₀ μ₀ u hη m)
  have hiter_F : ∀ (k : ℕ) (r : Matrix (Fin p) (Fin n) ℂ) (t : ℝ),
      iteratedDeriv k (F r) t = iteratedDeriv (k + 1) (g r) t := fun k r t ↦ by
    dsimp only [F]
    exact (congrFun (iteratedDeriv_succ' (f := g r) (n := k)) t).symm
  have hupd := continuous_singleEntryUpdate_prod (p := p) (n := n) i₀ μ₀ u
  have hY0 : Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) E₁ E₂ η :=
    (Matrix.continuous_resolventEdgeIntegral_matrix hη).comp hupd
  have hYk : ∀ k : ℕ, 1 ≤ k → Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      iteratedDeriv k (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η) q.2 :=
    fun k hk ↦ continuous_iteratedDeriv_resolventEdgeIntegral_prod i₀ μ₀ u hη hk
  have hFk : ∀ k : ℕ, Continuous (iteratedDeriv k bbpECutoff) := fun k ↦
    (bbp_cd_eCut (k := (⊤ : ℕ∞))).continuous_iteratedDeriv k (by simp)
  have hcd_Y : ∀ (r : Matrix (Fin p) (Fin n) ℂ) (m : ℕ),
      ContDiff ℝ m (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u t) E₁ E₂ η) :=
    fun r m ↦ Matrix.contDiff_resolventEdgeIntegral r i₀ μ₀ u hη m
  have hmeas0 : Measurable (Function.uncurry F) := by
    have heq : Function.uncurry F = fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
        iteratedDeriv 1 bbpECutoff
          (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) E₁ E₂ η) *
        iteratedDeriv 1 (fun t : ℝ ↦
          Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η) q.2 := by
      ext ⟨r, t⟩
      change F r t = _
      rw [show F r t = iteratedDeriv 1 (g r) t from by rw [iteratedDeriv_one]]
      exact iteratedDeriv_comp_one bbp_cd_eCut (hcd_Y r 1) t
    rw [heq]
    exact (((hFk 1).comp hY0).mul (hYk 1 le_rfl)).measurable
  have hmeas2 : Measurable (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      iteratedDeriv 2 (F q.1) q.2) := by
    have heq : (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦ iteratedDeriv 2 (F q.1) q.2) =
        fun q ↦
          let y := Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) E₁ E₂ η
          let Yq : ℝ → ℝ := fun t ↦
            Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η
          iteratedDeriv 3 bbpECutoff y * iteratedDeriv 1 Yq q.2 ^ 3 +
          3 * iteratedDeriv 2 bbpECutoff y * iteratedDeriv 1 Yq q.2 * iteratedDeriv 2 Yq q.2 +
          iteratedDeriv 1 bbpECutoff y * iteratedDeriv 3 Yq q.2 := by
      ext ⟨r, t⟩
      rw [hiter_F 2 r t]
      exact iteratedDeriv_comp_three bbp_cd_eCut (hcd_Y r 3) t
    rw [heq]
    have hc : Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
        let y := Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) E₁ E₂ η
        let Yq : ℝ → ℝ := fun t ↦
          Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η
        iteratedDeriv 3 bbpECutoff y * iteratedDeriv 1 Yq q.2 ^ 3 +
        3 * iteratedDeriv 2 bbpECutoff y * iteratedDeriv 1 Yq q.2 * iteratedDeriv 2 Yq q.2 +
        iteratedDeriv 1 bbpECutoff y * iteratedDeriv 3 Yq q.2 :=
      ((((hFk 3).comp hY0).mul ((hYk 1 le_rfl).pow 3)).add
        (((continuous_const.mul ((hFk 2).comp hY0)).mul (hYk 1 le_rfl)).mul (hYk 2 (by omega)))).add
        (((hFk 1).comp hY0).mul (hYk 3 (by omega)))
    exact hc.measurable
  have hmeas3 : Measurable (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      iteratedDeriv 3 (F q.1) q.2) := by
    have heq : (fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦ iteratedDeriv 3 (F q.1) q.2) =
        fun q ↦
          let y := Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) E₁ E₂ η
          let Yq : ℝ → ℝ := fun t ↦
            Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η
          iteratedDeriv 4 bbpECutoff y * iteratedDeriv 1 Yq q.2 ^ 4 +
          6 * iteratedDeriv 3 bbpECutoff y * iteratedDeriv 1 Yq q.2 ^ 2 * iteratedDeriv 2 Yq q.2 +
          3 * iteratedDeriv 2 bbpECutoff y * iteratedDeriv 2 Yq q.2 ^ 2 +
          4 * iteratedDeriv 2 bbpECutoff y * iteratedDeriv 1 Yq q.2 * iteratedDeriv 3 Yq q.2 +
          iteratedDeriv 1 bbpECutoff y * iteratedDeriv 4 Yq q.2 := by
      ext ⟨r, t⟩
      rw [hiter_F 3 r t]
      exact iteratedDeriv_comp_four bbp_cd_eCut (hcd_Y r 4) t
    rw [heq]
    have hc : Continuous fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
        let y := Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u q.2) E₁ E₂ η
        let Yq : ℝ → ℝ := fun t ↦
          Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u t) E₁ E₂ η
        iteratedDeriv 4 bbpECutoff y * iteratedDeriv 1 Yq q.2 ^ 4 +
        6 * iteratedDeriv 3 bbpECutoff y * iteratedDeriv 1 Yq q.2 ^ 2 * iteratedDeriv 2 Yq q.2 +
        3 * iteratedDeriv 2 bbpECutoff y * iteratedDeriv 2 Yq q.2 ^ 2 +
        4 * iteratedDeriv 2 bbpECutoff y * iteratedDeriv 1 Yq q.2 * iteratedDeriv 3 Yq q.2 +
        iteratedDeriv 1 bbpECutoff y * iteratedDeriv 4 Yq q.2 :=
      ((((((hFk 4).comp hY0).mul ((hYk 1 le_rfl).pow 4)).add
        (((continuous_const.mul ((hFk 3).comp hY0)).mul ((hYk 1 le_rfl).pow 2)).mul
          (hYk 2 (by omega)))).add
        ((continuous_const.mul ((hFk 2).comp hY0)).mul ((hYk 2 (by omega)).pow 2))).add
        (((continuous_const.mul ((hFk 2).comp hY0)).mul (hYk 1 le_rfl)).mul
          (hYk 3 (by omega)))).add
        (((hFk 1).comp hY0).mul (hYk 4 (by omega)))
    exact hc.measurable
  have hcd_F : ∀ r, ContDiff ℝ 4 (F r) := fun r ↦ by
    have h5 : ContDiff ℝ ((4 : ℕ) + 1 : WithTop ℕ∞) (g r) := by
      have heq : ((4 : ℕ) + 1 : WithTop ℕ∞) = (5 : ℕ) := by norm_cast
      rw [heq]; exact hcd_g r 5
    exact h5.deriv'
  have hB0 : ∀ r t, |F r t| ≤ 4 * CF * M := fun r t ↦ by
    have h1 := iteratedDeriv_comp_one bbp_cd_eCut (hcd_Y r 1) t
    have hF1 : F r t = iteratedDeriv 1 (bbpECutoff ∘ fun s : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u s) E₁ E₂ η) t := by
      rw [iteratedDeriv_one]; rfl
    rw [hF1, h1, abs_mul]
    have hy := abs_iteratedDeriv_one_resolventEdgeIntegral_le r i₀ μ₀ hu hη (by linarith) t
      ⟨(hM_le _ _ _).1, (hM_le _ _ _).1⟩ ⟨(hM_le _ _ _).2, (hM_le _ _ _).2⟩
    have hm := mul_le_mul
      (hF 1 (by omega)
        (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u t) E₁ E₂ η))
      (hy.trans (show 2 * M ≤ 4 * M by linarith)) (abs_nonneg _) (by linarith)
    linarith only [hm, show CF * (4 * M) = 4 * CF * M by ring]
  have hB2 : ∀ r t, |iteratedDeriv 2 (F r) t| ≤ 110 * CF * M ^ 4 := fun r t ↦ by
    rw [hiter_F 2 r t]
    change |iteratedDeriv 3 (bbpECutoff ∘ fun s : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u s) E₁ E₂ η) t| ≤ _
    have h3 := abs_iteratedDeriv_three_edgeCutoff_comp_sub_le r i₀ μ₀ hu hu' hη hM1
      (by linarith) le_rfl (by linarith) hF t 0 0 0 0 ⟨by simp; linarith, by simp; linarith⟩
      ⟨by simp; linarith, by simp; linarith⟩
      ⟨(hM_le _ _ _).1, (hM_le _ _ _).1, by simpa using (hM_le _ _ _).1,
        by simpa using (hM_le _ _ _).1, (hM_le _ _ _).1, (hM_le _ _ _).1,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).1,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).1⟩
      ⟨(hM_le _ _ _).2, (hM_le _ _ _).2, by simpa using (hM_le _ _ _).2,
        by simpa using (hM_le _ _ _).2, (hM_le _ _ _).2, (hM_le _ _ _).2,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).2,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).2⟩
    simpa only [zero_mul, sub_self, Complex.zero_im, mul_zero, add_zero,
      show 110 * CF * M ^ 2 * M ^ 2 = 110 * CF * M ^ 4 by ring] using h3
  have hB3 : ∀ r t, |iteratedDeriv 3 (F r) t| ≤ 2000 * CF * M ^ 4 := fun r t ↦ by
    rw [hiter_F 3 r t]
    change |iteratedDeriv 4 (bbpECutoff ∘ fun s : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u s) E₁ E₂ η) t| ≤ _
    have h4 := abs_iteratedDeriv_four_edgeCutoff_comp_le r i₀ μ₀ hu hu' hη hM1
      (by linarith) le_rfl (by linarith) hF t
      ⟨(hM_le _ _ _).1, (hM_le _ _ _).1, (hM_le _ _ _).1, (hM_le _ _ _).1,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).1,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).1⟩
      ⟨(hM_le _ _ _).2, (hM_le _ _ _).2, (hM_le _ _ _).2, (hM_le _ _ _).2,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).2,
        (Complex.abs_im_le_norm _).trans (hM_le _ _ _).2⟩
    simpa only [show 2000 * CF * M ^ 3 * M = 2000 * CF * M ^ 4 by ring] using h4
  exact ⟨hmeas0, hmeas2, hmeas3, hcd_F, hB0, hB2, hB3⟩

end HigherDerivRegularity

/-! ### Section 2: Unified single-coordinate fifth-order bound and finite-`n` comparison -/

section FiniteNComparison

private lemma abs_integral_split_good_bad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {Good : Set Ω} {Bgood Bglob pBad : ℝ}
    (hGood : NullMeasurableSet Good P)
    (hBgood : ∀ ω ∈ Good, |f ω| ≤ Bgood) (hBgood_nn : 0 ≤ Bgood)
    (hBglob : ∀ ω, |f ω| ≤ Bglob) (hBglob_nn : 0 ≤ Bglob) (hpBad : P.real Goodᶜ ≤ pBad) :
    |∫ ω, f ω ∂P| ≤ Bgood + pBad * Bglob := by
  have hc := norm_integral_split_good_bad (f := fun ω ↦ (f ω : ℂ)) hGood
    (fun ω hω ↦ by simpa using hBgood ω hω) hBgood_nn
    (fun ω ↦ by simpa using hBglob ω) hBglob_nn hpBad
  have hint : ∫ ω, (f ω : ℂ) ∂P = ((∫ ω, f ω ∂P : ℝ) : ℂ) := by
    by_cases hfi : Integrable f P
    · exact Complex.ofRealCLM.integral_comp_comm hfi
    · have hcni : ¬Integrable (fun ω ↦ (f ω : ℂ)) P := fun hci ↦
        hfi (by simpa using Complex.reCLM.integrable_comp hci)
      rw [integral_undef hfi, integral_undef hcni]; simp
  rw [hint, Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

private lemma moment_bounds_trig_coord {Ω ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    {P : Measure Ω} {PG : Measure ΩG}
    {n : ℕ} (hn : 1 ≤ n) {U : Ω × ΩG → ℝ} {V : Ω × ΩG → ℝ} {μ μG : ℕ → ℝ}
    (hU_aem : AEMeasurable U (P.prod PG)) (hV_aem : AEMeasurable V (P.prod PG))
    (hU_mom : ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun q ↦ Real.sqrt (n : ℝ) * U q) k (P.prod PG) ∧
      ∫ q, |Real.sqrt (n : ℝ) * U q| ^ k ∂(P.prod PG) ≤ μ k)
    (hV_mom : ∀ k ≥ 1, 0 < μG k ∧
      MemLp (fun q ↦ Real.sqrt (n : ℝ) * V q) k (P.prod PG) ∧
      ∫ q, |Real.sqrt (n : ℝ) * V q| ^ k ∂(P.prod PG) ≤ μG k)
    (θ : ℝ) (q : ℕ) :
    let Pprod := P.prod PG
    let Z : Ω × ΩG → ℝ := fun p ↦ Real.cos θ * U p + Real.sin θ * V p
    let W : Ω × ΩG → ℝ := fun p ↦ -Real.sin θ * U p + Real.cos θ * V p
    let μt : ℕ → ℝ := trigInterpMomentBound μ μG
    Integrable (fun p ↦ |U p| ^ (5 + q)) Pprod ∧
    Integrable (fun p ↦ |V p| ^ (5 + q)) Pprod ∧
    Integrable (fun p ↦ |Z p| ^ (5 + q)) Pprod ∧
    (∀ k ≥ 1, ∫ p, |U p| ^ k ∂Pprod ≤ μ k * (n : ℝ) ^ (-(k : ℝ) / 2)) ∧
    (∀ k ≥ 1, ∫ p, |Z p| ^ k ∂Pprod ≤ μt k * (n : ℝ) ^ (-(k : ℝ) / 2)) ∧
    (∀ k ≥ 1, ∫ p, |W p| * |Z p| ^ k ∂Pprod ≤ μt (k + 1) * (n : ℝ) ^ (-((k + 1 : ℕ) : ℝ) / 2)) := by
  intro Pprod Z W μt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hscale : ∀ (k : ℕ), ((Real.sqrt (n : ℝ))⁻¹) ^ k = (n : ℝ) ^ (-(k : ℝ) / 2) := fun k ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; ring
  have hU_k : ∀ k ≥ 1, Integrable (fun p ↦ |U p| ^ k) Pprod ∧
      ∫ p, |U p| ^ k ∂Pprod ≤ μ k * (n : ℝ) ^ (-(k : ℝ) / 2) := fun k hk ↦ by
    have ⟨_, hlp, hbd⟩ := hU_mom k hk
    have hint_sc : Integrable (fun p ↦ |Real.sqrt (n : ℝ) * U p| ^ k) Pprod := by
      simpa [Real.norm_eq_abs] using hlp.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
    have heq : (fun p ↦ |U p| ^ k) =
        fun p ↦ ((Real.sqrt (n : ℝ))⁻¹) ^ k * |Real.sqrt (n : ℝ) * U p| ^ k := funext fun p ↦ by
      rw [abs_mul, abs_of_pos hsqn, mul_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hsqn.ne', one_pow, one_mul]
    rw [heq]
    refine ⟨hint_sc.const_mul _, ?_⟩
    rw [integral_const_mul, hscale k, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hn0.le _)
  have hV_k : ∀ k ≥ 1, Integrable (fun p ↦ |V p| ^ k) Pprod ∧
      ∫ p, |V p| ^ k ∂Pprod ≤ μG k * (n : ℝ) ^ (-(k : ℝ) / 2) := fun k hk ↦ by
    have ⟨_, hlp, hbd⟩ := hV_mom k hk
    have hint_sc : Integrable (fun p ↦ |Real.sqrt (n : ℝ) * V p| ^ k) Pprod := by
      simpa [Real.norm_eq_abs] using hlp.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))
    have heq : (fun p ↦ |V p| ^ k) =
        fun p ↦ ((Real.sqrt (n : ℝ))⁻¹) ^ k * |Real.sqrt (n : ℝ) * V p| ^ k := funext fun p ↦ by
      rw [abs_mul, abs_of_pos hsqn, mul_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hsqn.ne', one_pow, one_mul]
    rw [heq]
    refine ⟨hint_sc.const_mul _, ?_⟩
    rw [integral_const_mul, hscale k, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hn0.le _)
  have hZ_le : ∀ p, |Z p| ≤ |U p| + |V p| := fun p ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
  have hW_le : ∀ p, |W p| ≤ |U p| + |V p| := fun p ↦ by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)
  have hpow_sum : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ k : ℕ,
      (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := fun a b ha hb k ↦ by
    have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
    have h2 : (a + b) ^ k ≤ (2 : ℝ) ^ k * (max a b) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1 k
    have h3 : (max a b) ^ k ≤ a ^ k + b ^ k := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [pow_nonneg ha k]
      · rw [max_eq_left hba]; linarith [pow_nonneg hb k]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hUV_k : ∀ k ≥ 1, Integrable (fun p ↦ (2 : ℝ) ^ k * (|U p| ^ k + |V p| ^ k)) Pprod ∧
      ∫ p, (2 : ℝ) ^ k * (|U p| ^ k + |V p| ^ k) ∂Pprod ≤
        μt k * (n : ℝ) ^ (-(k : ℝ) / 2) := fun k hk ↦ by
    refine ⟨((hU_k k hk).1.add (hV_k k hk).1).const_mul _, ?_⟩
    dsimp only [μt]
    rw [integral_const_mul, integral_add (hU_k k hk).1 (hV_k k hk).1, trigInterpMomentBound_def]
    have hadd := add_le_add (hU_k k hk).2 (hV_k k hk).2
    have hmul := mul_le_mul_of_nonneg_left hadd (show 0 ≤ (2 : ℝ) ^ k by positivity)
    linarith only [hmul, show (2 : ℝ) ^ k * (μ k * (n : ℝ) ^ (-(k : ℝ) / 2) +
      μG k * (n : ℝ) ^ (-(k : ℝ) / 2)) =
      (2 : ℝ) ^ k * (μ k + μG k) * (n : ℝ) ^ (-(k : ℝ) / 2) by ring]
  have hZ_aem : AEMeasurable Z Pprod := (hU_aem.const_mul _).add (hV_aem.const_mul _)
  have hW_aem : AEMeasurable W Pprod := (hU_aem.const_mul _).add (hV_aem.const_mul _)
  have hZ_int : ∀ k ≥ 1, Integrable (fun p ↦ |Z p| ^ k) Pprod := fun k hk ↦
    (hUV_k k hk).1.mono'
      ((continuous_abs.measurable.pow_const k).comp_aemeasurable hZ_aem).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hZ_le p) k).trans
          (hpow_sum _ _ (abs_nonneg _) (abs_nonneg _) k))
  refine ⟨(hU_k (5 + q) (by omega)).1, (hV_k (5 + q) (by omega)).1, hZ_int (5 + q) (by omega),
    fun k hk ↦ (hU_k k hk).2, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · refine (integral_mono (hZ_int k hk) (hUV_k k hk).1 fun p ↦
      (pow_le_pow_left₀ (abs_nonneg _) (hZ_le p) k).trans
        (hpow_sum _ _ (abs_nonneg _) (abs_nonneg _) k)).trans (hUV_k k hk).2
  · have hWZ_int : Integrable (fun p ↦ |W p| * |Z p| ^ k) Pprod :=
      (hUV_k (k + 1) (by omega)).1.mono'
        ((continuous_abs.measurable.comp_aemeasurable hW_aem).mul
          ((continuous_abs.measurable.pow_const k).comp_aemeasurable hZ_aem)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))]
          calc |W p| * |Z p| ^ k ≤ (|U p| + |V p|) * (|U p| + |V p|) ^ k :=
                mul_le_mul (hW_le p) (pow_le_pow_left₀ (abs_nonneg _) (hZ_le p) k)
                  (pow_nonneg (abs_nonneg _) _) (by positivity)
            _ = (|U p| + |V p|) ^ (k + 1) := by rw [pow_succ']
            _ ≤ (2 : ℝ) ^ (k + 1) * (|U p| ^ (k + 1) + |V p| ^ (k + 1)) :=
                hpow_sum _ _ (abs_nonneg _) (abs_nonneg _) (k + 1))
    refine (integral_mono hWZ_int (hUV_k (k + 1) (by omega)).1 fun p ↦ ?_).trans
      (hUV_k (k + 1) (by omega)).2
    calc |W p| * |Z p| ^ k ≤ (|U p| + |V p|) * (|U p| + |V p|) ^ k :=
          mul_le_mul (hW_le p) (pow_le_pow_left₀ (abs_nonneg _) (hZ_le p) k)
            (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (|U p| + |V p|) ^ (k + 1) := by rw [pow_succ']
      _ ≤ (2 : ℝ) ^ (k + 1) * (|U p| ^ (k + 1) + |V p| ^ (k + 1)) :=
          hpow_sum _ _ (abs_nonneg _) (abs_nonneg _) (k + 1)

private lemma abs_integral_deriv2_coord_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {A R : Ω → Matrix (Fin p) (Fin n) ℂ} {Z : Ω → ℝ}
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C₀ Ψ CF pBad B_cancel : ℝ}
    (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ) (hΨC : 4 * Ψ ≤ C₀)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    (_hpBad_nn : 0 ≤ pBad) (_hBc_nn : 0 ≤ B_cancel)
    {m₁ m₂ m₁c m₂c : ℂ}
    (hm_norm : ‖m₁‖ ≤ C₀ ∧ ‖m₂‖ ≤ C₀ ∧ ‖m₁c‖ ≤ C₀ ∧ ‖m₂c‖ ≤ C₀)
    (hm_im : |m₁.im| ≤ Ψ ∧ |m₂.im| ≤ Ψ ∧ |m₁c.im| ≤ Ψ ∧ |m₂c.im| ≤ Ψ)
    (hA_aem : AEMeasurable A P) (hR_aem : AEMeasurable R P) (hZ_aem : AEMeasurable Z P)
    (hrecon : ∀ ω, Matrix.singleEntryUpdate (R ω) i₀ μ₀ u (Z ω) = A ω)
    (hpBad : P.real {ω | ¬Matrix.ResolventLocalGood (A ω) ((E₁ : ℂ) + (η : ℂ) * I)
        ((E₂ : ℂ) + (η : ℂ) * I) m₁ m₂ m₁c m₂c Ψ} ≤ pBad)
    (hF2_m : Measurable fun q : Matrix (Fin p) (Fin n) ℂ × ℝ ↦
      iteratedDeriv 2 (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate q.1 i₀ μ₀ u s)
          E₁ E₂ η)) t) q.2)
    (hB2 : ∀ r t, |iteratedDeriv 2 (fun t' : ℝ ↦ deriv (fun s : ℝ ↦
        bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u s)
          E₁ E₂ η)) t') t| ≤
      110 * CF * (max 1 (max 1 (max ‖(E₁ : ℂ) + (η : ℂ) * I‖ ‖(E₂ : ℂ) + (η : ℂ) * I‖) / η)) ^ 4)
    (hcancel :
      let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun M ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      (‖∫ ω, ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inl i₀) ∂P‖ ≤ B_cancel ∧
       ‖∫ ω, ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inr μ₀) ∂P‖ ≤ B_cancel) ∧
      (‖∫ ω, ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inl i₀) ∂P‖ ≤ B_cancel ∧
       ‖∫ ω, ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inr μ₀) ∂P‖ ≤ B_cancel)) :
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
    |∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate (R ω) i₀ μ₀ u s)
          E₁ E₂ η)) t) (Z ω) ∂P| ≤
      1760 * CF * C₀ ^ 2 * Ψ ^ 2 + pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M) +
      8 * C₀ ^ 2 * B_cancel := by
  intro w₁ w₂ M
  set Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun B ↦ Matrix.resolventEdgeIntegral B E₁ E₂ η
  set g : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r s ↦
    bbpECutoff (Y (Matrix.singleEntryUpdate r i₀ μ₀ u s))
  set F : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r t ↦ deriv (g r) t
  have hM1 : 1 ≤ M := le_max_left _ _
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  have hM_le : ∀ (B : Matrix (Fin p) (Fin n) ℂ) (x y : Fin p ⊕ Fin n),
      ‖Matrix.linearizedResolvent B w₁ x y‖ ≤ M ∧ ‖Matrix.linearizedResolvent B w₂ x y‖ ≤ M :=
    fun B x y ↦ norm_linearizedResolvent_le_edgeM hη B x y
  have hGoodΩ : NullMeasurableSet
      {ω | Matrix.ResolventLocalGood (A ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ} P :=
    hA_aem.nullMeasurable
      (Matrix.measurableSet_resolventLocalGood hw₁.ne' hw₂.ne' m₁ m₂ m₁c m₂c Ψ)
  set L : Ω → ℝ := fun ω ↦ (6 / Real.pi) * deriv bbpECutoff (Y (A ω)) *
    (m₂ * m₂c * (u * Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
      m₁ * m₁c * (u * Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inr μ₀))).im
  have hL_bd : ∀ ω, |L ω| ≤ 8 * CF * C₀ ^ 2 * M := fun ω ↦ by
    dsimp only [L]
    rw [abs_mul, abs_mul]
    have h6pi : |6 / Real.pi| ≤ 2 := by
      rw [abs_of_pos (div_pos (by norm_num) Real.pi_pos), div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hf1 : |deriv bbpECutoff (Y (A ω))| ≤ CF := by
      rw [← iteratedDeriv_one]; exact hF 1 (by omega) _
    have him : |(m₂ * m₂c * (u * Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inl i₀) +
          conj u * Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
        m₁ * m₁c * (u * Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inl i₀) +
          conj u * Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inr μ₀))).im| ≤
        4 * C₀ ^ 2 * M := by
      refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
      have hb : ∀ {mc₁ mc₂ : ℂ} {w : ℂ}, ‖mc₁‖ ≤ C₀ → ‖mc₂‖ ≤ C₀ →
          (∀ x y, ‖Matrix.linearizedResolvent (A ω) w x y‖ ≤ M) →
          ‖mc₁ * mc₂ * (u * Matrix.linearizedResolvent (A ω) w (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent (A ω) w (Sum.inl i₀) (Sum.inr μ₀))‖ ≤
            2 * C₀ ^ 2 * M := fun {mc₁ mc₂ w} h1 h2 hG ↦ by
        rw [norm_mul, norm_mul]
        have h12 : ‖mc₁‖ * ‖mc₂‖ ≤ C₀ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
        have hG2 : ‖u * Matrix.linearizedResolvent (A ω) w (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent (A ω) w (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ 2 * M := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]
          linarith [hG (Sum.inr μ₀) (Sum.inl i₀), hG (Sum.inl i₀) (Sum.inr μ₀)]
        have hm := mul_le_mul h12 hG2 (norm_nonneg _) (by positivity)
        linarith only [hm, show C₀ ^ 2 * (2 * M) = 2 * C₀ ^ 2 * M by ring]
      linarith only [hb hm_norm.2.1 hm_norm.2.2.2 (fun x y ↦ (hM_le (A ω) x y).2),
        hb hm_norm.1 hm_norm.2.2.1 (fun x y ↦ (hM_le (A ω) x y).1)]
    have hm1 := mul_le_mul h6pi hf1 (abs_nonneg _) (by norm_num)
    have hm2 := mul_le_mul hm1 him (abs_nonneg _) (by positivity)
    linarith only [hm2, show 2 * CF * (4 * C₀ ^ 2 * M) = 8 * CF * C₀ ^ 2 * M by ring]
  have hL_int : Integrable L P := by
    have hG_m : ∀ (w : ℂ) (hw : w.im ≠ 0) (a b : Fin p ⊕ Fin n),
        AEMeasurable (fun ω ↦ Matrix.linearizedResolvent (A ω) w a b) P := fun w hw a b ↦
      (Matrix.continuous_linearizedResolvent_matrix hw a b).measurable.comp_aemeasurable hA_aem
    have hF1_m : AEMeasurable (fun ω ↦ deriv bbpECutoff (Y (A ω))) P :=
      (continuous_deriv_edgeCutoff.comp
        (Matrix.continuous_resolventEdgeIntegral_matrix hη)).measurable.comp_aemeasurable hA_aem
    have hL_aem : AEMeasurable L P := by
      dsimp only [L]
      refine (hF1_m.const_mul _).mul (Complex.continuous_im.measurable.comp_aemeasurable ?_)
      refine ((((hG_m w₂ hw₂.ne' _ _).const_mul _).add
          ((hG_m w₂ hw₂.ne' _ _).const_mul _)).const_mul _).sub
        ((((hG_m w₁ hw₁.ne' _ _).const_mul _).add
          ((hG_m w₁ hw₁.ne' _ _).const_mul _)).const_mul _)
    exact Integrable.of_bound hL_aem.aestronglyMeasurable (8 * CF * C₀ ^ 2 * M)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hL_bd ω)
  have hF2_int : Integrable (fun ω ↦ iteratedDeriv 2 (F (R ω)) (Z ω)) P :=
    Integrable.of_bound
      (hF2_m.comp_aemeasurable (hR_aem.prodMk hZ_aem)).aestronglyMeasurable
      (110 * CF * M ^ 4) (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hB2 _ _)
  have hsplit : ∫ ω, iteratedDeriv 2 (F (R ω)) (Z ω) ∂P =
      (∫ ω, (iteratedDeriv 2 (F (R ω)) (Z ω) + L ω) ∂P) - ∫ ω, L ω ∂P := by
    rw [integral_add hF2_int hL_int]; ring
  have hres_le : |∫ ω, (iteratedDeriv 2 (F (R ω)) (Z ω) + L ω) ∂P| ≤
      1760 * CF * C₀ ^ 2 * Ψ ^ 2 + pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M) := by
    refine abs_integral_split_good_bad hGoodΩ ?_ (by positivity) ?_ (by positivity) hpBad
    · intro ω hω
      have hiter2 : iteratedDeriv 2 (F (R ω)) (Z ω) = iteratedDeriv 3 (g (R ω)) (Z ω) :=
        (congrFun (iteratedDeriv_succ' (f := g (R ω)) (n := 2)) (Z ω)).symm
      rw [hiter2]
      have hall := Matrix.norm_linearizedResolvent_le_of_resolventLocalGood hω hm_norm (by linarith)
      have hω' : Matrix.ResolventLocalGood (A ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ := hω
      rw [Matrix.resolventLocalGood_def] at hω'
      have him_g :
          |(Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inl i₀)).im| ≤ 2 * Ψ ∧
          |(Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ 2 * Ψ ∧
          |(Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inl i₀)).im| ≤ 2 * Ψ ∧
          |(Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ 2 * Ψ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 := (Complex.abs_im_le_norm _).trans (hω'.1 i₀).1
          rw [Complex.sub_im] at h1
          linarith [abs_sub_abs_le_abs_sub
            (Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inl i₀)).im m₁.im, hm_im.1]
        · have h1 := (Complex.abs_im_le_norm _).trans (hω'.2.1 μ₀).1
          rw [Complex.sub_im] at h1
          linarith [abs_sub_abs_le_abs_sub
            (Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inr μ₀)).im m₁c.im, hm_im.2.2.1]
        · have h1 := (Complex.abs_im_le_norm _).trans (hω'.1 i₀).2
          rw [Complex.sub_im] at h1
          linarith [abs_sub_abs_le_abs_sub
            (Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inl i₀)).im m₂.im, hm_im.2.1]
        · have h1 := (Complex.abs_im_le_norm _).trans (hω'.2.1 μ₀).2
          rw [Complex.sub_im] at h1
          linarith [abs_sub_abs_le_abs_sub
            (Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inr μ₀)).im m₂c.im, hm_im.2.2.2]
      have h3 := abs_iteratedDeriv_three_edgeCutoff_comp_sub_le (R ω) i₀ μ₀ hu hu' hη
        (by linarith : 1 ≤ 2 * C₀) (by positivity : 0 ≤ 2 * Ψ) (by linarith) (by linarith) hF
        (Z ω) m₁ m₁c m₂ m₂c ⟨hm_norm.1.trans (by linarith), hm_norm.2.2.1.trans (by linarith)⟩
        ⟨hm_norm.2.1.trans (by linarith), hm_norm.2.2.2.trans (by linarith)⟩
        ⟨by rw [hrecon ω]; exact (hall _ _).1, by rw [hrecon ω]; exact (hall _ _).1,
          by rw [hrecon ω]; exact (hω'.1 i₀).1.trans (by linarith),
          by rw [hrecon ω]; exact (hω'.2.1 μ₀).1.trans (by linarith),
          by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).1.trans (by linarith),
          by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).1.trans (by linarith),
          by rw [hrecon ω]; exact him_g.1, by rw [hrecon ω]; exact him_g.2.1⟩
        ⟨by rw [hrecon ω]; exact (hall _ _).2, by rw [hrecon ω]; exact (hall _ _).2,
          by rw [hrecon ω]; exact (hω'.1 i₀).2.trans (by linarith),
          by rw [hrecon ω]; exact (hω'.2.1 μ₀).2.trans (by linarith),
          by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).2.trans (by linarith),
          by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).2.trans (by linarith),
          by rw [hrecon ω]; exact him_g.2.2.1, by rw [hrecon ω]; exact him_g.2.2.2⟩
      dsimp only at h3
      rw [hrecon ω] at h3
      refine h3.trans (le_of_eq ?_); ring
    · intro ω
      exact (abs_add_le _ _).trans (add_le_add (hB2 (R ω) (Z ω)) (hL_bd ω))
  have hL_le : |∫ ω, L ω ∂P| ≤ 8 * C₀ ^ 2 * B_cancel := by
    have hint_w : ∀ {w : ℂ}, (w = w₁ ∨ w = w₂) → ∀ a b : Fin p ⊕ Fin n,
        Integrable (fun ω ↦ ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (A ω) w a b) P := fun {w} hw a b ↦ by
      have hw_im : w.im ≠ 0 := by rcases hw with rfl | rfl; exacts [hw₁.ne', hw₂.ne']
      have hF1_m : AEMeasurable (fun ω ↦ ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ)) P :=
        (Complex.continuous_ofReal.comp (continuous_deriv_edgeCutoff.comp
          (Matrix.continuous_resolventEdgeIntegral_matrix hη))).measurable.comp_aemeasurable hA_aem
      have hG_m : AEMeasurable (fun ω ↦ Matrix.linearizedResolvent (A ω) w a b) P :=
        (Matrix.continuous_linearizedResolvent_matrix hw_im a b).measurable.comp_aemeasurable hA_aem
      refine Integrable.of_bound (hF1_m.mul hG_m).aestronglyMeasurable (CF * M)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hf1 : |deriv bbpECutoff (Y (A ω))| ≤ CF := by
        rw [← iteratedDeriv_one]; exact hF 1 (by omega) _
      have hgw : ‖Matrix.linearizedResolvent (A ω) w a b‖ ≤ M := by
        rcases hw with rfl | rfl
        · exact (hM_le (A ω) a b).1
        · exact (hM_le (A ω) a b).2
      exact mul_le_mul hf1 hgw (norm_nonneg _) (by linarith)
    set T2r : Ω → ℂ := fun ω ↦ ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inl i₀)
    set T2l : Ω → ℂ := fun ω ↦ ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inr μ₀)
    set T1r : Ω → ℂ := fun ω ↦ ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inl i₀)
    set T1l : Ω → ℂ := fun ω ↦ ((deriv bbpECutoff (Y (A ω)) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inr μ₀)
    have hT2r : Integrable T2r P := hint_w (Or.inr rfl) _ _
    have hT2l : Integrable T2l P := hint_w (Or.inr rfl) _ _
    have hT1r : Integrable T1r P := hint_w (Or.inl rfl) _ _
    have hT1l : Integrable T1l P := hint_w (Or.inl rfl) _ _
    set ZC : Ω → ℂ := fun ω ↦
      (m₂ * m₂c * u) * T2r ω + (m₂ * m₂c * conj u) * T2l ω -
      ((m₁ * m₁c * u) * T1r ω + (m₁ * m₁c * conj u) * T1l ω)
    have hZC_int : Integrable ZC P :=
      ((hT2r.const_mul _).add (hT2l.const_mul _)).sub
        ((hT1r.const_mul _).add (hT1l.const_mul _))
    have hL_eq : L = fun ω ↦ (6 / Real.pi) * (ZC ω).im := funext fun ω ↦ by
      dsimp only [L, ZC, T2r, T2l, T1r, T1l]
      rw [mul_assoc, ← Complex.im_ofReal_mul]
      congr 2; ring
    rw [hL_eq, integral_const_mul,
      show ∫ ω, (ZC ω).im ∂P = (∫ ω, ZC ω ∂P).im from Complex.imCLM.integral_comp_comm hZC_int,
      abs_mul]
    have h6pi : |6 / Real.pi| ≤ 2 := by
      rw [abs_of_pos (div_pos (by norm_num) Real.pi_pos), div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hZC_norm : |(∫ ω, ZC ω ∂P).im| ≤ 4 * C₀ ^ 2 * B_cancel := by
      refine (Complex.abs_im_le_norm _).trans ?_
      have hintZC : ∫ ω, ZC ω ∂P =
          (m₂ * m₂c * u) * (∫ ω, T2r ω ∂P) + (m₂ * m₂c * conj u) * (∫ ω, T2l ω ∂P) -
          ((m₁ * m₁c * u) * (∫ ω, T1r ω ∂P) + (m₁ * m₁c * conj u) * (∫ ω, T1l ω ∂P)) := by
        have hT2a : Integrable (fun ω ↦ (m₂ * m₂c * u) * T2r ω +
            (m₂ * m₂c * conj u) * T2l ω) P := (hT2r.const_mul _).add (hT2l.const_mul _)
        have hT1a : Integrable (fun ω ↦ (m₁ * m₁c * u) * T1r ω +
            (m₁ * m₁c * conj u) * T1l ω) P := (hT1r.const_mul _).add (hT1l.const_mul _)
        dsimp only [ZC]
        rw [integral_sub hT2a hT1a,
          integral_add (hT2r.const_mul _) (hT2l.const_mul _),
          integral_add (hT1r.const_mul _) (hT1l.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hintZC]
      have hb : ∀ {mc₁ mc₂ v Ic : ℂ}, ‖mc₁‖ ≤ C₀ → ‖mc₂‖ ≤ C₀ → ‖v‖ = 1 →
          ‖Ic‖ ≤ B_cancel → ‖(mc₁ * mc₂ * v) * Ic‖ ≤ C₀ ^ 2 * B_cancel := by
        intro mc₁ mc₂ v Ic h1 h2 hv hI
        rw [norm_mul, norm_mul, norm_mul, hv, mul_one]
        have h12 : ‖mc₁‖ * ‖mc₂‖ ≤ C₀ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
        exact mul_le_mul h12 hI (norm_nonneg _) (by positivity)
      have h1 := hb hm_norm.2.1 hm_norm.2.2.2 hu hcancel.2.1
      have h2 := hb hm_norm.2.1 hm_norm.2.2.2 (by rw [RCLike.norm_conj, hu]) hcancel.2.2
      have h3 := hb hm_norm.1 hm_norm.2.2.1 hu hcancel.1.1
      have h4 := hb hm_norm.1 hm_norm.2.2.1 (by rw [RCLike.norm_conj, hu]) hcancel.1.2
      have hsub := norm_sub_le
        ((m₂ * m₂c * u) * (∫ ω, T2r ω ∂P) + (m₂ * m₂c * conj u) * (∫ ω, T2l ω ∂P))
        ((m₁ * m₁c * u) * (∫ ω, T1r ω ∂P) + (m₁ * m₁c * conj u) * (∫ ω, T1l ω ∂P))
      have hadd2 := norm_add_le
        ((m₂ * m₂c * u) * (∫ ω, T2r ω ∂P)) ((m₂ * m₂c * conj u) * (∫ ω, T2l ω ∂P))
      have hadd1 := norm_add_le
        ((m₁ * m₁c * u) * (∫ ω, T1r ω ∂P)) ((m₁ * m₁c * conj u) * (∫ ω, T1l ω ∂P))
      linarith only [hsub, hadd2, hadd1, h1, h2, h3, h4]
    have hm := mul_le_mul h6pi hZC_norm (abs_nonneg _) (by norm_num)
    linarith only [hm, show 2 * (4 * C₀ ^ 2 * B_cancel) = 8 * C₀ ^ 2 * B_cancel by ring]
  rw [hsplit]
  exact (abs_sub _ _).trans (add_le_add hres_le hL_le)

private lemma abs_integral_deriv3_coord_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} {A R : Ω → Matrix (Fin p) (Fin n) ℂ} {Z : Ω → ℝ}
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C₀ Ψ CF pBad : ℝ}
    (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ) (hΨC : 4 * Ψ ≤ C₀)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    {m₁ m₂ m₁c m₂c : ℂ}
    (hm_norm : ‖m₁‖ ≤ C₀ ∧ ‖m₂‖ ≤ C₀ ∧ ‖m₁c‖ ≤ C₀ ∧ ‖m₂c‖ ≤ C₀)
    (hm_im : |m₁.im| ≤ Ψ ∧ |m₂.im| ≤ Ψ ∧ |m₁c.im| ≤ Ψ ∧ |m₂c.im| ≤ Ψ)
    (hA_aem : AEMeasurable A P)
    (hrecon : ∀ ω, Matrix.singleEntryUpdate (R ω) i₀ μ₀ u (Z ω) = A ω)
    (hpBad : P.real {ω | ¬Matrix.ResolventLocalGood (A ω) ((E₁ : ℂ) + (η : ℂ) * I)
        ((E₂ : ℂ) + (η : ℂ) * I) m₁ m₂ m₁c m₂c Ψ} ≤ pBad)
    (hB3 : ∀ r t, |iteratedDeriv 3 (fun t' : ℝ ↦ deriv (fun s : ℝ ↦
        bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u s)
          E₁ E₂ η)) t') t| ≤
      2000 * CF * (max 1 (max 1 (max ‖(E₁ : ℂ) + (η : ℂ) * I‖ ‖(E₂ : ℂ) + (η : ℂ) * I‖) / η)) ^ 4) :
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
    |∫ ω, iteratedDeriv 3 (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate (R ω) i₀ μ₀ u s)
          E₁ E₂ η)) t) (Z ω) ∂P| ≤
      32000 * CF * C₀ ^ 3 * Ψ + pBad * (2000 * CF * M ^ 4) := by
  intro w₁ w₂ M
  set g : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r s ↦
    bbpECutoff (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r i₀ μ₀ u s) E₁ E₂ η)
  set F : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r t ↦ deriv (g r) t
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  have hGoodΩ : NullMeasurableSet
      {ω | Matrix.ResolventLocalGood (A ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ} P :=
    hA_aem.nullMeasurable
      (Matrix.measurableSet_resolventLocalGood hw₁.ne' hw₂.ne' m₁ m₂ m₁c m₂c Ψ)
  refine abs_integral_split_good_bad hGoodΩ ?_ (by positivity)
    (fun ω ↦ hB3 (R ω) (Z ω)) (by positivity) hpBad
  intro ω hω
  have hiter3 : iteratedDeriv 3 (F (R ω)) (Z ω) = iteratedDeriv 4 (g (R ω)) (Z ω) :=
    (congrFun (iteratedDeriv_succ' (f := g (R ω)) (n := 3)) (Z ω)).symm
  rw [hiter3]
  have hall := Matrix.norm_linearizedResolvent_le_of_resolventLocalGood hω hm_norm (by linarith)
  have hω' : Matrix.ResolventLocalGood (A ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ := hω
  rw [Matrix.resolventLocalGood_def] at hω'
  have him_g :
      |(Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inl i₀)).im| ≤ 2 * Ψ ∧
      |(Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ 2 * Ψ ∧
      |(Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inl i₀)).im| ≤ 2 * Ψ ∧
      |(Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ 2 * Ψ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := (Complex.abs_im_le_norm _).trans (hω'.1 i₀).1
      rw [Complex.sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub
        (Matrix.linearizedResolvent (A ω) w₁ (Sum.inl i₀) (Sum.inl i₀)).im m₁.im, hm_im.1]
    · have h1 := (Complex.abs_im_le_norm _).trans (hω'.2.1 μ₀).1
      rw [Complex.sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub
        (Matrix.linearizedResolvent (A ω) w₁ (Sum.inr μ₀) (Sum.inr μ₀)).im m₁c.im, hm_im.2.2.1]
    · have h1 := (Complex.abs_im_le_norm _).trans (hω'.1 i₀).2
      rw [Complex.sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub
        (Matrix.linearizedResolvent (A ω) w₂ (Sum.inl i₀) (Sum.inl i₀)).im m₂.im, hm_im.2.1]
    · have h1 := (Complex.abs_im_le_norm _).trans (hω'.2.1 μ₀).2
      rw [Complex.sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub
        (Matrix.linearizedResolvent (A ω) w₂ (Sum.inr μ₀) (Sum.inr μ₀)).im m₂c.im, hm_im.2.2.2]
  have h4 := abs_iteratedDeriv_four_edgeCutoff_comp_le (R ω) i₀ μ₀ hu hu' hη
    (by linarith : 1 ≤ 2 * C₀) (by positivity : 0 ≤ 2 * Ψ) (by linarith) (by linarith) hF (Z ω)
    ⟨by rw [hrecon ω]; exact (hall _ _).1, by rw [hrecon ω]; exact (hall _ _).1,
      by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).1.trans (by linarith),
      by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).1.trans (by linarith),
      by rw [hrecon ω]; exact him_g.1, by rw [hrecon ω]; exact him_g.2.1⟩
    ⟨by rw [hrecon ω]; exact (hall _ _).2, by rw [hrecon ω]; exact (hall _ _).2,
      by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).2.trans (by linarith),
      by rw [hrecon ω]; exact (hω'.2.2 _ _ (by simp)).2.trans (by linarith),
      by rw [hrecon ω]; exact him_g.2.2.1, by rw [hrecon ω]; exact him_g.2.2.2⟩
  refine h4.trans (le_of_eq ?_); ring

/-- Unified single-coordinate fifth-order Stein--cumulant bound at fixed interpolation angle `θ`,
combining `EdgeFubiniStein.abs_integral_indep_trig_mul_sub_cumulant_twoScale_le`, the sharp
derivative bounds of `EdgeDerivBounds`, and the off-diagonal Stein cancellation of
`EdgeSteinCancel`. -/
theorem abs_integral_trig_coord_bound
    {Ω ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    {P : Measure Ω} {PG : Measure ΩG} [IsProbabilityMeasure P] [IsProbabilityMeasure PG]
    {p n : ℕ} (_hp : 1 ≤ p) (hn : 1 ≤ n)
    {X : Ω → Matrix (Fin p) (Fin n) ℂ} {G : ΩG → Matrix (Fin p) (Fin n) ℂ}
    {μ μG : ℕ → ℝ} (θ : ℝ) (i₀ : Fin p) (μ₀ : Fin n)
    {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {R : Ω × ΩG → Matrix (Fin p) (Fin n) ℂ} {U V : Ω × ΩG → ℝ}
    (hR_aem : AEMeasurable R (P.prod PG)) (hU_aem : AEMeasurable U (P.prod PG))
    (hV_aem : AEMeasurable V (P.prod PG))
    (hindR : IndepFun R (fun q ↦ (U q, V q)) (P.prod PG))
    (hindUV : IndepFun U V (P.prod PG))
    (hU0 : ∫ q, U q ∂(P.prod PG) = 0) (hV0 : ∫ q, V q ∂(P.prod PG) = 0)
    {σsq : ℝ} (hσsq_le : σsq ≤ (n : ℝ)⁻¹) (hσsq_nn : 0 ≤ σsq)
    (hU2 : ∫ q, U q ^ 2 ∂(P.prod PG) = σsq) (hV2 : ∫ q, V q ^ 2 ∂(P.prod PG) = σsq)
    (hV3 : ∫ q, V q ^ 3 ∂(P.prod PG) = 0) (hV4 : ∫ q, V q ^ 4 ∂(P.prod PG) = 3 * σsq ^ 2)
    (hrecon : ∀ q, Matrix.singleEntryUpdate (R q) i₀ μ₀ u
        (Real.cos θ * U q + Real.sin θ * V q) = trigInterpMatrix θ (X q.1) (G q.2))
    (hrev : ∀ q, R q = Matrix.singleEntryUpdate (trigInterpMatrix θ (X q.1) (G q.2)) i₀ μ₀ u
        (-(Real.cos θ * U q + Real.sin θ * V q)))
    (hU_mom : ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun q ↦ Real.sqrt (n : ℝ) * U q) k (P.prod PG) ∧
      ∫ q, |Real.sqrt (n : ℝ) * U q| ^ k ∂(P.prod PG) ≤ μ k)
    (hV_mom : ∀ k ≥ 1, 0 < μG k ∧
      MemLp (fun q ↦ Real.sqrt (n : ℝ) * V q) k (P.prod PG) ∧
      ∫ q, |Real.sqrt (n : ℝ) * V q| ^ k ∂(P.prod PG) ≤ μG k)
    {E₁ E₂ η C₀ Ψ τ CF : ℝ} (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ)
    (hΨC : 4 * Ψ ≤ C₀) (hτ : 0 < τ) (hτ1 : τ ≤ (8 * C₀)⁻¹) (hτ2 : 16 * C₀ ^ 2 * τ ≤ Ψ)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    {q : ℕ} {pBad B_cancel : ℝ} (hpBad_nn : 0 ≤ pBad) (hBc_nn : 0 ≤ B_cancel)
    (hm_norm :
      let γn : ℝ := (p : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      ‖mpStieltjesScaled 1 γn w₁‖ ≤ C₀ ∧ ‖mpStieltjesScaled 1 γn w₂‖ ≤ C₀ ∧
      ‖w₁ * mpCompanionScaled 1 γn w₁‖ ≤ C₀ ∧ ‖w₂ * mpCompanionScaled 1 γn w₂‖ ≤ C₀)
    (hm_im :
      let γn : ℝ := (p : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      |(mpStieltjesScaled 1 γn w₁).im| ≤ Ψ ∧ |(mpStieltjesScaled 1 γn w₂).im| ≤ Ψ ∧
      |(w₁ * mpCompanionScaled 1 γn w₁).im| ≤ Ψ ∧ |(w₂ * mpCompanionScaled 1 γn w₂).im| ≤ Ψ)
    (hpBad :
      let γn : ℝ := (p : ℝ) / n
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      (P.prod PG).real {ω | ¬Matrix.ResolventLocalGood (trigInterpMatrix θ (X ω.1) (G ω.2))
        w₁ w₂ (mpStieltjesScaled 1 γn w₁) (mpStieltjesScaled 1 γn w₂)
        (w₁ * mpCompanionScaled 1 γn w₁) (w₂ * mpCompanionScaled 1 γn w₂) Ψ} ≤ pBad)
    (hA_aem : AEMeasurable (fun ω : Ω × ΩG ↦ trigInterpMatrix θ (X ω.1) (G ω.2)) (P.prod PG))
    (hcancel :
      let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun M ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η
      let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
      let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
      (‖∫ ω, ((deriv bbpECutoff (Y (trigInterpMatrix θ (X ω.1) (G ω.2))) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (trigInterpMatrix θ (X ω.1) (G ω.2)) w₁
            (Sum.inr μ₀) (Sum.inl i₀) ∂(P.prod PG)‖ ≤ B_cancel ∧
       ‖∫ ω, ((deriv bbpECutoff (Y (trigInterpMatrix θ (X ω.1) (G ω.2))) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (trigInterpMatrix θ (X ω.1) (G ω.2)) w₁
            (Sum.inl i₀) (Sum.inr μ₀) ∂(P.prod PG)‖ ≤ B_cancel) ∧
      (‖∫ ω, ((deriv bbpECutoff (Y (trigInterpMatrix θ (X ω.1) (G ω.2))) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (trigInterpMatrix θ (X ω.1) (G ω.2)) w₂
            (Sum.inr μ₀) (Sum.inl i₀) ∂(P.prod PG)‖ ≤ B_cancel ∧
       ‖∫ ω, ((deriv bbpECutoff (Y (trigInterpMatrix θ (X ω.1) (G ω.2))) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (trigInterpMatrix θ (X ω.1) (G ω.2)) w₂
            (Sum.inl i₀) (Sum.inr μ₀) ∂(P.prod PG)‖ ≤ B_cancel)) :
    let Pprod := P.prod PG
    let A : Ω × ΩG → Matrix (Fin p) (Fin n) ℂ := fun ω ↦ trigInterpMatrix θ (X ω.1) (G ω.2)
    let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun M ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η
    let W : Ω × ΩG → ℝ := fun ω ↦ -Real.sin θ * U ω + Real.cos θ * V ω
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
    let μt : ℕ → ℝ := trigInterpMomentBound μ μG
    let Mloc5 : ℝ := 32 * (10 : ℝ) ^ 6 * CF * C₀ ^ 5
    let Mglob5 : ℝ := (10 : ℝ) ^ 6 * CF * M ^ 5
    let κ3B : ℝ := μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)
    let κ4B : ℝ := (μ 4 + 3) * (n : ℝ) ^ (-(2 : ℝ))
    let pBadR : ℝ := pBad + μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2) / τ ^ (5 + q)
    |∫ ω, W ω * (deriv bbpECutoff (Y (A ω)) *
        iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (A ω) i₀ μ₀ u t)) 0) ∂Pprod| ≤
      κ3B * (1760 * CF * C₀ ^ 2 * Ψ ^ 2 + pBad * (110 * CF * M ^ 4 + 8 * CF * C₀ ^ 2 * M) +
        8 * C₀ ^ 2 * B_cancel) +
      κ4B * (32000 * CF * C₀ ^ 3 * Ψ + pBad * (2000 * CF * M ^ 4)) +
      (Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        Mglob5 / τ ^ q * (μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2)) +
        κ3B * (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2)) +
          Mglob5 / τ ^ q * (μt (2 + q) * (n : ℝ) ^ (-((2 + q : ℕ) : ℝ) / 2))) +
        κ4B * (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
          Mglob5 / τ ^ q * (μt (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2)))) +
      pBadR * (Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        κ3B * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
        κ4B * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))) := by
  intro Pprod A Y W w₁ w₂ M μt Mloc5 Mglob5 κ3B κ4B pBadR
  set γn : ℝ := (p : ℝ) / n
  set m₁ := mpStieltjesScaled 1 γn w₁
  set m₂ := mpStieltjesScaled 1 γn w₂
  set m₁c := w₁ * mpCompanionScaled 1 γn w₁
  set m₂c := w₂ * mpCompanionScaled 1 γn w₂
  set Z : Ω × ΩG → ℝ := fun ω ↦ Real.cos θ * U ω + Real.sin θ * V ω
  set g : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r t ↦
    bbpECutoff (Y (Matrix.singleEntryUpdate r i₀ μ₀ u t))
  set F : Matrix (Fin p) (Fin n) ℂ → ℝ → ℝ := fun r t ↦ deriv (g r) t
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM1 : 1 ≤ M := le_max_left _ _
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  have hM_le : ∀ (B : Matrix (Fin p) (Fin n) ℂ) (x y : Fin p ⊕ Fin n),
      ‖Matrix.linearizedResolvent B w₁ x y‖ ≤ M ∧ ‖Matrix.linearizedResolvent B w₂ x y‖ ≤ M :=
    fun B x y ↦ norm_linearizedResolvent_le_edgeM hη B x y
  obtain ⟨hF_m, hF2_m, hF3_m, hF_cd, hB0, hB2, hB3⟩ :=
    regularity_edgeCutoff_deriv_coord i₀ μ₀ hu hu' (E₁ := E₁) (E₂ := E₂) hη hCF hF
  obtain ⟨hintU, hintV, hintZ, hU_bd, hZ_bd, hWZ_bd⟩ :=
    moment_bounds_trig_coord hn hU_aem hV_aem hU_mom hV_mom θ q
  have hiter_F : ∀ (k : ℕ) (r : Matrix (Fin p) (Fin n) ℂ) (t : ℝ),
      iteratedDeriv k (F r) t = iteratedDeriv (k + 1) (g r) t := fun k r t ↦
    (congrFun (iteratedDeriv_succ' (f := g r) (n := k)) t).symm
  set GoodR : Set (Matrix (Fin p) (Fin n) ℂ) :=
    {r | Matrix.ResolventLocalGood r w₁ w₂ m₁ m₂ m₁c m₂c (2 * Ψ)}
  have hGoodR : MeasurableSet GoodR :=
    Matrix.measurableSet_resolventLocalGood hw₁.ne' hw₂.ne' m₁ m₂ m₁c m₂c (2 * Ψ)
  set GoodΩ : Set (Ω × ΩG) := {ω | Matrix.ResolventLocalGood (A ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ}
  have hloc5 : ∀ r ∈ GoodR, ∀ t, |t| ≤ τ → |iteratedDeriv 4 (F r) t| ≤ Mloc5 := fun r hr t ht ↦ by
    rw [hiter_F 4 r t]
    have hstep := Matrix.resolventLocalGood_singleEntryUpdate i₀ μ₀ hu hw₁.ne' hw₂.ne'
      (by linarith) (by linarith) (ht.trans hτ1) hm_norm hr
    have h16 : 2 * Ψ + 16 * C₀ ^ 2 * |t| ≤ 3 * Ψ := by
      have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ 16 * C₀ ^ 2 by positivity)
      linarith only [hm, hτ2]
    have hG3 : Matrix.ResolventLocalGood (Matrix.singleEntryUpdate r i₀ μ₀ u t)
        w₁ w₂ m₁ m₂ m₁c m₂c (3 * Ψ) := by
      rw [Matrix.resolventLocalGood_def] at hstep ⊢
      exact ⟨fun i ↦ ⟨(hstep.1 i).1.trans h16, (hstep.1 i).2.trans h16⟩,
        fun μ ↦ ⟨(hstep.2.1 μ).1.trans h16, (hstep.2.1 μ).2.trans h16⟩,
        fun x y hxy ↦ ⟨(hstep.2.2 x y hxy).1.trans h16, (hstep.2.2 x y hxy).2.trans h16⟩⟩
    have hall := Matrix.norm_linearizedResolvent_le_of_resolventLocalGood hG3 hm_norm (by linarith)
    have h5 := abs_iteratedDeriv_five_edgeCutoff_comp_le r i₀ μ₀ hu hη
      (by linarith : 1 ≤ 2 * C₀) (by linarith) hF t
      (norm_resolventBlock2x2_le fun x y ↦ (hall x y).1)
      (norm_resolventBlock2x2_le fun x y ↦ (hall x y).2)
    refine h5.trans (le_of_eq ?_)
    dsimp only [Mloc5]; ring
  have hglob5 : ∀ r t, |iteratedDeriv 4 (F r) t| ≤ Mglob5 := fun r t ↦ by
    rw [hiter_F 4 r t]
    exact abs_iteratedDeriv_five_edgeCutoff_comp_le r i₀ μ₀ hu hη hM1 (by linarith) hF t
      (norm_resolventBlock2x2_le fun x y ↦ (hM_le _ x y).1)
      (norm_resolventBlock2x2_le fun x y ↦ (hM_le _ x y).2)
  have hcum := abs_integral_indep_trig_mul_sub_cumulant_twoScale_le hR_aem hU_aem hV_aem
    hindR hindUV hU0 hV0 hU2 hV2 hV3 hV4 (Real.cos θ) (Real.sin θ)
    hF_m hF2_m hF3_m hF_cd hB0 hB2 hB3 hGoodR hτ (by positivity) (by positivity)
    hloc5 hglob5 hintU hintV
  have hF_eval : ∀ ω, F (R ω) (Z ω) =
      deriv bbpECutoff (Y (A ω)) *
        iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (A ω) i₀ μ₀ u t)) 0 := fun ω ↦ by
    have h1 := iteratedDeriv_comp_one bbp_cd_eCut
      (Matrix.contDiff_resolventEdgeIntegral (E₁ := E₁) (E₂ := E₂) (R ω) i₀ μ₀ u hη 1) (Z ω)
    have hshift : (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (A ω) i₀ μ₀ u t)) =
        fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (R ω) i₀ μ₀ u (Z ω + t)) := funext fun t ↦ by
      dsimp only [A, Z]
      rw [← hrecon ω, Matrix.singleEntryUpdate_add]
    have hhd := Matrix.hasDerivAt_resolventEdgeIntegral (E₁ := E₁) (E₂ := E₂)
      (R ω) i₀ μ₀ u hη (Z ω)
    have hshift0 : HasDerivAt (fun t : ℝ ↦ Z ω + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (Z ω)
    have hhd' := hhd
    conv at hhd' => arg 3; rw [← add_zero (Z ω)]
    have hhd0 := hhd'.comp (0 : ℝ) hshift0
    simp only [Function.comp_def, mul_one] at hhd0
    have hg_eq : g (R ω) = bbpECutoff ∘ fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate (R ω) i₀ μ₀ u t) E₁ E₂ η := rfl
    dsimp only [F]
    rw [← iteratedDeriv_one, hg_eq, h1, hrecon ω, iteratedDeriv_one, iteratedDeriv_one,
      hshift, iteratedDeriv_one]
    dsimp only [A, Y]
    rw [hhd0.deriv, hhd.deriv]
  have hBadR : Pprod.real (R ⁻¹' GoodRᶜ) ≤ pBadR := by
    have hinc : R ⁻¹' GoodRᶜ ⊆ GoodΩᶜ ∪ {ω | τ < |Z ω|} := by
      intro ω hω
      by_cases hG : ω ∈ GoodΩ
      · right
        by_contra hle
        have hle' : |Z ω| ≤ τ := not_lt.mp hle
        have hstep := Matrix.resolventLocalGood_singleEntryUpdate i₀ μ₀ hu hw₁.ne' hw₂.ne'
          (by linarith) (by linarith) (by rw [abs_neg]; exact hle'.trans hτ1) hm_norm hG
        have h16 : Ψ + 16 * C₀ ^ 2 * |-Z ω| ≤ 2 * Ψ := by
          rw [abs_neg]
          have hm := mul_le_mul_of_nonneg_left hle' (show 0 ≤ 16 * C₀ ^ 2 by positivity)
          linarith only [hm, hτ2]
        have hgood : Matrix.ResolventLocalGood (R ω) w₁ w₂ m₁ m₂ m₁c m₂c (2 * Ψ) := by
          rw [hrev ω, Matrix.resolventLocalGood_def]
          rw [Matrix.resolventLocalGood_def] at hstep
          exact ⟨fun i ↦ ⟨(hstep.1 i).1.trans h16, (hstep.1 i).2.trans h16⟩,
            fun μ ↦ ⟨(hstep.2.1 μ).1.trans h16, (hstep.2.1 μ).2.trans h16⟩,
            fun x y hxy ↦ ⟨(hstep.2.2 x y hxy).1.trans h16, (hstep.2.2 x y hxy).2.trans h16⟩⟩
        exact hω hgood
      · exact Or.inl hG
    have hmarkov : Pprod.real {ω | τ < |Z ω|} ≤
        μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2) / τ ^ (5 + q) := by
      have hτp : 0 < τ ^ (5 + q) := pow_pos hτ _
      rw [le_div_iff₀ hτp]
      have hsub : {ω | τ < |Z ω|} ⊆ {ω | τ ^ (5 + q) ≤ |Z ω| ^ (5 + q)} := fun ω hω ↦
        pow_le_pow_left₀ hτ.le (le_of_lt hω) (5 + q)
      have hm := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ pow_nonneg (abs_nonneg (Z ω)) (5 + q)) hintZ (τ ^ (5 + q))
      have h1 : Pprod.real {ω | τ < |Z ω|} * τ ^ (5 + q) ≤ ∫ ω, |Z ω| ^ (5 + q) ∂Pprod :=
        (mul_le_mul_of_nonneg_right (measureReal_mono hsub) hτp.le).trans
          (by rw [mul_comm]; exact hm)
      exact h1.trans (hZ_bd (5 + q) (by omega))
    exact ((measureReal_mono hinc).trans (measureReal_union_le _ _)).trans
      (add_le_add hpBad hmarkov)
  have hκ3_le : |Real.sin θ * Real.cos θ ^ 2 / 2 * thirdCumulant U Pprod| ≤ κ3B := by
    have hsc : |Real.sin θ * Real.cos θ ^ 2 / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_pow]
      have h1 : |Real.sin θ| * |Real.cos θ| ^ 2 ≤ 1 := by
        have hc2 : |Real.cos θ| ^ 2 ≤ 1 := by
          have h := Real.abs_cos_le_one θ; nlinarith [abs_nonneg (Real.cos θ)]
        have hs1 := Real.abs_sin_le_one θ
        nlinarith [abs_nonneg (Real.sin θ), sq_nonneg (|Real.cos θ|)]
      linarith
    have hκ3 : |thirdCumulant U Pprod| ≤ κ3B := by
      rw [thirdCumulant_of_integral_eq_zero hU0]
      have h1 : |∫ ω, U ω ^ 3 ∂Pprod| ≤ ∫ ω, |U ω| ^ 3 ∂Pprod := by
        have h := norm_integral_le_integral_norm (μ := Pprod) (fun ω ↦ U ω ^ 3)
        simp only [Real.norm_eq_abs, abs_pow] at h
        exact h
      exact h1.trans (by simpa only [Nat.cast_ofNat] using hU_bd 3 (by omega))
    rw [abs_mul]
    exact (mul_le_mul hsc hκ3 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hκ4_le : |Real.sin θ * Real.cos θ ^ 3 / 6 * fourthCumulant U Pprod| ≤ κ4B := by
    have hsc : |Real.sin θ * Real.cos θ ^ 3 / 6| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_mul, abs_pow]
      have hc3 : |Real.cos θ| ^ 3 ≤ 1 :=
        (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
      have h1 : |Real.sin θ| * |Real.cos θ| ^ 3 ≤ 1 :=
        (mul_le_mul (Real.abs_sin_le_one θ) hc3 (by positivity) zero_le_one).trans (by norm_num)
      linarith
    have hκ4 : |fourthCumulant U Pprod| ≤ κ4B := by
      rw [fourthCumulant_of_integral_eq_zero hU0, hU2]
      have h1 : |∫ ω, U ω ^ 4 ∂Pprod| ≤ μ 4 * (n : ℝ) ^ (-(2 : ℝ)) := by
        have ha : |∫ ω, U ω ^ 4 ∂Pprod| ≤ ∫ ω, |U ω| ^ 4 ∂Pprod := by
          have h := norm_integral_le_integral_norm (μ := Pprod) (fun ω ↦ U ω ^ 4)
          simp only [Real.norm_eq_abs, abs_pow] at h
          exact h
        have hb := hU_bd 4 (by omega)
        have hexp : -((4 : ℕ) : ℝ) / 2 = -(2 : ℝ) := by norm_num
        rw [hexp] at hb
        exact ha.trans hb
      have h2 : 3 * σsq ^ 2 ≤ 3 * (n : ℝ) ^ (-(2 : ℝ)) := by
        have hsq : σsq ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hσsq_nn hσsq_le 2
        have hr : ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hn0.le, Real.rpow_two, inv_pow]
        linarith only [hsq, hr]
      have h3 : |3 * σsq ^ 2| = 3 * σsq ^ 2 := abs_of_nonneg (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [h3]
      dsimp only [κ4B]; linarith only [h1, h2]
    rw [abs_mul]
    exact (mul_le_mul hsc hκ4 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hI2_le := abs_integral_deriv2_coord_le i₀ μ₀ hu hu' hη hC₀ hΨ hΨC hCF hF hpBad_nn hBc_nn
    hm_norm hm_im hA_aem hR_aem ((hU_aem.const_mul _).add (hV_aem.const_mul _))
    hrecon hpBad hF2_m hB2 hcancel
  have hI3_le := abs_integral_deriv3_coord_le i₀ μ₀ hu hu' hη hC₀ hΨ hΨC hCF hF
    hm_norm hm_im hA_aem hrecon hpBad hB3
  have hmain_eq : ∫ ω, W ω * (deriv bbpECutoff (Y (A ω)) *
      iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate (A ω) i₀ μ₀ u t)) 0) ∂Pprod =
      ∫ ω, W ω * F (R ω) (Z ω) ∂Pprod := by
    congr 1; funext ω; rw [hF_eval ω]
  rw [hmain_eq]
  have htri : |∫ ω, W ω * F (R ω) (Z ω) ∂Pprod| ≤
      |Real.sin θ * Real.cos θ ^ 2 / 2 * thirdCumulant U Pprod| *
        |∫ ω, iteratedDeriv 2 (F (R ω)) (Z ω) ∂Pprod| +
      |Real.sin θ * Real.cos θ ^ 3 / 6 * fourthCumulant U Pprod| *
        |∫ ω, iteratedDeriv 3 (F (R ω)) (Z ω) ∂Pprod| +
      |∫ ω, W ω * F (R ω) (Z ω) ∂Pprod +
        (Real.sin θ * Real.cos θ ^ 2 / 2) * thirdCumulant U Pprod *
          ∫ ω, iteratedDeriv 2 (F (R ω)) (Z ω) ∂Pprod +
        (Real.sin θ * Real.cos θ ^ 3 / 6) * fourthCumulant U Pprod *
          ∫ ω, iteratedDeriv 3 (F (R ω)) (Z ω) ∂Pprod| := by
    set a := ∫ ω, W ω * F (R ω) (Z ω) ∂Pprod
    set b1 := Real.sin θ * Real.cos θ ^ 2 / 2 * thirdCumulant U Pprod
    set b2 := ∫ ω, iteratedDeriv 2 (F (R ω)) (Z ω) ∂Pprod
    set c1 := Real.sin θ * Real.cos θ ^ 3 / 6 * fourthCumulant U Pprod
    set c2 := ∫ ω, iteratedDeriv 3 (F (R ω)) (Z ω) ∂Pprod
    have h1 : a = (a + b1 * b2 + c1 * c2) - b1 * b2 - c1 * c2 := by ring
    have h2 : |a| ≤ |a + b1 * b2 + c1 * c2| + |b1 * b2| + |c1 * c2| := by
      conv_lhs => rw [h1]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul b1 b2, abs_mul c1 c2] at h2
    linarith only [h2]
  have hterm3 := mul_le_mul hκ3_le hI2_le (abs_nonneg _) (by
    have := (hU_mom 3 (by omega)).1; positivity)
  have hterm4 := mul_le_mul hκ4_le hI3_le (abs_nonneg _) (by
    have := (hU_mom 4 (by omega)).1; positivity)
  have hWZ4 : ∫ ω, |W ω| * |Z ω| ^ 4 ∂Pprod ≤ μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2) := by
    have h := hWZ_bd 4 (by omega)
    simpa only [show (4 : ℕ) + 1 = 5 from rfl, Nat.cast_ofNat] using h
  have hWZ4q : ∫ ω, |W ω| * |Z ω| ^ (4 + q) ∂Pprod ≤
      μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2) := by
    have h := hWZ_bd (4 + q) (by omega)
    rwa [show 4 + q + 1 = 5 + q by omega] at h
  have hZ2 : ∫ ω, |Z ω| ^ 2 ∂Pprod ≤ μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2) := by
    simpa only [Nat.cast_ofNat] using hZ_bd 2 (by omega)
  have hZ2q := hZ_bd (2 + q) (by omega)
  have hZ1 : ∫ ω, |Z ω| ∂Pprod ≤ μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    simpa only [pow_one, Nat.cast_one] using hZ_bd 1 le_rfl
  have hZ1q := hZ_bd (1 + q) (by omega)
  have hμt_nn : ∀ k ≥ 1, 0 ≤ μt k := fun k hk ↦ by
    have h1 := (hU_mom k hk).1; have h2 := (hV_mom k hk).1
    dsimp only [μt]; rw [trigInterpMomentBound_def]; positivity
  have hκ3B_nn : 0 ≤ κ3B := by have := (hU_mom 3 (by omega)).1; positivity
  have hκ4B_nn : 0 ≤ κ4B := by have := (hU_mom 4 (by omega)).1; positivity
  have hMloc5_nn : 0 ≤ Mloc5 := by positivity
  have hMglob5_nn : 0 ≤ Mglob5 := by positivity
  have htA : Mloc5 / 24 * ∫ ω, |W ω| * |Z ω| ^ 4 ∂Pprod ≤
      Mloc5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hWZ4 (show 0 ≤ Mloc5 / 24 by positivity)
    have h2 : Mloc5 / 24 ≤ Mloc5 := by linarith only [hMloc5_nn]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by
      have := hμt_nn 5 (by omega); positivity))
  have htB : Mglob5 / (24 * τ ^ q) * ∫ ω, |W ω| * |Z ω| ^ (4 + q) ∂Pprod ≤
      Mglob5 / τ ^ q * (μt (5 + q) * (n : ℝ) ^ (-((5 + q : ℕ) : ℝ) / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hWZ4q (show 0 ≤ Mglob5 / (24 * τ ^ q) by positivity)
    have h2 : Mglob5 / (24 * τ ^ q) ≤ Mglob5 / τ ^ q := by
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (Mglob5) (24 : ℝ)⁻¹, mul_assoc,
        ← div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by
      have := hμt_nn (5 + q) (by omega); positivity))
  have htC : |Real.sin θ * Real.cos θ ^ 2 / 2 * thirdCumulant U Pprod| *
      (Mloc5 / 2 * ∫ ω, |Z ω| ^ 2 ∂Pprod +
        Mglob5 / (2 * τ ^ q) * ∫ ω, |Z ω| ^ (2 + q) ∂Pprod) ≤
      κ3B * (Mloc5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2)) +
        Mglob5 / τ ^ q * (μt (2 + q) * (n : ℝ) ^ (-((2 + q : ℕ) : ℝ) / 2))) := by
    refine mul_le_mul hκ3_le (add_le_add ?_ ?_) (by
      have h1 : 0 ≤ ∫ ω, |Z ω| ^ 2 ∂Pprod := integral_nonneg fun _ ↦ by positivity
      have h2 : 0 ≤ ∫ ω, |Z ω| ^ (2 + q) ∂Pprod := integral_nonneg fun _ ↦ by positivity
      positivity) hκ3B_nn
    · have h1 := mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ Mloc5 / 2 by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hMloc5_nn])
        (by have := hμt_nn 2 (by omega); positivity))
    · have h1 := mul_le_mul_of_nonneg_left hZ2q (show 0 ≤ Mglob5 / (2 * τ ^ q) by positivity)
      have h2 : Mglob5 / (2 * τ ^ q) ≤ Mglob5 / τ ^ q := by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm Mglob5 (2 : ℝ)⁻¹, mul_assoc,
          ← div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right h2
        (by have := hμt_nn (2 + q) (by omega); positivity))
  have htD : |Real.sin θ * Real.cos θ ^ 3 / 6 * fourthCumulant U Pprod| *
      (Mloc5 * ∫ ω, |Z ω| ∂Pprod + Mglob5 / τ ^ q * ∫ ω, |Z ω| ^ (1 + q) ∂Pprod) ≤
      κ4B * (Mloc5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
        Mglob5 / τ ^ q * (μt (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2))) := by
    refine mul_le_mul hκ4_le (add_le_add
      (mul_le_mul_of_nonneg_left hZ1 hMloc5_nn)
      (mul_le_mul_of_nonneg_left hZ1q (by positivity))) (by
        have h1 : 0 ≤ ∫ ω, |Z ω| ∂Pprod := integral_nonneg fun _ ↦ abs_nonneg _
        have h2 : 0 ≤ ∫ ω, |Z ω| ^ (1 + q) ∂Pprod := integral_nonneg fun _ ↦ by positivity
        positivity) hκ4B_nn
  have htE : Pprod.real (R ⁻¹' GoodRᶜ) *
      (Mglob5 / 24 * ∫ ω, |W ω| * |Z ω| ^ 4 ∂Pprod +
        |Real.sin θ * Real.cos θ ^ 2 / 2 * thirdCumulant U Pprod| *
          (Mglob5 / 2 * ∫ ω, |Z ω| ^ 2 ∂Pprod) +
        |Real.sin θ * Real.cos θ ^ 3 / 6 * fourthCumulant U Pprod| *
          (Mglob5 * ∫ ω, |Z ω| ∂Pprod)) ≤
      pBadR * (Mglob5 * (μt 5 * (n : ℝ) ^ (-(5 : ℝ) / 2)) +
        κ3B * (Mglob5 * (μt 2 * (n : ℝ) ^ (-(2 : ℝ) / 2))) +
        κ4B * (Mglob5 * (μt 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))) := by
    have hpBadR_nn : 0 ≤ pBadR := by have := hμt_nn (5 + q) (by omega); positivity
    have hinner_nn : 0 ≤ Mglob5 / 24 * ∫ ω, |W ω| * |Z ω| ^ 4 ∂Pprod +
        |Real.sin θ * Real.cos θ ^ 2 / 2 * thirdCumulant U Pprod| *
          (Mglob5 / 2 * ∫ ω, |Z ω| ^ 2 ∂Pprod) +
        |Real.sin θ * Real.cos θ ^ 3 / 6 * fourthCumulant U Pprod| *
          (Mglob5 * ∫ ω, |Z ω| ∂Pprod) := by
      have h1 : 0 ≤ ∫ ω, |W ω| * |Z ω| ^ 4 ∂Pprod := integral_nonneg fun _ ↦ by positivity
      have h2 : 0 ≤ ∫ ω, |Z ω| ^ 2 ∂Pprod := integral_nonneg fun _ ↦ by positivity
      have h3 : 0 ≤ ∫ ω, |Z ω| ∂Pprod := integral_nonneg fun _ ↦ abs_nonneg _
      positivity
    refine mul_le_mul hBadR (add_le_add (add_le_add ?_ ?_) ?_) hinner_nn hpBadR_nn
    · have h1 := mul_le_mul_of_nonneg_left hWZ4 (show 0 ≤ Mglob5 / 24 by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hMglob5_nn])
        (by have := hμt_nn 5 (by omega); positivity))
    · refine mul_le_mul hκ3_le ?_ (by
        have : 0 ≤ ∫ ω, |Z ω| ^ 2 ∂Pprod := integral_nonneg fun _ ↦ by positivity
        positivity) hκ3B_nn
      have h1 := mul_le_mul_of_nonneg_left hZ2 (show 0 ≤ Mglob5 / 2 by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hMglob5_nn])
        (by have := hμt_nn 2 (by omega); positivity))
    · exact mul_le_mul hκ4_le (mul_le_mul_of_nonneg_left hZ1 hMglob5_nn)
        (by have : 0 ≤ ∫ ω, |Z ω| ∂Pprod := integral_nonneg fun _ ↦ abs_nonneg _; positivity)
        hκ4B_nn
  have hcum_le := hcum.trans (add_le_add (add_le_add (add_le_add (add_le_add htA htB) htC) htD) htE)
  rw [add_assoc]
  exact htri.trans (add_le_add (add_le_add hterm3 hterm4) hcum_le)


end FiniteNComparison

end ProbabilityTheory
