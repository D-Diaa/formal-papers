module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeFubiniStein

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# First-Order Stein Cancellation for Off-Diagonal Resolvent Expectations

This module proves the first-order Stein cancellation theorem
`ProbabilityTheory.norm_integral_deriv_edgeCutoff_mul_resolvent_offdiag_le`, showing that for any
independent-entry real (`β = 1`) or complex (`β = 2`) sample covariance data matrix `X` satisfying
the simultaneous local law `Matrix.ResolventLocalGood` at `w₁ = E₁ + iη`, `w₂ = E₂ + iη` outside an
event of probability `≤ pBad`, both
`‖E[F'(Y) G(w)_{μ₀ i₀}]‖` and `‖E[F'(Y) G(w)_{i₀ μ₀}]‖`
are bounded by `O(Ψ² + n^{-1/2} Ψ + n^{-1} + Mglob³ (n^{-q/2}/τ^q + pBad))`.

This is the key cancellation that controls the third-order (`k = 3`) cumulant term in the
trigonometric Green-function comparison at the Marchenko--Pastur upper edge.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

section FirstOrderSteinBound

private lemma abs_im_le_of_sub_norm_le {z m : ℂ} {Ψ₁ Ψ₂ : ℝ}
    (hzm : ‖z - m‖ ≤ Ψ₁) (hm : |m.im| ≤ Ψ₂) : |z.im| ≤ Ψ₁ + Ψ₂ := by
  have h1 : |z.im - m.im| ≤ Ψ₁ := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hzm
  have h2 := abs_add_le (z.im - m.im) m.im
  simp only [sub_add_cancel] at h2
  linarith

private lemma single_entry_moment_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n q : ℕ} (hn : 1 ≤ n) {Z : Ω → ℂ} {S : Ω → ℝ}
    (hS_aem : AEMeasurable S P) (hS_le : ∀ ω, |S ω| ≤ ‖Z ω‖) {μ : ℕ → ℝ}
    (hmom : ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω) k P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k ∂P ≤ μ k) :
    Integrable (fun ω ↦ |S ω| ^ (3 + q)) P ∧
    (∀ k : ℕ, 1 ≤ k →
      ∫ ω, |S ω| ^ k ∂P ≤ μ k * ((n : ℝ) ^ (-(k : ℝ) / 2))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hpw : ∀ (k : ℕ) (ω : Ω), |S ω| ^ k ≤
      (Real.sqrt (n : ℝ))⁻¹ ^ k * ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k := fun k ω ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqn.le, mul_pow, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ hsqn.ne', one_pow, one_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) (hS_le ω) k
  have hint_k : ∀ k ≥ 1, Integrable (fun ω ↦ |S ω| ^ k) P ∧
      ∫ ω, |S ω| ^ k ∂P ≤ μ k * ((n : ℝ) ^ (-(k : ℝ) / 2)) := fun k hk ↦ by
    obtain ⟨_, hmem, hbd⟩ := hmom k hk
    have hdom : Integrable (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ ^ k *
        ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k) P :=
      (hmem.integrable_norm_pow (Nat.cast_ne_zero.mpr (by omega))).const_mul _
    have hint : Integrable (fun ω ↦ |S ω| ^ k) P :=
      hdom.mono' (hS_aem.aestronglyMeasurable.norm.pow k) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
        exact hpw k ω)
    refine ⟨hint, ?_⟩
    have hpow_eq : (Real.sqrt (n : ℝ))⁻¹ ^ k = (n : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hn0.le]
      congr 1; ring
    calc ∫ ω, |S ω| ^ k ∂P
        ≤ ∫ ω, (Real.sqrt (n : ℝ))⁻¹ ^ k * ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k ∂P :=
          integral_mono hint hdom (hpw k)
      _ = (Real.sqrt (n : ℝ))⁻¹ ^ k * ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * Z ω‖ ^ k ∂P :=
          integral_const_mul _ _
      _ ≤ (Real.sqrt (n : ℝ))⁻¹ ^ k * μ k :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = μ k * ((n : ℝ) ^ (-(k : ℝ) / 2)) := by rw [hpow_eq, mul_comm]
  exact ⟨(hint_k (3 + q) (by omega)).1, fun k hk ↦ (hint_k k hk).2⟩

private lemma single_entry_stein_step
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} (hn : 1 ≤ n) {X : Ω → Matrix (Fin p) (Fin n) ℂ}
    (j₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1)
    {R : Ω → Matrix (Fin p) (Fin n) ℂ} {S : Ω → ℝ}
    (hR_aem : AEMeasurable R P) (hS_aem : AEMeasurable S P)
    (hind : IndepFun R S P) (hS0 : ∫ ω, S ω ∂P = 0)
    (hrecon : ∀ ω, Matrix.singleEntryUpdate (R ω) j₀ μ₀ u (S ω) = X ω)
    (hrev : ∀ ω, R ω = Matrix.singleEntryUpdate (X ω) j₀ μ₀ u (-S ω))
    {E₁ E₂ η C₀ Ψ τ CF Mloc : ℝ} (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ)
    (hΨC : 4 * Ψ ≤ C₀) (hτ : 0 < τ) (hτ1 : τ ≤ (8 * C₀)⁻¹) (hτ2 : 16 * C₀ ^ 2 * τ ≤ Ψ)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    {w : ℂ} (hw_eq : w = (E₁ : ℂ) + (η : ℂ) * I ∨ w = (E₂ : ℂ) + (η : ℂ) * I)
    {m₁ m₂ m₁c m₂c : ℂ}
    (hm_norm : ‖m₁‖ ≤ C₀ ∧ ‖m₂‖ ≤ C₀ ∧ ‖m₁c‖ ≤ C₀ ∧ ‖m₂c‖ ≤ C₀)
    (a b : Fin p ⊕ Fin n) (hMloc_nn : 0 ≤ Mloc)
    (hMloc_bd : ∀ (r : Matrix (Fin p) (Fin n) ℂ) (t : ℝ),
      Matrix.ResolventLocalGood (Matrix.singleEntryUpdate r j₀ μ₀ u t)
        ((E₁ : ℂ) + (η : ℂ) * I) ((E₂ : ℂ) + (η : ℂ) * I) m₁ m₂ m₁c m₂c (3 * Ψ) →
      |iteratedDeriv 2 (fun s ↦ deriv bbpECutoff
          (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r j₀ μ₀ u s) E₁ E₂ η) *
          (Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u s) w a b).re) t| ≤
          Mloc ∧
      |iteratedDeriv 2 (fun s ↦ deriv bbpECutoff
          (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r j₀ μ₀ u s) E₁ E₂ η) *
          (Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u s) w a b).im) t| ≤
          Mloc)
    {q : ℕ} {μ : ℕ → ℝ} (hS_le : ∀ ω, |S ω| ≤ ‖X ω j₀ μ₀‖)
    (hmom : ∀ k ≥ 1, 0 < μ k ∧
      MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * X ω j₀ μ₀) k P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * X ω j₀ μ₀‖ ^ k ∂P ≤ μ k)
    {pBad : ℝ}
    (hpBad : P.real {ω | ¬Matrix.ResolventLocalGood (X ω)
      ((E₁ : ℂ) + (η : ℂ) * I) ((E₂ : ℂ) + (η : ℂ) * I) m₁ m₂ m₁c m₂c Ψ} ≤ pBad) :
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
    let Mglob : ℝ := 1000 * CF * M ^ 3
    let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦ Matrix.resolventEdgeIntegral A E₁ E₂ η
    let Y' : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦
      iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
        (Matrix.singleEntryUpdate A j₀ μ₀ u t) E₁ E₂ η) 0
    let G' : Matrix (Fin p) (Fin n) ℂ → ℂ := fun A ↦
      -(u * Matrix.linearizedResolvent A w a (Sum.inl j₀) *
          Matrix.linearizedResolvent A w (Sum.inr μ₀) b +
        conj u * Matrix.linearizedResolvent A w a (Sum.inr μ₀) *
          Matrix.linearizedResolvent A w (Sum.inl j₀) b)
    ‖∫ ω, (S ω : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        Matrix.linearizedResolvent (X ω) w a b) ∂P -
      (secondCumulant S P : ℂ) * ∫ ω,
        (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y' (X ω) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (X ω) w a b +
        ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G' (X ω)) ∂P‖ ≤
      2 * ((Mloc / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
            Mglob / (2 * τ ^ q) * (μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2)) +
            secondCumulant S P *
              (Mloc * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
                Mglob / τ ^ q * (μ (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2)))) +
          (pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
            (Mglob / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
              secondCumulant S P * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))) := by
  intro w₁ w₂ M Mglob Y Y' G'
  have hw₁_im : w₁.im = η := by simp [w₁]
  have hw₂_im : w₂.im = η := by simp [w₂]
  have hw_im : w.im = η := by
    rcases hw_eq with rfl | rfl
    · exact hw₁_im
    · exact hw₂_im
  have hw_pos : 0 < w.im := by rw [hw_im]; exact hη
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_le : ∀ (A : Matrix (Fin p) (Fin n) ℂ) (x y : Fin p ⊕ Fin n),
      ‖Matrix.linearizedResolvent A w₁ x y‖ ≤ M ∧
      ‖Matrix.linearizedResolvent A w₂ x y‖ ≤ M ∧
      ‖Matrix.linearizedResolvent A w x y‖ ≤ M := fun A x y ↦ by
    have b1 : ‖Matrix.linearizedResolvent A w₁ x y‖ ≤ M := by
      have h := Matrix.norm_linearizedResolvent_apply_le (X := A) (w := w₁)
        (by rw [hw₁_im]; exact hη) x y
      rw [hw₁_im] at h
      exact h.trans ((div_le_div_of_nonneg_right
        (max_le_max le_rfl (le_max_left _ _)) hη.le).trans (le_max_right _ _))
    have b2 : ‖Matrix.linearizedResolvent A w₂ x y‖ ≤ M := by
      have h := Matrix.norm_linearizedResolvent_apply_le (X := A) (w := w₂)
        (by rw [hw₂_im]; exact hη) x y
      rw [hw₂_im] at h
      exact h.trans ((div_le_div_of_nonneg_right
        (max_le_max le_rfl (le_max_right _ _)) hη.le).trans (le_max_right _ _))
    refine ⟨b1, b2, ?_⟩
    rcases hw_eq with rfl | rfl
    · exact b1
    · exact b2
  let F : Matrix (Fin p) (Fin n) ℂ → ℝ → ℂ := fun r t ↦
    ((deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t)) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u t) w a b
  let F' : Matrix (Fin p) (Fin n) ℂ → ℝ → ℂ := fun r t ↦
    (((iteratedDeriv 2 bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t)) *
        Y' (Matrix.singleEntryUpdate r j₀ μ₀ u t) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u t) w a b +
    ((deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t)) : ℝ) : ℂ) *
      G' (Matrix.singleEntryUpdate r j₀ μ₀ u t))
  have hY'_eq : ∀ (r : Matrix (Fin p) (Fin n) ℂ) (t : ℝ),
      Y' (Matrix.singleEntryUpdate r j₀ μ₀ u t) =
        iteratedDeriv 1 (fun s ↦ Y (Matrix.singleEntryUpdate r j₀ μ₀ u s)) t := fun r t ↦ by
    dsimp only [Y', Y]
    rw [iteratedDeriv_one, iteratedDeriv_one]
    have hshift : (fun s ↦ Matrix.resolventEdgeIntegral
        (Matrix.singleEntryUpdate (Matrix.singleEntryUpdate r j₀ μ₀ u t) j₀ μ₀ u s) E₁ E₂ η) =
        fun s ↦ Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r j₀ μ₀ u (t + s))
          E₁ E₂ η := by
      ext s; rw [Matrix.singleEntryUpdate_add]
    rw [hshift]
    have hhd := Matrix.hasDerivAt_resolventEdgeIntegral (E₁ := E₁) (E₂ := E₂) r j₀ μ₀ u hη t
    have hshift0 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hhd' := hhd
    conv at hhd' => arg 3; rw [← add_zero t]
    have hhd0 := hhd'.comp (0 : ℝ) hshift0
    simp only [Function.comp_def, mul_one] at hhd0
    rw [hhd0.deriv, hhd.deriv]
  have hY'_cont : Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦ Y' A :=
    continuous_iteratedDeriv_one_resolventEdgeIntegral j₀ μ₀ u hη
  have hupd_cont := continuous_singleEntryUpdate_prod j₀ μ₀ u
  have hY_cont : Continuous Y := Matrix.continuous_resolventEdgeIntegral_matrix hη
  have hF1_cont : Continuous (deriv bbpECutoff) := continuous_deriv_edgeCutoff
  have hF2_cont : Continuous (iteratedDeriv 2 bbpECutoff) :=
    continuous_iteratedDeriv_two_edgeCutoff
  have hF_meas : Measurable (Function.uncurry F) := by
    have hc : Continuous (Function.uncurry F) :=
      (Complex.continuous_ofReal.comp (hF1_cont.comp (hY_cont.comp hupd_cont))).mul
        ((Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' a b).comp hupd_cont)
    exact hc.measurable
  have hG'_cont : Continuous G' :=
    (((continuous_const.mul (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' _ _)).mul
        (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' _ _)).add
      ((continuous_const.mul (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' _ _)).mul
        (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' _ _))).neg
  have hF'_meas : Measurable (Function.uncurry F') := by
    have hc : Continuous (Function.uncurry F') :=
      ((Complex.continuous_ofReal.comp
          ((hF2_cont.comp (hY_cont.comp hupd_cont)).mul (hY'_cont.comp hupd_cont))).mul
        ((Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' a b).comp hupd_cont)).add
      ((Complex.continuous_ofReal.comp (hF1_cont.comp (hY_cont.comp hupd_cont))).mul
        (hG'_cont.comp hupd_cont))
    exact hc.measurable
  have hcalc := fun r ↦
    PaperLib.ProbabilityTheory.deriv_and_iteratedDeriv_two_edgeCutoff_mul_resolvent
      r j₀ μ₀ u (bbp_cd_eCut (k := (3 : ℕ))) (E₁ := E₁) (E₂ := E₂) hη hw_pos a b
  have hF_re_im : ∀ r : Matrix (Fin p) (Fin n) ℂ,
      (fun t ↦ (F r t).re) = (fun t ↦
        deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t)) *
          (Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u t) w a b).re) ∧
      (fun t ↦ (F r t).im) = (fun t ↦
        deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t)) *
          (Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u t) w a b).im) :=
    fun r ↦ ⟨by ext t; simp [F], by ext t; simp [F]⟩
  have hF_cd : ∀ r, ContDiff ℝ 2 (fun t ↦ (F r t).re) ∧ ContDiff ℝ 2 (fun t ↦ (F r t).im) :=
    fun r ↦ by rw [(hF_re_im r).1, (hF_re_im r).2]; exact ⟨(hcalc r).1, (hcalc r).2.1⟩
  have hF_deriv : ∀ r t, deriv (fun s ↦ (F r s).re) t = (F' r t).re ∧
      deriv (fun s ↦ (F r s).im) t = (F' r t).im := fun r t ↦ by
    rw [(hF_re_im r).1, (hF_re_im r).2, (hcalc r).2.2.1 t, (hcalc r).2.2.2.1 t]
    exact ⟨by simp only [F', Y, G', Complex.add_re, Complex.re_ofReal_mul, hY'_eq],
      by simp only [F', Y, G', Complex.add_im, Complex.im_ofReal_mul, hY'_eq]⟩
  have hB₀ : ∀ r t, ‖F r t‖ ≤ CF * M := fun r t ↦ by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hf1 : |deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t))| ≤ CF := by
      rw [← iteratedDeriv_one]; exact hF 1 (by omega) _
    exact mul_le_mul hf1 (hM_le _ a b).2.2 (norm_nonneg _) (by linarith)
  have hB₁ : ∀ r t, ‖F' r t‖ ≤ 6 * CF * M ^ 2 := fun r t ↦ by
    dsimp only [F']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul]
    have hf1 : |deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t))| ≤ CF := by
      rw [← iteratedDeriv_one]; exact hF 1 (by omega) _
    have hf2 : |iteratedDeriv 2 bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t))| ≤ CF :=
      hF 2 (by omega) _
    have hy1 : |Y' (Matrix.singleEntryUpdate r j₀ μ₀ u t)| ≤ 4 * M := by
      rw [hY'_eq]
      exact (abs_iteratedDeriv_one_resolventEdgeIntegral_le r j₀ μ₀ hu hη (by linarith) t
        ⟨(hM_le _ _ _).1, (hM_le _ _ _).1⟩ ⟨(hM_le _ _ _).2.1, (hM_le _ _ _).2.1⟩).trans
        (by linarith)
    have hg' : ‖G' (Matrix.singleEntryUpdate r j₀ μ₀ u t)‖ ≤ 2 * M ^ 2 := by
      dsimp only [G']; rw [norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]
      set At := Matrix.singleEntryUpdate r j₀ μ₀ u t
      have m1 := mul_le_mul (hM_le At a (Sum.inl j₀)).2.2 (hM_le At (Sum.inr μ₀) b).2.2
        (norm_nonneg _) (by linarith)
      have m2 := mul_le_mul (hM_le At a (Sum.inr μ₀)).2.2 (hM_le At (Sum.inl j₀) b).2.2
        (norm_nonneg _) (by linarith)
      linarith [sq M]
    have t1 : |iteratedDeriv 2 bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t))| *
        |Y' (Matrix.singleEntryUpdate r j₀ μ₀ u t)| *
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j₀ μ₀ u t) w a b‖ ≤
        4 * CF * M ^ 2 := by
      have m1 := mul_le_mul hf2 hy1 (abs_nonneg _) (by linarith)
      have m2 := mul_le_mul m1 (hM_le (Matrix.singleEntryUpdate r j₀ μ₀ u t) a b).2.2
        (norm_nonneg _) (by positivity)
      linarith [show CF * (4 * M) * M = 4 * CF * M ^ 2 by ring]
    have t2 : |deriv bbpECutoff (Y (Matrix.singleEntryUpdate r j₀ μ₀ u t))| *
        ‖G' (Matrix.singleEntryUpdate r j₀ μ₀ u t)‖ ≤ 2 * CF * M ^ 2 := by
      have m := mul_le_mul hf1 hg' (norm_nonneg _) (by linarith)
      linarith [show CF * (2 * M ^ 2) = 2 * CF * M ^ 2 by ring]
    linarith
  let GoodR : Set (Matrix (Fin p) (Fin n) ℂ) :=
    {r | Matrix.ResolventLocalGood r w₁ w₂ m₁ m₂ m₁c m₂c (2 * Ψ)}
  have hGoodR : MeasurableSet GoodR :=
    Matrix.measurableSet_resolventLocalGood (by rw [hw₁_im]; exact hη.ne')
      (by rw [hw₂_im]; exact hη.ne') m₁ m₂ m₁c m₂c (2 * Ψ)
  have hloc : ∀ r ∈ GoodR, ∀ t, |t| ≤ τ →
      |iteratedDeriv 2 (fun s ↦ (F r s).re) t| ≤ Mloc ∧
      |iteratedDeriv 2 (fun s ↦ (F r s).im) t| ≤ Mloc := fun r hr t ht ↦ by
    rw [(hF_re_im r).1, (hF_re_im r).2]
    have hG3 : Matrix.ResolventLocalGood (Matrix.singleEntryUpdate r j₀ μ₀ u t)
        w₁ w₂ m₁ m₂ m₁c m₂c (3 * Ψ) := by
      have hstep := Matrix.resolventLocalGood_singleEntryUpdate
        j₀ μ₀ hu (by rw [hw₁_im]; exact hη.ne') (by rw [hw₂_im]; exact hη.ne')
        (by linarith) (by linarith) (ht.trans hτ1) hm_norm hr
      rw [Matrix.resolventLocalGood_def] at hstep ⊢
      have hle : 2 * Ψ + 16 * C₀ ^ 2 * |t| ≤ 3 * Ψ := by
        have h16 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 16 * C₀ ^ 2 by positivity)
        linarith
      exact ⟨fun i ↦ ⟨(hstep.1 i).1.trans hle, (hstep.1 i).2.trans hle⟩,
        fun μ ↦ ⟨(hstep.2.1 μ).1.trans hle, (hstep.2.1 μ).2.trans hle⟩,
        fun x y hxy ↦ ⟨(hstep.2.2 x y hxy).1.trans hle, (hstep.2.2 x y hxy).2.trans hle⟩⟩
    exact hMloc_bd r t hG3
  have hglob : ∀ r t, |iteratedDeriv 2 (fun s ↦ (F r s).re) t| ≤ Mglob ∧
      |iteratedDeriv 2 (fun s ↦ (F r s).im) t| ≤ Mglob := fun r t ↦ by
    rw [(hF_re_im r).1, (hF_re_im r).2]
    have hc := PaperLib.ProbabilityTheory.abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_coarse_le
      r j₀ μ₀ hu hη hw_pos (zero_le_one.trans hM1) (by linarith)
      (bbp_cd_eCut (k := (3 : ℕ))) (fun k _ hk x ↦ hF k (by omega) x) a b t
      (fun x y ↦ (hM_le _ x y).2.2)
      (norm_resolventBlock2x2_le fun x y ↦ (hM_le _ x y).1)
      (norm_resolventBlock2x2_le fun x y ↦ (hM_le _ x y).2.1)
    have h48 : 48 * CF * M ^ 3 ≤ Mglob := by
      have hnn : 0 ≤ CF * M ^ 3 :=
        mul_nonneg (by linarith) (pow_nonneg (zero_le_one.trans hM1) 3)
      dsimp only [Mglob]
      calc 48 * CF * M ^ 3 = 48 * (CF * M ^ 3) := by ring
        _ ≤ 1000 * (CF * M ^ 3) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = 1000 * CF * M ^ 3 := by ring
    exact ⟨hc.1.trans h48, hc.2.trans h48⟩
  have ⟨hint, hS_mom⟩ := single_entry_moment_bounds (q := q) hn hS_aem hS_le hmom
  have hmain := norm_integral_indep_mul_sub_firstOrder_complex_le hR_aem hS_aem hind hS0
    hF_meas hF'_meas hF_cd hF_deriv hB₀ hB₁ hGoodR hτ hMloc_nn (by positivity)
    hloc hglob hint
  have hF_rw : (fun ω ↦ (S ω : ℂ) * F (R ω) (S ω)) =
      fun ω ↦ (S ω : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        Matrix.linearizedResolvent (X ω) w a b) := by
    ext ω; dsimp only [F]; rw [hrecon ω]
  have hF'_rw : (fun ω ↦ F' (R ω) (S ω)) =
      fun ω ↦ (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y' (X ω) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (X ω) w a b +
        ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G' (X ω)) := by
    ext ω; dsimp only [F']; rw [hrecon ω]
  rw [hF_rw, hF'_rw] at hmain
  have hBadR : P.real (R ⁻¹' GoodRᶜ) ≤
      pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q) := by
    have hinc : R ⁻¹' GoodRᶜ ⊆
        {ω | ¬Matrix.ResolventLocalGood (X ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ} ∪ {ω | τ < |S ω|} := by
      intro ω hω
      by_cases hG : Matrix.ResolventLocalGood (X ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ
      · right
        by_contra hle
        have hle : |S ω| ≤ τ := not_lt.mp hle
        have hstep := Matrix.resolventLocalGood_singleEntryUpdate
          j₀ μ₀ hu (by rw [hw₁_im]; exact hη.ne') (by rw [hw₂_im]; exact hη.ne')
          (by linarith) (by linarith) (by rw [abs_neg]; exact hle.trans hτ1) hm_norm hG
        rw [Matrix.resolventLocalGood_def] at hstep
        have hle' : Ψ + 16 * C₀ ^ 2 * |-S ω| ≤ 2 * Ψ := by
          rw [abs_neg]
          have h16 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 16 * C₀ ^ 2 by positivity)
          linarith
        have hgood : Matrix.ResolventLocalGood (R ω) w₁ w₂ m₁ m₂ m₁c m₂c (2 * Ψ) := by
          rw [hrev ω, Matrix.resolventLocalGood_def]
          exact ⟨fun i ↦ ⟨(hstep.1 i).1.trans hle', (hstep.1 i).2.trans hle'⟩,
            fun μ ↦ ⟨(hstep.2.1 μ).1.trans hle', (hstep.2.1 μ).2.trans hle'⟩,
            fun x y hxy ↦ ⟨(hstep.2.2 x y hxy).1.trans hle', (hstep.2.2 x y hxy).2.trans hle'⟩⟩
        exact hω hgood
      · exact Or.inl hG
    have hmarkov : P.real {ω | τ < |S ω|} ≤
        μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q) := by
      have hτp : 0 < τ ^ (3 + q) := pow_pos hτ _
      rw [le_div_iff₀ hτp]
      have hsub : {ω | τ < |S ω|} ⊆ {ω | τ ^ (3 + q) ≤ |S ω| ^ (3 + q)} := fun ω hω ↦
        pow_le_pow_left₀ hτ.le (le_of_lt hω) (3 + q)
      have h1 : P.real {ω | τ < |S ω|} * τ ^ (3 + q) ≤ ∫ ω, |S ω| ^ (3 + q) ∂P := by
        have hm := mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun ω ↦ pow_nonneg (abs_nonneg (S ω)) (3 + q)) hint (τ ^ (3 + q))
        have hle1 : P.real {ω | τ < |S ω|} ≤ P.real {ω | τ ^ (3 + q) ≤ |S ω| ^ (3 + q)} :=
          measureReal_mono hsub
        calc P.real {ω | τ < |S ω|} * τ ^ (3 + q)
            ≤ P.real {ω | τ ^ (3 + q) ≤ |S ω| ^ (3 + q)} * τ ^ (3 + q) :=
              mul_le_mul_of_nonneg_right hle1 hτp.le
          _ = τ ^ (3 + q) * P.real {ω | τ ^ (3 + q) ≤ |S ω| ^ (3 + q)} := mul_comm _ _
          _ ≤ ∫ ω, |S ω| ^ (3 + q) ∂P := hm
      exact h1.trans (hS_mom (3 + q) (by omega))
    exact ((measureReal_mono hinc).trans (measureReal_union_le _ _)).trans
      (add_le_add hpBad hmarkov)
  have hκ2_nn : 0 ≤ secondCumulant S P := secondCumulant_nonneg_of_integral_eq_zero hS0
  have hm3 := hS_mom 3 (by omega)
  have hm3q := hS_mom (3 + q) (by omega)
  have hm1 : ∫ ω, |S ω| ∂P ≤ μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    simpa only [pow_one, Nat.cast_one] using hS_mom 1 le_rfl
  have hm1q := hS_mom (1 + q) (by omega)
  have hA : Mloc / 2 * ∫ ω, |S ω| ^ 3 ∂P + Mglob / (2 * τ ^ q) * ∫ ω, |S ω| ^ (3 + q) ∂P +
      secondCumulant S P *
        (Mloc * ∫ ω, |S ω| ∂P + Mglob / τ ^ q * ∫ ω, |S ω| ^ (1 + q) ∂P) ≤
      Mloc / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        Mglob / (2 * τ ^ q) * (μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2)) +
      secondCumulant S P *
        (Mloc * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
          Mglob / τ ^ q * (μ (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2))) := by
    have h1 := mul_le_mul_of_nonneg_left hm3 (show 0 ≤ Mloc / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hm3q (show 0 ≤ Mglob / (2 * τ ^ q) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hm1 hMloc_nn
    have h4 := mul_le_mul_of_nonneg_left hm1q (show 0 ≤ Mglob / τ ^ q by positivity)
    have h34 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hκ2_nn
    linarith
  have hB : P.real (R ⁻¹' GoodRᶜ) *
        (Mglob / 2 * ∫ ω, |S ω| ^ 3 ∂P + secondCumulant S P * Mglob * ∫ ω, |S ω| ∂P) ≤
      (pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
        (Mglob / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          secondCumulant S P * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) := by
    have hfac : Mglob / 2 * ∫ ω, |S ω| ^ 3 ∂P + secondCumulant S P * Mglob * ∫ ω, |S ω| ∂P ≤
        Mglob / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          secondCumulant S P * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hm3 (by positivity))
        (mul_le_mul_of_nonneg_left hm1 (by positivity))
    have hnn_f : 0 ≤ Mglob / 2 * ∫ ω, |S ω| ^ 3 ∂P +
        secondCumulant S P * Mglob * ∫ ω, |S ω| ∂P := by
      have h1 : 0 ≤ ∫ ω, |S ω| ^ 3 ∂P := integral_nonneg fun ω ↦ by positivity
      have h2 : 0 ≤ ∫ ω, |S ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
      positivity
    have hnn_p : 0 ≤ pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q) :=
      measureReal_nonneg.trans hBadR
    exact mul_le_mul hBadR hfac hnn_f hnn_p
  exact hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num))

private lemma resolventLocalGood_six_tuple {p n : ℕ} {A : Matrix (Fin p) (Fin n) ℂ}
    (j₀ : Fin p) (μ₀ : Fin n) {w₁ w₂ m₁ m₂ m₁c m₂c : ℂ} {C₀ Ψ Ψ' : ℝ}
    (hΨ' : Ψ' ≤ C₀)
    (hm_norm : ‖m₁‖ ≤ C₀ ∧ ‖m₂‖ ≤ C₀ ∧ ‖m₁c‖ ≤ C₀ ∧ ‖m₂c‖ ≤ C₀)
    (hm_im : |m₁.im| ≤ Ψ ∧ |m₂.im| ≤ Ψ ∧ |m₁c.im| ≤ Ψ ∧ |m₂c.im| ≤ Ψ)
    (hG : Matrix.ResolventLocalGood A w₁ w₂ m₁ m₂ m₁c m₂c Ψ') :
    (‖Matrix.linearizedResolvent A w₁ (Sum.inl j₀) (Sum.inl j₀)‖ ≤ 2 * C₀ ∧
      ‖Matrix.linearizedResolvent A w₁ (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ 2 * C₀ ∧
      ‖Matrix.linearizedResolvent A w₁ (Sum.inl j₀) (Sum.inr μ₀)‖ ≤ Ψ' + Ψ ∧
      ‖Matrix.linearizedResolvent A w₁ (Sum.inr μ₀) (Sum.inl j₀)‖ ≤ Ψ' + Ψ ∧
      |(Matrix.linearizedResolvent A w₁ (Sum.inl j₀) (Sum.inl j₀)).im| ≤ Ψ' + Ψ ∧
      |(Matrix.linearizedResolvent A w₁ (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ' + Ψ) ∧
    (‖Matrix.linearizedResolvent A w₂ (Sum.inl j₀) (Sum.inl j₀)‖ ≤ 2 * C₀ ∧
      ‖Matrix.linearizedResolvent A w₂ (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ 2 * C₀ ∧
      ‖Matrix.linearizedResolvent A w₂ (Sum.inl j₀) (Sum.inr μ₀)‖ ≤ Ψ' + Ψ ∧
      ‖Matrix.linearizedResolvent A w₂ (Sum.inr μ₀) (Sum.inl j₀)‖ ≤ Ψ' + Ψ ∧
      |(Matrix.linearizedResolvent A w₂ (Sum.inl j₀) (Sum.inl j₀)).im| ≤ Ψ' + Ψ ∧
      |(Matrix.linearizedResolvent A w₂ (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ' + Ψ) := by
  have hall := fun x y ↦ Matrix.norm_linearizedResolvent_le_of_resolventLocalGood hG hm_norm hΨ' x y
  rw [Matrix.resolventLocalGood_def] at hG
  have hΨ_nn : 0 ≤ Ψ := (abs_nonneg m₁.im).trans hm_im.1
  exact ⟨⟨(hall _ _).1, (hall _ _).1,
      (hG.2.2 (Sum.inl j₀) (Sum.inr μ₀) (by simp)).1.trans (by linarith),
      (hG.2.2 (Sum.inr μ₀) (Sum.inl j₀) (by simp)).1.trans (by linarith),
      abs_im_le_of_sub_norm_le (hG.1 j₀).1 hm_im.1,
      abs_im_le_of_sub_norm_le (hG.2.1 μ₀).1 hm_im.2.2.1⟩,
    ⟨(hall _ _).2, (hall _ _).2,
      (hG.2.2 (Sum.inl j₀) (Sum.inr μ₀) (by simp)).2.trans (by linarith),
      (hG.2.2 (Sum.inr μ₀) (Sum.inl j₀) (by simp)).2.trans (by linarith),
      abs_im_le_of_sub_norm_le (hG.1 j₀).2 hm_im.2.1,
      abs_im_le_of_sub_norm_le (hG.2.1 μ₀).2 hm_im.2.2.2⟩⟩

/-- **First-order Stein cancellation (`G_{μ₀ i₀}` and `G_{i₀ μ₀}`)**: for any independent-entry
real (`β = 1`) or complex (`β = 2`) data matrix `X` satisfying the simultaneous local law
`ResolventLocalGood` at `w₁ = E₁ + iη`, `w₂ = E₂ + iη` outside an event of probability `≤ pBad`,
both `‖E[F'(Y) G(w)_{μ₀ i₀}]‖` and `‖E[F'(Y) G(w)_{i₀ μ₀}]‖` are bounded by
`O(Ψ² + n^{-1/2} Ψ + n^{-1} + Mglob³ (n^{-q/2}/τ^q + pBad))`. -/
theorem norm_integral_deriv_edgeCutoff_mul_resolvent_offdiag_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {X : Ω → Matrix (Fin p) (Fin n) ℂ} {μ : ℕ → ℝ}
    (hmeas : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hind : iIndepFun (fun idx : Fin p × Fin n ↦ fun ω ↦ X ω idx.1 idx.2) P)
    (hmean : ∀ i j, ∫ ω, X ω i j ∂P = 0)
    (hvar : ∀ i j, ∫ ω, ‖X ω i j‖ ^ 2 ∂P = (n : ℝ)⁻¹)
    (hmom : ∀ k ≥ 1, 0 < μ k ∧ ∀ i j,
      MemLp (fun ω ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * X ω i j) k P ∧
      ∫ ω, ‖((Real.sqrt (n : ℝ) : ℝ) : ℂ) * X ω i j‖ ^ k ∂P ≤ μ k)
    (hsym : (∀ ω i j, (X ω i j).im = 0) ∨
      (∀ i j, IndepFun (fun ω ↦ (X ω i j).re) (fun ω ↦ (X ω i j).im) P ∧
        ∫ ω, (X ω i j).re ^ 2 ∂P = ∫ ω, (X ω i j).im ^ 2 ∂P))
    {E₁ E₂ η C₀ Ψ τ CF : ℝ} (hη : 0 < η) (hC₀ : 1 ≤ C₀) (hΨ : 0 < Ψ)
    (hΨC : 4 * Ψ ≤ C₀) (hτ : 0 < τ) (hτ1 : τ ≤ (8 * C₀)⁻¹) (hτ2 : 16 * C₀ ^ 2 * τ ≤ Ψ)
    (hCF : 1 ≤ CF) (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF)
    {w : ℂ} (hw_eq : w = (E₁ : ℂ) + (η : ℂ) * I ∨ w = (E₂ : ℂ) + (η : ℂ) * I)
    {q : ℕ} {pBad : ℝ} (hpBad_nn : 0 ≤ pBad)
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
      P.real {ω | ¬Matrix.ResolventLocalGood (X ω) w₁ w₂
        (mpStieltjesScaled 1 γn w₁) (mpStieltjesScaled 1 γn w₂)
        (w₁ * mpCompanionScaled 1 γn w₁) (w₂ * mpCompanionScaled 1 γn w₂) Ψ} ≤ pBad)
    (i₀ : Fin p) (μ₀ : Fin n) :
    let γn : ℝ := (p : ℝ) / n
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    let M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
    let Mglob : ℝ := 1000 * CF * M ^ 3
    let tail : ℝ :=
      Mglob / (2 * τ ^ q) * (μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2)) +
      (n : ℝ)⁻¹ * (Mglob / τ ^ q * (μ (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2))) +
      (pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
        (Mglob / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          (n : ℝ)⁻¹ * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)))
    let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦ Matrix.resolventEdgeIntegral A E₁ E₂ η
    let B : ℝ := (1 + Real.sqrt γn) * (
      4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
          (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
        tail) +
      4 * (8000 * CF * C₀ ^ 3 *
          (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
        tail) +
      γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
      (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)))
    ‖∫ ω, ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        Matrix.linearizedResolvent (X ω) w (Sum.inr μ₀) (Sum.inl i₀) ∂P‖ ≤ B ∧
    ‖∫ ω, ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        Matrix.linearizedResolvent (X ω) w (Sum.inl i₀) (Sum.inr μ₀) ∂P‖ ≤ B := by
  intro γn w₁ w₂ M Mglob tail Y B
  set m₁ := mpStieltjesScaled 1 γn w₁
  set m₂ := mpStieltjesScaled 1 γn w₂
  set m₁c := w₁ * mpCompanionScaled 1 γn w₁
  set m₂c := w₂ * mpCompanionScaled 1 γn w₂
  set m : ℂ := mpStieltjesScaled 1 γn w
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hγn : 0 < γn := div_pos hp0 hn0
  have hw₁_im : w₁.im = η := by simp [w₁]
  have hw₂_im : w₂.im = η := by simp [w₂]
  have hw_im : w.im = η := by
    rcases hw_eq with rfl | rfl
    · exact hw₁_im
    · exact hw₂_im
  have hw_pos : 0 < w.im := by rw [hw_im]; exact hη
  have hinv := norm_inv_one_add_mul_mpStieltjesScaled_le hγn hw_pos
  have hm_bd : ‖m‖ ≤ C₀ := by
    rcases hw_eq with rfl | rfl
    · exact hm_norm.1
    · exact hm_norm.2.1
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_le : ∀ (A : Matrix (Fin p) (Fin n) ℂ) (x y : Fin p ⊕ Fin n),
      ‖Matrix.linearizedResolvent A w₁ x y‖ ≤ M ∧
      ‖Matrix.linearizedResolvent A w₂ x y‖ ≤ M ∧
      ‖Matrix.linearizedResolvent A w x y‖ ≤ M := fun A x y ↦ by
    have b1 : ‖Matrix.linearizedResolvent A w₁ x y‖ ≤ M := by
      have h := Matrix.norm_linearizedResolvent_apply_le (X := A) (w := w₁)
        (by rw [hw₁_im]; exact hη) x y
      rw [hw₁_im] at h
      exact h.trans ((div_le_div_of_nonneg_right
        (max_le_max le_rfl (le_max_left _ _)) hη.le).trans (le_max_right _ _))
    have b2 : ‖Matrix.linearizedResolvent A w₂ x y‖ ≤ M := by
      have h := Matrix.norm_linearizedResolvent_apply_le (X := A) (w := w₂)
        (by rw [hw₂_im]; exact hη) x y
      rw [hw₂_im] at h
      exact h.trans ((div_le_div_of_nonneg_right
        (max_le_max le_rfl (le_max_right _ _)) hη.le).trans (le_max_right _ _))
    refine ⟨b1, b2, ?_⟩
    rcases hw_eq with rfl | rfl
    · exact b1
    · exact b2
  have hX_aem : AEMeasurable X P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hmeas i j
  set GoodΩ : Set Ω := {ω | Matrix.ResolventLocalGood (X ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ}
  have hGood_meas : NullMeasurableSet GoodΩ P :=
    hX_aem.nullMeasurable (Matrix.measurableSet_resolventLocalGood
      (by rw [hw₁_im]; exact hη.ne') (by rw [hw₂_im]; exact hη.ne') m₁ m₂ m₁c m₂c Ψ)
  have hpBad' : P.real GoodΩᶜ ≤ pBad := hpBad
  have hF1_cont : Continuous (deriv bbpECutoff) := continuous_deriv_edgeCutoff
  have hF2_cont : Continuous (iteratedDeriv 2 bbpECutoff) :=
    continuous_iteratedDeriv_two_edgeCutoff
  have hY_cont : Continuous Y := Matrix.continuous_resolventEdgeIntegral_matrix hη
  have hF1_bd : ∀ A, |deriv bbpECutoff (Y A)| ≤ CF := fun A ↦ by
    rw [← iteratedDeriv_one]; exact hF 1 (by omega) _
  have hF2_bd : ∀ A, |iteratedDeriv 2 bbpECutoff (Y A)| ≤ CF := fun A ↦ hF 2 (by omega) _
  have hFG_int : ∀ x y : Fin p ⊕ Fin n,
      Integrable (fun ω ↦ ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        Matrix.linearizedResolvent (X ω) w x y) P := fun x y ↦ by
    have hc : Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦
        ((deriv bbpECutoff (Y A) : ℝ) : ℂ) * Matrix.linearizedResolvent A w x y :=
      (Complex.continuous_ofReal.comp (hF1_cont.comp hY_cont)).mul
        (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' x y)
    refine Integrable.of_bound (hc.measurable.comp_aemeasurable hX_aem).aestronglyMeasurable
      (CF * M) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hF1_bd _) (hM_le _ x y).2.2 (norm_nonneg _) (by linarith)
  have hRS_int : ∀ (j : Fin p) (S : Ω → ℝ) (x y : Fin p ⊕ Fin n),
      AEMeasurable S P → (∀ ω, |S ω| ≤ ‖X ω j μ₀‖) →
      Integrable (fun ω ↦ (S ω : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        Matrix.linearizedResolvent (X ω) w x y)) P := fun j S x y hS_aem hS_le ↦ by
    have hnorm1 : Integrable (fun ω ↦ |S ω|) P := by
      have ⟨_, hmem⟩ := hmom 1 le_rfl
      have h1 := ((hmem j μ₀).1.integrable (by norm_num)).norm.const_mul (Real.sqrt (n : ℝ))⁻¹
      refine h1.mono' hS_aem.aestronglyMeasurable.norm (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hn0).ne', one_mul]
      exact hS_le ω
    have hc : Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦
        ((deriv bbpECutoff (Y A) : ℝ) : ℂ) * Matrix.linearizedResolvent A w x y :=
      (Complex.continuous_ofReal.comp (hF1_cont.comp hY_cont)).mul
        (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' x y)
    have hFG_aes := (hc.measurable.comp_aemeasurable hX_aem).aestronglyMeasurable
    refine (hnorm1.const_mul (CF * M)).mono'
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable hS_aem).aestronglyMeasurable.mul
        hFG_aes) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_comm (CF * M)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hF1_bd _) (hM_le _ x y).2.2 (norm_nonneg _) (by linarith)) (abs_nonneg _)
  have hY'_bd : ∀ (j : Fin p) {u : ℂ} (_ : ‖u‖ = 1) (A : Matrix (Fin p) (Fin n) ℂ),
      |iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate A j μ₀ u t) E₁ E₂ η) 0| ≤ 4 * M ∧
      (Matrix.ResolventLocalGood A w₁ w₂ m₁ m₂ m₁c m₂c Ψ →
        |iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate A j μ₀ u t) E₁ E₂ η) 0| ≤ 2 * Ψ) :=
    fun j {u} hu A ↦ by
      constructor
      · exact (abs_iteratedDeriv_one_resolventEdgeIntegral_le A j μ₀ hu hη (by linarith) 0
          ⟨(hM_le _ _ _).1, (hM_le _ _ _).1⟩ ⟨(hM_le _ _ _).2.1, (hM_le _ _ _).2.1⟩).trans
          (by linarith)
      · intro hG
        rw [Matrix.resolventLocalGood_def] at hG
        refine abs_iteratedDeriv_one_resolventEdgeIntegral_le A j μ₀ hu hη hΨ.le 0 ?_ ?_
        · rw [Matrix.singleEntryUpdate_zero]
          exact ⟨(hG.2.2 _ _ (by simp)).1, (hG.2.2 _ _ (by simp)).1⟩
        · rw [Matrix.singleEntryUpdate_zero]
          exact ⟨(hG.2.2 _ _ (by simp)).2, (hG.2.2 _ _ (by simp)).2⟩
  have hF2Y'G_int : ∀ (j : Fin p) {u : ℂ} (_ : ‖u‖ = 1) (x y : Fin p ⊕ Fin n),
      Integrable (fun ω ↦
        (((iteratedDeriv 2 bbpECutoff (Y (X ω)) *
            iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate (X ω) j μ₀ u t) E₁ E₂ η) 0 : ℝ) : ℂ) *
          Matrix.linearizedResolvent (X ω) w x y)) P := fun j {u} hu x y ↦ by
    have hc : Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦
        (((iteratedDeriv 2 bbpECutoff (Y A) *
            iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate A j μ₀ u t) E₁ E₂ η) 0 : ℝ) : ℂ) *
          Matrix.linearizedResolvent A w x y) :=
      (Complex.continuous_ofReal.comp ((hF2_cont.comp hY_cont).mul
        (continuous_iteratedDeriv_one_resolventEdgeIntegral j μ₀ u hη))).mul
        (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' x y)
    refine Integrable.of_bound (hc.measurable.comp_aemeasurable hX_aem).aestronglyMeasurable
      (4 * CF * M ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have m1 := mul_le_mul (hF2_bd (X ω)) (hY'_bd j hu (X ω)).1 (abs_nonneg _) (by linarith)
    have m2 := mul_le_mul m1 (hM_le (X ω) x y).2.2 (norm_nonneg _) (by positivity)
    linarith [show CF * (4 * M) * M = 4 * CF * M ^ 2 by ring]
  have hFGG_int : ∀ (x₁ y₁ x₂ y₂ : Fin p ⊕ Fin n),
      Integrable (fun ω ↦ ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
        (Matrix.linearizedResolvent (X ω) w x₁ y₁ *
          Matrix.linearizedResolvent (X ω) w x₂ y₂)) P := fun x₁ y₁ x₂ y₂ ↦ by
    have hc : Continuous fun A : Matrix (Fin p) (Fin n) ℂ ↦
        ((deriv bbpECutoff (Y A) : ℝ) : ℂ) *
          (Matrix.linearizedResolvent A w x₁ y₁ * Matrix.linearizedResolvent A w x₂ y₂) :=
      (Complex.continuous_ofReal.comp (hF1_cont.comp hY_cont)).mul
        ((Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' x₁ y₁).mul
          (Matrix.continuous_linearizedResolvent_matrix hw_pos.ne' x₂ y₂))
    refine Integrable.of_bound (hc.measurable.comp_aemeasurable hX_aem).aestronglyMeasurable
      (CF * M ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
    have m1 := mul_le_mul (hM_le (X ω) x₁ y₁).2.2 (hM_le (X ω) x₂ y₂).2.2
      (norm_nonneg _) (by linarith)
    have m2 := mul_le_mul (hF1_bd (X ω)) m1 (by positivity) (by linarith)
    linarith [show CF * (M * M) = CF * M ^ 2 by ring]
  -- Helper: single-entry Stein bound for `(j, μ₀)` on `G_{a b}` with `a, b ∈ Sum.inl _`.
  have hstep_u : ∀ (j : Fin p) (a b : Fin p ⊕ Fin n)
      (hab_inl : (∃ ia, a = Sum.inl ia) ∧ (∃ ib, b = Sum.inl ib))
      {u : ℂ} (hu : ‖u‖ = 1)
      (R : Ω → Matrix (Fin p) (Fin n) ℂ) (S : Ω → ℝ)
      (hR_aem : AEMeasurable R P) (hS_aem : AEMeasurable S P)
      (hindRS : IndepFun R S P) (hS0 : ∫ ω, S ω ∂P = 0)
      (hκ2_le : secondCumulant S P ≤ (n : ℝ)⁻¹)
      (hrecon : ∀ ω, Matrix.singleEntryUpdate (R ω) j μ₀ u (S ω) = X ω)
      (hrev : ∀ ω, R ω = Matrix.singleEntryUpdate (X ω) j μ₀ u (-S ω))
      (hS_le : ∀ ω, |S ω| ≤ ‖X ω j μ₀‖),
      let Y' : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦
        iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
          (Matrix.singleEntryUpdate A j μ₀ u t) E₁ E₂ η) 0
      let G' : Matrix (Fin p) (Fin n) ℂ → ℂ := fun A ↦
        -(u * Matrix.linearizedResolvent A w a (Sum.inl j) *
            Matrix.linearizedResolvent A w (Sum.inr μ₀) b +
          conj u * Matrix.linearizedResolvent A w a (Sum.inr μ₀) *
            Matrix.linearizedResolvent A w (Sum.inl j) b)
      let Mloc : ℝ := if a = b then 8000 * CF * C₀ ^ 3 else 1600 * CF * C₀ ^ 2 * Ψ
      ‖∫ ω, (S ω : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (X ω) w a b) ∂P -
        (secondCumulant S P : ℂ) * ∫ ω,
          (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y' (X ω) : ℝ) : ℂ) *
            Matrix.linearizedResolvent (X ω) w a b +
          ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G' (X ω)) ∂P‖ ≤
        2 * (Mloc * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
            (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail) := by
    intro j a b hab_inl u hu R S hR_aem hS_aem hindRS hS0 hκ2_le hrecon hrev hS_le
      Y' G' Mloc
    have hMloc_nn : 0 ≤ Mloc := by dsimp only [Mloc]; split_ifs <;> positivity
    have hMloc_bd : ∀ (r : Matrix (Fin p) (Fin n) ℂ) (t : ℝ),
        Matrix.ResolventLocalGood (Matrix.singleEntryUpdate r j μ₀ u t)
          w₁ w₂ m₁ m₂ m₁c m₂c (3 * Ψ) →
        |iteratedDeriv 2 (fun s ↦ deriv bbpECutoff
            (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r j μ₀ u s) E₁ E₂ η) *
            (Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j μ₀ u s) w a b).re) t| ≤
          Mloc ∧
        |iteratedDeriv 2 (fun s ↦ deriv bbpECutoff
            (Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate r j μ₀ u s) E₁ E₂ η) *
            (Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j μ₀ u s) w a b).im) t| ≤
          Mloc := fun r t hG3 ↦ by
      have hall := fun x y ↦ Matrix.norm_linearizedResolvent_le_of_resolventLocalGood
        hG3 hm_norm (by linarith) x y
      have hGw_all : ∀ x y : Fin p ⊕ Fin n,
          ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j μ₀ u t) w x y‖ ≤ 2 * C₀ :=
        fun x y ↦ by
          rcases hw_eq with rfl | rfl
          · exact (hall x y).1
          · exact (hall x y).2
      dsimp only [Mloc]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have hcb :=
          PaperLib.ProbabilityTheory.abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_coarse_le
            r j μ₀ hu hη hw_pos (by positivity : 0 ≤ 2 * C₀) (by linarith only [hCF])
            (bbp_cd_eCut (k := (3 : ℕ))) (fun k _ hk x ↦ hF k (by omega) x) a a t hGw_all
            (norm_resolventBlock2x2_le fun x y ↦ (hall x y).1)
            (norm_resolventBlock2x2_le fun x y ↦ (hall x y).2)
        have h8 : 48 * CF * (2 * C₀) ^ 3 ≤ 8000 * CF * C₀ ^ 3 := by
          have hnn : 0 ≤ CF * C₀ ^ 3 :=
            mul_nonneg (by linarith only [hCF]) (pow_nonneg (zero_le_one.trans hC₀) 3)
          calc 48 * CF * (2 * C₀) ^ 3 = 384 * (CF * C₀ ^ 3) := by ring
            _ ≤ 8000 * (CF * C₀ ^ 3) := mul_le_mul_of_nonneg_right (by norm_num) hnn
            _ = 8000 * CF * C₀ ^ 3 := by ring
        exact ⟨hcb.1.trans h8, hcb.2.trans h8⟩
      · simp only [hab, ↓reduceIte]
        have h6 := resolventLocalGood_six_tuple j μ₀ (by linarith only [hΨC, hΨ] : 3 * Ψ ≤ C₀)
          hm_norm hm_im hG3
        have h34 : 3 * Ψ + Ψ = 4 * Ψ := by ring
        rw [h34] at h6
        have hG3' := hG3
        rw [Matrix.resolventLocalGood_def] at hG3'
        have hGw_off : ∀ x y : Fin p ⊕ Fin n, x ≠ y →
            ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate r j μ₀ u t) w x y‖ ≤ 4 * Ψ :=
          fun x y hxy ↦ by
            rcases hw_eq with rfl | rfl
            · exact (hG3'.2.2 x y hxy).1.trans (by linarith only [hΨ])
            · exact (hG3'.2.2 x y hxy).2.trans (by linarith only [hΨ])
        have hpair : ¬(a = Sum.inl j ∧ b = Sum.inr μ₀) ∧ ¬(a = Sum.inr μ₀ ∧ b = Sum.inl j) := by
          rcases hab_inl with ⟨⟨ia, rfl⟩, ⟨ib, rfl⟩⟩; simp
        have hsb :=
          PaperLib.ProbabilityTheory.abs_iteratedDeriv_two_edgeCutoff_mul_resolvent_sharp_le
            r j μ₀ hu hη hw_pos (by linarith only [hC₀] : 1 ≤ 2 * C₀) (by positivity : 0 ≤ 4 * Ψ)
            (by linarith only [hΨC, hC₀]) (by linarith only [hCF])
            (bbp_cd_eCut (k := (3 : ℕ))) (fun k _ hk x ↦ hF k (by omega) x) hab hpair t
            (fun x ↦ hGw_all x x) hGw_off h6.1 h6.2
        have h16 : 100 * CF * (2 * C₀) ^ 2 * (4 * Ψ) = 1600 * CF * C₀ ^ 2 * Ψ := by ring
        rw [h16] at hsb; exact hsb
    have hstep := single_entry_stein_step (q := q) hn j μ₀ hu hR_aem hS_aem hindRS hS0 hrecon hrev
      hη hC₀ hΨ hΨC hτ hτ1 hτ2 hCF hF hw_eq hm_norm a b hMloc_nn hMloc_bd hS_le
      (fun k hk ↦ ⟨(hmom k hk).1, ((hmom k hk).2 j μ₀).1, ((hmom k hk).2 j μ₀).2⟩) hpBad
    have hμ1_pos : 0 < μ 1 := (hmom 1 le_rfl).1
    have hμ3_pos : 0 < μ 3 := (hmom 3 (by omega)).1
    have hμ1q_pos : 0 < μ (1 + q) := (hmom (1 + q) (by omega)).1
    have hμ3q_pos : 0 < μ (3 + q) := (hmom (3 + q) (by omega)).1
    have h1 := mul_le_mul_of_nonneg_right hκ2_le
      (show 0 ≤ Mloc * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) +
        Mglob / τ ^ q * (μ (1 + q) * (n : ℝ) ^ (-((1 + q : ℕ) : ℝ) / 2)) by positivity)
    have h2 : secondCumulant S P * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) ≤
        (n : ℝ)⁻¹ * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by
      have h := mul_le_mul_of_nonneg_right hκ2_le
        (show 0 ≤ Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)) by positivity)
      linarith only [h, mul_assoc (secondCumulant S P) Mglob (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2)),
        mul_assoc (n : ℝ)⁻¹ Mglob (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))]
    have h3 : (pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
        (Mglob / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          secondCumulant S P * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) ≤
        (pBad + μ (3 + q) * (n : ℝ) ^ (-((3 + q : ℕ) : ℝ) / 2) / τ ^ (3 + q)) *
        (Mglob / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
          (n : ℝ)⁻¹ * Mglob * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)
    refine hstep.trans ?_
    dsimp only [tail]
    have hlin : Mloc / 2 * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2)) +
        (n : ℝ)⁻¹ * (Mloc * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) =
        Mloc * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
          (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) := by ring
    linarith only [h1, h3, hlin]
  -- Unified solver for `target = G_{inr μ₀, inl i₀}` (`isLeft = false`) and `G_{inl i₀, inr μ₀}`
  -- (`isLeft = true`).
  have hsolve : ∀ (isLeft : Bool),
      let targ : (Fin p ⊕ Fin n) × (Fin p ⊕ Fin n) :=
        if isLeft then (Sum.inl i₀, Sum.inr μ₀) else (Sum.inr μ₀, Sum.inl i₀)
      ‖∫ ω, ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (X ω) w targ.1 targ.2 ∂P‖ ≤ B := by
    intro isLeft targ
    let aF : Fin p → Fin p ⊕ Fin n := fun j ↦ if isLeft then Sum.inl i₀ else Sum.inl j
    let bF : Fin p → Fin p ⊕ Fin n := fun j ↦ if isLeft then Sum.inl j else Sum.inl i₀
    let σc : ℂ := if isLeft then I else -I
    let coeff : Fin p → Ω → ℂ := fun j ω ↦ if isLeft then X ω j μ₀ else conj (X ω j μ₀)
    have hcoeff_eq : ∀ j ω, coeff j ω = ((X ω j μ₀).re : ℂ) + σc * ((X ω j μ₀).im : ℂ) := by
      intro j ω
      cases isLeft
      · dsimp only [coeff, σc]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply Complex.ext <;> simp
      · dsimp only [coeff, σc]; simp only [↓reduceIte]
        linear_combination (Complex.re_add_im (X ω j μ₀)).symm
    have htarg_sum : ∀ ω, Matrix.linearizedResolvent (X ω) w targ.1 targ.2 =
        ∑ j : Fin p, coeff j ω * Matrix.linearizedResolvent (X ω) w (aF j) (bF j) := by
      intro ω
      cases isLeft
      · dsimp only [targ, aF, bF, coeff]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Matrix.linearizedResolvent_inr_inl (X ω) hw_pos.ne' μ₀ i₀, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def,
          Matrix.linearizedResolvent_inl_inl (X ω) hw_pos.ne' j i₀]
      · dsimp only [targ, aF, bF, coeff]; simp only [↓reduceIte]
        rw [Matrix.linearizedResolvent_inl_inr (X ω) hw_pos.ne' i₀ μ₀, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.linearizedResolvent_inl_inl (X ω) hw_pos.ne' i₀ j, mul_comm]
    set Itarg : ℂ := ∫ ω, ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
      Matrix.linearizedResolvent (X ω) w targ.1 targ.2 ∂P
    -- Main identity: `(1 + γn * m) * Itarg = ∑ j, (∫ c_j F' G_{a_j b_j} + n⁻¹ m Itarg)`.
    have hsum_id : (1 + (γn : ℂ) * m) * Itarg =
        ∑ j : Fin p, (∫ ω, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
            Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P +
          ((n : ℝ)⁻¹ : ℂ) * m * Itarg) := by
      have hterm_int : ∀ j : Fin p, Integrable (fun ω ↦ coeff j ω *
          (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
            Matrix.linearizedResolvent (X ω) w (aF j) (bF j))) P := fun j ↦ by
        have h1 := hRS_int j (fun ω ↦ (X ω j μ₀).re) (aF j) (bF j)
          (Complex.continuous_re.measurable.comp_aemeasurable (hmeas j μ₀))
          (fun ω ↦ Complex.abs_re_le_norm _)
        have h2 := (hRS_int j (fun ω ↦ (X ω j μ₀).im) (aF j) (bF j)
          (Complex.continuous_im.measurable.comp_aemeasurable (hmeas j μ₀))
          (fun ω ↦ Complex.abs_im_le_norm _)).const_mul σc
        refine (h1.add h2).congr (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.add_apply]; rw [hcoeff_eq j ω]; ring
      rw [Finset.sum_add_distrib, ← integral_finsetSum Finset.univ (fun j _ ↦ hterm_int j)]
      have hItarg_eq : ∫ ω, ∑ j : Fin p, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
          Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P = Itarg := by
        dsimp only [Itarg]; congr 1; ext ω; rw [htarg_sum ω, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hItarg_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hγc : ((γn : ℝ) : ℂ) = (p : ℂ) * ((n : ℝ)⁻¹ : ℂ) := by
        simp [γn, div_eq_mul_inv]
      rw [hγc]; ring
    -- Bound each summand `j : Fin p`.
    have hnorm_j : ∀ j : Fin p,
        let Mloc : ℝ := if j = i₀ then 8000 * CF * C₀ ^ 3 else 1600 * CF * C₀ ^ 2 * Ψ
        let Egood : ℝ := if j = i₀ then 20 * CF * C₀ * Ψ else 10 * CF * Ψ ^ 2
        ‖∫ ω, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
            Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P +
          ((n : ℝ)⁻¹ : ℂ) * m * Itarg‖ ≤
        4 * (Mloc * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
            (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail) +
        (n : ℝ)⁻¹ * (Egood + pBad * (12 * CF * (M + C₀) * M)) := by
      intro j Mloc Egood
      have hab_eq : (aF j = bF j) ↔ j = i₀ := by
        cases isLeft <;> simp [aF, bF, eq_comm]
      have hab_inl : (∃ ia, aF j = Sum.inl ia) ∧ (∃ ib, bF j = Sum.inl ib) := by
        cases isLeft <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      have hMloc_eq : (if aF j = bF j then 8000 * CF * C₀ ^ 3 else 1600 * CF * C₀ ^ 2 * Ψ) =
          Mloc := by dsimp only [Mloc]; simp [hab_eq]
      have hZ_stats := secondCumulant_re_im_of_ensemble hn (hmeas j μ₀) (hmean j μ₀) (hvar j μ₀)
        (((hmom 2 (by omega)).2 j μ₀).1)
      have hSre_aem : AEMeasurable (fun ω ↦ (X ω j μ₀).re) P :=
        Complex.continuous_re.measurable.comp_aemeasurable (hmeas j μ₀)
      have hSim_aem : AEMeasurable (fun ω ↦ (X ω j μ₀).im) P :=
        Complex.continuous_im.measurable.comp_aemeasurable (hmeas j μ₀)
      have hRre_aem : AEMeasurable (fun ω ↦ Matrix.zeroEntryRe (X ω) j μ₀) P := by
        refine aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun c ↦ ?_
        simp only [Matrix.zeroEntryRe_def]
        split_ifs
        · exact (Complex.continuous_ofReal.measurable.comp_aemeasurable hSim_aem).mul
            aemeasurable_const
        · exact hmeas r c
      have hRim_aem : AEMeasurable (fun ω ↦ Matrix.zeroEntryIm (X ω) j μ₀) P := by
        refine aemeasurable_pi_iff.mpr fun r ↦ aemeasurable_pi_iff.mpr fun c ↦ ?_
        simp only [Matrix.zeroEntryIm_def]
        split_ifs
        · exact Complex.continuous_ofReal.measurable.comp_aemeasurable hSre_aem
        · exact hmeas r c
      -- Helper to bound `G(w)_{aF j, bF j}` on `GoodΩ` vs globally.
      have hGab_good : ∀ ω ∈ GoodΩ,
          ‖Matrix.linearizedResolvent (X ω) w (aF j) (bF j)‖ ≤
            if j = i₀ then 2 * C₀ else Ψ := fun ω hω ↦ by
        by_cases hji : j = i₀
        · subst hji; simp only [↓reduceIte]
          have hall := Matrix.norm_linearizedResolvent_le_of_resolventLocalGood hω hm_norm
            (by linarith only [hΨC, hΨ]) (aF j) (bF j)
          rcases hw_eq with rfl | rfl
          · exact hall.1
          · exact hall.2
        · simp only [hji, ↓reduceIte]
          have hne : aF j ≠ bF j := mt hab_eq.mp hji
          have hω' : Matrix.ResolventLocalGood (X ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ := hω
          rw [Matrix.resolventLocalGood_def] at hω'
          rcases hw_eq with rfl | rfl
          · exact (hω'.2.2 (aF j) (bF j) hne).1
          · exact (hω'.2.2 (aF j) (bF j) hne).2
      -- Main diagonal difference `(G_{j j} - m) * G_{targ}`:
      have hdiag_diff_bd : ∀ ω,
          ‖((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
            ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
              Matrix.linearizedResolvent (X ω) w targ.1 targ.2)‖ ≤
            CF * (M + C₀) * M ∧
          (ω ∈ GoodΩ →
            ‖((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
                Matrix.linearizedResolvent (X ω) w targ.1 targ.2)‖ ≤
              CF * Ψ ^ 2) := fun ω ↦ by
        constructor
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
          have hd : ‖Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m‖ ≤ M + C₀ :=
            (norm_sub_le _ _).trans (add_le_add (hM_le _ _ _).2.2 hm_bd)
          have m1 := mul_le_mul hd (hM_le (X ω) targ.1 targ.2).2.2 (norm_nonneg _)
            (by linarith only [hM1, hC₀])
          have m2 := mul_le_mul (hF1_bd (X ω)) m1 (by positivity) (by linarith only [hCF])
          linarith only [m2, show CF * ((M + C₀) * M) = CF * (M + C₀) * M by ring]
        · intro hω
          have hω' : Matrix.ResolventLocalGood (X ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ := hω
          rw [Matrix.resolventLocalGood_def] at hω'
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
          have hd : ‖Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m‖ ≤ Ψ := by
            rcases hw_eq with rfl | rfl
            · exact (hω'.1 j).1
            · exact (hω'.1 j).2
          have ht : ‖Matrix.linearizedResolvent (X ω) w targ.1 targ.2‖ ≤ Ψ := by
            have hne : targ.1 ≠ targ.2 := by cases isLeft <;> simp [targ]
            rcases hw_eq with rfl | rfl
            · exact (hω'.2.2 _ _ hne).1
            · exact (hω'.2.2 _ _ hne).2
          have m1 := mul_le_mul hd ht (norm_nonneg _) hΨ.le
          have m2 := mul_le_mul (hF1_bd (X ω)) m1 (by positivity) (by linarith only [hCF])
          linarith only [m2, show CF * (Ψ * Ψ) = CF * Ψ ^ 2 by ring]
      -- Cross term `(G_{aF j, inr μ₀} G_{inl j, bF j})` or `(G_{aF j, inl j} G_{inr μ₀, bF j})`:
      have hcross_bd : ∀ ω,
          let cross : ℂ := if isLeft
            then Matrix.linearizedResolvent (X ω) w (aF j) (Sum.inl j) *
              Matrix.linearizedResolvent (X ω) w (Sum.inr μ₀) (bF j)
            else Matrix.linearizedResolvent (X ω) w (aF j) (Sum.inr μ₀) *
              Matrix.linearizedResolvent (X ω) w (Sum.inl j) (bF j)
          ‖((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * cross‖ ≤ CF * M ^ 2 ∧
          (ω ∈ GoodΩ →
            ‖((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * cross‖ ≤
              if j = i₀ then 2 * CF * C₀ * Ψ else CF * Ψ ^ 2) := fun ω ↦ by
        intro cross
        constructor
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hc : ‖cross‖ ≤ M ^ 2 := by
            dsimp only [cross]
            cases isLeft
            · simp only [Bool.false_eq_true, ↓reduceIte, norm_mul]
              have m1 := mul_le_mul (hM_le (X ω) (aF j) (Sum.inr μ₀)).2.2
                (hM_le (X ω) (Sum.inl j) (bF j)).2.2 (norm_nonneg _) (by linarith only [hM1])
              linarith only [m1, sq M]
            · simp only [↓reduceIte, norm_mul]
              have m1 := mul_le_mul (hM_le (X ω) (aF j) (Sum.inl j)).2.2
                (hM_le (X ω) (Sum.inr μ₀) (bF j)).2.2 (norm_nonneg _) (by linarith only [hM1])
              linarith only [m1, sq M]
          exact mul_le_mul (hF1_bd (X ω)) hc (norm_nonneg _) (by linarith only [hCF])
        · intro hω
          have hω' : Matrix.ResolventLocalGood (X ω) w₁ w₂ m₁ m₂ m₁c m₂c Ψ := hω
          rw [Matrix.resolventLocalGood_def] at hω'
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hGab_good ω hω
          have hc : ‖cross‖ ≤ (if j = i₀ then 2 * C₀ else Ψ) * Ψ := by
            dsimp only [cross]
            cases isLeft
            · simp only [Bool.false_eq_true, ↓reduceIte, norm_mul]
              have haF : aF j = Sum.inl j := by simp [aF]
              have h1' : ‖Matrix.linearizedResolvent (X ω) w (Sum.inl j) (bF j)‖ ≤
                  if j = i₀ then 2 * C₀ else Ψ := haF ▸ h1
              have hoff : ‖Matrix.linearizedResolvent (X ω) w (aF j) (Sum.inr μ₀)‖ ≤ Ψ := by
                rcases hw_eq with rfl | rfl
                · exact (hω'.2.2 _ _ (by simp [aF])).1
                · exact (hω'.2.2 _ _ (by simp [aF])).2
              have m1 := mul_le_mul hoff h1' (norm_nonneg _) hΨ.le
              linarith only [m1, mul_comm Ψ (if j = i₀ then 2 * C₀ else Ψ)]
            · simp only [↓reduceIte, norm_mul]
              have hbF : bF j = Sum.inl j := by simp [bF]
              have h1' : ‖Matrix.linearizedResolvent (X ω) w (aF j) (Sum.inl j)‖ ≤
                  if j = i₀ then 2 * C₀ else Ψ := hbF ▸ h1
              have hoff : ‖Matrix.linearizedResolvent (X ω) w (Sum.inr μ₀) (bF j)‖ ≤ Ψ := by
                rcases hw_eq with rfl | rfl
                · exact (hω'.2.2 _ _ (by simp [bF])).1
                · exact (hω'.2.2 _ _ (by simp [bF])).2
              exact mul_le_mul h1' hoff (norm_nonneg _) (by split_ifs <;> positivity)
          have hm := mul_le_mul (hF1_bd (X ω)) hc (norm_nonneg _) (by linarith only [hCF])
          split_ifs at hm ⊢
          · linarith only [hm, show CF * (2 * C₀ * Ψ) = 2 * CF * C₀ * Ψ by ring]
          · linarith only [hm, show CF * (Ψ * Ψ) = CF * Ψ ^ 2 by ring]
      have hCFΨ2_nn : 0 ≤ CF * Ψ ^ 2 := by positivity
      have hCFC0Ψ_nn : 0 ≤ CF * C₀ * Ψ := by positivity
      have hCFMC0M_nn : 0 ≤ CF * (M + C₀) * M := by positivity
      have hMsq : CF * M ^ 2 ≤ CF * (M + C₀) * M := by
        have h1 : M ≤ M + C₀ := by linarith only [hC₀]
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
          (by linarith only [hCF])) (by linarith only [hM1])
        linarith only [h2, show CF * M * M = CF * M ^ 2 by ring]
      -- Now split by real vs complex ensemble symmetry `hsym`!
      rcases hsym with hreal | hcplx
      · -- Real ensemble: `(X ω j μ₀).im = 0`, `κ₂(re) = n⁻¹`.
        have hκre : secondCumulant (fun ω ↦ (X ω j μ₀).re) P = (n : ℝ)⁻¹ :=
          hZ_stats.2.2.1 (fun ω ↦ hreal ω j μ₀)
        have hindRe : IndepFun (fun ω ↦ Matrix.zeroEntryRe (X ω) j μ₀)
            (fun ω ↦ (X ω j μ₀).re) P := by
          have hZE := indepFun_zeroEntry_entry hmeas hind j μ₀
          have h1 := hZE.comp measurable_id Complex.continuous_re.measurable
          have heq : (fun ω ↦ Matrix.zeroEntry (X ω) j μ₀) =
              fun ω ↦ Matrix.zeroEntryRe (X ω) j μ₀ :=
            funext fun ω ↦
              (Matrix.zeroEntryRe_eq_zeroEntry_of_im_eq_zero _ j μ₀ (hreal ω j μ₀)).symm
          rwa [heq] at h1
        have hst := hstep_u j (aF j) (bF j) hab_inl norm_one
          (fun ω ↦ Matrix.zeroEntryRe (X ω) j μ₀) (fun ω ↦ (X ω j μ₀).re)
          hRre_aem hSre_aem hindRe hZ_stats.1 (le_of_eq hκre)
          (fun ω ↦ Matrix.singleEntryUpdate_zeroEntryRe (X ω) j μ₀)
          (fun ω ↦ Matrix.zeroEntryRe_eq_singleEntryUpdate_neg (X ω) j μ₀)
          (fun ω ↦ Complex.abs_re_le_norm _)
        rw [hMloc_eq, hκre, Complex.ofReal_inv] at hst
        have hcoeff_re : ∀ ω, coeff j ω = ((X ω j μ₀).re : ℂ) := fun ω ↦ by
          rw [hcoeff_eq j ω, hreal ω j μ₀]; simp
        set Y'₁ : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦
          iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
            (Matrix.singleEntryUpdate A j μ₀ 1 t) E₁ E₂ η) 0
        set G'₁ : Matrix (Fin p) (Fin n) ℂ → ℂ := fun A ↦
          -(1 * Matrix.linearizedResolvent A w (aF j) (Sum.inl j) *
              Matrix.linearizedResolvent A w (Sum.inr μ₀) (bF j) +
            conj (1 : ℂ) * Matrix.linearizedResolvent A w (aF j) (Sum.inr μ₀) *
              Matrix.linearizedResolvent A w (Sum.inl j) (bF j))
        set Err : Ω → ℂ := fun ω ↦
          (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) +
          (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω) +
            m * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w targ.1 targ.2))
        have hsplit : ∫ ω, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P +
            ((n : ℝ)⁻¹ : ℂ) * m * Itarg =
            (∫ ω, ((X ω j μ₀).re : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P -
              ((n : ℝ)⁻¹ : ℂ) * ∫ ω,
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω)) ∂P) +
            ((n : ℝ)⁻¹ : ℂ) * ∫ ω, Err ω ∂P := by
          have hint1 := hF2Y'G_int j norm_one (aF j) (bF j)
          have hint2 : Integrable (fun ω ↦ ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              G'₁ (X ω)) P := by
            have h1 := hFGG_int (aF j) (Sum.inl j) (Sum.inr μ₀) (bF j)
            have h2 := hFGG_int (aF j) (Sum.inr μ₀) (Sum.inl j) (bF j)
            refine (h1.add h2).neg.congr (Eventually.of_forall fun ω ↦ ?_)
            dsimp only [Pi.neg_apply, Pi.add_apply, G'₁]; simp only [map_one, one_mul]; ring
          have hint12 : Integrable (fun ω ↦
              (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω))) P := hint1.add hint2
          have hint3 := (hFG_int targ.1 targ.2).const_mul m
          have hIt : m * Itarg = ∫ ω, m * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w targ.1 targ.2) ∂P :=
            (integral_const_mul m _).symm
          have hrew_c : ∫ ω, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P =
              ∫ ω, ((X ω j μ₀).re : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P := by
            congr 1; ext ω; rw [hcoeff_re ω]
          have hErr_int : ∫ ω, Err ω ∂P =
              ∫ ω, (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω)) ∂P + m * Itarg := by
            rw [hIt, ← integral_add hint12 hint3]
            congr 1; ext ω; dsimp only [Err]; ring
          rw [hrew_c, hErr_int]; ring
        have hErr_rew : ∀ ω, Err ω =
            (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) -
            ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
                Matrix.linearizedResolvent (X ω) w targ.1 targ.2) -
            ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              (if isLeft
                then Matrix.linearizedResolvent (X ω) w (aF j) (Sum.inl j) *
                  Matrix.linearizedResolvent (X ω) w (Sum.inr μ₀) (bF j)
                else Matrix.linearizedResolvent (X ω) w (aF j) (Sum.inr μ₀) *
                  Matrix.linearizedResolvent (X ω) w (Sum.inl j) (bF j)) := by
          intro ω; dsimp only [Err, G'₁, targ, aF, bF]
          cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, map_one, one_mul] <;> ring
        have hErr_bd : ‖∫ ω, Err ω ∂P‖ ≤ Egood + pBad * (12 * CF * (M + C₀) * M) := by
          refine norm_integral_split_good_bad hGood_meas ?_ (by dsimp only [Egood]; split_ifs <;>
            positivity) ?_ (by positivity) hpBad'
          · intro ω hω
            rw [hErr_rew ω]
            have t1 : ‖(((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j))‖ ≤
                if j = i₀ then 4 * CF * C₀ * Ψ else 2 * CF * Ψ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have m1 := mul_le_mul (hF2_bd (X ω)) ((hY'_bd j norm_one (X ω)).2 hω) (abs_nonneg _)
                (by linarith only [hCF])
              have m2 := mul_le_mul m1 (hGab_good ω hω) (norm_nonneg _) (by positivity)
              split_ifs at m2 ⊢
              · linarith only [m2, show CF * (2 * Ψ) * (2 * C₀) = 4 * CF * C₀ * Ψ by ring]
              · linarith only [m2, show CF * (2 * Ψ) * Ψ = 2 * CF * Ψ ^ 2 by ring]
            have t2 := (hdiag_diff_bd ω).2 hω
            have t3 := (hcross_bd ω).2 hω
            have hsum_le : ∀ a b c : ℝ,
                a ≤ (if j = i₀ then 4 * CF * C₀ * Ψ else 2 * CF * Ψ ^ 2) →
                b ≤ CF * Ψ ^ 2 →
                c ≤ (if j = i₀ then 2 * CF * C₀ * Ψ else CF * Ψ ^ 2) →
                a + b + c ≤ Egood := by
              intro a b c ha hb hc; dsimp only [Egood]; split_ifs at ha hc ⊢
              · have hΨsq : CF * Ψ ^ 2 ≤ CF * C₀ * Ψ := by
                  have h1 := mul_le_mul_of_nonneg_right (show Ψ ≤ C₀ by linarith only [hΨC, hΨ])
                    hΨ.le
                  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCF])
                  linarith only [h2, sq Ψ]
                linarith only [ha, hb, hc, hΨsq, hCFC0Ψ_nn]
              · linarith only [ha, hb, hc, hCFΨ2_nn]
            exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
              (hsum_le _ _ _ t1 t2 t3)
          · intro ω
            rw [hErr_rew ω]
            have t1 : ‖(((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j))‖ ≤ 4 * CF * M ^ 2 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              have m1 := mul_le_mul (hF2_bd (X ω)) (hY'_bd j norm_one (X ω)).1 (abs_nonneg _)
                (by linarith only [hCF])
              have m2 := mul_le_mul m1 (hM_le (X ω) (aF j) (bF j)).2.2 (norm_nonneg _)
                (by positivity)
              linarith only [m2, show CF * (4 * M) * M = 4 * CF * M ^ 2 by ring]
            have t2 := (hdiag_diff_bd ω).1
            have t3 := (hcross_bd ω).1
            refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
            linarith only [t1, t2, t3, hMsq, hCFMC0M_nn]
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, show ‖((n : ℝ)⁻¹ : ℂ)‖ = (n : ℝ)⁻¹ by simp]
        have hst_nn : 0 ≤ Mloc * (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
            (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail := by
          have hμ1 := (hmom 1 le_rfl).1; have hμ3 := (hmom 3 (by omega)).1
          have hμ1q := (hmom (1 + q) (by omega)).1; have hμ3q := (hmom (3 + q) (by omega)).1
          dsimp only [Mloc, tail]; split_ifs <;> positivity
        have hErr_s := mul_le_mul_of_nonneg_left hErr_bd (inv_nonneg.mpr hn0.le)
        linarith only [hst, hst_nn, hErr_s]
      · -- Complex ensemble: `Re ⊥ Im`, `κ₂(re) = κ₂(im) = (2n)⁻¹`, cross-term cancels!
        have ⟨hre_im, hsq_eq⟩ := hcplx j μ₀
        have ⟨hκre, hκim⟩ := hZ_stats.2.2.2 hsq_eq
        have ⟨hindRe, hindIm⟩ := indepFun_zeroEntryRe_re_and_zeroEntryIm_im hmeas hind j μ₀ hre_im
        have hκle : (2 * (n : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ :=
          inv_anti₀ hn0 (by linarith only [hn0])
        have hstRe := hstep_u j (aF j) (bF j) hab_inl norm_one
          (fun ω ↦ Matrix.zeroEntryRe (X ω) j μ₀) (fun ω ↦ (X ω j μ₀).re)
          hRre_aem hSre_aem hindRe hZ_stats.1 (hκre ▸ hκle)
          (fun ω ↦ Matrix.singleEntryUpdate_zeroEntryRe (X ω) j μ₀)
          (fun ω ↦ Matrix.zeroEntryRe_eq_singleEntryUpdate_neg (X ω) j μ₀)
          (fun ω ↦ Complex.abs_re_le_norm _)
        have hstIm := hstep_u j (aF j) (bF j) hab_inl Complex.norm_I
          (fun ω ↦ Matrix.zeroEntryIm (X ω) j μ₀) (fun ω ↦ (X ω j μ₀).im)
          hRim_aem hSim_aem hindIm hZ_stats.2.1 (hκim ▸ hκle)
          (fun ω ↦ Matrix.singleEntryUpdate_zeroEntryIm (X ω) j μ₀)
          (fun ω ↦ Matrix.zeroEntryIm_eq_singleEntryUpdate_neg (X ω) j μ₀)
          (fun ω ↦ Complex.abs_im_le_norm _)
        rw [hMloc_eq, hκre, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hstRe
        rw [hMloc_eq, hκim, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hstIm
        set Y'₁ : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦
          iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
            (Matrix.singleEntryUpdate A j μ₀ 1 t) E₁ E₂ η) 0
        set Y'ᵢ : Matrix (Fin p) (Fin n) ℂ → ℝ := fun A ↦
          iteratedDeriv 1 (fun t ↦ Matrix.resolventEdgeIntegral
            (Matrix.singleEntryUpdate A j μ₀ I t) E₁ E₂ η) 0
        set G'₁ : Matrix (Fin p) (Fin n) ℂ → ℂ := fun A ↦
          -(1 * Matrix.linearizedResolvent A w (aF j) (Sum.inl j) *
              Matrix.linearizedResolvent A w (Sum.inr μ₀) (bF j) +
            conj (1 : ℂ) * Matrix.linearizedResolvent A w (aF j) (Sum.inr μ₀) *
              Matrix.linearizedResolvent A w (Sum.inl j) (bF j))
        set G'ᵢ : Matrix (Fin p) (Fin n) ℂ → ℂ := fun A ↦
          -(I * Matrix.linearizedResolvent A w (aF j) (Sum.inl j) *
              Matrix.linearizedResolvent A w (Sum.inr μ₀) (bF j) +
            conj (I : ℂ) * Matrix.linearizedResolvent A w (aF j) (Sum.inr μ₀) *
              Matrix.linearizedResolvent A w (Sum.inl j) (bF j))
        set ErrC : Ω → ℂ := fun ω ↦
          ((1 / 2 : ℂ) * (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
              σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ)) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) -
          ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
            ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
              Matrix.linearizedResolvent (X ω) w targ.1 targ.2)
        have hG'_combo' : ∀ ω, ((2 * (n : ℝ))⁻¹ : ℂ) * (G'₁ (X ω) + σc * G'ᵢ (X ω)) =
            -((n : ℝ)⁻¹ : ℂ) * (Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) *
              Matrix.linearizedResolvent (X ω) w targ.1 targ.2) := fun ω ↦ by
          have hhalf : ((2 * (n : ℝ))⁻¹ : ℂ) = ((n : ℝ)⁻¹ : ℂ) / 2 := by push_cast; field_simp
          rw [hhalf]
          cases isLeft <;>
          · dsimp only [G'₁, G'ᵢ, σc, targ, aF, bF]
            simp only [Bool.false_eq_true, ↓reduceIte, map_one, Complex.conj_I, one_mul]
            ring_nf
            simp only [Complex.I_sq]
            ring
        have hsplitC : ∫ ω, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P +
            ((n : ℝ)⁻¹ : ℂ) * m * Itarg =
            (∫ ω, ((X ω j μ₀).re : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P -
              ((2 * (n : ℝ))⁻¹ : ℂ) * ∫ ω,
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω)) ∂P) +
            σc * (∫ ω, ((X ω j μ₀).im : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P -
              ((2 * (n : ℝ))⁻¹ : ℂ) * ∫ ω,
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'ᵢ (X ω)) ∂P) +
            ((n : ℝ)⁻¹ : ℂ) * ∫ ω, ErrC ω ∂P := by
          have hintRe_S := hRS_int j (fun ω ↦ (X ω j μ₀).re) (aF j) (bF j) hSre_aem
            (fun ω ↦ Complex.abs_re_le_norm _)
          have hintIm_S := hRS_int j (fun ω ↦ (X ω j μ₀).im) (aF j) (bF j) hSim_aem
            (fun ω ↦ Complex.abs_im_le_norm _)
          have hint1 := hF2Y'G_int j norm_one (aF j) (bF j)
          have hint1i := hF2Y'G_int j Complex.norm_I (aF j) (bF j)
          have hint2 : Integrable (fun ω ↦ ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              G'₁ (X ω)) P := by
            refine ((hFGG_int (aF j) (Sum.inl j) (Sum.inr μ₀) (bF j)).add
              (hFGG_int (aF j) (Sum.inr μ₀) (Sum.inl j) (bF j))).neg.congr
              (Eventually.of_forall fun ω ↦ ?_)
            dsimp only [Pi.neg_apply, Pi.add_apply, G'₁]; simp only [map_one, one_mul]; ring
          have hint2i : Integrable (fun ω ↦ ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              G'ᵢ (X ω)) P := by
            refine (((hFGG_int (aF j) (Sum.inl j) (Sum.inr μ₀) (bF j)).const_mul I).add
              ((hFGG_int (aF j) (Sum.inr μ₀) (Sum.inl j) (bF j)).const_mul (-I))).neg.congr
              (Eventually.of_forall fun ω ↦ ?_)
            dsimp only [Pi.neg_apply, Pi.add_apply, G'ᵢ]; simp only [Complex.conj_I]; ring
          have hintA : Integrable (fun ω ↦ ((2 * (n : ℝ))⁻¹ : ℂ) *
              (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω))) P :=
            (hint1.add hint2).const_mul _
          have hintB : Integrable (fun ω ↦ σc * (((2 * (n : ℝ))⁻¹ : ℂ) *
              (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'ᵢ (X ω)))) P :=
            ((hint1i.add hint2i).const_mul _).const_mul _
          have hintC : Integrable (fun ω ↦ ((n : ℝ)⁻¹ : ℂ) *
              (m * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w targ.1 targ.2))) P :=
            ((hFG_int targ.1 targ.2).const_mul m).const_mul _
          have hcoeff_int : ∫ ω, coeff j ω * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
              Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P =
              ∫ ω, ((X ω j μ₀).re : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P +
              σc * ∫ ω, ((X ω j μ₀).im : ℂ) * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) ∂P := by
            rw [← integral_const_mul σc, ← integral_add hintRe_S (hintIm_S.const_mul σc)]
            congr 1; ext ω; rw [hcoeff_eq j ω]; ring
          have hErrC_eq : ((n : ℝ)⁻¹ : ℂ) * ∫ ω, ErrC ω ∂P =
              ((2 * (n : ℝ))⁻¹ : ℂ) * ∫ ω,
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω)) ∂P +
              σc * (((2 * (n : ℝ))⁻¹ : ℂ) * ∫ ω,
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'ᵢ (X ω)) ∂P) +
              ((n : ℝ)⁻¹ : ℂ) * m * Itarg := by
            have hIt : ((n : ℝ)⁻¹ : ℂ) * m * Itarg =
                ∫ ω, ((n : ℝ)⁻¹ : ℂ) * (m * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                  Matrix.linearizedResolvent (X ω) w targ.1 targ.2)) ∂P := by
              rw [integral_const_mul, integral_const_mul]; ring
            have hintAB : Integrable (fun ω ↦
                ((2 * (n : ℝ))⁻¹ : ℂ) *
                  (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                      Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                    ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'₁ (X ω)) +
                σc * (((2 * (n : ℝ))⁻¹ : ℂ) *
                  (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ) *
                      Matrix.linearizedResolvent (X ω) w (aF j) (bF j) +
                    ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) * G'ᵢ (X ω)))) P :=
              hintA.add hintB
            rw [← integral_const_mul ((n : ℝ)⁻¹ : ℂ),
              ← integral_const_mul ((2 * (n : ℝ))⁻¹ : ℂ),
              ← integral_const_mul ((2 * (n : ℝ))⁻¹ : ℂ),
              ← integral_const_mul σc, hIt,
              ← integral_add hintA hintB, ← integral_add hintAB hintC]
            congr 1; ext ω
            have hhalf : ((2 * (n : ℝ))⁻¹ : ℂ) = ((n : ℝ)⁻¹ : ℂ) * (1 / 2 : ℂ) := by
              push_cast; field_simp
            have hg := hG'_combo' ω
            dsimp only [ErrC]
            calc ((n : ℝ)⁻¹ : ℂ) *
                  ((1 / 2 : ℂ) * (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                      σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ)) *
                    Matrix.linearizedResolvent (X ω) w (aF j) (bF j) -
                    ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                      ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
                        Matrix.linearizedResolvent (X ω) w targ.1 targ.2))
                = ((2 * (n : ℝ))⁻¹ : ℂ) *
                    (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) *
                      Matrix.linearizedResolvent (X ω) w (aF j) (bF j)) +
                  σc * (((2 * (n : ℝ))⁻¹ : ℂ) *
                    (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ) *
                      Matrix.linearizedResolvent (X ω) w (aF j) (bF j))) +
                  ((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                    (-((n : ℝ)⁻¹ : ℂ) *
                      (Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) *
                        Matrix.linearizedResolvent (X ω) w targ.1 targ.2)) +
                  ((n : ℝ)⁻¹ : ℂ) * (m * (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                    Matrix.linearizedResolvent (X ω) w targ.1 targ.2)) := by
                  rw [hhalf]; ring
              _ = _ := by rw [← hg]; ring
          rw [hcoeff_int, hErrC_eq]; ring
        have hσ_norm : ‖σc‖ = 1 := by cases isLeft <;> simp [σc]
        have hErrC_bd : ‖∫ ω, ErrC ω ∂P‖ ≤ Egood + pBad * (12 * CF * (M + C₀) * M) := by
          refine norm_integral_split_good_bad hGood_meas ?_ (by dsimp only [Egood]; split_ifs <;>
            positivity) ?_ (by positivity) hpBad'
          · intro ω hω
            dsimp only [ErrC]
            have h12 : ‖(1 / 2 : ℂ) *
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                  σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ))‖ ≤
                2 * CF * Ψ := by
              rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
              refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
              rw [norm_mul, hσ_norm, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
              have m1 := mul_le_mul (hF2_bd (X ω)) ((hY'_bd j norm_one (X ω)).2 hω) (abs_nonneg _)
                (by linarith only [hCF])
              have m2 := mul_le_mul (hF2_bd (X ω)) ((hY'_bd j Complex.norm_I (X ω)).2 hω)
                (abs_nonneg _) (by linarith only [hCF])
              linarith only [m1, m2]
            have t1 : ‖(1 / 2 : ℂ) *
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                  σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ)) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)‖ ≤
                if j = i₀ then 4 * CF * C₀ * Ψ else 2 * CF * Ψ ^ 2 := by
              rw [norm_mul]
              have m1 := mul_le_mul h12 (hGab_good ω hω) (norm_nonneg _) (by positivity)
              split_ifs at m1 ⊢
              · linarith only [m1, show 2 * CF * Ψ * (2 * C₀) = 4 * CF * C₀ * Ψ by ring]
              · linarith only [m1, show 2 * CF * Ψ * Ψ = 2 * CF * Ψ ^ 2 by ring]
            have t2 := (hdiag_diff_bd ω).2 hω
            have htri := norm_sub_le
              ((1 / 2 : ℂ) * (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ)) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j))
              (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
                  Matrix.linearizedResolvent (X ω) w targ.1 targ.2))
            dsimp only [Egood]
            split_ifs at t1 ⊢
            · have hΨsq : CF * Ψ ^ 2 ≤ CF * C₀ * Ψ := by
                have h1 := mul_le_mul_of_nonneg_right (show Ψ ≤ C₀ by linarith only [hΨC, hΨ])
                  hΨ.le
                have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hCF])
                linarith only [h2, sq Ψ]
              linarith only [htri, t1, t2, hΨsq, hCFC0Ψ_nn]
            · linarith only [htri, t1, t2, hCFΨ2_nn]
          · intro ω
            dsimp only [ErrC]
            have h12 : ‖(1 / 2 : ℂ) *
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                  σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ))‖ ≤
                4 * CF * M := by
              rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
              refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
              rw [norm_mul, hσ_norm, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
              have m1 := mul_le_mul (hF2_bd (X ω)) (hY'_bd j norm_one (X ω)).1 (abs_nonneg _)
                (by linarith only [hCF])
              have m2 := mul_le_mul (hF2_bd (X ω)) (hY'_bd j Complex.norm_I (X ω)).1
                (abs_nonneg _) (by linarith only [hCF])
              linarith only [m1, m2]
            have t1 : ‖(1 / 2 : ℂ) *
                (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                  σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ)) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j)‖ ≤ 4 * CF * M ^ 2 := by
              rw [norm_mul]
              have m1 := mul_le_mul h12 (hM_le (X ω) (aF j) (bF j)).2.2 (norm_nonneg _)
                (by positivity)
              linarith only [m1, show 4 * CF * M * M = 4 * CF * M ^ 2 by ring]
            have t2 := (hdiag_diff_bd ω).1
            have htri := norm_sub_le
              ((1 / 2 : ℂ) * (((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'₁ (X ω) : ℝ) : ℂ) +
                σc * ((iteratedDeriv 2 bbpECutoff (Y (X ω)) * Y'ᵢ (X ω) : ℝ) : ℂ)) *
                Matrix.linearizedResolvent (X ω) w (aF j) (bF j))
              (((deriv bbpECutoff (Y (X ω)) : ℝ) : ℂ) *
                ((Matrix.linearizedResolvent (X ω) w (Sum.inl j) (Sum.inl j) - m) *
                  Matrix.linearizedResolvent (X ω) w targ.1 targ.2))
            linarith only [htri, t1, t2, hMsq, hCFMC0M_nn]
        rw [hsplitC]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        rw [norm_mul, hσ_norm, one_mul, norm_mul,
          show ‖((n : ℝ)⁻¹ : ℂ)‖ = (n : ℝ)⁻¹ by simp]
        have hErr_s := mul_le_mul_of_nonneg_left hErrC_bd (inv_nonneg.mpr hn0.le)
        linarith only [hstRe, hstIm, hErr_s]
    -- Sum `hnorm_j` over all `j : Fin p` and divide by `1 + γn * m`.
    have hsum_bd : ‖(1 + (γn : ℂ) * m) * Itarg‖ ≤
        4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
            (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
          tail) +
        4 * (8000 * CF * C₀ ^ 3 *
            (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
          tail) +
        γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
        (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)) := by
      rw [hsum_id]
      refine (norm_sum_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ hnorm_j j).trans ?_
      set Doff : ℝ := 4 * (1600 * CF * C₀ ^ 2 * Ψ *
          (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
        tail) + (n : ℝ)⁻¹ * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M))
      set Ddiag : ℝ := 4 * (8000 * CF * C₀ ^ 3 *
          (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
        tail) + (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M))
      have hDoff_nn : 0 ≤ Doff := by
        have hμ1 := (hmom 1 le_rfl).1; have hμ3 := (hmom 3 (by omega)).1
        have hμ1q := (hmom (1 + q) (by omega)).1; have hμ3q := (hmom (3 + q) (by omega)).1
        dsimp only [Doff, tail]; positivity
      have hle_sum : ∀ j : Fin p,
          (4 * ((if j = i₀ then 8000 * CF * C₀ ^ 3 else 1600 * CF * C₀ ^ 2 * Ψ) *
              (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 +
                (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) + tail) +
            (n : ℝ)⁻¹ * ((if j = i₀ then 20 * CF * C₀ * Ψ else 10 * CF * Ψ ^ 2) +
              pBad * (12 * CF * (M + C₀) * M))) ≤
          Doff + if j = i₀ then Ddiag else 0 := fun j ↦ by
        by_cases hji : j = i₀
        · simp only [hji, ↓reduceIte]; dsimp only [Ddiag]; linarith only [hDoff_nn]
        · simp only [hji, ↓reduceIte, add_zero]; rfl
      refine (Finset.sum_le_sum fun j _ ↦ hle_sum j).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hγ_eq : (p : ℝ) * (n : ℝ)⁻¹ = γn := by simp [γn, div_eq_mul_inv]
      dsimp only [Doff, Ddiag]
      have hrew : (p : ℝ) * (4 * (1600 * CF * C₀ ^ 2 * Ψ *
            (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
            tail) + (n : ℝ)⁻¹ * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M))) +
          (4 * (8000 * CF * C₀ ^ 3 *
            (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
            tail) + (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M))) =
          4 * (p : ℝ) * (1600 * CF * C₀ ^ 2 * Ψ *
            (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
            tail) +
          4 * (8000 * CF * C₀ ^ 3 *
            (μ 3 * (n : ℝ) ^ (-(3 : ℝ) / 2) / 2 + (n : ℝ)⁻¹ * (μ 1 * (n : ℝ) ^ (-(1 : ℝ) / 2))) +
            tail) +
          γn * (10 * CF * Ψ ^ 2 + pBad * (12 * CF * (M + C₀) * M)) +
          (n : ℝ)⁻¹ * (20 * CF * C₀ * Ψ + pBad * (12 * CF * (M + C₀) * M)) := by
        rw [← hγ_eq]; ring
      exact le_of_eq hrew
    have hIt_eq : Itarg = (1 + (γn : ℂ) * m)⁻¹ * ((1 + (γn : ℂ) * m) * Itarg) := by
      rw [← mul_assoc, inv_mul_cancel₀ hinv.1, one_mul]
    rw [hIt_eq, norm_mul]
    exact mul_le_mul hinv.2 hsum_bd (norm_nonneg _) (by positivity)
  exact ⟨hsolve false, hsolve true⟩

end FirstOrderSteinBound

end ProbabilityTheory
