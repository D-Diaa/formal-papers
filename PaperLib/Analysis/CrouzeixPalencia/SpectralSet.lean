module

public import PaperLib.Analysis.CrouzeixPalencia.ConvexExhaustion
public import PaperLib.Analysis.CrouzeixPalencia.OperatorDoubleLayer

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Crouzeix--Palencia `(1 + √2)`-Spectral-Set Theorem

Proves the Crouzeix--Palencia `(1 + √2)`-spectral-set bound on smooth convex domains and
arbitrary open neighborhoods of `closure A.numericalRange`, together with `2 ≤ Q ≤ 1 + √2`.

## Main declarations

- `Complex.SmoothConvexBoundary.norm_evalOnOpen_le`.
- `Complex.universalCrouzeixConst_mem_Icc`.
- `ContinuousLinearMap.norm_evalOnOpen_le_crouzeixPalencia`.
- `ContinuousLinearMap.norm_aeval_le_crouzeixPalencia`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Real Interval InnerProductSpace

namespace ContinuousLinearMap

section FunctionalCalculusLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Holomorphic functional calculus depends only on the values of `f` on `Ω`. -/
theorem evalOnOpen_congr (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω) (hfg : Set.EqOn f g Ω) :
    A.evalOnOpen hΩ hA f hf = A.evalOnOpen hΩ hA g hg := by
  rw [evalOnOpen_def, evalOnOpen_def]
  congr 1
  apply Subtype.ext; ext ⟨z, hz⟩
  simp only [TauCeti.HolomorphicFunctions.of_apply]
  exact hfg hz

/-- Domain-restriction invariance of `evalOnOpen`: shrinking the open neighborhood around
$\overline{W(A)}$ preserves $f(A)$. -/
theorem evalOnOpen_restrict (A : H →L[ℂ] H) {V U : Set ℂ} (hV : IsOpen V) (hU : IsOpen U)
    (hVU : V ⊆ U) (hA : closure A.numericalRange ⊆ V) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    A.evalOnOpen hV hA f (hf.mono hVU) =
      A.evalOnOpen hU (hA.trans hVU) f hf := by
  rw [evalOnOpen_def, evalOnOpen_def]
  have hres : TauCeti.HolomorphicFunctions.restrict (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) hVU
      (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf) =
      TauCeti.HolomorphicFunctions.of ⟨V, hV⟩ f (hf.mono hVU) :=
    TauCeti.HolomorphicFunctions.restrict_of hVU f hf
  rw [← hres]
  exact TauCeti.holomorphicCalculusOn_restrict A
    (A.spectrum_subset_closure_numericalRange.trans hA)
    hVU (TauCeti.HolomorphicFunctions.of ⟨U, hU⟩ f hf)

/-- Right-inverse identity `f(A) (f⁻¹)(A) = 1` for nowhere-vanishing holomorphic `f`. -/
theorem evalOnOpen_mul_inv_eq_one (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hne : ∀ z ∈ Ω, f z ≠ 0) :
    A.evalOnOpen hΩ hA f hf * A.evalOnOpen hΩ hA (fun z ↦ (f z)⁻¹) (hf.inv hne) = 1 := by
  rw [← A.evalOnOpen_mul hΩ hA hf (g := fun z ↦ (f z)⁻¹) (hf.inv hne),
    A.evalOnOpen_congr hΩ hA _ (differentiableOn_const 1)
      (fun z hz ↦ mul_inv_cancel₀ (hne z hz)),
    A.evalOnOpen_one]

/-- Left-inverse identity `(f⁻¹)(A) f(A) = 1` for nowhere-vanishing holomorphic `f`. -/
theorem evalOnOpen_inv_mul_eq_one (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hne : ∀ z ∈ Ω, f z ≠ 0) :
    A.evalOnOpen hΩ hA (fun z ↦ (f z)⁻¹) (hf.inv hne) * A.evalOnOpen hΩ hA f hf = 1 := by
  rw [← A.evalOnOpen_mul hΩ hA (f := fun z ↦ (f z)⁻¹) (hf.inv hne) hf,
    A.evalOnOpen_congr hΩ hA _ (differentiableOn_const 1)
      (fun z hz ↦ inv_mul_cancel₀ (hne z hz)),
    A.evalOnOpen_one]

/-- If holomorphic `f` has no zeros on `Ω`, then `f(A)` is an invertible operator. -/
theorem isUnit_evalOnOpen_of_forall_ne_zero (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hne : ∀ z ∈ Ω, f z ≠ 0) :
    IsUnit (A.evalOnOpen hΩ hA f hf) :=
  ⟨⟨A.evalOnOpen hΩ hA f hf, A.evalOnOpen hΩ hA (fun z ↦ (f z)⁻¹) (hf.inv hne),
    A.evalOnOpen_mul_inv_eq_one hΩ hA hf hne, A.evalOnOpen_inv_mul_eq_one hΩ hA hf hne⟩, rfl⟩

/-- **Singularity of $\|T\|^2 I - T^* T$**: for every bounded operator
$T : H \toL[\mathbb{C}] H$ with $0 < \|T\|$, the operator $\|T\|^2 I - T^* T$ is not invertible in
$B(H)$. -/
theorem not_isUnit_norm_sq_smul_one_sub_adjoint_mul_self {T : H →L[ℂ] H} (hT : 0 < ‖T‖) :
    ¬IsUnit (((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T.adjoint * T) := by
  intro hu
  let u : (H →L[ℂ] H)ˣ := hu.unit
  have hu_val : (u : H →L[ℂ] H) = ((‖T‖ ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T.adjoint * T :=
    hu.unit_spec.symm
  let M : ℝ := max ‖(↑u⁻¹ : H →L[ℂ] H)‖ 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  let lam : ℝ := ‖T‖
  have hlam_pos : 0 < lam := hT
  let ε : ℝ := min (lam / 2) ((1 / (2 * M)) ^ 2 / (2 * lam ^ 3))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ lam / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 / (2 * M)) ^ 2 / (2 * lam ^ 3) := min_le_right _ _
  obtain ⟨x, hx_lt1, hx_gt⟩ := T.exists_lt_apply_of_lt_opNorm (show lam - ε < ‖T‖ by linarith)
  have hTx_pos : 0 < ‖T x‖ := lt_of_lt_of_le (by linarith) hx_gt.le
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hTx_pos
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let y : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hy_norm : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      inv_mul_cancel₀ hx_pos.ne']
  have hTy_gt : lam - ε < ‖T y‖ := by
    dsimp only [y]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)]
    have h1 : 1 < ‖x‖⁻¹ := (one_lt_inv₀ hx_pos).mpr hx_lt1
    nlinarith
  have hTy_le : ‖T y‖ ≤ lam := by simpa [hy_norm, lam] using T.le_opNorm y
  let L : H →L[ℂ] H := ((lam ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T.adjoint * T
  have hLy_sq : ‖L y‖ ^ 2 ≤ lam ^ 2 * (lam ^ 2 - ‖T y‖ ^ 2) := by
    have hLy_eq : L y = ((lam ^ 2 : ℝ) : ℂ) • y - T.adjoint (T y) := by
      dsimp only [L]
      rw [sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp]
    rw [hLy_eq, @norm_sub_sq ℂ H _ _ _]
    have ht1 : ‖((lam ^ 2 : ℝ) : ℂ) • y‖ ^ 2 = lam ^ 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hy_norm,
        mul_one]
      ring
    have ht2 : RCLike.re ⟪((lam ^ 2 : ℝ) : ℂ) • y, T.adjoint (T y)⟫_ℂ = lam ^ 2 * ‖T y‖ ^ 2 := by
      rw [inner_smul_left, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, Complex.conj_ofReal]
    have ht3 : ‖T.adjoint (T y)‖ ^ 2 ≤ lam ^ 2 * ‖T y‖ ^ 2 := by
      have hle : ‖T.adjoint (T y)‖ ≤ lam * ‖T y‖ := by
        simpa [ContinuousLinearMap.adjoint.norm_map T, lam] using T.adjoint.le_opNorm (T y)
      nlinarith [norm_nonneg (T.adjoint (T y))]
    linarith
  have hLy_lt : ‖L y‖ < 1 / (2 * M) := by
    have hdiff_lt : lam ^ 2 - ‖T y‖ ^ 2 < 2 * lam * ε := by
      have hsq_gt : (lam - ε) ^ 2 < ‖T y‖ ^ 2 := by nlinarith
      nlinarith
    have h2lam3 : 2 * lam ^ 3 * ε ≤ (1 / (2 * M)) ^ 2 :=
      (le_div_iff₀' (by positivity : 0 < 2 * lam ^ 3)).mp hε_le2
    have hsq_lt : ‖L y‖ ^ 2 < (1 / (2 * M)) ^ 2 := by
      calc ‖L y‖ ^ 2 ≤ lam ^ 2 * (lam ^ 2 - ‖T y‖ ^ 2) := hLy_sq
        _ < lam ^ 2 * (2 * lam * ε) := mul_lt_mul_of_pos_left hdiff_lt (by positivity)
        _ = 2 * lam ^ 3 * ε := by ring
        _ ≤ (1 / (2 * M)) ^ 2 := h2lam3
    have hpos_rhs : 0 < 1 / (2 * M) := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 hpos_rhs.le hsq_lt
  have hy_inv : y = (↑u⁻¹ : H →L[ℂ] H) (L y) := by
    have hmul : (↑u⁻¹ : H →L[ℂ] H) * L = 1 := by
      have hL_u : L = (u : H →L[ℂ] H) := hu_val.symm
      rw [hL_u]; exact Units.inv_mul u
    calc y = (1 : H →L[ℂ] H) y := rfl
      _ = ((↑u⁻¹ : H →L[ℂ] H) * L) y := by rw [hmul]
      _ = (↑u⁻¹ : H →L[ℂ] H) (L y) := rfl
  have h1_le : (1 : ℝ) ≤ M * ‖L y‖ := by
    calc (1 : ℝ) = ‖y‖ := hy_norm.symm
      _ = ‖(↑u⁻¹ : H →L[ℂ] H) (L y)‖ := by conv_lhs => rw [hy_inv]
      _ ≤ ‖(↑u⁻¹ : H →L[ℂ] H)‖ * ‖L y‖ := (↑u⁻¹ : H →L[ℂ] H).le_opNorm (L y)
      _ ≤ M * ‖L y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hprod_lt : M * ‖L y‖ < 1 / 2 := by
    calc M * ‖L y‖ < M * (1 / (2 * M)) := mul_lt_mul_of_pos_left hLy_lt hM_pos
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  linarith

end FunctionalCalculusLemmas

end ContinuousLinearMap

namespace Complex

namespace SmoothConvexBoundary

section Theorem3Smooth

variable {Ω : Set ℂ} (B : SmoothConvexBoundary Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A priori Riesz–Dunford boundedness of the fixed-operator Crouzeix set on a smooth bounded convex
domain. -/
theorem bddAbove_operatorCrouzeixSet {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω) :
    BddAbove {r : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
      uniformNormOn f (closure Ω) = 1 ∧
        r = ‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖} := by
  have hres_cont := B.continuous_resolvent_param hA
  obtain ⟨R_res, hR_res⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := B.arcLength)).exists_bound_of_continuousOn
      (continuous_norm.comp hres_cont).continuousOn
  let R₀ : ℝ := max R_res 0
  refine ⟨(2 * Real.pi)⁻¹ * (B.arcLength * R₀), ?_⟩
  rintro r ⟨f, hf, hsup1, rfl⟩
  rw [← B.operatorCauchy_eq_evalOnOpen hA hf, B.operatorCauchy_def, norm_smul]
  have h2pi_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [h2pi_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
    B.isBounded_domain.isCompact_closure.bddAbove_image
      (continuous_norm.comp_continuousOn hf.continuousOn)
  have hint_le : ‖∫ s in (0 : ℝ)..B.arcLength,
      (f (B.param s) * deriv B.param s) • resolvent A (B.param s)‖ ≤
      R₀ * |B.arcLength - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le B.arcLength_pos.le] at hs
    have hs_cc : s ∈ Icc 0 B.arcLength := ⟨hs.1.le, hs.2⟩
    rw [norm_smul, norm_mul, B.norm_deriv_param s, mul_one]
    have hf_le : ‖f (B.param s)‖ ≤ 1 := by
      have h := le_csSup hbdd_cl (mem_image_of_mem _ (B.param_mem_closure s))
      rwa [← uniformNormOn_def, hsup1] at h
    have hr_le : ‖resolvent A (B.param s)‖ ≤ R₀ := by
      have h := hR_res s hs_cc
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_norm] at h
      exact h.trans (le_max_left _ _)
    calc ‖f (B.param s)‖ * ‖resolvent A (B.param s)‖
        ≤ 1 * R₀ := mul_le_mul hf_le hr_le (norm_nonneg _) zero_le_one
      _ = R₀ := one_mul R₀
  rw [sub_zero, abs_of_pos B.arcLength_pos] at hint_le
  linarith

/-- On a smooth bounded convex domain, `‖f(A)‖ ≤ C(Ω, A) · uniformNormOn f (closure Ω)`. -/
theorem norm_evalOnOpen_le_operatorCrouzeixConst {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    ‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖ ≤
      A.operatorCrouzeixConst Ω B.isOpen_domain hA * uniformNormOn f (closure Ω) := by
  have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
    B.isBounded_domain.isCompact_closure.bddAbove_image
      (continuous_norm.comp_continuousOn hf.continuousOn)
  have hM_nn : 0 ≤ uniformNormOn f (closure Ω) := by
    obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
    exact (norm_nonneg (f z₀)).trans
      (by simpa [uniformNormOn_def] using
        le_csSup hbdd_cl (mem_image_of_mem _ (subset_closure hz₀)))
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hf0 : Set.EqOn f (fun _ ↦ 0) Ω := fun z hz ↦ by
      have hle : ‖f z‖ ≤ uniformNormOn f (closure Ω) := by
        simpa [uniformNormOn_def] using le_csSup hbdd_cl (mem_image_of_mem _ (subset_closure hz))
      exact norm_le_zero_iff.mp (hle.trans hM0.symm.le)
    rw [← hM0, mul_zero,
      A.evalOnOpen_congr B.isOpen_domain hA hf.differentiableOn (differentiableOn_const 0) hf0,
      A.evalOnOpen_const, zero_smul, norm_zero]
  · let M : ℝ := uniformNormOn f (closure Ω)
    let f₁ : ℂ → ℂ := fun z ↦ ((M⁻¹ : ℝ) : ℂ) * f z
    have hf₁ : DiffContOnCl ℂ f₁ Ω :=
      ⟨hf.differentiableOn.const_mul ((M⁻¹ : ℝ) : ℂ), continuousOn_const.mul hf.continuousOn⟩
    have hsup₁ : uniformNormOn f₁ (closure Ω) = 1 := by
      obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
      apply le_antisymm
      · rw [uniformNormOn_def]
        refine csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_
        rintro _ ⟨z, hz, rfl⟩
        dsimp only [f₁]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
        have hle : ‖f z‖ ≤ M := by
          simpa [M, uniformNormOn_def] using le_csSup hbdd_cl (mem_image_of_mem _ hz)
        exact (inv_mul_le_iff₀ hM_pos).mpr (by linarith)
      · have hbdd₁ : BddAbove ((fun z ↦ ‖f₁ z‖) '' closure Ω) :=
          B.isBounded_domain.isCompact_closure.bddAbove_image
            (continuous_norm.comp_continuousOn hf₁.continuousOn)
        have hM_le : M ≤ M * uniformNormOn f₁ (closure Ω) := by
          rw [uniformNormOn_def]
          refine csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_
          rintro _ ⟨z, hz, rfl⟩
          have h1 : ‖f₁ z‖ ≤ uniformNormOn f₁ (closure Ω) := by
            simpa [uniformNormOn_def] using le_csSup hbdd₁ (mem_image_of_mem _ hz)
          have hnorm_eq : ‖f z‖ = M * ‖f₁ z‖ := by
            dsimp only [f₁]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
              ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
          dsimp only
          rw [hnorm_eq]
          exact mul_le_mul_of_nonneg_left h1 hM_pos.le
        exact (le_mul_iff_one_le_right hM_pos).mp hM_le
    have hmem : ‖A.evalOnOpen B.isOpen_domain hA f₁ hf₁.differentiableOn‖ ∈
        {r : ℝ | ∃ (g : ℂ → ℂ) (hg : DiffContOnCl ℂ g Ω),
          uniformNormOn g (closure Ω) = 1 ∧
            r = ‖A.evalOnOpen B.isOpen_domain hA g hg.differentiableOn‖} :=
      ⟨f₁, hf₁, hsup₁, rfl⟩
    have hle_K : ‖A.evalOnOpen B.isOpen_domain hA f₁ hf₁.differentiableOn‖ ≤
        A.operatorCrouzeixConst Ω B.isOpen_domain hA :=
      le_csSup (B.bddAbove_operatorCrouzeixSet hA) hmem
    have heval_f₁ : A.evalOnOpen B.isOpen_domain hA f₁ hf₁.differentiableOn =
        ((M⁻¹ : ℝ) : ℂ) • A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn :=
      A.evalOnOpen_smul B.isOpen_domain hA _ hf.differentiableOn
    rw [heval_f₁, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hM_pos)] at hle_K
    rw [mul_comm]; exact (inv_mul_le_iff₀ hM_pos).mp hle_K

/-- Core Crouzeix–Palencia algebraic factorization inequality:
if $f \in \mathcal{A}(\Omega)$ has $\|f\|_\infty = 1$, $\lambda = \|f(A)\| > 0$,
$g = \text{conjugateCauchyExtension } f$, and $q(z) = \lambda^2 + f(z) g(z) \ne 0$ on
$\overline{\Omega}$, then $h(z) = f(z) / q(z)$ satisfies $1 \le 2 \|h(A)\|$. -/
theorem one_le_two_mul_norm_evalOnOpen_div_quad {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω)
    (hsup_f : uniformNormOn f (closure Ω) = 1)
    (hlam_pos : 0 < ‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖)
    (hq_ne : ∀ z ∈ closure Ω,
      ((‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖ ^ 2 : ℝ) : ℂ) +
        f z * B.conjugateCauchyExtension f z ≠ 0)
    (hh_diff : DifferentiableOn ℂ
      (fun z ↦ f z *
        ((((‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖ ^ 2 : ℝ) : ℂ) +
          f z * B.conjugateCauchyExtension f z))⁻¹) Ω) :
    1 ≤ 2 * ‖A.evalOnOpen B.isOpen_domain hA
      (fun z ↦ f z *
        ((((‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖ ^ 2 : ℝ) : ℂ) +
          f z * B.conjugateCauchyExtension f z))⁻¹) hh_diff‖ := by
  let T : H →L[ℂ] H := A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn
  let lam : ℝ := ‖T‖
  let g : ℂ → ℂ := B.conjugateCauchyExtension f
  have hg : DiffContOnCl ℂ g Ω := B.diffContOnCl_conjugateCauchyExtension hf
  let q : ℂ → ℂ := fun z ↦ ((lam ^ 2 : ℝ) : ℂ) + f z * g z
  have hq_diff : DiffContOnCl ℂ q Ω :=
    diffContOnCl_const.add ⟨hf.differentiableOn.mul hg.differentiableOn,
      hf.continuousOn.mul hg.continuousOn⟩
  let h : ℂ → ℂ := fun z ↦ f z * (q z)⁻¹
  have hh : DiffContOnCl ℂ h Ω :=
    ⟨hf.differentiableOn.mul
      (hq_diff.differentiableOn.inv fun z hz ↦ hq_ne z (subset_closure hz)),
      hf.continuousOn.mul (hq_diff.continuousOn.inv₀ hq_ne)⟩
  let Q_op := A.evalOnOpen B.isOpen_domain hA q hq_diff.differentiableOn
  let Q_inv := A.evalOnOpen B.isOpen_domain hA (fun z ↦ (q z)⁻¹)
    (hq_diff.differentiableOn.inv fun z hz ↦ hq_ne z (subset_closure hz))
  let G_op := A.evalOnOpen B.isOpen_domain hA g hg.differentiableOn
  let H_op := A.evalOnOpen B.isOpen_domain hA h hh.differentiableOn
  let S_op := B.symmetrizedCauchyOp f A
  have hQ_eq : Q_op = ((lam ^ 2 : ℝ) : ℂ) • 1 + T * G_op := by
    dsimp only [Q_op, T, G_op, q]
    rw [A.evalOnOpen_add B.isOpen_domain hA (f := fun _ ↦ ((lam ^ 2 : ℝ) : ℂ))
      (g := fun z ↦ f z * g z) (differentiableOn_const _)
      (hf.differentiableOn.mul hg.differentiableOn),
      A.evalOnOpen_const, A.evalOnOpen_mul B.isOpen_domain hA hf.differentiableOn
        hg.differentiableOn]
  have hQ_unit : IsUnit Q_op :=
    A.isUnit_evalOnOpen_of_forall_ne_zero B.isOpen_domain hA hq_diff.differentiableOn
      fun z hz ↦ hq_ne z (subset_closure hz)
  have hQinv_Q : Q_inv * Q_op = 1 :=
    A.evalOnOpen_inv_mul_eq_one B.isOpen_domain hA hq_diff.differentiableOn
      fun z hz ↦ hq_ne z (subset_closure hz)
  have hHQ : H_op * Q_op = T := by
    dsimp only [H_op, Q_op, T, h]
    rw [← A.evalOnOpen_mul B.isOpen_domain hA hh.differentiableOn hq_diff.differentiableOn]
    exact A.evalOnOpen_congr B.isOpen_domain hA _ hf.differentiableOn fun z hz ↦ by
      rw [mul_assoc, inv_mul_cancel₀ (hq_ne z (subset_closure hz)), mul_one]
  have hGH_eq : G_op * H_op = (T * G_op) * Q_inv := by
    dsimp only [G_op, H_op, T, Q_inv, h]
    rw [← A.evalOnOpen_mul B.isOpen_domain hA hg.differentiableOn hh.differentiableOn,
      ← A.evalOnOpen_mul B.isOpen_domain hA hf.differentiableOn hg.differentiableOn,
      ← A.evalOnOpen_mul B.isOpen_domain hA (f := fun z ↦ f z * g z)
        (hf.differentiableOn.mul hg.differentiableOn) (g := fun z ↦ (q z)⁻¹)
        (hq_diff.differentiableOn.inv fun z hz ↦ hq_ne z (subset_closure hz))]
    exact A.evalOnOpen_congr B.isOpen_domain hA _ _ fun _ _ ↦ by ring
  have hS_adj : S_op.adjoint = T.adjoint + G_op := by
    dsimp only [S_op, T, G_op]
    rw [B.symmetrizedCauchyOp_eq_evalOnOpen_add_adjoint hA hf, map_add,
      ContinuousLinearMap.adjoint_adjoint]
  have hfactor : (1 - S_op.adjoint * H_op) * Q_op =
      ((lam ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) - T.adjoint * T := by
    rw [sub_mul, one_mul, hS_adj, add_mul, add_mul, mul_assoc T.adjoint H_op Q_op, hHQ,
      hGH_eq, mul_assoc (T * G_op) Q_inv Q_op, hQinv_Q, mul_one, hQ_eq]
    abel
  have hnot_unit : ¬IsUnit (1 - S_op.adjoint * H_op) := fun hu1 ↦
    ContinuousLinearMap.not_isUnit_norm_sq_smul_one_sub_adjoint_mul_self hlam_pos
      (hfactor ▸ hu1.mul hQ_unit)
  have hnorm_ge1 : 1 ≤ ‖S_op.adjoint * H_op‖ := by
    by_contra hlt; rw [not_le] at hlt
    exact hnot_unit (isUnit_one_sub_of_norm_lt_one hlt)
  have hS_le2 : ‖S_op.adjoint‖ ≤ 2 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    calc ‖S_op‖ ≤ 2 * uniformNormOn f (frontier Ω) :=
          B.norm_symmetrizedCauchyOp_le hA (hf.continuousOn.mono frontier_subset_closure)
      _ = 2 * uniformNormOn f (closure Ω) := by
          rw [uniformNormOn_closure_eq_frontier B.isBounded_domain hf]
      _ = 2 := by rw [hsup_f, mul_one]
  calc (1 : ℝ) ≤ ‖S_op.adjoint * H_op‖ := hnorm_ge1
    _ ≤ ‖S_op.adjoint‖ * ‖H_op‖ := norm_mul_le _ _
    _ ≤ 2 * ‖H_op‖ := mul_le_mul_of_nonneg_right hS_le2 (norm_nonneg _)

/-- For every
smooth bounded convex domain $\Omega$ and bounded operator $A : H \toL[\mathbb{C}] H$ with
$\overline{W(A)} \subseteq \Omega$, $C(\Omega, A) \le 1 + \sqrt{2}$. -/
theorem operatorCrouzeixConst_le {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω) :
    A.operatorCrouzeixConst Ω B.isOpen_domain hA ≤ 1 + Real.sqrt 2 := by
  let S_set : Set ℝ := {r : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
    uniformNormOn f (closure Ω) = 1 ∧ r = ‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖}
  let K : ℝ := A.operatorCrouzeixConst Ω B.isOpen_domain hA
  have hsup1_const : uniformNormOn (fun _ : ℂ ↦ (1 : ℂ)) (closure Ω) = 1 := by
    obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
    rw [uniformNormOn_def]
    refine le_antisymm (csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_)
      (le_csSup ⟨1, by rintro _ ⟨_, _, rfl⟩; simp⟩ ⟨z₀, subset_closure hz₀, by simp⟩)
    rintro _ ⟨_, _, rfl⟩; simp
  have hmem1 : ‖A.evalOnOpen B.isOpen_domain hA (fun _ ↦ 1) (differentiableOn_const 1)‖ ∈
      S_set := ⟨fun _ ↦ 1, diffContOnCl_const, hsup1_const, rfl⟩
  have hS_ne : S_set.Nonempty := ⟨_, hmem1⟩
  have hK_nn : 0 ≤ K :=
    (norm_nonneg _).trans (le_csSup (B.bddAbove_operatorCrouzeixSet hA) hmem1)
  have hstep : ∀ r ∈ S_set, r ≤ Real.sqrt (2 * K + 1) := by
    rintro r ⟨f, hf, hsup_f, rfl⟩
    let T : H →L[ℂ] H := A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn
    let lam : ℝ := ‖T‖
    by_cases hlam1 : lam ≤ 1
    · calc lam ≤ 1 := hlam1
        _ = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * K + 1) := Real.sqrt_le_sqrt (by linarith)
    · rw [not_le] at hlam1
      let g : ℂ → ℂ := B.conjugateCauchyExtension f
      have hg : DiffContOnCl ℂ g Ω := B.diffContOnCl_conjugateCauchyExtension hf
      have hg_sup : uniformNormOn g (closure Ω) ≤ 1 :=
        (B.uniformNormOn_conjugateCauchyExtension_le hf).trans hsup_f.le
      have hbdd_f : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
        B.isBounded_domain.isCompact_closure.bddAbove_image
          (continuous_norm.comp_continuousOn hf.continuousOn)
      have hbdd_g : BddAbove ((fun z ↦ ‖g z‖) '' closure Ω) :=
        B.isBounded_domain.isCompact_closure.bddAbove_image
          (continuous_norm.comp_continuousOn hg.continuousOn)
      let q : ℂ → ℂ := fun z ↦ ((lam ^ 2 : ℝ) : ℂ) + f z * g z
      have hq_diff : DiffContOnCl ℂ q Ω :=
        diffContOnCl_const.add ⟨hf.differentiableOn.mul hg.differentiableOn,
          hf.continuousOn.mul hg.continuousOn⟩
      have hq_lower : ∀ z ∈ closure Ω, lam ^ 2 - 1 ≤ ‖q z‖ := by
        intro z hz
        have hf_z : ‖f z‖ ≤ 1 := by
          have hb := le_csSup hbdd_f (mem_image_of_mem _ hz)
          rwa [← uniformNormOn_def, hsup_f] at hb
        have hg_z : ‖g z‖ ≤ 1 := by
          have hb := le_csSup hbdd_g (mem_image_of_mem _ hz)
          rw [← uniformNormOn_def] at hb; exact hb.trans hg_sup
        have hfg_z : ‖f z * g z‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_mul hf_z hg_z (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        have htri := norm_sub_norm_le (((lam ^ 2 : ℝ) : ℂ)) (-(f z * g z))
        rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < lam ^ 2)] at htri
        change lam ^ 2 - 1 ≤ ‖((lam ^ 2 : ℝ) : ℂ) + f z * g z‖
        linarith
      have hq_ne : ∀ z ∈ closure Ω, q z ≠ 0 := fun z hz h0 ↦ by
        have hle := hq_lower z hz; rw [h0, norm_zero] at hle; nlinarith
      let h : ℂ → ℂ := fun z ↦ f z * (q z)⁻¹
      have hh : DiffContOnCl ℂ h Ω :=
        ⟨hf.differentiableOn.mul
          (hq_diff.differentiableOn.inv fun z hz ↦ hq_ne z (subset_closure hz)),
          hf.continuousOn.mul (hq_diff.continuousOn.inv₀ hq_ne)⟩
      have hh_sup : uniformNormOn h (closure Ω) ≤ 1 / (lam ^ 2 - 1) := by
        obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
        rw [uniformNormOn_def]
        refine csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_
        rintro _ ⟨z, hz, rfl⟩
        dsimp only [h]; rw [norm_mul, norm_inv]
        have hf_z : ‖f z‖ ≤ 1 := by
          have hb := le_csSup hbdd_f (mem_image_of_mem _ hz)
          rwa [← uniformNormOn_def, hsup_f] at hb
        have hpos_d : 0 < lam ^ 2 - 1 := by nlinarith
        calc ‖f z‖ * (‖q z‖)⁻¹
            ≤ 1 * (lam ^ 2 - 1)⁻¹ := mul_le_mul hf_z
              (inv_anti₀ hpos_d (hq_lower z hz)) (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
          _ = 1 / (lam ^ 2 - 1) := by ring
      have h1_le := B.one_le_two_mul_norm_evalOnOpen_div_quad hA hf hsup_f
        (lt_trans zero_lt_one hlam1) hq_ne hh.differentiableOn
      have hH_le : ‖A.evalOnOpen B.isOpen_domain hA h hh.differentiableOn‖ ≤
          K * (1 / (lam ^ 2 - 1)) :=
        (B.norm_evalOnOpen_le_operatorCrouzeixConst hA hh).trans
          (mul_le_mul_of_nonneg_left hh_sup hK_nn)
      have hpos_d : 0 < lam ^ 2 - 1 := by nlinarith
      have hlam_sq : lam ^ 2 ≤ 2 * K + 1 := by
        have h1_rhs : (1 : ℝ) ≤ 2 * (K * (1 / (lam ^ 2 - 1))) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h1_rhs hpos_d.le
        have hrhs : 2 * (K * (1 / (lam ^ 2 - 1))) * (lam ^ 2 - 1) = 2 * K := by
          field_simp [hpos_d.ne']
        linarith
      calc lam = Real.sqrt (lam ^ 2) := (Real.sqrt_sq (norm_nonneg T)).symm
        _ ≤ Real.sqrt (2 * K + 1) := Real.sqrt_le_sqrt hlam_sq
  have hK_le_sqrt : K ≤ Real.sqrt (2 * K + 1) := csSup_le hS_ne hstep
  have hK_sq : K ^ 2 ≤ 2 * K + 1 := by
    have hsq := mul_self_le_mul_self hK_nn hK_le_sqrt
    simpa [sq, Real.mul_self_sqrt (by linarith : 0 ≤ 2 * K + 1)] using hsq
  have hsub_sq : (K - 1) ^ 2 ≤ 2 := by linarith
  have hsub_le : K - 1 ≤ Real.sqrt 2 := by
    by_cases hle0 : K - 1 ≤ 0
    · exact hle0.trans (Real.sqrt_nonneg 2)
    · rw [not_le] at hle0
      calc K - 1 = Real.sqrt ((K - 1) ^ 2) := (Real.sqrt_sq hle0.le).symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsub_sq
  linarith

/-- On a smooth bounded convex domain
$\Omega$, if $\overline{W(A)} \subseteq \Omega$ and $f \in \mathcal{A}(\Omega)$, then
$\|f(A)\| \le (1 + \sqrt{2}) \sup_{z \in \overline{\Omega}} |f(z)|$. -/
theorem norm_evalOnOpen_le {A : H →L[ℂ] H} (hA : closure A.numericalRange ⊆ Ω)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    ‖A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn‖ ≤
      (1 + Real.sqrt 2) * uniformNormOn f (closure Ω) := by
  have hbdd_cl : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
    B.isBounded_domain.isCompact_closure.bddAbove_image
      (continuous_norm.comp_continuousOn hf.continuousOn)
  obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
  have hM_nn : 0 ≤ uniformNormOn f (closure Ω) := (norm_nonneg (f z₀)).trans
    (by simpa [uniformNormOn_def] using le_csSup hbdd_cl (mem_image_of_mem _ (subset_closure hz₀)))
  exact (B.norm_evalOnOpen_le_operatorCrouzeixConst hA hf).trans
    (mul_le_mul_of_nonneg_right (B.operatorCrouzeixConst_le hA) hM_nn)

/-- **Domain Crouzeix Constant Bound**: $C_\Omega \le 1 + \sqrt{2}$ for every
smooth bounded convex domain $\Omega$ and every universe `u`. -/
theorem domainCrouzeixConst_le.{u} :
    domainCrouzeixConst.{u} Ω B.isOpen_domain ≤ 1 + Real.sqrt 2 := by
  rw [domainCrouzeixConst_def]
  obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
  let H₀ : Type u := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let A₀ : H₀ →L[ℂ] H₀ := z₀ • 1
  have hA₀ : closure A₀.numericalRange ⊆ Ω := by
    have hsub : A₀.numericalRange ⊆ {z₀} := by
      rintro w ⟨x, hx1, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx1
      simp [A₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1]
    exact (closure_mono hsub).trans (by simp [hz₀])
  refine csSup_le ⟨A₀.operatorCrouzeixConst Ω B.isOpen_domain hA₀,
    H₀, inferInstance, inferInstance, inferInstance, A₀, hA₀, rfl⟩ ?_
  rintro r ⟨H₁, _, _, _, A₁, hA₁, rfl⟩
  exact B.operatorCrouzeixConst_le hA₁

end Theorem3Smooth

end SmoothConvexBoundary

/-- **Universal Crouzeix–Palencia Bound**: $\mathcal{Q} \le 1 + \sqrt{2}$ in
every universe `u`. -/
theorem universalCrouzeixConst_le.{u} :
    universalCrouzeixConst.{u} ≤ 1 + Real.sqrt 2 := by
  rw [universalCrouzeixConst_def]
  let B₀ := SmoothConvexBoundary.ball (0 : ℂ) zero_lt_one
  refine csSup_le ⟨domainCrouzeixConst.{u} (Metric.ball 0 1) B₀.isOpen_domain,
    Metric.ball 0 1, B₀, rfl⟩ ?_
  rintro r ⟨Ω, B, rfl⟩
  exact B.domainCrouzeixConst_le.{u}

/-- **Lower Bound on the Unit Disk**: $2 \le C_{\mathbb{D}}$ in every
universe `u`, witnessed by scaled $2 \times 2$ nilpotent Jordan shifts. -/
theorem two_le_domainCrouzeixConst_unitDisk.{u} :
    2 ≤ domainCrouzeixConst.{u} (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := 1 - min (1 / 2) (ε / 4)
  have hr_pos : 0 < r := by
    have : min (1 / 2) (ε / 4) ≤ 1 / 2 := min_le_left _ _
    linarith
  have hr_lt1 : r < 1 := sub_lt_self 1 (lt_min (by norm_num) (by positivity))
  let H₂ : Type u := EuclideanSpace ℂ (ULift.{u} (Fin 2))
  let e₀ : H₂ := EuclideanSpace.single (ULift.up 0) 1
  let e₁ : H₂ := EuclideanSpace.single (ULift.up 1) 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := ULift.{u} (Fin 2))
  have he₀_norm : ‖e₀‖ = 1 := horth.1 (ULift.up 0)
  have he₁_norm : ‖e₁‖ = 1 := horth.1 (ULift.up 1)
  have he₁₀_orth : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by intro h; cases ULift.up.inj h)
  let J : H₂ →L[ℂ] H₂ := InnerProductSpace.rankOne ℂ e₀ e₁
  have hJ_norm : ‖J‖ = 1 := by
    rw [InnerProductSpace.norm_rankOne, he₀_norm, he₁_norm, mul_one]
  have hJ_num : J.numericalRadius = 1 / 2 := by
    rw [ContinuousLinearMap.numericalRadius_rankOne, he₀_norm, he₁_norm, he₁₀_orth, norm_zero]
    norm_num
  let A : H₂ →L[ℂ] H₂ := ((2 * r : ℝ) : ℂ) • J
  have hA_num : A.numericalRadius = r := by
    rw [ContinuousLinearMap.numericalRadius_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), hJ_num]
    ring
  have hA_sub : closure A.numericalRange ⊆ Metric.ball (0 : ℂ) 1 := by
    have hcb : A.numericalRange ⊆ Metric.closedBall (0 : ℂ) r := by
      rintro w ⟨x, hx1, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hx1
      rw [mem_closedBall_zero_iff, ← hA_num]
      simpa [hx1] using A.norm_inner_apply_self_le_numericalRadius x
    exact (closure_minimal hcb Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hr_lt1)
  have hsup_id : uniformNormOn (id : ℂ → ℂ) (closure (Metric.ball (0 : ℂ) 1)) = 1 := by
    rw [closure_ball (0 : ℂ) one_ne_zero, uniformNormOn_def]
    apply le_antisymm
    · refine csSup_le (Nonempty.image _ ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      simpa [mem_closedBall_zero_iff] using hz
    · refine le_csSup ⟨1, ?_⟩ ⟨1, by simp, by simp⟩
      rintro _ ⟨z, hz, rfl⟩
      simpa [mem_closedBall_zero_iff] using hz
  have h2r_le_op : 2 * r ≤ A.operatorCrouzeixConst (Metric.ball 0 1) Metric.isOpen_ball hA_sub := by
    have hid_diff : DiffContOnCl ℂ (id : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) :=
      ⟨differentiableOn_id, continuousOn_id⟩
    have hmem : ‖A.evalOnOpen Metric.isOpen_ball hA_sub id differentiableOn_id‖ ∈
        {v : ℝ | ∃ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (Metric.ball 0 1)),
          uniformNormOn f (closure (Metric.ball 0 1)) = 1 ∧
            v = ‖A.evalOnOpen Metric.isOpen_ball hA_sub f hf.differentiableOn‖} :=
      ⟨id, hid_diff, hsup_id, rfl⟩
    have hAnorm : ‖A‖ = 2 * r := by
      dsimp only [A]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hJ_norm,
        mul_one]
    have hle := le_csSup
      ((SmoothConvexBoundary.ball (0 : ℂ) zero_lt_one).bddAbove_operatorCrouzeixSet hA_sub) hmem
    rwa [A.evalOnOpen_id, hAnorm] at hle
  have hop_le_dom : A.operatorCrouzeixConst (Metric.ball 0 1) Metric.isOpen_ball hA_sub ≤
      domainCrouzeixConst.{u} (Metric.ball 0 1) Metric.isOpen_ball := by
    rw [domainCrouzeixConst_def]
    refine le_csSup ⟨1 + Real.sqrt 2, ?_⟩
      ⟨H₂, inferInstance, inferInstance, inferInstance, A, hA_sub, rfl⟩
    rintro _ ⟨H₁, _, _, _, A₁, hA₁, rfl⟩
    exact (SmoothConvexBoundary.ball (0 : ℂ) zero_lt_one).operatorCrouzeixConst_le hA₁
  have h2_lt : 2 < 2 * r + ε := by
    dsimp only [r]
    have : min (1 / 2) (ε / 4) ≤ ε / 4 := min_le_right _ _
    linarith
  linarith

/-- **Lower Bound on the Universal Crouzeix Constant**: $2 \le \mathcal{Q}$ in
every universe `u`. -/
theorem two_le_universalCrouzeixConst.{u} : 2 ≤ universalCrouzeixConst.{u} := by
  refine two_le_domainCrouzeixConst_unitDisk.{u}.trans ?_
  rw [universalCrouzeixConst_def]
  refine le_csSup ⟨1 + Real.sqrt 2, ?_⟩
    ⟨Metric.ball 0 1, SmoothConvexBoundary.ball (0 : ℂ) zero_lt_one, rfl⟩
  rintro _ ⟨Ω, B, rfl⟩
  exact B.domainCrouzeixConst_le.{u}

/-- **Two-Sided Universal Crouzeix Enclosure**:
$\mathcal{Q} \in [2, 1 + \sqrt{2}]$ in every universe `u`. -/
theorem universalCrouzeixConst_mem_Icc.{u} :
    universalCrouzeixConst.{u} ∈ Set.Icc 2 (1 + Real.sqrt 2) :=
  ⟨two_le_universalCrouzeixConst.{u}, universalCrouzeixConst_le.{u}⟩

end Complex

namespace ContinuousLinearMap

section UnconditionalCrouzeixPalencia

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unconditional Crouzeix–Palencia Holomorphic Theorem**:
for **every** bounded Hilbert-space operator $A : H \toL[\mathbb{C}] H$, open neighborhood
$U \supseteq \overline{W(A)}$, and holomorphic function $f$ on $U$,
$$\|f(A)\| \le (1 + \sqrt{2}) \sup_{z \in \overline{W(A)}} |f(z)|.$$ -/
theorem norm_evalOnOpen_le_crouzeixPalencia (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ‖A.evalOnOpen hU hA f hf‖ ≤
      (1 + Real.sqrt 2) * Complex.uniformNormOn f (closure A.numericalRange) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · have hzero : A.evalOnOpen hU hA f hf = 0 := Subsingleton.elim _ _
    have hK_emp : closure A.numericalRange = ∅ := by
      rw [A.numericalRange_eq_empty_of_subsingleton, closure_empty]
    simp [hzero, hK_emp, Complex.uniformNormOn_def]
  · let K : Set ℂ := closure A.numericalRange
    have hK_ne : K.Nonempty := A.numericalRange_nonempty.closure
    have hK_compact : IsCompact K :=
      A.isBounded_numericalRange.isCompact_closure
    have hK_convex : Convex ℝ K := A.convex_numericalRange.closure
    have hf_cont_U : ContinuousOn f U := hf.continuousOn
    have hbdd_K : BddAbove ((fun z ↦ ‖f z‖) '' K) :=
      hK_compact.bddAbove_image (continuous_norm.comp_continuousOn (hf_cont_U.mono hA))
    let M : ℝ := Complex.uniformNormOn f K
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * (1 + Real.sqrt 2))
    have hδ_pos : 0 < δ := by positivity
    let U_δ : Set ℂ := {z ∈ U | ‖f z‖ < M + δ}
    have hUδ_open : IsOpen U_δ := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzU, hfz⟩
      have hf_at : ContinuousAt f z := (hf_cont_U z hzU).continuousAt (hU.mem_nhds hzU)
      filter_upwards [hU.mem_nhds hzU,
        (continuous_norm.continuousAt.comp hf_at).eventually (Iio_mem_nhds hfz)] with w hwU hfw
      exact ⟨hwU, hfw⟩
    have hK_Uδ : K ⊆ U_δ := fun z hzK ↦ by
      have hle : ‖f z‖ ≤ M := by
        simpa [M, Complex.uniformNormOn_def] using le_csSup hbdd_K (mem_image_of_mem _ hzK)
      exact ⟨hA hzK, by linarith⟩
    obtain ⟨Ω, B, hK_Ω, hclΩ_Uδ⟩ :=
      Complex.exists_smoothConvexBoundary_between hK_ne hK_compact hK_convex hUδ_open hK_Uδ
    have hΩ_U : Ω ⊆ U := subset_closure.trans (hclΩ_Uδ.trans fun _ hw ↦ hw.1)
    have hf_diffCont : DiffContOnCl ℂ f Ω :=
      ⟨hf.mono hΩ_U, hf_cont_U.mono (hclΩ_Uδ.trans fun _ hw ↦ hw.1)⟩
    have heq_eval : A.evalOnOpen hU hA f hf =
        A.evalOnOpen B.isOpen_domain hK_Ω f hf_diffCont.differentiableOn :=
      (A.evalOnOpen_restrict B.isOpen_domain hU hΩ_U hK_Ω hf).symm
    have hsup_Ω : Complex.uniformNormOn f (closure Ω) ≤ M + δ := by
      obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
      rw [Complex.uniformNormOn_def]
      refine csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hclΩ_Uδ hz).2.le
    have hbound := B.norm_evalOnOpen_le hK_Ω hf_diffCont
    rw [← heq_eval] at hbound
    have h1s2 : 0 < 1 + Real.sqrt 2 := by positivity
    have hmul_le : (1 + Real.sqrt 2) * Complex.uniformNormOn f (closure Ω) ≤
        (1 + Real.sqrt 2) * (M + δ) :=
      mul_le_mul_of_nonneg_left hsup_Ω h1s2.le
    have hrhs : (1 + Real.sqrt 2) * (M + δ) = (1 + Real.sqrt 2) * M + ε / 2 := by
      dsimp only [δ]; field_simp [h1s2.ne']
    linarith

/-- **Polynomial Crouzeix–Palencia Theorem**: for `[Nontrivial H]`, every
bounded operator $A : H \toL[\mathbb{C}] H$ and polynomial $p \in \mathbb{C}[X]$ satisfy
$\|p(A)\| \le (1 + \sqrt{2}) \sup_{z \in W(A)} |p(z)|$. -/
theorem norm_aeval_le_crouzeixPalencia [Nontrivial H] (A : H →L[ℂ] H) (p : Polynomial ℂ) :
    ‖Polynomial.aeval A p‖ ≤
      (1 + Real.sqrt 2) * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  have heval := A.evalOnOpen_polynomial isOpen_univ (subset_univ _) p
  have hbound := A.norm_evalOnOpen_le_crouzeixPalencia isOpen_univ (subset_univ _)
    p.differentiable.differentiableOn
  rw [heval] at hbound
  have hsup_eq : Complex.uniformNormOn (fun z ↦ p.eval z) (closure A.numericalRange) =
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
    have hW_ne := A.numericalRange_nonempty
    have hK_compact : IsCompact (closure A.numericalRange) :=
      A.isBounded_numericalRange.isCompact_closure
    have hcont : Continuous (fun z : ℂ ↦ ‖p.eval z‖) := continuous_norm.comp p.continuous
    have hbdd_cl : BddAbove ((fun z ↦ ‖p.eval z‖) '' closure A.numericalRange) :=
      hK_compact.bddAbove_image hcont.continuousOn
    have hbdd_W : BddAbove ((fun z ↦ ‖p.eval z‖) '' A.numericalRange) :=
      hbdd_cl.mono (image_mono subset_closure)
    rw [Complex.uniformNormOn_def, Complex.uniformNormOn_def]
    apply le_antisymm
    · refine csSup_le (Nonempty.image _ hW_ne.closure) ?_
      rintro _ ⟨z, hz, rfl⟩
      let S_le : Set ℂ :=
        {w : ℂ | ‖p.eval w‖ ≤ sSup ((fun u ↦ ‖p.eval u‖) '' A.numericalRange)}
      have hclosed : IsClosed S_le := isClosed_le hcont continuous_const
      have hsub : A.numericalRange ⊆ S_le := fun w hw ↦ by
        rw [Set.mem_ofPred_eq]; exact le_csSup hbdd_W (mem_image_of_mem _ hw)
      exact closure_minimal hsub hclosed hz
    · exact csSup_le_csSup hbdd_cl (Nonempty.image _ hW_ne) (image_mono subset_closure)
  rwa [hsup_eq] at hbound

/-- **Rational Crouzeix–Palencia Theorem**: if $q \in \mathbb{C}[X]$
has no zeros on $\overline{W(A)}$, then $q(A)$ is invertible in $B(H)$ and for every
$p \in \mathbb{C}[X]$ and inverse unit $u_q$ of $q(A)$,
$\|p(A) u_q^{-1}\| \le (1 + \sqrt{2}) \sup_{z \in \overline{W(A)}} |p(z) / q(z)|$. -/
theorem norm_aeval_mul_inv_le_crouzeixPalencia (A : H →L[ℂ] H) (p q : Polynomial ℂ)
    (hq : ∀ z ∈ closure A.numericalRange, q.eval z ≠ 0) :
    ∃ u_q : (H →L[ℂ] H)ˣ, (u_q : H →L[ℂ] H) = Polynomial.aeval A q ∧
      ‖Polynomial.aeval A p * (↑u_q⁻¹ : H →L[ℂ] H)‖ ≤
        (1 + Real.sqrt 2) *
          Complex.uniformNormOn (fun z ↦ p.eval z / q.eval z) (closure A.numericalRange) := by
  let U : Set ℂ := {z : ℂ | q.eval z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun q.continuous continuous_const
  have hA_U : closure A.numericalRange ⊆ U := hq
  have hq_diff : DifferentiableOn ℂ (fun z ↦ q.eval z) U :=
    q.differentiable.differentiableOn
  have hp_diff : DifferentiableOn ℂ (fun z ↦ p.eval z) U :=
    p.differentiable.differentiableOn
  have hq_eq : A.evalOnOpen hU_open hA_U (fun z ↦ q.eval z) hq_diff = Polynomial.aeval A q := by
    rw [A.evalOnOpen_restrict hU_open isOpen_univ (subset_univ _) hA_U
      q.differentiable.differentiableOn, A.evalOnOpen_polynomial]
  have hp_eq : A.evalOnOpen hU_open hA_U (fun z ↦ p.eval z) hp_diff = Polynomial.aeval A p := by
    rw [A.evalOnOpen_restrict hU_open isOpen_univ (subset_univ _) hA_U
      p.differentiable.differentiableOn, A.evalOnOpen_polynomial]
  let q_inv_op := A.evalOnOpen hU_open hA_U (fun z ↦ (q.eval z)⁻¹) (hq_diff.inv fun _ hz ↦ hz)
  let u_q : (H →L[ℂ] H)ˣ :=
    ⟨Polynomial.aeval A q, q_inv_op,
      hq_eq ▸ A.evalOnOpen_mul_inv_eq_one hU_open hA_U hq_diff (fun _ hz ↦ hz),
      hq_eq ▸ A.evalOnOpen_inv_mul_eq_one hU_open hA_U hq_diff (fun _ hz ↦ hz)⟩
  refine ⟨u_q, rfl, ?_⟩
  have hrat_diff : DifferentiableOn ℂ (fun z ↦ p.eval z / q.eval z) U :=
    hp_diff.div hq_diff fun _ hz ↦ hz
  have hrat_eval : A.evalOnOpen hU_open hA_U (fun z ↦ p.eval z / q.eval z) hrat_diff =
      Polynomial.aeval A p * (↑u_q⁻¹ : H →L[ℂ] H) := by
    change _ = Polynomial.aeval A p * q_inv_op
    rw [← hp_eq, ← A.evalOnOpen_mul hU_open hA_U hp_diff
      (g := fun z ↦ (q.eval z)⁻¹) (hq_diff.inv fun _ hz ↦ hz)]
    exact A.evalOnOpen_congr hU_open hA_U _ _ fun z _ ↦ div_eq_mul_inv _ _
  rw [← hrat_eval]
  exact A.norm_evalOnOpen_le_crouzeixPalencia hU_open hA_U hrat_diff

/-- **Arbitrary Bounded Open Domain Crouzeix–Palencia Bound**: for
ANY open bounded domain $\Omega \subset \mathbb{C}$ (with no boundary smoothness or convexity
hypothesis), if $\overline{W(A)} \subseteq \Omega$ and $f \in \mathcal{A}(\Omega)$, then
$\|f(A)\| \le (1 + \sqrt{2}) \sup_{z \in \overline{\Omega}} |f(z)|$. -/
theorem norm_evalOnOpen_le_of_isBounded (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f Ω) :
    ‖A.evalOnOpen hΩ hA f hf.differentiableOn‖ ≤
      (1 + Real.sqrt 2) * Complex.uniformNormOn f (closure Ω) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · have hzero : A.evalOnOpen hΩ hA f hf.differentiableOn = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · simp [Complex.uniformNormOn_def]
    · have hbdd : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
        hΩ_bdd.isCompact_closure.bddAbove_image
          (continuous_norm.comp_continuousOn hf.continuousOn)
      have hnn : 0 ≤ Complex.uniformNormOn f (closure Ω) := (norm_nonneg (f z₀)).trans
        (by
          simpa [Complex.uniformNormOn_def] using
            le_csSup hbdd (mem_image_of_mem _ (subset_closure hz₀)))
      positivity
  · have hbdd : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
      hΩ_bdd.isCompact_closure.bddAbove_image
        (continuous_norm.comp_continuousOn hf.continuousOn)
    have hsub : Complex.uniformNormOn f (closure A.numericalRange) ≤
        Complex.uniformNormOn f (closure Ω) :=
      csSup_le_csSup hbdd (Nonempty.image _ A.numericalRange_nonempty.closure)
        (image_mono (hA.trans subset_closure))
    exact (A.norm_evalOnOpen_le_crouzeixPalencia hΩ hA hf.differentiableOn).trans
      (mul_le_mul_of_nonneg_left hsub (by positivity))

end UnconditionalCrouzeixPalencia

end ContinuousLinearMap
