module

public import PaperLib.Geometry.StrebelDessinModuli.ReducibleConeMetric

import PaperLib.Geometry.StrebelDessinModuli.ConePohozaev
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Troyanov's Classification of Two-Point Spherical Cone Metrics

Complete classification (under standard Lean axioms) of constant-curvature `+1` spherical cone
metrics on `OnePoint ℂ` supported on at most two points (Troyanov's theorem): construction of a
bounded entire holomorphic quadratic differential on the cylinder, Liouville and Riccati
separation of variables, and exact Möbius/scaling normalization to coaxial football metrics (when
`α ∉ ℕ`) or reducible integer-angle metrics (when `α = k ∈ ℕ`).

## Main declarations

* `SphericalConeGeometry.troyanov_twoPoint_classification`: normal-form classification of
  spherical cone metrics supported in `{0, ∞}` via diagonal rescaling `scalingGL p hp`.
* `SphericalConeGeometry.troyanov_twoPoint_classification_general`: full Möbius normal-form
  classification of spherical cone metrics supported in `{p₁, p₂}` for arbitrary `p₁ ≠ p₂`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Interval MatrixGroups

namespace SphericalConeGeometry

open TauCeti.RiemannSurface

/-! ### 1. Cylindrical Liouville Differential Identities and Riccati Separation -/

private def pd (v : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z v

private lemma pd_contDiff (v : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (pd v f) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp))

private lemma pd_pd_eq_sndFDeriv (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    pd v (pd w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) z
  have h : HasFDerivAt (fun x ↦ fderiv ℝ f x w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hfd.hasFDerivAt
  rw [pd, show pd w f = fun x ↦ fderiv ℝ f x w from rfl, h.fderiv]
  rfl

private lemma pd_comm (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    pd v (pd w f) z = pd w (pd v f) z := by
  rw [pd_pd_eq_sndFDeriv v w hf, pd_pd_eq_sndFDeriv w v hf]
  exact ((hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq v w

private lemma complexLaplacian_eq_pd {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    complexLaplacian f z = pd 1 (pd 1 f) z + pd I (pd I f) z := by
  rw [complexLaplacian_eq_sndFDeriv (hf.contDiffAt.of_le (by simp)),
    pd_pd_eq_sndFDeriv 1 1 hf, pd_pd_eq_sndFDeriv I I hf]

private lemma pd_add (v : ℂ) {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : pd v (fun w ↦ f w + g w) z = pd v f z + pd v g z := by
  rw [pd, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; rfl

private lemma pd_sub (v : ℂ) {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : pd v (fun w ↦ f w - g w) z = pd v f z - pd v g z := by
  rw [pd, (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]; rfl

private lemma pd_mul (v : ℂ) {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    pd v (fun w ↦ f w * g w) z = pd v f z * g z + f z * pd v g z := by
  rw [pd, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]; simp [pd, mul_comm, add_comm]

private lemma pd_const_mul (v : ℂ) (c : ℝ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pd v (fun w ↦ c * f w) z = c * pd v f z := by
  rw [pd, (hf.hasFDerivAt.const_mul c).fderiv]; simp [pd]

private lemma pd_neg (v : ℂ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pd v (fun w ↦ -f w) z = -pd v f z := by
  rw [pd, hf.hasFDerivAt.fun_neg.fderiv]; rfl

private lemma pd_exp (v : ℂ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pd v (fun w ↦ Real.exp (f w)) z = Real.exp (f z) * pd v f z := by
  rw [pd, show (fun w ↦ Real.exp (f w)) = Real.exp ∘ f from rfl,
    ((Real.hasDerivAt_exp (f z)).comp_hasFDerivAt z hf.hasFDerivAt).fderiv]
  simp [pd]

private lemma hasDerivAt_re_slice {f : ℂ → ℝ} (t θ : ℝ)
    (hf : DifferentiableAt ℝ f ((t : ℂ) + (θ : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) + (θ : ℂ) * I)) (pd 1 f ((t : ℂ) + (θ : ℂ) * I)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (θ : ℂ) * I) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((θ : ℂ) * I)
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

private lemma hasDerivAt_im_slice {f : ℂ → ℝ} (t θ : ℝ)
    (hf : DifferentiableAt ℝ f ((t : ℂ) + (θ : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ f ((t : ℂ) + (s : ℂ) * I)) (pd I f ((t : ℂ) + (θ : ℂ) * I)) θ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (t : ℂ) + (s : ℂ) * I) I θ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (t : ℂ)
  exact hf.hasFDerivAt.comp_hasDerivAt θ hlin

private lemma pd_periodic (v : ℂ) {f : ℂ → ℝ} {c : ℂ} (hper : ∀ z, f (z + c) = f z) (z : ℂ) :
    pd v f (z + c) = pd v f z := by
  have h : fderiv ℝ (fun w ↦ f (w + c)) z = fderiv ℝ f (z + c) := by rw [fderiv_comp_add_right]
  rw [pd, ← h, show (fun w ↦ f (w + c)) = f from funext hper]; rfl

private lemma periodic_int_mul {f : ℂ → ℂ} {c : ℂ} (hper : ∀ z, f (z + c) = f z) (k : ℤ)
    (z : ℂ) : f (z + (k : ℂ) * c) = f z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hper, ih]
  | pred n ih =>
    have hsub : ∀ w, f (w - c) = f w := fun w ↦ by
      have := hper (w - c); rw [sub_add_cancel] at this; exact this.symm
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, hsub, ih]

private lemma cylindrical_liouville_classification {u : ℂ → ℝ} {α : ℝ} (hα : 0 < α)
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_per : ∀ z : ℂ, u (z + ((2 * Real.pi : ℝ) : ℂ) * I) = u z)
    (hu_pde : ∀ z : ℂ, complexLaplacian u z = -Real.exp (2 * u z))
    (hdec_neg : ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, z.re ≤ T →
      |pd 1 u z - α| ≤ ε ∧ |pd I u z| ≤ ε ∧ Real.exp (2 * u z) ≤ ε ∧
      |pd 1 (pd 1 u) z| ≤ ε ∧ |pd 1 (pd I u) z| ≤ ε ∧ |pd I (pd I u) z| ≤ ε)
    (hdec_pos : ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, T ≤ z.re →
      |pd 1 u z + α| ≤ ε ∧ |pd I u z| ≤ ε ∧ Real.exp (2 * u z) ≤ ε ∧
      |pd 1 (pd 1 u) z| ≤ ε ∧ |pd 1 (pd I u) z| ≤ ε ∧ |pd I (pd I u) z| ≤ ε) :
    ∃ Ap Am B₁ B₂ : ℝ, 0 < Ap ∧ 0 < Am ∧
      4 * α ^ 2 * Ap * Am = 1 + α ^ 2 * (B₁ ^ 2 + B₂ ^ 2) ∧
      ((∀ k : ℕ, α ≠ (k : ℝ)) → B₁ = 0 ∧ B₂ = 0) ∧
      ∀ t θ : ℝ, Real.exp (-u ((t : ℂ) + (θ : ℂ) * I)) =
        Ap * Real.exp (α * t) + Am * Real.exp (-α * t) +
          B₁ * Real.cos (α * θ) + B₂ * Real.sin (α * θ) := by
  let ut := pd 1 u
  let uθ := pd I u
  let utt := pd 1 ut
  let utθ := pd 1 uθ
  let uθθ := pd I uθ
  have hut_cd : ContDiff ℝ (⊤ : ℕ∞) ut := pd_contDiff 1 hu_cd
  have huθ_cd : ContDiff ℝ (⊤ : ℕ∞) uθ := pd_contDiff I hu_cd
  have hutt_cd : ContDiff ℝ (⊤ : ℕ∞) utt := pd_contDiff 1 hut_cd
  have hutθ_cd : ContDiff ℝ (⊤ : ℕ∞) utθ := pd_contDiff 1 huθ_cd
  have huθθ_cd : ContDiff ℝ (⊤ : ℕ∞) uθθ := pd_contDiff I huθ_cd
  let A : ℂ → ℝ := fun z ↦ utt z - uθθ z - ut z ^ 2 + uθ z ^ 2
  let B : ℂ → ℝ := fun z ↦ -2 * (utθ z - ut z * uθ z)
  let F : ℂ → ℂ := fun z ↦ (A z : ℂ) + (B z : ℂ) * I
  have hA_cd : ContDiff ℝ (⊤ : ℕ∞) A :=
    ((hutt_cd.sub huθθ_cd).sub (hut_cd.pow 2)).add (huθ_cd.pow 2)
  have hB_cd : ContDiff ℝ (⊤ : ℕ∞) B :=
    contDiff_const.mul (hutθ_cd.sub (hut_cd.mul huθ_cd))
  have hpde_pd : ∀ z : ℂ, utt z + uθθ z = -Real.exp (2 * u z) := fun z ↦ by
    rw [← complexLaplacian_eq_pd hu_cd, hu_pde]
  -- Cauchy-Riemann equations for `F = A + B * I`.
  have hCR : ∀ z : ℂ, pd 1 A z = pd I B z ∧ pd I A z = -pd 1 B z := fun z ↦ by
    have hpde_d : ∀ v : ℂ, pd v utt z + pd v uθθ z = 2 * pd v u z * (utt z + uθθ z) := fun v ↦ by
      have hexp_d : DifferentiableAt ℝ (fun w ↦ Real.exp (2 * u w)) z :=
        ((hu_cd.differentiable (by simp) z).const_mul 2).exp
      rw [← pd_add v (hutt_cd.differentiable (by simp) z) (huθθ_cd.differentiable (by simp) z),
        show (fun w ↦ utt w + uθθ w) = fun w ↦ -Real.exp (2 * u w) from funext hpde_pd,
        pd_neg v (f := fun w ↦ Real.exp (2 * u w)) hexp_d,
        pd_exp v ((hu_cd.differentiable (by simp) z).const_mul 2),
        pd_const_mul v 2 (hu_cd.differentiable (by simp) z), hpde_pd]
      ring
    have hA_d : ∀ v : ℂ, pd v A z =
        pd v utt z - pd v uθθ z - 2 * ut z * pd v ut z + 2 * uθ z * pd v uθ z := fun v ↦ by
      have hd1 := hutt_cd.differentiable (by simp) z
      have hd2 := huθθ_cd.differentiable (by simp) z
      have hd3 := hut_cd.differentiable (by simp) z
      have hd4 := huθ_cd.differentiable (by simp) z
      have hsq : ∀ (f : ℂ → ℝ), DifferentiableAt ℝ f z →
          pd v (fun w ↦ f w ^ 2) z = 2 * f z * pd v f z := fun f hf ↦ by
        rw [show (fun w ↦ f w ^ 2) = fun w ↦ f w * f w from funext fun w ↦ sq (f w),
          pd_mul v hf hf]; ring
      change pd v (fun w ↦ (utt w - uθθ w - ut w ^ 2) + uθ w ^ 2) z = _
      rw [pd_add v (f := fun w ↦ utt w - uθθ w - ut w ^ 2) (g := fun w ↦ uθ w ^ 2)
          ((hd1.sub hd2).sub (hd3.pow 2)) (hd4.pow 2),
        pd_sub v (f := fun w ↦ utt w - uθθ w) (g := fun w ↦ ut w ^ 2) (hd1.sub hd2) (hd3.pow 2),
        pd_sub v hd1 hd2, hsq ut hd3, hsq uθ hd4]
    have hB_d : ∀ v : ℂ, pd v B z =
        -2 * (pd v utθ z - pd v ut z * uθ z - ut z * pd v uθ z) := fun v ↦ by
      have hd3 := hut_cd.differentiable (by simp) z
      have hd4 := huθ_cd.differentiable (by simp) z
      change pd v (fun w ↦ (-2 : ℝ) * (utθ w - ut w * uθ w)) z = _
      rw [pd_const_mul v (-2) (f := fun w ↦ utθ w - ut w * uθ w)
          ((hutθ_cd.differentiable (by simp) z).sub (hd3.mul hd4)),
        pd_sub v (f := utθ) (g := fun w ↦ ut w * uθ w)
          (hutθ_cd.differentiable (by simp) z) (hd3.mul hd4),
        pd_mul v hd3 hd4]
      ring
    have h12 : pd I ut z = utθ z := (pd_comm 1 I hu_cd z).symm
    have h122 : pd I utθ z = pd 1 uθθ z := pd_comm I 1 huθ_cd z
    have h112 : pd 1 utθ z = pd I utt z := by
      have h : pd 1 utθ z = pd 1 (pd I ut) z := by
        congr 1; exact funext fun w ↦ pd_comm 1 I hu_cd w
      rw [h, pd_comm 1 I hut_cd z]
    constructor
    · rw [hA_d 1, hB_d I, h12, h122]; linear_combination hpde_d 1
    · rw [hA_d I, hB_d 1, h12, h112]; linear_combination -hpde_d I
  -- Holomorphicity of `F`.
  have hF_diff : Differentiable ℂ F := fun z ↦ by
    have hAR := (hA_cd.differentiable (by simp) z).hasFDerivAt
    have hBR := (hB_cd.differentiable (by simp) z).hasFDerivAt
    have hFR : HasFDerivAt (𝕜 := ℝ) F
        (Complex.ofRealCLM.comp (fderiv ℝ A z) +
          (ContinuousLinearMap.mul ℝ ℂ I).comp (Complex.ofRealCLM.comp (fderiv ℝ B z))) z := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp z hAR
      have h2 := (ContinuousLinearMap.mul ℝ ℂ I).hasFDerivAt.comp z
        (Complex.ofRealCLM.hasFDerivAt.comp z hBR)
      simpa [F, mul_comm] using h1.fun_add h2
    let c : ℂ := (pd 1 A z : ℂ) + (pd 1 B z : ℂ) * I
    have hlin : ∀ w : ℂ, (Complex.ofRealCLM.comp (fderiv ℝ A z) +
        (ContinuousLinearMap.mul ℝ ℂ I).comp (Complex.ofRealCLM.comp (fderiv ℝ B z))) w =
        w * c := fun w ↦ by
      have hw : w = w.re • (1 : ℂ) + w.im • I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hw]
      simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, _root_.map_smul]
      simp only [Complex.ofRealCLM_apply, ContinuousLinearMap.mul_apply', Complex.real_smul]
      change (w.re : ℂ) * ((pd 1 A z : ℂ) + I * (pd 1 B z : ℂ)) +
          (w.im : ℂ) * ((pd I A z : ℂ) + I * (pd I B z : ℂ)) = w * c
      dsimp only [c]
      rw [(hCR z).1, (hCR z).2]
      (apply Complex.ext <;> simp); ring
    have hderiv : HasDerivAt F c z := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [hlin, smul_eq_mul] using hFR.isLittleO
    exact hderiv.differentiableAt
  -- Uniform convergence `F z → -α ^ 2` as `|z.re| → ∞`.
  have hF_lim_end : ∀ ε > 0, ∃ T > 0, ∀ z : ℂ, T ≤ |z.re| →
      ‖F z - (-((α ^ 2 : ℝ) : ℂ))‖ ≤ ε := by
    intro ε hε
    let η := min 1 (ε / (6 * α + 10))
    have hη : 0 < η := lt_min zero_lt_one (by positivity)
    obtain ⟨T₁, hT₁⟩ := hdec_neg η hη
    obtain ⟨T₂, hT₂⟩ := hdec_pos η hη
    refine ⟨max 1 (max (-T₁) T₂), by positivity, fun z hz ↦ ?_⟩
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η * (6 * α + 10) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hcommon : |ut z ^ 2 - α ^ 2| ≤ η * (2 * α + 1) ∧ |uθ z| ≤ η ∧
        |utt z| ≤ η ∧ |utθ z| ≤ η ∧ |uθθ z| ≤ η ∧ |ut z| ≤ α + 1 := by
      rcases le_or_gt 0 z.re with hnn | hneg
      · have hz2 : T₂ ≤ z.re := by
          rw [abs_of_nonneg hnn] at hz
          exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
        have h := hT₂ z hz2
        have hsq : |ut z ^ 2 - α ^ 2| ≤ η * (2 * α + 1) := by
          rw [show ut z ^ 2 - α ^ 2 = (ut z + α) * (ut z - α) by ring, abs_mul]
          have hsub : |ut z - α| ≤ 2 * α + 1 := by
            have := abs_le.mp h.1; rw [abs_le]; constructor <;> linarith
          exact mul_le_mul h.1 hsub (abs_nonneg _) (by positivity)
        have hut : |ut z| ≤ α + 1 := by have := abs_le.mp h.1; rw [abs_le]; constructor <;> linarith
        exact ⟨hsq, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hut⟩
      · have hz1 : z.re ≤ T₁ := by
          rw [abs_of_neg hneg] at hz
          have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz; linarith
        have h := hT₁ z hz1
        have hsq : |ut z ^ 2 - α ^ 2| ≤ η * (2 * α + 1) := by
          rw [show ut z ^ 2 - α ^ 2 = (ut z - α) * (ut z + α) by ring, abs_mul]
          have hsum : |ut z + α| ≤ 2 * α + 1 := by
            have := abs_le.mp h.1; rw [abs_le]; constructor <;> linarith
          exact mul_le_mul h.1 hsum (abs_nonneg _) (by positivity)
        have hut : |ut z| ≤ α + 1 := by have := abs_le.mp h.1; rw [abs_le]; constructor <;> linarith
        exact ⟨hsq, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hut⟩
    have hA_bd : |A z + α ^ 2| ≤ η * (2 * α + 4) := by
      have hrew : A z + α ^ 2 = utt z - uθθ z - (ut z ^ 2 - α ^ 2) + uθ z ^ 2 := by
        simp only [A]; ring
      have huθ_sq : uθ z ^ 2 ≤ η := by have := abs_le.mp hcommon.2.1; nlinarith
      have h1 := abs_add_le (utt z - uθθ z - (ut z ^ 2 - α ^ 2)) (uθ z ^ 2)
      have h2 := abs_sub (utt z - uθθ z) (ut z ^ 2 - α ^ 2)
      have h3 := abs_sub (utt z) (uθθ z)
      rw [abs_of_nonneg (sq_nonneg (uθ z))] at h1
      rw [hrew]
      linarith [hcommon.1, hcommon.2.2.1, hcommon.2.2.2.2.1]
    have hB_bd : |B z| ≤ 2 * η * (α + 2) := by
      rw [show B z = -2 * (utθ z - ut z * uθ z) from rfl, abs_mul, abs_neg, abs_of_pos two_pos]
      have h1 := abs_sub (utθ z) (ut z * uθ z)
      have h2 : |ut z * uθ z| ≤ (α + 1) * η := by
        rw [abs_mul]; exact mul_le_mul hcommon.2.2.2.2.2 hcommon.2.1 (abs_nonneg _) (by positivity)
      linarith [hcommon.2.2.2.1]
    have hF_rew : F z - (-((α ^ 2 : ℝ) : ℂ)) = ((A z + α ^ 2 : ℝ) : ℂ) + (B z : ℂ) * I := by
      simp only [F]; push_cast; ring
    rw [hF_rew]
    calc ‖((A z + α ^ 2 : ℝ) : ℂ) + (B z : ℂ) * I‖
        ≤ ‖((A z + α ^ 2 : ℝ) : ℂ)‖ + ‖(B z : ℂ) * I‖ := norm_add_le _ _
      _ = |A z + α ^ 2| + |B z| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ η * (2 * α + 4) + 2 * η * (α + 2) := add_le_add hA_bd hB_bd
      _ ≤ ε := by nlinarith
  -- Periodicity and boundedness of `F`, hence `F ≡ -α ^ 2` by Liouville's theorem.
  have hF_per : ∀ z : ℂ, F (z + ((2 * Real.pi : ℝ) : ℂ) * I) = F z := fun z ↦ by
    have h1 := pd_periodic 1 hu_per z
    have h2 := pd_periodic I hu_per z
    have h11 := pd_periodic 1 (pd_periodic 1 hu_per) z
    have h12 := pd_periodic 1 (pd_periodic I hu_per) z
    have h22 := pd_periodic I (pd_periodic I hu_per) z
    simp only [F, A, B, ut, uθ, utt, utθ, uθθ, h1, h2, h11, h12, h22]
  have hF_bdd : Bornology.IsBounded (range F) := by
    obtain ⟨T, hTpos, hT⟩ := hF_lim_end 1 zero_lt_one
    let box : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc 0 (2 * Real.pi)
    have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + (p.2 : ℂ) * I)) :=
      hF_diff.continuous.comp ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    obtain ⟨M₀, hM₀⟩ := hbox_comp.exists_bound_of_continuousOn hF_cont.continuousOn
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max (α ^ 2 + 1) M₀, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hbig : T ≤ |z.re|
    · have h1 := hT z hbig
      have h2 : ‖F z‖ ≤ ‖F z - (-((α ^ 2 : ℝ) : ℂ))‖ + ‖-((α ^ 2 : ℝ) : ℂ)‖ := by
        calc ‖F z‖ = ‖(F z - (-((α ^ 2 : ℝ) : ℂ))) + (-((α ^ 2 : ℝ) : ℂ))‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)] at h2
      exact le_trans (by linarith) (le_max_left _ _)
    · push Not at hbig
      let k : ℤ := Int.floor (z.im / (2 * Real.pi))
      let θ₀ : ℝ := z.im - (k : ℝ) * (2 * Real.pi)
      have hθ₀_mem : θ₀ ∈ Icc 0 (2 * Real.pi) := by
        have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
        have hfl := Int.floor_le (z.im / (2 * Real.pi))
        have hlt := Int.lt_floor_add_one (z.im / (2 * Real.pi))
        constructor
        · have := (le_div_iff₀ h2pi).mp hfl; linarith
        · have := (div_lt_iff₀ h2pi).mp hlt; linarith
      have hz_eq : z = ((z.re : ℂ) + (θ₀ : ℂ) * I) + (k : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * I) := by
        apply Complex.ext <;> simp [θ₀]
      rw [hz_eq, periodic_int_mul hF_per k]
      have hmem : (z.re, θ₀) ∈ box := ⟨abs_le.mp hbig.le, hθ₀_mem⟩
      exact le_trans (hM₀ (z.re, θ₀) hmem) (le_max_right _ _)
  have hF_const : ∀ z : ℂ, F z = -((α ^ 2 : ℝ) : ℂ) := fun z ↦ by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨T, _, hT⟩ := hF_lim_end ε hε
    rw [hF_diff.apply_eq_apply_of_bounded hF_bdd z (T : ℂ), dist_eq_norm]
    exact hT (T : ℂ) (by rw [Complex.ofReal_re]; exact le_abs_self T)
  have hAB : ∀ z : ℂ, A z = -α ^ 2 ∧ B z = 0 := fun z ↦ by
    have hrew : F z = (((-α ^ 2 : ℝ) : ℂ) : ℂ) := by
      simpa [Complex.ofReal_pow] using hF_const z
    have hr := congrArg Complex.re hrew
    have hi := congrArg Complex.im hrew
    simp only [F, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hr hi
    exact ⟨hr, hi⟩
  -- Reciprocal conformal factor `ψ = exp (-u)` satisfies `ψ_{tθ} = 0` and `ψ_{tt} - ψ_{θθ} = α² ψ`.
  let ψ : ℂ → ℝ := fun z ↦ Real.exp (-u z)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Real.contDiff_exp.comp hu_cd.neg
  have hψ_pos : ∀ z, 0 < ψ z := fun z ↦ Real.exp_pos _
  have hψ_d1 : ∀ v z, pd v ψ z = -pd v u z * ψ z := fun v z ↦ by
    have h : HasFDerivAt (Real.exp ∘ fun w : ℂ ↦ -u w) (Real.exp (-u z) • -fderiv ℝ u z) z :=
      (Real.hasDerivAt_exp (-u z)).comp_hasFDerivAt z
        (hu_cd.differentiable (by simp) z).hasFDerivAt.fun_neg
    rw [pd, show ψ = Real.exp ∘ fun w : ℂ ↦ -u w from rfl, h.fderiv]
    simp [pd, mul_comm]
  have hψ_d2 : ∀ v w z, pd v (pd w ψ) z = (-pd v (pd w u) z + pd v u z * pd w u z) * ψ z :=
    fun v w z ↦ by
      rw [show pd w ψ = fun s ↦ (-pd w u s) * ψ s from funext fun s ↦ by
            rw [hψ_d1 w s],
        pd_mul v ((pd_contDiff w hu_cd).differentiable (by simp) z).fun_neg
          (hψ_cd.differentiable (by simp) z),
        pd_neg v ((pd_contDiff w hu_cd).differentiable (by simp) z), hψ_d1 v z]
      ring
  have hψ_tθ : ∀ z, pd 1 (pd I ψ) z = 0 := fun z ↦ by
    rw [hψ_d2 1 I z]
    have hB0 : utθ z - ut z * uθ z = 0 := by linarith [(hAB z).2]
    linear_combination -ψ z * hB0
  have hψ_wave : ∀ z, pd 1 (pd 1 ψ) z - pd I (pd I ψ) z = α ^ 2 * ψ z := fun z ↦ by
    rw [hψ_d2 1 1 z, hψ_d2 I I z]
    have hA0 : A z = -α ^ 2 := (hAB z).1
    simp only [A, ut, uθ, utt, uθθ] at hA0
    linear_combination -ψ z * hA0
  have hψ_quad : ∀ z, ψ z * (pd 1 (pd 1 ψ) z + pd I (pd I ψ) z) -
      (pd 1 ψ z ^ 2 + pd I ψ z ^ 2) = 1 := fun z ↦ by
    rw [hψ_d2 1 1 z, hψ_d2 I I z, hψ_d1 1 z, hψ_d1 I z]
    have h1 : ψ z ^ 2 * Real.exp (2 * u z) = 1 := by
      simp only [ψ, sq, ← Real.exp_add]; rw [show -u z + -u z + 2 * u z = 0 by ring, Real.exp_zero]
    have hp := hpde_pd z
    simp only [utt, uθθ] at hp
    linear_combination -ψ z ^ 2 * hp + h1
  -- Separate variables: `ψ (t + θ * I) = G t + H θ` with `G'' = α² G` and `H'' = -α² H`.
  have hψ_sep0 : ∀ t θ : ℝ, ψ ((t : ℂ) + (θ : ℂ) * I) = (ψ (t : ℂ) - ψ 0) + ψ ((θ : ℂ) * I) := by
    intro t θ
    have hpt_const : ∀ s : ℝ, pd 1 ψ ((s : ℂ) + (θ : ℂ) * I) = pd 1 ψ (s : ℂ) := fun s ↦ by
      have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ pd 1 ψ ((s : ℂ) + (x : ℂ) * I)) 0 r := fun r ↦ by
        have h := hasDerivAt_im_slice s r ((pd_contDiff 1 hψ_cd).differentiable (by simp) _)
        rwa [← pd_comm 1 I hψ_cd, hψ_tθ] at h
      simpa using is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
        (fun r ↦ (hd r).deriv) θ 0
    have hd_t : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ ψ ((r : ℂ) + (θ : ℂ) * I) - ψ (r : ℂ)) 0 s :=
      fun s ↦ by
        have h1 := hasDerivAt_re_slice s θ (hψ_cd.differentiable (by simp) _)
        have h2 : HasDerivAt (fun r : ℝ ↦ ψ (r : ℂ)) (pd 1 ψ (s : ℂ)) s := by
          simpa using hasDerivAt_re_slice s 0 (hψ_cd.differentiable (by simp) _)
        refine (h1.sub h2).congr_deriv ?_
        rw [hpt_const s, sub_self]
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd_t s).differentiableAt)
      (fun s ↦ (hd_t s).deriv) t 0
    simp only [Complex.ofReal_zero, zero_add] at hconst
    linarith
  let G₀ : ℝ → ℝ := fun t ↦ ψ (t : ℂ) - ψ 0
  let H₀ : ℝ → ℝ := fun θ ↦ ψ ((θ : ℂ) * I)
  have hG₀_d1 : ∀ t : ℝ, HasDerivAt G₀ (pd 1 ψ (t : ℂ)) t := fun t ↦ by
    simpa [G₀] using (hasDerivAt_re_slice t 0 (hψ_cd.differentiable (by simp) _)).sub_const (ψ 0)
  have hG₀_d2 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ pd 1 ψ (s : ℂ)) (pd 1 (pd 1 ψ) (t : ℂ)) t := fun t ↦ by
    simpa using hasDerivAt_re_slice t 0 ((pd_contDiff 1 hψ_cd).differentiable (by simp) _)
  have hH₀_d1 : ∀ θ : ℝ, HasDerivAt H₀ (pd I ψ ((θ : ℂ) * I)) θ := fun θ ↦ by
    simpa [H₀] using hasDerivAt_im_slice 0 θ (hψ_cd.differentiable (by simp) _)
  have hH₀_d2 : ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ ↦ pd I ψ ((s : ℂ) * I)) (pd I (pd I ψ) ((θ : ℂ) * I)) θ :=
    fun θ ↦ by
      simpa using hasDerivAt_im_slice 0 θ ((pd_contDiff I hψ_cd).differentiable (by simp) _)
  -- Constant separation value `c := pd I (pd I ψ) 0 + α² H₀ 0`.
  let c : ℝ := pd I (pd I ψ) 0 + α ^ 2 * H₀ 0
  let G : ℝ → ℝ := fun t ↦ G₀ t + c / α ^ 2
  let H : ℝ → ℝ := fun θ ↦ H₀ θ - c / α ^ 2
  have hG_ode : ∀ t : ℝ, pd 1 (pd 1 ψ) (t : ℂ) = α ^ 2 * G t := fun t ↦ by
    have hw := hψ_wave (t : ℂ)
    have h2 : pd I (pd I ψ) (t : ℂ) = pd I (pd I ψ) 0 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ pd I (pd I ψ) (r : ℂ)) 0 s := fun s ↦ by
        have h := hasDerivAt_re_slice s 0 ((pd_contDiff I (pd_contDiff I hψ_cd)).differentiable
          (by simp) _)
        have h0 : pd 1 (pd I (pd I ψ)) ((s : ℂ) + (0 : ℝ) * I) = 0 := by
          rw [pd_comm 1 I (pd_contDiff I hψ_cd), show pd 1 (pd I ψ) = fun _ ↦ 0 from funext hψ_tθ]
          simp [pd]
        rw [h0] at h
        simpa using h
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    have hψt : ψ (t : ℂ) = G₀ t + H₀ 0 := by simp [G₀, H₀]
    rw [h2, hψt] at hw
    simp only [G, c]; field_simp [hα.ne']; linear_combination hw
  have hH_ode : ∀ θ : ℝ, pd I (pd I ψ) ((θ : ℂ) * I) = -α ^ 2 * H θ := fun θ ↦ by
    have hw := hψ_wave ((θ : ℂ) * I)
    have h1 : pd 1 (pd 1 ψ) ((θ : ℂ) * I) = pd 1 (pd 1 ψ) 0 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ pd 1 (pd 1 ψ) ((r : ℂ) * I)) 0 s := fun s ↦ by
        have h := hasDerivAt_im_slice 0 s ((pd_contDiff 1 (pd_contDiff 1 hψ_cd)).differentiable
          (by simp) _)
        have h0 : pd I (pd 1 (pd 1 ψ)) ((0 : ℝ) + (s : ℂ) * I) = 0 := by
          rw [← pd_comm 1 I (pd_contDiff 1 hψ_cd)]
          have hcomm : pd I (pd 1 ψ) = fun _ ↦ 0 := funext fun w ↦ by
            rw [← pd_comm 1 I hψ_cd, hψ_tθ]
          rw [hcomm]; simp [pd]
        rw [h0] at h
        simpa using h
      exact (is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        (fun s ↦ (hd s).deriv) θ 0).trans (by simp)
    have h10 : pd 1 (pd 1 ψ) 0 = c := by
      have := hψ_wave 0; simp only [c, H₀, Complex.ofReal_zero, zero_mul]; linarith
    rw [h1, h10] at hw
    simp only [H, H₀]; field_simp [hα.ne']; linear_combination -hw
  -- Solve `G'' = α² G` explicitly.
  let G' : ℝ → ℝ := fun t ↦ pd 1 ψ (t : ℂ)
  let Ap : ℝ := (G' 0 + α * G 0) / (2 * α)
  let Am : ℝ := (α * G 0 - G' 0) / (2 * α)
  have hG_sol : ∀ t, G t = Ap * Real.exp (α * t) + Am * Real.exp (-α * t) := fun t ↦ by
    let f₁ : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (G' s + α * G s)
    let f₂ : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (G' s - α * G s)
    have hf₁ : ∀ s, HasDerivAt f₁ 0 s := fun s ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (-α * r)) (-α * Real.exp (-α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-α)).exp
      have hg : HasDerivAt (fun r ↦ G' r + α * G r) (α ^ 2 * G s + α * G' s) s := by
        rw [← hG_ode s]; exact (hG₀_d2 s).add (((hG₀_d1 s).add_const _).const_mul α)
      refine (he.mul hg).congr_deriv ?_; ring
    have hf₂ : ∀ s, HasDerivAt f₂ 0 s := fun s ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id' s).const_mul α).exp
      have hg : HasDerivAt (fun r ↦ G' r - α * G r) (α ^ 2 * G s - α * G' s) s := by
        rw [← hG_ode s]; exact (hG₀_d2 s).sub (((hG₀_d1 s).add_const _).const_mul α)
      refine (he.mul hg).congr_deriv ?_; ring
    have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hf₁ s).differentiableAt)
      (fun s ↦ (hf₁ s).deriv) t 0
    have h2 := is_const_of_deriv_eq_zero (fun s ↦ (hf₂ s).differentiableAt)
      (fun s ↦ (hf₂ s).deriv) t 0
    simp only [f₁, f₂, mul_zero, Real.exp_zero, one_mul] at h1 h2
    have he1 : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
      rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero]
    have he2 : Real.exp (-α * t) * Real.exp (α * t) = 1 := by rw [mul_comm, he1]
    have hcomb : 2 * α * G t = Real.exp (α * t) * (G' 0 + α * G 0) -
        Real.exp (-α * t) * (G' 0 - α * G 0) := by
      calc 2 * α * G t = (Real.exp (α * t) * Real.exp (-α * t)) * (G' t + α * G t) -
            (Real.exp (-α * t) * Real.exp (α * t)) * (G' t - α * G t) := by
              rw [he1, he2, one_mul, one_mul]; ring
        _ = Real.exp (α * t) * (Real.exp (-α * t) * (G' t + α * G t)) -
            Real.exp (-α * t) * (Real.exp (α * t) * (G' t - α * G t)) := by ring
        _ = _ := by rw [h1, h2]
    have hcomb' : G t = (Real.exp (α * t) * (G' 0 + α * G 0) -
        Real.exp (-α * t) * (G' 0 - α * G 0)) / (2 * α) := by
      exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm (G t), hcomb])
    rw [hcomb']
    simp only [Ap, Am]; ring
  -- Solve `H'' = -α² H` explicitly.
  let H' : ℝ → ℝ := fun θ ↦ pd I ψ ((θ : ℂ) * I)
  let B₁ : ℝ := H 0
  let B₂ : ℝ := H' 0 / α
  have hH_sol : ∀ θ, H θ = B₁ * Real.cos (α * θ) + B₂ * Real.sin (α * θ) := fun θ ↦ by
    let c₁ : ℝ → ℝ := fun s ↦ H s * Real.cos (α * s) - (H' s / α) * Real.sin (α * s)
    let c₂ : ℝ → ℝ := fun s ↦ H s * Real.sin (α * s) + (H' s / α) * Real.cos (α * s)
    have hcos : ∀ s, HasDerivAt (fun r ↦ Real.cos (α * r)) (-α * Real.sin (α * s)) s := fun s ↦ by
      refine (((hasDerivAt_id' s).const_mul α).cos).congr_deriv ?_; ring
    have hsin : ∀ s, HasDerivAt (fun r ↦ Real.sin (α * r)) (α * Real.cos (α * s)) s := fun s ↦ by
      refine (((hasDerivAt_id' s).const_mul α).sin).congr_deriv ?_; ring
    have hH_d1 : ∀ s, HasDerivAt H (H' s) s := fun s ↦ (hH₀_d1 s).sub_const _
    have hc₁ : ∀ s, HasDerivAt c₁ 0 s := fun s ↦ by
      have hd1 := (hH_d1 s).mul (hcos s)
      have hd2 := ((hH₀_d2 s).div_const α).mul (hsin s)
      refine (hd1.sub hd2).congr_deriv ?_
      rw [hH_ode s]; dsimp only [H, H']; field_simp [hα.ne']; ring
    have hc₂ : ∀ s, HasDerivAt c₂ 0 s := fun s ↦ by
      have hd1 := (hH_d1 s).mul (hsin s)
      have hd2 := ((hH₀_d2 s).div_const α).mul (hcos s)
      refine (hd1.add hd2).congr_deriv ?_
      rw [hH_ode s]; dsimp only [H, H']; field_simp [hα.ne']; ring
    have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hc₁ s).differentiableAt)
      (fun s ↦ (hc₁ s).deriv) θ 0
    have h2 := is_const_of_deriv_eq_zero (fun s ↦ (hc₂ s).differentiableAt)
      (fun s ↦ (hc₂ s).deriv) θ 0
    simp only [c₁, c₂, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero] at h1 h2
    have h1' : H θ * Real.cos (α * θ) - (H' θ / α) * Real.sin (α * θ) = B₁ := by simpa [B₁] using h1
    have h2' : H θ * Real.sin (α * θ) + (H' θ / α) * Real.cos (α * θ) = B₂ := by
      simpa [B₂, zero_add] using h2
    have hcs := Real.cos_sq_add_sin_sq (α * θ)
    calc H θ = H θ * (Real.cos (α * θ) ^ 2 + Real.sin (α * θ) ^ 2) := by rw [hcs, mul_one]
      _ = (H θ * Real.cos (α * θ) - H' θ / α * Real.sin (α * θ)) * Real.cos (α * θ) +
            (H θ * Real.sin (α * θ) + H' θ / α * Real.cos (α * θ)) * Real.sin (α * θ) := by ring
      _ = B₁ * Real.cos (α * θ) + B₂ * Real.sin (α * θ) := by rw [h1', h2']
  -- Combine `ψ(t + θ I) = G t + H θ`.
  have hψ_formula : ∀ t θ : ℝ, ψ ((t : ℂ) + (θ : ℂ) * I) =
      Ap * Real.exp (α * t) + Am * Real.exp (-α * t) +
        B₁ * Real.cos (α * θ) + B₂ * Real.sin (α * θ) := fun t θ ↦ by
    rw [hψ_sep0 t θ, show (ψ (t : ℂ) - ψ 0) + ψ ((θ : ℂ) * I) = G t + H θ by simp [G, H, G₀, H₀],
      hG_sol t, hH_sol θ]; ring
  -- Algebraic relation `4 α² Ap Am = 1 + α² (B₁² + B₂²)` from `hψ_quad 0`.
  have hquad0 : 4 * α ^ 2 * Ap * Am = 1 + α ^ 2 * (B₁ ^ 2 + B₂ ^ 2) := by
    have hq := hψ_quad 0
    have hG0 : G 0 = Ap + Am := by simpa using hG_sol 0
    have hG'0 : G' 0 = α * (Ap - Am) := by simp only [Ap, Am]; field_simp [hα.ne']; ring
    have hH0 : H 0 = B₁ := rfl
    have hH'0 : H' 0 = α * B₂ := by simp only [B₂]; field_simp [hα.ne']
    have hψ0 : ψ 0 = Ap + Am + B₁ := by simpa using hψ_formula 0 0
    have hd11 : pd 1 (pd 1 ψ) 0 = α ^ 2 * (Ap + Am) := by simpa [hG0] using hG_ode 0
    have hd22 : pd I (pd I ψ) 0 = -α ^ 2 * B₁ := by simpa [hH0] using hH_ode 0
    have hd1 : pd 1 ψ 0 = α * (Ap - Am) := by simpa [G'] using hG'0
    have hd2 : pd I ψ 0 = α * B₂ := by simpa [H'] using hH'0
    rw [hψ0, hd11, hd22, hd1, hd2] at hq
    linear_combination hq
  -- Strict positivity `0 < Ap` and `0 < Am`.
  have hA_prod_pos : 0 < Ap * Am := by nlinarith [sq_nonneg B₁, sq_nonneg B₂]
  have hAp_pos : 0 < Ap := by
    by_contra hle; push Not at hle
    have hAp_neg : Ap < 0 := lt_of_le_of_ne hle (fun h0 ↦ by simp [h0] at hA_prod_pos)
    have hnegAp : 0 < -Ap := neg_pos.mpr hAp_neg
    have hAm_neg : Am < 0 := by nlinarith
    let t := max 0 (Real.log ((|B₁| + 1) / (-Ap)) / α)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hexp_ge : (|B₁| + 1) / (-Ap) ≤ Real.exp (α * t) := by
      have h1 : Real.log ((|B₁| + 1) / (-Ap)) ≤ α * t := by
        rw [mul_comm α t]; exact (div_le_iff₀ hα).mp (le_max_right _ _)
      calc (|B₁| + 1) / (-Ap) = Real.exp (Real.log ((|B₁| + 1) / (-Ap))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (α * t) := Real.exp_le_exp.mpr h1
    have hψt := hψ_pos (t : ℂ)
    have hval : ψ (t : ℂ) = Ap * Real.exp (α * t) + Am * Real.exp (-α * t) + B₁ := by
      simpa using hψ_formula t 0
    have hneg1 : Ap * Real.exp (α * t) ≤ -(|B₁| + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_ge hnegAp.le
      rw [mul_div_cancel₀ _ hnegAp.ne'] at h1; linarith
    have hneg2 : Am * Real.exp (-α * t) < 0 := mul_neg_of_neg_of_pos hAm_neg (Real.exp_pos _)
    linarith [le_abs_self B₁]
  have hAm_pos : 0 < Am := by nlinarith
  -- Periodicity forces `B₁ = B₂ = 0` when `α ∉ ℕ`.
  have hnonint : (∀ k : ℕ, α ≠ (k : ℝ)) → B₁ = 0 ∧ B₂ = 0 := fun hni ↦ by
    have hH_per : ∀ θ : ℝ, H (θ + 2 * Real.pi) = H θ := fun θ ↦ by
      simp only [H, H₀, ψ]
      have h1 := hu_per ((θ : ℂ) * I)
      have heq : ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + ((2 * Real.pi : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [heq, h1]
    have h2pi := hH_per 0
    have h2pi' : HasDerivAt H (H' (2 * Real.pi)) (0 + 2 * Real.pi) := by
      rw [zero_add]; exact (hH₀_d1 (2 * Real.pi)).sub_const _
    have h2pi_d : H' (2 * Real.pi) = H' 0 := by
      have hcomp : HasDerivAt (H ∘ fun θ ↦ θ + 2 * Real.pi) (H' (2 * Real.pi)) 0 := by
        convert h2pi'.comp 0 ((hasDerivAt_id' 0).add_const (2 * Real.pi)) using 1; simp
      rw [show (H ∘ fun θ ↦ θ + 2 * Real.pi) = H from funext hH_per] at hcomp
      exact hcomp.unique ((hH₀_d1 0).sub_const _)
    have hH'_sol : ∀ θ, H' θ = α * (-B₁ * Real.sin (α * θ) + B₂ * Real.cos (α * θ)) := fun θ ↦ by
      have hd1 : HasDerivAt H (H' θ) θ := (hH₀_d1 θ).sub_const _
      have hd2 : HasDerivAt (fun s ↦ B₁ * Real.cos (α * s) + B₂ * Real.sin (α * s))
          (α * (-B₁ * Real.sin (α * θ) + B₂ * Real.cos (α * θ))) θ := by
        have hc := (((hasDerivAt_id' θ).const_mul α).cos).const_mul B₁
        have hs := (((hasDerivAt_id' θ).const_mul α).sin).const_mul B₂
        refine (hc.add hs).congr_deriv ?_; ring
      rw [show (fun s ↦ B₁ * Real.cos (α * s) + B₂ * Real.sin (α * s)) = H from
        (funext hH_sol).symm] at hd2
      exact hd1.unique hd2
    have he1 : B₁ * Real.cos (α * (2 * Real.pi)) + B₂ * Real.sin (α * (2 * Real.pi)) = B₁ := by
      rw [zero_add, hH_sol (2 * Real.pi), hH_sol 0] at h2pi
      simpa using h2pi
    have he2 : -B₁ * Real.sin (α * (2 * Real.pi)) + B₂ * Real.cos (α * (2 * Real.pi)) = B₂ := by
      have h := h2pi_d
      rw [hH'_sol (2 * Real.pi), hH'_sol 0] at h
      simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_add, mul_one] at h
      exact mul_left_cancel₀ hα.ne' h
    have hcos_eq : (B₁ ^ 2 + B₂ ^ 2) * Real.cos (α * (2 * Real.pi)) = B₁ ^ 2 + B₂ ^ 2 := by
      linear_combination B₁ * he1 + B₂ * he2
    have hsq0 : B₁ ^ 2 + B₂ ^ 2 = 0 := by
      by_contra hne
      have hcos1 : Real.cos (α * (2 * Real.pi)) = 1 :=
        mul_left_cancel₀ hne (by simpa using hcos_eq)
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (α * (2 * Real.pi))).mp hcos1
      have hαk : α = (k : ℝ) :=
        mul_right_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (by linarith)
      have hk_nn : 0 ≤ k := by
        have : (0 : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast this
      exact hni k.toNat (by rw [hαk]; exact_mod_cast (Int.toNat_of_nonneg hk_nn).symm)
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨Ap, Am, B₁, B₂, hAp_pos, hAm_pos, hquad0, hnonint, hψ_formula⟩

/-! ### 2. Troyanov's Two-Point Classification Theorem -/

private lemma divisor_eq_twoPoint (g : ConeSphericalMetric)
    (hsupp : (g.divisor.support : Set (OnePoint ℂ)) ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) :
    let α : ℝ := g.divisor ((0 : ℂ) : OnePoint ℂ) + 1
    g.divisor = Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) +
      Finsupp.single (∞ : OnePoint ℂ) (α - 1) := by
  have heq := troyanov_equal_cone_angles g hsupp
  ext x
  classical
  simp only [Finsupp.add_apply, Finsupp.single_apply, add_sub_cancel_right]
  by_cases hx0 : x = ((0 : ℂ) : OnePoint ℂ)
  · subst hx0; simp
  · by_cases hxinf : x = ∞
    · subst hxinf; simp [heq]
    · have hnot : x ∉ (g.divisor.support : Set (OnePoint ℂ)) := fun hx ↦ by
        rcases hsupp hx with h1 | h2
        · exact hx0 h1
        · exact hxinf h2
      have h0 : g.divisor x = 0 := by simpa [Finsupp.mem_support_iff] using hnot
      simp [Ne.symm hx0, Ne.symm hxinf, h0]

private lemma coneMetric_eq_of_eq_on_ne_zero {g₁ g₂ : ConeSphericalMetric}
    (hdiv : g₁.divisor = g₂.divisor) (hdens : ∀ z : ℂ, z ≠ 0 → g₁.density z = g₂.density z) :
    g₁ = g₂ := by
  ext z
  · rcases eq_or_ne z 0 with rfl | hz0
    · by_cases hmem : ((0 : ℂ) : OnePoint ℂ) ∈ g₁.divisor.support
      · rw [g₁.density_eq_zero 0 hmem, g₂.density_eq_zero 0 (hdiv ▸ hmem)]
      · have hc1 : ContinuousAt g₁.density 0 := by
          have h := (g₁.smooth_log_density 0 hmem).continuousAt.rexp
          exact h.congr (by
            have hopen : IsOpen {w : ℂ | (w : OnePoint ℂ) ∉ g₁.divisor.support} :=
              g₁.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
            filter_upwards [hopen.mem_nhds hmem] with w hw
            exact Real.exp_log (g₁.density_pos w hw))
        have hc2 : ContinuousAt g₂.density 0 := by
          have hmem2 : ((0 : ℂ) : OnePoint ℂ) ∉ g₂.divisor.support := hdiv ▸ hmem
          have h := (g₂.smooth_log_density 0 hmem2).continuousAt.rexp
          exact h.congr (by
            have hopen : IsOpen {w : ℂ | (w : OnePoint ℂ) ∉ g₂.divisor.support} :=
              g₂.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
            filter_upwards [hopen.mem_nhds hmem2] with w hw
            exact Real.exp_log (g₂.density_pos w hw))
        have ht1 : Tendsto g₁.density (𝓝[≠] 0) (𝓝 (g₁.density 0)) :=
          hc1.tendsto.mono_left nhdsWithin_le_nhds
        have ht2 : Tendsto g₂.density (𝓝[≠] 0) (𝓝 (g₂.density 0)) :=
          hc2.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique ht1 (ht2.congr' (by
          filter_upwards [self_mem_nhdsWithin] with w hw; exact (hdens w hw).symm))
    · exact hdens z hz0
  · rw [hdiv]

/-- Troyanov's two-point classification theorem normalized at `{0, ∞}`: any spherical cone metric
`g` on `OnePoint ℂ` with conical support contained in `{0, ∞}` has equal cone parameter
`α = g.divisor 0 + 1 = g.divisor ∞ + 1 > 0`, and after a diagonal rescaling `scalingGL p hp`:
- if `α ∉ ℕ`, it is the canonical coaxial football metric `coaxialConeMetric α hα`;
- if `α = k ∈ ℕ` (`1 ≤ k`), it is a reducible integer-angle metric
  `reducibleIntegerConeMetric k hk b` with `0 ≤ b`. -/
theorem troyanov_twoPoint_classification (g : ConeSphericalMetric)
    (hsupp : (g.divisor.support : Set (OnePoint ℂ)) ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) :
    let α : ℝ := g.divisor ((0 : ℂ) : OnePoint ℂ) + 1
    ∃ hα : 0 < α,
      g.divisor ∞ + 1 = α ∧
      ((∀ k : ℕ, α ≠ (k : ℝ)) →
        ∃ (p : ℂ) (hp : p ≠ 0), g.pullback (scalingGL p hp) = coaxialConeMetric α hα) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), α = (k : ℝ) →
        ∃ (p : ℂ) (hp : p ≠ 0) (b : ℝ),
          0 ≤ b ∧ g.pullback (scalingGL p hp) = reducibleIntegerConeMetric k hk b) := by
  intro α
  have heq_div := troyanov_equal_cone_angles g hsupp
  obtain ⟨hα, _, hu_cd, hu_per, hu_pde, hdec_neg, hdec_pos⟩ := cylindrical_metric_setup g hsupp
  rw [← heq_div] at hdec_pos
  obtain ⟨Ap, Am, B₁, B₂, hAp, hAm, hquad, hnonint, hψ⟩ :=
    cylindrical_liouville_classification hα hu_cd hu_per hu_pde hdec_neg hdec_pos
  have hdiv_g := divisor_eq_twoPoint g hsupp
  -- Express `g.density (exp (t + θ I))` directly via `ψ(t + θ I)`.
  have hnotmem_nz : ∀ z : ℂ, z ≠ 0 → (z : OnePoint ℂ) ∉ g.divisor.support := fun z hz hmem ↦ by
    rcases hsupp hmem with h0 | hinf
    · exact hz (OnePoint.coe_injective h0)
    · exact OnePoint.coe_ne_infty z hinf
  have hdens_exp : ∀ t θ : ℝ,
      g.density (Complex.exp ((t : ℂ) + (θ : ℂ) * I)) =
        (Real.exp t * (Ap * Real.exp (α * t) + Am * Real.exp (-α * t) +
          B₁ * Real.cos (α * θ) + B₂ * Real.sin (α * θ))) ^ (-2 : ℤ) := fun t θ ↦ by
    have hpos := g.density_pos (Complex.exp ((t : ℂ) + (θ : ℂ) * I))
      (hnotmem_nz _ (Complex.exp_ne_zero _))
    have hψ' := hψ t θ
    have hre : ((t : ℂ) + (θ : ℂ) * I).re = t := by simp
    rw [show α = g.divisor ((0 : ℂ) : OnePoint ℂ) + 1 from rfl, ← hψ', zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← inv_pow, ← Real.exp_add]
    have hsum : t + -((1 / 2 : ℝ) * Real.log (g.density (Complex.exp ((t : ℂ) + (θ : ℂ) * I))) +
        ((t : ℂ) + (θ : ℂ) * I).re) =
        -(1 / 2) * Real.log (g.density (Complex.exp ((t : ℂ) + (θ : ℂ) * I))) := by rw [hre]; ring
    rw [hsum, ← Real.exp_neg, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * -(-(1 / 2) * Real.log (g.density (Complex.exp ((t : ℂ) + (θ : ℂ) * I)))) =
      Real.log (g.density (Complex.exp ((t : ℂ) + (θ : ℂ) * I))) by push_cast; ring,
      Real.exp_log hpos]
  have hdiv_pull : ∀ (p : ℂ) (hp : p ≠ 0),
      (g.pullback (scalingGL p hp)).divisor =
        Finsupp.single ((0 : ℂ) : OnePoint ℂ) (α - 1) +
          Finsupp.single (∞ : OnePoint ℂ) (α - 1) := fun p hp ↦ by
    ext x
    rw [divisor_pullback_scalingGL, hdiv_g]
    cases x with
    | infty => rw [scalingGL_smul_infty]
    | coe z =>
      simp only [scalingGL_smul_coe, Finsupp.add_apply]
      by_cases hz : z = 0
      · simp [hz]; dsimp only [α]; ring
      · simp [hz, mul_ne_zero hp hz]
  refine ⟨hα, by linarith, ?_, ?_⟩
  · -- Non-integer case: `B₁ = B₂ = 0`, rescale to `coaxialConeMetric α hα`.
    intro hni
    obtain ⟨hB₁, hB₂⟩ := hnonint hni
    let lam : ℝ := 2 * α * Ap
    have hlam : 0 < lam := by positivity
    let p₀ : ℝ := lam ^ (-(1 / α))
    have hp₀ : 0 < p₀ := Real.rpow_pos_of_pos hlam _
    let p : ℂ := (p₀ : ℂ)
    have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr hp₀.ne'
    refine ⟨p, hp, coneMetric_eq_of_eq_on_ne_zero
      (by rw [hdiv_pull p hp, coaxialConeMetric_divisor]) fun w hw ↦ ?_⟩
    rw [density_pullback_scalingGL g hp (hnotmem_nz _ (mul_ne_zero hp hw)),
      coaxialConeMetric_density,
      show coaxialConeDensity α w =
        4 * α ^ 2 * ‖w‖ ^ (2 * α - 2) / (1 + ‖w‖ ^ (2 * α)) ^ 2 from rfl]
    have hpw_ne : p * w ≠ 0 := mul_ne_zero hp hw
    have hpw_eq : p * w = Complex.exp ((Real.log ‖p * w‖ : ℂ) + (Complex.arg (p * w) : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hpw_ne),
        Complex.norm_mul_exp_arg_mul_I]
    rw [hpw_eq, hdens_exp, hB₁, hB₂]
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnp : ‖p‖ = p₀ := by simp [p, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp₀]
    have hnpw : ‖p * w‖ = p₀ * ‖w‖ := by rw [norm_mul, hnp]
    have hAm_eq : Am = 1 / (2 * α * lam) := by
      have hq' : 4 * α ^ 2 * Ap * Am = 1 := by simpa [α, hB₁, hB₂] using hquad
      dsimp only [α, lam] at hq' ⊢; field_simp [hα.ne', hAp.ne']; linear_combination hq'
    have hlam_p₀ : lam * p₀ ^ α = 1 := by
      rw [show p₀ ^ α = lam ^ (-(1 / α) * α) from (Real.rpow_mul hlam.le _ _).symm,
        show -(1 / α) * α = -1 by rw [neg_mul, one_div_mul_cancel hα.ne'], Real.rpow_neg_one,
        mul_inv_cancel₀ hlam.ne']
    have hexp_pos : Real.exp (α * Real.log ‖p * w‖) = p₀ ^ α * ‖w‖ ^ α := by
      rw [hnpw, Real.log_mul hp₀.ne' hnw.ne', mul_add, Real.exp_add,
        mul_comm α (Real.log p₀), Real.exp_mul, Real.exp_log hp₀,
        mul_comm α (Real.log ‖w‖), Real.exp_mul, Real.exp_log hnw]
    have hexp_neg : Real.exp (-α * Real.log ‖p * w‖) = (p₀ ^ α * ‖w‖ ^ α)⁻¹ := by
      rw [show -α * Real.log ‖p * w‖ = -(α * Real.log ‖p * w‖) by ring, Real.exp_neg, hexp_pos]
    have hbase : Real.exp (Real.log ‖p * w‖) *
        (Ap * Real.exp (α * Real.log ‖p * w‖) + Am * Real.exp (-α * Real.log ‖p * w‖) +
          0 * Real.cos (α * Complex.arg (p * w)) + 0 * Real.sin (α * Complex.arg (p * w))) =
        p₀ * (1 + ‖w‖ ^ (2 * α)) / (2 * α * ‖w‖ ^ (α - 1)) := by
      rw [Real.exp_log (norm_pos_iff.mpr hpw_ne), hexp_pos, hexp_neg, hnpw, hAm_eq]
      have h2a : ‖w‖ ^ (2 * α) = ‖w‖ ^ α * ‖w‖ ^ α := by
        rw [← Real.rpow_add hnw, two_mul]
      have ha1 : ‖w‖ * ‖w‖ ^ (α - 1) = ‖w‖ ^ α := by
        conv_lhs => arg 1; rw [← Real.rpow_one ‖w‖]
        rw [← Real.rpow_add hnw]; congr 1; ring
      have hp0a : 0 < p₀ ^ α := Real.rpow_pos_of_pos hp₀ α
      have hwa : 0 < ‖w‖ ^ α := Real.rpow_pos_of_pos hnw α
      have hwa1 : 0 < ‖w‖ ^ (α - 1) := Real.rpow_pos_of_pos hnw _
      have hAp_eq : Ap = lam / (2 * α) := by
        dsimp only [lam]; exact eq_div_of_mul_eq (mul_pos two_pos hα).ne' (by ring)
      have ht1 : Ap * (p₀ ^ α * ‖w‖ ^ α) = ‖w‖ ^ α / (2 * α) := by
        rw [hAp_eq]
        calc lam / (2 * α) * (p₀ ^ α * ‖w‖ ^ α) = (lam * p₀ ^ α) * ‖w‖ ^ α / (2 * α) := by ring
          _ = ‖w‖ ^ α / (2 * α) := by rw [hlam_p₀, one_mul]
      have ht2 : 1 / (2 * α * lam) * (p₀ ^ α * ‖w‖ ^ α)⁻¹ = 1 / (2 * α * ‖w‖ ^ α) := by
        calc 1 / (2 * α * lam) * (p₀ ^ α * ‖w‖ ^ α)⁻¹
            = 1 / (2 * α * (lam * p₀ ^ α) * ‖w‖ ^ α) := by
                field_simp [hα.ne', hlam.ne', hp0a.ne', hwa.ne']
          _ = 1 / (2 * α * ‖w‖ ^ α) := by rw [hlam_p₀, mul_one]
      rw [zero_mul, zero_mul, add_zero, add_zero, ht1, ht2]
      calc p₀ * ‖w‖ * (‖w‖ ^ α / (2 * α) + 1 / (2 * α * ‖w‖ ^ α))
          = p₀ * (‖w‖ * ‖w‖ ^ (α - 1)) * (1 + ‖w‖ ^ α * ‖w‖ ^ α) /
              (2 * α * ‖w‖ ^ α * ‖w‖ ^ (α - 1)) := by
            field_simp [hα.ne', hwa.ne', hwa1.ne']; ring
        _ = p₀ * (1 + ‖w‖ ^ (2 * α)) / (2 * α * ‖w‖ ^ (α - 1)) := by
            rw [ha1, ← h2a]; field_simp [hα.ne', hwa.ne', hwa1.ne']
    rw [hbase, hnp, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_pow,
      inv_div]
    have hsq1 : (‖w‖ ^ (α - 1)) ^ 2 = ‖w‖ ^ (2 * α - 2) := by
      rw [← Real.rpow_natCast (‖w‖ ^ (α - 1)) 2, ← Real.rpow_mul hnw.le]
      congr 1; push_cast; ring
    have h1w : 1 + ‖w‖ ^ (2 * α) ≠ 0 := by positivity
    rw [mul_pow, mul_pow, mul_pow, hsq1]
    field_simp [hp₀.ne', h1w]
    ring
  · -- Integer case: `α = k ≥ 1`, rescale and rotate to `reducibleIntegerConeMetric k hk b`.
    intro k hk hαk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    let ρ : ℝ := 2 * (k : ℝ) * Ap
    have hρ : 0 < ρ := by positivity
    let b : ℝ := (k : ℝ) * Real.sqrt (B₁ ^ 2 + B₂ ^ 2)
    have hb : 0 ≤ b := by positivity
    let u₀ : ℂ := if b = 0 then 1 else
      (((k : ℝ) * B₁ / b : ℝ) : ℂ) - (((k : ℝ) * B₂ / b : ℝ) : ℂ) * I
    have hu₀_norm : ‖u₀‖ = 1 := by
      by_cases hb0 : b = 0
      · simp [u₀, hb0]
      · simp only [u₀, hb0, ↓reduceIte]
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
          zero_sub]
        have hsq : ((k : ℝ) * B₁ / b) ^ 2 + (-(k : ℝ) * B₂ / b) ^ 2 = 1 := by
          have hb_sq : b ^ 2 = (k : ℝ) ^ 2 * (B₁ ^ 2 + B₂ ^ 2) := by
            simp only [b, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ B₁ ^ 2 + B₂ ^ 2)]
          field_simp [hb0]; linear_combination -hb_sq
        calc Real.sqrt _ = Real.sqrt (((k : ℝ) * B₁ / b) ^ 2 + (-(k : ℝ) * B₂ / b) ^ 2) := by
              congr 1; ring
          _ = 1 := by rw [hsq, Real.sqrt_one]
    have hu₀_re : b * u₀.re = (k : ℝ) * B₁ := by
      by_cases hb0 : b = 0
      · have hsq0 : B₁ ^ 2 + B₂ ^ 2 = 0 := by
          have h := mul_eq_zero.mp hb0
          rcases h with h1 | h2
          · exact absurd h1 hkpos.ne'
          · exact (Real.sqrt_eq_zero (by positivity)).mp h2
        have hB1 : B₁ = 0 := by nlinarith
        simp [hb0, hB1]
      · simp only [u₀, hb0, ↓reduceIte]
        rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        field_simp [hb0]; ring
    have hu₀_im : -b * u₀.im = (k : ℝ) * B₂ := by
      by_cases hb0 : b = 0
      · have hsq0 : B₁ ^ 2 + B₂ ^ 2 = 0 := by
          have h := mul_eq_zero.mp hb0
          rcases h with h1 | h2
          · exact absurd h1 hkpos.ne'
          · exact (Real.sqrt_eq_zero (by positivity)).mp h2
        have hB2 : B₂ = 0 := by nlinarith
        simp [hb0, hB2]
      · simp only [u₀, hb0, ↓reduceIte]
        rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          Complex.ofReal_im, Complex.I_re]
        field_simp [hb0]; ring
    -- Choose `q : ℂ` with `q ^ k = ρ * u₀` and set `p = q⁻¹`.
    let q : ℂ := ((ρ ^ (1 / (k : ℝ)) : ℝ) : ℂ) * Complex.exp ((Complex.arg u₀ / (k : ℝ) : ℝ) * I)
    have hq_pow : q ^ k = (ρ : ℂ) * u₀ := by
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (ρ ^ (1 / (k : ℝ))) k,
        ← Real.rpow_mul hρ.le, one_div_mul_cancel hkpos.ne', Real.rpow_one, ← Complex.exp_nat_mul]
      congr 1
      have hexp_eq : (k : ℂ) * ((Complex.arg u₀ / (k : ℝ) : ℝ) * I) = (Complex.arg u₀ : ℂ) * I := by
        push_cast; field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hkpos.ne']
      rw [hexp_eq]
      simpa [hu₀_norm] using Complex.norm_mul_exp_arg_mul_I u₀
    have hq_norm : ‖q‖ = ρ ^ (1 / (k : ℝ)) := by
      simp [q, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρ _),
        Complex.norm_exp]
    have hq_ne : q ≠ 0 := by
      rw [← norm_ne_zero_iff, hq_norm]; exact (Real.rpow_pos_of_pos hρ _).ne'
    let p : ℂ := q⁻¹
    have hp : p ≠ 0 := inv_ne_zero hq_ne
    refine ⟨p, hp, b, hb, coneMetric_eq_of_eq_on_ne_zero
      (by rw [hdiv_pull p hp, reducibleIntegerConeMetric_divisor, hαk]) fun w hw ↦ ?_⟩
    rw [density_pullback_scalingGL g hp (hnotmem_nz _ (mul_ne_zero hp hw)),
      reducibleIntegerConeMetric_density, reducibleIntegerConeDensity_def]
    have hpw_ne : p * w ≠ 0 := mul_ne_zero hp hw
    let t : ℝ := Real.log ‖p * w‖
    let θ : ℝ := Complex.arg (p * w)
    have hpw_eq : p * w = Complex.exp ((t : ℂ) + (θ : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hpw_ne),
        Complex.norm_mul_exp_arg_mul_I]
    rw [hpw_eq, hdens_exp t θ, show α = (k : ℝ) from hαk]
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnp : ‖p‖ = ‖q‖⁻¹ := norm_inv q
    have hq_pow_norm : ‖q‖ ^ k = ρ := by
      rw [← norm_pow, hq_pow, norm_mul, hu₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ]
    have hexp_t : Real.exp t = ‖w‖ / ‖q‖ := by
      rw [Real.exp_log (norm_pos_iff.mpr hpw_ne), norm_mul, hnp, inv_mul_eq_div]
    have hexp_kt : Real.exp ((k : ℝ) * t) = ‖w‖ ^ k / ρ := by
      rw [mul_comm, Real.exp_mul, hexp_t, Real.rpow_natCast, div_pow, hq_pow_norm]
    have hexp_neg_kt : Real.exp (-(k : ℝ) * t) = ρ / ‖w‖ ^ k := by
      rw [show -(k : ℝ) * t = -((k : ℝ) * t) by ring, Real.exp_neg, hexp_kt, inv_div]
    -- Compute `‖w ^ k + b‖ ^ 2` via `w = q * (p * w) = q * exp (t + θ I)`.
    have hwk_eq : w ^ k = ((ρ * Real.exp ((k : ℝ) * t) : ℝ) : ℂ) *
        (u₀ * Complex.exp (((k : ℝ) * θ : ℝ) * I)) := by
      have hw_eq : w = q * Complex.exp ((t : ℂ) + (θ : ℂ) * I) := by
        rw [← hpw_eq, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
      rw [hw_eq, mul_pow, hq_pow, ← Complex.exp_nat_mul]
      have harg : (k : ℂ) * ((t : ℂ) + (θ : ℂ) * I) =
          (((k : ℝ) * t : ℝ) : ℂ) + (((k : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp]
      push_cast; ring
    have hwk_norm_sq : ‖w ^ k + (b : ℂ)‖ ^ 2 =
        ‖w‖ ^ (2 * k) + 2 * b * ‖w‖ ^ k * (u₀.re * Real.cos ((k : ℝ) * θ) -
          u₀.im * Real.sin ((k : ℝ) * θ)) + b ^ 2 := by
      have hre_prod : (u₀ * Complex.exp (((k : ℝ) * θ : ℝ) * I)).re =
          u₀.re * Real.cos ((k : ℝ) * θ) - u₀.im * Real.sin ((k : ℝ) * θ) := by
        simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hprod_norm : ‖w ^ k‖ = ‖w‖ ^ k := norm_pow w k
      have hρe : ρ * Real.exp ((k : ℝ) * t) = ‖w‖ ^ k := by
        rw [hexp_kt]; field_simp [hρ.ne']
      rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, hprod_norm, ← pow_mul,
        mul_comm k 2, Complex.normSq_ofReal, ← sq]
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      rw [hwk_eq, hρe]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre_prod]
      ring
    have hAm_eq : Am = (1 + b ^ 2) / (2 * (k : ℝ) * ρ) := by
      have hα_val : g.divisor ((0 : ℂ) : OnePoint ℂ) + 1 = (k : ℝ) := hαk
      have hquad_k : 4 * (k : ℝ) ^ 2 * Ap * Am = 1 + b ^ 2 := by
        rw [hα_val] at hquad
        rw [hquad]
        simp only [b, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ B₁ ^ 2 + B₂ ^ 2)]
      simp only [ρ]; field_simp [hkpos.ne', hAp.ne']; linear_combination hquad_k
    have hAp_eq : Ap = ρ / (2 * (k : ℝ)) := by simp only [ρ]; field_simp [hkpos.ne']
    have hbase : Real.exp t * (Ap * Real.exp ((k : ℝ) * t) + Am * Real.exp (-(k : ℝ) * t) +
        B₁ * Real.cos ((k : ℝ) * θ) + B₂ * Real.sin ((k : ℝ) * θ)) =
        (1 + ‖w ^ k + (b : ℂ)‖ ^ 2) / (2 * (k : ℝ) * ‖q‖ * ‖w‖ ^ (k - 1)) := by
      rw [hexp_t, hexp_kt, hexp_neg_kt, hAp_eq, hAm_eq, hwk_norm_sq]
      have h2k : ‖w‖ ^ (2 * k) = ‖w‖ ^ k * ‖w‖ ^ k := by rw [two_mul, pow_add]
      have hk1 : ‖w‖ * ‖w‖ ^ (k - 1) = ‖w‖ ^ k := by
        conv_lhs => arg 1; rw [← pow_one ‖w‖]
        rw [← pow_add, Nat.add_sub_cancel' hk]
      have hwk_ne : ‖w‖ ^ k ≠ 0 := pow_ne_zero k hnw.ne'
      have hq_ne' : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
      have ht1 : ρ / (2 * (k : ℝ)) * (‖w‖ ^ k / ρ) = ‖w‖ ^ k / (2 * (k : ℝ)) := by
        field_simp [hρ.ne', hkpos.ne']
      have ht2 : (1 + b ^ 2) / (2 * (k : ℝ) * ρ) * (ρ / ‖w‖ ^ k) =
          (1 + b ^ 2) / (2 * (k : ℝ) * ‖w‖ ^ k) := by
        field_simp [hρ.ne', hkpos.ne', hwk_ne]
      have hB1' : B₁ = b * u₀.re / (k : ℝ) := by rw [hu₀_re]; field_simp [hkpos.ne']
      have hB2' : B₂ = -(b * u₀.im) / (k : ℝ) := by
        have h : -(b * u₀.im) = (k : ℝ) * B₂ := by linarith [hu₀_im]
        rw [h]; field_simp [hkpos.ne']
      have hk1' : ‖w‖ ^ (k - 1) = ‖w‖ ^ k / ‖w‖ := by rw [← hk1]; field_simp [hnw.ne']
      rw [ht1, ht2, h2k, hB1', hB2', hk1']
      field_simp [hkpos.ne', hwk_ne, hnw.ne', hq_ne']
      ring
    rw [hbase, hnp, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, div_pow,
      inv_div, inv_pow]
    have hrpow : (‖w‖ ^ (k - 1)) ^ 2 = ‖w‖ ^ (2 * (k : ℝ) - 2) := by
      rw [← pow_mul, ← Real.rpow_natCast ‖w‖ ((k - 1) * 2)]
      congr 1; rw [Nat.cast_mul, Nat.cast_sub hk]; push_cast; ring
    have hq_ne' : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq_ne
    have h1b_ne : 1 + ‖w ^ k + (b : ℂ)‖ ^ 2 ≠ 0 := by positivity
    rw [mul_pow, mul_pow, mul_pow, hrpow]
    field_simp [hq_ne', h1b_ne]
    ring

/-- General Troyanov two-point classification theorem on `OnePoint ℂ`: for any distinct points
`p₁ ≠ p₂ : OnePoint ℂ` and any spherical cone metric `g` with conical support contained in
`{p₁, p₂}`, `g.divisor p₁ = g.divisor p₂`, and setting `α = g.divisor p₁ + 1 > 0`, there is a
Möbius transformation `A ∈ GL (Fin 2) ℂ` mapping `0 ↦ p₁` and `∞ ↦ p₂` such that `g.pullback A`
is `coaxialConeMetric α hα` (when `α ∉ ℕ`) or `reducibleIntegerConeMetric k hk b` for some
`0 ≤ b` (when `α = k ∈ ℕ`, `1 ≤ k`). -/
theorem troyanov_twoPoint_classification_general (g : ConeSphericalMetric) {p₁ p₂ : OnePoint ℂ}
    (hp : p₁ ≠ p₂) (hsupp : (g.divisor.support : Set (OnePoint ℂ)) ⊆ {p₁, p₂}) :
    let α : ℝ := g.divisor p₁ + 1
    ∃ hα : 0 < α,
      g.divisor p₁ = g.divisor p₂ ∧
      ((∀ k : ℕ, α ≠ (k : ℝ)) →
        ∃ A : GL (Fin 2) ℂ,
          A • ((0 : ℂ) : OnePoint ℂ) = p₁ ∧ A • (∞ : OnePoint ℂ) = p₂ ∧
          g.pullback A = coaxialConeMetric α hα) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k), α = (k : ℝ) →
        ∃ (A : GL (Fin 2) ℂ) (b : ℝ),
          0 ≤ b ∧ A • ((0 : ℂ) : OnePoint ℂ) = p₁ ∧ A • (∞ : OnePoint ℂ) = p₂ ∧
          g.pullback A = reducibleIntegerConeMetric k hk b) := by
  let M₀ := mobiusOfTwoPoints hp
  let g₀ := g.pullback M₀
  have hsupp₀ : (g₀.divisor.support : Set (OnePoint ℂ)) ⊆ {((0 : ℂ) : OnePoint ℂ), ∞} := by
    intro x hx
    rw [Finset.mem_coe, g.divisor_pullback, mem_support_pullbackDivisor_iff] at hx
    have hmem := hsupp hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, MulAction.toPerm_apply] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl ((MulAction.injective M₀) (h1.trans (mobiusOfTwoPoints_smul_zero hp).symm))
    · exact Or.inr ((MulAction.injective M₀) (h2.trans (mobiusOfTwoPoints_smul_infty hp).symm))
  have hd0 : g₀.divisor ((0 : ℂ) : OnePoint ℂ) = g.divisor p₁ := by
    rw [g.divisor_pullback_apply, mobiusOfTwoPoints_smul_zero]
  have hdinf : g₀.divisor ∞ = g.divisor p₂ := by
    rw [g.divisor_pullback_apply, mobiusOfTwoPoints_smul_infty]
  obtain ⟨hα₀, hα_inf, hnonint, hint⟩ := troyanov_twoPoint_classification g₀ hsupp₀
  have hαeq : g₀.divisor ((0 : ℂ) : OnePoint ℂ) + 1 = g.divisor p₁ + 1 := by rw [hd0]
  have hα : 0 < g.divisor p₁ + 1 := hαeq ▸ hα₀
  refine ⟨hα, by linarith, ?_, ?_⟩
  · intro hni
    obtain ⟨p, hp0, hpull⟩ := hnonint (fun k hk ↦ hni k (hαeq ▸ hk))
    refine ⟨M₀ * scalingGL p hp0, ?_, ?_, ?_⟩
    · rw [mul_smul, scalingGL_smul_coe, mul_zero, mobiusOfTwoPoints_smul_zero]
    · rw [mul_smul, scalingGL_smul_infty, mobiusOfTwoPoints_smul_infty]
    · rw [← ConeSphericalMetric.pullback_mul, hpull]
      have hcongr : ∀ {a b : ℝ} (hab : a = b) (ha : 0 < a) (hb : 0 < b),
          coaxialConeMetric a ha = coaxialConeMetric b hb := by
        rintro a b rfl ha hb; rfl
      exact hcongr hαeq hα₀ hα
  · intro k hk hαk
    obtain ⟨p, hp0, b, hb, hpull⟩ := hint k hk (hαeq.trans hαk)
    refine ⟨M₀ * scalingGL p hp0, b, hb, ?_, ?_, ?_⟩
    · rw [mul_smul, scalingGL_smul_coe, mul_zero, mobiusOfTwoPoints_smul_zero]
    · rw [mul_smul, scalingGL_smul_infty, mobiusOfTwoPoints_smul_infty]
    · rw [← ConeSphericalMetric.pullback_mul]; exact hpull

end SphericalConeGeometry
