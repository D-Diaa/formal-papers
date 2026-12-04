module

public import Mathlib.Analysis.Complex.Liouville
public import PaperLib.Probability.RandomMatrixUniversality.ContourResolvent
public import PaperLib.Probability.RandomMatrixUniversality.BulkFourierMollifier

/-!
# Higher-Derivative Toolkit and Holomorphic Eigenvalue Extension

This file provides elementary inductive higher-derivative bounds for products, compositions,
multivariate partial-derivative compositions, and finite products (without Faà di Bruno
combinatorics), together with the contour-integral spectral isolation theorem and holomorphic
extension `holomorphicEigenvalue` of an isolated simple eigenvalue `λ_α(H₀ + s • V)`.

## Main definitions

* `ProbabilityTheory.holomorphicSpectralCount`: contour integral counting eigenvalues inside
  `ball c r`.
* `ProbabilityTheory.holomorphicEigenvalue`: holomorphic extension of an isolated simple eigenvalue
  `λ_α(H₀ + s • V)` to the complex disc `closedBall 0 T₀`.
* `ProbabilityTheory.holomorphicEigenvalueQ`: holomorphic extension of the level-repulsion
  functional `Q_α(H₀ + s • V)`.

## Main theorems

* `ProbabilityTheory.abs_iteratedDeriv_re_le_of_diffContOnCl`: Cauchy derivative estimate on the
  real axis for a holomorphic function on a disc.
* `ProbabilityTheory.abs_iteratedDeriv_mul_le`, `ProbabilityTheory.abs_iteratedDeriv_comp_le`,
  `ProbabilityTheory.abs_iteratedDeriv_euclidPartialDeriv_comp_le`,
  `ProbabilityTheory.abs_iteratedDeriv_prod_le`: inductive higher-derivative bounds.
* `ProbabilityTheory.spectral_isolation_on_Icc`: simplicity and contour isolation of
  `λ_α(H₀ + t • V)` for all real `t ∈ [-T₀, T₀]`.
* `ProbabilityTheory.holomorphicEigenvalue_diffContOnCl_and_bound`: holomorphicity, `‖s‖`-scaled
  perturbation bound, and real-axis identification of `holomorphicEigenvalue`.

## Source correspondence

Tao--Vu (2011), Acta Math. 206, §3–§4; Erdős--Yau--Yin (2012), Adv. Math. 229, §4.
-/

public section
noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Complex Matrix Metric MeasureTheory Topology

namespace ProbabilityTheory

/-! ### Elementary Higher-Derivative Toolkit -/

section HigherDerivToolkit

/-- Real-scalar elementary perturbation preserves Hermiticity. -/
theorem isHermitian_add_ofReal_smul {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (t : ℝ) :
    (H₀ + (t : ℂ) • V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hH₀.eq, hV.eq]

/-- If `f : ℝ → ℝ` is `C^(n+1)` at `t`, then `deriv f` is `C^n` at `t`. -/
theorem contDiffAt_deriv_of_contDiffAt_succ {f : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f t) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) t := by
  have hfd : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ f) t :=
    hf.fderiv_right (by norm_cast)
  have hclm : ContDiffAt ℝ (n : WithTop ℕ∞) (fun x : ℝ ↦ (fderiv ℝ f x) 1) t :=
    hfd.clm_apply contDiffAt_const
  exact hclm

/-- Real part of a holomorphic function on `ball 0 R` is smooth on `(-R, R)`. -/
theorem contDiffAt_re_of_differentiableOn {f : ℂ → ℂ} {R t : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (ht : |t| < R) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun x : ℝ ↦ (f (x : ℂ)).re) t := by
  have hmem : (t : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hana : AnalyticAt ℂ f (t : ℂ) := hf.analyticAt (isOpen_ball.mem_nhds hmem)
  have hcd_C : ContDiffAt ℂ (n : WithTop ℕ∞) f (t : ℂ) := hana.contDiffAt.of_le le_top
  have hcd_R : ContDiffAt ℝ (n : WithTop ℕ∞) f (t : ℂ) := hcd_C.restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ (n : WithTop ℕ∞) (fun x : ℝ ↦ f (x : ℂ)) t :=
    hcd_R.comp t Complex.ofRealCLM.contDiff.contDiffAt
  exact Complex.reCLM.contDiff.contDiffAt.comp t hcomp

/-- The `n`-th real derivative of `x ↦ (f (x : ℂ)).re` equals the real part of the `n`-th complex
derivative of `f` at `(t : ℂ)`. -/
theorem iteratedDeriv_re_of_differentiableOn {R : ℝ} :
    ∀ (n : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) R) →
      ∀ {t : ℝ}, |t| < R →
        iteratedDeriv n (fun x : ℝ ↦ (f (x : ℂ)).re) t = (iteratedDeriv n f (t : ℂ)).re
  | 0, f, _, t, _ => by simp [iteratedDeriv_zero]
  | n + 1, f, hf, t, ht => by
    have hIoo_mem : Set.Ioo (-R) R ∈ 𝓝 t :=
      isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp ht).1], (abs_lt.mp ht).2⟩
    have hev : deriv (fun x : ℝ ↦ (f (x : ℂ)).re) =ᶠ[𝓝 t]
        fun x : ℝ ↦ (deriv f (x : ℂ)).re := by
      filter_upwards [hIoo_mem] with x hx
      have hx_mem : (x : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨hx.1, hx.2⟩
      have hfd : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
        (hf.differentiableAt (isOpen_ball.mem_nhds hx_mem)).hasDerivAt
      have hre : HasDerivAt (fun y : ℝ ↦ (f (y : ℂ)).re) ((deriv f (x : ℂ)).re) x := by
        have h1 := (Complex.reCLM.hasFDerivAt.comp x hfd.comp_ofReal.hasFDerivAt).hasDerivAt
        simpa [Function.comp_def] using h1
      exact hre.deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_re_of_differentiableOn n (hf.deriv isOpen_ball) ht, ← iteratedDeriv_succ']

/-- Cauchy derivative estimate for the real restriction `x ↦ (f (x : ℂ)).re`. -/
theorem abs_iteratedDeriv_re_le_of_diffContOnCl {f : ℂ → ℂ} {R r_c C t : ℝ} (n : ℕ)
    (hr_c : 0 < r_c) (ht : |t| + r_c ≤ R)
    (hf : DiffContOnCl ℂ f (ball (0 : ℂ) R))
    (hC : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ C) :
    |iteratedDeriv n (fun x : ℝ ↦ (f (x : ℂ)).re) t| ≤
      (n.factorial : ℝ) * C * (r_c⁻¹) ^ n := by
  have htR : |t| < R := by linarith
  have hsub_ball : ball (t : ℂ) r_c ⊆ ball (0 : ℂ) R := by
    intro z hz
    rw [mem_ball_zero_iff]
    have h1 : ‖z - (t : ℂ)‖ < r_c := mem_ball_iff_norm.mp hz
    have h2 : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
      _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ < r_c + |t| := by linarith
      _ ≤ R := by linarith
  have hsub_sph : sphere (t : ℂ) r_c ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    have h1 : ‖z - (t : ℂ)‖ = r_c := mem_sphere_iff_norm.mp hz
    have h2 : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    calc ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
      _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ = r_c + |t| := by linarith
      _ ≤ R := by linarith
  have hf_sub : DiffContOnCl ℂ f (ball (t : ℂ) r_c) := hf.mono hsub_ball
  rw [iteratedDeriv_re_of_differentiableOn n hf.differentiableOn htR]
  have h1 : |(iteratedDeriv n f (t : ℂ)).re| ≤ ‖iteratedDeriv n f (t : ℂ)‖ :=
    Complex.abs_re_le_norm _
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr_c hf_sub
    (fun z hz ↦ hC z (hsub_sph hz))
  refine h1.trans (h2.trans_eq ?_)
  rw [div_eq_mul_inv, inv_pow]

/-- Inductive higher-derivative bound for products `f * g` (without binomial combinatorics). -/
theorem abs_iteratedDeriv_mul_le :
    ∀ {n : ℕ} {f g : ℝ → ℝ} {t C₁ C₂ A : ℝ},
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ A →
      (∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) f s) →
      (∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) g s) →
      (∀ d ≤ n, ∀ᶠ s in 𝓝 t, |iteratedDeriv d f s| ≤ C₁ * A ^ d) →
      (∀ d ≤ n, ∀ᶠ s in 𝓝 t, |iteratedDeriv d g s| ≤ C₂ * A ^ d) →
      ∀ᶠ s in 𝓝 t, |iteratedDeriv n (fun x ↦ f x * g x) s| ≤ 2 ^ n * C₁ * C₂ * A ^ n
  | 0, f, g, t, C₁, C₂, A, hC₁, _, _, _, _, hf, hg => by
    filter_upwards [hf 0 le_rfl, hg 0 le_rfl] with s hfs hgs
    simp only [iteratedDeriv_zero, pow_zero, mul_one, one_mul, abs_mul] at hfs hgs ⊢
    exact mul_le_mul hfs hgs (abs_nonneg _) hC₁
  | n + 1, f, g, t, C₁, C₂, A, hC₁, hC₂, hA, hfd, hgd, hf, hg => by
    have hfd_n : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) f s := by
      filter_upwards [hfd] with s hs; exact hs.of_le (by norm_cast; omega)
    have hgd_n : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) g s := by
      filter_upwards [hgd] with s hs; exact hs.of_le (by norm_cast; omega)
    have hfd' : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) s := by
      filter_upwards [hfd] with s hs; exact contDiffAt_deriv_of_contDiffAt_succ hs
    have hgd' : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (deriv g) s := by
      filter_upwards [hgd] with s hs; exact contDiffAt_deriv_of_contDiffAt_succ hs
    have hderiv_eq : deriv (fun x ↦ f x * g x) =ᶠ[𝓝 t]
        fun x ↦ deriv f x * g x + f x * deriv g x := by
      filter_upwards [hfd, hgd] with s hfs hgs
      have hf1 : DifferentiableAt ℝ f s := hfs.differentiableAt (by simp)
      have hg1 : DifferentiableAt ℝ g s := hgs.differentiableAt (by simp)
      exact deriv_mul hf1 hg1
    have h1 := abs_iteratedDeriv_mul_le (n := n) (f := deriv f) (g := g)
      (C₁ := C₁ * A) (C₂ := C₂) (A := A) (mul_nonneg hC₁ hA) hC₂ hA hfd' hgd_n
      (fun d hd ↦ by
        filter_upwards [hf (d + 1) (by omega)] with s hs
        rw [← iteratedDeriv_succ']
        calc |iteratedDeriv (d + 1) f s| ≤ C₁ * A ^ (d + 1) := hs
          _ = (C₁ * A) * A ^ d := by rw [pow_succ']; ring)
      (fun d hd ↦ hg d (by omega))
    have h2 := abs_iteratedDeriv_mul_le (n := n) (f := f) (g := deriv g)
      (C₁ := C₁) (C₂ := C₂ * A) (A := A) hC₁ (mul_nonneg hC₂ hA) hA hfd_n hgd'
      (fun d hd ↦ hf d (by omega))
      (fun d hd ↦ by
        filter_upwards [hg (d + 1) (by omega)] with s hs
        rw [← iteratedDeriv_succ']
        calc |iteratedDeriv (d + 1) g s| ≤ C₂ * A ^ (d + 1) := hs
          _ = (C₂ * A) * A ^ d := by rw [pow_succ']; ring)
    filter_upwards [hderiv_eq.iteratedDeriv n, hfd', hgd_n, hfd_n, hgd', h1, h2] with
      s hs_eq hfs' hgs_n hfs_n hgs' hs1 hs2
    rw [iteratedDeriv_succ', hs_eq,
      iteratedDeriv_fun_add (hfs'.mul hgs_n) (hfs_n.mul hgs')]
    calc |iteratedDeriv n (fun x ↦ deriv f x * g x) s +
            iteratedDeriv n (fun x ↦ f x * deriv g x) s|
        ≤ |iteratedDeriv n (fun x ↦ deriv f x * g x) s| +
            |iteratedDeriv n (fun x ↦ f x * deriv g x) s| := abs_add_le _ _
      _ ≤ 2 ^ n * (C₁ * A) * C₂ * A ^ n + 2 ^ n * C₁ * (C₂ * A) * A ^ n := add_le_add hs1 hs2
      _ = 2 ^ (n + 1) * C₁ * C₂ * A ^ (n + 1) := by rw [pow_succ, pow_succ]; ring

/-- Inductive 1D higher-derivative chain-rule bound for `(iteratedDeriv j g) ∘ φ`. -/
theorem abs_iteratedDeriv_comp_iteratedDeriv_le {g φ : ℝ → ℝ} {t C_φ C_g A : ℝ} {n : ℕ}
    (hCφ : 1 ≤ C_φ) (hCg : 0 ≤ C_g) (hA : 0 ≤ A)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_bnd : ∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j g x| ≤ C_g)
    (hφd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) φ s)
    (hφ : ∀ d, 1 ≤ d → d ≤ n → ∀ᶠ s in 𝓝 t, |iteratedDeriv d φ s| ≤ C_φ * A ^ d) :
    ∀ m : ℕ, ∀ j : ℕ, j + m ≤ n →
      ∀ᶠ s in 𝓝 t, |iteratedDeriv m (fun x ↦ iteratedDeriv j g (φ x)) s| ≤
        (2 ^ m * C_φ) ^ m * C_g * A ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      intro j hj
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simp only [iteratedDeriv_zero, pow_zero, mul_one, one_mul]
      exact hg_bnd j (by omega) (φ s)
    | succ m =>
      intro j hj
      have hcontDiff_id (r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r g) :=
        contDiff_of_differentiable_iteratedDeriv fun s _ ↦ by
          rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
            ← iteratedDeriv_eq_iterate]
          exact hg.differentiable_iteratedDeriv (s + r)
            (WithTop.coe_lt_coe.mpr (by exact_mod_cast ENat.natCast_lt_top (s + r)))
      have hgj : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j g) := hcontDiff_id j
      have hgj1 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv (j + 1) g) := hcontDiff_id (j + 1)
      have hderiv_eq : deriv (fun x ↦ iteratedDeriv j g (φ x)) =ᶠ[𝓝 t]
          fun x ↦ iteratedDeriv (j + 1) g (φ x) * deriv φ x := by
        filter_upwards [hφd] with s hφs
        have h1 : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g (φ s)) (φ s) := by
          rw [iteratedDeriv_succ]
          exact (hgj.differentiable (by simp) (φ s)).hasDerivAt
        have h2 : HasDerivAt φ (deriv φ s) s :=
          (hφs.differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasDerivAt
        exact (h1.comp s h2).deriv
      have hcd_left : ∀ᶠ s in 𝓝 t,
          ContDiffAt ℝ (m : WithTop ℕ∞) (fun x ↦ iteratedDeriv (j + 1) g (φ x)) s := by
        filter_upwards [hφd] with s hφs
        exact (hgj1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp s
          (hφs.of_le (by exact_mod_cast (by omega : m ≤ n)))
      have hcd_right : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (m : WithTop ℕ∞) (deriv φ) s := by
        filter_upwards [hφd] with s hφs
        exact contDiffAt_deriv_of_contDiffAt_succ
          (hφs.of_le (by exact_mod_cast (by omega : m + 1 ≤ n)))
      have hbase_ge1 : 1 ≤ (2 : ℝ) ^ m * C_φ :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hCφ
      have hleft_bnd : ∀ d ≤ m, ∀ᶠ s in 𝓝 t,
          |iteratedDeriv d (fun x ↦ iteratedDeriv (j + 1) g (φ x)) s| ≤
            ((2 : ℝ) ^ m * C_φ) ^ m * C_g * A ^ d := by
        intro d hd
        filter_upwards [ih d (by omega) (j + 1) (by omega)] with s hs
        have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hd
        have hpow_le : ((2 : ℝ) ^ d * C_φ) ^ d ≤ ((2 : ℝ) ^ m * C_φ) ^ m := by
          calc ((2 : ℝ) ^ d * C_φ) ^ d
              ≤ ((2 : ℝ) ^ m * C_φ) ^ d := by gcongr
            _ ≤ ((2 : ℝ) ^ m * C_φ) ^ m := pow_le_pow_right₀ hbase_ge1 hd
        exact hs.trans (by gcongr)
      have hright_bnd : ∀ d ≤ m, ∀ᶠ s in 𝓝 t,
          |iteratedDeriv d (deriv φ) s| ≤ (C_φ * A) * A ^ d := by
        intro d hd
        filter_upwards [hφ (d + 1) (by omega) (by omega)] with s hs
        rw [← iteratedDeriv_succ']
        calc |iteratedDeriv (d + 1) φ s| ≤ C_φ * A ^ (d + 1) := hs
          _ = (C_φ * A) * A ^ d := by rw [pow_succ']; ring
      have hmul := abs_iteratedDeriv_mul_le (n := m)
        (f := fun x ↦ iteratedDeriv (j + 1) g (φ x)) (g := deriv φ)
        (C₁ := ((2 : ℝ) ^ m * C_φ) ^ m * C_g) (C₂ := C_φ * A) (A := A)
        (by positivity) (by positivity) hA hcd_left hcd_right hleft_bnd hright_bnd
      filter_upwards [hderiv_eq.iteratedDeriv m, hmul] with s hs_eq hs_mul
      rw [iteratedDeriv_succ', hs_eq]
      have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
      calc |iteratedDeriv m (fun x ↦ iteratedDeriv (j + 1) g (φ x) * deriv φ x) s|
          ≤ 2 ^ m * (((2 : ℝ) ^ m * C_φ) ^ m * C_g) * (C_φ * A) * A ^ m := hs_mul
        _ = ((2 : ℝ) ^ m * C_φ) ^ (m + 1) * C_g * A ^ (m + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ ((2 : ℝ) ^ (m + 1) * C_φ) ^ (m + 1) * C_g * A ^ (m + 1) := by gcongr

/-- Inductive 1D higher-derivative chain-rule bound for `g ∘ φ`. -/
theorem abs_iteratedDeriv_comp_le {g φ : ℝ → ℝ} {t C_φ C_g A : ℝ} {n : ℕ}
    (hCφ : 1 ≤ C_φ) (hCg : 0 ≤ C_g) (hA : 0 ≤ A)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_bnd : ∀ j ≤ n, ∀ x : ℝ, |iteratedDeriv j g x| ≤ C_g)
    (hφd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) φ s)
    (hφ : ∀ d, 1 ≤ d → d ≤ n → ∀ᶠ s in 𝓝 t, |iteratedDeriv d φ s| ≤ C_φ * A ^ d)
    {m : ℕ} (hm : m ≤ n) :
    ∀ᶠ s in 𝓝 t, |iteratedDeriv m (fun x ↦ g (φ x)) s| ≤ (2 ^ m * C_φ) ^ m * C_g * A ^ m := by
  simpa only [iteratedDeriv_zero] using
    abs_iteratedDeriv_comp_iteratedDeriv_le hCφ hCg hA hg hg_bnd hφd hφ m 0 (by omega)

/-- Inductive multivariate higher-derivative chain-rule bound for `(euclidPartialDeriv α G) ∘ ψ`. -/
theorem abs_iteratedDeriv_euclidPartialDeriv_comp_le {k n : ℕ} (hk : 1 ≤ k)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : ContDiff ℝ n G)
    {ψ_coord : Fin k → ℝ → ℝ} {t C_φ B_G A : ℝ}
    (hCφ : 1 ≤ C_φ) (hBG : 0 ≤ B_G) (hA : 0 ≤ A)
    (hG_bnd : ∀ α : MultiIndex k, α.degree ≤ n → ∀ x, |euclidPartialDeriv α G x| ≤ B_G)
    (hψd : ∀ r : Fin k, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (ψ_coord r) s)
    (hψ : ∀ r : Fin k, ∀ d, 1 ≤ d → d ≤ n →
      ∀ᶠ s in 𝓝 t, |iteratedDeriv d (ψ_coord r) s| ≤ C_φ * A ^ d) :
    ∀ m : ℕ, ∀ α : MultiIndex k, α.degree + m ≤ n →
      ∀ᶠ s in 𝓝 t,
        |iteratedDeriv m
          (fun x ↦ euclidPartialDeriv α G (WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x)) s| ≤
          (2 ^ m * (k : ℝ) * C_φ) ^ m * B_G * A ^ m := by
  let ψ : ℝ → EuclideanSpace ℝ (Fin k) := fun x ↦ WithLp.toLp 2 fun r : Fin k ↦ ψ_coord r x
  have hψ_sum : ψ = fun x : ℝ ↦ ∑ r : Fin k, ψ_coord r x • EuclideanSpace.single r (1 : ℝ) := by
    ext x i
    simp [ψ, Pi.single_apply]
  have hψ_cd_all : ∀ᶠ s in 𝓝 t, ∀ r : Fin k, ContDiffAt ℝ (n : WithTop ℕ∞) (ψ_coord r) s :=
    Filter.eventually_all.mpr hψd
  have hψ_cd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) ψ s := by
    filter_upwards [hψ_cd_all] with s hs
    rw [hψ_sum]
    exact ContDiffAt.sum fun r _ ↦ (hs r).smul contDiffAt_const
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      intro α hα
      refine Filter.Eventually.of_forall fun s ↦ ?_
      simp only [iteratedDeriv_zero, pow_zero, mul_one, one_mul]
      exact hG_bnd α (by omega) (ψ s)
    | succ m =>
      intro α hα
      have hGα : ContDiff ℝ ((n - α.degree : ℕ) : WithTop ℕ∞) (euclidPartialDeriv α G) :=
        contDiff_euclidPartialDeriv α hG (by omega)
      have hderiv_eq : deriv (fun x ↦ euclidPartialDeriv α G (ψ x)) =ᶠ[𝓝 t]
          fun x ↦ ∑ r : Fin k,
            euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x := by
        filter_upwards [hψ_cd_all] with s hs
        have hψ_der : HasDerivAt ψ
            (∑ r : Fin k, deriv (ψ_coord r) s • EuclideanSpace.single r (1 : ℝ)) s := by
          rw [hψ_sum]
          exact HasDerivAt.fun_sum fun r _ ↦
            ((hs r).differentiableAt (by exact_mod_cast (by omega : n ≠ 0))).hasDerivAt.smul_const
              (EuclideanSpace.single r (1 : ℝ))
        have hGα_diff : DifferentiableAt ℝ (euclidPartialDeriv α G) (ψ s) :=
          hGα.contDiffAt.differentiableAt (by exact_mod_cast (by omega : n - α.degree ≠ 0))
        have hcomp := hGα_diff.hasFDerivAt.comp_hasDerivAt s hψ_der
        change deriv (euclidPartialDeriv α G ∘ ψ) s = _
        rw [hcomp.deriv, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, fderiv_euclidPartialDeriv_single α r hG (by omega) (ψ s), smul_eq_mul,
          mul_comm]
      have hdeg_r (r : Fin k) : (α + Pi.single r 1).degree = α.degree + 1 := by
        rw [MultiIndex.degree_add, MultiIndex.degree_single]
      have hbase_ge1 : 1 ≤ (2 : ℝ) ^ m * (k : ℝ) * C_φ :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hk_ge1) hCφ
      have hterm_cd (r : Fin k) : ∀ᶠ s in 𝓝 t,
          ContDiffAt ℝ (m : WithTop ℕ∞)
            (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x) s := by
        have hGr : ContDiff ℝ ((n - (α + Pi.single r 1).degree : ℕ) : WithTop ℕ∞)
            (euclidPartialDeriv (α + Pi.single r 1) G) :=
          contDiff_euclidPartialDeriv (α + Pi.single r 1) hG (by rw [hdeg_r r]; omega)
        filter_upwards [hψ_cd, hψd r] with s hψs hψrs
        have h1 : ContDiffAt ℝ (m : WithTop ℕ∞)
            (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x)) s :=
          (hGr.contDiffAt.of_le (by exact_mod_cast (by rw [hdeg_r r]; omega : m ≤ _))).comp s
            (hψs.of_le (by exact_mod_cast (by omega : m ≤ n)))
        have h2 : ContDiffAt ℝ (m : WithTop ℕ∞) (deriv (ψ_coord r)) s :=
          contDiffAt_deriv_of_contDiffAt_succ
            (hψrs.of_le (by exact_mod_cast (by omega : m + 1 ≤ n)))
        exact h1.mul h2
      have hterm_bnd (r : Fin k) : ∀ᶠ s in 𝓝 t,
          |iteratedDeriv m
            (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x) s| ≤
            2 ^ m * ((2 ^ m * (k : ℝ) * C_φ) ^ m * B_G) * (C_φ * A) * A ^ m := by
        have hGr : ContDiff ℝ ((n - (α + Pi.single r 1).degree : ℕ) : WithTop ℕ∞)
            (euclidPartialDeriv (α + Pi.single r 1) G) :=
          contDiff_euclidPartialDeriv (α + Pi.single r 1) hG (by rw [hdeg_r r]; omega)
        have hcd_L : ∀ᶠ s in 𝓝 t,
            ContDiffAt ℝ (m : WithTop ℕ∞)
              (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x)) s := by
          filter_upwards [hψ_cd] with s hψs
          exact (hGr.contDiffAt.of_le (by exact_mod_cast (by rw [hdeg_r r]; omega : m ≤ _))).comp s
            (hψs.of_le (by exact_mod_cast (by omega : m ≤ n)))
        have hcd_R : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (m : WithTop ℕ∞) (deriv (ψ_coord r)) s := by
          filter_upwards [hψd r] with s hψrs
          exact contDiffAt_deriv_of_contDiffAt_succ
            (hψrs.of_le (by exact_mod_cast (by omega : m + 1 ≤ n)))
        have hL_bnd : ∀ d ≤ m, ∀ᶠ s in 𝓝 t,
            |iteratedDeriv d (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x)) s| ≤
              ((2 : ℝ) ^ m * (k : ℝ) * C_φ) ^ m * B_G * A ^ d := by
          intro d hd
          filter_upwards [ih d (by omega) (α + Pi.single r 1) (by rw [hdeg_r r]; omega)] with s hs
          have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hd
          have hpow_le :
              ((2 : ℝ) ^ d * (k : ℝ) * C_φ) ^ d ≤ ((2 : ℝ) ^ m * (k : ℝ) * C_φ) ^ m := by
            calc ((2 : ℝ) ^ d * (k : ℝ) * C_φ) ^ d
                ≤ ((2 : ℝ) ^ m * (k : ℝ) * C_φ) ^ d := by gcongr
              _ ≤ ((2 : ℝ) ^ m * (k : ℝ) * C_φ) ^ m := pow_le_pow_right₀ hbase_ge1 hd
          exact hs.trans (by gcongr)
        have hR_bnd : ∀ d ≤ m, ∀ᶠ s in 𝓝 t,
            |iteratedDeriv d (deriv (ψ_coord r)) s| ≤ (C_φ * A) * A ^ d := by
          intro d hd
          filter_upwards [hψ r (d + 1) (by omega) (by omega)] with s hs
          rw [← iteratedDeriv_succ']
          calc |iteratedDeriv (d + 1) (ψ_coord r) s| ≤ C_φ * A ^ (d + 1) := hs
            _ = (C_φ * A) * A ^ d := by rw [pow_succ']; ring
        exact abs_iteratedDeriv_mul_le (n := m)
          (C₁ := ((2 : ℝ) ^ m * (k : ℝ) * C_φ) ^ m * B_G) (C₂ := C_φ * A) (A := A)
          (by positivity) (by positivity) hA hcd_L hcd_R hL_bnd hR_bnd
      have hterm_cd_all : ∀ᶠ s in 𝓝 t, ∀ r : Fin k,
          ContDiffAt ℝ (m : WithTop ℕ∞)
            (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x) s :=
        Filter.eventually_all.mpr hterm_cd
      have hterm_bnd_all : ∀ᶠ s in 𝓝 t, ∀ r : Fin k,
          |iteratedDeriv m
            (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x) s| ≤
            2 ^ m * ((2 ^ m * (k : ℝ) * C_φ) ^ m * B_G) * (C_φ * A) * A ^ m :=
        Filter.eventually_all.mpr hterm_bnd
      filter_upwards [hderiv_eq.iteratedDeriv m, hterm_cd_all, hterm_bnd_all] with
        s hs_eq hs_cd hs_bnd
      rw [iteratedDeriv_succ', hs_eq, iteratedDeriv_fun_sum fun r _ ↦ hs_cd r]
      have h2le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
      calc |∑ r : Fin k, iteratedDeriv m
              (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x) s|
          ≤ ∑ r : Fin k, |iteratedDeriv m
              (fun x ↦ euclidPartialDeriv (α + Pi.single r 1) G (ψ x) * deriv (ψ_coord r) x) s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin k, (2 ^ m * ((2 ^ m * (k : ℝ) * C_φ) ^ m * B_G) * (C_φ * A) * A ^ m) :=
            Finset.sum_le_sum fun r _ ↦ hs_bnd r
        _ = (k : ℝ) * (2 ^ m * ((2 ^ m * (k : ℝ) * C_φ) ^ m * B_G) * (C_φ * A) * A ^ m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (2 ^ m * (k : ℝ) * C_φ) ^ (m + 1) * B_G * A ^ (m + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ (2 ^ (m + 1) * (k : ℝ) * C_φ) ^ (m + 1) * B_G * A ^ (m + 1) := by gcongr

/-- Inductive higher-derivative bound for finite products `∏ r ∈ s, χ r`. -/
theorem abs_iteratedDeriv_prod_le {ι : Type*} {χ : ι → ℝ → ℝ}
    {t C_χ A : ℝ} {n : ℕ} (hCχ : 1 ≤ C_χ) (hA : 0 ≤ A) (s : Finset ι)
    (hχd : ∀ r ∈ s, ∀ᶠ x in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (χ r) x)
    (hχ : ∀ r ∈ s, ∀ d ≤ n, ∀ᶠ x in 𝓝 t, |iteratedDeriv d (χ r) x| ≤ C_χ * A ^ d) :
    (∀ᶠ x in 𝓝 t, ContDiffAt ℝ (n : WithTop ℕ∞) (fun y ↦ ∏ r ∈ s, χ r y) x) ∧
    (∀ d ≤ n, ∀ᶠ x in 𝓝 t,
      |iteratedDeriv d (fun y ↦ ∏ r ∈ s, χ r y) x| ≤ (2 ^ n * C_χ) ^ s.card * A ^ d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Filter.Eventually.of_forall fun _ ↦ by simpa using contDiffAt_const, fun d _ ↦ ?_⟩
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    cases d with
    | zero => simp [iteratedDeriv_zero]
    | succ d =>
      rw [iteratedDeriv_const]
      simp only [Nat.succ_ne_zero, ↓reduceIte, abs_zero]
      positivity
  | @insert a s ha ih =>
    have ⟨ih_cd, ih_bnd⟩ := ih (fun r hr ↦ hχd r (Finset.mem_insert_of_mem hr))
      (fun r hr ↦ hχ r (Finset.mem_insert_of_mem hr))
    have ha_cd := hχd a (Finset.mem_insert_self a s)
    have ha_bnd := hχ a (Finset.mem_insert_self a s)
    have hprod_eq : (fun y ↦ ∏ r ∈ insert a s, χ r y) =
        fun y ↦ χ a y * ∏ r ∈ s, χ r y := by
      ext y; exact Finset.prod_insert ha
    rw [hprod_eq, Finset.card_insert_of_notMem ha]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · filter_upwards [ha_cd, ih_cd] with x hxa hxs
      exact hxa.mul hxs
    · have hmul := abs_iteratedDeriv_mul_le (n := d)
        (f := χ a) (g := fun y ↦ ∏ r ∈ s, χ r y)
        (C₁ := C_χ) (C₂ := (2 ^ n * C_χ) ^ s.card) (A := A)
        (by linarith) (by positivity) hA
        (by filter_upwards [ha_cd] with x hx; exact hx.of_le (by exact_mod_cast hd))
        (by filter_upwards [ih_cd] with x hx; exact hx.of_le (by exact_mod_cast hd))
        (fun j hj ↦ ha_bnd j (by omega))
        (fun j hj ↦ ih_bnd j (by omega))
      filter_upwards [hmul] with x hx
      refine hx.trans ?_
      have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hd
      calc 2 ^ d * C_χ * (2 ^ n * C_χ) ^ s.card * A ^ d
          ≤ 2 ^ n * C_χ * (2 ^ n * C_χ) ^ s.card * A ^ d := by gcongr
        _ = (2 ^ n * C_χ) ^ (s.card + 1) * A ^ d := by rw [pow_succ']

/-- Continuity of `z ↦ (H₀ + s • V - z • 1)⁻¹.trace` on `Z` for fixed `s`. -/
theorem continuousOn_perturbed_resolvent_trace_slice {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ}
    {S : Set (ℂ × ℂ)} {s : ℂ} {Z : Set ℂ}
    (hU : ∀ p ∈ S, IsUnit (H₀ + p.1 • V - p.2 • 1))
    (hmap : ∀ z ∈ Z, (s, z) ∈ S) :
    ContinuousOn (fun z : ℂ ↦ (H₀ + s • V - z • 1)⁻¹.trace) Z := by
  have hcomp := (continuousOn_perturbed_resolvent_trace hU).comp
    (f := fun z : ℂ ↦ (s, z)) (continuous_const.prodMk continuous_id).continuousOn hmap
  simpa only [Function.comp_def] using hcomp

/-- Continuity of `z ↦ ((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹).trace` on `Z`,
proved in the entrywise matrix topology before opening `Matrix.Norms.L2Operator`. -/
theorem continuousOn_deriv_trace_perturbed_resolvent {m : ℕ} {H₀ V : Matrix (Fin m) (Fin m) ℂ}
    {S : Set (ℂ × ℂ)} {s : ℂ} {Z : Set ℂ}
    (hU : ∀ p ∈ S, IsUnit (H₀ + p.1 • V - p.2 • 1))
    (hmap : ∀ z ∈ Z, (s, z) ∈ S) :
    ContinuousOn
      (fun z : ℂ ↦ ((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹).trace) Z := by
  have hRc : ContinuousOn (fun z : ℂ ↦ (H₀ + s • V - z • 1)⁻¹) Z := by
    have hcomp := (continuousOn_perturbed_resolvent hU).comp
      (f := fun z : ℂ ↦ (s, z)) (continuous_const.prodMk continuous_id).continuousOn hmap
    simpa only [Function.comp_def] using hcomp
  have hmul : ContinuousOn
      (fun z : ℂ ↦ (H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹) Z :=
    (hRc.mul continuousOn_const).mul hRc
  have htr : Continuous (fun A : Matrix (Fin m) (Fin m) ℂ ↦ A.trace) :=
    continuous_finsetSum Finset.univ fun a _ ↦ (continuous_apply a).comp (continuous_apply a)
  exact htr.comp_continuousOn hmul

end HigherDerivToolkit

/-! ### Holomorphic Eigenvalue Definitions and Spectral Isolation -/

section HolomorphicSpectrum
open scoped Matrix.Norms.L2Operator

/-- Contour-integral eigenvalue count inside `ball c r` for `H₀ + s • V`. -/
def holomorphicSpectralCount {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ)
    (s : ℂ) : ℂ :=
  -((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (H₀ + s • V - z • 1)⁻¹.trace)

/-- Equation lemma for `holomorphicSpectralCount`. -/
theorem holomorphicSpectralCount_def {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ)
    (s : ℂ) :
    holomorphicSpectralCount H₀ V c r s =
      -((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (H₀ + s • V - z • 1)⁻¹.trace) := by
  unfold holomorphicSpectralCount; rfl

/-- Holomorphic extension of the isolated simple eigenvalue `λ_α(H₀ + s • V)` via a contour
integral around `c = λ_α(H₀)` of radius `r`. -/
def holomorphicEigenvalue {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ)
    (s : ℂ) : ℂ :=
  c - (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(c, r), (z - c) * ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)

/-- Equation lemma for `holomorphicEigenvalue`. -/
theorem holomorphicEigenvalue_def {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ)
    (s : ℂ) :
    holomorphicEigenvalue H₀ V c r s =
      c - (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), (z - c) * ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace) := by
  unfold holomorphicEigenvalue; rfl

/-- At `s = 0`, `holomorphicEigenvalue` equals the center `c`. -/
@[simp]
theorem holomorphicEigenvalue_zero {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ) :
    holomorphicEigenvalue H₀ V c r 0 = c := by
  rw [holomorphicEigenvalue_def]
  simp [circleIntegral]

/-- Holomorphic extension of the level-repulsion functional `Q_α(H₀ + s • V)`. -/
def holomorphicEigenvalueQ {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ)
    (s : ℂ) : ℂ :=
  ((m : ℂ) ^ 2)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ z in C(c, r), (z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ) *
      (H₀ + s • V - z • 1)⁻¹.trace)

/-- Equation lemma for `holomorphicEigenvalueQ`. -/
theorem holomorphicEigenvalueQ_def {m : ℕ} (H₀ V : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (r : ℝ)
    (s : ℂ) :
    holomorphicEigenvalueQ H₀ V c r s =
      ((m : ℂ) ^ 2)⁻¹ * ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), (z - holomorphicEigenvalue H₀ V c r s) ^ (-2 : ℤ) *
          (H₀ + s • V - z • 1)⁻¹.trace) := by
  unfold holomorphicEigenvalueQ; rfl

/-- Invertibility of `H₀ + s • V - z • 1` on `closedBall 0 T₀ ×ˢ sphere c r`. -/
theorem contour_resolvent_isUnit_on_prod {m : ℕ} (hm : 4 ≤ m) {δ ε M Λ : ℝ}
    (hδ_le : δ ≤ 1 / 4) (hε : 0 < ε) (hε_le : ε ≤ δ / 120)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hL : HasLocalResolventBound H₀ ε M Λ)
    (hΛ : Λ ≤ 1) (hnorm : ‖H₀‖ ≤ 24 * (m : ℝ) ^ (2 * ε)) (hM : ‖H₀‖ ≤ M - 2)
    (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hlog : ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (15 * ε))
    {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hL.isHermitian.eigenvalues₀ β ≠ hL.isHermitian.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hL.isHermitian α ≤ 4 * (m : ℝ) ^ (3 * δ))
    {s z : ℂ}
    (hs : s ∈ closedBall (0 : ℂ) ((448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹))
    (hz : z ∈ sphere (hL.isHermitian.eigenvalues₀ α : ℂ)
      ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2))) :
    IsUnit (H₀ + s • V - z • 1) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set K_R : ℝ := 112 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)
  have hKR : 0 < K_R := by positivity
  have hz_spec : z ∉ spectrum ℂ H₀ := contour_notMem_spectrum hm1 hL.isHermitian hsimple hQ hz
  have hU₀ : IsUnit (H₀ - z • 1) := by
    simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.1 hz_spec).neg
  have hR₀ : ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R :=
    contour_norm_inv_apply_le hm hδ_le hε hε_le hL hΛ hnorm hM hsimple hQ hlog hz
  have hs' : ‖s‖ ≤ (4 * K_R)⁻¹ := by
    have h4K : 4 * K_R = 448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε) := by dsimp only [K_R]; ring
    rw [h4K]
    exact mem_closedBall_zero_iff.mp hs
  exact isUnit_add_smul_sub_smul_one hU₀ hKR hR₀ hV hs'

/-- Simplicity and contour isolation of `λ_α(H₀ + t • V)` for all real `t ∈ [-T₀, T₀]`. -/
theorem spectral_isolation_on_Icc {m : ℕ} (hm : 4 ≤ m) {δ ε M Λ : ℝ}
    (hδ_le : δ ≤ 1 / 4) (hε : 0 < ε) (hε_le : ε ≤ δ / 120)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hL : HasLocalResolventBound H₀ ε M Λ)
    (hΛ : Λ ≤ 1) (hnorm : ‖H₀‖ ≤ 24 * (m : ℝ) ^ (2 * ε)) (hM : ‖H₀‖ ≤ M - 2)
    (hV_herm : V.IsHermitian) (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hlog : ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (15 * ε))
    {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hL.isHermitian.eigenvalues₀ β ≠ hL.isHermitian.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hL.isHermitian α ≤ 4 * (m : ℝ) ^ (3 * δ))
    {t : ℝ} (ht : t ∈ Set.Icc (-((448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹))
      ((448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹)) :
    let hHt := isHermitian_add_ofReal_smul hL.isHermitian hV_herm t
    let c : ℂ := (hL.isHermitian.eigenvalues₀ α : ℂ)
    let r : ℝ := (1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)
    (hHt.eigenvalues₀ α : ℂ) ∈ ball c r ∧
      (∀ β : Fin (Fintype.card (Fin m)), β ≠ α → (hHt.eigenvalues₀ β : ℂ) ∉ closedBall c r) ∧
      (∀ β : Fin (Fintype.card (Fin m)), β ≠ α → hHt.eigenvalues₀ β ≠ hHt.eigenvalues₀ α) := by
  intro hHt c r
  classical
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set K_R : ℝ := 112 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)
  set T₀ : ℝ := (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹
  have hKR : 0 < K_R := by positivity
  have hr_pos : 0 < r := by positivity
  have hT₀_pos : 0 < T₀ := by positivity
  have h4K : (4 * K_R)⁻¹ = T₀ := by dsimp only [K_R, T₀]; ring_nf
  have hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r, IsUnit (H₀ + p.1 • V - p.2 • 1) :=
    fun p hp ↦ contour_resolvent_isUnit_on_prod hm hδ_le hε hε_le hL hΛ hnorm hM hV hlog hsimple
      hQ hp.1 hp.2
  have hR₀_all (z : ℂ) (hz : z ∈ sphere c r) :
      IsUnit (H₀ - z • 1) ∧ ∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R := by
    have hz_spec := contour_notMem_spectrum hm1 hL.isHermitian hsimple hQ hz
    refine ⟨?_, contour_norm_inv_apply_le hm hδ_le hε hε_le hL hΛ hnorm hM hsimple hQ hlog hz⟩
    simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.1 hz_spec).neg
  have hp_dc : DiffContOnCl ℂ (holomorphicSpectralCount H₀ V c r) (ball (0 : ℂ) T₀) := by
    have hdc := diffContOnCl_two_pi_i_inv_circleIntegral_param (c := c) (r := r) (T₀ := T₀)
      (C_der := 8 * (m : ℝ) * K_R ^ 2) hr_pos hT₀_pos
      (f := fun s z ↦ (H₀ + s • V - z • 1)⁻¹.trace)
      (f' := fun s z ↦ -((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹).trace)
      (continuousOn_perturbed_resolvent_trace hU_prod)
      (fun s hs z hz ↦ hasDerivAt_trace_perturbed_resolvent (hR₀_all z hz).1 hKR (hR₀_all z hz).2
        hV (by rw [h4K]; exact mem_ball_zero_iff.mp hs))
      (fun s hs ↦
        (continuousOn_deriv_trace_perturbed_resolvent hU_prod
          fun z hz ↦ ⟨ball_subset_closedBall hs, hz⟩).neg)
      (fun s hs z hz ↦ norm_deriv_trace_perturbed_resolvent_le (hR₀_all z hz).1 hKR
        (hR₀_all z hz).2 hV (by rw [h4K]; exact (mem_ball_zero_iff.mp hs).le))
    have heq : holomorphicSpectralCount H₀ V c r =
        fun s ↦ -((2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, r), (H₀ + s • V - z • 1)⁻¹.trace) := by
      ext s; exact holomorphicSpectralCount_def H₀ V c r s
    rw [heq]
    exact hdc.neg
  have hmem_cb (u : ℝ) (hu : u ∈ Set.Icc (-T₀) T₀) : (u : ℂ) ∈ closedBall (0 : ℂ) T₀ := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hu
  have hno_sph (u : ℝ) (hu : u ∈ Set.Icc (-T₀) T₀) (β : Fin (Fintype.card (Fin m))) :
      ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ β : ℂ) ∉ sphere c r := by
    intro hmem
    have hU := hU_prod ((u : ℂ), _) ⟨hmem_cb u hu, hmem⟩
    have hns : ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ β : ℂ) ∉
        spectrum ℂ (H₀ + (u : ℂ) • V) := by
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
      have hneg := hU.neg
      rw [neg_sub] at hneg
      exact hneg
    rw [(isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).spectrum_eq_image_range] at hns
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    refine hns ⟨_, ⟨e β, rfl⟩, ?_⟩
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hp_card (u : ℝ) (hu : u ∈ Set.Icc (-T₀) T₀) :
      holomorphicSpectralCount H₀ V c r (u : ℂ) =
        ((Finset.univ.filter fun β : Fin (Fintype.card (Fin m)) ↦
          ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ β : ℂ) ∈
            ball c r).card : ℂ) := by
    set hHu := isHermitian_add_ofReal_smul hL.isHermitian hV_herm u
    have hcongr : Set.EqOn (fun z : ℂ ↦ (H₀ + (u : ℂ) • V - z • 1)⁻¹.trace)
        (fun z : ℂ ↦ ∑ β : Fin (Fintype.card (Fin m)), ((hHu.eigenvalues₀ β : ℂ) - z)⁻¹)
        (sphere c r) := by
      intro z hz
      have hU := hU_prod ((u : ℂ), z) ⟨hmem_cb u hu, hz⟩
      have hz_ns : z ∉ spectrum ℂ (H₀ + (u : ℂ) • V) := by
        rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
        have hneg := hU.neg
        rw [neg_sub] at hneg
        exact hneg
      exact trace_inv_sub_smul_one_eigenvalues₀ hHu hz_ns
    have hci (β : Fin (Fintype.card (Fin m))) :
        CircleIntegrable (fun z : ℂ ↦ ((hHu.eigenvalues₀ β : ℂ) - z)⁻¹) c r := by
      refine ContinuousOn.circleIntegrable hr_pos.le fun z hz ↦ ?_
      have hne : (hHu.eigenvalues₀ β : ℂ) - z ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hno_sph u hu β (heq ▸ hz)
      exact ((continuousAt_const.sub continuousAt_id).inv₀ hne).continuousWithinAt
    rw [holomorphicSpectralCount_def, circleIntegral.integral_congr hr_pos.le hcongr,
      circleIntegral.integral_fun_sum fun β _ ↦ hci β, Finset.smul_sum, ← Finset.sum_neg_distrib]
    have hterm (β : Fin (Fintype.card (Fin m))) :
        -((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), ((hHu.eigenvalues₀ β : ℂ) - z)⁻¹) =
          if (hHu.eigenvalues₀ β : ℂ) ∈ ball c r then (1 : ℂ) else 0 := by
      by_cases hball : (hHu.eigenvalues₀ β : ℂ) ∈ ball c r
      · simp only [hball, ↓reduceIte]
        rw [two_pi_i_inv_circleIntegral_inv_sub_of_mem_ball hball, neg_neg]
      · have hncb : (hHu.eigenvalues₀ β : ℂ) ∉ closedBall c r := by
          intro hcb
          have hle : dist (hHu.eigenvalues₀ β : ℂ) c ≤ r := mem_closedBall.mp hcb
          have hlt : ¬ dist (hHu.eigenvalues₀ β : ℂ) c < r := by rwa [← mem_ball]
          exact hno_sph u hu β (mem_sphere.mpr (le_antisymm hle (not_lt.mp hlt)))
        simp only [hball, ↓reduceIte]
        rw [two_pi_i_inv_circleIntegral_inv_sub_of_notMem_closedBall hr_pos hncb, neg_zero]
    simp_rw [hterm]
    simp [Finset.sum_boole]
  have hp_zero : (holomorphicSpectralCount H₀ V c r (0 : ℝ)).re = 1 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (-T₀) T₀ := ⟨by linarith, by linarith⟩
    rw [hp_card 0 h0mem]
    have hfilt : (Finset.univ.filter fun β : Fin (Fintype.card (Fin m)) ↦
        ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm 0).eigenvalues₀ β : ℂ) ∈
          ball c r) = {α} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have heq0 : (isHermitian_add_ofReal_smul hL.isHermitian hV_herm 0).eigenvalues₀ β =
          hL.isHermitian.eigenvalues₀ β := by
        congr 1; simp
      rw [heq0]
      constructor
      · intro hball
        by_contra hne
        have hgap : 2 * r ≤ |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
          contour_gap_ge hm1 hL.isHermitian hsimple hQ hne
        have hlt : |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| < r := by
          have h1 := mem_ball_iff_norm.mp hball
          dsimp only [c] at h1
          rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
        linarith
      · rintro rfl
        exact mem_ball_self hr_pos
    rw [hfilt]
    simp
  have hp_re_cont : ContinuousOn (fun u : ℝ ↦ (holomorphicSpectralCount H₀ V c r (u : ℂ)).re)
      (Set.Icc (-T₀) T₀) := by
    have h1 : ContinuousOn (holomorphicSpectralCount H₀ V c r) (closedBall (0 : ℂ) T₀) := by
      simpa [closure_ball (0 : ℂ) hT₀_pos.ne'] using hp_dc.continuousOn
    exact Complex.continuous_re.comp_continuousOn
      (h1.comp Complex.continuous_ofReal.continuousOn fun u hu ↦ hmem_cb u hu)
  have hcard_one (u : ℝ) (hu : u ∈ Set.Icc (-T₀) T₀) :
      (Finset.univ.filter fun β : Fin (Fintype.card (Fin m)) ↦
        ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ β : ℂ) ∈
          ball c r).card = 1 := by
    let g : ℝ → ℝ := fun x ↦ (holomorphicSpectralCount H₀ V c r (x : ℂ)).re
    have hg_int : ∀ x ∈ Set.Icc (-T₀) T₀, ∃ k : ℕ, g x = (k : ℝ) := fun x hx ↦
      ⟨(Finset.univ.filter fun β : Fin (Fintype.card (Fin m)) ↦
          ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm x).eigenvalues₀ β : ℂ) ∈
            ball c r).card,
        by simp only [g, hp_card x hx, Complex.natCast_re]⟩
    have hg_one : ∀ x ∈ Set.Icc (-T₀) T₀, g x = 1 := by
      intro x hx
      by_contra hne
      obtain ⟨k, hk⟩ := hg_int x hx
      have h_iv := isPreconnected_Icc.intermediate_value
        (show (0 : ℝ) ∈ Set.Icc (-T₀) T₀ from ⟨by linarith, by linarith⟩) hx hp_re_cont
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h_iv' := isPreconnected_Icc.intermediate_value hx
          (show (0 : ℝ) ∈ Set.Icc (-T₀) T₀ from ⟨by linarith, by linarith⟩) hp_re_cont
        have hk0 : k = 0 := by
          by_contra h0
          have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
          rw [hk] at hlt; linarith
        have hmem12 : (1 / 2 : ℝ) ∈ Set.Icc (g x) (g 0) := by
          rw [show g 0 = 1 from hp_zero, hk, hk0]; norm_num
        obtain ⟨y, hy, hgy⟩ := h_iv' hmem12
        obtain ⟨ky, hky⟩ := hg_int y hy
        change g y = 1 / 2 at hgy
        rw [hky] at hgy
        have hlt1 : ky < 1 := by exact_mod_cast (by linarith : (ky : ℝ) < 1)
        have hgt0 : 0 < ky := by exact_mod_cast (by linarith : (0 : ℝ) < ky)
        omega
      · have hk2 : (2 : ℝ) ≤ k := by
          have : (1 : ℝ) < k := by rw [← hk]; exact hgt
          have hk_gt : 1 < k := by exact_mod_cast this
          exact_mod_cast (by omega : 2 ≤ k)
        have h32 : (3 / 2 : ℝ) ∈ Set.Icc (g 0) (g x) := by
          rw [show g 0 = 1 from hp_zero, hk]
          constructor <;> linarith
        obtain ⟨y, hy, hgy⟩ := h_iv h32
        obtain ⟨ky, hky⟩ := hg_int y hy
        change g y = 3 / 2 at hgy
        rw [hky] at hgy
        have h1' : 1 < ky := by exact_mod_cast (by linarith : (1 : ℝ) < ky)
        have h2' : ky < 2 := by exact_mod_cast (by linarith : (ky : ℝ) < 2)
        omega
    have hgu := hg_one u hu
    simp only [g, hp_card u hu, Complex.natCast_re] at hgu
    exact_mod_cast hgu
  have hα_ball : (hHt.eigenvalues₀ α : ℂ) ∈ ball c r := by
    let φ : ℝ → ℝ := fun u ↦
      |(isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ α -
        hL.isHermitian.eigenvalues₀ α|
    have hφ_cont : Continuous φ := by
      have hmap : Continuous (fun u : ℝ ↦
          (⟨H₀ + (u : ℂ) • V, isHermitian_add_ofReal_smul hL.isHermitian hV_herm u⟩ :
            {A : Matrix (Fin m) (Fin m) ℂ // A.IsHermitian})) :=
        Continuous.subtype_mk
          (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)) _
      have heig : Continuous (fun u : ℝ ↦
          (isHermitian_add_ofReal_smul hL.isHermitian hV_herm u).eigenvalues₀ α) :=
        ((continuous_apply α).comp (Matrix.continuous_eigenvalues₀ (n := Fin m) (𝕜 := ℂ))).comp hmap
      exact (heig.sub continuous_const).abs
    have hφ_ne_r (u : ℝ) (hu : u ∈ Set.Icc (-T₀) T₀) : φ u ≠ r := by
      intro heq
      apply hno_sph u hu α
      rw [mem_sphere_iff_norm]
      dsimp only [c]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact heq
    have hφ_zero : φ 0 = 0 := by
      dsimp only [φ]
      have heq0 : (isHermitian_add_ofReal_smul hL.isHermitian hV_herm 0).eigenvalues₀ α =
          hL.isHermitian.eigenvalues₀ α := by congr 1; simp
      rw [heq0, sub_self, abs_zero]
    have hφ_lt : φ t < r := by
      by_contra hge
      have hle : r ≤ φ t := not_lt.mp hge
      have h_iv := isPreconnected_Icc.intermediate_value
        (show (0 : ℝ) ∈ Set.Icc (-T₀) T₀ from ⟨by linarith, by linarith⟩) ht hφ_cont.continuousOn
      obtain ⟨y, hy, hφy⟩ := h_iv ⟨by rw [hφ_zero]; exact hr_pos.le, hle⟩
      exact hφ_ne_r y hy hφy
    rw [mem_ball_iff_norm]
    dsimp only [c]
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hβ_out (β : Fin (Fintype.card (Fin m))) (hβα : β ≠ α) :
      (hHt.eigenvalues₀ β : ℂ) ∉ closedBall c r := by
    have hnot_ball : (hHt.eigenvalues₀ β : ℂ) ∉ ball c r := by
      intro hβ_ball
      set S := Finset.univ.filter fun γ : Fin (Fintype.card (Fin m)) ↦
        (hHt.eigenvalues₀ γ : ℂ) ∈ ball c r
      have hαS : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_ball⟩
      have hβS : β ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ_ball⟩
      have h1 : S.card = 1 := hcard_one t ht
      obtain ⟨γ, hSγ⟩ := Finset.card_eq_one.mp h1
      rw [hSγ, Finset.mem_singleton] at hαS hβS
      exact hβα (hβS.trans hαS.symm)
    intro hcb
    have hle : dist (hHt.eigenvalues₀ β : ℂ) c ≤ r := mem_closedBall.mp hcb
    have hlt : ¬ dist (hHt.eigenvalues₀ β : ℂ) c < r := by rwa [← mem_ball]
    exact hno_sph t ht β (mem_sphere.mpr (le_antisymm hle (not_lt.mp hlt)))
  refine ⟨hα_ball, hβ_out, fun β hβα heq ↦ ?_⟩
  exact hβ_out β hβα (by rw [heq]; exact ball_subset_closedBall hα_ball)

/-- Holomorphicity, `‖s‖`-proportional perturbation bound, and real-axis identification for
`holomorphicEigenvalue`. -/
theorem holomorphicEigenvalue_diffContOnCl_and_bound {m : ℕ} (hm : 4 ≤ m) {δ ε M Λ : ℝ}
    (hδ_le : δ ≤ 1 / 4) (hε : 0 < ε) (hε_le : ε ≤ δ / 120)
    {H₀ V : Matrix (Fin m) (Fin m) ℂ} (hL : HasLocalResolventBound H₀ ε M Λ)
    (hΛ : Λ ≤ 1) (hnorm : ‖H₀‖ ≤ 24 * (m : ℝ) ^ (2 * ε)) (hM : ‖H₀‖ ≤ M - 2)
    (hV_herm : V.IsHermitian) (hV : ∑ a : Fin m, ∑ b : Fin m, ‖V a b‖ ≤ 2)
    (hlog : ((Nat.log 2 (24 * m) + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ (15 * ε))
    {α : Fin (Fintype.card (Fin m))}
    (hsimple : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
      hL.isHermitian.eigenvalues₀ β ≠ hL.isHermitian.eigenvalues₀ α)
    (hQ : eigenvalueQ H₀ hL.isHermitian α ≤ 4 * (m : ℝ) ^ (3 * δ)) :
    let c : ℂ := (hL.isHermitian.eigenvalues₀ α : ℂ)
    let r : ℝ := (1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)
    let T₀ : ℝ := (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε))⁻¹
    DiffContOnCl ℂ (holomorphicEigenvalue H₀ V c r) (ball (0 : ℂ) T₀) ∧
      (∀ s ∈ closedBall (0 : ℂ) T₀,
        ‖holomorphicEigenvalue H₀ V c r s - c‖ ≤
          (‖s‖ / T₀) * ((1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2))) ∧
      (∀ t ∈ Set.Icc (-T₀) T₀,
        holomorphicEigenvalue H₀ V c r (t : ℂ) =
          ((isHermitian_add_ofReal_smul hL.isHermitian hV_herm t).eigenvalues₀ α : ℂ)) := by
  intro c r T₀
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set K_R : ℝ := 112 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)
  set K_R2 : ℝ := 128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε)
  have hKR : 0 < K_R := by positivity
  have hKR2 : 0 ≤ K_R2 := by positivity
  have hr_pos : 0 < r := by positivity
  have hT₀_pos : 0 < T₀ := by positivity
  have h4K : (4 * K_R)⁻¹ = T₀ := by dsimp only [K_R, T₀]; ring_nf
  have hU_prod : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r, IsUnit (H₀ + p.1 • V - p.2 • 1) :=
    fun p hp ↦ contour_resolvent_isUnit_on_prod hm hδ_le hε hε_le hL hΛ hnorm hM hV hlog hsimple
      hQ hp.1 hp.2
  have hR₀_all (z : ℂ) (hz : z ∈ sphere c r) :
      IsUnit (H₀ - z • 1) ∧
      (∀ a b : Fin m, ‖(H₀ - z • 1)⁻¹ a b‖ ≤ K_R) ∧
      (∀ a b : Fin m, ‖((H₀ - z • 1)⁻¹ * (H₀ - z • 1)⁻¹) a b‖ ≤ K_R2) := by
    have hz_spec := contour_notMem_spectrum hm1 hL.isHermitian hsimple hQ hz
    refine ⟨?_,
      contour_norm_inv_apply_le hm hδ_le hε hε_le hL hΛ hnorm hM hsimple hQ hlog hz,
      contour_norm_inv_sq_apply_le hm hδ_le hε hε_le hL hΛ hM hsimple hQ hz⟩
    simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.1 hz_spec).neg
  refine ⟨?_, ?_, ?_⟩
  · have htr0_cont : ContinuousOn (fun p : ℂ × ℂ ↦ (H₀ - p.2 • 1)⁻¹.trace)
        (closedBall (0 : ℂ) T₀ ×ˢ sphere c r) := by
      have hU0 : ∀ p ∈ closedBall (0 : ℂ) T₀ ×ˢ sphere c r,
          IsUnit (H₀ + (0 : ℂ) • V - p.2 • 1) := fun p hp ↦ by
        simpa using (hR₀_all p.2 hp.2).1
      have h1 := (continuousOn_perturbed_resolvent_trace (H₀ := H₀) (V := V)
        (S := (fun p : ℂ × ℂ ↦ ((0 : ℂ), p.2)) '' (closedBall (0 : ℂ) T₀ ×ˢ sphere c r))
        (by rintro _ ⟨p, hp, rfl⟩; exact hU0 p hp)).comp
        (continuous_const.prodMk continuous_snd).continuousOn (Set.mapsTo_image _ _)
      simpa [Function.comp_def] using h1
    have hf_cont : ContinuousOn
        (fun p : ℂ × ℂ ↦ (p.2 - c) * ((H₀ + p.1 • V - p.2 • 1)⁻¹.trace - (H₀ - p.2 • 1)⁻¹.trace))
        (closedBall (0 : ℂ) T₀ ×ˢ sphere c r) :=
      (continuous_snd.sub continuous_const).continuousOn.mul
        ((continuousOn_perturbed_resolvent_trace hU_prod).sub htr0_cont)
    have hdc := diffContOnCl_two_pi_i_inv_circleIntegral_param (c := c) (r := r) (T₀ := T₀)
      (C_der := r * (8 * (m : ℝ) * K_R ^ 2)) hr_pos hT₀_pos
      (f := fun s z ↦ (z - c) * ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace))
      (f' := fun s z ↦
        (z - c) * (-((H₀ + s • V - z • 1)⁻¹ * V * (H₀ + s • V - z • 1)⁻¹).trace))
      hf_cont
      (fun s hs z hz ↦
        ((hasDerivAt_trace_perturbed_resolvent (hR₀_all z hz).1 hKR (hR₀_all z hz).2.1 hV
          (by rw [h4K]; exact mem_ball_zero_iff.mp hs)).sub_const _).const_mul (z - c))
      (fun s hs ↦
        (continuous_id.sub continuous_const).continuousOn.mul
          (continuousOn_deriv_trace_perturbed_resolvent hU_prod
            fun z hz ↦ ⟨ball_subset_closedBall hs, hz⟩).neg)
      (fun s hs z hz ↦ by
        rw [norm_mul, mem_sphere_iff_norm.mp hz]
        exact mul_le_mul_of_nonneg_left
          (norm_deriv_trace_perturbed_resolvent_le (hR₀_all z hz).1 hKR (hR₀_all z hz).2.1 hV
            (by rw [h4K]; exact (mem_ball_zero_iff.mp hs).le)) hr_pos.le)
    have heq : holomorphicEigenvalue H₀ V c r =
        fun s ↦ c - (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, r), (z - c) * ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace) := by
      ext s; exact holomorphicEigenvalue_def H₀ V c r s
    rw [heq]
    exact diffContOnCl_const.sub hdc
  · intro s hs
    have hsub : holomorphicEigenvalue H₀ V c r s - c =
        -((2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, r), (z - c) * ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)) := by
      rw [holomorphicEigenvalue_def]; ring
    rw [hsub, norm_neg]
    have hpt : ∀ z ∈ sphere c r,
        ‖(z - c) * ((H₀ + s • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)‖ ≤
          r * (4 * ‖s‖ * K_R2) := fun z hz ↦ by
      rw [norm_mul, mem_sphere_iff_norm.mp hz]
      exact mul_le_mul_of_nonneg_left
        (norm_trace_perturbed_resolvent_sub_le (hR₀_all z hz).1 hKR hKR2 (hR₀_all z hz).2.1
          (hR₀_all z hz).2.2 hV (by rw [h4K]; exact mem_closedBall_zero_iff.mp hs)) hr_pos.le
    have hint := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr_pos.le hpt
    refine hint.trans ?_
    have hcoeff : r * (r * (4 * ‖s‖ * K_R2)) =
        (‖s‖ / T₀) * ((1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2 - 15 * ε)) := by
      have hr2 : r * r = (1 / 16 : ℝ) * (m : ℝ) ^ (-2 - 3 * δ) := by
        dsimp only [r]
        have : (m : ℝ) ^ (-1 - 3 * δ / 2) * (m : ℝ) ^ (-1 - 3 * δ / 2) =
            (m : ℝ) ^ (-2 - 3 * δ) := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        calc ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2)) *
              ((1 / 4 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2))
            = (1 / 16 : ℝ) * ((m : ℝ) ^ (-1 - 3 * δ / 2) * (m : ℝ) ^ (-1 - 3 * δ / 2)) := by ring
          _ = (1 / 16 : ℝ) * (m : ℝ) ^ (-2 - 3 * δ) := by rw [this]
      have hexp : (m : ℝ) ^ (-2 - 3 * δ) * (m : ℝ) ^ (1 + 3 * δ + 30 * ε) =
          (m : ℝ) ^ (3 * δ / 2 + 45 * ε) * (m : ℝ) ^ (-1 - 3 * δ / 2 - 15 * ε) := by
        rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]; congr 1; ring
      have hdiv : ‖s‖ / T₀ = ‖s‖ * (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)) := by
        dsimp only [T₀]; rw [div_inv_eq_mul]
      rw [hdiv]
      calc r * (r * (4 * ‖s‖ * K_R2))
          = (r * r) * (4 * ‖s‖ * K_R2) := by ring
        _ = ((1 / 16 : ℝ) * (m : ℝ) ^ (-2 - 3 * δ)) *
            (4 * ‖s‖ * (128 * (m : ℝ) ^ (1 + 3 * δ + 30 * ε))) := by rw [hr2]
        _ = 32 * ‖s‖ * ((m : ℝ) ^ (-2 - 3 * δ) * (m : ℝ) ^ (1 + 3 * δ + 30 * ε)) := by ring
        _ = 32 * ‖s‖ * ((m : ℝ) ^ (3 * δ / 2 + 45 * ε) *
            (m : ℝ) ^ (-1 - 3 * δ / 2 - 15 * ε)) := by rw [hexp]
        _ = ‖s‖ * (448 * (m : ℝ) ^ (3 * δ / 2 + 45 * ε)) *
            ((1 / 14 : ℝ) * (m : ℝ) ^ (-1 - 3 * δ / 2 - 15 * ε)) := by ring
    rw [hcoeff]
    have hm_rpow : (m : ℝ) ^ (-1 - 3 * δ / 2 - 15 * ε) ≤ (m : ℝ) ^ (-1 - 3 * δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm_rpow (by norm_num)) (by positivity)
  · intro t ht
    set hHt := isHermitian_add_ofReal_smul hL.isHermitian hV_herm t
    have hiso := spectral_isolation_on_Icc hm hδ_le hε hε_le hL hΛ hnorm hM hV_herm hV hlog
      hsimple hQ ht
    have ht_cb : (t : ℂ) ∈ closedBall (0 : ℂ) T₀ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ht
    have hci_res (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
        (hU : ∀ z ∈ sphere c r, IsUnit (A - z • 1)) :
        ∀ β : Fin (Fintype.card (Fin m)),
          CircleIntegrable (fun z : ℂ ↦ (z - c) * ((hA.eigenvalues₀ β : ℂ) - z)⁻¹) c r := by
      intro β
      refine ContinuousOn.circleIntegrable hr_pos.le fun z hz ↦ ?_
      have hne : (hA.eigenvalues₀ β : ℂ) - z ≠ 0 := by
        intro h0
        have hns : z ∉ spectrum ℂ A := by
          rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
          simpa [neg_sub] using (hU z hz).neg
        rw [hA.spectrum_eq_image_range] at hns
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
        refine hns ⟨_, ⟨e β, rfl⟩, ?_⟩
        rw [show hA.eigenvalues (e β) = hA.eigenvalues₀ β by
          simp [Matrix.IsHermitian.eigenvalues, e]]
        exact sub_eq_zero.mp h0
      exact ((continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_const.sub continuousAt_id).inv₀ hne)).continuousWithinAt
    have heval (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
        (hU : ∀ z ∈ sphere c r, IsUnit (A - z • 1))
        (hα_in : (hA.eigenvalues₀ α : ℂ) ∈ ball c r)
        (hβ_out : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
          (hA.eigenvalues₀ β : ℂ) ∉ closedBall c r) :
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ z in C(c, r), (z - c) * (A - z • 1)⁻¹.trace =
          -((hA.eigenvalues₀ α : ℂ) - c) := by
      have hcongr : Set.EqOn (fun z : ℂ ↦ (z - c) * (A - z • 1)⁻¹.trace)
          (fun z : ℂ ↦ ∑ β : Fin (Fintype.card (Fin m)),
            (z - c) * ((hA.eigenvalues₀ β : ℂ) - z)⁻¹) (sphere c r) := by
        intro z hz
        have hz_ns : z ∉ spectrum ℂ A := by
          rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
          have hneg := (hU z hz).neg
          rw [neg_sub] at hneg
          exact hneg
        dsimp only
        rw [trace_inv_sub_smul_one_eigenvalues₀ hA hz_ns, Finset.mul_sum]
      rw [circleIntegral.integral_congr hr_pos.le hcongr,
        circleIntegral.integral_fun_sum fun β _ ↦ hci_res A hA hU β, Finset.smul_sum,
        Finset.sum_eq_single α]
      · exact two_pi_i_inv_circleIntegral_sub_mul_inv_sub_of_mem_ball hα_in
      · intro β _ hβα
        exact two_pi_i_inv_circleIntegral_sub_mul_inv_sub_of_notMem_closedBall hr_pos
          (hβ_out β hβα)
      · intro h; exact absurd (Finset.mem_univ α) h
    have hci_t : CircleIntegrable (fun z : ℂ ↦ (z - c) * (H₀ + (t : ℂ) • V - z • 1)⁻¹.trace) c r :=
      ContinuousOn.circleIntegrable hr_pos.le
        ((continuous_id.sub continuous_const).continuousOn.mul
          (continuousOn_perturbed_resolvent_trace_slice hU_prod fun z hz ↦ ⟨ht_cb, hz⟩))
    have hci_0 : CircleIntegrable (fun z : ℂ ↦ (z - c) * (H₀ - z • 1)⁻¹.trace) c r := by
      have h0cb : (0 : ℂ) ∈ closedBall (0 : ℂ) T₀ := mem_closedBall_self hT₀_pos.le
      have h1 : CircleIntegrable (fun z : ℂ ↦ (z - c) * (H₀ + (0 : ℂ) • V - z • 1)⁻¹.trace) c r :=
        ContinuousOn.circleIntegrable hr_pos.le
          ((continuous_id.sub continuous_const).continuousOn.mul
            (continuousOn_perturbed_resolvent_trace_slice hU_prod fun z hz ↦ ⟨h0cb, hz⟩))
      simpa using h1
    have hsub_eq : (fun z : ℂ ↦
        (z - c) * ((H₀ + (t : ℂ) • V - z • 1)⁻¹.trace - (H₀ - z • 1)⁻¹.trace)) =
        (fun z : ℂ ↦ (z - c) * (H₀ + (t : ℂ) • V - z • 1)⁻¹.trace -
          (z - c) * (H₀ - z • 1)⁻¹.trace) := by
      ext z; ring
    have h0_eval : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∮ z in C(c, r), (z - c) * (H₀ - z • 1)⁻¹.trace = 0 := by
      have hβ0 : ∀ β : Fin (Fintype.card (Fin m)), β ≠ α →
          (hL.isHermitian.eigenvalues₀ β : ℂ) ∉ closedBall c r := fun β hβα ↦ by
        have hgap : 2 * r ≤ |hL.isHermitian.eigenvalues₀ β - hL.isHermitian.eigenvalues₀ α| :=
          contour_gap_ge hm1 hL.isHermitian hsimple hQ hβα
        intro hcb
        have hle := mem_closedBall_iff_norm.mp hcb
        dsimp only [c] at hle
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hle
        linarith
      have h1 := heval H₀ hL.isHermitian (fun z hz ↦ (hR₀_all z hz).1) (mem_ball_self hr_pos) hβ0
      simpa [c] using h1
    have ht_eval := heval (H₀ + (t : ℂ) • V) hHt (fun z hz ↦ hU_prod ((t : ℂ), z) ⟨ht_cb, hz⟩)
      hiso.1 hiso.2.1
    rw [holomorphicEigenvalue_def, hsub_eq, circleIntegral.integral_sub hci_t hci_0, smul_sub,
      ht_eval, h0_eval]
    ring

end HolomorphicSpectrum

end ProbabilityTheory
