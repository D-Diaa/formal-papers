module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Canonicalizer for Planar Discrete-Time Bifurcations

This module constructs the planar shear-and-scaling linear canonicalizer `linCanonP` and
establishes quantitative smoothness, conjugacy, and eigenvalue modulus bounds for a `C^5`
planar discrete-time family undergoing a transversal unit-circle crossing at `μ = 0` under
standard Lean axioms.

## Main declarations

- `Dynamics.linCanonP`: planar shear-and-scaling continuous linear map
  `(p₁, p₂) ↦ (p₁ + k₁ p₂, k₂ p₂)` (with `Dynamics.linCanonP_def`,
  `Dynamics.linCanonP_apply`, and operator-norm estimate `Dynamics.norm_linCanonP_sub_id`).
- `Dynamics.linCanon_conj_rotation`: explicit conjugacy of a planar linear map with complex
  eigenvalues `α ± i β` to the standard rotation-scaling normal form.
- `Dynamics.real_mvt_bound_ball`: mean-value Lipschitz bound at `0` on `closedBall 0 r`.
- `Dynamics.linear_canonicalizer_family`: parameter-dependent linear canonicalizer `P(μ)`,
  inverse `P_inv(μ)`, complex multiplier `λ(μ)`, and transversal crossing bounds.
-/

public section

open Filter Metric Set Topology

namespace Dynamics

/-- Planar shear-and-scaling continuous linear map `(p₁, p₂) ↦ (p₁ + k₁ p₂, k₂ p₂)`. -/
@[expose] noncomputable def linCanonP (k₁ k₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + k₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (k₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional equation for `Dynamics.linCanonP`. -/
theorem linCanonP_def (k₁ k₂ : ℝ) :
    linCanonP k₁ k₂ =
      (ContinuousLinearMap.fst ℝ ℝ ℝ + k₁ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (k₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
  rfl

/-- Pointwise evaluation of `Dynamics.linCanonP`. -/
@[simp] theorem linCanonP_apply (k₁ k₂ : ℝ) (p : ℝ × ℝ) :
    linCanonP k₁ k₂ p = (p.1 + k₁ * p.2, k₂ * p.2) :=
  rfl

/-- Operator-norm bound for `Dynamics.linCanonP k₁ k₂ - id` in terms of `|k₁|` and
`|k₂ - 1|`. -/
theorem norm_linCanonP_sub_id (k₁ k₂ : ℝ) :
    ‖linCanonP k₁ k₂ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ max |k₁| |k₂ - 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg k₁)) fun p ↦ ?_
  have hdiff : (linCanonP k₁ k₂ - ContinuousLinearMap.id ℝ (ℝ × ℝ)) p =
      (k₁ * p.2, (k₂ - 1) * p.2) := by
    simp only [sub_apply, linCanonP_apply, ContinuousLinearMap.id_apply]
    ext <;> dsimp <;> ring
  rw [hdiff]
  change max ‖k₁ * p.2‖ ‖(k₂ - 1) * p.2‖ ≤ max |k₁| |k₂ - 1| * ‖p‖
  have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |k₁| * |p.2| ≤ max |k₁| |k₂ - 1| * ‖p‖ :=
    mul_le_mul (le_max_left _ _) (by simpa [Real.norm_eq_abs] using hp2) (abs_nonneg _)
      (le_max_of_le_left (abs_nonneg _))
  have h2 : |k₂ - 1| * |p.2| ≤ max |k₁| |k₂ - 1| * ‖p‖ :=
    mul_le_mul (le_max_right _ _) (by simpa [Real.norm_eq_abs] using hp2) (abs_nonneg _)
      (le_max_of_le_left (abs_nonneg _))
  exact max_le h1 h2

private lemma clm_prod_matrix_apply (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ) :
    A p = ((A (1, 0)).1 * p.1 + (A (0, 1)).1 * p.2,
      (A (1, 0)).2 * p.1 + (A (0, 1)).2 * p.2) := by
  have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hp, map_add, map_smul, map_smul]
  ext <;> simp [smul_eq_mul] <;> ring

/-- Explicit shear-and-scaling conjugacy of a planar linear map with complex eigenvalues
`α ± i β` to the standard rotation-scaling normal form. -/
theorem linCanon_conj_rotation {a b c e d α β : ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hα : α = (a + e) / 2)
    (hdet : a * e - b * c = d ^ 2) (hsq : d ^ 2 - α ^ 2 = β ^ 2) :
    let P := linCanonP ((a - α) / β) (c / β)
    let Pinv := linCanonP (-((a - α) / c)) (β / c)
    (∀ p, P (Pinv p) = p) ∧ (∀ p, Pinv (P p) = p) ∧
    (∀ (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (A (1, 0)).1 = a → (A (0, 1)).1 = b → (A (1, 0)).2 = c → (A (0, 1)).2 = e →
      ∀ p, Pinv (A (P p)) = (α * p.1 - β * p.2, β * p.1 + α * p.2)) := by
  intro P Pinv
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun A ha hb hc_eq he p ↦ ?_⟩
  · ext
    · simp [P, Pinv]; field_simp [hc, hβ]; ring
    · simp [P, Pinv]; field_simp [hc, hβ]
  · ext
    · simp [P, Pinv]; field_simp [hc, hβ]; ring
    · simp [P, Pinv]; field_simp [hc, hβ]
  · rw [clm_prod_matrix_apply A (P p), ha, hb, hc_eq, he]
    simp only [P, Pinv, linCanonP_apply]
    have he_eq : e = 2 * α - a := by linarith
    have hbc : b * c = a * e - α ^ 2 - β ^ 2 := by linarith
    ext <;> dsimp
    · field_simp [hc, hβ]
      linear_combination p.2 * hbc + p.2 * α * he_eq
    · field_simp [hc, hβ]
      rw [he_eq]
      ring

/-- Mean-value Lipschitz bound at `0` on `closedBall 0 r` for a `C¹` scalar function. -/
theorem real_mvt_bound_ball {g : ℝ → ℝ} {r M : ℝ} (hr : 0 < r)
    (hg : ContDiffOn ℝ 1 g (Metric.ball 0 (2 * r)))
    (hbd : ∀ t ∈ Metric.closedBall (0 : ℝ) r, ‖fderiv ℝ g t‖ ≤ M) :
    ∀ μ ∈ Metric.closedBall (0 : ℝ) r, |g μ - g 0| ≤ M * |μ| := by
  intro μ hμ
  have hdiff : ∀ t ∈ Metric.closedBall (0 : ℝ) r, DifferentiableAt ℝ g t := fun t ht ↦
    (hg.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball (by linarith) ht))).differentiableAt (by norm_num)
  have hmvt := (convex_closedBall (0 : ℝ) r).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbd (Metric.mem_closedBall_self hr.le) hμ
  simpa [Real.norm_eq_abs, sub_zero] using hmvt

/-- Parameter-dependent linear canonicalizer `P(μ)`, inverse `P_inv(μ)`, complex multiplier
`λ(μ)`, and eigenvalue crossing estimates for a `C^5` planar discrete-time family undergoing a
transversal unit-circle crossing at `μ = 0`. -/
theorem linear_canonicalizer_family {F : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℝ → ℝ}
    {α₀ β₀ r_μ r_x : ℝ} (hr_μ : 0 < r_μ) (hr_x : 0 < r_x)
    (hF_smooth : ContDiffOn ℝ 5 (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x))
    (hd_smooth : ContDiffOn ℝ 2 d (Metric.ball (0 : ℝ) r_μ))
    (hd_zero : d 0 = 1) (hd_trans : 0 < deriv d 0)
    (hdet : ∀ μ ∈ Metric.ball (0 : ℝ) r_μ,
      (fderiv ℝ (F μ) (0, 0) (1, 0)).1 * (fderiv ℝ (F μ) (0, 0) (0, 1)).2 -
        (fderiv ℝ (F μ) (0, 0) (0, 1)).1 * (fderiv ℝ (F μ) (0, 0) (1, 0)).2 =
          (d μ) ^ 2)
    (hβ₀ : 0 < β₀) (hunit : α₀ ^ 2 + β₀ ^ 2 = 1)
    (hrot : ∀ v : ℝ × ℝ,
      fderiv ℝ (F 0) (0, 0) v = (α₀ * v.1 - β₀ * v.2, β₀ * v.1 + α₀ * v.2)) :
    let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun μ ↦ fderiv ℝ (F μ) (0, 0)
    let α : ℝ → ℝ := fun μ ↦ ((A μ (1, 0)).1 + (A μ (0, 1)).2) / 2
    let β : ℝ → ℝ := fun μ ↦ Real.sqrt (d μ ^ 2 - α μ ^ 2)
    let P : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      fun μ ↦ linCanonP (((A μ (1, 0)).1 - α μ) / β μ) ((A μ (1, 0)).2 / β μ)
    let P_inv : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      fun μ ↦ linCanonP (-(((A μ (1, 0)).1 - α μ) / (A μ (1, 0)).2))
        (β μ / (A μ (1, 0)).2)
    let lam : ℝ → ℂ := fun μ ↦ ⟨α μ, β μ⟩
    ∃ r_c ∈ Set.Ioo (0 : ℝ) r_μ, ∃ C_P ≥ (0 : ℝ), ∃ C_lam ≥ (0 : ℝ), ∃ C_μ > (0 : ℝ),
      (∀ μ ∈ Metric.closedBall (0 : ℝ) r_c,
        P μ 0 = 0 ∧ P_inv μ 0 = 0 ∧
        (∀ p, P μ (P_inv μ p) = p) ∧ (∀ p, P_inv μ (P μ p) = p) ∧
        (∀ z : ℂ, Complex.equivRealProdCLM.symm
          (P_inv μ (A μ (P μ (Complex.equivRealProdCLM z)))) = lam μ * z) ∧
        ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| ∧
        ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| ∧
        ‖lam μ - ⟨α₀, β₀⟩‖ ≤ C_lam * |μ| ∧
        1 / 2 ≤ d μ ∧
        (1 ≤ d μ → ‖lam μ‖ = d μ)) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) r_c,
        0 < d μ - 1 ∧ d μ - 1 ≤ (3 * deriv d 0 / 2) * μ ∧
        μ ≤ C_μ * (d μ - 1) ∧ ‖lam μ‖ = 1 + (d μ - 1)) := by
  intro A α β P P_inv lam
  have hDF_smooth : ContDiffOn ℝ 4 (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (F p.1) p.2)
      (Metric.ball (0 : ℝ) r_μ ×ˢ Metric.ball ((0, 0) : ℝ × ℝ) r_x) :=
    ContDiffOn.fderiv_right Metric.isOpen_ball hF_smooth
  have hA_smooth : ContDiffOn ℝ 4 A (Metric.ball (0 : ℝ) r_μ) := by
    have hcomp : A = (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (F p.1) p.2) ∘
        (fun μ : ℝ ↦ (μ, ((0, 0) : ℝ × ℝ))) := rfl
    rw [hcomp]
    refine hDF_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun μ hμ ↦ ?_
    exact ⟨hμ, Metric.mem_ball_self hr_x⟩
  have hA_c1 : ContDiffOn ℝ 1 A (Metric.ball (0 : ℝ) r_μ) := hA_smooth.of_le (by norm_num)
  have ha_c1 : ContDiffOn ℝ 1 (fun μ ↦ (A μ (1, 0)).1) (Metric.ball (0 : ℝ) r_μ) :=
    (hA_c1.clm_apply contDiffOn_const).fst
  have hc_c1 : ContDiffOn ℝ 1 (fun μ ↦ (A μ (1, 0)).2) (Metric.ball (0 : ℝ) r_μ) :=
    (hA_c1.clm_apply contDiffOn_const).snd
  have he_c1 : ContDiffOn ℝ 1 (fun μ ↦ (A μ (0, 1)).2) (Metric.ball (0 : ℝ) r_μ) :=
    (hA_c1.clm_apply contDiffOn_const).snd
  have hα_c1 : ContDiffOn ℝ 1 α (Metric.ball (0 : ℝ) r_μ) :=
    (ha_c1.add he_c1).div_const 2
  have hd_c1 : ContDiffOn ℝ 1 d (Metric.ball (0 : ℝ) r_μ) := hd_smooth.of_le (by norm_num)
  have hrad_c1 : ContDiffOn ℝ 1 (fun μ ↦ d μ ^ 2 - α μ ^ 2) (Metric.ball (0 : ℝ) r_μ) :=
    (hd_c1.pow 2).sub (hα_c1.pow 2)
  have hα0 : α 0 = α₀ := by simp [α, A, hrot]
  have hc0 : (A 0 (1, 0)).2 = β₀ := by simp [A, hrot]
  have hrad0 : d 0 ^ 2 - α 0 ^ 2 = β₀ ^ 2 := by
    rw [hd_zero, hα0]; linear_combination -hunit
  have hβ0 : β 0 = β₀ := by simp [β, hrad0, Real.sqrt_sq hβ₀.le]
  have hd_cont : ContinuousAt d 0 :=
    hd_c1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))
  have hc_cont : ContinuousAt (fun μ ↦ (A μ (1, 0)).2) 0 :=
    hc_c1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))
  have hrad_cont : ContinuousAt (fun μ ↦ d μ ^ 2 - α μ ^ 2) 0 :=
    hrad_c1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))
  have hdd_cont : ContinuousAt (deriv d) 0 := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ d) (Metric.ball (0 : ℝ) r_μ) :=
      hd_smooth.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
    have hder : ContinuousAt (fun μ ↦ fderiv ℝ d μ 1) 0 :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
        hfd.continuousOn).continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_μ))
    exact hder
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ),
      d μ ≥ 1 / 2 ∧ (A μ (1, 0)).2 ≥ β₀ / 2 ∧ d μ ^ 2 - α μ ^ 2 ≥ β₀ ^ 2 / 2 ∧
      |deriv d μ - deriv d 0| ≤ deriv d 0 / 2 := by
    have h1 : ∀ᶠ μ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < d μ :=
      hd_cont.eventually (lt_mem_nhds (by linarith [hd_zero]))
    have h2 : ∀ᶠ μ in 𝓝 (0 : ℝ), β₀ / 2 < (A μ (1, 0)).2 :=
      hc_cont.eventually (lt_mem_nhds (by linarith [hc0, hβ₀]))
    have h3 : ∀ᶠ μ in 𝓝 (0 : ℝ), β₀ ^ 2 / 2 < d μ ^ 2 - α μ ^ 2 :=
      hrad_cont.eventually (lt_mem_nhds (by
        have hpos : 0 < β₀ ^ 2 := sq_pos_of_pos hβ₀
        linarith [hrad0]))
    have h4 : ∀ᶠ μ in 𝓝 (0 : ℝ), deriv d μ ∈ Metric.ball (deriv d 0) (deriv d 0 / 2) :=
      hdd_cont.eventually (Metric.ball_mem_nhds (deriv d 0) (by linarith))
    exact (((h1.and h2).and (h3.and h4))).mono fun μ ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ↦
      ⟨a1.le, a2.le, a3.le, by simpa [Real.dist_eq] using a4.le⟩
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let r_c : ℝ := min (r_μ / 4) (δ / 4)
  have hr_c_pos : 0 < r_c := lt_min (by positivity) (by positivity)
  have hr_c_mem : r_c ∈ Set.Ioo (0 : ℝ) r_μ :=
    ⟨hr_c_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hball_sub : Metric.ball (0 : ℝ) (2 * r_c) ⊆ Metric.ball (0 : ℝ) r_μ :=
    Metric.ball_subset_ball (by
      have := min_le_left (r_μ / 4) (δ / 4)
      dsimp only [r_c]; linarith)
  have hball_δ : Metric.ball (0 : ℝ) (2 * r_c) ⊆ Metric.ball (0 : ℝ) δ :=
    Metric.ball_subset_ball (by
      have := min_le_right (r_μ / 4) (δ / 4)
      dsimp only [r_c]; linarith)
  have hβ_c1 : ContDiffOn ℝ 1 β (Metric.ball (0 : ℝ) (2 * r_c)) := by
    refine (hrad_c1.mono hball_sub).sqrt fun μ hμ ↦ ?_
    have h3 := (hδ_prop μ (hball_δ hμ)).2.2.1
    linarith [sq_pos_of_pos hβ₀]
  have hβ_ne : ∀ μ ∈ Metric.ball (0 : ℝ) (2 * r_c), β μ ≠ 0 := fun μ hμ ↦ by
    have h3 := (hδ_prop μ (hball_δ hμ)).2.2.1
    exact (Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hβ₀])).ne'
  have hc_ne : ∀ μ ∈ Metric.ball (0 : ℝ) (2 * r_c), (A μ (1, 0)).2 ≠ 0 := fun μ hμ ↦ by
    have h2 := (hδ_prop μ (hball_δ hμ)).2.1
    linarith
  let kP1 : ℝ → ℝ := fun μ ↦ ((A μ (1, 0)).1 - α μ) / β μ
  let kP2 : ℝ → ℝ := fun μ ↦ (A μ (1, 0)).2 / β μ
  let kI1 : ℝ → ℝ := fun μ ↦ -(((A μ (1, 0)).1 - α μ) / (A μ (1, 0)).2)
  let kI2 : ℝ → ℝ := fun μ ↦ β μ / (A μ (1, 0)).2
  have hkP1_c1 : ContDiffOn ℝ 1 kP1 (Metric.ball (0 : ℝ) (2 * r_c)) :=
    ((ha_c1.mono hball_sub).sub (hα_c1.mono hball_sub)).div hβ_c1 hβ_ne
  have hkP2_c1 : ContDiffOn ℝ 1 kP2 (Metric.ball (0 : ℝ) (2 * r_c)) :=
    (hc_c1.mono hball_sub).div hβ_c1 hβ_ne
  have hkI1_c1 : ContDiffOn ℝ 1 kI1 (Metric.ball (0 : ℝ) (2 * r_c)) :=
    (((ha_c1.mono hball_sub).sub (hα_c1.mono hball_sub)).div (hc_c1.mono hball_sub) hc_ne).neg
  have hkI2_c1 : ContDiffOn ℝ 1 kI2 (Metric.ball (0 : ℝ) (2 * r_c)) :=
    hβ_c1.div (hc_c1.mono hball_sub) hc_ne
  have hcomp_bd : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Metric.ball (0 : ℝ) (2 * r_c)) →
      ∃ M ≥ (0 : ℝ), ∀ μ ∈ Metric.closedBall (0 : ℝ) r_c, |g μ - g 0| ≤ M * |μ| := by
    intro g hg
    have hfd : ContinuousOn (fderiv ℝ g) (Metric.closedBall (0 : ℝ) r_c) :=
      (hg.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).mono
        (Metric.closedBall_subset_ball (by linarith))
    obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℝ) r_c |>.exists_bound_of_continuousOn hfd
    refine ⟨max M 0, le_max_right _ _, real_mvt_bound_ball hr_c_pos hg fun t ht ↦ ?_⟩
    exact (hM t ht).trans (le_max_left _ _)
  obtain ⟨M1, hM1_nn, hM1⟩ := hcomp_bd hkP1_c1
  obtain ⟨M2, hM2_nn, hM2⟩ := hcomp_bd hkP2_c1
  obtain ⟨M3, hM3_nn, hM3⟩ := hcomp_bd hkI1_c1
  obtain ⟨M4, hM4_nn, hM4⟩ := hcomp_bd hkI2_c1
  obtain ⟨Mα, hMα_nn, hMα⟩ := hcomp_bd (hα_c1.mono hball_sub)
  obtain ⟨Mβ, hMβ_nn, hMβ⟩ := hcomp_bd hβ_c1
  let C_P := max (max M1 M2) (max M3 M4)
  let C_lam := Mα + Mβ
  have hCP_nn : 0 ≤ C_P := by positivity
  have hClam_nn : 0 ≤ C_lam := by positivity
  refine ⟨r_c, hr_c_mem, C_P, hCP_nn, C_lam, hClam_nn, 2 / deriv d 0, by positivity,
    fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hμ_ball : μ ∈ Metric.ball (0 : ℝ) (2 * r_c) :=
      Metric.closedBall_subset_ball (by linarith) hμ
    have hprop := hδ_prop μ (hball_δ hμ_ball)
    have hrad_pos : 0 < d μ ^ 2 - α μ ^ 2 := by linarith [hprop.2.2.1, sq_pos_of_pos hβ₀]
    have hβ_pos : 0 < β μ := Real.sqrt_pos.mpr hrad_pos
    have hc_pos : 0 < (A μ (1, 0)).2 := by linarith [hprop.2.1]
    obtain ⟨hPPinv, hPinvP, hconj⟩ := linCanon_conj_rotation hc_pos.ne' hβ_pos.ne' rfl
      (hdet μ (hball_sub hμ_ball)) (Real.sq_sqrt hrad_pos.le).symm
    have hkP10 : kP1 0 = 0 := by simp [kP1, A, α, hrot]
    have hkP20 : kP2 0 = 1 := by simp [kP2, hc0, hβ0, div_self hβ₀.ne']
    have hkI10 : kI1 0 = 0 := by simp [kI1, A, α, hrot]
    have hkI20 : kI2 0 = 1 := by simp [kI2, hc0, hβ0, div_self hβ₀.ne']
    have hP_bd : ‖P μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| := by
      refine (norm_linCanonP_sub_id (kP1 μ) (kP2 μ)).trans ?_
      have hb1 : |kP1 μ| ≤ C_P * |μ| := by
        simpa [hkP10, sub_zero] using (hM1 μ hμ).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
            (abs_nonneg μ))
      have hb2 : |kP2 μ - 1| ≤ C_P * |μ| := by
        simpa [hkP20] using (hM2 μ hμ).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
            (abs_nonneg μ))
      exact max_le hb1 hb2
    have hPinv_bd : ‖P_inv μ - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ C_P * |μ| := by
      refine (norm_linCanonP_sub_id (kI1 μ) (kI2 μ)).trans ?_
      have hb1 : |kI1 μ| ≤ C_P * |μ| := by
        simpa [hkI10, sub_zero] using (hM3 μ hμ).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _))
            (abs_nonneg μ))
      have hb2 : |kI2 μ - 1| ≤ C_P * |μ| := by
        simpa [hkI20] using (hM4 μ hμ).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
            (abs_nonneg μ))
      exact max_le hb1 hb2
    have hlam_bd : ‖lam μ - ⟨α₀, β₀⟩‖ ≤ C_lam * |μ| := by
      have hsub : lam μ - ⟨α₀, β₀⟩ = (⟨α μ - α 0, 0⟩ : ℂ) + (⟨0, β μ - β 0⟩ : ℂ) := by
        apply Complex.ext <;> simp [lam, hα0, hβ0]
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      have hn1 : ‖(⟨α μ - α 0, 0⟩ : ℂ)‖ = |α μ - α 0| := by
        simp [Complex.norm_def, Complex.normSq_apply, Real.sqrt_mul_self_eq_abs]
      have hn2 : ‖(⟨0, β μ - β 0⟩ : ℂ)‖ = |β μ - β 0| := by
        simp [Complex.norm_def, Complex.normSq_apply, Real.sqrt_mul_self_eq_abs]
      rw [hn1, hn2]
      linarith [hMα μ hμ, hMβ μ hμ]
    refine ⟨map_zero (P μ), map_zero (P_inv μ), hPPinv, hPinvP, fun z ↦ ?_, hP_bd, hPinv_bd,
      hlam_bd, hprop.1, fun hd1 ↦ ?_⟩
    · have hrot_eq := hconj (A μ) rfl rfl rfl rfl (Complex.equivRealProdCLM z)
      change Complex.equivRealProdCLM.symm (P_inv μ (A μ (P μ (Complex.equivRealProdCLM z)))) =
        lam μ * z
      rw [hrot_eq]
      apply Complex.ext
      · simp only [Complex.equivRealProdCLM_symm_apply_re, lam, Complex.mul_re,
          Complex.equivRealProdCLM_apply]
        dsimp [α]
      · simp only [Complex.equivRealProdCLM_symm_apply_im, lam, Complex.mul_im,
          Complex.equivRealProdCLM_apply]
        dsimp [α]; ring
    · have hns : Complex.normSq (lam μ) = d μ ^ 2 := by
        simp only [Complex.normSq_apply, lam, ← sq]
        rw [Real.sq_sqrt hrad_pos.le]
        ring
      rw [Complex.norm_def, hns, Real.sqrt_sq (by linarith)]
  · have hm_mem : μ ∈ Metric.closedBall (0 : ℝ) r_c := by
      simp [Metric.mem_closedBall, abs_of_pos hμ.1, hμ.2.le]
    let φ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv d 0)
    have hdiff_d : ∀ t ∈ Metric.closedBall (0 : ℝ) r_c, DifferentiableAt ℝ d t := fun t ht ↦
      (hd_c1.contDiffAt (Metric.isOpen_ball.mem_nhds
        (hball_sub (Metric.closedBall_subset_ball (by linarith) ht)))).differentiableAt
        (by norm_num)
    have hbd_d : ∀ t ∈ Metric.closedBall (0 : ℝ) r_c, ‖fderiv ℝ d t - φ‖ ≤ deriv d 0 / 2 := by
      intro t ht
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
      have hfd_t : fderiv ℝ d t v = v * deriv d t := by
        rw [(hdiff_d t ht).hasDerivAt.hasFDerivAt.fderiv]
        simp [smul_eq_mul]
      have hφ_t : φ v = v * deriv d 0 := by simp [φ, smul_eq_mul]
      rw [sub_apply, hfd_t, hφ_t, ← mul_sub, Real.norm_eq_abs, abs_mul,
        ← Real.norm_eq_abs v]
      have ht_δ := (hδ_prop t (hball_δ (Metric.closedBall_subset_ball (by linarith) ht))).2.2.2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ht_δ (norm_nonneg v)
    have hmvt := (convex_closedBall (0 : ℝ) r_c).norm_image_sub_le_of_norm_fderiv_le'
      hdiff_d hbd_d (Metric.mem_closedBall_self hr_c_pos.le) hm_mem
    have hφ_μ : φ (μ - 0) = deriv d 0 * μ := by simp [φ, smul_eq_mul, mul_comm]
    rw [hd_zero, hφ_μ, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hμ.1] at hmvt
    have hlow : (deriv d 0 / 2) * μ ≤ d μ - 1 := by
      have := (abs_le.mp hmvt).1; linarith
    have hhigh : d μ - 1 ≤ (3 * deriv d 0 / 2) * μ := by
      have := (abs_le.mp hmvt).2; linarith
    have hpos : 0 < d μ - 1 := by nlinarith [hμ.1]
    have hμ_le : μ ≤ (2 / deriv d 0) * (d μ - 1) := by
      have hinv : 0 < 2 / deriv d 0 := by positivity
      calc μ = (2 / deriv d 0) * ((deriv d 0 / 2) * μ) := by field_simp [hd_trans.ne']
        _ ≤ (2 / deriv d 0) * (d μ - 1) := mul_le_mul_of_nonneg_left hlow hinv.le
    have hrad : 0 ≤ d μ ^ 2 - α μ ^ 2 := by
      have h3 := (hδ_prop μ (hball_δ (Metric.closedBall_subset_ball (by linarith) hm_mem))).2.2.1
      linarith [sq_pos_of_pos hβ₀]
    have hns : Complex.normSq (lam μ) = d μ ^ 2 := by
      simp only [Complex.normSq_apply, lam, ← sq]
      rw [Real.sq_sqrt hrad]
      ring
    have hlam_norm : ‖lam μ‖ = 1 + (d μ - 1) := by
      rw [Complex.norm_def, hns, Real.sqrt_sq (by linarith)]
      ring
    exact ⟨hpos, hhigh, hμ_le, hlam_norm⟩

end Dynamics
