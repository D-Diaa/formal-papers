module

public import PaperLib.Analysis.PorousMedium.CrandallLiggett
public import PaperLib.Analysis.PorousMedium.HelmholtzKernel
public import PaperLib.Analysis.PorousMedium.SineBasis1D
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Regularized 1D Filtration Resolvent and Uniform A-Priori Estimates

Reusable Steklov–Lipschitz regularization and whole-line Helmholtz contraction infrastructure for
the 1D Crandall–Bénilan resolvent `(I - lam * ∂_{xx} ∘ Ψ)⁻¹`:

1. **Steklov–Lipschitz Regularization (`regPsi`, `regPsiInv`)**: truncation `clampPsi`, Steklov
   smoothing + strong monotonization `regPsi`, bi-Lipschitz monotone inverse `regPsiInv`, and
   uniform convergence on `[-M, M]` as `δ → 0⁺`.
2. **Whole-Line Helmholtz Contraction (`regSolQ`, `regSolV`)**: Banach fixed point on
   `Lp ℝ 1 volume` via `expGreenConv` (`HelmholtzKernel`), `L^∞` bounds, mass conservation,
   monotonicity, `L¹` contraction (`crandallTartar_abs_le`), translation equivariance, weak PDE,
   and uniform tail tightness via `smoothCutoff`.
3. **Witnesses**: zero-datum witness and explicit strong-monotonicity / Lipschitz bounds for
   `regPsi`.

## Main declarations

- `PorousMedium.regPsi`, `PorousMedium.regPsiInv`, `PorousMedium.regPsiInv_spec`,
  `PorousMedium.tendstoUniformlyOn_regPsi`.
- `PorousMedium.regSolQ`, `PorousMedium.regSolV`, `PorousMedium.integrable_regSolV`,
  `PorousMedium.regSolV_zero`, `PorousMedium.regSolV_ae_abs_le`,
  `PorousMedium.regSolV_integral_eq`, `PorousMedium.regSolV_mono`,
  `PorousMedium.regSolV_integral_abs_sub_le`, `PorousMedium.regSolV_translate_le`,
  `PorousMedium.regSolV_pde`, `PorousMedium.regSolV_tail_le`.
- `PorousMedium.ae_le_of_tendsto_L1`, `PorousMedium.ae_ge_of_tendsto_L1`,
  `PorousMedium.tendsto_Lp_one_iff_integral_abs`, `PorousMedium.tail_integral_le_of_pde`,
  `PorousMedium.abs_tail_le_of_pos_neg_pdes`,
  `PorousMedium.kolmogorovRiesz_hyps_of_resolvent_bounds`.
- Witnesses: `PorousMedium.regPsi_id_eq`, `PorousMedium.regSolV_zero_witness`.

## Source correspondence

- Layer 3 regularized resolvent and uniform tightness infrastructure for
  `PaperLib.Analysis.PorousMedium.FiltrationResolvent1D`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Steklov-Regularized Lipschitz Strictly-Monotone Approximation -/

section RegularizedPsi

/-- Clamped nonlinearity `r ↦ Ψ (max (-M) (min M r))` on `[-M, M]`. -/
def clampPsi (Ψ : ℝ → ℝ) (M r : ℝ) : ℝ := Ψ (max (-M) (min M r))

private lemma continuous_clampPsi {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (M : ℝ) :
    Continuous (clampPsi Ψ M) :=
  hΨc.comp (continuous_const.max (continuous_const.min continuous_id))

private lemma monotone_clampPsi {Ψ : ℝ → ℝ} (hΨm : Monotone Ψ) (M : ℝ) :
    Monotone (clampPsi Ψ M) := fun _ _ hab ↦
  hΨm (max_le_max_left (-M) (min_le_min_left M hab))

private lemma abs_clampPsi_le {Ψ : ℝ → ℝ} (hΨm : Monotone Ψ) {M : ℝ} (hM : 0 ≤ M) (r : ℝ) :
    |clampPsi Ψ M r| ≤ max |Ψ (-M)| |Ψ M| := by
  have hlo : Ψ (-M) ≤ clampPsi Ψ M r := hΨm (le_max_left _ _)
  have hhi : clampPsi Ψ M r ≤ Ψ M := hΨm (max_le (by linarith) (min_le_left _ _))
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
    hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Steklov-smoothed, strongly monotonized approximation of `Ψ` truncated to `[-M, M]`. -/
def regPsi (Ψ : ℝ → ℝ) (M δ r : ℝ) : ℝ :=
  (2 * δ)⁻¹ *
    ((∫ s in (r - δ)..(r + δ), clampPsi Ψ M s) - ∫ s in (-δ)..δ, clampPsi Ψ M s) + δ * r

theorem regPsi_def (Ψ : ℝ → ℝ) (M δ r : ℝ) :
    regPsi Ψ M δ r = (2 * δ)⁻¹ *
      ((∫ s in (r - δ)..(r + δ), clampPsi Ψ M s) - ∫ s in (-δ)..δ, clampPsi Ψ M s) +
      δ * r := rfl

@[simp, grind =]
theorem regPsi_zero (Ψ : ℝ → ℝ) (M δ : ℝ) : regPsi Ψ M δ 0 = 0 := by simp [regPsi]

theorem monotone_regPsi_sub {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (hab : a ≤ b) :
    δ * (b - a) ≤ regPsi Ψ M δ b - regPsi Ψ M δ a := by
  have hc := continuous_clampPsi hΨc M
  have hshift : ∀ c, ∫ s in (c - δ)..(c + δ), clampPsi Ψ M s =
      ∫ t in (-δ)..δ, clampPsi Ψ M (t + c) := fun c ↦ by
    rw [intervalIntegral.integral_comp_add_right (clampPsi Ψ M) c]; congr 1 <;> ring
  have hsub : 0 ≤ (∫ s in (b - δ)..(b + δ), clampPsi Ψ M s) -
      (∫ s in (a - δ)..(a + δ), clampPsi Ψ M s) := by
    rw [hshift b, hshift a, sub_nonneg]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((hc.comp (by fun_prop)).intervalIntegrable _ _)
      ((hc.comp (by fun_prop)).intervalIntegrable _ _) fun t _ ↦
        monotone_clampPsi hΨm M (by linarith)
  have hpos : 0 ≤ (2 * δ)⁻¹ * ((∫ s in (b - δ)..(b + δ), clampPsi Ψ M s) -
      (∫ s in (a - δ)..(a + δ), clampPsi Ψ M s)) := mul_nonneg (by positivity) hsub
  simp only [regPsi]; linarith

theorem abs_regPsi_sub_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (a b : ℝ) :
    |regPsi Ψ M δ b - regPsi Ψ M δ a| ≤ (max |Ψ (-M)| |Ψ M| / δ + δ) * |b - a| := by
  set B : ℝ := max |Ψ (-M)| |Ψ M|; have hc := continuous_clampPsi hΨc M
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (a - δ) (a + δ)) (hc.intervalIntegrable (a + δ) (b + δ))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (a - δ) (b - δ)) (hc.intervalIntegrable (b - δ) (b + δ))
  have hint : ∀ c : ℝ, |∫ s in (a + c)..(b + c), clampPsi Ψ M s| ≤ B * |b - a| := fun c ↦ by
    simpa [Real.norm_eq_abs, show (b + c) - (a + c) = b - a by ring] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a + c) (b := b + c)
        (f := clampPsi Ψ M) (C := B) (fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_clampPsi_le hΨm hM s)
  set Ia := ∫ s in (a - δ)..(a + δ), clampPsi Ψ M s
  set Ib := ∫ s in (b - δ)..(b + δ), clampPsi Ψ M s
  have hcomb : Ib - Ia =
      (∫ s in (a + δ)..(b + δ), clampPsi Ψ M s) -
        ∫ s in (a - δ)..(b - δ), clampPsi Ψ M s := by linarith
  have hdiff : regPsi Ψ M δ b - regPsi Ψ M δ a =
      (2 * δ)⁻¹ * ((∫ s in (a + δ)..(b + δ), clampPsi Ψ M s) -
        ∫ s in (a - δ)..(b - δ), clampPsi Ψ M s) + δ * (b - a) := by
    simp only [regPsi]; linear_combination (2 * δ)⁻¹ * hcomb
  rw [hdiff]
  calc |((2 * δ)⁻¹ * ((∫ s in (a + δ)..(b + δ), clampPsi Ψ M s) -
          ∫ s in (a - δ)..(b - δ), clampPsi Ψ M s)) + δ * (b - a)|
      ≤ (2 * δ)⁻¹ * |(∫ s in (a + δ)..(b + δ), clampPsi Ψ M s) -
          ∫ s in (a - δ)..(b - δ), clampPsi Ψ M s| + |δ * (b - a)| := by
          refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
          rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 * δ)⁻¹ * (B * |b - a| + B * |b - a|) + δ * |b - a| := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hint δ) (hint (-δ)))) (by positivity)) ?_
          rw [abs_mul, abs_of_pos hδ]
    _ = (B / δ + δ) * |b - a| := by field_simp [hδ.ne']; ring

theorem continuous_regPsi {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) : Continuous (regPsi Ψ M δ) :=
  continuous_iff_continuousAt.2 fun a ↦ Metric.continuousAt_iff.2 fun ε hε ↦ by
    set L : ℝ := max |Ψ (-M)| |Ψ M| / δ + δ + 1
    refine ⟨ε / L, by positivity, fun {b} hb ↦ ?_⟩
    rw [Real.dist_eq] at hb ⊢
    calc |regPsi Ψ M δ b - regPsi Ψ M δ a|
        ≤ (max |Ψ (-M)| |Ψ M| / δ + δ) * |b - a| := abs_regPsi_sub_le hΨc hΨm hM hδ a b
      _ < L * (ε / L) := mul_lt_mul' (by linarith) hb (abs_nonneg _) (by positivity)
      _ = ε := by field_simp [show L ≠ 0 by positivity]

theorem abs_regPsi_le {Ψ : ℝ → ℝ} (hΨm : Monotone Ψ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (r : ℝ) :
    |regPsi Ψ M δ r| ≤ 2 * max |Ψ (-M)| |Ψ M| + δ * |r| := by
  set B : ℝ := max |Ψ (-M)| |Ψ M|
  have hint : ∀ c, |∫ s in (c - δ)..(c + δ), clampPsi Ψ M s| ≤ B * (2 * δ) := fun c ↦ by
    simpa [Real.norm_eq_abs, show (c + δ) - (c - δ) = 2 * δ by ring,
      abs_of_pos (by positivity : 0 < 2 * δ)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := c - δ) (b := c + δ)
        (f := clampPsi Ψ M) (C := B) (fun s _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_clampPsi_le hΨm hM s)
  simp only [regPsi]
  calc |(2 * δ)⁻¹ * ((∫ s in (r - δ)..(r + δ), clampPsi Ψ M s) -
          ∫ s in (-δ)..δ, clampPsi Ψ M s) + δ * r|
      ≤ (2 * δ)⁻¹ * |(∫ s in (r - δ)..(r + δ), clampPsi Ψ M s) -
          ∫ s in (-δ)..δ, clampPsi Ψ M s| + |δ * r| := by
          refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
          rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 * δ)⁻¹ * (B * (2 * δ) + B * (2 * δ)) + δ * |r| := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hint r) (by simpa using hint 0)))
            (by positivity)) ?_
          rw [abs_mul, abs_of_pos hδ]
    _ = 2 * B + δ * |r| := by field_simp [hδ.ne']; ring

/-- Monotone bi-Lipschitz inverse of `regPsi Ψ M δ`. -/
def regPsiInv (Ψ : ℝ → ℝ) (M δ : ℝ) : ℝ → ℝ :=
  Function.invFun (regPsi Ψ M δ)

theorem regPsiInv_spec {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    Continuous (regPsiInv Ψ M δ) ∧ Monotone (regPsiInv Ψ M δ) ∧
      regPsiInv Ψ M δ 0 = 0 ∧
      (∀ r, regPsiInv Ψ M δ (regPsi Ψ M δ r) = r) ∧
      (∀ y, regPsi Ψ M δ (regPsiInv Ψ M δ y) = y) ∧
      (∀ y₁ y₂, y₁ ≤ y₂ →
        (max |Ψ (-M)| |Ψ M| / δ + δ)⁻¹ * (y₂ - y₁) ≤
          regPsiInv Ψ M δ y₂ - regPsiInv Ψ M δ y₁) ∧
      (∀ y₁ y₂, |regPsiInv Ψ M δ y₁ - regPsiInv Ψ M δ y₂| ≤ δ⁻¹ * |y₁ - y₂|) := by
  set ψ : ℝ → ℝ := regPsi Ψ M δ; set L : ℝ := max |Ψ (-M)| |Ψ M| / δ + δ
  have hL : 0 < L := by positivity
  have hψ_cont := continuous_regPsi hΨc hΨm hM hδ
  have hψ_sm : StrictMono ψ := fun a b hab ↦ by
    linarith [monotone_regPsi_sub hΨc hΨm M hδ hab.le, mul_pos hδ (sub_pos.2 hab)]
  have hψ_top : Tendsto ψ atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun r hr ↦ by
      have h := monotone_regPsi_sub hΨc hΨm M hδ hr
      rw [regPsi_zero, sub_zero, sub_zero] at h; exact h) (tendsto_id.const_mul_atTop hδ)
  have hψ_bot : Tendsto ψ atBot atBot :=
    tendsto_atBot_mono' atBot (Filter.eventually_atBot.2 ⟨0, fun r hr ↦ by
      have h := monotone_regPsi_sub hΨc hΨm M hδ hr
      rw [regPsi_zero, zero_sub, zero_sub] at h; simp only [id_eq]; linarith⟩)
      (tendsto_id.const_mul_atBot hδ)
  have hleft : ∀ r, regPsiInv Ψ M δ (ψ r) = r := Function.leftInverse_invFun hψ_sm.injective
  have hright : ∀ y, ψ (regPsiInv Ψ M δ y) = y :=
    Function.rightInverse_invFun (hψ_cont.surjective hψ_top hψ_bot)
  have hΦ_mono : Monotone (regPsiInv Ψ M δ) := fun y₁ y₂ hy ↦ by
    by_contra hlt; push Not at hlt; have := hψ_sm hlt; rw [hright y₁, hright y₂] at this; linarith
  have hΦ_lip : ∀ y₁ y₂, |regPsiInv Ψ M δ y₁ - regPsiInv Ψ M δ y₂| ≤ δ⁻¹ * |y₁ - y₂| := by
    intro y₁ y₂; wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
    · simpa [abs_sub_comm] using this y₂ y₁ (le_of_not_ge hle)
    have h1 := monotone_regPsi_sub hΨc hΨm M hδ (hΦ_mono hle)
    change δ * (regPsiInv Ψ M δ y₂ - regPsiInv Ψ M δ y₁) ≤
      ψ (regPsiInv Ψ M δ y₂) - ψ (regPsiInv Ψ M δ y₁) at h1
    rw [hright y₁, hright y₂] at h1
    rw [abs_sub_comm (regPsiInv Ψ M δ y₁), abs_sub_comm y₁ y₂,
      abs_of_nonneg (sub_nonneg.2 (hΦ_mono hle)), abs_of_nonneg (sub_nonneg.2 hle),
      inv_mul_eq_div, le_div_iff₀ hδ]
    linarith
  exact ⟨continuous_iff_continuousAt.2 fun a ↦ Metric.continuousAt_iff.2 fun ε hε ↦
      ⟨δ * ε, by positivity, fun {b} hb ↦ by
        rw [Real.dist_eq] at hb ⊢
        calc |regPsiInv Ψ M δ b - regPsiInv Ψ M δ a| ≤ δ⁻¹ * |b - a| := hΦ_lip b a
          _ < δ⁻¹ * (δ * ε) := mul_lt_mul_of_pos_left hb (inv_pos.2 hδ)
          _ = ε := by field_simp [hδ.ne']⟩,
    hΦ_mono, by simpa [ψ, regPsi_zero] using hleft 0, hleft, hright, fun y₁ y₂ hy ↦ by
      have h1 := abs_regPsi_sub_le hΨc hΨm hM hδ (regPsiInv Ψ M δ y₁) (regPsiInv Ψ M δ y₂)
      change |ψ (regPsiInv Ψ M δ y₂) - ψ (regPsiInv Ψ M δ y₁)| ≤
        L * |regPsiInv Ψ M δ y₂ - regPsiInv Ψ M δ y₁| at h1
      rw [hright y₁, hright y₂, abs_of_nonneg (sub_nonneg.2 hy),
        abs_of_nonneg (sub_nonneg.2 (hΦ_mono hy))] at h1
      rw [inv_mul_eq_div, div_le_iff₀ hL]; linarith, hΦ_lip⟩

theorem tendstoUniformlyOn_regPsi {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨ0 : Ψ 0 = 0)
    {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun δ r ↦ regPsi Ψ M δ r) Ψ (𝓝[>] 0) (Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have huc : UniformContinuousOn (clampPsi Ψ M) (Icc (-(M + 1)) (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_clampPsi hΨc M).continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_0⟩ := Metric.continuousAt_iff.1
    (continuous_clampPsi hΨc M).continuousAt (ε / 4) (by positivity)
  set δ₀ : ℝ := min (min 1 δ₁) (min δ₂ (ε / (4 * (M + 1))))
  have hδ₀ : 0 < δ₀ := by positivity
  filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hδ₀), self_mem_nhdsWithin]
    with δ hδ_lt hδ_pos r hr
  have hδ : 0 < δ := hδ_pos
  have hδ_le1 : δ ≤ 1 := hδ_lt.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt1 : δ < δ₁ := hδ_lt.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lt2 : δ < δ₂ := hδ_lt.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_M : δ * M < ε / 4 := by
    rcases hM.eq_or_lt with rfl | hMp
    · simp only [mul_zero]; positivity
    · have hlt : δ < ε / (4 * (M + 1)) :=
        hδ_lt.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc δ * M < (ε / (4 * (M + 1))) * M := mul_lt_mul_of_pos_right hlt hMp
        _ ≤ (ε / (4 * (M + 1))) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 4 := by field_simp [show M + 1 ≠ 0 by positivity]
  have hc := continuous_clampPsi hΨc M
  have h1 : |(2 * δ)⁻¹ * (∫ s in (r - δ)..(r + δ), clampPsi Ψ M s) - Ψ r| ≤ ε / 4 := by
    have hconst : Ψ r = (2 * δ)⁻¹ * ∫ _ in (r - δ)..(r + δ), Ψ r := by
      rw [intervalIntegral.integral_const, smul_eq_mul, show (r + δ) - (r - δ) = 2 * δ by ring]
      field_simp [hδ.ne']
    rw [hconst, ← mul_sub, ← intervalIntegral.integral_sub
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      abs_mul, abs_of_pos (by positivity : 0 < (2 * δ)⁻¹)]
    calc (2 * δ)⁻¹ * |∫ s in (r - δ)..(r + δ), (clampPsi Ψ M s - Ψ r)|
        ≤ (2 * δ)⁻¹ * ((ε / 4) * (2 * δ)) := mul_le_mul_of_nonneg_left (by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := r - δ)
            (b := r + δ) (f := fun s ↦ clampPsi Ψ M s - Ψ r) (C := ε / 4) fun s hs ↦ ?_
          · simpa [Real.norm_eq_abs, show (r + δ) - (r - δ) = 2 * δ by ring,
              abs_of_pos (by positivity : 0 < 2 * δ)] using hnorm
          · have hs' := uIoc_subset_uIcc hs; rw [uIcc_of_le (by linarith)] at hs'
            rw [Real.norm_eq_abs, ← show clampPsi Ψ M r = Ψ r by
              simp [clampPsi, min_eq_right hr.2, max_eq_right hr.1]]
            refine (hδ₁_uc s ⟨by linarith [hr.1, hs'.1], by linarith [hr.2, hs'.2]⟩
              r ⟨by linarith [hr.1], by linarith [hr.2]⟩ ?_).le
            rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩)
          (by positivity)
      _ = ε / 4 := by field_simp [hδ.ne']
  have h2 : |(2 * δ)⁻¹ * ∫ s in (-δ)..δ, clampPsi Ψ M s| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * δ)⁻¹)]
    calc (2 * δ)⁻¹ * |∫ s in (-δ)..δ, clampPsi Ψ M s|
        ≤ (2 * δ)⁻¹ * ((ε / 4) * (2 * δ)) := mul_le_mul_of_nonneg_left (by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -δ)
            (b := δ) (f := clampPsi Ψ M) (C := ε / 4) fun s hs ↦ ?_
          · simpa [Real.norm_eq_abs, show δ - -δ = 2 * δ by ring,
              abs_of_pos (by positivity : 0 < 2 * δ)] using hnorm
          · have hs' := uIoc_subset_uIcc hs; rw [uIcc_of_le (by linarith)] at hs'
            have hdist : dist s 0 < δ₂ := by
              rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
            have hc0 : clampPsi Ψ M 0 = 0 := by
              simp [clampPsi, min_eq_right hM, max_eq_right (neg_nonpos.2 hM), hΨ0]
            simpa [Real.dist_eq, hc0] using (hδ₂_0 hdist).le) (by positivity)
      _ = ε / 4 := by field_simp [hδ.ne']
  have h3 : |δ * r| < ε / 4 := by
    rw [abs_mul, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left (abs_le.2 hr) hδ.le).trans_lt hδ_M
  set I₁ : ℝ := ∫ s in (r - δ)..(r + δ), clampPsi Ψ M s
  set I₂ : ℝ := ∫ s in (-δ)..δ, clampPsi Ψ M s
  have hrew : regPsi Ψ M δ r - Ψ r =
      ((2 * δ)⁻¹ * I₁ - Ψ r) - (2 * δ)⁻¹ * I₂ + δ * r := by
    simp only [regPsi, I₁, I₂]; ring
  rw [dist_comm, Real.dist_eq, hrew]
  calc |((2 * δ)⁻¹ * I₁ - Ψ r) - (2 * δ)⁻¹ * I₂ + δ * r|
      ≤ |((2 * δ)⁻¹ * I₁ - Ψ r) - (2 * δ)⁻¹ * I₂| + |δ * r| := abs_add_le _ _
    _ ≤ (ε / 4 + ε / 4) + |δ * r| := by gcongr; exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ < ε := by linarith

end RegularizedPsi

/-! ### 2. Shared `L¹` Convergence and Tail-Tightness Helpers -/

section L1AndTailHelpers

theorem ae_le_of_tendsto_L1 {u : ℕ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hu : ∀ n, Integrable (u n)) (hw : Integrable w) (hg : AEStronglyMeasurable g volume)
    (htend : Tendsto (fun n ↦ ∫ x, |u n x - w x|) atTop (𝓝 0))
    (hle : ∀ n, g ≤ᵐ[volume] u n) : g ≤ᵐ[volume] w := by
  have hint_gw : Integrable (fun x ↦ max (g x - w x) 0) := by
    refine ((hu 0).sub hw).abs.mono'
      ((hg.sub hw.aestronglyMeasurable).sup aestronglyMeasurable_const) ?_
    filter_upwards [hle 0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Pi.sub_apply]
    exact max_le (by linarith [le_abs_self (u 0 x - w x)]) (abs_nonneg _)
  have hzero : ∫ x, max (g x - w x) 0 = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ by
      have hsub_abs : Integrable (fun x ↦ |u n x - w x|) := ((hu n).sub hw).abs
      exact integral_mono_ae hint_gw hsub_abs
        ((hle n).mono fun x hx ↦
          max_le (by linarith [le_abs_self (u n x - w x)]) (abs_nonneg _)))
    (integral_nonneg fun _ ↦ le_max_right _ _)
  exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
    hint_gw).1 hzero).mono fun x hx ↦ by
      linarith [le_max_left (g x - w x) 0, show max (g x - w x) 0 = 0 from hx]

theorem ae_ge_of_tendsto_L1 {u : ℕ → ℝ → ℝ} {w g : ℝ → ℝ}
    (hu : ∀ n, Integrable (u n)) (hw : Integrable w) (hg : AEStronglyMeasurable g volume)
    (htend : Tendsto (fun n ↦ ∫ x, |u n x - w x|) atTop (𝓝 0))
    (hle : ∀ n, u n ≤ᵐ[volume] g) : w ≤ᵐ[volume] g :=
  (ae_le_of_tendsto_L1 (fun n ↦ (hu n).neg) hw.neg hg.neg
    (htend.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by
      change |u n x - w x| = |-u n x - -w x|; rw [neg_sub_neg, abs_sub_comm]))
    (fun n ↦ (hle n).mono fun _ hx ↦ neg_le_neg hx)).mono fun _ hx ↦ neg_le_neg_iff.1 hx

theorem tendsto_Lp_one_iff_integral_abs {u : ℕ → Lp ℝ 1 (volume : Measure ℝ)}
    {w : Lp ℝ 1 (volume : Measure ℝ)} :
    Tendsto u atTop (𝓝 w) ↔
      Tendsto (fun n ↦ ∫ x, |(u n : ℝ → ℝ) x - w x|) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only; rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae ((Lp.coeFn_sub (u n) w).mono fun x hx ↦ by
    dsimp only; rw [Real.norm_eq_abs, hx, Pi.sub_apply])

private lemma deriv_eq_zero_of_abs_ge {φ : ℝ → ℝ} {R : ℝ}
    (hφ : ∀ x, R ≤ |x| → φ x = 0) {x : ℝ} (hx : R + 1 ≤ |x|) : deriv φ x = 0 := by
  have hnhds : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : R < |x|)]
      with y hy
    exact hφ y hy.le
  simpa [deriv_const] using hnhds.deriv_eq

private lemma hasCompactSupport_of_abs_ge {φ : ℝ → ℝ} {R : ℝ}
    (hφ : ∀ x, R ≤ |x| → φ x = 0) : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
    abs_le.1 (lt_of_not_ge fun hle ↦ hx (hφ x hle)).le

private lemma integrable_mul_compact {u g : ℝ → ℝ} (hu : Integrable u)
    (hg : Continuous g) {R : ℝ} (hg_supp : ∀ x, R ≤ |x| → g x = 0) :
    Integrable (fun x ↦ u x * g x) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-R) R))
  simpa only [mul_comm] using hu.bdd_mul (c := max B 0) hg.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : |x| ≤ R
      · have hxB : |g x| ≤ B := by simpa [Real.norm_eq_abs] using hB x (abs_le.1 hx)
        exact hxB.trans (le_max_left _ _)
      · rw [hg_supp x (not_le.1 hx).le, abs_zero]; exact le_max_right _ _)

private lemma integrable_ae_bdd_mul_compact {q g : ℝ → ℝ} {M R : ℝ}
    (hq_meas : AEStronglyMeasurable q volume) (hq_bdd : ∀ᵐ x, |q x| ≤ M)
    (hg : Continuous g) (hg_supp : ∀ x, R ≤ |x| → g x = 0) :
    Integrable (fun x ↦ q x * g x) :=
  (hg.integrable_of_hasCompactSupport (hasCompactSupport_of_abs_ge hg_supp)).bdd_mul (c := M)
    hq_meas (hq_bdd.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

theorem integral_abs_deriv_deriv_smoothCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R →
      ∫ x, |deriv (deriv (smoothCutoff R)) x| ≤ C / R := by
  obtain ⟨_, C₂, _, hC₂, hbd⟩ := exists_bound_deriv_smoothCutoff
  refine ⟨4 * C₂, by positivity, fun {R} hR ↦ ?_⟩
  have hcd2 : Continuous (deriv (deriv (smoothCutoff R))) :=
    (contDiff_deriv_of_contDiff_infty
      (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).continuous
  have hsupp_2R : ∀ x, 2 * R < |x| → deriv (deriv (smoothCutoff R)) x = 0 := fun x hx ↦ by
    have hnhds : deriv (smoothCutoff R) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      have hy0 : smoothCutoff R =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
        exact smoothCutoff_eq_zero_of_two_mul_le hR hz.le
      simpa [deriv_const] using hy0.deriv_eq
    simpa [deriv_const] using hnhds.deriv_eq
  have hint : Integrable (fun x ↦ |deriv (deriv (smoothCutoff R)) x|) :=
    (hcd2.abs).integrable_of_hasCompactSupport
      ((hasCompactSupport_of_abs_ge (R := 2 * R + 1) fun x hx ↦
        hsupp_2R x (by linarith)).comp_left abs_zero)
  have heq : ∫ x, |deriv (deriv (smoothCutoff R)) x| =
      ∫ x in Icc (-(2 * R)) (2 * R), |deriv (deriv (smoothCutoff R)) x| := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-(2 * R)) (2 * R)
    · dsimp only; rw [Set.indicator_of_mem hx]
    · dsimp only; rw [Set.indicator_of_notMem hx]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [hsupp_2R x (by linarith [neg_le_abs x]), abs_zero]
      · rw [hsupp_2R x (by linarith [le_abs_self x]), abs_zero]
  rw [heq]
  calc ∫ x in Icc (-(2 * R)) (2 * R), |deriv (deriv (smoothCutoff R)) x|
      ≤ ∫ _ in Icc (-(2 * R)) (2 * R), (C₂ / R ^ 2) :=
        setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun x _ ↦ (hbd R hR).2 x
    _ = (4 * C₂) / R := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        field_simp [hR.ne']; ring

theorem tail_integral_le_of_pde {lam B : ℝ} (hlam : 0 < lam)
    {v q g : ℝ → ℝ} (hv_int : Integrable v) (hq_meas : AEStronglyMeasurable q volume)
    (hg_int : Integrable g) (hv_nn : ∀ᵐ x, 0 ≤ v x) (hg_nn : ∀ᵐ x, 0 ≤ g x)
    (hq_bdd : ∀ᵐ x, |q x| ≤ B) (hmass : ∫ x, v x = ∫ x, g x)
    (hpde : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R₀ > 0, ∀ x, R₀ ≤ |x| → φ x = 0) →
      ∫ x, (v x * φ x - lam * q x * deriv (deriv φ) x) = ∫ x, g x * φ x)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in {x : ℝ | 2 * R ≤ |x|}, v x ≤
      (∫ x in {x : ℝ | R < |x|}, g x) +
        lam * B * ∫ x, |deriv (deriv (smoothCutoff R)) x| := by
  have hp := hpde (smoothCutoff R) (contDiff_smoothCutoff R)
    ⟨2 * R, by positivity, fun x hx ↦ smoothCutoff_eq_zero_of_two_mul_le hR hx⟩
  have hv_c := integrable_mul_compact hv_int (contDiff_smoothCutoff R).continuous
    (fun x hx ↦ smoothCutoff_eq_zero_of_two_mul_le hR hx)
  have hg_c := integrable_mul_compact hg_int (contDiff_smoothCutoff R).continuous
    (fun x hx ↦ smoothCutoff_eq_zero_of_two_mul_le hR hx)
  have hdd_cont : Continuous (deriv (deriv (smoothCutoff R))) :=
    (contDiff_deriv_of_contDiff_infty
      (contDiff_deriv_of_contDiff_infty (contDiff_smoothCutoff R))).continuous
  have hdd_supp : ∀ x, 2 * R + 2 ≤ |x| → deriv (deriv (smoothCutoff R)) x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge (fun y hy ↦
      deriv_eq_zero_of_abs_ge (fun z hz ↦ smoothCutoff_eq_zero_of_two_mul_le hR hz) hy)
      (by linarith)
  have hq_dd : Integrable (fun x ↦ lam * q x * deriv (deriv (smoothCutoff R)) x) := by
    simpa only [mul_assoc] using (integrable_ae_bdd_mul_compact hq_meas hq_bdd hdd_cont
      hdd_supp).const_mul lam
  rw [integral_sub hv_c hq_dd] at hp
  have hv1 : ∫ x, v x * (1 - smoothCutoff R x) = (∫ x, v x) - ∫ x, v x * smoothCutoff R x := by
    simp_rw [mul_sub, mul_one]; exact integral_sub hv_int hv_c
  have hg1 : ∫ x, g x * (1 - smoothCutoff R x) = (∫ x, g x) - ∫ x, g x * smoothCutoff R x := by
    simp_rw [mul_sub, mul_one]; exact integral_sub hg_int hg_c
  have hident : ∫ x, v x * (1 - smoothCutoff R x) =
      (∫ x, g x * (1 - smoothCutoff R x)) -
        ∫ x, lam * q x * deriv (deriv (smoothCutoff R)) x := by rw [hv1, hg1, hmass]; linarith
  have hmeas_2R : MeasurableSet {x : ℝ | 2 * R ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hL : ∫ x in {x : ℝ | 2 * R ≤ |x|}, v x ≤ ∫ x, v x * (1 - smoothCutoff R x) := by
    rw [← MeasureTheory.integral_indicator hmeas_2R]
    refine integral_mono_ae (hv_int.indicator hmeas_2R)
      ((hv_int.sub hv_c).congr (.of_forall fun x ↦ by simp [Pi.sub_apply]; ring)) ?_
    filter_upwards [hv_nn] with x hvx
    by_cases hx : 2 * R ≤ |x|
    · rw [Set.indicator_of_mem hx, smoothCutoff_eq_zero_of_two_mul_le hR hx, sub_zero, mul_one]
    · rw [Set.indicator_of_notMem hx]; exact mul_nonneg hvx (sub_nonneg.2 (smoothCutoff_le_one R x))
  have hmeas_R : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hR1 : ∫ x, g x * (1 - smoothCutoff R x) ≤ ∫ x in {x : ℝ | R < |x|}, g x := by
    rw [← MeasureTheory.integral_indicator hmeas_R]
    refine integral_mono_ae
      ((hg_int.sub hg_c).congr (.of_forall fun x ↦ by simp [Pi.sub_apply]; ring))
      (hg_int.indicator hmeas_R) ?_
    filter_upwards [hg_nn] with x hgx
    by_cases hx : R < |x|
    · rw [Set.indicator_of_mem hx]
      exact mul_le_of_le_one_right hgx (by linarith [smoothCutoff_nonneg R x])
    · rw [Set.indicator_of_notMem hx, smoothCutoff_eq_one_of_abs_le hR (not_lt.1 hx),
        sub_self, mul_zero]
  have hR2 : -∫ x, lam * q x * deriv (deriv (smoothCutoff R)) x ≤
      lam * B * ∫ x, |deriv (deriv (smoothCutoff R)) x| := by
    have hdd_int : Integrable (fun x ↦ |deriv (deriv (smoothCutoff R)) x|) :=
      (hdd_cont.abs).integrable_of_hasCompactSupport
        ((hasCompactSupport_of_abs_ge hdd_supp).comp_left abs_zero)
    calc -∫ x, lam * q x * deriv (deriv (smoothCutoff R)) x
        ≤ |∫ x, lam * q x * deriv (deriv (smoothCutoff R)) x| := neg_le_abs _
      _ ≤ ∫ x, |lam * q x * deriv (deriv (smoothCutoff R)) x| := by
          simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun x ↦ lam * q x * deriv (deriv (smoothCutoff R)) x)
      _ ≤ ∫ x, (lam * B) * |deriv (deriv (smoothCutoff R)) x| := by
          refine integral_mono_ae hq_dd.abs (hdd_int.const_mul _) (hq_bdd.mono fun x hqx ↦ ?_)
          dsimp only; rw [abs_mul, abs_mul, abs_of_pos hlam]; gcongr
      _ = lam * B * ∫ x, |deriv (deriv (smoothCutoff R)) x| := MeasureTheory.integral_const_mul _ _
  linarith

theorem abs_tail_le_of_pos_neg_pdes {lam B : ℝ} (hlam : 0 < lam)
    {v vpos vneg qpos qneg g : ℝ → ℝ}
    (hv_int : Integrable v) (hvpos_int : Integrable vpos) (hvneg_int : Integrable vneg)
    (hqpos_meas : AEStronglyMeasurable qpos volume) (hqneg_meas : AEStronglyMeasurable qneg volume)
    (hg_int : Integrable g) (hg_nn : ∀ᵐ x, 0 ≤ g x)
    (hvpos_nn : ∀ᵐ x, 0 ≤ vpos x) (hvneg_nn : ∀ᵐ x, 0 ≤ vneg x)
    (hv_abs : ∀ᵐ x, |v x| ≤ vpos x + vneg x)
    (hqpos_bdd : ∀ᵐ x, |qpos x| ≤ B) (hqneg_bdd : ∀ᵐ x, |qneg x| ≤ B)
    (hmass_pos : ∫ x, vpos x = ∫ x, g x) (hmass_neg : ∫ x, vneg x = ∫ x, g x)
    (hpde_pos : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R₀ > 0, ∀ x, R₀ ≤ |x| → φ x = 0) →
      ∫ x, (vpos x * φ x - lam * qpos x * deriv (deriv φ) x) = ∫ x, g x * φ x)
    (hpde_neg : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∃ R₀ > 0, ∀ x, R₀ ≤ |x| → φ x = 0) →
      ∫ x, (vneg x * φ x - lam * qneg x * deriv (deriv φ) x) = ∫ x, g x * φ x)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in {x : ℝ | 2 * R ≤ |x|}, |v x| ≤
      2 * (∫ x in {x : ℝ | R < |x|}, g x) +
        2 * lam * B * ∫ x, |deriv (deriv (smoothCutoff R)) x| := by
  have h1 := tail_integral_le_of_pde hlam hvpos_int hqpos_meas hg_int hvpos_nn hg_nn hqpos_bdd
    hmass_pos hpde_pos hR
  have h2 := tail_integral_le_of_pde hlam hvneg_int hqneg_meas hg_int hvneg_nn hg_nn hqneg_bdd
    hmass_neg hpde_neg hR
  have hmain : ∫ x in {x : ℝ | 2 * R ≤ |x|}, |v x| ≤
      (∫ x in {x : ℝ | 2 * R ≤ |x|}, vpos x) + ∫ x in {x : ℝ | 2 * R ≤ |x|}, vneg x := by
    calc ∫ x in {x : ℝ | 2 * R ≤ |x|}, |v x|
        ≤ ∫ x in {x : ℝ | 2 * R ≤ |x|}, (vpos x + vneg x) :=
          setIntegral_mono_ae_restrict hv_int.abs.integrableOn
            (hvpos_int.add hvneg_int).integrableOn (ae_restrict_of_ae hv_abs)
      _ = (∫ x in {x : ℝ | 2 * R ≤ |x|}, vpos x) + ∫ x in {x : ℝ | 2 * R ≤ |x|}, vneg x :=
          integral_add hvpos_int.integrableOn hvneg_int.integrableOn
  linear_combination hmain + h1 + h2

private lemma tendsto_setIntegral_tail_abs {f : ℝ → ℝ} (hf : Integrable f) :
    ∀ ε > 0, ∃ R > 0, ∫ x in {x : ℝ | R < |x|}, |f x| < ε := by
  intro ε hε
  have htend : Tendsto (fun k : ℕ ↦ ∫ x, {x : ℝ | (k : ℝ) < |x|}.indicator (fun y ↦ |f y|) x)
      atTop (𝓝 0) := by
    rw [← show ∫ _ : ℝ, (0 : ℝ) = 0 from by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun k ↦ (hf.aestronglyMeasurable.norm).indicator
        (measurableSet_lt measurable_const continuous_abs.measurable))
      hf.abs (fun k ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : (k : ℝ) < |x| <;> simp [hx, Real.norm_eq_abs])
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_gt |x|
        filter_upwards [eventually_ge_atTop N] with k hk
        rw [Set.indicator_of_notMem (not_lt.2 ((Nat.cast_le.2 hk).trans' hN.le))]))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend ε hε
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  have hle : ∫ x in {x : ℝ | (N : ℝ) + 1 < |x|}, |f x| ≤
      ∫ x in {x : ℝ | (N : ℝ) < |x|}, |f x| :=
    setIntegral_mono_set hf.abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun x (hx : (N : ℝ) + 1 < |x|) ↦ by change (N : ℝ) < |x|; linarith)
  have hN' : ∫ x in {x : ℝ | (N : ℝ) < |x|}, |f x| < ε := by
    rw [← MeasureTheory.integral_indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have hnn : 0 ≤ ∫ x, {x : ℝ | (N : ℝ) < |x|}.indicator (fun y ↦ |f y|) x :=
      integral_nonneg fun x ↦ by by_cases hx : (N : ℝ) < |x| <;> simp [hx]
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN N le_rfl
  exact hle.trans_lt hN'

theorem kolmogorovRiesz_hyps_of_resolvent_bounds (f : Lp ℝ 1 (volume : Measure ℝ))
    (vs : ℕ → ℝ → ℝ) (hv_int : ∀ k, Integrable (vs k))
    (hv_L1 : ∀ k, ∫ x, |vs k x| ≤ ∫ x, |(f : ℝ → ℝ) x|)
    (hv_trans : ∀ k (h : ℝ), ∫ x, |vs k (x + h) - vs k x| ≤ ∫ x, |(f : ℝ → ℝ) (x + h) - f x|)
    {B' : ℝ} (hB' : 0 ≤ B')
    (hv_tail : ∀ k {R : ℝ}, 0 < R →
      ∫ x in {x : ℝ | 2 * R ≤ |x|}, |vs k x| ≤
        2 * (∫ x in {x : ℝ | R < |x|}, |(f : ℝ → ℝ) x|) +
          B' * ∫ x, |deriv (deriv (smoothCutoff R)) x|) :
    (∃ C, ∀ k, ∫ x, |vs k x| ≤ C) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ k (h : ℝ), |h| < δ → ∫ x, |vs k (x + h) - vs k x| < ε) ∧
      (∀ ε > 0, ∃ R > 0, ∀ k, ∫ x in {x : ℝ | R < |x|}, |vs k x| < ε) := by
  have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
  refine ⟨⟨∫ x, |f x|, hv_L1⟩, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1
      ((MeasureTheory.Measure.continuous_translateLp
        ENNReal.one_ne_top (mu := volume) f).continuousAt (x := 0)) ε hε
    refine ⟨δ, hδ, fun k h hh ↦ (hv_trans k h).trans_lt ?_⟩
    have hdist : dist ((volume : Measure ℝ).translateLp 1 h f)
        ((volume : Measure ℝ).translateLp 1 0 f) < ε :=
      hδ_lt (by simpa [Real.dist_eq] using hh)
    rw [MeasureTheory.Measure.translateLp_zero, dist_eq_norm, L1.norm_eq_integral_norm] at hdist
    rwa [← show ∫ x, ‖((volume : Measure ℝ).translateLp 1 h f -
          f : Lp ℝ 1 (volume : Measure ℝ)) x‖ =
        ∫ x, |(f : ℝ → ℝ) (x + h) - f x| from
      integral_congr_ae ((Lp.coeFn_sub ((volume : Measure ℝ).translateLp 1 h f) f).and
        (MeasureTheory.Measure.coeFn_translateLp h f) |>.mono fun x ⟨hsub, htr⟩ ↦ by
        dsimp only; rw [Real.norm_eq_abs, hsub, Pi.sub_apply, htr, Function.comp_apply])]
  · intro ε hε
    obtain ⟨C, hC, hC_bd⟩ := integral_abs_deriv_deriv_smoothCutoff_le
    obtain ⟨R₁, hR₁, hR₁_bd⟩ := tendsto_setIntegral_tail_abs hf_int.abs (ε / 4) (by positivity)
    set R := max R₁ (4 * B' * C / ε + 1)
    have hR : 0 < R := lt_of_lt_of_le hR₁ (le_max_left _ _)
    refine ⟨2 * R, by positivity, fun k ↦ ?_⟩
    have hle_set : ∫ x in {x : ℝ | 2 * R < |x|}, |vs k x| ≤
        ∫ x in {x : ℝ | 2 * R ≤ |x|}, |vs k x| :=
      setIntegral_mono_set (hv_int k).abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun x (hx : 2 * R < |x|) ↦ le_of_lt hx)
    have hf_sub : ∫ x in {x : ℝ | R < |x|}, |(f : ℝ → ℝ) x| ≤
        ∫ x in {x : ℝ | R₁ < |x|}, |(f : ℝ → ℝ) x| :=
      setIntegral_mono_set hf_int.abs.integrableOn (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun x (hx : R < |x|) ↦ (le_max_left R₁ _).trans_lt hx)
    have hcutoff : B' * ∫ x, |deriv (deriv (smoothCutoff R)) x| ≤ ε / 4 := by
      calc B' * ∫ x, |deriv (deriv (smoothCutoff R)) x|
          ≤ B' * (C / R) := mul_le_mul_of_nonneg_left (hC_bd hR) hB'
        _ ≤ B' * (C / (4 * B' * C / ε + 1)) := by gcongr; exact le_max_right _ _
        _ ≤ ε / 4 := by
            by_cases hBC : B' * C = 0
            · rw [show B' * (C / (4 * B' * C / ε + 1)) = (B' * C) / (4 * B' * C / ε + 1) by ring,
                hBC, zero_div]; positivity
            · have hBCp : 0 < B' * C := lt_of_le_of_ne (mul_nonneg hB' hC) (Ne.symm hBC)
              have hden : 0 < 4 * B' * C / ε := by
                rw [mul_assoc]; exact div_pos (mul_pos four_pos hBCp) hε
              have hBp : B' ≠ 0 := left_ne_zero_of_mul hBCp.ne'
              have hCp : C ≠ 0 := right_ne_zero_of_mul hBCp.ne'
              calc B' * (C / (4 * B' * C / ε + 1))
                  = (B' * C) / (4 * B' * C / ε + 1) := by ring
                _ ≤ (B' * C) / (4 * B' * C / ε) :=
                    div_le_div_of_nonneg_left hBCp.le hden (by linarith)
                _ = ε / 4 := by field_simp [hBp, hCp, hε.ne']
    have htail := hv_tail k hR
    have hR₁_abs : ∫ x in {x : ℝ | R₁ < |x|}, |(f : ℝ → ℝ) x| < ε / 4 := by
      simpa only [abs_abs] using hR₁_bd
    linarith

end L1AndTailHelpers

/-! ### 3. Whole-Line Helmholtz Fixed Point and Uniform Estimates -/

section RegularizedResolvent

private lemma integrable_regPsiInv {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (q : Lp ℝ 1 (volume : Measure ℝ)) :
    Integrable (fun y ↦ regPsiInv Ψ M δ (q y)) := by
  have hspec := regPsiInv_spec hΨc hΨm hM hδ
  have hq := memLp_one_iff_integrable.1 (Lp.memLp q)
  exact (hq.norm.const_mul δ⁻¹).mono' (hspec.1.comp_aestronglyMeasurable hq.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs, hspec.2.2.1] using hspec.2.2.2.2.2.2 (q y) 0)

/-- Contraction Helmholtz operator for the regularized resolvent fixed point. -/
def regConvOp (Ψ : ℝ → ℝ) (M δ lam : ℝ)
    (f q : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ :=
  fun x ↦ expGreenConv (lam / (2 / δ))
    (fun y ↦ (2 / δ)⁻¹ * f y + (q y - (2 / δ)⁻¹ * regPsiInv Ψ M δ (q y))) x

theorem memLp_regConvOp {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f q : Lp ℝ 1 (volume : Measure ℝ)) :
    MemLp (regConvOp Ψ M δ lam f q) 1 (volume : Measure ℝ) :=
  memLp_one_iff_integrable.2 (integrable_expGreenConv _
    (((memLp_one_iff_integrable.1 (Lp.memLp f)).const_mul _).add
      ((memLp_one_iff_integrable.1 (Lp.memLp q)).sub
        ((integrable_regPsiInv hΨc hΨm hM hδ q).const_mul _))))

/-- `L¹(ℝ)`-valued contraction Helmholtz operator for the regularized resolvent fixed point. -/
def regConvLpOp {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f q : Lp ℝ 1 (volume : Measure ℝ)) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  (memLp_regConvOp hΨc hΨm hM hδ f q).toLp (regConvOp Ψ M δ lam f q)

theorem regConvStep_mono_and_lip {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    let c : ℝ := 2 / δ; let ρ : ℝ := 1 - δ / (2 * (max |Ψ (-M)| |Ψ M| / δ + δ))
    0 ≤ ρ ∧ ρ < 1 ∧ Monotone (fun r ↦ r - c⁻¹ * regPsiInv Ψ M δ r) ∧
      ∀ r₁ r₂, |(r₁ - c⁻¹ * regPsiInv Ψ M δ r₁) - (r₂ - c⁻¹ * regPsiInv Ψ M δ r₂)| ≤
        ρ * |r₁ - r₂| := by
  set c : ℝ := 2 / δ; set L : ℝ := max |Ψ (-M)| |Ψ M| / δ + δ; set ρ : ℝ := 1 - δ / (2 * L)
  have hL : δ ≤ L := by
    have hnn : 0 ≤ max |Ψ (-M)| |Ψ M| / δ := by positivity
    linarith
  have hfrac_pos : 0 < δ / (2 * L) := by positivity
  have hfrac_le : δ / (2 * L) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hspec := regPsiInv_spec hΨc hΨm hM hδ
  have hmono : Monotone (fun r ↦ r - c⁻¹ * regPsiInv Ψ M δ r) := fun r₁ r₂ hr ↦ by
    have hlip := hspec.2.2.2.2.2.2 r₂ r₁
    rw [abs_of_nonneg (sub_nonneg.2 (hspec.2.1 hr)), abs_of_nonneg (sub_nonneg.2 hr)] at hlip
    have hc_inv : c⁻¹ * (regPsiInv Ψ M δ r₂ - regPsiInv Ψ M δ r₁) ≤ (1 / 2) * (r₂ - r₁) :=
      (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq
        (by simp only [c]; field_simp [hδ.ne'])
    linarith [sub_nonneg.2 hr]
  refine ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith, hmono, fun r₁ r₂ ↦ ?_⟩
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · simpa [abs_sub_comm] using this r₂ r₁ (le_of_not_ge hle)
  have hc_low : (δ / (2 * L)) * (r₂ - r₁) ≤ c⁻¹ * (regPsiInv Ψ M δ r₂ - regPsiInv Ψ M δ r₁) :=
    (by simp only [c]; field_simp [hδ.ne'] :
        (δ / (2 * L)) * (r₂ - r₁) = c⁻¹ * (L⁻¹ * (r₂ - r₁))).trans_le
      (mul_le_mul_of_nonneg_left (hspec.2.2.2.2.2.1 r₁ r₂ hle) (by positivity))
  rw [abs_sub_comm (r₁ - _), abs_sub_comm r₁ r₂,
    abs_of_nonneg (sub_nonneg.2 (hmono hle)), abs_of_nonneg (sub_nonneg.2 hle)]
  dsimp [ρ]; linarith

theorem contractingWith_regConvLpOp {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    let ρ : ℝ := 1 - δ / (2 * (max |Ψ (-M)| |Ψ M| / δ + δ))
    ContractingWith ⟨ρ, (regConvStep_mono_and_lip hΨc hΨm hM hδ).1⟩
      (regConvLpOp hΨc hΨm hM hδ (lam := lam) f) := by
  have hstep := regConvStep_mono_and_lip hΨc hΨm hM hδ
  set c : ℝ := 2 / δ; set α : ℝ := lam / c
  set ρ : ℝ := 1 - δ / (2 * (max |Ψ (-M)| |Ψ M| / δ + δ))
  refine ⟨by exact_mod_cast hstep.2.1, fun q₁ q₂ ↦ ?_⟩
  have hdist : dist (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₁)
      (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₂) ≤ ρ * dist q₁ q₂ := by
    rw [dist_eq_norm, dist_eq_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
    have hq₁_int := memLp_one_iff_integrable.1 (Lp.memLp q₁)
    have hq₂_int := memLp_one_iff_integrable.1 (Lp.memLp q₂)
    have hg_int : ∀ q : Lp ℝ 1 (volume : Measure ℝ),
        Integrable (fun y ↦ c⁻¹ * f y + (q y - c⁻¹ * regPsiInv Ψ M δ (q y))) := fun q ↦
      (hf_int.const_mul _).add ((memLp_one_iff_integrable.1 (Lp.memLp q)).sub
        ((integrable_regPsiInv hΨc hΨm hM hδ q).const_mul _))
    have hL_eq : ∫ x, ‖(regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₁ -
          regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₂ : Lp ℝ 1 (volume : Measure ℝ)) x‖ =
        ∫ x, |expGreenConv α (fun y ↦ (q₁ y - c⁻¹ * regPsiInv Ψ M δ (q₁ y)) -
          (q₂ y - c⁻¹ * regPsiInv Ψ M δ (q₂ y))) x| := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₁)
          (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₂),
        (memLp_regConvOp hΨc hΨm hM hδ (lam := lam) f q₁).coeFn_toLp,
        (memLp_regConvOp hΨc hΨm hM hδ (lam := lam) f q₂).coeFn_toLp] with x hsub h1 h2
      rw [Real.norm_eq_abs, hsub, Pi.sub_apply]
      dsimp only [regConvLpOp]
      rw [h1, h2]
      simp only [regConvOp, ← show c = 2 / δ from rfl, ← show α = lam / c from rfl]
      rw [← expGreenConv_sub α (hg_int q₁) (hg_int q₂)]; congr 2; ext y; ring
    have hR_eq : ∫ x, ‖(q₁ - q₂ : Lp ℝ 1 (volume : Measure ℝ)) x‖ = ∫ x, |q₁ x - q₂ x| :=
      integral_congr_ae ((Lp.coeFn_sub q₁ q₂).mono fun x hsub ↦ by
        dsimp only; rw [Real.norm_eq_abs, hsub, Pi.sub_apply])
    rw [hL_eq, hR_eq]
    have hdiff_int : Integrable (fun y ↦ (q₁ y - c⁻¹ * regPsiInv Ψ M δ (q₁ y)) -
        (q₂ y - c⁻¹ * regPsiInv Ψ M δ (q₂ y))) :=
      (hq₁_int.sub ((integrable_regPsiInv hΨc hΨm hM hδ q₁).const_mul _)).sub
        (hq₂_int.sub ((integrable_regPsiInv hΨc hΨm hM hδ q₂).const_mul _))
    calc ∫ x, |expGreenConv α (fun y ↦ (q₁ y - c⁻¹ * regPsiInv Ψ M δ (q₁ y)) -
            (q₂ y - c⁻¹ * regPsiInv Ψ M δ (q₂ y))) x|
        ≤ ∫ x, |(q₁ x - c⁻¹ * regPsiInv Ψ M δ (q₁ x)) -
            (q₂ x - c⁻¹ * regPsiInv Ψ M δ (q₂ x))| := integral_abs_expGreenConv_le α hdiff_int
      _ ≤ ∫ x, ρ * |q₁ x - q₂ x| :=
          integral_mono_ae hdiff_int.abs ((hq₁_int.sub hq₂_int).abs.const_mul ρ)
            (Eventually.of_forall fun x ↦ hstep.2.2.2 (q₁ x) (q₂ x))
      _ = ρ * ∫ x, |q₁ x - q₂ x| := MeasureTheory.integral_const_mul _ _
  calc edist (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₁)
        (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₂)
      = ENNReal.ofReal (dist (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₁)
          (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q₂)) := edist_dist _ _
    _ ≤ ENNReal.ofReal (ρ * dist q₁ q₂) := ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal ρ * ENNReal.ofReal (dist q₁ q₂) := ENNReal.ofReal_mul hstep.1
    _ = ENNReal.ofNNReal ⟨ρ, (regConvStep_mono_and_lip hΨc hΨm hM hδ).1⟩ * edist q₁ q₂ := by
        rw [← edist_dist, ENNReal.ofReal_eq_coe_nnreal hstep.1]; rfl

/-- Fixed-point `q_δ = regPsi(v_δ)` of the regularized whole-line Helmholtz contraction. -/
def regSolQ {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  (contractingWith_regConvLpOp hΨc hΨm hM hδ (lam := lam) f).fixedPoint
    (regConvLpOp hΨc hΨm hM hδ (lam := lam) f)

/-- Regularized resolvent solution `v_δ = regPsiInv (regSolQ ...)`. -/
def regSolV {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) : ℝ :=
  regPsiInv Ψ M δ (regSolQ hΨc hΨm hM hδ (lam := lam) f x)

theorem regSolV_def {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    regSolV hΨc hΨm hM hδ (lam := lam) f x =
      regPsiInv Ψ M δ (regSolQ hΨc hΨm hM hδ (lam := lam) f x) := rfl

theorem integrable_regSolV {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Integrable (regSolV hΨc hΨm hM hδ (lam := lam) f) :=
  integrable_regPsiInv hΨc hΨm hM hδ (regSolQ hΨc hΨm hM hδ (lam := lam) f)

private lemma regSolQ_ae_eq_expGreenConv {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (regSolQ hΨc hΨm hM hδ (lam := lam) f : ℝ → ℝ) =ᵐ[volume]
      regConvOp Ψ M δ lam f (regSolQ hΨc hΨm hM hδ (lam := lam) f) := by
  have hfix := congrArg (fun q : Lp ℝ 1 (volume : Measure ℝ) ↦ (q : ℝ → ℝ))
    (contractingWith_regConvLpOp hΨc hΨm hM hδ (lam := lam) f).fixedPoint_isFixedPt
  have hcoe := (memLp_regConvOp hΨc hΨm hM hδ (lam := lam) f
    (regSolQ hΨc hΨm hM hδ (lam := lam) f)).coeFn_toLp
  filter_upwards [hcoe] with x hx
  exact (congrFun hfix x).symm.trans hx

theorem regSolV_zero {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) :
    regSolQ hΨc hΨm hM hδ (lam := lam) 0 = 0 ∧
      regSolV hΨc hΨm hM hδ (lam := lam) 0 =ᵐ[volume] 0 := by
  have hspec := regPsiInv_spec hΨc hΨm hM hδ
  have h0 : regConvLpOp hΨc hΨm hM hδ (lam := lam) 0 0 = 0 := by
    ext1
    refine (memLp_regConvOp hΨc hΨm hM hδ (lam := lam) 0 0).coeFn_toLp.trans ?_
    have hzero : (fun y ↦ (2 / δ)⁻¹ * (0 : Lp ℝ 1 (volume : Measure ℝ)) y +
        ((0 : Lp ℝ 1 (volume : Measure ℝ)) y -
          (2 / δ)⁻¹ * regPsiInv Ψ M δ ((0 : Lp ℝ 1 (volume : Measure ℝ)) y))) =ᵐ[volume] 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)] with y _
      simp [hspec.2.2.1]
    have hconv : (fun x ↦ expGreenConv (lam / (2 / δ))
        (fun y ↦ (2 / δ)⁻¹ * (0 : Lp ℝ 1 (volume : Measure ℝ)) y +
          ((0 : Lp ℝ 1 (volume : Measure ℝ)) y -
            (2 / δ)⁻¹ * regPsiInv Ψ M δ ((0 : Lp ℝ 1 (volume : Measure ℝ)) y))) x) = 0 := by
      ext x
      rw [expGreenConv_def]
      exact MeasureTheory.integral_eq_zero_of_ae
        (hzero.mono fun y hy ↦ by dsimp only at hy; dsimp only; rw [hy, Pi.zero_apply, mul_zero])
    exact Filter.EventuallyEq.trans (Eventually.of_forall fun x ↦ congrFun hconv x)
      (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)).symm
  have hq0 : regSolQ hΨc hΨm hM hδ (lam := lam) 0 = 0 := by
    exact ((contractingWith_regConvLpOp hΨc hΨm hM hδ (lam := lam) 0).fixedPoint_unique h0).symm
  refine ⟨hq0, ?_⟩
  filter_upwards [hq0 ▸ Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)] with x hx
  simp [regSolV, hx, hspec.2.2.1]

theorem regSolV_ae_abs_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hlam : 0 < lam)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M) :
    (∀ᵐ x, regPsi Ψ M δ (-M) ≤ regSolQ hΨc hΨm hM hδ (lam := lam) f x ∧
      regSolQ hΨc hΨm hM hδ (lam := lam) f x ≤ regPsi Ψ M δ M) ∧
      (∀ᵐ x, |regSolV hΨc hΨm hM hδ (lam := lam) f x| ≤ M) := by
  set c : ℝ := 2 / δ; set α : ℝ := lam / c
  have hα : 0 < α := div_pos hlam (by positivity)
  have hspec := regPsiInv_spec hΨc hΨm hM hδ
  have hstep := regConvStep_mono_and_lip hΨc hΨm hM hδ
  set Rm : ℝ := regPsi Ψ M δ (-M); set Rp : ℝ := regPsi Ψ M δ M
  have hRm0 : Rm ≤ 0 := by
    have := monotone_regPsi_sub hΨc hΨm M hδ (neg_nonpos.2 hM); rw [regPsi_zero] at this
    linarith [mul_nonneg hδ.le (sub_nonneg.2 (neg_nonpos.2 hM))]
  have hRp0 : 0 ≤ Rp := by
    have := monotone_regPsi_sub hΨc hΨm M hδ hM; rw [regPsi_zero] at this
    linarith [mul_nonneg hδ.le (sub_nonneg.2 hM)]
  set T := regConvLpOp hΨc hΨm hM hδ (lam := lam) f
  have hpres : ∀ q : Lp ℝ 1 (volume : Measure ℝ), (∀ᵐ x, Rm ≤ q x ∧ q x ≤ Rp) →
      ∀ᵐ x, Rm ≤ T q x ∧ T q x ≤ Rp := fun q hq ↦ by
    have hg_int : Integrable (fun y ↦ c⁻¹ * f y + (q y - c⁻¹ * regPsiInv Ψ M δ (q y))) :=
      ((memLp_one_iff_integrable.1 (Lp.memLp f)).const_mul _).add
        ((memLp_one_iff_integrable.1 (Lp.memLp q)).sub
          ((integrable_regPsiInv hΨc hΨm hM hδ q).const_mul _))
    have hlo : ∀ᵐ y, Rm ≤ c⁻¹ * f y + (q y - c⁻¹ * regPsiInv Ψ M δ (q y)) := by
      filter_upwards [hf_bdd, hq] with y hfy hqy
      have h1 : c⁻¹ * (-M) ≤ c⁻¹ * f y := mul_le_mul_of_nonneg_left (abs_le.1 hfy).1 (by positivity)
      have h2 := hstep.2.2.1 hqy.1
      dsimp only [Rm] at h2; rw [hspec.2.2.2.1 (-M)] at h2; linarith
    have hhi : ∀ᵐ y, c⁻¹ * f y + (q y - c⁻¹ * regPsiInv Ψ M δ (q y)) ≤ Rp := by
      filter_upwards [hf_bdd, hq] with y hfy hqy
      have h1 : c⁻¹ * f y ≤ c⁻¹ * M := mul_le_mul_of_nonneg_left (abs_le.1 hfy).2 (by positivity)
      have h2 := hstep.2.2.1 hqy.2
      dsimp only [Rp] at h2; rw [hspec.2.2.2.1 M] at h2; linarith
    filter_upwards [(memLp_regConvOp hΨc hΨm hM hδ (lam := lam) f q).coeFn_toLp] with x hx
    change Rm ≤ (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q : ℝ → ℝ) x ∧
      (regConvLpOp hΨc hΨm hM hδ (lam := lam) f q : ℝ → ℝ) x ≤ Rp
    dsimp only [regConvLpOp]; rw [hx]
    exact ⟨const_le_expGreenConv hα hg_int hlo x, expGreenConv_le_const hα hg_int hhi x⟩
  have hiter : ∀ n : ℕ, ∀ᵐ x, Rm ≤ (T^[n] 0 : Lp ℝ 1 (volume : Measure ℝ)) x ∧
      (T^[n] 0 : Lp ℝ 1 (volume : Measure ℝ)) x ≤ Rp := fun n ↦ by
    induction n with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℝ 1 (volume : Measure ℝ)] with x hx
      rw [Function.iterate_zero_apply, hx, Pi.zero_apply]; exact ⟨hRm0, hRp0⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact hpres (T^[n] 0) ih
  have htend_L1 : Tendsto (fun n ↦
      ∫ x, |(T^[n] 0 : Lp ℝ 1 (volume : Measure ℝ)) x - regSolQ hΨc hΨm hM hδ (lam := lam) f x|)
      atTop (𝓝 0) := by
    simpa only [T, regSolQ] using tendsto_Lp_one_iff_integral_abs.1
      ((contractingWith_regConvLpOp hΨc hΨm hM hδ (lam := lam) f).tendsto_iterate_fixedPoint 0)
  have hq_int := memLp_one_iff_integrable.1 (Lp.memLp (regSolQ hΨc hΨm hM hδ (lam := lam) f))
  have hmem := (ae_le_of_tendsto_L1 (fun n ↦ memLp_one_iff_integrable.1 (Lp.memLp (T^[n] 0)))
    hq_int aestronglyMeasurable_const htend_L1 (fun n ↦ (hiter n).mono fun _ h ↦ h.1)).and
    (ae_ge_of_tendsto_L1 (fun n ↦ memLp_one_iff_integrable.1 (Lp.memLp (T^[n] 0)))
      hq_int aestronglyMeasurable_const htend_L1 (fun n ↦ (hiter n).mono fun _ h ↦ h.2))
  refine ⟨hmem, hmem.mono fun x hx ↦ abs_le.2 ?_⟩
  rw [regSolV]
  exact ⟨by simpa [hspec.2.2.2.1 (-M)] using hspec.2.1 hx.1,
    by simpa [hspec.2.2.2.1 M] using hspec.2.1 hx.2⟩

theorem regSolV_integral_eq {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x, regSolV hΨc hΨm hM hδ (lam := lam) f x = ∫ x, (f : ℝ → ℝ) x := by
  set c : ℝ := 2 / δ; set α : ℝ := lam / c
  have hα : 0 < α := div_pos hlam (by positivity); have hc : c ≠ 0 := by positivity
  have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
  have hq_int := memLp_one_iff_integrable.1 (Lp.memLp (regSolQ hΨc hΨm hM hδ (lam := lam) f))
  have hv_int := integrable_regSolV hΨc hΨm hM hδ (lam := lam) f
  have hg_int : Integrable (fun y ↦ c⁻¹ * f y +
      (regSolQ hΨc hΨm hM hδ (lam := lam) f y - c⁻¹ * regSolV hΨc hΨm hM hδ (lam := lam) f y)) :=
    (hf_int.const_mul _).add (hq_int.sub (hv_int.const_mul _))
  have hq_eq : ∫ x, (regSolQ hΨc hΨm hM hδ (lam := lam) f : ℝ → ℝ) x =
      ∫ x, expGreenConv α (fun y ↦ c⁻¹ * f y +
        (regSolQ hΨc hΨm hM hδ (lam := lam) f y - c⁻¹ * regSolV hΨc hΨm hM hδ (lam := lam) f y))
        x := integral_congr_ae (regSolQ_ae_eq_expGreenConv hΨc hΨm hM hδ (lam := lam) f)
  have h1 : Integrable (fun x ↦ c⁻¹ * (f : ℝ → ℝ) x) := hf_int.const_mul c⁻¹
  have h2 : Integrable (fun x ↦ (regSolQ hΨc hΨm hM hδ (lam := lam) f : ℝ → ℝ) x) := hq_int
  have h3 : Integrable (fun x ↦ c⁻¹ * regSolV hΨc hΨm hM hδ (lam := lam) f x) :=
    hv_int.const_mul c⁻¹
  have h23 : Integrable (fun x ↦ (regSolQ hΨc hΨm hM hδ (lam := lam) f : ℝ → ℝ) x -
      c⁻¹ * regSolV hΨc hΨm hM hδ (lam := lam) f x) := h2.sub h3
  have hlin : ∫ x, (c⁻¹ * (f : ℝ → ℝ) x +
      (regSolQ hΨc hΨm hM hδ (lam := lam) f x - c⁻¹ * regSolV hΨc hΨm hM hδ (lam := lam) f x)) =
      c⁻¹ * (∫ x, (f : ℝ → ℝ) x) +
        ((∫ x, (regSolQ hΨc hΨm hM hδ (lam := lam) f : ℝ → ℝ) x) -
          c⁻¹ * ∫ x, regSolV hΨc hΨm hM hδ (lam := lam) f x) := by
    rw [integral_add h1 h23, integral_sub h2 h3,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [integral_expGreenConv hα hg_int, hlin] at hq_eq
  have hmul : c⁻¹ * ∫ x, regSolV hΨc hΨm hM hδ (lam := lam) f x =
      c⁻¹ * ∫ x, (f : ℝ → ℝ) x := by linarith
  exact mul_left_cancel₀ (inv_ne_zero hc) hmul

theorem regSolV_mono {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)}
    (hle : (f₁ : ℝ → ℝ) ≤ᵐ[volume] f₂) :
    regSolV hΨc hΨm hM hδ (lam := lam) f₁ ≤ᵐ[volume]
      regSolV hΨc hΨm hM hδ (lam := lam) f₂ := by
  set c : ℝ := 2 / δ; set α : ℝ := lam / c
  have hspec := regPsiInv_spec hΨc hΨm hM hδ
  have hstep := regConvStep_mono_and_lip hΨc hΨm hM hδ
  set q₁ := regSolQ hΨc hΨm hM hδ (lam := lam) f₁
  set T₂ := regConvLpOp hΨc hΨm hM hδ (lam := lam) f₂
  have hf₁_int := memLp_one_iff_integrable.1 (Lp.memLp f₁)
  have hf₂_int := memLp_one_iff_integrable.1 (Lp.memLp f₂)
  have hq₁_int := memLp_one_iff_integrable.1 (Lp.memLp q₁)
  have hpres : ∀ q : Lp ℝ 1 (volume : Measure ℝ), (q₁ : ℝ → ℝ) ≤ᵐ[volume] q →
      (q₁ : ℝ → ℝ) ≤ᵐ[volume] T₂ q := fun q hq ↦ by
    have hq_int := memLp_one_iff_integrable.1 (Lp.memLp q)
    have hg₁ : Integrable (fun y ↦ c⁻¹ * f₁ y + (q₁ y - c⁻¹ * regPsiInv Ψ M δ (q₁ y))) :=
      (hf₁_int.const_mul _).add (hq₁_int.sub ((integrable_regPsiInv hΨc hΨm hM hδ q₁).const_mul _))
    have hg₂ : Integrable (fun y ↦ c⁻¹ * f₂ y + (q y - c⁻¹ * regPsiInv Ψ M δ (q y))) :=
      (hf₂_int.const_mul _).add (hq_int.sub ((integrable_regPsiInv hΨc hΨm hM hδ q).const_mul _))
    filter_upwards [regSolQ_ae_eq_expGreenConv hΨc hΨm hM hδ (lam := lam) f₁,
      (memLp_regConvOp hΨc hΨm hM hδ (lam := lam) f₂ q).coeFn_toLp] with x h1 h2
    dsimp only [T₂, regConvLpOp]
    rw [h1, h2]
    exact expGreenConv_mono α hg₁ hg₂ (hle.and hq |>.mono fun y ⟨hf, hqy⟩ ↦
      add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) (hstep.2.2.1 hqy)) x
  have hiter : ∀ n : ℕ, (q₁ : ℝ → ℝ) ≤ᵐ[volume] (T₂^[n] q₁ : Lp ℝ 1 (volume : Measure ℝ)) :=
    fun n ↦ by induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact hpres _ ih
  have htend : Tendsto (fun n ↦ ∫ x, |(T₂^[n] q₁ : Lp ℝ 1 (volume : Measure ℝ)) x -
      regSolQ hΨc hΨm hM hδ (lam := lam) f₂ x|) atTop (𝓝 0) := by
    simpa only [T₂, regSolQ] using tendsto_Lp_one_iff_integral_abs.1
      ((contractingWith_regConvLpOp hΨc hΨm hM hδ (lam := lam) f₂).tendsto_iterate_fixedPoint q₁)
  exact (ae_le_of_tendsto_L1 (fun n ↦ memLp_one_iff_integrable.1 (Lp.memLp (T₂^[n] q₁)))
    (memLp_one_iff_integrable.1 (Lp.memLp _)) hq₁_int.aestronglyMeasurable
    htend hiter).mono fun x (hx : (q₁ : ℝ → ℝ) x ≤ regSolQ hΨc hΨm hM hδ (lam := lam) f₂ x) ↦
      hspec.2.1 hx

theorem regSolV_integral_abs_sub_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hlam : 0 < lam)
    (f₁ f₂ : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x, |regSolV hΨc hΨm hM hδ (lam := lam) f₁ x -
        regSolV hΨc hΨm hM hδ (lam := lam) f₂ x| ≤
      ∫ x, |(f₁ : ℝ → ℝ) x - f₂ x| := by
  classical
  set T := fun (g : ℝ → ℝ) (x : ℝ) ↦
    if hg : MemLp g 1 (volume : Measure ℝ) then
      regSolV hΨc hΨm hM hδ (lam := lam) (hg.toLp g) x
    else 0
  have hT_eq : ∀ f : Lp ℝ 1 (volume : Measure ℝ),
      T (f : ℝ → ℝ) = regSolV hΨc hΨm hM hδ (lam := lam) f := fun f ↦ by simp [T, Lp.memLp f]
  have hf₁ := Lp.memLp f₁; have hf₂ := Lp.memLp f₂
  have hf₁₂ := memLp_one_iff_integrable.2
    ((memLp_one_iff_integrable.1 hf₁).sup (memLp_one_iff_integrable.1 hf₂))
  have hT_int : ∀ g (hg : MemLp g 1 (volume : Measure ℝ)), Integrable (T g) := fun g hg ↦ by
    simpa [T, hg] using integrable_regSolV hΨc hΨm hM hδ (lam := lam) (hg.toLp g)
  have hT_int_eq : ∀ g (hg : MemLp g 1 (volume : Measure ℝ)), ∫ x, T g x = ∫ x, g x :=
    fun g hg ↦ by
    simp only [T, hg, dite_true]
    exact (regSolV_integral_eq hΨc hΨm hM hδ hlam _).trans (integral_congr_ae hg.coeFn_toLp)
  have hT_mono : ∀ g₁ g₂ (hg₁ : MemLp g₁ 1 (volume : Measure ℝ))
      (hg₂ : MemLp g₂ 1 (volume : Measure ℝ)),
      g₁ ≤ᵐ[volume] g₂ → T g₁ ≤ᵐ[volume] T g₂ := fun g₁ g₂ hg₁ hg₂ hle ↦ by
    simp only [T, hg₁, hg₂, dite_true]; refine regSolV_mono hΨc hΨm hM hδ ?_
    filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp, hle] with x h1 h2 h; linarith
  simpa [hT_eq f₁, hT_eq f₂] using crandallTartar_abs_le (μ := volume) (T := T)
    (memLp_one_iff_integrable.1 hf₁) (memLp_one_iff_integrable.1 hf₂)
    (hT_int f₁ hf₁) (hT_int f₂ hf₂) (hT_int _ hf₁₂)
    (hT_mono _ _ hf₁ hf₁₂ (Eventually.of_forall fun x ↦ le_max_left _ _))
    (hT_mono _ _ hf₂ hf₁₂ (Eventually.of_forall fun x ↦ le_max_right _ _))
    (hT_int_eq f₁ hf₁) (hT_int_eq f₂ hf₂) (hT_int_eq _ hf₁₂)

theorem regSolV_translate_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (h : ℝ) :
    ∫ x, |regSolV hΨc hΨm hM hδ (lam := lam) f (x + h) -
        regSolV hΨc hΨm hM hδ (lam := lam) f x| ≤
      ∫ x, |(f : ℝ → ℝ) (x + h) - f x| := by
  set c : ℝ := 2 / δ; set α : ℝ := lam / c
  set q := regSolQ hΨc hΨm hM hδ (lam := lam) f
  set qh := (volume : Measure ℝ).translateLp 1 h q
  set fh := (volume : Measure ℝ).translateLp 1 h f
  have hqh_ae := MeasureTheory.Measure.coeFn_translateLp h q
  have hfh_ae := MeasureTheory.Measure.coeFn_translateLp h f
  have hq_shift : regSolQ hΨc hΨm hM hδ (lam := lam) fh = qh := by
    have hfix : regConvLpOp hΨc hΨm hM hδ (lam := lam) fh qh = qh := by
      ext1
      refine (memLp_regConvOp hΨc hΨm hM hδ (lam := lam) fh qh).coeFn_toLp.trans ?_
      have hq_ae := regSolQ_ae_eq_expGreenConv hΨc hΨm hM hδ (lam := lam) f
      have hcongr : (fun y ↦ c⁻¹ * fh y + (qh y - c⁻¹ * regPsiInv Ψ M δ (qh y))) =ᵐ[volume]
          fun y ↦ c⁻¹ * f (y + h) + (q (y + h) - c⁻¹ * regPsiInv Ψ M δ (q (y + h))) :=
        hfh_ae.and hqh_ae |>.mono fun y ⟨hfy, hqy⟩ ↦ by
          dsimp only [Function.comp_def] at hfy hqy
          dsimp only; rw [hfy, hqy]
      filter_upwards
        [hqh_ae, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hq_ae]
        with x h1 h2
      have hce : regConvOp Ψ M δ lam fh qh x =
          expGreenConv α (fun y ↦ c⁻¹ * f (y + h) +
            (q (y + h) - c⁻¹ * regPsiInv Ψ M δ (q (y + h)))) x := by
        simp only [regConvOp, α, c]
        exact MeasureTheory.integral_congr_ae
          (hcongr.mono fun y hy ↦ congrArg (expGreenKernel (lam / (2 / δ)) (x - y) * ·) hy)
      rw [hce, expGreenConv_translate α
        (fun y ↦ c⁻¹ * f y + (q y - c⁻¹ * regPsiInv Ψ M δ (q y))) x h]
      exact h2.symm.trans h1.symm
    exact ((contractingWith_regConvLpOp hΨc hΨm hM hδ (lam := lam) fh).fixedPoint_unique
      hfix).symm
  have hv_shift : regSolV hΨc hΨm hM hδ (lam := lam) fh =ᵐ[volume]
      fun x ↦ regSolV hΨc hΨm hM hδ (lam := lam) f (x + h) :=
    hqh_ae.mono fun x hx ↦ by simp only [regSolV, hq_shift]; exact congrArg (regPsiInv Ψ M δ) hx
  have hle := regSolV_integral_abs_sub_le hΨc hΨm hM hδ hlam fh f
  have hL : ∫ x, |regSolV hΨc hΨm hM hδ (lam := lam) f (x + h) -
      regSolV hΨc hΨm hM hδ (lam := lam) f x| =
      ∫ x, |regSolV hΨc hΨm hM hδ (lam := lam) fh x -
        regSolV hΨc hΨm hM hδ (lam := lam) f x| :=
    integral_congr_ae (hv_shift.symm.mono fun x hx ↦ by dsimp only; dsimp only at hx; rw [hx])
  have hR : ∫ x, |(fh : ℝ → ℝ) x - f x| = ∫ x, |(f : ℝ → ℝ) (x + h) - f x| :=
    integral_congr_ae (hfh_ae.mono fun x hx ↦ by
      dsimp only [Function.comp_def] at hx; dsimp only; rw [hx])
  linarith

theorem regSolV_pde {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hlam : 0 < lam)
    (f : Lp ℝ 1 (volume : Measure ℝ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → φ x = 0) :
    ∫ x, (regSolV hΨc hΨm hM hδ (lam := lam) f x * φ x -
        lam * regSolQ hΨc hΨm hM hδ (lam := lam) f x * deriv (deriv φ) x) =
      ∫ x, (f : ℝ → ℝ) x * φ x := by
  set c : ℝ := 2 / δ; set α : ℝ := lam / c
  have hα : 0 < α := div_pos hlam (by positivity); have hc : c ≠ 0 := by positivity
  set q := regSolQ hΨc hΨm hM hδ (lam := lam) f
  set v := regSolV hΨc hΨm hM hδ (lam := lam) f
  have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
  have hq_int := memLp_one_iff_integrable.1 (Lp.memLp q)
  have hv_int := integrable_regSolV hΨc hΨm hM hδ (lam := lam) f
  have hg_int : Integrable (fun y ↦ c⁻¹ * f y + (q y - c⁻¹ * v y)) :=
    (hf_int.const_mul _).add (hq_int.sub (hv_int.const_mul _))
  have hhelm := integral_expGreenConv_mul_helmholtz hα hg_int hφ hR hsupp
  have hdd_cont : Continuous (deriv (deriv φ)) :=
    (contDiff_deriv_of_contDiff_infty hφ).continuous_deriv (by simp)
  have hsupp_dd : ∀ x, R + 2 ≤ |x| → deriv (deriv φ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_abs_ge (fun y hy ↦ deriv_eq_zero_of_abs_ge hsupp hy) (by linarith)
  have hL : ∫ x, (q : ℝ → ℝ) x * (φ x - α * deriv (deriv φ) x) =
      (∫ x, (q : ℝ → ℝ) x * φ x) - α * ∫ x, (q : ℝ → ℝ) x * deriv (deriv φ) x := by
    rw [show (fun x ↦ (q : ℝ → ℝ) x * (φ x - α * deriv (deriv φ) x)) =
        fun x ↦ (q : ℝ → ℝ) x * φ x - α * ((q : ℝ → ℝ) x * deriv (deriv φ) x) from
          funext fun _ ↦ by ring,
      integral_sub (integrable_mul_compact hq_int hφ.continuous hsupp)
        ((integrable_mul_compact hq_int hdd_cont hsupp_dd).const_mul α),
      MeasureTheory.integral_const_mul]
  have hR' : ∫ x, (c⁻¹ * (f : ℝ → ℝ) x + ((q : ℝ → ℝ) x - c⁻¹ * v x)) * φ x =
      c⁻¹ * (∫ x, (f : ℝ → ℝ) x * φ x) + (∫ x, (q : ℝ → ℝ) x * φ x) -
        c⁻¹ * ∫ x, v x * φ x := by
    have h1 : Integrable (fun x ↦ c⁻¹ * ((f : ℝ → ℝ) x * φ x)) :=
      (integrable_mul_compact hf_int hφ.continuous hsupp).const_mul c⁻¹
    have h2 : Integrable (fun x ↦ (q : ℝ → ℝ) x * φ x) :=
      integrable_mul_compact hq_int hφ.continuous hsupp
    have h3 : Integrable (fun x ↦ c⁻¹ * (v x * φ x)) :=
      (integrable_mul_compact hv_int hφ.continuous hsupp).const_mul c⁻¹
    have h23 : Integrable (fun x ↦ (q : ℝ → ℝ) x * φ x - c⁻¹ * (v x * φ x)) := h2.sub h3
    rw [show (fun x ↦ (c⁻¹ * (f : ℝ → ℝ) x + ((q : ℝ → ℝ) x - c⁻¹ * v x)) * φ x) =
        fun x ↦ c⁻¹ * ((f : ℝ → ℝ) x * φ x) + ((q : ℝ → ℝ) x * φ x - c⁻¹ * (v x * φ x)) from
          funext fun _ ↦ by ring,
      integral_add h1 h23, integral_sub h2 h3,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    ring
  have hconv_eq : ∫ x, expGreenConv α (fun y ↦ c⁻¹ * f y + (q y - c⁻¹ * v y)) x *
        (φ x - α * deriv (deriv φ) x) =
      ∫ x, (q : ℝ → ℝ) x * (φ x - α * deriv (deriv φ) x) :=
    integral_congr_ae ((regSolQ_ae_eq_expGreenConv hΨc hΨm hM hδ (lam := lam) f).symm.mono
      fun x hx ↦ by
        simp only [regConvOp, ← show c = 2 / δ from rfl, ← show α = lam / c from rfl] at hx
        exact congrArg (· * (φ x - α * deriv (deriv φ) x)) hx)
  rw [hconv_eq, hL, hR'] at hhelm
  have hcancel : c⁻¹ * (∫ x, v x * φ x) - α * ∫ x, (q : ℝ → ℝ) x * deriv (deriv φ) x =
      c⁻¹ * ∫ x, (f : ℝ → ℝ) x * φ x := by linarith
  have hca : c * α = lam := by simp only [α]; field_simp [hc]
  have hscaled : (∫ x, v x * φ x) - lam * ∫ x, (q : ℝ → ℝ) x * deriv (deriv φ) x =
      ∫ x, (f : ℝ → ℝ) x * φ x := by
    calc (∫ x, v x * φ x) - lam * ∫ x, (q : ℝ → ℝ) x * deriv (deriv φ) x
        = c * (c⁻¹ * (∫ x, v x * φ x) - α * ∫ x, (q : ℝ → ℝ) x * deriv (deriv φ) x) := by
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← mul_assoc, hca]
      _ = c * (c⁻¹ * ∫ x, (f : ℝ → ℝ) x * φ x) := by rw [hcancel]
      _ = ∫ x, (f : ℝ → ℝ) x * φ x := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [integral_sub (integrable_mul_compact hv_int hφ.continuous hsupp)
    (by simpa only [mul_assoc] using
      (integrable_mul_compact hq_int hdd_cont hsupp_dd).const_mul lam)]
  simpa only [mul_assoc, MeasureTheory.integral_const_mul] using hscaled

theorem regSolV_tail_le {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨm : Monotone Ψ)
    {M δ lam : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 < lam)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf_bdd : ∀ᵐ x, |(f : ℝ → ℝ) x| ≤ M)
    {R : ℝ} (hR : 0 < R) :
    ∫ x in {x : ℝ | 2 * R ≤ |x|}, |regSolV hΨc hΨm hM hδ (lam := lam) f x| ≤
      2 * (∫ x in {x : ℝ | R < |x|}, |(f : ℝ → ℝ) x|) +
        2 * lam * (2 * max |Ψ (-M)| |Ψ M| + M) *
          ∫ x, |deriv (deriv (smoothCutoff R)) x| := by
  have hf_int := memLp_one_iff_integrable.1 (Lp.memLp f)
  set fAbs : Lp ℝ 1 (volume : Measure ℝ) :=
    (memLp_one_iff_integrable.2 hf_int.abs).toLp (fun x ↦ |f x|)
  have hfAbs_ae := (memLp_one_iff_integrable.2 hf_int.abs).coeFn_toLp
  have hfAbs_nn : ∀ᵐ x, 0 ≤ (fAbs : ℝ → ℝ) x :=
    hfAbs_ae.mono fun x hx ↦ by rw [hx]; exact abs_nonneg _
  have hfAbs_bdd : ∀ᵐ x, |(fAbs : ℝ → ℝ) x| ≤ M :=
    hfAbs_ae.and hf_bdd |>.mono fun x ⟨hx, hb⟩ ↦ by rw [hx, abs_abs]; exact hb
  have hfneg_bdd : ∀ᵐ x, |((-fAbs : Lp ℝ 1 (volume : Measure ℝ)) : ℝ → ℝ) x| ≤ M :=
    (Lp.coeFn_neg fAbs).and hfAbs_bdd |>.mono fun x ⟨h1, h2⟩ ↦ by
      rw [h1, Pi.neg_apply, abs_neg]; exact h2
  have hB_est : ∀ {g : Lp ℝ 1 (volume : Measure ℝ)}, (∀ᵐ x, |(g : ℝ → ℝ) x| ≤ M) →
      ∀ᵐ x, |regSolQ hΨc hΨm hM hδ (lam := lam) g x| ≤ 2 * max |Ψ (-M)| |Ψ M| + M := fun hg ↦ by
    have hBn : |regPsi Ψ M δ (-M)| ≤ 2 * max |Ψ (-M)| |Ψ M| + M := by
      have := abs_regPsi_le hΨm hM hδ (-M); rw [abs_neg, abs_of_nonneg hM] at this; nlinarith
    have hBp : |regPsi Ψ M δ M| ≤ 2 * max |Ψ (-M)| |Ψ M| + M := by
      have := abs_regPsi_le hΨm hM hδ M; rw [abs_of_nonneg hM] at this; nlinarith
    filter_upwards [(regSolV_ae_abs_le hΨc hΨm hM hδ hlam hg).1] with x hx
    rw [abs_le]; exact ⟨by linarith [(abs_le.1 hBn).1, hx.1], by linarith [(abs_le.1 hBp).2, hx.2]⟩
  have hv0 := (regSolV_zero hΨc hΨm hM hδ (lam := lam)).2
  have hvpos_nn : ∀ᵐ x, 0 ≤ regSolV hΨc hΨm hM hδ (lam := lam) fAbs x :=
    hv0.and (regSolV_mono hΨc hΨm hM hδ (lam := lam) (f₁ := 0) (f₂ := fAbs)
      (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ) |>.and hfAbs_nn |>.mono fun _ ⟨h0, h⟩ ↦ by
        rw [h0]; exact h)) |>.mono fun _ ⟨h0, hp⟩ ↦ by
      change regSolV hΨc hΨm hM hδ 0 _ = (0 : ℝ → ℝ) _ at h0
      rw [h0, Pi.zero_apply] at hp; exact hp
  have hvneg_nn : ∀ᵐ x, 0 ≤ -regSolV hΨc hΨm hM hδ (lam := lam) (-fAbs) x :=
    hv0.and (regSolV_mono hΨc hΨm hM hδ (lam := lam) (f₁ := -fAbs) (f₂ := 0)
      (Lp.coeFn_zero ℝ 1 (volume : Measure ℝ) |>.and (Lp.coeFn_neg fAbs) |>.and hfAbs_nn
        |>.mono fun _ ⟨⟨h0, hn⟩, h⟩ ↦ by rw [h0, hn, Pi.zero_apply, Pi.neg_apply]; linarith))
      |>.mono fun _ ⟨h0, hn⟩ ↦ by
        change regSolV hΨc hΨm hM hδ 0 _ = (0 : ℝ → ℝ) _ at h0
        rw [h0, Pi.zero_apply] at hn; linarith
  have hv_abs : ∀ᵐ x, |regSolV hΨc hΨm hM hδ (lam := lam) f x| ≤
      regSolV hΨc hΨm hM hδ (lam := lam) fAbs x +
        (-regSolV hΨc hΨm hM hδ (lam := lam) (-fAbs) x) :=
    hvpos_nn.and hvneg_nn |>.and
      (regSolV_mono hΨc hΨm hM hδ (lam := lam) (f₁ := f) (f₂ := fAbs)
        (hfAbs_ae.mono fun _ hx ↦ by rw [hx]; exact le_abs_self _)) |>.and
      (regSolV_mono hΨc hΨm hM hδ (lam := lam) (f₁ := -fAbs) (f₂ := f)
        ((Lp.coeFn_neg fAbs).and hfAbs_ae |>.mono fun _ ⟨hn, ha⟩ ↦ by
          rw [hn, Pi.neg_apply, ha]; exact neg_abs_le _)) |>.mono
      fun _ ⟨⟨⟨hp, hn⟩, h1⟩, h2⟩ ↦ abs_le.2 ⟨by linarith, by linarith⟩
  have hmeas_R : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hres := abs_tail_le_of_pos_neg_pdes hlam
    (integrable_regSolV hΨc hΨm hM hδ f) (integrable_regSolV hΨc hΨm hM hδ fAbs)
    (integrable_regSolV hΨc hΨm hM hδ (-fAbs)).neg
    (memLp_one_iff_integrable.1 (Lp.memLp _)).aestronglyMeasurable
    (memLp_one_iff_integrable.1 (Lp.memLp _)).aestronglyMeasurable.neg
    (memLp_one_iff_integrable.1 (Lp.memLp fAbs)) hfAbs_nn hvpos_nn hvneg_nn hv_abs
    (hB_est hfAbs_bdd)
    ((hB_est hfneg_bdd).mono fun _ hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hx)
    (regSolV_integral_eq hΨc hΨm hM hδ hlam fAbs)
    (by
      have hneg := regSolV_integral_eq hΨc hΨm hM hδ hlam (-fAbs)
      change ∫ x, (-regSolV hΨc hΨm hM hδ (-fAbs) x) = _
      rw [MeasureTheory.integral_neg, hneg, ← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae ((Lp.coeFn_neg fAbs).and hfAbs_ae |>.mono
        fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, Pi.neg_apply, neg_neg, h2]))
    (fun φ hφ ⟨_, _, hsupp⟩ ↦ regSolV_pde hΨc hΨm hM hδ hlam fAbs hφ (by positivity) hsupp)
    (fun φ hφ ⟨R₀, hR₀, hsupp⟩ ↦ by
      have hp := regSolV_pde hΨc hΨm hM hδ hlam (-fAbs) hφ hR₀ hsupp
      have hneg_eq : (fun x ↦ (-regSolV hΨc hΨm hM hδ (lam := lam) (-fAbs) x) * φ x -
          lam * (-regSolQ hΨc hΨm hM hδ (lam := lam) (-fAbs) x) * deriv (deriv φ) x) =
          fun x ↦ -(regSolV hΨc hΨm hM hδ (lam := lam) (-fAbs) x * φ x -
            lam * regSolQ hΨc hΨm hM hδ (lam := lam) (-fAbs) x * deriv (deriv φ) x) := by
        ext x; ring
      simp only [Pi.neg_apply]
      rw [hneg_eq, MeasureTheory.integral_neg, hp, ← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae ((Lp.coeFn_neg fAbs).and hfAbs_ae |>.mono
        fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, Pi.neg_apply, neg_mul, neg_neg, h2])) hR
  rwa [setIntegral_congr_ae hmeas_R (hfAbs_ae.mono fun x hx _ ↦ hx)] at hres

end RegularizedResolvent

/-! ### 4. Witnesses -/

section Witnesses

private lemma intervalIntegral_id_eq (a b : ℝ) : ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by simpa using (hasDerivAt_pow 2 s).div_const 2)
    (continuous_id.intervalIntegrable a b)
  simp only [id_eq] at h; linarith

/-- On the identity nonlinearity, `regPsi` at `δ = 1` evaluates explicitly on `[-1, 1]`. -/
theorem regPsi_id_eq {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    regPsi id 1 1 r = if r ≤ 0 then 2 * r + r ^ 2 / 4 else 2 * r - r ^ 2 / 4 := by
  have hc : Continuous (clampPsi id 1) := continuous_clampPsi continuous_id 1
  have h1 : ∀ s ∈ uIcc (-1 : ℝ) 1, clampPsi id 1 s = s := fun s hs ↦ by
    rw [uIcc_of_le (by norm_num)] at hs
    simp [clampPsi, min_eq_right hs.2, max_eq_right hs.1]
  have h0 : ∫ s in (-1 : ℝ)..1, clampPsi id 1 s = 0 := by
    rw [intervalIntegral.integral_congr h1, intervalIntegral_id_eq]; norm_num
  by_cases hr0 : r ≤ 0
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (r - 1) (-1)) (hc.intervalIntegrable (-1) (r + 1))
    have hL : ∫ s in (r - 1)..(-1 : ℝ), clampPsi id 1 s = r := by
      have hconst : ∀ s ∈ uIcc (r - 1) (-1 : ℝ), clampPsi id 1 s = -1 := fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs
        have hs1 : min (1 : ℝ) s = s := min_eq_right (hs.2.trans (by norm_num))
        simp [clampPsi, hs1, max_eq_left hs.2]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hR : ∫ s in (-1 : ℝ)..(r + 1), clampPsi id 1 s = (r + 1) ^ 2 / 2 - 1 / 2 := by
      have hid : ∀ s ∈ uIcc (-1 : ℝ) (r + 1), clampPsi id 1 s = s := fun s hs ↦ by
        rw [uIcc_of_le (by linarith [hr.1])] at hs
        have hs1 : min (1 : ℝ) s = s := min_eq_right (hs.2.trans (by linarith))
        simp [clampPsi, hs1, max_eq_right hs.1]
      rw [intervalIntegral.integral_congr hid, intervalIntegral_id_eq]; ring
    simp [hr0, regPsi_def, h0, ← hsplit, hL, hR]; ring
  · have hr0' : 0 ≤ r := le_of_not_ge hr0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (r - 1) 1) (hc.intervalIntegrable 1 (r + 1))
    have hL : ∫ s in (r - 1)..(1 : ℝ), clampPsi id 1 s = 1 / 2 - (r - 1) ^ 2 / 2 := by
      have hid : ∀ s ∈ uIcc (r - 1) (1 : ℝ), clampPsi id 1 s = s := fun s hs ↦ by
        rw [uIcc_of_le (by linarith [hr.2])] at hs
        have hs1 : min (1 : ℝ) s = s := min_eq_right hs.2
        simp [clampPsi, hs1, max_eq_right (by linarith [hs.1] : (-1 : ℝ) ≤ s)]
      rw [intervalIntegral.integral_congr hid, intervalIntegral_id_eq]; ring
    have hR : ∫ s in (1 : ℝ)..(r + 1), clampPsi id 1 s = r := by
      have hconst : ∀ s ∈ uIcc (1 : ℝ) (r + 1), clampPsi id 1 s = 1 := fun s hs ↦ by
        rw [uIcc_of_le (by linarith)] at hs
        have hs1 : min (1 : ℝ) s = 1 := min_eq_left hs.1
        simp [clampPsi, hs1]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, smul_eq_mul]
      ring
    simp [hr0, regPsi_def, h0, ← hsplit, hL, hR]; ring

/-- Zero-datum witness for `regSolV`: `regSolV` sends `0` to `0` almost everywhere. -/
theorem regSolV_zero_witness :
    regSolV continuous_id monotone_id (M := 1) (δ := 1) (lam := 1) zero_le_one one_pos 0 =ᵐ[volume]
      0 :=
  (regSolV_zero continuous_id monotone_id zero_le_one one_pos).2

end Witnesses

end PorousMedium
