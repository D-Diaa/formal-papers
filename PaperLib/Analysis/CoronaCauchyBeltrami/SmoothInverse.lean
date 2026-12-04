module

public import PaperLib.Analysis.CoronaCauchyBeltrami.MRSmoothBelt
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.Local.Morrey

/-!
# Uniform `W^{1,p}` and Hölder Bounds for Inverses of Smooth Beltrami Diffeomorphisms

Given a `C¹` compactly supported Beltrami coefficient `μ` with `‖μ‖ ≤ k < 1` and
`support μ ⊆ closedBall 0 R`, let `f : ℂ ≃ₜ ℂ` be the global `C¹`-diffeomorphism produced by
`Complex.exists_smoothCompactBeltrami_homeomorph`. This module proves that the inverse
`g := f.symm` is `C¹`, satisfies the inverse Beltrami equation
`∂_{\bar w} g = ν · ∂_w g` with `‖ν‖ ≤ k` and `support ν ⊆ closedBall 0 R_inv`, admits the
Cauchy representation `g w = w + T(∂_{\bar w} g)(w)`, and satisfies uniform displacement,
`Lᵖ`-gradient, and Morrey Hölder bounds depending ONLY on `(p, k, R)`.
-/

open scoped ComplexConjugate ENNReal NNReal Topology
open Bornology Filter MeasureTheory Metric Set TopologicalSpace

namespace Complex

@[expose] public section

/-! ### Part 1: Algebraic composition of Wirtinger linear maps and inverse `C¹` regularity -/

/-- Composition of two `mrWirtCLM` maps. -/
private theorem wirtingerCLM_comp (a b c d : ℂ) :
    (mrWirtCLM a b).comp (mrWirtCLM c d) =
      mrWirtCLM (a * c + b * conj d) (a * d + b * conj c) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, mr_wirtCLM_apply, map_add, map_mul,
    Complex.conj_conj]
  ring

/-- Injectivity of `(a, b) ↦ mrWirtCLM a b`. -/
private theorem wirtingerCLM_injective {a₁ b₁ a₂ b₂ : ℂ}
    (h : mrWirtCLM a₁ b₁ = mrWirtCLM a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₁ + b₁ = a₂ + b₂ := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) h
    simpa [mr_wirtCLM_apply] using this
  have hI : a₁ * I - b₁ * I = a₂ * I - b₂ * I := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) h
    simpa [mr_wirtCLM_apply, sub_eq_add_neg] using this
  have hI' : a₁ - b₁ = a₂ - b₂ := by
    have : (a₁ - b₁) * I = (a₂ - b₂) * I := by linear_combination hI
    exact mul_right_cancel₀ Complex.I_ne_zero this
  constructor
  · linear_combination (h1 + hI') / 2
  · linear_combination (h1 - hI') / 2

/-- The inverse of a global `C¹` homeomorphism `f : ℂ ≃ₜ ℂ` with strictly positive complex
Jacobian everywhere is globally `C¹`. -/
theorem contDiff_symm_of_homeomorph_jacobian_pos {f : ℂ ≃ₜ ℂ}
    (hf_cd : ContDiff ℝ 1 f) (hf_J : ∀ z : ℂ, 0 < complexJacobian f z) :
    ContDiff ℝ 1 f.symm := by
  rw [contDiff_iff_contDiffAt]
  intro w
  set z : ℂ := f.symm w
  have hdet_ne : (fderiv ℝ f z).toLinearMap.det ≠ 0 := by
    change (fderiv ℝ f z).det ≠ 0
    rw [mr_det_fderiv_eq_cJac]
    exact (hf_J z).ne'
  have hbij : Function.Bijective (fderiv ℝ f z).toLinearMap :=
    (Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet_ne))
  let Lz : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  have hfdz : HasFDerivAt f (Lz : ℂ →L[ℝ] ℂ) z :=
    (hf_cd.differentiable one_ne_zero z).hasFDerivAt
  have hcd_z : ContDiffAt ℝ 1 f z := hf_cd.contDiffAt
  let e : OpenPartialHomeomorph ℂ ℂ := hcd_z.toOpenPartialHomeomorph f hfdz one_ne_zero
  have he_coe : (e : ℂ → ℂ) = f := hcd_z.toOpenPartialHomeomorph_coe hfdz one_ne_zero
  have hfw : f z = w := f.apply_symm_apply w
  have hw_tgt : w ∈ e.target := by
    rw [← hfw]
    exact hcd_z.image_mem_toOpenPartialHomeomorph_target hfdz one_ne_zero
  have hcd_loc : ContDiffAt ℝ 1 e.symm w := by
    rw [← hfw]
    exact hcd_z.to_localInverse hfdz one_ne_zero
  have hev : (f.symm : ℂ → ℂ) =ᶠ[𝓝 w] e.symm := by
    filter_upwards [e.open_target.mem_nhds hw_tgt] with y hy
    have h1 : f (e.symm y) = y := by
      rw [← he_coe]
      exact e.right_inv hy
    calc f.symm y = f.symm (f (e.symm y)) := by rw [h1]
      _ = e.symm y := f.symm_apply_apply (e.symm y)
  exact hcd_loc.congr_of_eventuallyEq hev

/-- Inverse Wirtinger equation for a global `C¹` Beltrami diffeomorphism `f : ℂ ≃ₜ ℂ`:
at every `w ∈ ℂ`, `0 < J_{f⁻¹} w`, `∂(f⁻¹) w ≠ 0`, and
`∂̄(f⁻¹) w = -μ(f⁻¹ w) * conj (∂(f⁻¹) w)`. -/
private theorem inverse_beltrami_identities {f : ℂ ≃ₜ ℂ} {μ : ℂ → ℂ}
    (hf_cd : ContDiff ℝ 1 f) (hf_J : ∀ z, 0 < complexJacobian f z)
    (hbelt : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z) :
    ∀ w : ℂ, 0 < complexJacobian f.symm w ∧ planarWirtingerDeriv f.symm w ≠ 0 ∧
      planarWirtingerDerivBar f.symm w = -μ (f.symm w) * conj (planarWirtingerDeriv f.symm w) := by
  have hg_cd : ContDiff ℝ 1 f.symm := contDiff_symm_of_homeomorph_jacobian_pos hf_cd hf_J
  intro w
  set z : ℂ := f.symm w
  have hcomp_id : (fderiv ℝ f z).comp (fderiv ℝ f.symm w) = ContinuousLinearMap.id ℝ ℂ := by
    have hfd_f := (hf_cd.differentiable one_ne_zero z).hasFDerivAt
    have hfd_g := (hg_cd.differentiable one_ne_zero w).hasFDerivAt
    have hfg : (fun x : ℂ ↦ f (f.symm x)) = id := funext fun y ↦ f.apply_symm_apply y
    have hc := hfd_f.comp w hfd_g
    change HasFDerivAt (fun x : ℂ ↦ f (f.symm x)) _ w at hc
    rw [hfg] at hc
    exact hc.unique (hasFDerivAt_id w)
  have hJ_pos : 0 < complexJacobian f.symm w := by
    have hdet : complexJacobian f z * complexJacobian f.symm w = 1 := by
      rw [← mr_det_fderiv_eq_cJac, ← mr_det_fderiv_eq_cJac,
        ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
      change ((fderiv ℝ f z).comp (fderiv ℝ f.symm w)).det = 1
      rw [hcomp_id, ContinuousLinearMap.det]
      exact LinearMap.det_id
    have hfJ : 0 < complexJacobian f z := hf_J z
    nlinarith
  have hdz_g_ne : planarWirtingerDeriv f.symm w ≠ 0 := by
    intro h0
    have hJ : complexJacobian f.symm w =
        ‖planarWirtingerDeriv f.symm w‖ ^ 2 - ‖planarWirtingerDerivBar f.symm w‖ ^ 2 :=
      complexJacobian_apply f.symm w
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hJ
    nlinarith [sq_nonneg ‖planarWirtingerDerivBar f.symm w‖]
  have hdz_f_ne : planarWirtingerDeriv f z ≠ 0 := by
    intro h0
    have hJ : complexJacobian f z =
        ‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 :=
      complexJacobian_apply f z
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hJ
    nlinarith [hf_J z, sq_nonneg ‖planarWirtingerDerivBar f z‖]
  have hW_eq : mrWirtCLM
      (planarWirtingerDeriv f z * planarWirtingerDeriv f.symm w +
        planarWirtingerDerivBar f z * conj (planarWirtingerDerivBar f.symm w))
      (planarWirtingerDeriv f z * planarWirtingerDerivBar f.symm w +
        planarWirtingerDerivBar f z * conj (planarWirtingerDeriv f.symm w)) =
      mrWirtCLM 1 0 := by
    rw [← wirtingerCLM_comp, ← beurling_fderiv_wirt, ← beurling_fderiv_wirt, hcomp_id]
    ext v; simp [mr_wirtCLM_apply]
  have h2 := (wirtingerCLM_injective hW_eq).2
  rw [hbelt z] at h2
  have hfac : planarWirtingerDeriv f z *
      (planarWirtingerDerivBar f.symm w + μ z * conj (planarWirtingerDeriv f.symm w)) = 0 := by
    linear_combination h2
  have hsum0 : planarWirtingerDerivBar f.symm w + μ z * conj (planarWirtingerDeriv f.symm w) = 0 :=
    (mul_eq_zero.1 hfac).resolve_left hdz_f_ne
  refine ⟨hJ_pos, hdz_g_ne, ?_⟩
  linear_combination hsum0

/-! ### Part 2: `Lᵖ` norm bound for compactly supported bounded functions -/

/-- If `‖φ z‖ ≤ k` everywhere (`0 ≤ k`) and `support φ ⊆ closedBall 0 R` (`0 ≤ R`), then
`φ ∈ Lᵖ(ℂ)` with `(eLpNorm φ p volume).toReal ≤ k * (volume (closedBall 0 R) ^ (1 / p)).toReal`. -/
private theorem memLp_and_eLpNorm_le_of_support_closedBall {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ⊤) {k R : ℝ} (hk : 0 ≤ k) {φ : ℂ → ℂ}
    (hφm : AEStronglyMeasurable φ volume) (hφb : ∀ z, ‖φ z‖ ≤ k)
    (hφsupp : Function.support φ ⊆ closedBall 0 R) :
    MemLp φ p volume ∧
      (eLpNorm φ p volume).toReal ≤
        k * (volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal)).toReal := by
  let ind : ℂ → ℂ := (closedBall (0 : ℂ) R).indicator (fun _ ↦ (k : ℂ))
  have hle : ∀ z, ‖φ z‖ ≤ ‖ind z‖ := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · simp only [ind, indicator_of_mem hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
      exact hφb z
    · have h0 : φ z = 0 := by
        by_contra hne
        exact hz (hφsupp hne)
      simp [ind, indicator_of_notMem hz, h0]
  have hind_mem : MemLp ind p volume :=
    memLp_indicator_const p (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet (k : ℂ)
      (Or.inr (measure_closedBall_lt_top (x := (0 : ℂ)) (r := R)).ne)
  have hφ_mem : MemLp φ p volume := hind_mem.mono hφm (Eventually.of_forall hle)
  have heLp : eLpNorm φ p volume ≤ eLpNorm ind p volume :=
    eLpNorm_mono_ae hφm (Eventually.of_forall hle)
  have hind_eq : eLpNorm ind p volume =
      ‖(k : ℂ)‖ₑ * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal) :=
    eLpNorm_indicator_const (measurableSet_closedBall (x := (0 : ℂ))).nullMeasurableSet hp0 hptop
  refine ⟨hφ_mem, ?_⟩
  calc (eLpNorm φ p volume).toReal
      ≤ (eLpNorm ind p volume).toReal := ENNReal.toReal_mono hind_mem.eLpNorm_lt_top.ne heLp
    _ = (‖(k : ℂ)‖ₑ * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal)).toReal := by rw [hind_eq]
    _ = ‖(k : ℂ)‖ * (volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal)).toReal := by
        rw [ENNReal.toReal_mul, toReal_eNorm]
    _ = k * (volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal)).toReal := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]

/-! ### Part 3: Uniform bounds for inverses of smooth compactly supported Beltrami solutions -/

/-- **Uniform displacement, `W^{1,p}`-gradient, and Hölder bounds for inverses of smooth
compactly supported Beltrami diffeomorphisms**: given `p > 2`, `0 ≤ k < 1` with
`k * ‖B‖_{Lᵖ} < 1`, and a support radius `R`, there exist constants `M_disp`, `M_grad`, `C_hol`
depending ONLY on `(p, k, R)` such that for ANY smooth compactly supported Beltrami
diffeomorphism `f : ℂ ≃ₜ ℂ` with coefficient `‖μ‖ ≤ k` supported in `closedBall 0 R`, its
inverse `g := f.symm` is `C¹` and satisfies:
- `‖g w - w‖ ≤ M_disp` for all `w ∈ ℂ`,
- `MemLp (fun w ↦ fderiv ℝ g w - id) p volume` with `Lᵖ`-norm at most `M_grad`,
- `dist (g x - x) (g y - y) ≤ C_hol * dist x y ^ (1 - 2 / p)` for all `x, y ∈ ℂ`. -/
theorem exists_smoothCompactBeltrami_inverse_uniform_bounds
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : (2 : ℝ≥0) < p)
    {k R : ℝ} (hk : 0 ≤ k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ M_disp M_grad C_hol : ℝ, 0 ≤ M_disp ∧ 0 ≤ M_grad ∧ 0 ≤ C_hol ∧
      ∀ {μ h : ℂ → ℂ} {hLp : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)} {f : ℂ ≃ₜ ℂ},
        ContDiff ℝ 1 μ → (∀ z, ‖μ z‖ ≤ k) → Function.support μ ⊆ closedBall 0 R →
        Continuous h → Function.support h ⊆ closedBall 0 R → (hLp : ℂ → ℂ) =ᵐ[volume] h →
        (hLp : ℂ → ℂ) =ᵐ[volume] (fun z ↦ μ z * (1 + TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top hLp z)) →
        (∀ z, f z = z + TauCeti.cauchyTransform h z) →
        ContDiff ℝ 1 f →
        (∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z) →
        (∀ z, 0 < complexJacobian f z) →
        Tendsto (fun z ↦ f z - z) (cobounded ℂ) (𝓝 0) →
        ContDiff ℝ 1 f.symm ∧
        (∀ w : ℂ, ‖f.symm w - w‖ ≤ M_disp) ∧
        MemLp (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ) (p : ℝ≥0∞) volume ∧
        (eLpNorm (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ)
          (p : ℝ≥0∞) volume).toReal ≤ M_grad ∧
        (∀ x y : ℂ, dist (f.symm x - x) (f.symm y - y) ≤
          C_hol * dist x y ^ (1 - 2 / (p : ℝ))) := by
  have hp2' : (2 : ℝ≥0∞) < (p : ℝ≥0∞) := by exact_mod_cast hp2
  have hp1' : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := lt_trans (by norm_num) hp2'
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans hp1').ne'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set Bp := TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞) hp1' hptop
  set R₀ : ℝ := max R 0
  have hR_le : R ≤ R₀ := le_max_left R 0
  have hden_pos : 0 < 1 - k * ‖Bp‖ := sub_pos.2 hcontr
  -- Uniform `Lᵖ` bound on the forward source `h` and displacement bound on `f` and `f.symm`.
  obtain ⟨C_T, hC_T_nn, hC_T⟩ := exists_norm_cauchyTransform_le_global hp2' hptop R₀
  set M_h : ℝ := (1 - k * ‖Bp‖)⁻¹ * (k * (volume (closedBall (0 : ℂ) R₀) ^ (1 / (p : ℝ))).toReal)
  have hM_h_nn : 0 ≤ M_h := by
    have : 0 ≤ (1 - k * ‖Bp‖)⁻¹ := inv_nonneg.2 hden_pos.le
    exact mul_nonneg this (mul_nonneg hk ENNReal.toReal_nonneg)
  set M_disp : ℝ := C_T * M_h
  have hM_disp_nn : 0 ≤ M_disp := mul_nonneg hC_T_nn hM_h_nn
  set R_inv : ℝ := R₀ + M_disp
  set M_hg : ℝ :=
    (1 - k * ‖Bp‖)⁻¹ * (k * (volume (closedBall (0 : ℂ) R_inv) ^ (1 / (p : ℝ))).toReal)
  have hM_hg_nn : 0 ≤ M_hg := by
    have : 0 ≤ (1 - k * ‖Bp‖)⁻¹ := inv_nonneg.2 hden_pos.le
    exact mul_nonneg this (mul_nonneg hk ENNReal.toReal_nonneg)
  set M_grad : ℝ := (‖Bp‖ + 1) * M_hg
  have hM_grad_nn : 0 ≤ M_grad := mul_nonneg (by positivity) hM_hg_nn
  obtain ⟨C_mor, hC_mor_pos, hMor⟩ :=
    TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le (F := ℂ) hp2'
  set C_hol : ℝ := C_mor * M_grad
  have hC_hol_nn : 0 ≤ C_hol := mul_nonneg hC_mor_pos.le hM_grad_nn
  refine ⟨M_disp, M_grad, C_hol, hM_disp_nn, hM_grad_nn, hC_hol_nn,
    fun {μ h hLp f} hμ_cd hμ_b hμ_supp hh_cont hh_supp hh_ae hh_eq hf_eq hf_cd hf_belt hf_J
      hf_asymp ↦ ?_⟩
  -- Step 1: Forward displacement bound `‖f z - z‖ ≤ M_disp` and inverse displacement bound.
  have hμ_supp₀ : Function.support μ ⊆ closedBall 0 R₀ :=
    hμ_supp.trans (closedBall_subset_closedBall hR_le)
  have hh_supp₀ : Function.support h ⊆ closedBall 0 R₀ :=
    hh_supp.trans (closedBall_subset_closedBall hR_le)
  have ⟨hμ_memLp, hμ_norm_le⟩ := memLp_and_eLpNorm_le_of_support_closedBall hp0 hptop hk
    hμ_cd.continuous.aestronglyMeasurable hμ_b hμ_supp₀
  have hhLp_norm : ‖hLp‖ ≤ M_h := by
    have h0_eq : ((0 : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
        fun z ↦ (0 : ℂ) * (1 + Bp 0 z) := by
      filter_upwards [Lp.coeFn_zero ℂ (p : ℝ≥0∞) (volume : Measure ℂ)] with z _
      simp
    have hrhs_ae : (fun z ↦ (μ z - 0) * (1 + Bp 0 z)) =ᵐ[volume] μ := by
      have hB0 : Bp 0 = 0 := map_zero Bp
      filter_upwards [Lp.coeFn_zero ℂ (p : ℝ≥0∞) (volume : Measure ℂ)] with z _
      rw [hB0]
      simp
    have hrhs_mem : MemLp (fun z ↦ (μ z - 0) * (1 + Bp 0 z)) (p : ℝ≥0∞) volume :=
      hμ_memLp.ae_eq hrhs_ae.symm
    have hstab := norm_sub_le_of_beltrami_source hp1' hptop hk
      hμ_cd.continuous.aestronglyMeasurable (Eventually.of_forall hμ_b) hcontr
      hh_eq h0_eq hrhs_mem
    rw [sub_zero, eLpNorm_congr_ae hrhs_ae] at hstab
    calc ‖hLp‖ ≤ (1 - k * ‖Bp‖)⁻¹ * (eLpNorm μ (p : ℝ≥0∞) volume).toReal := hstab
      _ ≤ (1 - k * ‖Bp‖)⁻¹ *
            (k * (volume (closedBall (0 : ℂ) R₀) ^ (1 / (p : ℝ))).toReal) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hden_pos.le)
          simpa using hμ_norm_le
  have hh_memLp : MemLp h (p : ℝ≥0∞) volume := (Lp.memLp hLp).ae_eq hh_ae
  have hh_eLp_le : (eLpNorm h (p : ℝ≥0∞) volume).toReal ≤ M_h := by
    have heq : (eLpNorm h (p : ℝ≥0∞) volume).toReal = ‖hLp‖ := by
      rw [← eLpNorm_congr_ae hh_ae, ← Lp.norm_def]
    rwa [heq]
  have hf_disp : ∀ z : ℂ, ‖f z - z‖ ≤ M_disp := fun z ↦ by
    have hfz : f z - z = TauCeti.cauchyTransform h z := by
      rw [hf_eq z]; ring
    rw [hfz]
    calc ‖TauCeti.cauchyTransform h z‖
        ≤ C_T * (eLpNorm h (p : ℝ≥0∞) volume).toReal := hC_T hh_memLp hh_supp₀ z
      _ ≤ C_T * M_h := mul_le_mul_of_nonneg_left hh_eLp_le hC_T_nn
  have hg_disp : ∀ w : ℂ, ‖f.symm w - w‖ ≤ M_disp := fun w ↦ by
    have heq : f.symm w - w = -(f (f.symm w) - f.symm w) := by
      rw [f.apply_symm_apply]; ring
    rw [heq, norm_neg]
    exact hf_disp (f.symm w)
  have hg_asymp : Tendsto (fun w : ℂ ↦ f.symm w - w) (cobounded ℂ) (𝓝 0) := by
    have hg_cob : Tendsto f.symm (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' _ (Eventually.of_forall fun w ↦ ?_)
        ((tendsto_norm_cobounded_atTop (E := ℂ)).atTop_add
          (tendsto_const_nhds (x := -M_disp)))
      have htri := norm_sub_norm_le w (w - f.symm w)
      rw [sub_sub_cancel, norm_sub_rev] at htri
      linarith [hg_disp w]
    have hneg : Tendsto (fun w : ℂ ↦ -(f (f.symm w) - f.symm w)) (cobounded ℂ) (𝓝 0) := by
      simpa using (hf_asymp.comp hg_cob).neg
    refine hneg.congr fun w ↦ ?_
    rw [f.apply_symm_apply]; ring
  -- Step 2: Global `C¹` regularity and inverse Beltrami equation for `g := f.symm`.
  have hg_cd : ContDiff ℝ 1 f.symm := contDiff_symm_of_homeomorph_jacobian_pos hf_cd hf_J
  have hinv_id := inverse_beltrami_identities hf_cd hf_J hf_belt
  set hg : ℂ → ℂ := planarWirtingerDerivBar f.symm
  have hfd_g_cont : Continuous (fderiv ℝ f.symm) := hg_cd.continuous_fderiv one_ne_zero
  have hdz_g_cont : Continuous (planarWirtingerDeriv f.symm) := by
    have heq : planarWirtingerDeriv f.symm = fun w ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ f.symm w 1 - Complex.I * fderiv ℝ f.symm w Complex.I) :=
      funext fun w ↦ planarWirtingerDeriv_eq_fderiv f.symm w
    rw [heq]
    exact continuous_const.mul ((hfd_g_cont.clm_apply continuous_const).sub
      (continuous_const.mul (hfd_g_cont.clm_apply continuous_const)))
  have hhg_cont : Continuous hg := by
    have heq : hg = fun w ↦ (2 : ℂ)⁻¹ *
        (fderiv ℝ f.symm w 1 + Complex.I * fderiv ℝ f.symm w Complex.I) :=
      funext fun w ↦ planarWirtingerDerivBar_eq_fderiv f.symm w
    rw [heq]
    exact continuous_const.mul ((hfd_g_cont.clm_apply continuous_const).add
      (continuous_const.mul (hfd_g_cont.clm_apply continuous_const)))
  -- Inverse Beltrami coefficient `ν` supported in `closedBall 0 R_inv` with `‖ν w‖ ≤ k`.
  set ν : ℂ → ℂ := fun w ↦
    -μ (f.symm w) * (conj (planarWirtingerDeriv f.symm w) / planarWirtingerDeriv f.symm w)
  have hν_cont : Continuous ν :=
    ((hμ_cd.continuous.comp f.symm.continuous).neg).mul
      ((Complex.continuous_conj.comp hdz_g_cont).div hdz_g_cont fun w ↦ (hinv_id w).2.1)
  have hν_b : ∀ w : ℂ, ‖ν w‖ ≤ k := fun w ↦ by
    have hdz_ne : planarWirtingerDeriv f.symm w ≠ 0 := (hinv_id w).2.1
    simp only [ν, norm_mul, norm_neg, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.2 hdz_ne), mul_one]
    exact hμ_b (f.symm w)
  have hμ_inv_zero : ∀ w : ℂ, w ∉ closedBall 0 R_inv → μ (f.symm w) = 0 := by
    intro w hw
    by_contra hne
    have hgw_mem : f.symm w ∈ closedBall (0 : ℂ) R₀ := hμ_supp₀ hne
    rw [mem_closedBall, dist_zero_right] at hgw_mem
    have hw_mem : w ∈ closedBall (0 : ℂ) R_inv := by
      rw [mem_closedBall, dist_zero_right]
      have htri : ‖w‖ ≤ ‖f (f.symm w) - f.symm w‖ + ‖f.symm w‖ := by
        simpa [f.apply_symm_apply, sub_add_cancel] using
          norm_add_le (f (f.symm w) - f.symm w) (f.symm w)
      linarith [hf_disp (f.symm w)]
    exact hw hw_mem
  have hν_supp : Function.support ν ⊆ closedBall 0 R_inv := fun w hw ↦ by
    by_contra hnot
    simp only [Function.mem_support, ν, hμ_inv_zero w hnot, neg_zero, zero_mul] at hw
    exact hw rfl
  have hhg_supp : Function.support hg ⊆ closedBall 0 R_inv := fun w hw ↦ by
    by_contra hnot
    have h0 : hg w = 0 := by
      have hid := (hinv_id w).2.2
      rw [hμ_inv_zero w hnot, neg_zero, zero_mul] at hid
      exact hid
    exact hw h0
  have hhg_eq_ν : ∀ w : ℂ, hg w = ν w * planarWirtingerDeriv f.symm w := fun w ↦ by
    have hdz_ne : planarWirtingerDeriv f.symm w ≠ 0 := (hinv_id w).2.1
    have hid : hg w = -μ (f.symm w) * conj (planarWirtingerDeriv f.symm w) := (hinv_id w).2.2
    rw [hid]
    simp only [ν]
    field_simp [hdz_ne]
  -- Step 3: Cauchy representation `f.symm w - w = T(hg) w` via Weyl's lemma + Liouville.
  have hhg_csupp : HasCompactSupport hg :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R_inv) hhg_supp
  have hhg_int : Integrable hg volume := hhg_cont.integrable_of_hasCompactSupport hhg_csupp
  have hhg_memLp : MemLp hg (p : ℝ≥0∞) volume := by
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : ℂ) R_inv).exists_bound_of_continuousOn hhg_cont.continuousOn
    refine (memLp_and_eLpNorm_le_of_support_closedBall hp0 hptop (le_max_right B 0)
      hhg_cont.aestronglyMeasurable (fun w ↦ ?_) hhg_supp).1
    by_cases hw : w ∈ closedBall (0 : ℂ) R_inv
    · exact (hB w hw).trans (le_max_left B 0)
    · have h0 : hg w = 0 := by by_contra hne; exact hw (hhg_supp hne)
      rw [h0, norm_zero]
      exact le_max_right B 0
  have hThg_cont : Continuous (TauCeti.cauchyTransform hg) :=
    (cauchyTransform_hasWeakFDerivOn_and_continuous hp2' hptop hhg_memLp hhg_supp).1
  have hg_cauchy : ∀ w : ℂ, f.symm w - w = TauCeti.cauchyTransform hg w := by
    let v : ℂ → ℂ := fun w ↦ (f.symm w - w) - TauCeti.cauchyTransform hg w
    have hweak1 : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (fun w ↦ f.symm w - w) hg := by
      have hcd_sub : ContDiffOn ℝ 1 (fun w ↦ f.symm w - w) (⊤ : Opens ℂ) :=
        (hg_cd.sub contDiff_id).contDiffOn
      have h0 := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) hcd_sub
      refine h0.congr_ae_deriv (Eventually.of_forall fun w ↦ ?_)
      have hfd_sub : fderiv ℝ (fun x ↦ f.symm x - x) w =
          fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ :=
        ((hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
      change TauCeti.conjWirtingerDeriv (fun x ↦ f.symm x - x) w 1 =
        planarWirtingerDerivBar f.symm w
      rw [TauCeti.conjWirtingerDeriv_apply, planarWirtingerDerivBar_eq_fderiv, hfd_sub]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one]
      ring_nf
      simp [Complex.I_sq]
      ring
    have hweak2 : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (TauCeti.cauchyTransform hg) hg :=
      TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform hhg_int ⊤
    have hweak_v : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ v 0 := by
      have hsub := hweak1.sub hweak2
      rwa [sub_self] at hsub
    have hv_cont : Continuous v := (f.symm.continuous.sub continuous_id).sub hThg_cont
    have hv_diff : Differentiable ℂ v := by
      rw [← differentiableOn_univ]
      exact hweak_v.differentiableOn hv_cont.continuousOn
    have hv_tend : Tendsto v (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      simpa using hg_asymp.sub (hhg_csupp.tendsto_cauchyTransform_cobounded hhg_int)
    intro w
    exact sub_eq_zero.1 (hv_diff.apply_eq_of_tendsto_cocompact w hv_tend)
  -- Step 4: Beurling equation for `hg`, uniform `Lᵖ` bound on `fderiv ℝ f.symm - id`, and Morrey.
  set hgLp : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ) := hhg_memLp.toLp hg
  have hae_fd : ∀ᵐ w ∂volume,
      HasFDerivAt (fun x ↦ f.symm x - x) (mrWirtCLM (Bp hgLp w) (hg w)) w := by
    have hT_fd := cauchyTransform_ae_hasFDerivAt hp2' hptop hhg_memLp hhg_supp
    have heq_fun : (fun x : ℂ ↦ f.symm x - x) = TauCeti.cauchyTransform hg := funext hg_cauchy
    rwa [heq_fun]
  have hfd_sub_ae : (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ) =ᵐ[volume]
      fun w ↦ mrWirtCLM (Bp hgLp w) (hg w) := by
    filter_upwards [hae_fd] with w hw
    have hfd_sub : fderiv ℝ (fun x ↦ f.symm x - x) w =
        fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ :=
      ((hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
    rw [← hfd_sub, hw.fderiv]
  have hdz_g_ae : planarWirtingerDeriv f.symm =ᵐ[volume] fun w ↦ 1 + Bp hgLp w := by
    filter_upwards [hae_fd] with w hw
    have hfd_g : HasFDerivAt f.symm (mrWirtCLM (1 + Bp hgLp w) (hg w)) w := by
      have h1 := hw.add (hasFDerivAt_id w)
      have heq_L : mrWirtCLM (Bp hgLp w) (hg w) + ContinuousLinearMap.id ℝ ℂ =
          mrWirtCLM (1 + Bp hgLp w) (hg w) := by
        ext v; simp [mr_wirtCLM_apply]; ring
      rw [heq_L] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)
    exact (beurling_wirtingerDeriv_of_hasFDerivAt hfd_g).1
  have hhgLp_eq : (hgLp : ℂ → ℂ) =ᵐ[volume] fun w ↦ ν w * (1 + Bp hgLp w) := by
    filter_upwards [hhg_memLp.coeFn_toLp, hdz_g_ae] with w h1 h2
    rw [h1, hhg_eq_ν w, h2]
  have ⟨hν_memLp, hν_norm_le⟩ := memLp_and_eLpNorm_le_of_support_closedBall hp0 hptop hk
    hν_cont.aestronglyMeasurable hν_b hν_supp
  have hhgLp_norm : ‖hgLp‖ ≤ M_hg := by
    have h0_eq : ((0 : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) : ℂ → ℂ) =ᵐ[volume]
        fun w ↦ (0 : ℂ) * (1 + Bp 0 w) := by
      filter_upwards [Lp.coeFn_zero ℂ (p : ℝ≥0∞) (volume : Measure ℂ)] with w _
      simp
    have hrhs_ae : (fun w ↦ (ν w - 0) * (1 + Bp 0 w)) =ᵐ[volume] ν := by
      have hB0 : Bp 0 = 0 := map_zero Bp
      filter_upwards [Lp.coeFn_zero ℂ (p : ℝ≥0∞) (volume : Measure ℂ)] with w _
      rw [hB0]
      simp
    have hrhs_mem : MemLp (fun w ↦ (ν w - 0) * (1 + Bp 0 w)) (p : ℝ≥0∞) volume :=
      hν_memLp.ae_eq hrhs_ae.symm
    have hstab := norm_sub_le_of_beltrami_source hp1' hptop hk
      hν_cont.aestronglyMeasurable (Eventually.of_forall hν_b) hcontr
      hhgLp_eq h0_eq hrhs_mem
    rw [sub_zero, eLpNorm_congr_ae hrhs_ae] at hstab
    calc ‖hgLp‖ ≤ (1 - k * ‖Bp‖)⁻¹ * (eLpNorm ν (p : ℝ≥0∞) volume).toReal := hstab
      _ ≤ (1 - k * ‖Bp‖)⁻¹ *
            (k * (volume (closedBall (0 : ℂ) R_inv) ^ (1 / (p : ℝ))).toReal) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hden_pos.le)
          simpa using hν_norm_le
  -- Bound `fderiv ℝ f.symm - id` in `Lᵖ(ℂ)`.
  have hD_cont : Continuous (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ) :=
    hfd_g_cont.sub continuous_const
  have hBp_memLp : MemLp (Bp hgLp : ℂ → ℂ) (p : ℝ≥0∞) volume := Lp.memLp (Bp hgLp)
  have hD_le_ae : ∀ᵐ w ∂volume,
      ‖fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖Bp hgLp w‖ + ‖hg w‖ := by
    filter_upwards [hfd_sub_ae] with w hw
    rw [hw]
    exact mr_norm_wirtCLM_le _ _
  have hD_memLp : MemLp (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ)
      (p : ℝ≥0∞) volume := by
    refine (hBp_memLp.norm.add hhg_memLp.norm).mono hD_cont.aestronglyMeasurable ?_
    filter_upwards [hD_le_ae] with w hw
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hw
  have hD_norm_le :
      (eLpNorm (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ)
        (p : ℝ≥0∞) volume).toReal ≤ M_grad := by
    have h1 : eLpNorm (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ)
          (p : ℝ≥0∞) volume ≤
        eLpNorm ((fun w ↦ ‖Bp hgLp w‖) + (fun w ↦ ‖hg w‖)) (p : ℝ≥0∞) volume := by
      refine eLpNorm_mono_ae hD_cont.aestronglyMeasurable ?_
      filter_upwards [hD_le_ae] with w hw
      rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hw
    have h2 : eLpNorm ((fun w ↦ ‖Bp hgLp w‖) + (fun w ↦ ‖hg w‖)) (p : ℝ≥0∞) volume ≤
        eLpNorm (fun w ↦ ‖Bp hgLp w‖) (p : ℝ≥0∞) volume +
          eLpNorm (fun w ↦ ‖hg w‖) (p : ℝ≥0∞) volume :=
      eLpNorm_add_le hp1'.le
    rw [eLpNorm_norm (Bp hgLp : ℂ → ℂ) hBp_memLp.aestronglyMeasurable,
      eLpNorm_norm hg hhg_memLp.aestronglyMeasurable] at h2
    have hsum_ne : eLpNorm (Bp hgLp : ℂ → ℂ) (p : ℝ≥0∞) volume +
        eLpNorm hg (p : ℝ≥0∞) volume ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hBp_memLp.eLpNorm_lt_top.ne, hhg_memLp.eLpNorm_lt_top.ne⟩
    have hhg_toReal : (eLpNorm hg (p : ℝ≥0∞) volume).toReal = ‖hgLp‖ := by
      rw [← Lp.norm_toLp hg hhg_memLp]
    have hBp_toReal : (eLpNorm (Bp hgLp : ℂ → ℂ) (p : ℝ≥0∞) volume).toReal = ‖Bp hgLp‖ :=
      (Lp.norm_def (Bp hgLp)).symm
    calc (eLpNorm (fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ)
            (p : ℝ≥0∞) volume).toReal
        ≤ (eLpNorm (Bp hgLp : ℂ → ℂ) (p : ℝ≥0∞) volume +
            eLpNorm hg (p : ℝ≥0∞) volume).toReal :=
          ENNReal.toReal_mono hsum_ne (h1.trans h2)
      _ = ‖Bp hgLp‖ + ‖hgLp‖ := by
          rw [ENNReal.toReal_add hBp_memLp.eLpNorm_lt_top.ne hhg_memLp.eLpNorm_lt_top.ne,
            hBp_toReal, hhg_toReal]
      _ ≤ ‖Bp‖ * ‖hgLp‖ + ‖hgLp‖ := by linarith [Bp.le_opNorm hgLp]
      _ = (‖Bp‖ + 1) * ‖hgLp‖ := by ring
      _ ≤ (‖Bp‖ + 1) * M_hg := mul_le_mul_of_nonneg_left hhgLp_norm (by positivity)
  -- Step 5: Morrey Hölder estimate on `u(w) := f.symm w - w`.
  have hhol : ∀ x y : ℂ, dist (f.symm x - x) (f.symm y - y) ≤
      C_hol * dist x y ^ (1 - 2 / (p : ℝ)) := by
    let u : ℂ → ℂ := fun w ↦ f.symm w - w
    let D : ℂ → ℂ →L[ℝ] ℂ := fun w ↦ fderiv ℝ f.symm w - ContinuousLinearMap.id ℝ ℂ
    have hu_cont : Continuous u := f.symm.continuous.sub continuous_id
    have hu_fd : ∀ w : ℂ, fderiv ℝ u w = D w := fun w ↦
      ((hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub (hasFDerivAt_id w)).fderiv
    have hweak_u : TauCeti.HasWeakFDerivOn volume ⊤ u D := by
      have h0 := TauCeti.hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := ⊤) (u := u)
        (by
          have : fderiv ℝ u = D := funext hu_fd
          rw [this]
          exact hD_cont.continuousOn.locallyIntegrableOn MeasurableSet.univ)
        (fun w _ ↦ ((hg_cd.differentiable one_ne_zero w).hasFDerivAt.sub
          (hasFDerivAt_id w)).differentiableAt)
      rwa [show fderiv ℝ u = D from funext hu_fd] at h0
    have hu_W1p : TauCeti.MemWkpLoc (p : ℝ≥0∞) (⊤ : Opens ℂ) 1 u := by
      rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
      refine ⟨hu_cont.continuousOn.memLpLoc, D, hweak_u, ?_⟩
      rw [TauCeti.memWkpLoc_zero_iff]
      exact hD_cont.continuousOn.memLpLoc
    have hpr : TauCeti.MeasureTheory.preciseRepresentative volume u = u :=
      TauCeti.MeasureTheory.preciseRepresentative_eq_self_of_continuous
        hu_cont.locallyIntegrable hu_cont
    have hexp : (((1 : ℝ≥0∞) - 2 / (p : ℝ≥0∞)).toNNReal : ℝ) = 1 - 2 / (p : ℝ) := by
      have hdiv_le : (2 : ℝ≥0∞) / (p : ℝ≥0∞) ≤ 1 :=
        ENNReal.div_le_of_le_mul (by simpa using hp2'.le)
      rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.coe_toReal]
    intro x y
    have hm := hMor hu_W1p hweak_u (x := x) (y := y) (subset_univ _)
    rw [hpr, hexp] at hm
    have hball_le : (eLpNorm D (p : ℝ≥0∞) (volume.restrict (ball x (2 * dist x y)))).toReal ≤
        M_grad := by
      calc (eLpNorm D (p : ℝ≥0∞) (volume.restrict (ball x (2 * dist x y)))).toReal
          ≤ (eLpNorm D (p : ℝ≥0∞) volume).toReal :=
            ENNReal.toReal_mono hD_memLp.eLpNorm_lt_top.ne
              (eLpNorm_mono_measure D Measure.restrict_le_self)
        _ ≤ M_grad := hD_norm_le
    have hd_nn : 0 ≤ dist x y ^ (1 - 2 / (p : ℝ)) := Real.rpow_nonneg dist_nonneg _
    calc dist (u x) (u y)
        ≤ C_mor * (eLpNorm D (p : ℝ≥0∞) (volume.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (1 - 2 / (p : ℝ)) := hm
      _ ≤ C_mor * M_grad * dist x y ^ (1 - 2 / (p : ℝ)) := by
          gcongr
  exact ⟨hg_cd, hg_disp, hD_memLp, hD_norm_le, hhol⟩

end

end Complex
