module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovContraction
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import TauCeti.Analysis.Convex.Superlinear

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# One-Dimensional Fenchel Conjugate and Smooth Strictly Convex Flux Mollification

Develops the real-valued 1D Legendre–Fenchel conjugate bridge, spatial differentiability of the
Lax–Oleinik value function at unique-minimizer points, and smooth strictly convex superlinear
regularization of $C^1$ convex superlinear fluxes $F : \mathbb{R} \to \mathbb{R}$:

1. **1D Fenchel conjugate and Lax–Oleinik value differentiability** (`FenchelAndLaxOleinik`):
   defines `TauCeti.PDE.fenchelConj1D`, proves finiteness, attainment, Fenchel–Young inequality,
   convexity, continuity, superlinearity, strict convexity for differentiable superlinear fluxes
   (`TauCeti.PDE.strictConvexOn_fenchelConj1D`), coincidence with `TauCeti.PDE.scalarLegendre`
   for strictly convex $C^1$ superlinear fluxes, and spatial differentiability
   `TauCeti.PDE.hasDerivAt_laxOleinikValue_of_unique_argmin` /
   `TauCeti.PDE.deriv_laxOleinikValue_ae_eq`.
2. **Smooth strictly convex superlinear flux mollification** (`MollifiedFlux`):
   for any $C^1$ convex superlinear flux $F$ and unit mollifier $\eta$, defines
   `TauCeti.PDE.approxFlux F η ε p = intervalMollify η ε F p + ε * p ^ 2`, proves $C^\infty$
   regularity, strict convexity, uniform linear coercivity in $\varepsilon \in (0, 1]$, locally
   uniform convergence of `approxFlux F η ε`, `deriv (approxFlux F η ε)`, and
   `fenchelConj1D (approxFlux F η ε)`, symmetric unit mollifier existence, and coincidence of
   `laxOleinikCanonicalSol` with `laxOleinikSol (scalarLegendre f)` for superlinear fluxes.

## Main declarations

* `TauCeti.PDE.fenchelConj1D`: real-valued 1D Legendre–Fenchel conjugate via
  `TauCeti.fenchelConjugate (innerₗ ℝ)`.
* `TauCeti.PDE.strictConvexOn_fenchelConj1D`: strict convexity of `fenchelConj1D F` for every
  differentiable superlinear `F : ℝ → ℝ`.
* `TauCeti.PDE.fenchelConj1D_eq_scalarLegendre`: coincidence of `fenchelConj1D F` and
  `scalarLegendre F` for strictly convex $C^1$ superlinear fluxes.
* `TauCeti.PDE.hasDerivAt_laxOleinikValue_of_unique_argmin` and
  `TauCeti.PDE.deriv_laxOleinikValue_ae_eq`: differentiability of `laxOleinikValue` at unique
  minimizer points and a.e. equality `deriv (laxOleinikValue ...) =ᵐ[volume] laxOleinikSol ...`.
* `TauCeti.PDE.approxFlux`: smooth strictly convex superlinear flux regularization
  `intervalMollify η ε F p + ε * p ^ 2`, with `contDiff_top_approxFlux`,
  `strictConvexOn_approxFlux`, `exists_uniform_linear_le_approxFlux`,
  `tendstoUniformlyOn_approxFlux`, `tendstoUniformlyOn_deriv_approxFlux`,
  `tendstoUniformlyOn_fenchelConj1D_approxFlux`, `exists_even_unit_mollifier`, and
  `laxOleinikCanonicalSol_eq_laxOleinikSol_of_superlinear`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

/-! ### Section 1: 1D Fenchel Conjugate and Differentiability of `laxOleinikValue` -/

section FenchelAndLaxOleinik

/-- Real-valued one-dimensional Legendre–Fenchel conjugate of `F : ℝ → ℝ`, defined via
`TauCeti.fenchelConjugate` with respect to the standard real inner product pairing `innerₗ ℝ`. -/
def fenchelConj1D (F : ℝ → ℝ) (w : ℝ) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) w).toReal

/-- Definitional formula for `TauCeti.PDE.fenchelConj1D`. -/
theorem fenchelConj1D_def (F : ℝ → ℝ) :
    fenchelConj1D F = fun w ↦
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) w).toReal :=
  rfl

/-- Pointwise evaluation of `TauCeti.PDE.fenchelConj1D`. -/
@[simp, grind =]
theorem fenchelConj1D_apply (F : ℝ → ℝ) (w : ℝ) :
    fenchelConj1D F w =
      (TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) w).toReal :=
  rfl

private lemma innerₗ_real_eq_mul (p w : ℝ) : innerₗ ℝ p w = p * w := by
  rw [innerₗ_apply_apply, real_inner_comm]
  rfl

/-- For a continuous superlinear function `F : ℝ → ℝ`, the extended-real Fenchel conjugate
never takes the value `⊤`. -/
theorem fenchelConj1D_ne_top {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) w ≠ ⊤ := by
  have hsup' : Tendsto (fun p : ℝ ↦ F p / ‖p‖) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using hFsup
  obtain ⟨p, hp⟩ := TauCeti.exists_fenchelConjugate_eq_of_superlinear hFc hsup' w
  rw [hp]
  exact EReal.coe_ne_top _

/-- For any `F : ℝ → ℝ`, the extended-real Fenchel conjugate never takes the value `⊥`. -/
theorem fenchelConj1D_ne_bot (F : ℝ → ℝ) (w : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) w ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) (f := fun p ↦ (F p : EReal))
    (EReal.coe_ne_top (F 0)) w

/-- Variational attainment: for a continuous superlinear function `F : ℝ → ℝ`, `fenchelConj1D F w`
is attained as `p * w - F p` at some `p ∈ ℝ`. -/
theorem exists_fenchelConj1D_eq {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) (w : ℝ) :
    ∃ p : ℝ, fenchelConj1D F w = p * w - F p := by
  have hsup' : Tendsto (fun p : ℝ ↦ F p / ‖p‖) (cocompact ℝ) atTop := by
    simpa only [Real.norm_eq_abs] using hFsup
  obtain ⟨p, hp⟩ := TauCeti.exists_fenchelConjugate_eq_of_superlinear hFc hsup' w
  refine ⟨p, ?_⟩
  rw [fenchelConj1D_apply, hp, EReal.toReal_coe, real_inner_comm]
  rfl

/-- **Fenchel–Young inequality** for `fenchelConj1D`: `p * w ≤ F p + fenchelConj1D F w` for all
`p, w ∈ ℝ`. -/
theorem le_add_fenchelConj1D {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) (p w : ℝ) :
    p * w ≤ F p + fenchelConj1D F w := by
  have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ)
    (f := fun q ↦ (F q : EReal)) (EReal.coe_ne_top (F p)) (fenchelConj1D_ne_top hFc hFsup w)
  rwa [innerₗ_real_eq_mul, EReal.toReal_coe, ← fenchelConj1D_apply] at h

/-- **Fenchel–Young inequality** in difference form: `p * w - F p ≤ fenchelConj1D F w`. -/
theorem mul_sub_le_fenchelConj1D {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) (p w : ℝ) :
    p * w - F p ≤ fenchelConj1D F w :=
  sub_le_iff_le_add'.mpr (le_add_fenchelConj1D hFc hFsup p w)

/-- Convexity of `fenchelConj1D F` on `ℝ` for continuous superlinear `F`. -/
theorem convexOn_fenchelConj1D {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    ConvexOn ℝ univ (fenchelConj1D F) := by
  have hconv := @TauCeti.convexOn_toReal ℝ _ _
    (TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)))
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)))
    (fenchelConj1D_ne_bot F)
  have hdom : {w : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (F p : EReal)) w ≠ ⊤} =
      univ := eq_univ_iff_forall.mpr (fenchelConj1D_ne_top hFc hFsup)
  rwa [hdom] at hconv

/-- **Strict convexity of `fenchelConj1D F`** for every differentiable superlinear `F : ℝ → ℝ`
(even when `F` itself has flat segments where `deriv F` is constant). -/
theorem strictConvexOn_fenchelConj1D {F : ℝ → ℝ} (hFd : Differentiable ℝ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    StrictConvexOn ℝ univ (fenchelConj1D F) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ hne a b ha hb hab ↦ ?_⟩
  set w : ℝ := a * w₁ + b * w₂
  obtain ⟨p, hp⟩ := exists_fenchelConj1D_eq hFd.continuous hFsup w
  have h₁ : p * w₁ - F p ≤ fenchelConj1D F w₁ :=
    mul_sub_le_fenchelConj1D hFd.continuous hFsup p w₁
  have h₂ : p * w₂ - F p ≤ fenchelConj1D F w₂ :=
    mul_sub_le_fenchelConj1D hFd.continuous hFsup p w₂
  have hnot : ¬ (p * w₁ - F p = fenchelConj1D F w₁ ∧ p * w₂ - F p = fenchelConj1D F w₂) := by
    rintro ⟨heq₁, heq₂⟩
    have hmax₁ : IsMaxOn (fun q : ℝ ↦ q * w₁ - F q) univ p := fun q _ ↦
      (mul_sub_le_fenchelConj1D hFd.continuous hFsup q w₁).trans_eq heq₁.symm
    have hmax₂ : IsMaxOn (fun q : ℝ ↦ q * w₂ - F q) univ p := fun q _ ↦
      (mul_sub_le_fenchelConj1D hFd.continuous hFsup q w₂).trans_eq heq₂.symm
    have hd₁ : HasDerivAt (fun q : ℝ ↦ q * w₁ - F q) (1 * w₁ - deriv F p) p :=
      ((hasDerivAt_id p).mul_const w₁).sub (hFd p).hasDerivAt
    have hd₂ : HasDerivAt (fun q : ℝ ↦ q * w₂ - F q) (1 * w₂ - deriv F p) p :=
      ((hasDerivAt_id p).mul_const w₂).sub (hFd p).hasDerivAt
    have hz₁ : 1 * w₁ - deriv F p = 0 :=
      hd₁.deriv ▸ (hmax₁.isLocalMax univ_mem).deriv_eq_zero
    have hz₂ : 1 * w₂ - deriv F p = 0 :=
      hd₂.deriv ▸ (hmax₂.isLocalMax univ_mem).deriv_eq_zero
    exact hne (by linarith)
  have hlt : a * (p * w₁ - F p) + b * (p * w₂ - F p) <
      a * fenchelConj1D F w₁ + b * fenchelConj1D F w₂ := by
    rcases lt_or_eq_of_le h₁ with h1lt | h1eq
    · nlinarith
    · have h2lt : p * w₂ - F p < fenchelConj1D F w₂ :=
        lt_of_le_of_ne h₂ fun h2eq ↦ hnot ⟨h1eq, h2eq⟩
      nlinarith
  have hid : fenchelConj1D F w = a * (p * w₁ - F p) + b * (p * w₂ - F p) := by
    rw [hp]
    calc p * (a * w₁ + b * w₂) - F p
        = p * (a * w₁ + b * w₂) - (a + b) * F p := by rw [hab, one_mul]
      _ = a * (p * w₁ - F p) + b * (p * w₂ - F p) := by ring
  simp only [smul_eq_mul]
  linarith

/-- Continuity of `fenchelConj1D F` on `ℝ` for continuous superlinear `F`. -/
theorem continuous_fenchelConj1D {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    Continuous (fenchelConj1D F) :=
  continuousOn_univ.mp ((convexOn_fenchelConj1D hFc hFsup).continuousOn isOpen_univ)

/-- Linear coercivity lower bound for `fenchelConj1D F`: for every `A ∈ ℝ`, there exists `C ∈ ℝ`
such that `A * |w| - C ≤ fenchelConj1D F w` for all `w ∈ ℝ`. -/
theorem exists_linear_le_fenchelConj1D {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) (A : ℝ) :
    ∃ C : ℝ, ∀ w : ℝ, A * |w| - C ≤ fenchelConj1D F w := by
  refine ⟨max (F A) (F (-A)), fun w ↦ ?_⟩
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    have h := mul_sub_le_fenchelConj1D hFc hFsup A w
    linarith [le_max_left (F A) (F (-A))]
  · rw [abs_of_nonpos hw]
    have h := mul_sub_le_fenchelConj1D hFc hFsup (-A) w
    linarith [le_max_right (F A) (F (-A))]

/-- Superlinearity of `fenchelConj1D F`: `fenchelConj1D F w / |w| → +∞` along `cocompact ℝ`. -/
theorem tendsto_fenchelConj1D_div_abs_atTop {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    Tendsto (fun w ↦ fenchelConj1D F w / |w|) (cocompact ℝ) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨C, hC⟩ := exists_linear_le_fenchelConj1D hFc hFsup (max M 0 + 1)
  have hnorm : Tendsto (fun w : ℝ ↦ |w|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop : Tendsto (norm : ℝ → ℝ) (cocompact ℝ) atTop)
  filter_upwards [hnorm.eventually_ge_atTop 1, hnorm.eventually_ge_atTop C] with w hw1 hwC
  have hw_pos : 0 < |w| := zero_lt_one.trans_le hw1
  have h1 : (max M 0 + 1) * |w| - C ≤ fenchelConj1D F w := hC w
  have h2 : M * |w| ≤ (max M 0 + 1) * |w| - C := by
    have hM : M ≤ max M 0 := le_max_left M 0
    nlinarith
  exact (le_div_iff₀ hw_pos).mpr (h2.trans h1)

private lemma add_deriv_mul_sub_le_of_convexOn {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfc : ConvexOn ℝ univ f) (a b : ℝ) :
    f a + deriv f a * (b - a) ≤ f b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have h := hfc.deriv_le_slope (mem_univ a) (mem_univ b) hab (hf a)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at h
    linarith
  · simp
  · have h := hfc.slope_le_deriv (mem_univ b) (mem_univ a) hba (hf a)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba)] at h
    linarith

/-- For a $C^1$ convex superlinear flux `F`, `deriv F p → +∞` as `p → +∞`. -/
theorem tendsto_deriv_atTop_of_div_abs {F : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    Tendsto (deriv F) atTop atTop := by
  have hF_atTop : Tendsto (fun p ↦ F p / |p|) atTop atTop :=
    hFsup.mono_left atTop_le_cocompact
  have h0_atTop : Tendsto (fun p : ℝ ↦ -(F 0 / p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := F 0)).div_atTop tendsto_id |>.neg
  have hlim : Tendsto (fun p : ℝ ↦ F p / |p| + -(F 0 / p)) atTop atTop :=
    Filter.Tendsto.atTop_add hF_atTop h0_atTop
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p (hp : 0 < p)
  have ht := add_deriv_mul_sub_le_of_convexOn (hF1.differentiable one_ne_zero) hFconv p 0
  rw [abs_of_pos hp]
  have hdiv : F p / p + -(F 0 / p) = (F p - F 0) / p := by ring
  rw [hdiv, div_le_iff₀ hp]
  linarith

/-- For a $C^1$ convex superlinear flux `F`, `deriv F p → -∞` as `p → -∞`. -/
theorem tendsto_deriv_atBot_of_div_abs {F : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    Tendsto (deriv F) atBot atBot := by
  have hF_atBot : Tendsto (fun p ↦ -(F p / |p|)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (hFsup.mono_left atBot_le_cocompact)
  have h0_atBot : Tendsto (fun p : ℝ ↦ F 0 / (-p)) atBot (𝓝 0) :=
    (tendsto_const_nhds (x := F 0)).div_atTop (tendsto_neg_atBot_atTop.comp tendsto_id)
  have hlim : Tendsto (fun p : ℝ ↦ -(F p / |p|) + F 0 / (-p)) atBot atBot :=
    Filter.Tendsto.atBot_add hF_atBot h0_atBot
  refine tendsto_atBot_mono' atBot ?_ hlim
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with p (hp : p < 0)
  have ht := add_deriv_mul_sub_le_of_convexOn (hF1.differentiable one_ne_zero) hFconv p 0
  have hnp : 0 < -p := neg_pos.mpr hp
  rw [abs_of_neg hp]
  have hdiv : -(F p / -p) + F 0 / -p = (F 0 - F p) / -p := by ring
  rw [hdiv, le_div_iff₀ hnp]
  linarith

/-- Coincidence `fenchelConj1D F = scalarLegendre F` for any strictly convex $C^1$ (and hence
$C^2$) superlinear flux `F : ℝ → ℝ`. -/
theorem fenchelConj1D_eq_scalarLegendre {F : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hFsc : StrictConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) :
    fenchelConj1D F = scalarLegendre F := by
  have hTop := tendsto_deriv_atTop_of_div_abs hF1 hFsc.convexOn hFsup
  have hBot := tendsto_deriv_atBot_of_div_abs hF1 hFsc.convexOn hFsup
  ext w
  refine le_antisymm ?_ ?_
  · rw [fenchelConj1D_apply, ← EReal.coe_le_coe_iff,
      EReal.coe_toReal (fenchelConj1D_ne_top hF1.continuous hFsup w) (fenchelConj1D_ne_bot F w)]
    refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun p ↦ ?_
    rw [innerₗ_real_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact mul_sub_le_scalarLegendre hF1 hFsc hTop hBot p w
  · set u := scalarFluxDerivInv F w
    have heq : scalarLegendre F w = u * w - F u := by
      rw [scalarLegendre_apply, mul_comm]
    rw [heq]
    exact mul_sub_le_fenchelConj1D hF1.continuous hFsup u w

/-- **Spatial differentiability of `laxOleinikValue` at unique minimizer points**: for a strictly
convex $C^2$ superlinear flux `f`, `M`-Lipschitz potential `U₀`, and `t > 0`, if
`y_-(t, x) = y_+(t, x)`, then `x ↦ laxOleinikValue (scalarLegendre f) U₀ t x` is differentiable
at `x` with derivative `laxOleinikSol (scalarLegendre f) U₀ t x`. -/
theorem hasDerivAt_laxOleinikValue_of_unique_argmin {f U₀ : ℝ → ℝ} {M : NNReal}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (hU₀ : LipschitzWith M U₀) {t x₀ : ℝ} (ht : 0 < t)
    (huniq : laxOleinikMinArg (scalarLegendre f) U₀ t x₀ =
      laxOleinikMaxArg (scalarLegendre f) U₀ t x₀) :
    HasDerivAt (laxOleinikValue (scalarLegendre f) U₀ t)
      (laxOleinikSol (scalarLegendre f) U₀ t x₀) x₀ := by
  let L := scalarLegendre f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hf1 hfc hTop hBot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hf1 hfc hTop hBot ((M : ℝ) + 1)
  let y₀ := laxOleinikMinArg L U₀ t x₀
  have hy₀_mem : y₀ ∈ laxOleinikArgmin L U₀ t x₀ :=
    laxOleinikMinArg_mem hL1.continuous hU₀ hC ht x₀
  have huniq_mem : ∀ y ∈ laxOleinikArgmin L U₀ t x₀, y = y₀ := fun y hy ↦ by
    have hbd := laxOleinikMinArg_le_of_mem hL1.continuous hU₀ hC ht hy
    change y₀ ≤ y ∧ y ≤ laxOleinikMaxArg L U₀ t x₀ at hbd
    linarith [huniq]
  have hy_lim : Tendsto (laxOleinikMinArg L U₀ t) (𝓝 x₀) (𝓝 y₀) :=
    tendsto_argmin_of_unique hL1.continuous hU₀ hC ht huniq_mem tendsto_const_nhds tendsto_id
      (Eventually.of_forall fun x ↦ laxOleinikMinArg_mem hL1.continuous hU₀ hC ht x)
  let gHi : ℝ → ℝ := fun x ↦ deriv L ((x - y₀) / t)
  let gLo : ℝ → ℝ := fun x ↦ deriv L ((x₀ - laxOleinikMinArg L U₀ t x) / t)
  have hgHi_lim : Tendsto gHi (𝓝 x₀) (𝓝 (laxOleinikSol L U₀ t x₀)) :=
    ((hL1.continuous_deriv le_rfl).tendsto ((x₀ - y₀) / t)).comp
      ((tendsto_id.sub tendsto_const_nhds).div_const t)
  have hgLo_lim : Tendsto gLo (𝓝 x₀) (𝓝 (laxOleinikSol L U₀ t x₀)) :=
    ((hL1.continuous_deriv le_rfl).tendsto ((x₀ - y₀) / t)).comp
      ((tendsto_const_nhds.sub hy_lim).div_const t)
  have hbound : ∀ x : ℝ,
      gLo x * (x - x₀) ≤ laxOleinikValue L U₀ t x - laxOleinikValue L U₀ t x₀ ∧
        laxOleinikValue L U₀ t x - laxOleinikValue L U₀ t x₀ ≤ gHi x * (x - x₀) := by
    intro x
    have htne : t ≠ 0 := ht.ne'
    constructor
    · let yx := laxOleinikMinArg L U₀ t x
      have hyx_eq : U₀ yx + t * L ((x - yx) / t) = laxOleinikValue L U₀ t x :=
        laxOleinikMinArg_mem hL1.continuous hU₀ hC ht x
      have hle0 : laxOleinikValue L U₀ t x₀ ≤ U₀ yx + t * L ((x₀ - yx) / t) :=
        laxOleinikValue_le hU₀ hC ht x₀ yx
      have hconv := add_deriv_mul_sub_le_of_convexOn (hL1.differentiable one_ne_zero)
        hLsc.convexOn ((x₀ - yx) / t) ((x - yx) / t)
      have hsub : (x - yx) / t - (x₀ - yx) / t = (x - x₀) / t := by ring
      rw [hsub] at hconv
      have h1 := mul_le_mul_of_nonneg_left hconv ht.le
      have heq1 : t * (deriv L ((x₀ - yx) / t) * ((x - x₀) / t)) =
          deriv L ((x₀ - yx) / t) * (x - x₀) := by
        field_simp
      rw [mul_add, heq1] at h1
      change deriv L ((x₀ - yx) / t) * (x - x₀) ≤
        laxOleinikValue L U₀ t x - laxOleinikValue L U₀ t x₀
      linarith
    · have hy₀_eq : U₀ y₀ + t * L ((x₀ - y₀) / t) = laxOleinikValue L U₀ t x₀ := hy₀_mem
      have hle : laxOleinikValue L U₀ t x ≤ U₀ y₀ + t * L ((x - y₀) / t) :=
        laxOleinikValue_le hU₀ hC ht x y₀
      have hconv := add_deriv_mul_sub_le_of_convexOn (hL1.differentiable one_ne_zero)
        hLsc.convexOn ((x - y₀) / t) ((x₀ - y₀) / t)
      have hsub : (x₀ - y₀) / t - (x - y₀) / t = -((x - x₀) / t) := by ring
      rw [hsub] at hconv
      have h1 := mul_le_mul_of_nonneg_left hconv ht.le
      have heq1 : t * (deriv L ((x - y₀) / t) * -((x - x₀) / t)) =
          -(deriv L ((x - y₀) / t) * (x - x₀)) := by
        field_simp
      rw [mul_add, heq1] at h1
      change laxOleinikValue L U₀ t x - laxOleinikValue L U₀ t x₀ ≤
        deriv L ((x - y₀) / t) * (x - x₀)
      linarith
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hgHi_lim.mono_left nhdsWithin_le_nhds) (hgLo_lim.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < x₀)
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hx)]
      exact (hbound x).2
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < x₀)
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hx)]
      exact (hbound x).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hgLo_lim.mono_left nhdsWithin_le_nhds) (hgHi_lim.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x₀ < x)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hx)]
      exact (hbound x).1
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x₀ < x)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hx)]
      exact (hbound x).2

/-- **Almost-everywhere spatial derivative of `laxOleinikValue`**: for a strictly convex $C^2$
superlinear flux `f`, `M`-Lipschitz potential `U₀`, and `t > 0`,
`deriv (laxOleinikValue (scalarLegendre f) U₀ t) =ᵐ[volume] laxOleinikSol (scalarLegendre f) U₀ t`.
-/
theorem deriv_laxOleinikValue_ae_eq {f U₀ : ℝ → ℝ} {M : NNReal}
    (hf : ContDiff ℝ 2 f) (hfc : StrictConvexOn ℝ univ f)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    (hU₀ : LipschitzWith M U₀) {t : ℝ} (ht : 0 < t) :
    deriv (laxOleinikValue (scalarLegendre f) U₀ t) =ᵐ[volume]
      laxOleinikSol (scalarLegendre f) U₀ t := by
  let L := scalarLegendre f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hLsc : StrictConvexOn ℝ univ L := strictConvexOn_scalarLegendre hf1 hfc hTop hBot
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hf1 hfc hTop hBot ((M : ℝ) + 1)
  have hcnt := countable_laxOleinikMinArg_ne_maxArg hL1.continuous hLsc hU₀ hC ht
  have hae : ∀ᵐ x ∂volume, laxOleinikMinArg L U₀ t x = laxOleinikMaxArg L U₀ t x := by
    rw [ae_iff]
    simpa [not_not] using hcnt.measure_zero volume
  filter_upwards [hae] with x hx
  exact (hasDerivAt_laxOleinikValue_of_unique_argmin hf hfc hTop hBot hU₀ ht hx).deriv

end FenchelAndLaxOleinik

/-! ### Section 2: Smooth Strictly Convex Superlinear Flux Mollification -/

section MollifiedFlux

/-- Smooth strictly convex superlinear regularization of a convex flux `F : ℝ → ℝ` with unit
mollifier `η` and parameter `ε > 0`:
`approxFlux F η ε p = intervalMollify η ε F p + ε * p ^ 2`. -/
def approxFlux (F η : ℝ → ℝ) (ε p : ℝ) : ℝ :=
  MeasureTheory.intervalMollify η ε F p + ε * p ^ 2

/-- Definitional formula for `TauCeti.PDE.approxFlux`. -/
theorem approxFlux_def (F η : ℝ → ℝ) (ε : ℝ) :
    approxFlux F η ε = fun p ↦ MeasureTheory.intervalMollify η ε F p + ε * p ^ 2 :=
  rfl

/-- Pointwise evaluation of `TauCeti.PDE.approxFlux`. -/
@[simp, grind =]
theorem approxFlux_apply (F η : ℝ → ℝ) (ε p : ℝ) :
    approxFlux F η ε p = MeasureTheory.intervalMollify η ε F p + ε * p ^ 2 :=
  rfl

/-- Smoothness ($C^\infty$) of `approxFlux F η ε` for `ε > 0`, a smooth compactly supported
kernel `η`, and continuous `F`. -/
theorem contDiff_top_approxFlux {F η : ℝ → ℝ} (hFc : Continuous F)
    (hη_top : ContDiff ℝ ∞ η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (approxFlux F η ε) := by
  have hmoll : ContDiff ℝ ∞ (MeasureTheory.intervalMollify η ε F) := by
    rw [MeasureTheory.intervalMollify_def]
    exact (MeasureTheory.hasCompactSupport_rescaledBump1D hε hη_supp).contDiff_convolution_left
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      (MeasureTheory.contDiff_rescaledBump1D ε hη_top)
      hFc.locallyIntegrable
  exact hmoll.add (contDiff_const.mul (contDiff_id.pow 2))

/-- $C^2$ regularity of `approxFlux F η ε`. -/
theorem contDiff_two_approxFlux {F η : ℝ → ℝ} (hFc : Continuous F)
    (hη_top : ContDiff ℝ ∞ η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (approxFlux F η ε) :=
  (contDiff_top_approxFlux hFc hη_top hη_supp hε).of_le (by simp)

/-- Convexity of `intervalMollify η ε F` on `ℝ` when `F` is convex and `η ≥ 0`. -/
theorem convexOn_intervalMollify {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFconv : ConvexOn ℝ univ F) (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ univ (MeasureTheory.intervalMollify η ε F) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  simp only [MeasureTheory.intervalMollify_apply, smul_eq_mul]
  have hint : ∀ p : ℝ, Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (p - y))
      volume := fun p ↦ by
    have hcont : Continuous (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (p - y)) :=
      (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous.mul
        (hFc.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      (MeasureTheory.hasCompactSupport_rescaledBump1D hε hη_supp).mul_right
  have hpt : ∀ y : ℝ,
      MeasureTheory.rescaledBump1D η ε y * F (a * p₁ + b * p₂ - y) ≤
        a * (MeasureTheory.rescaledBump1D η ε y * F (p₁ - y)) +
          b * (MeasureTheory.rescaledBump1D η ε y * F (p₂ - y)) := fun y ↦ by
    have hcomb : a * p₁ + b * p₂ - y = a * (p₁ - y) + b * (p₂ - y) := by
      calc a * p₁ + b * p₂ - y = a * p₁ + b * p₂ - (a + b) * y := by rw [hab, one_mul]
        _ = a * (p₁ - y) + b * (p₂ - y) := by ring
    have hconv := hFconv.2 (mem_univ (p₁ - y)) (mem_univ (p₂ - y)) ha hb hab
    rw [smul_eq_mul, smul_eq_mul, ← hcomb] at hconv
    have hnn := MeasureTheory.rescaledBump1D_nonneg hε.le hη_nn y
    have hmul := mul_le_mul_of_nonneg_left hconv hnn
    simp only [smul_eq_mul] at hmul
    have h1 : MeasureTheory.rescaledBump1D η ε y * (a * F (p₁ - y) + b * F (p₂ - y)) =
        a * (MeasureTheory.rescaledBump1D η ε y * F (p₁ - y)) +
          b * (MeasureTheory.rescaledBump1D η ε y * F (p₂ - y)) := by ring
    linarith
  calc ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (a * p₁ + b * p₂ - y)
      ≤ ∫ y : ℝ, (a * (MeasureTheory.rescaledBump1D η ε y * F (p₁ - y)) +
          b * (MeasureTheory.rescaledBump1D η ε y * F (p₂ - y))) :=
        integral_mono (hint (a * p₁ + b * p₂))
          ((hint p₁).const_mul a |>.add ((hint p₂).const_mul b)) hpt
    _ = a * (∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (p₁ - y)) +
          b * (∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (p₂ - y)) := by
        rw [integral_add ((hint p₁).const_mul a) ((hint p₂).const_mul b),
          integral_const_mul, integral_const_mul]

/-- Strict convexity of `approxFlux F η ε` on `ℝ` for every `ε > 0`. -/
theorem strictConvexOn_approxFlux {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFconv : ConvexOn ℝ univ F) (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ univ (approxFlux F η ε) := by
  have hquad : StrictConvexOn ℝ univ (fun p : ℝ ↦ ε * p ^ 2) := by
    have hd : ∀ p : ℝ, HasDerivAt (fun x : ℝ ↦ ε * x ^ 2) (2 * ε * p) p := fun p ↦ by
      convert (hasDerivAt_pow 2 p).const_mul ε using 1
      ring
    have hsm : StrictMono (deriv fun x : ℝ ↦ ε * x ^ 2) := fun a b hab ↦ by
      rw [(hd a).deriv, (hd b).deriv]
      nlinarith
    exact hsm.strictConvexOn_univ_of_deriv (by fun_prop)
  exact (convexOn_intervalMollify hFc hFconv hη_cont hη_nn hη_supp hε).add_strictConvexOn hquad

/-- Linear lower bound for a continuous superlinear function `F : ℝ → ℝ`: for every `K : ℝ`,
there exists `C : ℝ` such that `K * |p| - C ≤ F p` for all `p ∈ ℝ`. -/
theorem exists_linear_le_of_div_abs {F : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop) (K : ℝ) :
    ∃ C : ℝ, ∀ p : ℝ, K * |p| - C ≤ F p := by
  obtain ⟨R₁, hR₁⟩ :=
    eventually_atTop.mp ((hFsup.mono_left atTop_le_cocompact).eventually_ge_atTop K)
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atBot.mp ((hFsup.mono_left atBot_le_cocompact).eventually_ge_atTop K)
  let R₀ : ℝ := max (max R₁ (-R₂)) 0 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨m, _, hm⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) hFc.continuousOn
  refine ⟨max (max K 0 * R₀ - F m) 0, fun p ↦ ?_⟩
  by_cases hp : |p| ≤ R₀
  · have hp_mem : p ∈ Icc (-R₀) R₀ := abs_le.mp hp
    have hFm : F m ≤ F p := hm hp_mem
    have hK1 : K * |p| ≤ max K 0 * |p| :=
      mul_le_mul_of_nonneg_right (le_max_left K 0) (abs_nonneg p)
    have hK2 : max K 0 * |p| ≤ max K 0 * R₀ :=
      mul_le_mul_of_nonneg_left hp (le_max_right K 0)
    linarith [le_max_left (max K 0 * R₀ - F m) 0]
  · push Not at hp
    have hp_pos : 0 < |p| := hR₀_pos.trans hp
    have hdiv : K ≤ F p / |p| := by
      rcases lt_abs.mp hp with hgt | hlt
      · exact hR₁ p ((le_max_left R₁ (-R₂)).trans ((le_max_left _ 0).trans (by linarith)))
      · exact hR₂ p (by linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 0])
    have hmul : K * |p| ≤ F p := (le_div_iff₀ hp_pos).mp hdiv
    linarith [le_max_right (max K 0 * R₀ - F m) 0]

/-- Uniform linear lower bound in `ε ∈ (0, 1]` for `approxFlux F η ε`: for every `K ≥ 0`, there
exists `C_K` such that `K * |p| - C_K ≤ approxFlux F η ε p` for all `ε ∈ Ioc 0 1` and `p ∈ ℝ`. -/
theorem exists_uniform_linear_le_approxFlux {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ C_K : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ p : ℝ, K * |p| - C_K ≤ approxFlux F η ε p := by
  obtain ⟨C₀, hC₀⟩ := exists_linear_le_of_div_abs hFc hFsup K
  refine ⟨C₀ + K, fun ε ⟨hε_pos, hε_le1⟩ p ↦ ?_⟩
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport
      (MeasureTheory.rescaledBump1D_one η ▸
        MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
  have hint_moll : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (p - y)) volume := by
    have hcont : Continuous (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (p - y)) :=
      (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous.mul
        (hFc.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      (MeasureTheory.hasCompactSupport_rescaledBump1D hε_pos hη_supp).mul_right
  have hint_const : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * (K * |p| - (C₀ + K)))
      volume := (MeasureTheory.integrable_rescaledBump1D hε_pos hη_int).mul_const _
  have hpt : ∀ y : ℝ,
      MeasureTheory.rescaledBump1D η ε y * (K * |p| - (C₀ + K)) ≤
        MeasureTheory.rescaledBump1D η ε y * F (p - y) := fun y ↦ by
    by_cases hy : ε < |y|
    · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs hε_pos hη_supp hy, zero_mul, zero_mul]
    · push Not at hy
      have hy1 : |y| ≤ 1 := hy.trans hε_le1
      have htri : |p| - |y| ≤ |p - y| := abs_sub_abs_le_abs_sub p y
      have h1 : K * |p| - (C₀ + K) ≤ F (p - y) := by
        have hFpy := hC₀ (p - y)
        nlinarith
      exact mul_le_mul_of_nonneg_left h1 (MeasureTheory.rescaledBump1D_nonneg hε_pos.le hη_nn y)
  have hmoll_le : K * |p| - (C₀ + K) ≤ MeasureTheory.intervalMollify η ε F p := by
    rw [MeasureTheory.intervalMollify_apply]
    simp only [smul_eq_mul]
    calc K * |p| - (C₀ + K)
        = (∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y) * (K * |p| - (C₀ + K)) := by
          rw [MeasureTheory.integral_rescaledBump1D hε_pos, hη_one, one_mul]
      _ = ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * (K * |p| - (C₀ + K)) :=
          (integral_mul_const _ _).symm
      _ ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (p - y) :=
          integral_mono hint_const hint_moll hpt
  rw [approxFlux_apply]
  have hsq : 0 ≤ ε * p ^ 2 := mul_nonneg hε_pos.le (sq_nonneg p)
  linarith

/-- Superlinearity of `approxFlux F η ε`: `approxFlux F η ε p / |p| → +∞` along `cocompact ℝ`. -/
theorem tendsto_approxFlux_div_abs_atTop {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p ↦ approxFlux F η ε p / |p|) (cocompact ℝ) atTop := by
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport
      (MeasureTheory.rescaledBump1D_one η ▸
        MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨C₀, hC₀⟩ := exists_linear_le_of_div_abs hFc hFsup (max M 0 + 1)
  let K : ℝ := max M 0 + 1
  have hK : 0 ≤ K := by positivity
  let C : ℝ := C₀ + K * ε
  have hnorm : Tendsto (fun p : ℝ ↦ |p|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop : Tendsto (norm : ℝ → ℝ) (cocompact ℝ) atTop)
  filter_upwards [hnorm.eventually_ge_atTop 1, hnorm.eventually_ge_atTop C] with p hp1 hwC
  have hp_pos : 0 < |p| := zero_lt_one.trans_le hp1
  have hint_moll : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (p - y)) volume := by
    have hcont : Continuous (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (p - y)) :=
      (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous.mul
        (hFc.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      (MeasureTheory.hasCompactSupport_rescaledBump1D hε hη_supp).mul_right
  have hint_const : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * (K * |p| - C))
      volume := (MeasureTheory.integrable_rescaledBump1D hε hη_int).mul_const _
  have hpt : ∀ y : ℝ,
      MeasureTheory.rescaledBump1D η ε y * (K * |p| - C) ≤
        MeasureTheory.rescaledBump1D η ε y * F (p - y) := fun y ↦ by
    by_cases hy : ε < |y|
    · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs hε hη_supp hy, zero_mul, zero_mul]
    · push Not at hy
      have htri : |p| - |y| ≤ |p - y| := abs_sub_abs_le_abs_sub p y
      have h1 : K * |p| - C ≤ F (p - y) := by
        have hFpy := hC₀ (p - y)
        dsimp only [K, C] at *
        nlinarith
      exact mul_le_mul_of_nonneg_left h1 (MeasureTheory.rescaledBump1D_nonneg hε.le hη_nn y)
  have hmoll_le : K * |p| - C ≤ MeasureTheory.intervalMollify η ε F p := by
    rw [MeasureTheory.intervalMollify_apply]
    simp only [smul_eq_mul]
    calc K * |p| - C
        = (∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y) * (K * |p| - C) := by
          rw [MeasureTheory.integral_rescaledBump1D hε, hη_one, one_mul]
      _ = ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * (K * |p| - C) :=
          (integral_mul_const _ _).symm
      _ ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (p - y) :=
          integral_mono hint_const hint_moll hpt
  have happrox_le : K * |p| - C ≤ approxFlux F η ε p := by
    rw [approxFlux_apply]
    have hsq : 0 ≤ ε * p ^ 2 := mul_nonneg hε.le (sq_nonneg p)
    linarith
  have hM : M * |p| ≤ approxFlux F η ε p := by
    have hle : M ≤ max M 0 := le_max_left M 0
    dsimp only [K] at happrox_le
    nlinarith
  exact (le_div_iff₀ hp_pos).mpr hM

/-- Derivative coercivity `deriv (approxFlux F η ε) p → +∞` as `p → +∞`. -/
theorem tendsto_deriv_approxFlux_atTop {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_top : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (deriv (approxFlux F η ε)) atTop atTop :=
  tendsto_deriv_atTop_of_div_abs
    ((contDiff_top_approxFlux hFc hη_top hη_supp hε).of_le (by simp))
    (strictConvexOn_approxFlux hFc hFconv hη_top.continuous hη_nn hη_supp hε).convexOn
    (tendsto_approxFlux_div_abs_atTop hFc hFsup hη_top.continuous hη_nn hη_supp hη_one hε)

/-- Derivative coercivity `deriv (approxFlux F η ε) p → -∞` as `p → -∞`. -/
theorem tendsto_deriv_approxFlux_atBot {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFconv : ConvexOn ℝ univ F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_top : ContDiff ℝ ∞ η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (deriv (approxFlux F η ε)) atBot atBot :=
  tendsto_deriv_atBot_of_div_abs
    ((contDiff_top_approxFlux hFc hη_top hη_supp hε).of_le (by simp))
    (strictConvexOn_approxFlux hFc hFconv hη_top.continuous hη_nn hη_supp hε).convexOn
    (tendsto_approxFlux_div_abs_atTop hFc hFsup hη_top.continuous hη_nn hη_supp hη_one hε)

private lemma locallyAbsolutelyContinuousOn_of_contDiff_one {F : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F) :
    MeasureTheory.LocallyAbsolutelyContinuousOn F univ := by
  rw [MeasureTheory.locallyAbsolutelyContinuousOn_iff]
  intro a b hab _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hF1.continuous_deriv le_rfl).continuousOn
  have hlip : LipschitzOnWith ⟨max M 0, le_max_right M 0⟩ F (Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hF1.differentiable one_ne_zero x)
      (fun x hx ↦ ?_) (convex_Icc a b)
    change ‖deriv F x‖ ≤ max M 0
    exact (hM x hx).trans (le_max_left M 0)
  exact (hlip.mono (uIcc_of_le hab).subset).absolutelyContinuousOnInterval

/-- Derivative formula for `approxFlux`:
`HasDerivAt (approxFlux F η ε) (intervalMollify η ε (deriv F) p + 2 * ε * p) p`. -/
theorem hasDerivAt_approxFlux {F η : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hη_c1 : ContDiff ℝ 1 η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    HasDerivAt (approxFlux F η ε)
      (MeasureTheory.intervalMollify η ε (deriv F) p + 2 * ε * p) p := by
  have hmoll : HasDerivAt (MeasureTheory.intervalMollify η ε F)
      (MeasureTheory.intervalMollify η ε (deriv F) p) p := by
    rw [MeasureTheory.intervalMollify_def, MeasureTheory.intervalMollify_def]
    exact MeasureTheory.hasDerivAt_convolution_of_locallyAbsolutelyContinuous
      (MeasureTheory.hasCompactSupport_rescaledBump1D hε hη_supp)
      (MeasureTheory.contDiff_rescaledBump1D ε hη_c1)
      (locallyAbsolutelyContinuousOn_of_contDiff_one hF1) p
  have hquad : HasDerivAt (fun x : ℝ ↦ ε * x ^ 2) (2 * ε * p) p := by
    convert (hasDerivAt_pow 2 p).const_mul ε using 1
    ring
  exact hmoll.add hquad

/-- Pointwise derivative of `approxFlux F η ε`:
`deriv (approxFlux F η ε) p = intervalMollify η ε (deriv F) p + 2 * ε * p`. -/
theorem deriv_approxFlux {F η : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hη_c1 : ContDiff ℝ 1 η) (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0)
    {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    deriv (approxFlux F η ε) p =
      MeasureTheory.intervalMollify η ε (deriv F) p + 2 * ε * p :=
  (hasDerivAt_approxFlux hF1 hη_c1 hη_supp hε p).deriv

/-- Uniform convergence of `intervalMollify η ε g` to `g` on every compact interval `[-R, R]` as
`ε → 0⁺` for any continuous `g : ℝ → ℝ`. -/
theorem tendstoUniformlyOn_intervalMollify {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1)
    {g : ℝ → ℝ} (hg : Continuous g) (R : ℝ) :
    TendstoUniformlyOn (fun ε p ↦ MeasureTheory.intervalMollify η ε g p) g
      (𝓝[>] 0) (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let R' : ℝ := max R 0 + 1
  have huc := (isCompact_Icc (a := -R') (b := R')).uniformContinuousOn_of_continuous
    hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := huc (δ / 2) (half_pos hδ)
  have hη_int : Integrable η volume :=
    hη_cont.integrable_of_hasCompactSupport
      (MeasureTheory.rescaledBump1D_one η ▸
        MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁_pos zero_lt_one)] with ε ⟨hε_pos, hε_min⟩
  have hε_lt₁ : ε < ε₁ := hε_min.trans_le (min_le_left _ _)
  have hε_lt1 : ε < 1 := hε_min.trans_le (min_le_right _ _)
  intro p hp
  rw [Real.dist_eq, abs_sub_comm]
  have hint_moll : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * g (p - y)) volume := by
    have hcont : Continuous (fun y ↦ MeasureTheory.rescaledBump1D η ε y * g (p - y)) :=
      (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous.mul
        (hg.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      (MeasureTheory.hasCompactSupport_rescaledBump1D hε_pos hη_supp).mul_right
  have hint_const : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * g p) volume :=
    (MeasureTheory.integrable_rescaledBump1D hε_pos hη_int).mul_const (g p)
  have hint_bound : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * (δ / 2)) volume :=
    (MeasureTheory.integrable_rescaledBump1D hε_pos hη_int).mul_const (δ / 2)
  have heq : MeasureTheory.intervalMollify η ε g p - g p =
      ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * (g (p - y) - g p) := by
    rw [MeasureTheory.intervalMollify_apply]
    simp only [smul_eq_mul]
    have hgp : g p = ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * g p := by
      rw [integral_mul_const, MeasureTheory.integral_rescaledBump1D hε_pos, hη_one, one_mul]
    conv_lhs => rhs; rw [hgp]
    rw [← integral_sub hint_moll hint_const]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  have hdom : ∀ y : ℝ,
      ‖MeasureTheory.rescaledBump1D η ε y * (g (p - y) - g p)‖ ≤
        MeasureTheory.rescaledBump1D η ε y * (δ / 2) := fun y ↦ by
    by_cases hy : ε < |y|
    · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs hε_pos hη_supp hy, zero_mul,
        norm_zero, zero_mul]
    · push Not at hy
      have hy_le : |y| ≤ ε := hy
      have hpR' : p ∈ Icc (-R') R' :=
        ⟨by dsimp only [R']; linarith [hp.1, le_max_left R 0],
         by dsimp only [R']; linarith [hp.2, le_max_left R 0]⟩
      have hpyR' : p - y ∈ Icc (-R') R' := by
        have hy_abs := abs_le.mp (hy_le.trans hε_lt1.le)
        exact ⟨by dsimp only [R']; linarith [hp.1, le_max_left R 0],
               by dsimp only [R']; linarith [hp.2, le_max_left R 0]⟩
      have hdist : dist (p - y) p < ε₁ := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact hy_le.trans_lt hε_lt₁
      have hg_lt := hε₁ (p - y) hpyR' p hpR' hdist
      rw [Real.dist_eq] at hg_lt
      rw [norm_mul, Real.norm_of_nonneg (MeasureTheory.rescaledBump1D_nonneg hε_pos.le hη_nn y),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hg_lt.le
        (MeasureTheory.rescaledBump1D_nonneg hε_pos.le hη_nn y)
  calc |MeasureTheory.intervalMollify η ε g p - g p|
      = ‖∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * (g (p - y) - g p)‖ := by
        rw [heq, Real.norm_eq_abs]
    _ ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * (δ / 2) :=
        norm_integral_le_of_norm_le hint_bound (Eventually.of_forall hdom)
    _ = δ / 2 := by
        rw [integral_mul_const, MeasureTheory.integral_rescaledBump1D hε_pos, hη_one, one_mul]
    _ < δ := half_lt_self hδ

/-- Uniform convergence `approxFlux F η ε → F` on every compact interval `[-R, R]` as
`ε → 0⁺`. -/
theorem tendstoUniformlyOn_approxFlux {F η : ℝ → ℝ} (hFc : Continuous F)
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1) (R : ℝ) :
    TendstoUniformlyOn (fun ε p ↦ approxFlux F η ε p) F (𝓝[>] 0) (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hmoll := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_intervalMollify hη_cont hη_nn hη_supp hη_one hFc R) (δ / 2) (half_pos hδ)
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  filter_upwards [hmoll, Ioo_mem_nhdsGT (show 0 < (δ / 2) / R' ^ 2 by positivity)] with
    ε hε_moll ⟨hε_pos, hε_lt⟩ p hp
  have h1 := hε_moll p hp
  rw [Real.dist_eq] at h1 ⊢
  have hp_sq : p ^ 2 ≤ R' ^ 2 := by
    have habs : |p| ≤ R' := abs_le.mpr
      ⟨by dsimp only [R']; linarith [hp.1, le_max_left R 0],
       by dsimp only [R']; linarith [hp.2, le_max_left R 0]⟩
    rw [← sq_abs p]
    exact sq_le_sq' (by linarith [abs_nonneg p]) habs
  have h2 : |ε * p ^ 2| < δ / 2 := by
    rw [abs_mul, abs_of_pos hε_pos, abs_of_nonneg (sq_nonneg p)]
    have hmul : ε * R' ^ 2 < δ / 2 := (lt_div_iff₀ (sq_pos_of_pos hR'_pos)).mp hε_lt
    nlinarith
  have htri : F p - approxFlux F η ε p =
      (F p - MeasureTheory.intervalMollify η ε F p) - ε * p ^ 2 := by
    rw [approxFlux_apply]; ring
  rw [htri]
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Uniform convergence `deriv (approxFlux F η ε) → deriv F` on every compact interval `[-R, R]` as
`ε → 0⁺`. -/
theorem tendstoUniformlyOn_deriv_approxFlux {F η : ℝ → ℝ} (hF1 : ContDiff ℝ 1 F)
    (hη_c1 : ContDiff ℝ 1 η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1) (R : ℝ) :
    TendstoUniformlyOn (fun ε p ↦ deriv (approxFlux F η ε) p) (deriv F) (𝓝[>] 0) (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hmoll := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_intervalMollify hη_c1.continuous hη_nn hη_supp hη_one
      (hF1.continuous_deriv le_rfl) R) (δ / 2) (half_pos hδ)
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  filter_upwards [hmoll, Ioo_mem_nhdsGT (show 0 < (δ / 2) / (2 * R') by positivity)] with
    ε hε_moll ⟨hε_pos, hε_lt⟩ p hp
  have h1 := hε_moll p hp
  rw [Real.dist_eq] at h1 ⊢
  have hp_abs : |p| ≤ R' := abs_le.mpr
    ⟨by dsimp only [R']; linarith [hp.1, le_max_left R 0],
     by dsimp only [R']; linarith [hp.2, le_max_left R 0]⟩
  have h2 : |2 * ε * p| < δ / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hε_pos]
    have hmul : ε * (2 * R') < δ / 2 := (lt_div_iff₀ (by positivity)).mp hε_lt
    nlinarith
  rw [deriv_approxFlux hF1 hη_c1 hη_supp hε_pos p]
  have htri : deriv F p - (MeasureTheory.intervalMollify η ε (deriv F) p + 2 * ε * p) =
      (deriv F p - MeasureTheory.intervalMollify η ε (deriv F) p) - 2 * ε * p := by ring
  rw [htri]
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Uniform convergence of the Fenchel conjugates
`fenchelConj1D (approxFlux F η ε) → fenchelConj1D F` on every compact interval `[-R, R]` as
`ε → 0⁺`. -/
theorem tendstoUniformlyOn_fenchelConj1D_approxFlux {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1) (R : ℝ) :
    TendstoUniformlyOn (fun ε w ↦ fenchelConj1D (approxFlux F η ε) w) (fenchelConj1D F)
      (𝓝[>] 0) (Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let K : ℝ := max R 0 + 1
  have hK : 0 ≤ K := by positivity
  obtain ⟨C_K, hC_K⟩ :=
    exists_uniform_linear_le_approxFlux hFc hFsup hη_cont hη_nn hη_supp hη_one hK
  obtain ⟨C_F, hC_F⟩ := exists_linear_le_of_div_abs hFc hFsup K
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hFc.continuousOn
  let M₀ : ℝ := max M₁ 0
  have hF0_bd : ∀ ε ∈ Ioc (0 : ℝ) 1, approxFlux F η ε 0 ≤ M₀ := fun ε ⟨hε_pos, hε_le1⟩ ↦ by
    have hη_int : Integrable η volume :=
      hη_cont.integrable_of_hasCompactSupport
        (MeasureTheory.rescaledBump1D_one η ▸
          MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
    have hint_moll :
        Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (0 - y)) volume := by
      have hcont : Continuous (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (0 - y)) :=
        (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous.mul
          (hFc.comp (continuous_const.sub continuous_id))
      exact hcont.integrable_of_hasCompactSupport
        (MeasureTheory.hasCompactSupport_rescaledBump1D hε_pos hη_supp).mul_right
    have hint_const : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * M₀) volume :=
      (MeasureTheory.integrable_rescaledBump1D hε_pos hη_int).mul_const M₀
    have hpt : ∀ y : ℝ,
        MeasureTheory.rescaledBump1D η ε y * F (0 - y) ≤
          MeasureTheory.rescaledBump1D η ε y * M₀ := fun y ↦ by
      by_cases hy : ε < |y|
      · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs hε_pos hη_supp hy, zero_mul, zero_mul]
      · push Not at hy
        have hy_mem : 0 - y ∈ Icc (-1 : ℝ) 1 := by
          have ha := abs_le.mp (hy.trans hε_le1)
          exact ⟨by linarith, by linarith⟩
        have hFy : F (0 - y) ≤ M₀ := by
          have hnorm := (Real.norm_eq_abs _ ▸ hM₁ (0 - y) hy_mem).trans (le_max_left M₁ 0)
          exact (le_abs_self _).trans hnorm
        exact mul_le_mul_of_nonneg_left hFy (MeasureTheory.rescaledBump1D_nonneg hε_pos.le hη_nn y)
    rw [approxFlux_apply, sq, mul_zero, mul_zero, add_zero, MeasureTheory.intervalMollify_apply]
    simp only [smul_eq_mul]
    calc ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (0 - y)
        ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * M₀ :=
          integral_mono hint_moll hint_const hpt
      _ = M₀ := by
          rw [integral_mul_const, MeasureTheory.integral_rescaledBump1D hε_pos, hη_one, one_mul]
  let P : ℝ := max (C_F + F 0) (C_K + M₀) + 1
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_approxFlux hFc hη_cont hη_nn hη_supp hη_one P) δ hδ
  filter_upwards [hunif, Ioo_mem_nhdsGT zero_lt_one] with ε hε_unif ⟨hε_pos, hε_lt1⟩ w hw
  have hε_Ioc : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, hε_lt1.le⟩
  have hw_abs : |w| ≤ max R 0 := abs_le.mpr
    ⟨by linarith [hw.1, le_max_left R 0], by linarith [hw.2, le_max_left R 0]⟩
  have hFε_sup : Tendsto (fun p ↦ approxFlux F η ε p / |p|) (cocompact ℝ) atTop :=
    tendsto_approxFlux_div_abs_atTop hFc hFsup hη_cont hη_nn hη_supp hη_one hε_pos
  have hFε_cont : Continuous (approxFlux F η ε) := by
    rw [approxFlux_def, MeasureTheory.intervalMollify_def]
    have hmoll_cont : Continuous (MeasureTheory.rescaledBump1D η ε ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] F) :=
      (MeasureTheory.hasCompactSupport_rescaledBump1D hε_pos hη_supp).continuous_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ)
        (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous
        hFc.locallyIntegrable
    exact hmoll_cont.add (continuous_const.mul (continuous_pow 2))
  obtain ⟨p₀, hp₀⟩ := exists_fenchelConj1D_eq hFc hFsup w
  obtain ⟨pε, hpε⟩ := exists_fenchelConj1D_eq hFε_cont hFε_sup w
  have hp₀_mem : p₀ ∈ Icc (-P) P := by
    have hlow : -F 0 ≤ p₀ * w - F p₀ := by
      rw [← hp₀]
      simpa using mul_sub_le_fenchelConj1D hFc hFsup 0 w
    have hpw : p₀ * w ≤ |p₀| * max R 0 := by
      calc p₀ * w ≤ |p₀ * w| := le_abs_self _
        _ = |p₀| * |w| := abs_mul p₀ w
        _ ≤ |p₀| * max R 0 := mul_le_mul_of_nonneg_left hw_abs (abs_nonneg p₀)
    have hFp₀ := hC_F p₀
    have hmul : (max R 0 + 1) * |p₀| = |p₀| * max R 0 + |p₀| := by ring
    have hle : C_F + F 0 ≤ max (C_F + F 0) (C_K + M₀) := le_max_left _ _
    have habs : |p₀| ≤ P := by dsimp only [K, P] at *; linarith
    exact abs_le.mp habs
  have hpε_mem : pε ∈ Icc (-P) P := by
    have hlow : -approxFlux F η ε 0 ≤ pε * w - approxFlux F η ε pε := by
      rw [← hpε]
      simpa using mul_sub_le_fenchelConj1D hFε_cont hFε_sup 0 w
    have hpw : pε * w ≤ |pε| * max R 0 := by
      calc pε * w ≤ |pε * w| := le_abs_self _
        _ = |pε| * |w| := abs_mul pε w
        _ ≤ |pε| * max R 0 := mul_le_mul_of_nonneg_left hw_abs (abs_nonneg pε)
    have hFpε := hC_K ε hε_Ioc pε
    have h0 := hF0_bd ε hε_Ioc
    have hmul : (max R 0 + 1) * |pε| = |pε| * max R 0 + |pε| := by ring
    have hle : C_K + M₀ ≤ max (C_F + F 0) (C_K + M₀) := le_max_right _ _
    have habs : |pε| ≤ P := by dsimp only [K, P] at *; linarith
    exact abs_le.mp habs
  have hdiff₀ : |approxFlux F η ε p₀ - F p₀| < δ := by
    have h := hε_unif p₀ hp₀_mem
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hdiffε : |approxFlux F η ε pε - F pε| < δ := by
    have h := hε_unif pε hpε_mem
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hfyε : p₀ * w - approxFlux F η ε p₀ ≤ fenchelConj1D (approxFlux F η ε) w :=
    mul_sub_le_fenchelConj1D hFε_cont hFε_sup p₀ w
  have hfyF : pε * w - F pε ≤ fenchelConj1D F w :=
    mul_sub_le_fenchelConj1D hFc hFsup pε w
  rw [Real.dist_eq]
  exact abs_lt.mpr
    ⟨by linarith [(abs_lt.mp hdiffε).1], by linarith [(abs_lt.mp hdiff₀).2]⟩

/-- Uniform coercivity and zero-value upper bound for `fenchelConj1D (approxFlux F η ε)` across
`ε ∈ Ioc 0 1`. -/
theorem exists_uniform_fenchelConj1D_approxFlux_bound {F η : ℝ → ℝ} (hFc : Continuous F)
    (hFsup : Tendsto (fun p ↦ F p / |p|) (cocompact ℝ) atTop)
    (hη_cont : Continuous η) (hη_nn : ∀ y, 0 ≤ η y)
    (hη_supp : ∀ y : ℝ, 1 < |y| → η y = 0) (hη_one : ∫ y : ℝ, η y = 1) (A : ℝ) :
    ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1,
      fenchelConj1D (approxFlux F η ε) 0 ≤ C ∧
        ∀ w : ℝ, A * |w| - C ≤ fenchelConj1D (approxFlux F η ε) w := by
  obtain ⟨C₀, hC₀⟩ := exists_uniform_linear_le_approxFlux hFc hFsup hη_cont hη_nn hη_supp hη_one
    (K := 0) le_rfl
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -(|A| + 1)) (b := |A| + 1)).exists_bound_of_continuousOn
    hFc.continuousOn
  let C : ℝ := max C₀ (max M₁ 0 + A ^ 2)
  refine ⟨C, fun ε hε ↦ ⟨?_, fun w ↦ ?_⟩⟩
  · have hFε_cont : Continuous (approxFlux F η ε) := by
      rw [approxFlux_def, MeasureTheory.intervalMollify_def]
      exact ((MeasureTheory.hasCompactSupport_rescaledBump1D hε.1
        hη_supp).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous
        hFc.locallyIntegrable).add (continuous_const.mul (continuous_pow 2))
    have hFε_sup : Tendsto (fun p ↦ approxFlux F η ε p / |p|) (cocompact ℝ) atTop :=
      tendsto_approxFlux_div_abs_atTop hFc hFsup hη_cont hη_nn hη_supp hη_one hε.1
    obtain ⟨p, hp⟩ := exists_fenchelConj1D_eq hFε_cont hFε_sup 0
    have h1 := hC₀ ε hε p
    rw [zero_mul, zero_sub] at h1
    rw [hp, mul_zero, zero_sub]
    linarith [le_max_left C₀ (max M₁ 0 + A ^ 2)]
  · have hη_int : Integrable η volume :=
      hη_cont.integrable_of_hasCompactSupport
        (MeasureTheory.rescaledBump1D_one η ▸
          MeasureTheory.hasCompactSupport_rescaledBump1D zero_lt_one hη_supp)
    have hbd_pt : ∀ q : ℝ, |q| ≤ |A| → approxFlux F η ε q ≤ max M₁ 0 + A ^ 2 := fun q hq ↦ by
      have hint_moll : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (q - y))
          volume := by
        have hcont : Continuous (fun y ↦ MeasureTheory.rescaledBump1D η ε y * F (q - y)) :=
          (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous.mul
            (hFc.comp (continuous_const.sub continuous_id))
        exact hcont.integrable_of_hasCompactSupport
          (MeasureTheory.hasCompactSupport_rescaledBump1D hε.1 hη_supp).mul_right
      have hint_c : Integrable (fun y ↦ MeasureTheory.rescaledBump1D η ε y * max M₁ 0) volume :=
        (MeasureTheory.integrable_rescaledBump1D hε.1 hη_int).mul_const _
      have hpt : ∀ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (q - y) ≤
          MeasureTheory.rescaledBump1D η ε y * max M₁ 0 := fun y ↦ by
        by_cases hy : ε < |y|
        · rw [MeasureTheory.rescaledBump1D_eq_zero_of_lt_abs hε.1 hη_supp hy, zero_mul, zero_mul]
        · push Not at hy
          have hmem : q - y ∈ Icc (-(|A| + 1)) (|A| + 1) := by
            have ha := abs_le.mp hq
            have hb := abs_le.mp (hy.trans hε.2)
            exact ⟨by linarith, by linarith⟩
          have hFq : F (q - y) ≤ max M₁ 0 :=
            ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM₁ (q - y) hmem)).trans
              (le_max_left M₁ 0)
          exact mul_le_mul_of_nonneg_left hFq
            (MeasureTheory.rescaledBump1D_nonneg hε.1.le hη_nn y)
      rw [approxFlux_apply, MeasureTheory.intervalMollify_apply]
      simp only [smul_eq_mul]
      have hmoll : ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (q - y) ≤ max M₁ 0 := by
        calc ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * F (q - y)
            ≤ ∫ y : ℝ, MeasureTheory.rescaledBump1D η ε y * max M₁ 0 :=
              integral_mono hint_moll hint_c hpt
          _ = max M₁ 0 := by
              rw [integral_mul_const, MeasureTheory.integral_rescaledBump1D hε.1, hη_one, one_mul]
      have hsq : ε * q ^ 2 ≤ A ^ 2 := by
        have hq2 : q ^ 2 ≤ A ^ 2 := by
          rw [← sq_abs q, ← sq_abs A]
          exact sq_le_sq' (by linarith [abs_nonneg q]) hq
        nlinarith [hε.1, hε.2, sq_nonneg q]
      linarith
    have hFε_cont : Continuous (approxFlux F η ε) := by
      rw [approxFlux_def, MeasureTheory.intervalMollify_def]
      exact ((MeasureTheory.hasCompactSupport_rescaledBump1D hε.1
        hη_supp).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (MeasureTheory.contDiff_rescaledBump1D ε (contDiff_zero.mpr hη_cont)).continuous
        hFc.locallyIntegrable).add (continuous_const.mul (continuous_pow 2))
    have hFε_sup : Tendsto (fun p ↦ approxFlux F η ε p / |p|) (cocompact ℝ) atTop :=
      tendsto_approxFlux_div_abs_atTop hFc hFsup hη_cont hη_nn hη_supp hη_one hε.1
    obtain ⟨C₁, hC₁⟩ := exists_linear_le_fenchelConj1D hFε_cont hFε_sup A
    have h1 := hbd_pt A (le_refl _)
    have h2 := hbd_pt (-A) (abs_neg A).le
    have hmax : max (approxFlux F η ε A) (approxFlux F η ε (-A)) ≤ C :=
      (max_le h1 h2).trans (le_max_right C₀ (max M₁ 0 + A ^ 2))
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]
      have h := mul_sub_le_fenchelConj1D hFε_cont hFε_sup A w
      linarith [le_max_left (approxFlux F η ε A) (approxFlux F η ε (-A))]
    · rw [abs_of_nonpos hw]
      have h := mul_sub_le_fenchelConj1D hFε_cont hFε_sup (-A) w
      linarith [le_max_right (approxFlux F η ε A) (approxFlux F η ε (-A))]

/-- Existence of a smooth, symmetric, non-negative, compactly supported unit mollifier on `ℝ`.
-/
theorem exists_even_unit_mollifier :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y) ∧
      (∀ y : ℝ, 1 < |y| → η y = 0) ∧ (∫ y : ℝ, η y = 1) ∧ (∀ y, η (-y) = η y) := by
  obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ :=
    MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one
  refine ⟨fun y ↦ (ρ y + ρ (-y)) / 2,
    (hρ_cd.add (hρ_cd.comp contDiff_neg)).div_const 2,
    fun y ↦ div_nonneg (add_nonneg (hρ_nn y) (hρ_nn (-y))) (by norm_num),
    fun y hy ↦ ?_, ?_, fun y ↦ by dsimp only; rw [neg_neg, add_comm]⟩
  · have hy1 : y ∉ tsupport ρ := fun hm ↦ by
      have hb := hρ_ts hm
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      linarith
    have hy2 : -y ∉ tsupport ρ := fun hm ↦ by
      have hb := hρ_ts hm
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg] at hb
      linarith
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hy1, image_eq_zero_of_notMem_tsupport hy2, add_zero,
      zero_div]
  · have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
    have hρ_neg_int : Integrable (fun y : ℝ ↦ ρ (-y)) volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hρ_int
    rw [integral_div, integral_add hρ_int hρ_neg_int, integral_neg_eq_self, hρ_one]
    norm_num

private lemma argmin_velocity_mem_Icc_of_superlinear {f L₁ U₀ : ℝ → ℝ} {M C₁ : ℝ}
    (hM : 0 ≤ M) (hL₁_c1 : ContDiff ℝ 1 L₁) (hL₁_sc : StrictConvexOn ℝ univ L₁)
    (hL₁_hi : deriv L₁ (deriv f M) = M) (hL₁_lo : deriv L₁ (deriv f (-M)) = -M)
    (hC₁ : ∀ v, (M + 1) * |v| - C₁ ≤ L₁ v)
    (hU₀ : LipschitzWith ⟨M, hM⟩ U₀) {t x y : ℝ} (ht : 0 < t)
    (hy : y ∈ laxOleinikArgmin L₁ U₀ t x) :
    (x - y) / t ∈ Icc (deriv f (-M)) (deriv f M) := by
  have hL₁_d : Differentiable ℝ L₁ := hL₁_c1.differentiable one_ne_zero
  have hy_eq : U₀ y + t * L₁ ((x - y) / t) = laxOleinikValue L₁ U₀ t x := hy
  constructor
  · by_contra! hlt
    let z : ℝ := x - t * deriv f (-M)
    have hxz : (x - z) / t = deriv f (-M) := by
      dsimp only [z]
      have htne : t ≠ 0 := ht.ne'
      field_simp
      ring
    have hlt_v : (x - y) / t < (x - z) / t := by rw [hxz]; exact hlt
    have hzy : z < y := by
      rw [div_lt_div_iff_of_pos_right ht] at hlt_v
      linarith
    have hsl := hL₁_sc.slope_lt_deriv (mem_univ ((x - y) / t)) (mem_univ ((x - z) / t)) hlt_v
      (hL₁_d ((x - z) / t))
    rw [slope_def_field, hxz, hL₁_lo] at hsl
    rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hsl
    have hsub_v : deriv f (-M) - (x - y) / t = (y - z) / t := by rw [← hxz]; ring
    rw [hsub_v] at hsl
    have hmul : t * L₁ ((x - z) / t) + M * (y - z) < t * L₁ ((x - y) / t) := by
      have h1 := mul_lt_mul_of_pos_left hsl ht
      have htne : t ≠ 0 := ht.ne'
      have heq : t * (-M * ((y - z) / t)) = -(M * (y - z)) := by field_simp
      rw [mul_sub] at h1
      rw [hxz]
      linarith
    have hU_lip : U₀ z - U₀ y ≤ M * (y - z) := by
      have h1 := hU₀.dist_le_mul z y
      rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hzy), neg_sub] at h1
      change |U₀ z - U₀ y| ≤ M * (y - z) at h1
      linarith [(abs_le.mp h1).2]
    have hval_le := laxOleinikValue_le hU₀ hC₁ ht x z
    rw [laxOleinikFunctional_apply] at hval_le
    linarith
  · by_contra! hgt
    let z : ℝ := x - t * deriv f M
    have hxz : (x - z) / t = deriv f M := by
      dsimp only [z]
      have htne : t ≠ 0 := ht.ne'
      field_simp
      ring
    have hgt_v : (x - z) / t < (x - y) / t := by rw [hxz]; exact hgt
    have hyz : y < z := by
      rw [div_lt_div_iff_of_pos_right ht] at hgt_v
      linarith
    have hsl := hL₁_sc.deriv_lt_slope (mem_univ ((x - z) / t)) (mem_univ ((x - y) / t)) hgt_v
      (hL₁_d ((x - z) / t))
    rw [slope_def_field, hxz, hL₁_hi] at hsl
    rw [lt_div_iff₀ (sub_pos.mpr hgt)] at hsl
    have hsub_v : (x - y) / t - deriv f M = (z - y) / t := by rw [← hxz]; ring
    rw [hsub_v] at hsl
    have hmul : t * L₁ ((x - z) / t) + M * (z - y) < t * L₁ ((x - y) / t) := by
      have h1 := mul_lt_mul_of_pos_left hsl ht
      have htne : t ≠ 0 := ht.ne'
      have heq : t * (M * ((z - y) / t)) = M * (z - y) := by field_simp
      rw [mul_sub] at h1
      rw [hxz]
      linarith
    have hU_lip : U₀ z - U₀ y ≤ M * (z - y) := by
      have h1 := hU₀.dist_le_mul z y
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hyz)] at h1
      change |U₀ z - U₀ y| ≤ M * (z - y) at h1
      linarith [(abs_le.mp h1).2]
    have hval_le := laxOleinikValue_le hU₀ hC₁ ht x z
    rw [laxOleinikFunctional_apply] at hval_le
    linarith

/-- For a strictly convex $C^2$ flux `f` that is ALREADY superlinear (`deriv f → ±∞`),
`laxOleinikCanonicalSol f M u₀ t x` coincides identically with
`laxOleinikSol (scalarLegendre f) U₀ t x` for every `t > 0` and `x ∈ ℝ`. -/
theorem laxOleinikCanonicalSol_eq_laxOleinikSol_of_superlinear {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfc : StrictConvexOn ℝ univ f) (hTop : Tendsto (deriv f) atTop atTop)
    (hBot : Tendsto (deriv f) atBot atBot) {M : ℝ} (hM : 0 ≤ M) {u₀ : ℝ → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    laxOleinikCanonicalSol f M u₀ t x =
      laxOleinikSol (scalarLegendre f) (fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s) t x := by
  rw [laxOleinikCanonicalSol_of_pos ht]
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let ft := modifiedSuperlinearFlux f R
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hft2 : ContDiff ℝ 2 ft := contDiff_modifiedSuperlinearFlux hf hR
  have hft1 : ContDiff ℝ 1 ft := hft2.of_le (by norm_num)
  have hft_sc : StrictConvexOn ℝ univ ft := strictConvexOn_modifiedSuperlinearFlux hf hfc hR
  have hft_Top := tendsto_deriv_modifiedSuperlinearFlux_atTop hf hfc hR
  have hft_Bot := tendsto_deriv_modifiedSuperlinearFlux_atBot hf hfc hR
  let Lf := scalarLegendre f
  let Lft := scalarLegendre ft
  have hLf1 : ContDiff ℝ 1 Lf := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hLft1 : ContDiff ℝ 1 Lft := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hLf_sc : StrictConvexOn ℝ univ Lf := strictConvexOn_scalarLegendre hf1 hfc hTop hBot
  have hLft_sc : StrictConvexOn ℝ univ Lft :=
    strictConvexOn_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  obtain ⟨Cf, hCf⟩ := exists_linear_le_scalarLegendre hf1 hfc hTop hBot (M + 1)
  obtain ⟨Cft, hCft⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot (M + 1)
  let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ := lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
  have hsm_f : StrictMono (deriv f) := strictMono_deriv_of_strictConvexOn hf1 hfc
  have hinv_eq : ∀ v ∈ Icc (deriv f (-M)) (deriv f M),
      scalarFluxDerivInv ft v = scalarFluxDerivInv f v := fun v hv ↦ by
    set u := scalarFluxDerivInv f v
    have hu_eq : deriv f u = v := deriv_scalarFluxDerivInv hf1 hTop hBot v
    have hu_mem : u ∈ Icc (-R) R := by
      have h1 : -M ≤ u := hsm_f.le_iff_le.mp (hu_eq ▸ hv.1)
      have h2 : u ≤ M := hsm_f.le_iff_le.mp (hu_eq ▸ hv.2)
      exact ⟨by dsimp only [R]; linarith [le_max_left M 0],
        by dsimp only [R]; linarith [le_max_left M 0]⟩
    have hft_du : deriv ft u = v :=
      (deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hu_mem).trans hu_eq
    have hft_inv := scalarFluxDerivInv_deriv hft1 hft_sc u
    rwa [hft_du] at hft_inv
  have hL_eq : ∀ v ∈ Icc (deriv f (-M)) (deriv f M), Lft v = Lf v := fun v hv ↦ by
    dsimp only [Lft, Lf]
    rw [scalarLegendre_apply, scalarLegendre_apply, hinv_eq v hv]
    set u := scalarFluxDerivInv f v
    have hu_eq : deriv f u = v := deriv_scalarFluxDerivInv hf1 hTop hBot v
    have hu_mem : u ∈ Icc (-R) R := by
      have h1 : -M ≤ u := hsm_f.le_iff_le.mp (hu_eq ▸ hv.1)
      have h2 : u ≤ M := hsm_f.le_iff_le.mp (hu_eq ▸ hv.2)
      exact ⟨by dsimp only [R]; linarith [le_max_left M 0],
        by dsimp only [R]; linarith [le_max_left M 0]⟩
    dsimp only [ft]
    rw [modifiedSuperlinearFlux_eq_of_mem_Icc hu_mem]
  have hLf_hi : deriv Lf (deriv f M) = M := by
    dsimp only [Lf]
    rw [deriv_scalarLegendre hf1 hfc hTop hBot, scalarFluxDerivInv_deriv hf1 hfc]
  have hLf_lo : deriv Lf (deriv f (-M)) = -M := by
    dsimp only [Lf]
    rw [deriv_scalarLegendre hf1 hfc hTop hBot, scalarFluxDerivInv_deriv hf1 hfc]
  have hLft_hi : deriv Lft (deriv f M) = M := by
    have hM_mem : M ∈ Icc (-R) R :=
      ⟨by dsimp only [R]; linarith [le_max_left M 0], by dsimp only [R]; linarith [le_max_left M 0]⟩
    dsimp only [Lft]
    rw [← deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hM_mem,
      deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot, scalarFluxDerivInv_deriv hft1 hft_sc]
  have hLft_lo : deriv Lft (deriv f (-M)) = -M := by
    have hM_mem : -M ∈ Icc (-R) R :=
      ⟨by dsimp only [R]; linarith [le_max_left M 0], by dsimp only [R]; linarith [le_max_left M 0]⟩
    dsimp only [Lft]
    rw [← deriv_modifiedSuperlinearFlux_eq_of_mem_Icc hf hR hM_mem,
      deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot, scalarFluxDerivInv_deriv hft1 hft_sc]
  have hval_eq : laxOleinikValue Lft U₀ t x = laxOleinikValue Lf U₀ t x := by
    let yft := laxOleinikMinArg Lft U₀ t x
    let yf := laxOleinikMinArg Lf U₀ t x
    have hyft_mem := laxOleinikMinArg_mem hLft1.continuous hU₀ hCft ht x
    have hyf_mem := laxOleinikMinArg_mem hLf1.continuous hU₀ hCf ht x
    have hvft := argmin_velocity_mem_Icc_of_superlinear hM hLft1 hLft_sc hLft_hi hLft_lo hCft hU₀
      ht hyft_mem
    have hvf := argmin_velocity_mem_Icc_of_superlinear hM hLf1 hLf_sc hLf_hi hLf_lo hCf hU₀
      ht hyf_mem
    have hle1 : laxOleinikValue Lf U₀ t x ≤ laxOleinikValue Lft U₀ t x := by
      calc laxOleinikValue Lf U₀ t x
          ≤ laxOleinikFunctional Lf U₀ t x yft := laxOleinikValue_le hU₀ hCf ht x yft
        _ = laxOleinikFunctional Lft U₀ t x yft := by
            rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply, hL_eq _ hvft]
        _ = laxOleinikValue Lft U₀ t x := hyft_mem
    have hle2 : laxOleinikValue Lft U₀ t x ≤ laxOleinikValue Lf U₀ t x := by
      calc laxOleinikValue Lft U₀ t x
          ≤ laxOleinikFunctional Lft U₀ t x yf := laxOleinikValue_le hU₀ hCft ht x yf
        _ = laxOleinikFunctional Lf U₀ t x yf := by
            rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply, hL_eq _ hvf]
        _ = laxOleinikValue Lf U₀ t x := hyf_mem
    exact le_antisymm hle2 hle1
  have hargmin_eq : laxOleinikArgmin Lft U₀ t x = laxOleinikArgmin Lf U₀ t x := by
    ext y
    constructor
    · intro hy
      have hv := argmin_velocity_mem_Icc_of_superlinear hM hLft1 hLft_sc hLft_hi hLft_lo hCft hU₀
        ht hy
      rw [mem_laxOleinikArgmin_iff, laxOleinikFunctional_apply, hL_eq _ hv, hval_eq] at hy
      exact hy
    · intro hy
      have hv := argmin_velocity_mem_Icc_of_superlinear hM hLf1 hLf_sc hLf_hi hLf_lo hCf hU₀
        ht hy
      rw [mem_laxOleinikArgmin_iff, laxOleinikFunctional_apply, ← hL_eq _ hv, ← hval_eq] at hy
      exact hy
  have hminarg_eq : laxOleinikMinArg Lft U₀ t x = laxOleinikMinArg Lf U₀ t x := by
    rw [laxOleinikMinArg_def, laxOleinikMinArg_def, hargmin_eq]
  rw [laxOleinikSol_apply, laxOleinikSol_apply, hminarg_eq]
  have hvf := argmin_velocity_mem_Icc_of_superlinear hM hLf1 hLf_sc hLf_hi hLf_lo hCf hU₀ ht
    (laxOleinikMinArg_mem hLf1.continuous hU₀ hCf ht x)
  dsimp only [Lft, Lf]
  rw [deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot,
    deriv_scalarLegendre hf1 hfc hTop hBot, hinv_eq _ hvf]

end MollifiedFlux

end TauCeti.PDE
