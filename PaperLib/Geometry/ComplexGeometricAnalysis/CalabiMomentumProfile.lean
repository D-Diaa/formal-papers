module

public import PaperLib.Geometry.ComplexGeometricAnalysis.CalabiAnsatz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calabi–Hwang–Singer Momentum Profiles and Scalar-Flat Line-Bundle ODEs

In the Calabi momentum construction on the total space of the dual of a polarized Kähler manifold
$(X, L)$ of complex dimension $n$ with constant scalar curvature $\hat{S}_X \ge 0$, a radial
Kähler potential $f : J \to \mathbb{R}$ is parameterized by its momentum variable $\tau = f'(s)$
and momentum profile $\varphi(\tau) = f''(s) = (F''(\tau))^{-1}$, where $F$ is the Legendre
transform $s\tau = f(s) + F(\tau)$. This module develops the canonical momentum-profile ODE
theory extending `PaperLib.Geometry.ComplexGeometricAnalysis.CalabiAnsatz` (with radial fiber-
distance and logarithmic-norm asymptotics in
`PaperLib.Geometry.ComplexGeometricAnalysis.CalabiMomentumAsymptotics`):

1. **Momentum-profile scalar curvature operator and reconstruction**:
   - `Real.momentumScalarCurvature` $S_{n, c}(\varphi)(\tau) = c/\tau - \tau^{-n}
     \frac{d^2}{d\tau^2}(\tau^n \varphi(\tau))$ and its expanded form matching
     $-\bigl(\varphi' + n \varphi/\tau\bigr)' - (n/\tau)\bigl(\varphi' + n \varphi/\tau\bigr) +
     c/\tau$.
   - `Real.momentumCoord`, `Real.exists_potential_of_momentumProfile`: reconstructing a strictly
     convex, strictly increasing potential $f(s) = \int_{s_0}^s G^{-1}(u)\,du$ from any positive
     continuous momentum profile $\varphi$ via $G(\tau) = \int_{\tau_0}^\tau \varphi(u)^{-1}\,du$,
     establishing $f'(s) = G^{-1}(s)$ and $f''(s) = \varphi(f'(s))$ along with the Legendre
     duality relations $F'(\tau) = s$, $F''(\tau) = \varphi(\tau)^{-1}$, and
     $s\tau = f(s) + F(\tau)$.
2. **Hwang–Singer scalar-flat momentum profile, uniqueness, and domain completeness**:
   - `Real.hwangSingerProfile`
     $$\varphi_{n, S}(\tau) = \frac{S}{n(n+1)}\tau - \left(\frac{S}{n} - 1\right)\tau^{1-n}
     + \left(\frac{S}{n+1} - 1\right)\tau^{-n}.$$
   - Boundary conditions $\varphi_{n, S}(1) = 0$, $\varphi_{n, S}'(1) = 1$, exact scalar-flat ODE
     $\frac{d^2}{d\tau^2}(\tau^n \varphi_{n, S}(\tau)) = S \tau^{n-1}$ (equivalently
     $S_{n, S}(\varphi_{n, S})(\tau) = 0$), strict positivity $\varphi_{n, S}(\tau) > 0$ on
     $(1, +\infty)$ for all $n \ge 1$ and $S \ge 0$, and uniqueness on $[1, +\infty)$
     (`Real.eq_hwangSingerProfile_of_ode`).
   - Sharp non-positivity for $S < 0$: $\varphi_{n, S}(\tau) \to -\infty$ as $\tau \to +\infty$
     (`Real.tendsto_hwangSingerProfile_atBot_of_neg`, `Real.exists_hwangSingerProfile_neg_of_neg`).
   - Divergence of $G_{\varphi_{n, S}, \tau_0}(\tau)$ at both $\tau \to 1^+$ (to $-\infty$) and
     $\tau \to +\infty$ (to $+\infty$), yielding global surjectivity
     $G_{\varphi_{n, S}, \tau_0}((1, +\infty)) = \mathbb{R}$.

## Main declarations

- `Real.momentumScalarCurvature`, `Real.momentumScalarCurvature_def`,
  `Real.momentumScalarCurvature_apply`, `Real.momentumScalarCurvature_eq_ricci_trace`.
- `Real.momentumCoord`, `Real.hasDerivAt_momentumCoord`, `Real.strictMonoOn_momentumCoord`,
  `Real.exists_potential_of_momentumProfile`.
- `Real.hwangSingerProfile`, `Real.hwangSingerProfile_def`, `Real.hwangSingerProfile_apply`,
  `Real.hwangSingerProfile_one`, `Real.deriv_hwangSingerProfile_one`,
  `Real.deriv_deriv_mul_hwangSingerProfile`, `Real.momentumScalarCurvature_hwangSingerProfile`,
  `Real.hwangSingerProfile_pos`, `Real.eq_hwangSingerProfile_of_ode`,
  `Real.hwangSingerProfile_zero_eq`, `Real.tendsto_hwangSingerProfile_atBot_of_neg`,
  `Real.exists_hwangSingerProfile_neg_of_neg`.
- `Real.tendsto_momentumCoord_hwangSingerProfile_atTop`,
  `Real.tendsto_momentumCoord_hwangSingerProfile_nhdsGT_one`,
  `Real.image_momentumCoord_hwangSingerProfile_eq_univ`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

section MomentumScalarCurvature

/-- **Momentum-profile scalar curvature operator** for a radial Kähler metric on a line bundle
over an $n$-dimensional base with scalar curvature $c$:
$$S_{n, c}(\varphi)(\tau) = \frac{c}{\tau} - \frac{1}{\tau^n}
\frac{d^2}{d\tau^2}\bigl(\tau^n \varphi(\tau)\bigr).$$ -/
@[expose]
def momentumScalarCurvature (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  c / τ - (τ ^ n)⁻¹ * deriv (deriv (fun u ↦ u ^ n * φ u)) τ

/-- Definitional unfolding of `Real.momentumScalarCurvature`. -/
theorem momentumScalarCurvature_def (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) :
    momentumScalarCurvature n c φ =
      fun τ ↦ c / τ - (τ ^ n)⁻¹ * deriv (deriv (fun u ↦ u ^ n * φ u)) τ := rfl

/-- Pointwise evaluation of `Real.momentumScalarCurvature`. -/
theorem momentumScalarCurvature_apply (n : ℕ) (c : ℝ) (φ : ℝ → ℝ) (τ : ℝ) :
    momentumScalarCurvature n c φ τ =
      c / τ - (τ ^ n)⁻¹ * deriv (deriv (fun u ↦ u ^ n * φ u)) τ := rfl

/-- **Ricci-trace expansion of the momentum scalar curvature**: if $\varphi$ is twice differentiable
near $\tau \neq 0$, then
$$S_{n, c}(\varphi)(\tau) = \frac{c}{\tau} -
\frac{d}{d\tau}\left(\varphi'(\tau) + n\frac{\varphi(\tau)}{\tau}\right)
- \frac{n}{\tau}\left(\varphi'(\tau) + n\frac{\varphi(\tau)}{\tau}\right).$$ -/
theorem momentumScalarCurvature_eq_ricci_trace (n : ℕ) (c : ℝ) {φ : ℝ → ℝ} {τ : ℝ}
    (hτ : τ ≠ 0) (hφ_nhds : ∀ᶠ u in 𝓝 τ, DifferentiableAt ℝ φ u)
    (hdφ : DifferentiableAt ℝ (deriv φ) τ) :
    momentumScalarCurvature n c φ τ =
      c / τ - deriv (fun u ↦ deriv φ u + (n : ℝ) * (φ u / u)) τ -
        ((n : ℝ) / τ) * (deriv φ τ + (n : ℝ) * (φ τ / τ)) := by
  have hφ_at : DifferentiableAt ℝ φ τ := hφ_nhds.self_of_nhds
  have hd1_ev : deriv (fun u ↦ u ^ n * φ u) =ᶠ[𝓝 τ]
      fun u ↦ u ^ n * (deriv φ u + (n : ℝ) * (φ u / u)) := by
    filter_upwards [hφ_nhds, eventually_ne_nhds hτ] with u hu hu0
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ n) ((n : ℝ) * u ^ (n - 1)) u := by
      simpa using hasDerivAt_pow n u
    have hprod := hpow.mul hu.hasDerivAt
    have hprod_d : deriv (fun x ↦ x ^ n * φ x) u =
        (n : ℝ) * u ^ (n - 1) * φ u + u ^ n * deriv φ u := hprod.deriv
    rw [hprod_d]
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hu0]
      ring
  have hg : HasDerivAt (fun u ↦ deriv φ u + (n : ℝ) * (φ u / u))
      (deriv (fun u ↦ deriv φ u + (n : ℝ) * (φ u / u)) τ) τ :=
    (hdφ.add ((hφ_at.div differentiableAt_id hτ).const_mul (n : ℝ))).hasDerivAt
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ n) ((n : ℝ) * τ ^ (n - 1)) τ := by
    simpa using hasDerivAt_pow n τ
  have hd2 : deriv (deriv (fun u ↦ u ^ n * φ u)) τ =
      (n : ℝ) * τ ^ (n - 1) * (deriv φ τ + (n : ℝ) * (φ τ / τ)) +
        τ ^ n * deriv (fun u ↦ deriv φ u + (n : ℝ) * (φ u / u)) τ := by
    rw [hd1_ev.deriv_eq]
    exact (hpow.mul hg).deriv
  rw [momentumScalarCurvature_apply, hd2]
  have hτn : τ ^ n ≠ 0 := pow_ne_zero n hτ
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have hpow_succ : τ ^ (k + 1) = τ ^ k * τ := pow_succ τ k
    have hτk : τ ^ k ≠ 0 := pow_ne_zero k hτ
    field_simp [hτ, hτn, hτk]
    rw [hpow_succ]
    ring

end MomentumScalarCurvature

section MomentumReconstruction

/-- **Momentum coordinate function** $G_{\varphi, \tau_0}(\tau) = \int_{\tau_0}^\tau
\varphi(u)^{-1}\,du$ inverting $\tau = f'(s)$ along a positive momentum profile $\varphi$. -/
@[expose]
def momentumCoord (φ : ℝ → ℝ) (τ₀ τ : ℝ) : ℝ :=
  ∫ u in τ₀..τ, (φ u)⁻¹

/-- Definitional unfolding of `Real.momentumCoord`. -/
theorem momentumCoord_def (φ : ℝ → ℝ) (τ₀ : ℝ) :
    momentumCoord φ τ₀ = fun τ ↦ ∫ u in τ₀..τ, (φ u)⁻¹ := rfl

/-- Pointwise evaluation of `Real.momentumCoord`. -/
theorem momentumCoord_apply (φ : ℝ → ℝ) (τ₀ τ : ℝ) :
    momentumCoord φ τ₀ τ = ∫ u in τ₀..τ, (φ u)⁻¹ := rfl

/-- Normalization at the basepoint: `Real.momentumCoord φ τ₀ τ₀ = 0`. -/
@[simp, grind =]
theorem momentumCoord_self (φ : ℝ → ℝ) (τ₀ : ℝ) : momentumCoord φ τ₀ τ₀ = 0 := by
  simp [momentumCoord_apply]

/-- **Derivative of the momentum coordinate**: on an open convex interval $I$ containing $\tau_0$,
if $\varphi$ is continuous and positive on $I$, then $G'_{\varphi, \tau_0}(\tau) =
\varphi(\tau)^{-1}$ at every $\tau \in I$. -/
theorem hasDerivAt_momentumCoord {φ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hφ_cont : ContinuousOn φ I) (hφ_pos : ∀ τ ∈ I, 0 < φ τ)
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ I) (hτ : τ ∈ I) :
    HasDerivAt (momentumCoord φ τ₀) (φ τ)⁻¹ τ := by
  have hinv_cont : ContinuousOn (fun u ↦ (φ u)⁻¹) I :=
    hφ_cont.inv₀ fun u hu ↦ (hφ_pos u hu).ne'
  have hsub : uIcc τ₀ τ ⊆ I := by
    rw [← segment_eq_uIcc]
    exact hIc.segment_subset hτ₀ hτ
  have hint : IntervalIntegrable (fun u ↦ (φ u)⁻¹) volume τ₀ τ :=
    (hinv_cont.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt (fun u ↦ (φ u)⁻¹) τ := hinv_cont.continuousAt (hI.mem_nhds hτ)
  have hmeas : StronglyMeasurableAtFilter (fun u ↦ (φ u)⁻¹) (𝓝 τ) volume :=
    hinv_cont.stronglyMeasurableAtFilter hI τ hτ
  simpa [momentumCoord_def] using
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- On an open convex interval $I$ where $\varphi$ is continuous and strictly positive, the
momentum coordinate $G_{\varphi, \tau_0}$ is strictly increasing on $I$. -/
theorem strictMonoOn_momentumCoord {φ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hφ_cont : ContinuousOn φ I) (hφ_pos : ∀ τ ∈ I, 0 < φ τ) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ I) :
    StrictMonoOn (momentumCoord φ τ₀) I := by
  have hcont : ContinuousOn (momentumCoord φ τ₀) I := fun τ hτ ↦
    (hasDerivAt_momentumCoord hI hIc hφ_cont hφ_pos hτ₀ hτ).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos hIc hcont fun τ hτ ↦ ?_
  have hτI : τ ∈ I := interior_subset hτ
  rw [(hasDerivAt_momentumCoord hI hIc hφ_cont hφ_pos hτ₀ hτI).deriv]
  exact inv_pos.mpr (hφ_pos τ hτI)

/-- **Momentum-Profile Reconstruction & Legendre Duality**: given a positive continuous momentum
profile $\varphi$ on a nonempty open convex interval $I \subseteq \mathbb{R}$, let $G(\tau) =
\int_{\tau_0}^\tau \varphi(u)^{-1}\,du$ and $J = G(I)$. Then $J$ is an open convex interval and
there exist $f : \mathbb{R} \to \mathbb{R}$ and $F : \mathbb{R} \to \mathbb{R}$ such that:
1. $f$ is strictly convex on $J$, and if $I \subseteq (0, +\infty)$ then $f$ is Calabi
   Kähler-admissible on $J$;
2. for every $s \in J$, $f'(s) \in I$, $G(f'(s)) = s$, and $f''(s) = \varphi(f'(s))$;
3. for every $\tau \in I$, $G(\tau) \in J$, $f'(G(\tau)) = \tau$, $F'(\tau) = G(\tau)$,
   $F''(\tau) = \varphi(\tau)^{-1}$, and the Legendre identity
   $G(\tau) \cdot \tau = f(G(\tau)) + F(\tau)$ holds. -/
theorem exists_potential_of_momentumProfile {φ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : Convex ℝ I) (hφ_cont : ContinuousOn φ I) (hφ_pos : ∀ τ ∈ I, 0 < φ τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ I) :
    let G := momentumCoord φ τ₀
    let J := G '' I
    IsOpen J ∧ Convex ℝ J ∧
      ∃ (f F : ℝ → ℝ),
        StrictConvexOn ℝ J f ∧
        (∀ s ∈ J, deriv f s ∈ I ∧ G (deriv f s) = s ∧ deriv (deriv f) s = φ (deriv f s)) ∧
        (∀ τ ∈ I, G τ ∈ J ∧ deriv f (G τ) = τ ∧ deriv F τ = G τ ∧
          deriv (deriv F) τ = (φ τ)⁻¹ ∧ G τ * τ = f (G τ) + F τ) ∧
        ((∀ τ ∈ I, 0 < τ) → IsCalabiAdmissibleOn f J) := by
  intro G J
  have hG_deriv : ∀ τ ∈ I, HasDerivAt G (φ τ)⁻¹ τ := fun τ hτ ↦
    hasDerivAt_momentumCoord hI hIc hφ_cont hφ_pos hτ₀ hτ
  have hG_cont : ContinuousOn G I := fun τ hτ ↦
    (hG_deriv τ hτ).continuousAt.continuousWithinAt
  have hG_mono : StrictMonoOn G I := strictMonoOn_momentumCoord hI hIc hφ_cont hφ_pos hτ₀
  have hI_conn : IsConnected I := ⟨⟨τ₀, hτ₀⟩, hIc.isPreconnected⟩
  have hJ_conn : IsConnected J := hI_conn.image G hG_cont
  have hJ_conv : Convex ℝ J := hJ_conn.isPreconnected.convex
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨τ, hτ, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI τ hτ
    have hτl : τ - ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]; linarith)
    have hτr : τ + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
    have hlt1 : G (τ - ε / 2) < G τ := hG_mono hτl hτ (by linarith)
    have hlt2 : G τ < G (τ + ε / 2) := hG_mono hτ hτr (by linarith)
    refine Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2) ?_
    intro y ⟨hy1, hy2⟩
    have hsub : Icc (τ - ε / 2) (τ + ε / 2) ⊆ I := by
      intro u ⟨hu1, hu2⟩
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hivt := intermediate_value_Icc (by linarith : τ - ε / 2 ≤ τ + ε / 2) (hG_cont.mono hsub)
    obtain ⟨u, hu, rfl⟩ := hivt ⟨hy1.le, hy2.le⟩
    exact ⟨u, hsub hu, rfl⟩
  let g : ℝ → ℝ := Function.invFunOn G I
  have hg_mem : ∀ s ∈ J, g s ∈ I := fun s ⟨τ, hτ, hs⟩ ↦
    (Function.invFunOn_pos (⟨τ, hτ, hs⟩ : (I ∩ G ⁻¹' {s}).Nonempty)).1
  have hG_g : ∀ s ∈ J, G (g s) = s := fun s ⟨τ, hτ, hs⟩ ↦ Function.invFunOn_eq ⟨τ, hτ, hs⟩
  have hg_G : ∀ τ ∈ I, g (G τ) = τ := fun τ hτ ↦
    hG_mono.injOn (hg_mem (G τ) ⟨τ, hτ, rfl⟩) hτ (hG_g (G τ) ⟨τ, hτ, rfl⟩)
  have hg_mono : StrictMonoOn g J := by
    intro s₁ hs₁ s₂ hs₂ hlt
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hgt
    · exact hlt.ne (by rw [← hG_g s₂ hs₂, ← hG_g s₁ hs₁, heq])
    · have := hG_mono (hg_mem s₂ hs₂) (hg_mem s₁ hs₁) hgt
      rw [hG_g s₂ hs₂, hG_g s₁ hs₁] at this
      exact hlt.not_gt this
  have hg_cont : ContinuousOn g J := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hballI⟩ := Metric.isOpen_iff.mp hI (g s) (hg_mem s hs)
    let η := min (ε / 2) (δ₁ / 2)
    have hη : 0 < η := lt_min (half_pos hε) (half_pos hδ₁)
    have hlI : g s - η ∈ I := hballI (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hrI : g s + η ∈ I := hballI (by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos hη]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hGl : G (g s - η) < s := by
      have h1 := hG_mono hlI (hg_mem s hs) (by linarith)
      rwa [hG_g s hs] at h1
    have hGr : s < G (g s + η) := by
      have h1 := hG_mono (hg_mem s hs) hrI (by linarith)
      rwa [hG_g s hs] at h1
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Ioo_mem_nhds hGl hGr) (hJ_open.mem_nhds hs))
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have ⟨⟨hyl, hyr⟩, hyJ⟩ := hδ_sub hy
    have hgl : g s - η < g y := by
      rw [← hg_G (g s - η) hlI]; exact hg_mono ⟨g s - η, hlI, rfl⟩ hyJ hyl
    have hgr : g y < g s + η := by
      rw [← hg_G (g s + η) hrI]; exact hg_mono hyJ ⟨g s + η, hrI, rfl⟩ hyr
    rw [Real.dist_eq, abs_lt]
    have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    constructor <;> linarith
  have hg_deriv : ∀ s ∈ J, HasDerivAt g (φ (g s)) s := fun s hs ↦ by
    have hτI : g s ∈ I := hg_mem s hs
    have hleft : ∀ᶠ y in 𝓝 s, G (g y) = y := by
      filter_upwards [hJ_open.mem_nhds hs] with y hy using hG_g y hy
    have hinv := HasDerivAt.of_local_left_inverse (hg_cont.continuousAt (hJ_open.mem_nhds hs))
      (hG_deriv (g s) hτI) (inv_pos.mpr (hφ_pos (g s) hτI)).ne' hleft
    simpa [inv_inv] using hinv
  let s₀ : ℝ := G τ₀
  have hs₀ : s₀ ∈ J := ⟨τ₀, hτ₀, rfl⟩
  let f : ℝ → ℝ := fun s ↦ ∫ u in s₀..s, g u
  let F : ℝ → ℝ := fun τ ↦ G τ * τ - f (G τ)
  have hf_deriv : ∀ s ∈ J, HasDerivAt f (g s) s := fun s hs ↦ by
    have hsub : uIcc s₀ s ⊆ J := by
      rw [← segment_eq_uIcc]; exact hJ_conv.segment_subset hs₀ hs
    exact intervalIntegral.integral_hasDerivAt_right ((hg_cont.mono hsub).intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter hJ_open s hs)
      (hg_cont.continuousAt (hJ_open.mem_nhds hs))
  have hf_deriv_eq : ∀ s ∈ J, deriv f s = g s := fun s hs ↦ (hf_deriv s hs).deriv
  have hf_deriv2 : ∀ s ∈ J, HasDerivAt (deriv f) (φ (g s)) s := fun s hs ↦ by
    have hev : deriv f =ᶠ[𝓝 s] g := by
      filter_upwards [hJ_open.mem_nhds hs] with y hy using hf_deriv_eq y hy
    exact (hg_deriv s hs).congr_of_eventuallyEq hev
  have hf_convex : StrictConvexOn ℝ J f := by
    refine strictConvexOn_of_deriv2_pos hJ_conv (fun s hs ↦
      (hf_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    have hsJ : s ∈ J := interior_subset hs
    change 0 < deriv (deriv f) s
    rw [(hf_deriv2 s hsJ).deriv]
    exact hφ_pos (g s) (hg_mem s hsJ)
  have hF_deriv : ∀ τ ∈ I, HasDerivAt F (G τ) τ := fun τ hτ ↦ by
    have hG_at := hG_deriv τ hτ
    have hf_comp : HasDerivAt (fun u ↦ f (G u)) (g (G τ) * (φ τ)⁻¹) τ :=
      (hf_deriv (G τ) ⟨τ, hτ, rfl⟩).comp τ hG_at
    rw [hg_G τ hτ] at hf_comp
    have hprod : HasDerivAt (fun u ↦ G u * u) ((φ τ)⁻¹ * τ + G τ * 1) τ :=
      hG_at.mul (hasDerivAt_id τ)
    have hsub := hprod.sub hf_comp
    have hsimp : (φ τ)⁻¹ * τ + G τ * 1 - τ * (φ τ)⁻¹ = G τ := by ring
    exact hsimp ▸ hsub
  refine ⟨hJ_open, hJ_conv, f, F, hf_convex, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hf_deriv_eq s hs]; exact hg_mem s hs
    · rw [hf_deriv_eq s hs]; exact hG_g s hs
    · rw [(hf_deriv2 s hs).deriv, hf_deriv_eq s hs]
  · intro τ hτ
    have hGτJ : G τ ∈ J := ⟨τ, hτ, rfl⟩
    refine ⟨hGτJ, ?_, (hF_deriv τ hτ).deriv, ?_, ?_⟩
    · rw [hf_deriv_eq (G τ) hGτJ, hg_G τ hτ]
    · have hev : deriv F =ᶠ[𝓝 τ] G := by
        filter_upwards [hI.mem_nhds hτ] with u hu using (hF_deriv u hu).deriv
      rw [hev.deriv_eq, (hG_deriv τ hτ).deriv]
    · simp only [F]; ring
  · intro hIpos
    refine ⟨fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt,
      fun s hs ↦ (hf_deriv2 s hs).differentiableAt.differentiableWithinAt, fun s hs ↦ ?_⟩
    rw [hf_deriv_eq s hs, (hf_deriv2 s hs).deriv]
    exact ⟨hIpos (g s) (hg_mem s hs), hφ_pos (g s) (hg_mem s hs)⟩

end MomentumReconstruction

section HwangSingerProfile

/-- **Hwang–Singer scalar-flat momentum profile** for an $n$-dimensional cscK base $(X, \theta)$
with constant scalar curvature $S = \hat{S}_X$:
$$\varphi_{n, S}(\tau) = \frac{S}{n(n+1)}\tau - \left(\frac{S}{n} - 1\right)\tau^{1-n}
+ \left(\frac{S}{n+1} - 1\right)\tau^{-n}.$$ -/
@[expose]
def hwangSingerProfile (n : ℕ) (S τ : ℝ) : ℝ :=
  (S / ((n : ℝ) * ((n : ℝ) + 1))) * τ - (S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) +
    (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ))

/-- Definitional unfolding of `Real.hwangSingerProfile`. -/
theorem hwangSingerProfile_def (n : ℕ) (S : ℝ) :
    hwangSingerProfile n S = fun τ ↦
      (S / ((n : ℝ) * ((n : ℝ) + 1))) * τ - (S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) +
        (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ)) := rfl

/-- Pointwise evaluation of `Real.hwangSingerProfile`. -/
theorem hwangSingerProfile_apply (n : ℕ) (S τ : ℝ) :
    hwangSingerProfile n S τ =
      (S / ((n : ℝ) * ((n : ℝ) + 1))) * τ - (S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) +
        (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ)) := rfl

/-- Specialization of `Real.hwangSingerProfile` to the scalar-flat base $S = 0$:
$\varphi_{n, 0}(\tau) = \tau^{1-n} - \tau^{-n}$. -/
theorem hwangSingerProfile_zero_eq (n : ℕ) (τ : ℝ) :
    hwangSingerProfile n 0 τ = τ ^ (1 - (n : ℤ)) - τ ^ (-(n : ℤ)) := by
  simp [hwangSingerProfile_apply, sub_eq_add_neg]

/-- Polynomial numerator identity for $\tau \neq 0$:
$$\tau^n \varphi_{n, S}(\tau) = \frac{S}{n(n+1)}\tau^{n+1} - \left(\frac{S}{n} - 1\right)\tau
+ \left(\frac{S}{n+1} - 1\right).$$ -/
theorem mul_hwangSingerProfile_eq (n : ℕ) (S : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    τ ^ n * hwangSingerProfile n S τ =
      (S / ((n : ℝ) * ((n : ℝ) + 1))) * τ ^ (n + 1) - (S / (n : ℝ) - 1) * τ +
        (S / ((n : ℝ) + 1) - 1) := by
  rw [hwangSingerProfile_apply]
  have h1 : τ ^ n * τ ^ (1 - (n : ℤ)) = τ := by
    rw [← zpow_natCast τ n, ← zpow_add₀ hτ]
    have : ((n : ℤ) + (1 - (n : ℤ))) = 1 := by ring
    rw [this, zpow_one]
  have h2 : τ ^ n * τ ^ (-(n : ℤ)) = 1 := by
    rw [← zpow_natCast τ n, ← zpow_add₀ hτ]
    simp
  have h3 : τ ^ n * τ = τ ^ (n + 1) := by rw [pow_succ]
  calc
    τ ^ n * ((S / ((n : ℝ) * ((n : ℝ) + 1))) * τ - (S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) +
        (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ)))
      = (S / ((n : ℝ) * ((n : ℝ) + 1))) * (τ ^ n * τ) -
          (S / (n : ℝ) - 1) * (τ ^ n * τ ^ (1 - (n : ℤ))) +
          (S / ((n : ℝ) + 1) - 1) * (τ ^ n * τ ^ (-(n : ℤ))) := by ring
    _ = (S / ((n : ℝ) * ((n : ℝ) + 1))) * τ ^ (n + 1) - (S / (n : ℝ) - 1) * τ +
          (S / ((n : ℝ) + 1) - 1) := by rw [h3, h1, h2, mul_one]

/-- First boundary condition at $\tau = 1$: $\varphi_{n, S}(1) = 0$ for all $n \ge 1$ and $S \in
\mathbb{R}$. -/
theorem hwangSingerProfile_one {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    hwangSingerProfile n S 1 = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hwangSingerProfile_apply, one_zpow, one_zpow]
  field_simp [hn0, hn1]
  ring

/-- First derivative of $\tau^n \varphi_{n, S}(\tau)$ for $n \ge 1$ and $\tau \neq 0$:
$$\frac{d}{d\tau}\bigl(\tau^n \varphi_{n, S}(\tau)\bigr) = \frac{S}{n}(\tau^n - 1) + 1.$$ -/
theorem hasDerivAt_mul_hwangSingerProfile {n : ℕ} (hn : 1 ≤ n) (S : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun u ↦ u ^ n * hwangSingerProfile n S u)
      ((S / (n : ℝ)) * (τ ^ n - 1) + 1) τ := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hev : (fun u ↦ u ^ n * hwangSingerProfile n S u) =ᶠ[𝓝 τ]
      fun u ↦ (S / ((n : ℝ) * ((n : ℝ) + 1))) * u ^ (n + 1) - (S / (n : ℝ) - 1) * u +
        (S / ((n : ℝ) + 1) - 1) := by
    filter_upwards [eventually_ne_nhds hτ] with u hu using mul_hwangSingerProfile_eq n S hu
  have hp1 : HasDerivAt (fun u : ℝ ↦ (S / ((n : ℝ) * ((n : ℝ) + 1))) * u ^ (n + 1))
      ((S / ((n : ℝ) * ((n : ℝ) + 1))) * (((n + 1 : ℕ) : ℝ) * τ ^ n)) τ := by
    simpa using (hasDerivAt_pow (n + 1) τ).const_mul (S / ((n : ℝ) * ((n : ℝ) + 1)))
  have hp2 : HasDerivAt (fun u : ℝ ↦ (S / (n : ℝ) - 1) * u) ((S / (n : ℝ) - 1) * 1) τ :=
    (hasDerivAt_id τ).const_mul (S / (n : ℝ) - 1)
  have hpoly := (hp1.sub hp2).add_const (S / ((n : ℝ) + 1) - 1)
  have hval : (S / ((n : ℝ) * ((n : ℝ) + 1))) * (((n + 1 : ℕ) : ℝ) * τ ^ n) -
      (S / (n : ℝ) - 1) * 1 = (S / (n : ℝ)) * (τ ^ n - 1) + 1 := by
    push_cast; field_simp [hn0, hn1]; ring
  exact (hval ▸ hpoly).congr_of_eventuallyEq hev

/-- Second derivative of $\tau^n \varphi_{n, S}(\tau)$ for $n \ge 1$ and $\tau \neq 0$:
$$\frac{d^2}{d\tau^2}\bigl(\tau^n \varphi_{n, S}(\tau)\bigr) = S \tau^{n-1}.$$ -/
theorem hasDerivAt_deriv_mul_hwangSingerProfile {n : ℕ} (hn : 1 ≤ n) (S : ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) :
    HasDerivAt (deriv (fun u ↦ u ^ n * hwangSingerProfile n S u)) (S * τ ^ (n - 1)) τ := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hev : deriv (fun u ↦ u ^ n * hwangSingerProfile n S u) =ᶠ[𝓝 τ]
      fun u ↦ (S / (n : ℝ)) * (u ^ n - 1) + 1 := by
    filter_upwards [eventually_ne_nhds hτ] with u hu using
      (hasDerivAt_mul_hwangSingerProfile hn S hu).deriv
  have hd := (((hasDerivAt_pow n τ).sub_const 1).const_mul (S / (n : ℝ))).add_const 1
  have hval : (S / (n : ℝ)) * ((n : ℝ) * τ ^ (n - 1)) = S * τ ^ (n - 1) := by
    field_simp [hn0]
  exact (hval ▸ hd).congr_of_eventuallyEq hev

/-- Pointwise second-derivative scalar-flat ODE:
$$\frac{d^2}{d\tau^2}\bigl(\tau^n \varphi_{n, S}(\tau)\bigr) = S \tau^{n-1}.$$ -/
theorem deriv_deriv_mul_hwangSingerProfile {n : ℕ} (hn : 1 ≤ n) (S : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    deriv (deriv (fun u ↦ u ^ n * hwangSingerProfile n S u)) τ = S * τ ^ (n - 1) :=
  (hasDerivAt_deriv_mul_hwangSingerProfile hn S hτ).deriv

/-- **Scalar-flatness of the Hwang–Singer momentum profile**:
$S_{n, S}(\varphi_{n, S})(\tau) = 0$ for every $n \ge 1$, $S \in \mathbb{R}$, and $\tau \neq 0$. -/
theorem momentumScalarCurvature_hwangSingerProfile {n : ℕ} (hn : 1 ≤ n) (S : ℝ) {τ : ℝ}
    (hτ : τ ≠ 0) :
    momentumScalarCurvature n S (hwangSingerProfile n S) τ = 0 := by
  rw [momentumScalarCurvature_apply, deriv_deriv_mul_hwangSingerProfile hn S hτ]
  rcases n with _ | k
  · omega
  · simp only [Nat.add_sub_cancel, pow_succ]
    have hτk : τ ^ k ≠ 0 := pow_ne_zero k hτ
    field_simp [hτ, hτk]
    ring

/-- Differentiability of `Real.hwangSingerProfile` away from $0$. -/
theorem hasDerivAt_hwangSingerProfile (n : ℕ) (S : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (hwangSingerProfile n S)
      (S / ((n : ℝ) * ((n : ℝ) + 1)) -
        (S / (n : ℝ) - 1) * ((1 - (n : ℤ) : ℤ) : ℝ) * τ ^ ((1 - (n : ℤ)) - 1) +
        (S / ((n : ℝ) + 1) - 1) * ((-(n : ℤ) : ℤ) : ℝ) * τ ^ (-(n : ℤ) - 1)) τ := by
  rw [hwangSingerProfile_def]
  have h1 := (hasDerivAt_id τ).const_mul (S / ((n : ℝ) * ((n : ℝ) + 1)))
  have h2 := (hasDerivAt_zpow (1 - (n : ℤ)) τ (Or.inl hτ)).const_mul (S / (n : ℝ) - 1)
  have h3 := (hasDerivAt_zpow (-(n : ℤ)) τ (Or.inl hτ)).const_mul (S / ((n : ℝ) + 1) - 1)
  have hcomb := (h1.sub h2).add h3
  have hval : S / ((n : ℝ) * ((n : ℝ) + 1)) * 1 -
      (S / (n : ℝ) - 1) * (↑(1 - (n : ℤ)) * τ ^ (1 - (n : ℤ) - 1)) +
      (S / ((n : ℝ) + 1) - 1) * (↑(-(n : ℤ)) * τ ^ (-(n : ℤ) - 1)) =
      S / ((n : ℝ) * ((n : ℝ) + 1)) -
        (S / (n : ℝ) - 1) * (↑(1 - (n : ℤ)) : ℝ) * τ ^ (1 - (n : ℤ) - 1) +
        (S / ((n : ℝ) + 1) - 1) * (↑(-(n : ℤ)) : ℝ) * τ ^ (-(n : ℤ) - 1) := by ring
  exact hval ▸ hcomb

/-- Second boundary condition at $\tau = 1$: $\varphi'_{n, S}(1) = 1$ for all $n \ge 1$ and
$S \in \mathbb{R}$. -/
theorem deriv_hwangSingerProfile_one {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    deriv (hwangSingerProfile n S) 1 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [(hasDerivAt_hwangSingerProfile n S one_ne_zero).deriv, one_zpow, one_zpow]
  push_cast
  field_simp [hn0, hn1]
  ring

/-- Continuity of `Real.hwangSingerProfile` on $(0, +\infty)$. -/
theorem continuousOn_hwangSingerProfile (n : ℕ) (S : ℝ) :
    ContinuousOn (hwangSingerProfile n S) (Ioi 0) := fun _ hτ ↦
  (hasDerivAt_hwangSingerProfile n S hτ.ne').continuousAt.continuousWithinAt

/-- Lower bound $\tau^n \varphi_{n, S}(\tau) \ge \tau - 1$ for all $n \ge 1$, $S \ge 0$, and
$\tau \ge 1$. -/
theorem sub_one_le_mul_hwangSingerProfile {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    τ - 1 ≤ τ ^ n * hwangSingerProfile n S τ := by
  let H : ℝ → ℝ := fun u ↦ u ^ n * hwangSingerProfile n S u - (u - 1)
  have hH1 : H 1 = 0 := by
    change (1 : ℝ) ^ n * hwangSingerProfile n S 1 - (1 - 1) = 0
    rw [hwangSingerProfile_one hn S]; ring
  have hH_mono : MonotoneOn H (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
      exact ((hasDerivAt_mul_hwangSingerProfile hn S hu0).sub
        ((hasDerivAt_id u).sub_const 1)).continuousAt.continuousWithinAt
    · intro u hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one (interior_subset hu)).ne'
      exact ((hasDerivAt_mul_hwangSingerProfile hn S hu0).sub
        ((hasDerivAt_id u).sub_const 1)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : 1 ≤ u := interior_subset hu
      have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu1).ne'
      have hd : HasDerivAt H ((S / (n : ℝ)) * (u ^ n - 1) + 1 - 1) u :=
        (hasDerivAt_mul_hwangSingerProfile hn S hu0).sub ((hasDerivAt_id u).sub_const 1)
      rw [hd.deriv]
      have hpow : 1 ≤ u ^ n := one_le_pow₀ hu1
      have h1 : 0 ≤ S / (n : ℝ) * (u ^ n - 1) :=
        mul_nonneg (div_nonneg hS (Nat.cast_nonneg n)) (sub_nonneg.mpr hpow)
      linarith
  have hge : H 1 ≤ H τ := hH_mono (le_refl 1) hτ hτ
  rw [hH1] at hge
  linarith

/-- **Global strict positivity on $(1, +\infty)$**: for all $n \ge 1$, $S \ge 0$, and $\tau > 1$,
$\varphi_{n, S}(\tau) > 0$. -/
theorem hwangSingerProfile_pos {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S) {τ : ℝ} (hτ : 1 < τ) :
    0 < hwangSingerProfile n S τ := by
  have hmul : 0 < τ ^ n * hwangSingerProfile n S τ :=
    lt_of_lt_of_le (sub_pos.mpr hτ) (sub_one_le_mul_hwangSingerProfile hn hS hτ.le)
  have hpow : 0 < τ ^ n := pow_pos (lt_trans zero_lt_one hτ) n
  exact pos_of_mul_pos_right hmul hpow.le

/-- **Sharpness witness for $\hat{S}_X \ge 0$**: if $n \ge 1$ and $S < 0$, then
$\varphi_{n, S}(\tau)$ becomes strictly negative for sufficiently large $\tau > 1$ (so no complete
metric on all of $L^{-1}$ arises on $(1, +\infty)$ from `Real.hwangSingerProfile`). -/
theorem exists_hwangSingerProfile_neg_of_neg {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : S < 0) :
    ∃ τ : ℝ, 1 < τ ∧ hwangSingerProfile n S τ < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  let a : ℝ := (-S) / ((n : ℝ) * ((n : ℝ) + 1))
  have ha_pos : 0 < a := div_pos (neg_pos.mpr hS) hden_pos
  let B : ℝ := |S / (n : ℝ) - 1| + |S / ((n : ℝ) + 1) - 1|
  let τ : ℝ := max 2 ((B + 1) / a)
  have hτ1 : 1 < τ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hτ0 : 0 < τ := lt_trans zero_lt_one hτ1
  refine ⟨τ, hτ1, ?_⟩
  rw [hwangSingerProfile_apply]
  have hz1 : τ ^ (1 - (n : ℤ)) ≤ 1 := by
    have hexp : 1 - (n : ℤ) ≤ 0 := by omega
    exact zpow_le_one_of_nonpos₀ hτ1.le hexp
  have hz1_pos : 0 ≤ τ ^ (1 - (n : ℤ)) := (zpow_pos hτ0 _).le
  have hz2 : τ ^ (-(n : ℤ)) ≤ 1 := by
    have hexp : -(n : ℤ) ≤ 0 := by omega
    exact zpow_le_one_of_nonpos₀ hτ1.le hexp
  have hz2_pos : 0 ≤ τ ^ (-(n : ℤ)) := (zpow_pos hτ0 _).le
  have hb1 : -(S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) ≤ |S / (n : ℝ) - 1| := by
    calc
      -(S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ))
        ≤ |-(S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ))| := le_abs_self _
      _ = |S / (n : ℝ) - 1| * τ ^ (1 - (n : ℤ)) := by
          rw [abs_mul, abs_neg, abs_of_nonneg hz1_pos]
      _ ≤ |S / (n : ℝ) - 1| * 1 := mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
      _ = |S / (n : ℝ) - 1| := mul_one _
  have hb2 : (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ)) ≤ |S / ((n : ℝ) + 1) - 1| := by
    calc
      (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ))
        ≤ |(S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ))| := le_abs_self _
      _ = |S / ((n : ℝ) + 1) - 1| * τ ^ (-(n : ℤ)) := by
          rw [abs_mul, abs_of_nonneg hz2_pos]
      _ ≤ |S / ((n : ℝ) + 1) - 1| * 1 := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
      _ = |S / ((n : ℝ) + 1) - 1| := mul_one _
  have hmain : (S / ((n : ℝ) * ((n : ℝ) + 1))) * τ = -(a * τ) := by
    simp only [a]; ring
  have haτ : B + 1 ≤ a * τ := by
    have hle : (B + 1) / a ≤ τ := le_max_right _ _
    have := mul_le_mul_of_nonneg_left hle ha_pos.le
    rwa [mul_div_cancel₀ _ ha_pos.ne'] at this
  linarith

/-- Exact linear-growth limit for all $n \ge 1$ and $S \in \mathbb{R}$:
$\varphi_{n, S}(\tau) / \tau \to \frac{S}{n(n+1)}$ as $\tau \to +\infty$. -/
theorem tendsto_hwangSingerProfile_div_atTop {n : ℕ} (hn : 1 ≤ n) (S : ℝ) :
    Tendsto (fun τ ↦ hwangSingerProfile n S τ / τ) atTop
      (𝓝 (S / ((n : ℝ) * ((n : ℝ) + 1)))) := by
  have hev : (fun τ ↦ hwangSingerProfile n S τ / τ) =ᶠ[atTop]
      fun τ ↦ S / ((n : ℝ) * ((n : ℝ) + 1)) - (S / (n : ℝ) - 1) * (τ ^ n)⁻¹ +
        (S / ((n : ℝ) + 1) - 1) * (τ ^ (n + 1))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hτ0 : τ ≠ 0 := hτ.ne'
    have h1 : τ ^ (1 - (n : ℤ)) / τ = (τ ^ n)⁻¹ := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hτ0]
      have : (1 - (n : ℤ)) + (-1 : ℤ) = -(n : ℤ) := by ring
      rw [this, zpow_neg, zpow_natCast]
    have h2 : τ ^ (-(n : ℤ)) / τ = (τ ^ (n + 1))⁻¹ := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hτ0]
      have : -(n : ℤ) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, zpow_neg, zpow_natCast]
    rw [hwangSingerProfile_apply]
    calc
      ((S / ((n : ℝ) * ((n : ℝ) + 1))) * τ - (S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) +
          (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ))) / τ
        = (S / ((n : ℝ) * ((n : ℝ) + 1))) * (τ / τ) -
            (S / (n : ℝ) - 1) * (τ ^ (1 - (n : ℤ)) / τ) +
            (S / ((n : ℝ) + 1) - 1) * (τ ^ (-(n : ℤ)) / τ) := by ring
      _ = S / ((n : ℝ) * ((n : ℝ) + 1)) - (S / (n : ℝ) - 1) * (τ ^ n)⁻¹ +
            (S / ((n : ℝ) + 1) - 1) * (τ ^ (n + 1))⁻¹ := by
          rw [div_self hτ0, mul_one, h1, h2]
  have ht1 : Tendsto (fun τ : ℝ ↦ (τ ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.pos_iff_ne_zero.mp hn))
  have ht2 : Tendsto (fun τ : ℝ ↦ (τ ^ (n + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (Nat.succ_ne_zero n))
  have hlim : Tendsto (fun τ : ℝ ↦ S / ((n : ℝ) * ((n : ℝ) + 1)) -
      (S / (n : ℝ) - 1) * (τ ^ n)⁻¹ + (S / ((n : ℝ) + 1) - 1) * (τ ^ (n + 1))⁻¹)
      atTop (𝓝 (S / ((n : ℝ) * ((n : ℝ) + 1)) - (S / (n : ℝ) - 1) * 0 +
        (S / ((n : ℝ) + 1) - 1) * 0)) :=
    (tendsto_const_nhds.sub (ht1.const_mul _)).add (ht2.const_mul _)
  simp only [mul_zero, sub_zero, add_zero] at hlim
  exact hlim.congr' hev.symm

/-- Linear-regime upper bound on $\varphi_{n, S}(\tau)$ ($n \ge 1$, $S \ge 0$, $\tau \ge 1$):
$\varphi_{n, S}(\tau) \le \bigl(\frac{S}{n(n+1)} + 1\bigr) \tau$. -/
theorem hwangSingerProfile_le_linear {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S) {τ : ℝ}
    (hτ : 1 ≤ τ) :
    hwangSingerProfile n S τ ≤ (S / ((n : ℝ) * ((n : ℝ) + 1)) + 1) * τ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have h1 : τ ^ (1 - (n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hτ (by omega)
  have h2 : τ ^ (-(n : ℤ)) ≤ τ ^ (1 - (n : ℤ)) :=
    zpow_le_zpow_right₀ hτ (by omega)
  have h2_pos : 0 ≤ τ ^ (-(n : ℤ)) := (zpow_pos hτ_pos _).le
  have hdiff : τ ^ (1 - (n : ℤ)) - τ ^ (-(n : ℤ)) ≤ 1 := by linarith
  have hS_term :
      (S / ((n : ℝ) + 1)) * τ ^ (-(n : ℤ)) ≤ (S / (n : ℝ)) * τ ^ (1 - (n : ℤ)) := by
    have hcoeff : S / ((n : ℝ) + 1) ≤ S / (n : ℝ) :=
      div_le_div_of_nonneg_left hS hn_pos (by linarith)
    calc
      (S / ((n : ℝ) + 1)) * τ ^ (-(n : ℤ))
        ≤ (S / (n : ℝ)) * τ ^ (-(n : ℤ)) := mul_le_mul_of_nonneg_right hcoeff h2_pos
      _ ≤ (S / (n : ℝ)) * τ ^ (1 - (n : ℤ)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hS hn_pos.le)
  rw [hwangSingerProfile_apply]
  nlinarith

/-- Near-boundary linear upper bound: for $n \ge 1$, $S \ge 0$, and $\tau \in [1, 2]$,
$\varphi_{n, S}(\tau) \le C (\tau - 1)$ with explicit constant
$C = \frac{S}{n} 2^n + 1$. -/
theorem hwangSingerProfile_le_mul_sub_one {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S)
    {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 2) :
    hwangSingerProfile n S τ ≤ ((S / (n : ℝ)) * (2 : ℝ) ^ n + 1) * (τ - 1) := by
  have hpow1 : 1 ≤ τ ^ n := one_le_pow₀ hτ1
  let C : ℝ := (S / (n : ℝ)) * (2 : ℝ) ^ n + 1
  have hbound : τ ^ n * hwangSingerProfile n S τ ≤ C * (τ - 1) := by
    let H : ℝ → ℝ := fun u ↦ C * (u - 1) - u ^ n * hwangSingerProfile n S u
    have hH1 : H 1 = 0 := by
      change C * (1 - 1) - (1 : ℝ) ^ n * hwangSingerProfile n S 1 = 0
      rw [hwangSingerProfile_one hn S]; ring
    have hH_mono : MonotoneOn H (Icc 1 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2) ?_ ?_ ?_
      · intro u hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu.1).ne'
        exact ((((hasDerivAt_id u).sub_const 1).const_mul C).sub
          (hasDerivAt_mul_hwangSingerProfile hn S hu0)).continuousAt.continuousWithinAt
      · intro u hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one (interior_subset hu).1).ne'
        exact ((((hasDerivAt_id u).sub_const 1).const_mul C).sub
          (hasDerivAt_mul_hwangSingerProfile hn S hu0)).differentiableAt.differentiableWithinAt
      · intro u hu
        have huI : u ∈ Icc 1 2 := interior_subset hu
        have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one huI.1).ne'
        have hd : HasDerivAt H (C * 1 - ((S / (n : ℝ)) * (u ^ n - 1) + 1)) u :=
          (((hasDerivAt_id u).sub_const 1).const_mul C).sub
            (hasDerivAt_mul_hwangSingerProfile hn S hu0)
        rw [hd.deriv]
        have hu_pow : u ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith [huI.1]) huI.2 n
        have hS_le : (S / (n : ℝ)) * (u ^ n - 1) ≤ (S / (n : ℝ)) * (2 : ℝ) ^ n := by
          have hSn : 0 ≤ S / (n : ℝ) := div_nonneg hS (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_left (by linarith) hSn
        simp only [C]; linarith
    have hle : H 1 ≤ H τ := hH_mono ⟨le_refl 1, by norm_num⟩ ⟨hτ1, hτ2⟩ hτ1
    rw [hH1] at hle
    linarith
  have hφ_nn : 0 ≤ hwangSingerProfile n S τ := by
    rcases eq_or_lt_of_le hτ1 with rfl | hgt
    · rw [hwangSingerProfile_one hn S]
    · exact (hwangSingerProfile_pos hn hS hgt).le
  calc
    hwangSingerProfile n S τ = 1 * hwangSingerProfile n S τ := (one_mul _).symm
    _ ≤ τ ^ n * hwangSingerProfile n S τ := mul_le_mul_of_nonneg_right hpow1 hφ_nn
    _ ≤ C * (τ - 1) := hbound

/-- Divergence of the momentum coordinate at the infinite end:
$G_{\varphi_{n, S}, \tau_0}(\tau) \to +\infty$ as $\tau \to +\infty$ for all $n \ge 1$, $S \ge 0$,
and $\tau_0 > 1$. -/
theorem tendsto_momentumCoord_hwangSingerProfile_atTop {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S)
    {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    Tendsto (momentumCoord (hwangSingerProfile n S) τ₀) atTop atTop := by
  let M : ℝ := S / ((n : ℝ) * ((n : ℝ) + 1)) + 1
  have hM_pos : 0 < M := by positivity
  have hlower : ∀ τ : ℝ, τ₀ ≤ τ →
      M⁻¹ * (Real.log τ - Real.log τ₀) ≤ momentumCoord (hwangSingerProfile n S) τ₀ τ := by
    intro τ hτ
    have hτ₀_pos : 0 < τ₀ := lt_trans zero_lt_one hτ₀
    have hcont1 : ContinuousOn (fun u ↦ (M * u)⁻¹) (uIcc τ₀ τ) := by
      refine (continuousOn_const.mul continuousOn_id).inv₀ fun u hu ↦ ?_
      rw [uIcc_of_le hτ] at hu
      exact (mul_pos hM_pos (lt_of_lt_of_le hτ₀_pos hu.1)).ne'
    have hcont2 : ContinuousOn (fun u ↦ (hwangSingerProfile n S u)⁻¹) (uIcc τ₀ τ) := by
      refine (continuousOn_hwangSingerProfile n S).mono (fun u hu ↦ ?_) |>.inv₀ fun u hu ↦ ?_
      · rw [uIcc_of_le hτ] at hu; exact lt_of_lt_of_le hτ₀_pos hu.1
      · rw [uIcc_of_le hτ] at hu
        exact (hwangSingerProfile_pos hn hS (lt_of_lt_of_le hτ₀ hu.1)).ne'
    have hle : ∀ u ∈ Icc τ₀ τ, (M * u)⁻¹ ≤ (hwangSingerProfile n S u)⁻¹ := fun u hu ↦ by
      have hu1 : 1 < u := lt_of_lt_of_le hτ₀ hu.1
      exact inv_anti₀ (hwangSingerProfile_pos hn hS hu1)
        (hwangSingerProfile_le_linear hn hS hu1.le)
    have hint := intervalIntegral.integral_mono_on hτ (hcont1.intervalIntegrable (μ := volume))
      (hcont2.intervalIntegrable (μ := volume)) hle
    have hcalc : ∫ u in τ₀..τ, (M * u)⁻¹ = M⁻¹ * (Real.log τ - Real.log τ₀) := by
      have hderiv : ∀ u ∈ uIcc τ₀ τ, HasDerivAt (fun x ↦ M⁻¹ * Real.log x) (M * u)⁻¹ u := by
        intro u hu
        rw [uIcc_of_le hτ] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hτ₀_pos hu.1
        have hd := (Real.hasDerivAt_log hu_pos.ne').const_mul M⁻¹
        have hval : M⁻¹ * u⁻¹ = (M * u)⁻¹ := by rw [mul_inv_rev, mul_comm]
        exact hval ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable]
      ring
    rw [hcalc] at hint
    exact hint
  have hlog : Tendsto (fun τ : ℝ ↦ M⁻¹ * (Real.log τ - Real.log τ₀)) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds).const_mul_atTop' (inv_pos.mpr hM_pos)
  exact tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop τ₀] with τ hτ using hlower τ hτ) hlog

/-- Divergence of the momentum coordinate at the zero-section boundary $\tau \to 1^+$:
$G_{\varphi_{n, S}, \tau_0}(\tau) \to -\infty$ as $\tau \to 1^+$ for all $n \ge 1$, $S \ge 0$,
and $\tau_0 > 1$. -/
theorem tendsto_momentumCoord_hwangSingerProfile_nhdsGT_one {n : ℕ} (hn : 1 ≤ n) {S : ℝ}
    (hS : 0 ≤ S) {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    Tendsto (momentumCoord (hwangSingerProfile n S) τ₀) (𝓝[>] 1) atBot := by
  let τ₁ : ℝ := min τ₀ 2
  have hτ₁_gt : 1 < τ₁ := lt_min hτ₀ one_lt_two
  have hτ₁_le2 : τ₁ ≤ 2 := min_le_right _ _
  have hτ₁_le0 : τ₁ ≤ τ₀ := min_le_left _ _
  let C : ℝ := (S / (n : ℝ)) * (2 : ℝ) ^ n + 1
  have hC_pos : 0 < C := by positivity
  have hupper : ∀ τ : ℝ, 1 < τ → τ ≤ τ₁ →
      momentumCoord (hwangSingerProfile n S) τ₀ τ ≤
        momentumCoord (hwangSingerProfile n S) τ₀ τ₁ +
          C⁻¹ * (Real.log (τ - 1) - Real.log (τ₁ - 1)) := by
    intro τ hτ1 hτ_le
    have hcont_inv : ContinuousOn (fun u ↦ (hwangSingerProfile n S u)⁻¹) (Ioi 1) :=
      ((continuousOn_hwangSingerProfile n S).mono (fun _ hu ↦ lt_trans zero_lt_one hu)).inv₀
        fun _ hu ↦ (hwangSingerProfile_pos hn hS hu).ne'
    have hsub1 : uIcc τ₀ τ₁ ⊆ Ioi 1 := by
      rw [uIcc_comm, uIcc_of_le hτ₁_le0]; exact fun u hu ↦ lt_of_lt_of_le hτ₁_gt hu.1
    have hsub2 : uIcc τ₁ τ ⊆ Ioi 1 := by
      rw [uIcc_comm, uIcc_of_le hτ_le]; exact fun u hu ↦ lt_of_lt_of_le hτ1 hu.1
    have hsplit : momentumCoord (hwangSingerProfile n S) τ₀ τ =
        momentumCoord (hwangSingerProfile n S) τ₀ τ₁ -
          ∫ u in τ..τ₁, (hwangSingerProfile n S u)⁻¹ := by
      rw [momentumCoord_apply, momentumCoord_apply,
        ← intervalIntegral.integral_add_adjacent_intervals
          ((hcont_inv.mono hsub1).intervalIntegrable (μ := volume))
          ((hcont_inv.mono hsub2).intervalIntegrable (μ := volume)),
        intervalIntegral.integral_symm τ₁ τ]
      ring
    have hcontC : ContinuousOn (fun u ↦ (C * (u - 1))⁻¹) (uIcc τ τ₁) := by
      refine (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).inv₀ fun u hu ↦ ?_
      rw [uIcc_of_le hτ_le] at hu
      exact (mul_pos hC_pos (sub_pos.mpr (lt_of_lt_of_le hτ1 hu.1))).ne'
    have hle_on : ∀ u ∈ Icc τ τ₁, (C * (u - 1))⁻¹ ≤ (hwangSingerProfile n S u)⁻¹ := fun u hu ↦ by
      have hu1 : 1 < u := lt_of_lt_of_le hτ1 hu.1
      have hu2 : u ≤ 2 := le_trans hu.2 hτ₁_le2
      exact inv_anti₀ (hwangSingerProfile_pos hn hS hu1)
        (hwangSingerProfile_le_mul_sub_one hn hS hu1.le hu2)
    have hsub3 : uIcc τ τ₁ ⊆ Ioi 1 := by
      rw [uIcc_of_le hτ_le]; exact fun u hu ↦ lt_of_lt_of_le hτ1 hu.1
    have hint := intervalIntegral.integral_mono_on hτ_le (hcontC.intervalIntegrable (μ := volume))
      ((hcont_inv.mono hsub3).intervalIntegrable (μ := volume)) hle_on
    have hcalc : ∫ u in τ..τ₁, (C * (u - 1))⁻¹ =
        C⁻¹ * (Real.log (τ₁ - 1) - Real.log (τ - 1)) := by
      have hderiv : ∀ u ∈ uIcc τ τ₁,
          HasDerivAt (fun x ↦ C⁻¹ * Real.log (x - 1)) (C * (u - 1))⁻¹ u := by
        intro u hu
        rw [uIcc_of_le hτ_le] at hu
        have hu1 : 0 < u - 1 := sub_pos.mpr (lt_of_lt_of_le hτ1 hu.1)
        have hd := ((Real.hasDerivAt_log hu1.ne').comp u
          ((hasDerivAt_id u).sub_const 1)).const_mul C⁻¹
        have hval : C⁻¹ * ((u - 1)⁻¹ * 1) = (C * (u - 1))⁻¹ := by
          rw [mul_one, mul_inv_rev, mul_comm]
        exact hval ▸ hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontC.intervalIntegrable]
      ring
    rw [hcalc] at hint
    rw [hsplit]
    linarith
  have hlog : Tendsto (fun τ : ℝ ↦
      momentumCoord (hwangSingerProfile n S) τ₀ τ₁ +
        C⁻¹ * (Real.log (τ - 1) - Real.log (τ₁ - 1))) (𝓝[>] 1) atBot := by
    have hsub_tend : Tendsto (fun τ : ℝ ↦ τ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous (fun τ : ℝ ↦ τ - 1) := continuous_id.sub continuous_const
        simpa using (this.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ using sub_pos.mpr hτ
    have hlog0 : Tendsto (fun τ : ℝ ↦ Real.log (τ - 1)) (𝓝[>] 1) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hsub_tend
    have hshift : Tendsto (fun τ : ℝ ↦ Real.log (τ - 1) - Real.log (τ₁ - 1)) (𝓝[>] 1) atBot :=
      hlog0.atBot_add tendsto_const_nhds
    have hmul : Tendsto (fun τ : ℝ ↦ C⁻¹ * (Real.log (τ - 1) - Real.log (τ₁ - 1)))
        (𝓝[>] 1) atBot := Tendsto.const_mul_atBot (inv_pos.mpr hC_pos) hshift
    exact tendsto_const_nhds.add_atBot hmul
  refine tendsto_atBot_mono' (𝓝[>] 1) ?_ hlog
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hτ₁_gt)] with τ hτ1 hτlt
  exact hupper τ hτ1 hτlt.le

/-- **Global surjectivity of the Hwang–Singer momentum coordinate**: for all $n \ge 1$, $S \ge 0$,
and $\tau_0 > 1$, $G_{\varphi_{n, S}, \tau_0}((1, +\infty)) = \mathbb{R}$, so the reconstructed
Calabi potential $f$ is globally defined and Calabi Kähler-admissible on all of $\mathbb{R}$. -/
theorem image_momentumCoord_hwangSingerProfile_eq_univ {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : 0 ≤ S)
    {τ₀ : ℝ} (hτ₀ : 1 < τ₀) :
    momentumCoord (hwangSingerProfile n S) τ₀ '' Ioi 1 = Set.univ := by
  let G := momentumCoord (hwangSingerProfile n S) τ₀
  have hcont : ContinuousOn G (Ioi 1) := fun τ hτ ↦
    (hasDerivAt_momentumCoord isOpen_Ioi (convex_Ioi 1)
      ((continuousOn_hwangSingerProfile n S).mono fun _ hu ↦ lt_trans zero_lt_one hu)
      (fun _ hu ↦ hwangSingerProfile_pos hn hS hu) hτ₀ hτ).continuousAt.continuousWithinAt
  ext s
  simp only [mem_univ, iff_true]
  have htop := (tendsto_momentumCoord_hwangSingerProfile_atTop hn hS hτ₀).eventually
    (eventually_gt_atTop s)
  obtain ⟨b, hgb, hb1⟩ := (htop.and (eventually_gt_atTop (1 : ℝ))).exists
  have hbot := (tendsto_momentumCoord_hwangSingerProfile_nhdsGT_one hn hS hτ₀).eventually
    (eventually_lt_atBot s)
  obtain ⟨a, ⟨hga, ha1⟩, hab⟩ :=
    ((hbot.and self_mem_nhdsWithin).and (nhdsWithin_le_nhds (Iio_mem_nhds hb1))).exists
  have hsub : Icc a b ⊆ Ioi 1 := fun u hu ↦ lt_of_lt_of_le ha1 hu.1
  have hivt := intermediate_value_Icc hab.le (hcont.mono hsub)
  obtain ⟨τ, hτ, rfl⟩ := hivt ⟨hga.le, hgb.le⟩
  exact ⟨τ, hsub hτ, rfl⟩

/-- **Divergence to $-\infty$ for negative base scalar curvature**: when $n \ge 1$ and $S < 0$,
$\lim_{\tau \to +\infty} \varphi_{n, S}(\tau) = -\infty$. -/
theorem tendsto_hwangSingerProfile_atBot_of_neg {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS : S < 0) :
    Tendsto (hwangSingerProfile n S) atTop atBot := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := by positivity
  let c : ℝ := S / ((n : ℝ) * ((n : ℝ) + 1))
  have hc_neg : c < 0 := div_neg_of_neg_of_pos hS hden_pos
  let B : ℝ := |S / (n : ℝ) - 1| + |S / ((n : ℝ) + 1) - 1|
  have hupper : ∀ τ : ℝ, 1 ≤ τ → hwangSingerProfile n S τ ≤ c * τ + B := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
    have hz1 : τ ^ (1 - (n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hτ (by omega)
    have hz1_nn : 0 ≤ τ ^ (1 - (n : ℤ)) := (zpow_pos hτ0 _).le
    have hz2 : τ ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hτ (by omega)
    have hz2_nn : 0 ≤ τ ^ (-(n : ℤ)) := (zpow_pos hτ0 _).le
    have hb1 : -(S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ)) ≤ |S / (n : ℝ) - 1| := by
      calc
        -(S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ))
          ≤ |-(S / (n : ℝ) - 1) * τ ^ (1 - (n : ℤ))| := le_abs_self _
        _ = |S / (n : ℝ) - 1| * τ ^ (1 - (n : ℤ)) := by
            rw [abs_mul, abs_neg, abs_of_nonneg hz1_nn]
        _ ≤ |S / (n : ℝ) - 1| * 1 := mul_le_mul_of_nonneg_left hz1 (abs_nonneg _)
        _ = |S / (n : ℝ) - 1| := mul_one _
    have hb2 : (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ)) ≤ |S / ((n : ℝ) + 1) - 1| := by
      calc
        (S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ))
          ≤ |(S / ((n : ℝ) + 1) - 1) * τ ^ (-(n : ℤ))| := le_abs_self _
        _ = |S / ((n : ℝ) + 1) - 1| * τ ^ (-(n : ℤ)) := by
            rw [abs_mul, abs_of_nonneg hz2_nn]
        _ ≤ |S / ((n : ℝ) + 1) - 1| * 1 := mul_le_mul_of_nonneg_left hz2 (abs_nonneg _)
        _ = |S / ((n : ℝ) + 1) - 1| := mul_one _
    rw [hwangSingerProfile_apply]
    simp only [c, B]
    linarith
  have hlin : Tendsto (fun τ : ℝ ↦ c * τ + B) atTop atBot :=
    (Tendsto.const_mul_atTop_of_neg hc_neg tendsto_id).atBot_add tendsto_const_nhds
  exact tendsto_atBot_mono' atTop
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ using hupper τ hτ) hlin

/-- **ODE Uniqueness of the Hwang–Singer momentum profile**: any function $\psi : \mathbb{R} \to
\mathbb{R}$ that is differentiable on $[1, +\infty)$ with continuous first derivative of
$\tau \mapsto \tau^n \psi(\tau)$ on $[1, +\infty)$, satisfies $\psi(1) = 0$ and $\psi'(1) = 1$,
and solves $\frac{d^2}{d\tau^2}(\tau^n \psi(\tau)) = S \tau^{n-1}$ on $(1, +\infty)$ agrees
identically with `Real.hwangSingerProfile n S` on $[1, +\infty)$. -/
theorem eq_hwangSingerProfile_of_ode {n : ℕ} (hn : 1 ≤ n) (S : ℝ) {ψ : ℝ → ℝ}
    (hψ1 : ψ 1 = 0) (hdψ1 : HasDerivAt ψ 1 1)
    (hdiff1 : ∀ τ ≥ 1, DifferentiableAt ℝ ψ τ)
    (hcont_d : ContinuousOn (deriv (fun u ↦ u ^ n * ψ u)) (Ici 1))
    (hdiff2 : ∀ τ > 1, DifferentiableAt ℝ (deriv (fun u ↦ u ^ n * ψ u)) τ)
    (hode : ∀ τ > 1, deriv (deriv (fun u ↦ u ^ n * ψ u)) τ = S * τ ^ (n - 1)) :
    ∀ τ ≥ 1, ψ τ = hwangSingerProfile n S τ := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let P : ℝ → ℝ := fun u ↦ u ^ n * ψ u
  let R : ℝ → ℝ := fun u ↦ deriv P u - ((S / (n : ℝ)) * (u ^ n - 1) + 1)
  have hP_d1 : deriv P 1 = 1 := by
    have hd := (hasDerivAt_pow n (1 : ℝ)).mul hdψ1
    have hval : (n : ℝ) * (1 : ℝ) ^ (n - 1) * ψ 1 + (1 : ℝ) ^ n * 1 = 1 := by
      rw [hψ1]; ring
    exact (hval ▸ hd).deriv
  have hR1 : R 1 = 0 := by simp [R, hP_d1]
  have hR_cont : ContinuousOn R (Ici 1) :=
    hcont_d.sub
      (((continuousOn_pow n).sub continuousOn_const).const_mul _ |>.add continuousOn_const)
  have hR_deriv : ∀ u > 1, HasDerivAt R 0 u := by
    intro u hu
    have hd_poly : HasDerivAt (fun v ↦ (S / (n : ℝ)) * (v ^ n - 1) + 1) (S * u ^ (n - 1)) u := by
      have h1 := (((hasDerivAt_pow n u).sub_const 1).const_mul (S / (n : ℝ))).add_const 1
      have hval : (S / (n : ℝ)) * ((n : ℝ) * u ^ (n - 1)) = S * u ^ (n - 1) := by
        field_simp [hn0]
      exact hval ▸ h1
    have hdP2 : HasDerivAt (deriv P) (S * u ^ (n - 1)) u :=
      hode u hu ▸ (hdiff2 u hu).hasDerivAt
    exact (hdP2.sub hd_poly).congr_deriv (sub_self _)
  have hR_zero : ∀ u ≥ 1, R u = 0 := by
    have hmono1 : MonotoneOn R (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hR_cont ?_ ?_
      · intro u hu; rw [interior_Ici] at hu
        exact (hR_deriv u hu).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Ici] at hu
        rw [(hR_deriv u hu).deriv]
    have hmono2 : MonotoneOn (-R) (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hR_cont.neg ?_ ?_
      · intro u hu; rw [interior_Ici] at hu
        exact (hR_deriv u hu).neg.differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Ici] at hu
        have hd : HasDerivAt (-R) (-0) u := (hR_deriv u hu).neg
        rw [hd.deriv]; norm_num
    intro u hu
    have hge : R 1 ≤ R u := hmono1 (le_refl 1) hu hu
    have hle : (-R) 1 ≤ (-R) u := hmono2 (le_refl 1) hu hu
    simp only [Pi.neg_apply, hR1, neg_zero] at hge hle
    linarith
  let Q : ℝ → ℝ := fun u ↦ P u - u ^ n * hwangSingerProfile n S u
  have hQ1 : Q 1 = 0 := by
    dsimp only [Q, P]
    rw [hψ1, hwangSingerProfile_one hn S, mul_zero, sub_self]
  have hQ_deriv : ∀ u ≥ 1, HasDerivAt Q 0 u := by
    intro u hu
    have hu0 : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu).ne'
    have hP_diff : DifferentiableAt ℝ P u := (differentiableAt_pow n).mul (hdiff1 u hu)
    have hdP : HasDerivAt P ((S / (n : ℝ)) * (u ^ n - 1) + 1) u := by
      have heq : deriv P u = (S / (n : ℝ)) * (u ^ n - 1) + 1 := sub_eq_zero.mp (hR_zero u hu)
      exact heq ▸ hP_diff.hasDerivAt
    exact (hdP.sub (hasDerivAt_mul_hwangSingerProfile hn S hu0)).congr_deriv (sub_self _)
  have hQ_cont : ContinuousOn Q (Ici 1) := fun u hu ↦
    (hQ_deriv u hu).continuousAt.continuousWithinAt
  have hQ_mono1 : MonotoneOn Q (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hQ_cont ?_ ?_
    · intro u hu
      exact (hQ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hQ_deriv u (interior_subset hu)).deriv]
  have hQ_mono2 : MonotoneOn (-Q) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hQ_cont.neg ?_ ?_
    · intro u hu
      exact (hQ_deriv u (interior_subset hu)).neg.differentiableAt.differentiableWithinAt
    · intro u hu
      have hd : HasDerivAt (-Q) (-0) u := (hQ_deriv u (interior_subset hu)).neg
      rw [hd.deriv]; norm_num
  intro τ hτ
  have hge : Q 1 ≤ Q τ := hQ_mono1 (le_refl 1) hτ hτ
  have hle : (-Q) 1 ≤ (-Q) τ := hQ_mono2 (le_refl 1) hτ hτ
  simp only [Pi.neg_apply, hQ1, neg_zero] at hge hle
  have hQτ : τ ^ n * ψ τ - τ ^ n * hwangSingerProfile n S τ = 0 := le_antisymm (by linarith) hge
  have hpow_ne : τ ^ n ≠ 0 := pow_ne_zero n (lt_of_lt_of_le zero_lt_one hτ).ne'
  exact mul_left_cancel₀ hpow_ne (sub_eq_zero.mp hQτ)

end HwangSingerProfile

end Real
