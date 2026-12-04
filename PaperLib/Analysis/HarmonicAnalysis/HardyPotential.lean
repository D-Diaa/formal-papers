module

public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Hardy–Leray Inverse-Square Potential, Oscillating Radial Modes, and Punctured Nonexistence

On a finite-dimensional real inner product space $E$ of dimension $n = \dim_{\mathbb{R}} E$, the
inverse-square Hardy–Leray operator $-\Delta - \mu \|x\|^{-2}$ exhibits a sharp spectral and
maximum-principle threshold at the optimal Hardy constant $\mu^*(E) = (n - 2)^2 / 4$.

For $\mu \le (n - 2)^2 / 4$, the radial power $x \mapsto \|x\|^{-(n - 2)/2}$ is a smooth positive
supersolution of $-\Delta u \ge (\mu / \|x\|^2) u$ on $E \setminus \{0\}$. Conversely, when
$n \ge 2$ and $\mu > (n - 2)^2 / 4$, separating radial variables with exponent $-(n - 2)/2$ and
oscillation frequency $\omega = \sqrt{\mu - (n - 2)^2 / 4} > 0$ produces the exact radial
eigenmodes
\[
  \phi_{\mu, \theta}(x)
  = \|x\|^{-(n - 2)/2} \sin\bigl(\omega \ln \|x\| + \theta\bigr)
  \qquad (x \neq 0),
\]
solving $-\Delta \phi_{\mu, \theta}(x) = (\mu / \|x\|^2) \phi_{\mu, \theta}(x)$ on
$E \setminus \{0\}$. Restricting $\phi_{\mu, \theta}$ to an arbitrarily small positive nodal
annulus $\{x \in E : r_1 < \|x\| < r_2\}$ inside any punctured neighborhood $D \setminus \{0\}$ of
the origin and comparing against a candidate positive supersolution via the strong maximum
principle yields nonexistence of positive supersolutions for all $\mu > (n - 2)^2 / 4$.

## Main declarations

* `InnerProductSpace.hardyCriticalConstant`: the optimal Hardy–Leray constant
  $(\dim_{\mathbb{R}} E - 2)^2 / 4$ on a real inner product space $E$.
* `InnerProductSpace.hardyOscillatingMode`: the radial oscillating mode
  $\|x\|^{-(n - 2)/2} \sin(\sqrt{\mu - \mu^*(E)} \ln \|x\| + \theta)$ ($x \neq 0$, $0$ at $0$).
* `InnerProductSpace.ContDiffAt.laplacian_hardyOscillatingMode`: exact radial PDE identity
  $-\Delta \phi_{\mu, \theta}(x) = (\mu / \|x\|^2) \phi_{\mu, \theta}(x)$ away from the origin.
* `InnerProductSpace.not_exists_pos_hardy_supersolution_punctured_ball`: nonexistence of $C^2$
  positive supersolutions of $-\Delta u \ge (\mu / \|x\|^2) u$ on $B(0, R) \setminus \{0\}$ when
  $\dim_{\mathbb{R}} E \ge 2$ and $\mu > \mu^*(E)$.
* `InnerProductSpace.not_exists_pos_hardy_supersolution_punctured_nhd`: nonexistence of $C^2$
  positive supersolutions of $-\Delta u \ge (\mu / \|x\|^2) u + f$ ($f \ge 0$)
  on $D \setminus \{0\}$ for any open neighborhood $D$ of $0$.
* `InnerProductSpace.eq_zero_on_of_nonneg_hardy_supersolution_punctured`: triviality of any
  nonnegative $C^2$ supersolution on a connected punctured neighborhood $D \setminus \{0\}$.
* `InnerProductSpace.exists_pos_hardy_supersolution_compl_zero_of_le`: sharpness witness showing
  $x \mapsto \|x\|^{-(n - 2)/2}$ is a positive $C^2$ supersolution on $E \setminus \{0\}$ for every
  $\mu \le \mu^*(E)$.
-/

public section

noncomputable section

open Filter Laplacian Metric Set
open scoped ContDiff Topology

namespace InnerProductSpace

/-! ### 1. Critical Hardy Constant and Oscillating Radial Eigenmodes -/

section HardyDefs

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The critical Hardy–Leray constant $(\dim_{\mathbb{R}} E - 2)^2 / 4$ on a real inner product
space $E$. -/
def hardyCriticalConstant : ℝ :=
  ((Module.finrank ℝ E : ℝ) - 2) ^ 2 / 4

theorem hardyCriticalConstant_def :
    hardyCriticalConstant E = ((Module.finrank ℝ E : ℝ) - 2) ^ 2 / 4 := by
  rw [hardyCriticalConstant]

theorem hardyCriticalConstant_nonneg : 0 ≤ hardyCriticalConstant E := by
  rw [hardyCriticalConstant]
  positivity

theorem hardyCriticalConstant_pos (hdim : Module.finrank ℝ E ≠ 2) :
    0 < hardyCriticalConstant E := by
  rw [hardyCriticalConstant]
  have hne : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    intro h
    apply hdim
    have h2 : (Module.finrank ℝ E : ℝ) = (2 : ℕ) := by push_cast; linarith
    exact Nat.cast_injective h2
  positivity

@[simp]
theorem hardyCriticalConstant_euclideanSpace_fin (N : ℕ) :
    hardyCriticalConstant (EuclideanSpace ℝ (Fin N)) = ((N : ℝ) - 2) ^ 2 / 4 := by
  rw [hardyCriticalConstant, finrank_euclideanSpace_fin]

/-- The radial Hardy–Leray oscillating mode
$\phi_{\mu, \theta}(x) = \|x\|^{-(\dim_{\mathbb{R}} E - 2)/2}
\sin(\sqrt{\mu - \mu^*(E)} \ln \|x\| + \theta)$ for $x \neq 0$, extended by $0$ at the origin. -/
def hardyOscillatingMode (μ θ : ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0
  else ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2) / 2) *
    Real.sin (Real.sqrt (μ - hardyCriticalConstant E) * Real.log ‖x‖ + θ)

theorem hardyOscillatingMode_def (μ θ : ℝ) (x : E) :
    hardyOscillatingMode E μ θ x =
      if ‖x‖ = 0 then 0
      else ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2) / 2) *
        Real.sin (Real.sqrt (μ - hardyCriticalConstant E) * Real.log ‖x‖ + θ) := by
  rw [hardyOscillatingMode]

@[simp, grind =]
theorem hardyOscillatingMode_zero (μ θ : ℝ) :
    hardyOscillatingMode E μ θ (0 : E) = 0 := by
  simp [hardyOscillatingMode]

theorem hardyOscillatingMode_of_ne_zero (μ θ : ℝ) {x : E} (hx : x ≠ 0) :
    hardyOscillatingMode E μ θ x =
      ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2) / 2) *
        Real.sin (Real.sqrt (μ - hardyCriticalConstant E) * Real.log ‖x‖ + θ) := by
  simp [hardyOscillatingMode, hx]

end HardyDefs

/-! ### 2. Exact Radial Laplacian Identity for Oscillating Hardy Modes -/

section HardyRadialPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def radialOscProfile (α freq θ r : ℝ) : ℝ :=
  r ^ (-α) * Real.sin (freq * Real.log r + θ)

private noncomputable def radialOscProfileDeriv (α freq θ r : ℝ) : ℝ :=
  (-α * Real.sin (freq * Real.log r + θ) + freq * Real.cos (freq * Real.log r + θ)) * r ^ (-α - 1)

private noncomputable def radialOscProfileDeriv2 (α freq θ r : ℝ) : ℝ :=
  ((α * (α + 1) - freq ^ 2) * Real.sin (freq * Real.log r + θ) -
    (2 * α + 1) * freq * Real.cos (freq * Real.log r + θ)) * r ^ (-α - 2)

private lemma hasDerivAt_radialOscProfile (α freq θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialOscProfile α freq θ) (radialOscProfileDeriv α freq θ r) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (-α)) (-α * r ^ (-α - 1)) r := by
    simpa using Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr0)
  have hlog : HasDerivAt (fun t : ℝ ↦ freq * Real.log t + θ) (freq * r⁻¹) r := by
    simpa using ((Real.hasDerivAt_log hr0).const_mul freq).add_const θ
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * Real.log t + θ))
      (Real.cos (freq * Real.log r + θ) * (freq * r⁻¹)) r :=
    (Real.hasDerivAt_sin _).comp r hlog
  have hmul := hp.mul hsin
  refine hmul.congr_deriv ?_
  have hrpow1 : r ^ (-α) * r⁻¹ = r ^ (-α - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_neg_one]
  dsimp [radialOscProfileDeriv]
  calc -α * r ^ (-α - 1) * Real.sin (freq * Real.log r + θ) +
          r ^ (-α) * (Real.cos (freq * Real.log r + θ) * (freq * r⁻¹))
      = -α * r ^ (-α - 1) * Real.sin (freq * Real.log r + θ) +
          freq * Real.cos (freq * Real.log r + θ) * (r ^ (-α) * r⁻¹) := by ring
    _ = (-α * Real.sin (freq * Real.log r + θ) + freq * Real.cos (freq * Real.log r + θ)) *
          r ^ (-α - 1) := by
        rw [hrpow1]; ring

private lemma hasDerivAt_radialOscProfileDeriv (α freq θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialOscProfileDeriv α freq θ) (radialOscProfileDeriv2 α freq θ r) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ freq * Real.log t + θ) (freq * r⁻¹) r := by
    simpa using ((Real.hasDerivAt_log hr0).const_mul freq).add_const θ
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (freq * Real.log t + θ))
      (Real.cos (freq * Real.log r + θ) * (freq * r⁻¹)) r :=
    (Real.hasDerivAt_sin _).comp r hlog
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (freq * Real.log t + θ))
      (-Real.sin (freq * Real.log r + θ) * (freq * r⁻¹)) r :=
    (Real.hasDerivAt_cos _).comp r hlog
  have htrig : HasDerivAt
      (fun t : ℝ ↦ -α * Real.sin (freq * Real.log t + θ) + freq * Real.cos (freq * Real.log t + θ))
      (-α * (Real.cos (freq * Real.log r + θ) * (freq * r⁻¹)) +
        freq * (-Real.sin (freq * Real.log r + θ) * (freq * r⁻¹))) r :=
    (hsin.const_mul (-α)).add (hcos.const_mul freq)
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ (-α - 1)) ((-α - 1) * r ^ (-α - 1 - 1)) r := by
    simpa using Real.hasDerivAt_rpow_const (p := -α - 1) (Or.inl hr0)
  have hmul := htrig.mul hp
  refine hmul.congr_deriv ?_
  have hrpow1 : r ^ (-α - 1) * r⁻¹ = r ^ (-α - 2) := by
    rw [show -α - 2 = (-α - 1) + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one]
  have hrpow2 : r ^ (-α - 1 - 1) = r ^ (-α - 2) := by
    congr 1; ring
  dsimp [radialOscProfileDeriv2]
  rw [hrpow2]
  calc (-α * (Real.cos (freq * Real.log r + θ) * (freq * r⁻¹)) +
          freq * (-Real.sin (freq * Real.log r + θ) * (freq * r⁻¹))) * r ^ (-α - 1) +
        (-α * Real.sin (freq * Real.log r + θ) + freq * Real.cos (freq * Real.log r + θ)) *
          ((-α - 1) * r ^ (-α - 2))
      = (-α * freq * Real.cos (freq * Real.log r + θ) -
            freq ^ 2 * Real.sin (freq * Real.log r + θ)) * (r ^ (-α - 1) * r⁻¹) +
          (-α * Real.sin (freq * Real.log r + θ) + freq * Real.cos (freq * Real.log r + θ)) *
            ((-α - 1) * r ^ (-α - 2)) := by ring
    _ = ((α * (α + 1) - freq ^ 2) * Real.sin (freq * Real.log r + θ) -
          (2 * α + 1) * freq * Real.cos (freq * Real.log r + θ)) * r ^ (-α - 2) := by
        rw [hrpow1]; ring

private lemma contDiffAt_radialOscProfile (α freq θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (radialOscProfile α freq θ) r := by
  have hr0 : r ≠ 0 := hr.ne'
  have hp : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-α)) r :=
    (contDiffAt_id (n := 2) (x := r)).rpow_const_of_ne hr0
  have hlog : ContDiffAt ℝ 2 (fun t : ℝ ↦ freq * Real.log t + θ) r :=
    (contDiffAt_const.mul ((Real.contDiffAt_log (n := 2)).mpr hr0)).add contDiffAt_const
  exact hp.mul (Real.contDiff_sin.contDiffAt.comp r hlog)

/-- **Exact radial PDE identity for oscillating Hardy modes**: when $x \neq 0$ and
$\mu > (\dim_{\mathbb{R}} E - 2)^2 / 4$, the function $\phi_{\mu, \theta} =
\mathrm{hardyOscillatingMode}\;E\;\mu\;\theta$ is $C^2$ at $x$ and satisfies
$-\Delta \phi_{\mu, \theta}(x) = (\mu / \|x\|^2) \phi_{\mu, \theta}(x)$. -/
theorem ContDiffAt.laplacian_hardyOscillatingMode {μ θ : ℝ}
    (hμ : hardyCriticalConstant E < μ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (hardyOscillatingMode E μ θ) x ∧
      -Δ (hardyOscillatingMode E μ θ) x = (μ / ‖x‖ ^ 2) * hardyOscillatingMode E μ θ x := by
  set α : ℝ := ((Module.finrank ℝ E : ℝ) - 2) / 2
  set freq : ℝ := Real.sqrt (μ - hardyCriticalConstant E)
  have hsub_pos : 0 < μ - hardyCriticalConstant E := sub_pos.mpr hμ
  have hfreq_sq : freq ^ 2 = μ - hardyCriticalConstant E := Real.sq_sqrt hsub_pos.le
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF : ContDiffAt ℝ 2 (radialOscProfile α freq θ) ‖x‖ :=
    contDiffAt_radialOscProfile α freq θ hr
  have heq : hardyOscillatingMode E μ θ =ᶠ[𝓝 x] fun y : E ↦ radialOscProfile α freq θ ‖y‖ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [hardyOscillatingMode_of_ne_zero E μ θ hy]
    dsimp [radialOscProfile, α, freq]
    congr 2
    ring
  have hcd : ContDiffAt ℝ 2 (hardyOscillatingMode E μ θ) x :=
    (hF.comp x (contDiffAt_norm ℝ hx)).congr_of_eventuallyEq heq
  refine ⟨hcd, ?_⟩
  rw [(laplacian_congr_nhds heq).eq_of_nhds, hF.laplacian_comp_norm hx]
  have hd1 : deriv (radialOscProfile α freq θ) ‖x‖ = radialOscProfileDeriv α freq θ ‖x‖ :=
    (hasDerivAt_radialOscProfile α freq θ hr).deriv
  have hd2 : deriv (deriv (radialOscProfile α freq θ)) ‖x‖ =
      radialOscProfileDeriv2 α freq θ ‖x‖ := by
    have hev : deriv (radialOscProfile α freq θ) =ᶠ[𝓝 ‖x‖] radialOscProfileDeriv α freq θ := by
      filter_upwards [eventually_gt_nhds hr] with t ht
      exact (hasDerivAt_radialOscProfile α freq θ ht).deriv
    rw [hev.deriv_eq]
    exact (hasDerivAt_radialOscProfileDeriv α freq θ hr).deriv
  rw [hd1, hd2]
  dsimp [radialOscProfileDeriv, radialOscProfileDeriv2]
  rw [hardyOscillatingMode_of_ne_zero E μ θ hx]
  have hrpow_div : ‖x‖ ^ (-α - 1) / ‖x‖ = ‖x‖ ^ (-α - 2) := by
    rw [div_eq_mul_inv, show -α - 2 = (-α - 1) + (-1) by ring, Real.rpow_add hr,
      Real.rpow_neg_one]
  have hrpow_sq : ‖x‖ ^ (-α - 2) = (‖x‖ ^ 2)⁻¹ * ‖x‖ ^ (-α) := by
    rw [show -α - 2 = (-2 : ℝ) + (-α) by ring, Real.rpow_add hr, Real.rpow_neg hr.le,
      Real.rpow_two]
  have hdim_rel : (Module.finrank ℝ E : ℝ) - 1 = 2 * α + 1 := by
    dsimp [α]; ring
  have hμ_rel : α ^ 2 + freq ^ 2 = μ := by
    rw [hfreq_sq, hardyCriticalConstant]
    dsimp [α]; ring
  calc -(((α * (α + 1) - freq ^ 2) * Real.sin (freq * Real.log ‖x‖ + θ) -
          (2 * α + 1) * freq * Real.cos (freq * Real.log ‖x‖ + θ)) * ‖x‖ ^ (-α - 2) +
          ((Module.finrank ℝ E : ℝ) - 1) *
            ((-α * Real.sin (freq * Real.log ‖x‖ + θ) + freq * Real.cos (freq * Real.log ‖x‖ + θ)) *
              ‖x‖ ^ (-α - 1)) / ‖x‖)
      = -(((α * (α + 1) - freq ^ 2) * Real.sin (freq * Real.log ‖x‖ + θ) -
          (2 * α + 1) * freq * Real.cos (freq * Real.log ‖x‖ + θ)) * ‖x‖ ^ (-α - 2) +
          ((Module.finrank ℝ E : ℝ) - 1) *
            ((-α * Real.sin (freq * Real.log ‖x‖ + θ) + freq * Real.cos (freq * Real.log ‖x‖ + θ)) *
              (‖x‖ ^ (-α - 1) / ‖x‖))) := by ring
    _ = (α ^ 2 + freq ^ 2) * Real.sin (freq * Real.log ‖x‖ + θ) * ‖x‖ ^ (-α - 2) := by
        rw [hrpow_div, hdim_rel]
        ring
    _ = μ * Real.sin (freq * Real.log ‖x‖ + θ) * ((‖x‖ ^ 2)⁻¹ * ‖x‖ ^ (-α)) := by
        rw [hμ_rel, hrpow_sq]
    _ = (μ / ‖x‖ ^ 2) *
          (‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - 2) / 2) *
            Real.sin (Real.sqrt (μ - hardyCriticalConstant E) * Real.log ‖x‖ + θ)) := by
        have hα_neg : -((Module.finrank ℝ E : ℝ) - 2) / 2 = -α := by
          dsimp [α]; ring
        rw [hα_neg, div_eq_mul_inv]
        ring

end HardyRadialPDE

/-! ### 3. Supercritical Nonexistence and Subcritical Sharpness -/

section HardyNonexistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isConnected_open_annulus (hdim : 2 ≤ Module.finrank ℝ E) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    IsConnected (ball (0 : E) r₂ \ closedBall (0 : E) r₁) := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hdim : 1 < Module.finrank ℝ E)
  have hcomp_conn : IsConnected ({(0 : E)}ᶜ : Set E) :=
    _root_.isConnected_compl_singleton_of_one_lt_rank hrank (0 : E)
  let mid : ℝ := (r₁ + r₂) / 2
  let rad : ℝ := (r₂ - r₁) / 2
  have hrad : 0 < rad := by dsimp [rad]; linarith
  let ρ : E → ℝ := fun x ↦ mid + rad * (Real.log ‖x‖ / (1 + |Real.log ‖x‖|))
  let f : E → E := fun x ↦ (ρ x * ‖x‖⁻¹) • x
  have hρ_range : ∀ x : E, x ≠ 0 → r₁ < ρ x ∧ ρ x < r₂ := by
    intro x _
    have hden : 0 < 1 + |Real.log ‖x‖| := by positivity
    have hlt1 : |Real.log ‖x‖ / (1 + |Real.log ‖x‖|)| < 1 := by
      rw [abs_div, abs_of_pos hden, div_lt_one hden]
      linarith
    have hbounds := abs_lt.mp hlt1
    dsimp [ρ, mid, rad]
    constructor <;> nlinarith
  have hf_cont : ContinuousOn f ({(0 : E)}ᶜ : Set E) := by
    intro x hx
    have hx' : x ≠ 0 := hx
    have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx'
    have hlog : ContinuousAt (fun y : E ↦ Real.log ‖y‖) x :=
      (Real.continuousAt_log hnorm_ne).comp continuous_norm.continuousAt
    have hden_ne : 1 + |Real.log ‖x‖| ≠ 0 := by positivity
    have hρ_cont : ContinuousAt ρ x :=
      continuousAt_const.add
        (continuousAt_const.mul (hlog.div (continuousAt_const.add hlog.abs) hden_ne))
    exact ((hρ_cont.mul (continuous_norm.continuousAt.inv₀ hnorm_ne)).smul
      continuousAt_id).continuousWithinAt
  have hf_img : f '' ({(0 : E)}ᶜ : Set E) = ball (0 : E) r₂ \ closedBall (0 : E) r₁ := by
    ext y
    simp only [mem_image, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff, mem_ball, mem_closedBall,
      dist_zero_right, not_le]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      obtain ⟨h1, h2⟩ := hρ_range x hx0
      have hρ_pos : 0 < ρ x := hr₁.trans h1
      have hnorm_y : ‖f x‖ = ρ x := by
        dsimp [f]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ_pos.le (inv_nonneg.mpr (norm_nonneg x))),
          mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
      rw [hnorm_y]
      exact ⟨h2, h1⟩
    · rintro ⟨hy2, hy1⟩
      have hy_pos : 0 < ‖y‖ := hr₁.trans hy1
      have hy0 : y ≠ 0 := norm_ne_zero_iff.mp hy_pos.ne'
      let s : ℝ := (‖y‖ - mid) / rad
      have hs_abs : |s| < 1 := by
        rw [abs_lt]
        dsimp [s, mid, rad]
        constructor
        · rw [lt_div_iff₀ (by linarith : 0 < (r₂ - r₁) / 2)]; linarith
        · rw [div_lt_iff₀ (by linarith : 0 < (r₂ - r₁) / 2)]; linarith
      have h1s : 0 < 1 - |s| := sub_pos.mpr hs_abs
      let L : ℝ := s / (1 - |s|)
      let t : ℝ := Real.exp L
      have ht : 0 < t := Real.exp_pos L
      let x : E := (t * ‖y‖⁻¹) • y
      have hx_norm : ‖x‖ = t := by
        dsimp [x]
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ht.le (inv_nonneg.mpr hy_pos.le)),
          mul_assoc, inv_mul_cancel₀ hy_pos.ne', mul_one]
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact ht.ne')
      refine ⟨x, hx0, ?_⟩
      have hlogx : Real.log ‖x‖ = L := by
        rw [hx_norm]; exact Real.log_exp L
      have hL_ratio : L / (1 + |L|) = s := by
        have habsL : |L| = |s| / (1 - |s|) := by
          dsimp [L]; rw [abs_div, abs_of_pos h1s]
        have hdenL : 1 + |L| = 1 / (1 - |s|) := by
          rw [habsL]; field_simp [h1s.ne']; ring
        dsimp [L]
        rw [hdenL]
        field_simp [h1s.ne']
      have hρx : ρ x = ‖y‖ := by
        dsimp [ρ]
        rw [hlogx, hL_ratio]
        dsimp [s]
        field_simp [hrad.ne']
        ring
      dsimp [f, x]
      rw [hρx, hx_norm, smul_smul]
      have hcoeff : ‖y‖ * t⁻¹ * (t * ‖y‖⁻¹) = 1 := by
        field_simp [hy_pos.ne', ht.ne']
      rw [hcoeff, one_smul]
  rw [← hf_img]
  exact hcomp_conn.image f hf_cont

/-- **Supercritical punctured-ball nonexistence**: in dimension $\dim_{\mathbb{R}} E \ge 2$, for
any $\mu > (\dim_{\mathbb{R}} E - 2)^2 / 4$ and any radius $R > 0$, there is no $C^2$ positive
supersolution of $-\Delta u \ge (\mu / \|x\|^2) u$ on $B(0, R) \setminus \{0\}$. -/
theorem not_exists_pos_hardy_supersolution_punctured_ball
    (hdim : 2 ≤ Module.finrank ℝ E) {μ R : ℝ}
    (hμ : hardyCriticalConstant E < μ) (hR : 0 < R) :
    ¬ ∃ u : E → ℝ,
      ContDiffOn ℝ 2 u (ball (0 : E) R \ {0}) ∧
      (∀ x ∈ ball (0 : E) R \ {0}, 0 < u x) ∧
      ∀ x ∈ ball (0 : E) R \ {0}, (μ / ‖x‖ ^ 2) * u x ≤ -Δ u x := by
  rintro ⟨u, hucd, hupos, husup⟩
  have hnontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)
  set freq : ℝ := Real.sqrt (μ - hardyCriticalConstant E)
  have hfreq : 0 < freq := Real.sqrt_pos.mpr (sub_pos.mpr hμ)
  let r₂ : ℝ := R / 2
  have hr₂ : 0 < r₂ := by positivity
  have hr₂R : r₂ < R := by dsimp [r₂]; linarith
  let r₁ : ℝ := r₂ * Real.exp (-Real.pi / freq)
  have hr₁ : 0 < r₁ := mul_pos hr₂ (Real.exp_pos _)
  have hr₁₂ : r₁ < r₂ := by
    have hexp : Real.exp (-Real.pi / freq) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hfreq)
    simpa [r₁] using mul_lt_mul_of_pos_left hexp hr₂
  let θ : ℝ := Real.pi - freq * Real.log r₂
  let φ : E → ℝ := hardyOscillatingMode E μ θ
  let K : Set E := closedBall (0 : E) r₂ \ ball (0 : E) r₁
  let U : Set E := ball (0 : E) r₂ \ closedBall (0 : E) r₁
  have hK_sub : K ⊆ ball (0 : E) R \ {0} := by
    intro x hx
    simp only [K, Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt] at hx
    refine ⟨?_, ?_⟩
    · simp only [mem_ball, dist_zero_right]
      exact hx.1.trans_lt hr₂R
    · intro hx0
      subst hx0
      simp at hx
      linarith
  have hU_sub : U ⊆ K := by
    intro x hx
    simp only [U, K, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right,
      not_le, not_lt] at hx ⊢
    exact ⟨hx.1.le, hx.2.le⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) r₂).diff isOpen_ball
  have hU_open : IsOpen U :=
    isOpen_ball.sdiff Metric.isClosed_closedBall
  have hU_conn : IsConnected U :=
    isConnected_open_annulus hdim hr₁ hr₁₂
  have hφ_sin_arg : ∀ x : E, x ≠ 0 →
      freq * Real.log ‖x‖ + θ = freq * Real.log (‖x‖ / r₂) + Real.pi := by
    intro x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [Real.log_div hxpos.ne' hr₂.ne']
    dsimp [θ]
    ring
  have hφ_pos_U : ∀ x ∈ U, 0 < φ x := by
    intro x hx
    simp only [U, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le] at hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    dsimp [φ]
    rw [hardyOscillatingMode_of_ne_zero E μ θ hx0, hφ_sin_arg x hx0]
    refine mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have hgt : Real.exp (-Real.pi / freq) < ‖x‖ / r₂ := by
        rw [lt_div_iff₀ hr₂]
        simpa [r₁, mul_comm] using hx.2
      have hlog_gt : -Real.pi / freq < Real.log (‖x‖ / r₂) :=
        (Real.lt_log_iff_exp_lt (by positivity)).mpr hgt
      have hmul_gt : -Real.pi < freq * Real.log (‖x‖ / r₂) := by
        have := (div_lt_iff₀' hfreq).mp hlog_gt
        linarith
      linarith
    · have hlt1 : ‖x‖ / r₂ < 1 := (div_lt_one hr₂).mpr hx.1
      have hlog_neg : Real.log (‖x‖ / r₂) < 0 := Real.log_neg (by positivity) hlt1
      have harg_neg : freq * Real.log (‖x‖ / r₂) < 0 := mul_neg_of_pos_of_neg hfreq hlog_neg
      linarith
  have hφ_zero_fr : ∀ x ∈ K \ U, φ x = 0 := by
    intro x hx
    simp only [K, U, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt, not_le,
      not_and] at hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    dsimp [φ]
    rw [hardyOscillatingMode_of_ne_zero E μ θ hx0, hφ_sin_arg x hx0]
    by_cases hxr₂ : ‖x‖ = r₂
    · simp [hxr₂]
    · have hxr₁ : ‖x‖ = r₁ := by
        have hle : ‖x‖ ≤ r₁ := hx.2 (lt_of_le_of_ne hx.1.1 hxr₂)
        linarith [hx.1.2]
      have hdiv : ‖x‖ / r₂ = Real.exp (-Real.pi / freq) := by
        rw [hxr₁]; dsimp [r₁]; field_simp [hr₂.ne']
      rw [hdiv, Real.log_exp]
      have harg : freq * (-Real.pi / freq) + Real.pi = 0 := by field_simp [hfreq.ne']; ring
      rw [harg, Real.sin_zero, mul_zero]
  have hφ_cd : ∀ x ∈ ball (0 : E) R \ {0}, ContDiffAt ℝ 2 φ x := fun x hx ↦
    (ContDiffAt.laplacian_hardyOscillatingMode (θ := θ) hμ hx.2).1
  have hφ_cont : ContinuousOn φ K := fun x hx ↦
    (hφ_cd x (hK_sub hx)).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u K :=
    (hucd.mono hK_sub).continuousOn
  have hU_nonempty : U.Nonempty := hU_conn.nonempty
  obtain ⟨y₀, hy₀U⟩ := hU_nonempty
  have hu_img_comp : IsCompact (u '' K) := hK_comp.image_of_continuousOn hu_cont
  have hu_img_ne : (u '' K).Nonempty := ⟨u y₀, mem_image_of_mem _ (hU_sub hy₀U)⟩
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := hu_img_comp.exists_isMinOn hu_img_ne continuousOn_id
  obtain ⟨z_min, hz_minK, hz_min_eq⟩ := hu_min_mem
  have hu_min_pos : 0 < u_min := by
    rw [← hz_min_eq]
    exact hupos z_min (hK_sub hz_minK)
  have hc_init_pos : 0 < u y₀ / φ y₀ :=
    div_pos (hupos y₀ (hK_sub (hU_sub hy₀U))) (hφ_pos_U y₀ hy₀U)
  let δ : ℝ := min (φ y₀ / 2) (u_min / (2 * (u y₀ / φ y₀)))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos (hφ_pos_U y₀ hy₀U)) (div_pos hu_min_pos (by positivity))
  have hy₀_δ : δ ≤ φ y₀ :=
    (min_le_left _ _).trans (half_le_self (hφ_pos_U y₀ hy₀U).le)
  let K' : Set E := {x ∈ K | δ ≤ φ x}
  have hK'_closed : IsClosed K' :=
    hφ_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Ici
  have hK'_comp : IsCompact K' :=
    hK_comp.of_isClosed_subset hK'_closed (fun _ hx ↦ hx.1)
  have hy₀_K' : y₀ ∈ K' := ⟨hU_sub hy₀U, hy₀_δ⟩
  have hK'_sub_U : K' ⊆ U := by
    intro x hx
    by_contra hxU
    have hφ0 : φ x = 0 := hφ_zero_fr x ⟨hx.1, hxU⟩
    linarith [hx.2, hδ_pos]
  have hφ_pos_K' : ∀ x ∈ K', 0 < φ x := fun x hx ↦ hφ_pos_U x (hK'_sub_U hx)
  have hratio_cont : ContinuousOn (fun x ↦ u x / φ x) K' :=
    (hu_cont.mono (fun _ hx ↦ by dsimp [K'] at hx; exact hx.1)).div
      (hφ_cont.mono (fun _ hx ↦ by dsimp [K'] at hx; exact hx.1))
      (fun x hx ↦ (hφ_pos_K' x hx).ne')
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    (hK'_comp.image_of_continuousOn hratio_cont).exists_isMinOn
      ⟨u y₀ / φ y₀, mem_image_of_mem _ hy₀_K'⟩ continuousOn_id
  obtain ⟨x₀, hx₀_K', hx₀_eq⟩ := hc₀_mem
  have hx₀U : x₀ ∈ U := hK'_sub_U hx₀_K'
  have hc₀_pos : 0 < c₀ := by
    change u x₀ / φ x₀ = c₀ at hx₀_eq
    rw [← hx₀_eq]
    exact div_pos (hupos x₀ (hK_sub hx₀_K'.1)) (hφ_pos_K' x₀ hx₀_K')
  have hc₀_le_init : c₀ ≤ u y₀ / φ y₀ := hc₀_min (mem_image_of_mem _ hy₀_K')
  have hdiff_nonneg_K : ∀ x ∈ K, 0 ≤ u x - c₀ * φ x := by
    intro x hxK
    by_cases hxδ : δ ≤ φ x
    · have hxK' : x ∈ K' := ⟨hxK, hxδ⟩
      have hle_div : c₀ ≤ u x / φ x := hc₀_min (mem_image_of_mem _ hxK')
      have hmul_le : c₀ * φ x ≤ u x := (le_div_iff₀ (hφ_pos_K' x hxK')).mp hle_div
      linarith
    · push Not at hxδ
      have hφ_nn : 0 ≤ φ x := by
        by_cases hxU : x ∈ U
        · exact (hφ_pos_U x hxU).le
        · rw [hφ_zero_fr x ⟨hxK, hxU⟩]
      have hu_ge : u_min ≤ u x := hu_min_le (mem_image_of_mem _ hxK)
      have hδ_le2 : δ ≤ u_min / (2 * (u y₀ / φ y₀)) := min_le_right _ _
      have hmul1 : c₀ * φ x ≤ (u y₀ / φ y₀) * δ :=
        mul_le_mul hc₀_le_init hxδ.le hφ_nn hc_init_pos.le
      have hmul2 : (u y₀ / φ y₀) * δ ≤ (u y₀ / φ y₀) * (u_min / (2 * (u y₀ / φ y₀))) :=
        mul_le_mul_of_nonneg_left hδ_le2 hc_init_pos.le
      have hhalf : (u y₀ / φ y₀) * (u_min / (2 * (u y₀ / φ y₀))) = u_min / 2 := by
        have huy₀0 : u y₀ ≠ 0 := (hupos y₀ (hK_sub (hU_sub hy₀U))).ne'
        have hφy₀0 : φ y₀ ≠ 0 := (hφ_pos_U y₀ hy₀U).ne'
        field_simp [huy₀0, hφy₀0]
      linarith
  let v : E → ℝ := fun x ↦ u x - c₀ * φ x
  have hv_cd : ∀ x ∈ U, ContDiffAt ℝ 2 v x := fun x hx ↦
    (hucd.contDiffAt (isOpen_ball.sdiff isClosed_singleton |>.mem_nhds (hK_sub (hU_sub hx)))).sub
      ((hφ_cd x (hK_sub (hU_sub hx))).const_smul c₀)
  have hv_x₀_zero : v x₀ = 0 := by
    change u x₀ / φ x₀ = c₀ at hx₀_eq
    dsimp [v]
    rw [← hx₀_eq]
    field_simp [(hφ_pos_K' x₀ hx₀_K').ne']
    ring
  have hv_min_U : IsMinOn v U x₀ := fun x hx ↦ by
    have hnn := hdiff_nonneg_K x (hU_sub hx)
    dsimp [v] at hnn ⊢
    linarith [hv_x₀_zero]
  have hv_lap : ∀ x ∈ U, Δ v x ≤ 0 := by
    intro x hx
    have hx_sub := hK_sub (hU_sub hx)
    have huc := hucd.contDiffAt (isOpen_ball.sdiff isClosed_singleton |>.mem_nhds hx_sub)
    have hφc := hφ_cd x hx_sub
    have hΔsub : Δ v x = Δ u x - c₀ * Δ φ x := by
      have hv_eq : v = u + (-c₀) • φ := by
        ext y; simp [v, sub_eq_add_neg]
      have hφc' : ContDiffAt ℝ 2 ((-c₀) • φ) x := hφc.const_smul (-c₀)
      rw [hv_eq, huc.laplacian_add hφc', laplacian_smul (-c₀) hφc, smul_eq_mul]
      ring
    have hφ_pde := (ContDiffAt.laplacian_hardyOscillatingMode (θ := θ) hμ hx_sub.2).2
    have hu_pde := husup x hx_sub
    have hv_nonneg : 0 ≤ v x := hdiff_nonneg_K x (hU_sub hx)
    have hμ_pos : 0 < μ := lt_of_le_of_lt (hardyCriticalConstant_nonneg E) hμ
    have hcoeff_nn : 0 ≤ μ / ‖x‖ ^ 2 := div_nonneg hμ_pos.le (sq_nonneg _)
    have hprod_nn : 0 ≤ (μ / ‖x‖ ^ 2) * v x := mul_nonneg hcoeff_nn hv_nonneg
    by_contra hnot
    push Not at hnot
    simp only [v, φ] at hΔsub hprod_nn hnot
    rw [neg_eq_iff_eq_neg] at hφ_pde
    rw [hφ_pde] at hΔsub
    rw [mul_sub, mul_left_comm (μ / ‖x‖ ^ 2) c₀] at hprod_nn
    linarith
  have hv_const := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn
    hU_open hx₀U hU_conn.isPreconnected hv_cd hv_lap hv_min_U
  have hv_zero_U : ∀ x ∈ U, u x = c₀ * φ x := by
    intro x hx
    have hvx : v x = v x₀ := hv_const hx
    rw [hv_x₀_zero] at hvx
    dsimp [v] at hvx
    linarith
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (E := E) hr₂.le
  have he₀_K : e₀ ∈ K := by
    simp [K, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, he₀, not_lt.mpr hr₁₂.le]
  have he₀_not_U : e₀ ∉ U := by
    simp [U, Set.mem_sdiff, mem_ball, he₀]
  have he₀_φ : φ e₀ = 0 := hφ_zero_fr e₀ ⟨he₀_K, he₀_not_U⟩
  have he₀_u_pos : 0 < u e₀ := hupos e₀ (hK_sub he₀_K)
  have hratio_lt : r₁ / r₂ < 1 := (div_lt_one hr₂).mpr hr₁₂
  have hlim : Tendsto (fun t : ℝ ↦ u (t • e₀) - c₀ * φ (t • e₀))
      (𝓝[<] 1) (𝓝 (u e₀ - c₀ * φ e₀)) := by
    have hcurve : Tendsto (fun t : ℝ ↦ t • e₀) (𝓝[<] 1) (𝓝[K] e₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ t • e₀) 1 :=
          (continuous_id.smul continuous_const).continuousAt
        simpa using hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hratio_lt] with t ht
        have ht0 : 0 ≤ t := (div_pos hr₁ hr₂).le.trans ht.1.le
        have hnorm : ‖t • e₀‖ = t * r₂ := by
          rw [norm_smul, Real.norm_of_nonneg ht0, he₀]
        simp only [K, Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, hnorm, not_lt]
        exact ⟨by nlinarith [ht.2], by have := (div_lt_iff₀ hr₂).mp ht.1; linarith⟩
    exact ((hu_cont.sub (continuousOn_const.mul hφ_cont)) e₀ he₀_K).tendsto.comp hcurve
  have hev_zero : (fun t : ℝ ↦ u (t • e₀) - c₀ * φ (t • e₀)) =ᶠ[𝓝[<] 1] 0 := by
    filter_upwards [Ioo_mem_nhdsLT hratio_lt] with t ht
    have ht0 : 0 ≤ t := (div_pos hr₁ hr₂).le.trans ht.1.le
    have hnorm : ‖t • e₀‖ = t * r₂ := by
      rw [norm_smul, Real.norm_of_nonneg ht0, he₀]
    have hmemU : t • e₀ ∈ U := by
      simp only [U, Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, hnorm, not_le]
      exact ⟨by nlinarith [ht.2], (div_lt_iff₀ hr₂).mp ht.1⟩
    simp [hv_zero_U (t • e₀) hmemU]
  have heq0 : u e₀ - c₀ * φ e₀ = 0 :=
    tendsto_nhds_unique (hlim.congr' hev_zero) tendsto_const_nhds
  rw [he₀_φ, mul_zero, sub_zero] at heq0
  linarith

/-- **Supercritical punctured-neighborhood nonexistence**: if $\dim_{\mathbb{R}} E \ge 2$,
$\mu > (\dim_{\mathbb{R}} E - 2)^2 / 4$, $D \subseteq E$ is an open neighborhood of $0$, and
$f \ge 0$ on $D \setminus \{0\}$, then there is no $C^2$ positive supersolution of
$-\Delta u \ge (\mu / \|x\|^2) u + f$ on $D \setminus \{0\}$. -/
theorem not_exists_pos_hardy_supersolution_punctured_nhd
    (hdim : 2 ≤ Module.finrank ℝ E) {D : Set E} (hD : IsOpen D) (h0D : (0 : E) ∈ D)
    {μ : ℝ} (hμ : hardyCriticalConstant E < μ) {f : E → ℝ} (hf : ∀ x ∈ D \ {0}, 0 ≤ f x) :
    ¬ ∃ u : E → ℝ,
      ContDiffOn ℝ 2 u (D \ {0}) ∧
      (∀ x ∈ D \ {0}, 0 < u x) ∧
      ∀ x ∈ D \ {0}, (μ / ‖x‖ ^ 2) * u x + f x ≤ -Δ u x := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD 0 h0D
  have hsub : ball (0 : E) R \ {0} ⊆ D \ {0} := fun x hx ↦ ⟨hball hx.1, hx.2⟩
  rintro ⟨u, hucd, hupos, husup⟩
  exact not_exists_pos_hardy_supersolution_punctured_ball hdim hμ hR
    ⟨u, hucd.mono hsub, fun x hx ↦ hupos x (hsub hx), fun x hx ↦ by
      have := husup x (hsub hx)
      have hfx := hf x (hsub hx)
      linarith⟩

/-- **Triviality of nonnegative supercritical Hardy supersolutions**: if
$\dim_{\mathbb{R}} E \ge 2$, $\mu > (\dim_{\mathbb{R}} E - 2)^2 / 4$, $D$ is an open neighborhood
of $0$ with $D \setminus \{0\}$ connected, $f \ge 0$ on $D \setminus \{0\}$, and
$u \in C^2(D \setminus \{0\})$ satisfies $u \ge 0$ and
$-\Delta u \ge (\mu / \|x\|^2) u + f$ on $D \setminus \{0\}$, then $u = 0$ on
$D \setminus \{0\}$. -/
theorem eq_zero_on_of_nonneg_hardy_supersolution_punctured
    (hdim : 2 ≤ Module.finrank ℝ E) {D : Set E} (hD : IsOpen D) (h0D : (0 : E) ∈ D)
    (hDconn : IsConnected (D \ {0})) {μ : ℝ} (hμ : hardyCriticalConstant E < μ)
    {f u : E → ℝ} (hf : ∀ x ∈ D \ {0}, 0 ≤ f x)
    (hucd : ContDiffOn ℝ 2 u (D \ {0})) (hunn : ∀ x ∈ D \ {0}, 0 ≤ u x)
    (husup : ∀ x ∈ D \ {0}, (μ / ‖x‖ ^ 2) * u x + f x ≤ -Δ u x) :
    EqOn u 0 (D \ {0}) := by
  have hμ_pos : 0 < μ := lt_of_le_of_lt (hardyCriticalConstant_nonneg E) hμ
  have hlap_nonpos : ∀ x ∈ D \ {0}, Δ u x ≤ 0 := by
    intro x hx
    have h1 := husup x hx
    have h2 : 0 ≤ (μ / ‖x‖ ^ 2) * u x + f x :=
      add_nonneg (mul_nonneg (div_nonneg hμ_pos.le (sq_nonneg _)) (hunn x hx)) (hf x hx)
    linarith
  by_cases hex : ∃ a ∈ D \ {0}, u a = 0
  · obtain ⟨a, ha, hua⟩ := hex
    have hconst := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn
      (hD.sdiff isClosed_singleton) ha hDconn.isPreconnected
      (fun x hx ↦ hucd.contDiffAt ((hD.sdiff isClosed_singleton).mem_nhds hx))
      hlap_nonpos (fun x hx ↦ by rw [hua]; exact hunn x hx)
    intro x hx
    simpa [hua] using hconst hx
  · push Not at hex
    exfalso
    exact not_exists_pos_hardy_supersolution_punctured_nhd hdim hD h0D hμ hf
      ⟨u, hucd, fun x hx ↦ lt_of_le_of_ne (hunn x hx) (Ne.symm (hex x hx)), husup⟩

/-- **Sharpness witness for $\mu \le (\dim_{\mathbb{R}} E - 2)^2 / 4$**: the radial profile
$u(x) = \|x\|^{-(\dim_{\mathbb{R}} E - 2)/2}$ is smooth and strictly positive on $E \setminus \{0\}$
and satisfies $-\Delta u(x) \ge (\mu / \|x\|^2) u(x)$ for every $\mu \le \mu^*(E)$. -/
theorem exists_pos_hardy_supersolution_compl_zero_of_le {μ : ℝ}
    (hμ : μ ≤ hardyCriticalConstant E) :
    ∃ u : E → ℝ,
      ContDiffOn ℝ 2 u ({0}ᶜ : Set E) ∧
      (∀ x ∈ ({0}ᶜ : Set E), 0 < u x) ∧
      ∀ x ∈ ({0}ᶜ : Set E), (μ / ‖x‖ ^ 2) * u x ≤ -Δ u x := by
  let p : ℝ := -((Module.finrank ℝ E : ℝ) - 2) / 2
  refine ⟨fun x : E ↦ ‖x‖ ^ p, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ≠ 0 := hx
    exact ((contDiffAt_norm ℝ hx').rpow_const_of_ne (norm_ne_zero_iff.mpr hx')).contDiffWithinAt
  · intro x hx
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) p
  · intro x hx
    have hx' : x ≠ 0 := hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx'
    rw [TauCeti.laplacian_norm_rpow_of_ne p hx']
    have hrpow : ‖x‖ ^ (p - 2) = (‖x‖ ^ 2)⁻¹ * ‖x‖ ^ p := by
      rw [show p - 2 = (-2 : ℝ) + p by ring, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_two]
    have hcoeff : -(p * (p + (Module.finrank ℝ E : ℝ) - 2)) = hardyCriticalConstant E := by
      rw [hardyCriticalConstant]
      dsimp [p]
      ring
    calc (μ / ‖x‖ ^ 2) * ‖x‖ ^ p
        ≤ (hardyCriticalConstant E / ‖x‖ ^ 2) * ‖x‖ ^ p := by
          gcongr
      _ = -(p * (p + (Module.finrank ℝ E : ℝ) - 2)) * ((‖x‖ ^ 2)⁻¹ * ‖x‖ ^ p) := by
          rw [hcoeff, div_eq_mul_inv]
          ring
      _ = -(p * (p + (Module.finrank ℝ E : ℝ) - 2) * ‖x‖ ^ (p - 2)) := by
          rw [hrpow]; ring

end HardyNonexistence

end InnerProductSpace

