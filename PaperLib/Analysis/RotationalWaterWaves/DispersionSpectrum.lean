module

public import PaperLib.Analysis.RotationalWaterWaves.LaminarProfile

import PaperLib.Analysis.RotationalWaterWaves.StripHolder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sturm–Liouville Dispersion Eigenpairs & Spectral Calculus for Rotational Water Waves

This module defines Sturm–Liouville Robin and principal dispersion eigenpairs
(`WaterWave.IsDispersionRobinEigenpair`, `WaterWave.IsPrincipalDispersionEigenpair`) on $[0, 1]$,
constructs the explicit supercritical irrotational principal dispersion eigenpair
(`WaterWave.irrotationalDispersionRate`, `WaterWave.irrotationalDispersionEigenfunction`), and
develops the rotational spectral calculus: indefinite flux and global Rayleigh quotient identities,
weighted Cauchy–Schwarz trace bounds, supercritical eigenvalue positivity
($I(s) < 1 \implies \mu > 0$), converse supercriticality ($I(s) < 1$), linear flux lower bounds
$\frac{\varphi_1'(p)\varphi_1(p)}{H_p(p; s)^3} \ge c_2 p$, and Wronskian spectral simplicity.

## Main declarations

- `WaterWave.IsDispersionRobinEigenpair`, `WaterWave.isDispersionRobinEigenpair_iff`,
  `WaterWave.IsPrincipalDispersionEigenpair`, `WaterWave.isPrincipalDispersionEigenpair_iff`:
  Sturm–Liouville Robin and principal dispersion eigenpairs on $[0, 1]$.
- `WaterWave.exists_irrotational_dispersion_wavenumber`,
  `WaterWave.irrotationalDispersionRate`, `WaterWave.irrotationalDispersionEigenfunction`,
  `WaterWave.irrotationalDispersionEigenfunction_one`,
  `WaterWave.isPrincipalDispersionEigenpair_irrotational`,
  `WaterWave.not_isDispersionRobinEigenpair_zero`,
  `WaterWave.not_isPrincipalDispersionEigenpair_of_lam_le_zero`: supercritical irrotational
  principal eigenpair witness and negative witnesses.
- `WaterWave.IsDispersionRobinEigenpair.integral_flux_eq`,
  `WaterWave.IsDispersionRobinEigenpair.rayleigh_identity`,
  `WaterWave.sq_apply_one_le_dispersion_mul_energy`,
  `WaterWave.IsDispersionRobinEigenpair.eigenvalue_pos_of_dispersion_lt_one`: indefinite flux,
  Rayleigh quotient identity, trace inequality, and supercritical eigenvalue positivity.
- `WaterWave.IsPrincipalDispersionEigenpair.dispersion_lt_one`,
  `WaterWave.not_isPrincipalDispersionEigenpair_of_one_le_dispersion`,
  `WaterWave.IsPrincipalDispersionEigenpair.exists_pos_mul_le_phi`,
  `WaterWave.IsPrincipalDispersionEigenpair.exists_pos_mul_le_flux`,
  `WaterWave.IsDispersionRobinEigenpair.hasDerivWithinAt_wronskian`,
  `WaterWave.IsPrincipalDispersionEigenpair.lam_eq`,
  `WaterWave.IsPrincipalDispersionEigenpair.phi_eq`: converse supercriticality, linear flux lower
  bounds, and Wronskian spectral simplicity.
-/

@[expose] public section

namespace WaterWave

/-! ### Robin and principal Sturm–Liouville dispersion eigenpairs -/

section DispersionEigenpairDefs

open Set Filter
open scoped Topology

/-- Sturm–Liouville Robin dispersion eigenpair on $[0, 1]$: $\varphi \in C^1([0, 1])$ is not
identically zero on $[0, 1]$, satisfies $\varphi(0) = 0$ and
$\varphi'(1) = H_p(1; s)^3 \varphi(1)$, and solves $(\varphi' / H_p^3)' = -\mu \varphi / H_p$
within $[0, 1]$. -/
def IsDispersionRobinEigenpair (Ω : ℝ → ℝ) (s μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1) ∧
    (∃ p ∈ Icc (0 : ℝ) 1, φ p ≠ 0) ∧
    φ 0 = 0 ∧
    derivWithin φ (Icc (0 : ℝ) 1) 1 = (laminarDerivProfile Ω s 1) ^ 3 * φ 1 ∧
    ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / (laminarDerivProfile Ω s τ) ^ 3)
        (-μ * (φ p / laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) p

/-- Definitional unfolding of `IsDispersionRobinEigenpair`. -/
@[simp, grind =] lemma isDispersionRobinEigenpair_iff (Ω : ℝ → ℝ) (s μ : ℝ) (φ : ℝ → ℝ) :
    IsDispersionRobinEigenpair Ω s μ φ ↔
      ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1) ∧
        (∃ p ∈ Icc (0 : ℝ) 1, φ p ≠ 0) ∧
        φ 0 = 0 ∧
        derivWithin φ (Icc (0 : ℝ) 1) 1 = (laminarDerivProfile Ω s 1) ^ 3 * φ 1 ∧
        ∀ p ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt
            (fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / (laminarDerivProfile Ω s τ) ^ 3)
            (-μ * (φ p / laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) p := Iff.rfl

/-- Principal positive dispersion eigenpair $(\lambda_1, \varphi_1)$ for $(\Omega, s)$:
$\lambda_1 > 0$, $(\lambda_1^2, \varphi_1)$ satisfies `IsDispersionRobinEigenpair`, and
$\varphi_1(p) > 0$ for all $p \in (0, 1]$. -/
def IsPrincipalDispersionEigenpair (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 < lam ∧ IsDispersionRobinEigenpair Ω s (lam ^ 2) φ ∧ ∀ p ∈ Ioc (0 : ℝ) 1, 0 < φ p

/-- Definitional unfolding of `IsPrincipalDispersionEigenpair`. -/
@[simp, grind =] lemma isPrincipalDispersionEigenpair_iff (Ω : ℝ → ℝ) (s lam : ℝ) (φ : ℝ → ℝ) :
    IsPrincipalDispersionEigenpair Ω s lam φ ↔
      0 < lam ∧ IsDispersionRobinEigenpair Ω s (lam ^ 2) φ ∧ ∀ p ∈ Ioc (0 : ℝ) 1, 0 < φ p :=
  Iff.rfl

/-- Strict positivity of the spatial decay rate extracted from `IsPrincipalDispersionEigenpair`. -/
lemma IsPrincipalDispersionEigenpair.lam_pos {Ω : ℝ → ℝ} {s lam : ℝ} {φ : ℝ → ℝ}
    (h : IsPrincipalDispersionEigenpair Ω s lam φ) : 0 < lam := h.1

/-- Underlying `IsDispersionRobinEigenpair` with $\mu = \lambda_1^2$ extracted from
`IsPrincipalDispersionEigenpair`. -/
lemma IsPrincipalDispersionEigenpair.robin {Ω : ℝ → ℝ} {s lam : ℝ} {φ : ℝ → ℝ}
    (h : IsPrincipalDispersionEigenpair Ω s lam φ) : IsDispersionRobinEigenpair Ω s (lam ^ 2) φ :=
  h.2.1

/-- Strict positivity of $\varphi_1$ on $(0, 1]$ extracted from
`IsPrincipalDispersionEigenpair`. -/
lemma IsPrincipalDispersionEigenpair.phi_pos {Ω : ℝ → ℝ} {s lam : ℝ} {φ : ℝ → ℝ}
    (h : IsPrincipalDispersionEigenpair Ω s lam φ) {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) : 0 < φ p :=
  h.2.2 p hp

/-- Existence of a supercritical irrotational dispersion wavenumber $k_1 \in (0, \pi / 2)$ solving
$\sin k_1 = s^3 k_1 \cos k_1$ whenever $s > 1$. -/
theorem exists_irrotational_dispersion_wavenumber {s : ℝ} (hs : 1 < s) :
    ∃ k ∈ Ioo (0 : ℝ) (Real.pi / 2), Real.sin k = s ^ 3 * k * Real.cos k := by
  have hs3_gt : 1 < s ^ 3 := one_lt_pow₀ hs (by norm_num)
  have hs3_pos : 0 < s ^ 3 := by positivity
  have hinv_lt : (s ^ 3)⁻¹ < Real.cos 0 := by
    rw [Real.cos_zero]; exact inv_lt_one_of_one_lt₀ hs3_gt
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), (s ^ 3)⁻¹ < Real.cos k :=
    Real.continuous_cos.continuousAt.eventually (isOpen_Ioi.mem_nhds hinv_lt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let k₀ : ℝ := min (δ / 2) (Real.pi / 4)
  have hk₀_pos : 0 < k₀ := lt_min (half_pos hδ_pos) (by positivity)
  have hk₀_lt_pi2 : k₀ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hcos_k₀ : 1 < s ^ 3 * Real.cos k₀ := by
    have hdist : dist k₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hk₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    exact (inv_lt_iff_one_lt_mul₀' hs3_pos).mp (hδ hdist)
  let g : ℝ → ℝ := fun k ↦ Real.sin k - s ^ 3 * k * Real.cos k
  have hg_k₀ : g k₀ < 0 := by dsimp only [g]; nlinarith [Real.sin_lt hk₀_pos]
  have hg_pi2 : 0 < g (Real.pi / 2) := by
    dsimp only [g]; rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ := intermediate_value_Icc hk₀_lt_pi2.le
    (by fun_prop : ContinuousOn g _) ⟨hg_k₀.le, hg_pi2.le⟩
  have hk₁_gt : k₀ < k₁ := lt_of_le_of_ne hk₁_mem.1 fun h ↦ by linarith [h ▸ hk₁_eq]
  have hk₁_lt : k₁ < Real.pi / 2 := lt_of_le_of_ne hk₁_mem.2 fun h ↦ by linarith [h ▸ hk₁_eq]
  exact ⟨k₁, ⟨hk₀_pos.trans hk₁_gt, hk₁_lt⟩, sub_eq_zero.mp hk₁_eq⟩

/-- Canonical supercritical irrotational spatial decay rate $\lambda_1 = s k_1$ for $s > 1$, where
$k_1 \in (0, \pi / 2)$ solves $\sin k_1 = s^3 k_1 \cos k_1$. -/
noncomputable def irrotationalDispersionRate (s : ℝ) (hs : 1 < s) : ℝ :=
  s * (exists_irrotational_dispersion_wavenumber hs).choose

/-- Definitional formula for `irrotationalDispersionRate`. -/
lemma irrotationalDispersionRate_def (s : ℝ) (hs : 1 < s) :
    irrotationalDispersionRate s hs =
      s * (exists_irrotational_dispersion_wavenumber hs).choose := rfl

/-- Canonical normalized supercritical irrotational vertical eigenfunction
$\varphi_1(p) = \sin(k_1 p) / \sin k_1$ for $s > 1$, normalized by $\varphi_1(1) = 1$. -/
noncomputable def irrotationalDispersionEigenfunction (s : ℝ) (hs : 1 < s) (p : ℝ) : ℝ :=
  Real.sin ((exists_irrotational_dispersion_wavenumber hs).choose * p) /
    Real.sin (exists_irrotational_dispersion_wavenumber hs).choose

/-- Definitional function formula for `irrotationalDispersionEigenfunction`. -/
lemma irrotationalDispersionEigenfunction_def (s : ℝ) (hs : 1 < s) :
    irrotationalDispersionEigenfunction s hs = fun p ↦
      Real.sin ((exists_irrotational_dispersion_wavenumber hs).choose * p) /
        Real.sin (exists_irrotational_dispersion_wavenumber hs).choose := rfl

/-- Pointwise evaluation of `irrotationalDispersionEigenfunction`. -/
@[grind =] lemma irrotationalDispersionEigenfunction_apply (s : ℝ) (hs : 1 < s) (p : ℝ) :
    irrotationalDispersionEigenfunction s hs p =
      Real.sin ((exists_irrotational_dispersion_wavenumber hs).choose * p) /
        Real.sin (exists_irrotational_dispersion_wavenumber hs).choose := rfl

/-- Surface normalization $\varphi_1(1) = 1$ of `irrotationalDispersionEigenfunction` for
$s > 1$. -/
theorem irrotationalDispersionEigenfunction_one {s : ℝ} (hs : 1 < s) :
    irrotationalDispersionEigenfunction s hs 1 = 1 := by
  let k₁ : ℝ := (exists_irrotational_dispersion_wavenumber hs).choose
  have hk₁_mem : k₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    (exists_irrotational_dispersion_wavenumber hs).choose_spec.1
  have hsin_ne : Real.sin k₁ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hk₁_mem.1 (hk₁_mem.2.trans (half_lt_self Real.pi_pos))).ne'
  rw [irrotationalDispersionEigenfunction_apply, mul_one, div_self hsin_ne]

/-- The canonical supercritical irrotational pair
`(irrotationalDispersionRate s hs, irrotationalDispersionEigenfunction s hs)` satisfies
`IsPrincipalDispersionEigenpair` for every $s > 1$. -/
theorem isPrincipalDispersionEigenpair_irrotational {s : ℝ} (hs : 1 < s) :
    IsPrincipalDispersionEigenpair (fun _ ↦ 0) s (irrotationalDispersionRate s hs)
      (irrotationalDispersionEigenfunction s hs) := by
  set k₁ : ℝ := (exists_irrotational_dispersion_wavenumber hs).choose
  have hk₁_spec : k₁ ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧ Real.sin k₁ = s ^ 3 * k₁ * Real.cos k₁ :=
    (exists_irrotational_dispersion_wavenumber hs).choose_spec
  obtain ⟨hk₁_mem, hk₁_root⟩ := hk₁_spec
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hk₁_lt_pi : k₁ < Real.pi := hk₁_mem.2.trans (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin k₁ := Real.sin_pos_of_pos_of_lt_pi hk₁_mem.1 hk₁_lt_pi
  have hcos_ne : Real.cos k₁ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hk₁_mem.1], hk₁_mem.2⟩).ne'
  have hd_in : ∀ p : ℝ, HasDerivAt (fun τ : ℝ ↦ k₁ * τ) k₁ p := fun p ↦ by
    simpa using (hasDerivAt_id p).const_mul k₁
  have hdw_φ₁ : ∀ p ∈ Icc (0 : ℝ) 1,
      derivWithin (irrotationalDispersionEigenfunction s hs) (Icc (0 : ℝ) 1) p =
        k₁ * Real.cos (k₁ * p) / Real.sin k₁ := fun p hp ↦ by
    have hd_φ₁ : HasDerivAt (irrotationalDispersionEigenfunction s hs)
        (k₁ * Real.cos (k₁ * p) / Real.sin k₁) p := by
      rw [irrotationalDispersionEigenfunction_def]
      exact (((Real.hasDerivAt_sin (k₁ * p)).comp p (hd_in p)).div_const (Real.sin k₁)).congr_deriv
        (by ring)
    exact hd_φ₁.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)
  have hHp : ∀ τ : ℝ, laminarDerivProfile (fun _ ↦ 0) s τ = s⁻¹ :=
    laminarDerivProfile_zero_vorticity hs_pos
  have hφ₁_one := irrotationalDispersionEigenfunction_one hs
  refine ⟨by rw [irrotationalDispersionRate_def]; exact mul_pos hs_pos hk₁_mem.1,
    ⟨?_, ⟨1, right_mem_Icc.mpr zero_le_one, by linarith⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [irrotationalDispersionEigenfunction_def]
    exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).contDiffOn
  · rw [irrotationalDispersionEigenfunction_apply]; simp
  · rw [hdw_φ₁ 1 (right_mem_Icc.mpr zero_le_one), hHp 1, irrotationalDispersionEigenfunction_one hs,
      mul_one, mul_one, hk₁_root]
    field_simp [hs_pos.ne', hk₁_mem.1.ne', hcos_ne]
  · intro p hp
    have heq : EqOn
        (fun τ ↦ derivWithin (irrotationalDispersionEigenfunction s hs) (Icc 0 1) τ /
          (laminarDerivProfile (fun _ ↦ 0) s τ) ^ 3)
        (fun τ ↦ s ^ 3 * k₁ * Real.cos (k₁ * τ) / Real.sin k₁) (Icc 0 1) := fun τ hτ ↦ by
      dsimp only; rw [hdw_φ₁ τ hτ, hHp τ]; field_simp [hs_pos.ne', hsin_pos.ne']
    have hd_cos := (((Real.hasDerivAt_cos (k₁ * p)).comp p (hd_in p)).const_mul
      (s ^ 3 * k₁)).div_const (Real.sin k₁)
    refine (hd_cos.hasDerivWithinAt.congr_deriv ?_).congr heq (heq hp)
    rw [irrotationalDispersionRate_def, irrotationalDispersionEigenfunction_apply, hHp p]
    change s ^ 3 * k₁ * (-Real.sin (k₁ * p) * k₁) / Real.sin k₁ =
      -((s * k₁) ^ 2) * (Real.sin (k₁ * p) / Real.sin k₁ / s⁻¹)
    field_simp [hs_pos.ne', hsin_pos.ne']
  · intro p hp
    rw [irrotationalDispersionEigenfunction_apply]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk₁_mem.1 hp.1)
      ((mul_le_of_le_one_right hk₁_mem.1.le hp.2).trans_lt hk₁_lt_pi)) hsin_pos

/-- The identically zero function is never a Robin dispersion eigenpair. -/
theorem not_isDispersionRobinEigenpair_zero (Ω : ℝ → ℝ) (s μ : ℝ) :
    ¬ IsDispersionRobinEigenpair Ω s μ (fun _ ↦ 0) := by
  rintro ⟨_, ⟨_, _, hne⟩, _⟩; exact hne rfl

/-- No pair $(\lambda_1, \varphi_1)$ with nonpositive decay rate $\lambda_1 \le 0$ satisfies
`IsPrincipalDispersionEigenpair`. -/
theorem not_isPrincipalDispersionEigenpair_of_lam_le_zero (Ω : ℝ → ℝ) (s : ℝ) {lam : ℝ}
    (hlam : lam ≤ 0) (φ : ℝ → ℝ) : ¬ IsPrincipalDispersionEigenpair Ω s lam φ :=
  fun h ↦ not_lt_of_ge hlam h.lam_pos

end DispersionEigenpairDefs

/-! ### Sturm–Liouville spectral calculus, flux bounds, and Wronskian simplicity -/

section DispersionSpectralCalculus

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

private lemma continuousOn_derivWithin_Icc_of_contDiffOn_one {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1)) :
    ContinuousOn (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) φ (Icc (0 : ℝ) 1) := hφ
  exact contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp
    h1).2.2

variable {Ω : ℝ → ℝ} {s : ℝ}

private lemma laminarDerivProfile_ne_zero_of_admissible (hs : IsAdmissibleLaminarSpeed Ω s)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : laminarDerivProfile Ω s p ≠ 0 :=
  (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'

/-- Within-$[0, 1]$ derivative of a Robin dispersion eigenfunction $\varphi$. -/
lemma IsDispersionRobinEigenpair.hasDerivWithinAt_phi {μ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt φ (derivWithin φ (Icc (0 : ℝ) 1) p) (Icc (0 : ℝ) 1) p :=
  (hφ.1.differentiableOn one_ne_zero p hp).hasDerivWithinAt

/-- Continuity of a Robin dispersion eigenfunction $\varphi$ on $[0, 1]$. -/
lemma IsDispersionRobinEigenpair.continuousOn_phi {μ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) : ContinuousOn φ (Icc (0 : ℝ) 1) :=
  hφ.1.continuousOn

/-- Continuity of the within-$[0, 1]$ derivative $\varphi'$ on $[0, 1]$ for
`IsDispersionRobinEigenpair`. -/
lemma IsDispersionRobinEigenpair.continuousOn_derivWithin {μ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) :
    ContinuousOn (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  continuousOn_derivWithin_Icc_of_contDiffOn_one hφ.1

/-- Indefinite Sturm–Liouville flux identity on $[0, p]$: for any `IsDispersionRobinEigenpair`,
$\int_0^p \bigl(\frac{(\varphi')^2}{H_p^3} - \mu \frac{\varphi^2}{H_p}\bigr) = \frac{\varphi'(p)
\varphi(p)}{H_p(p; s)^3}$. -/
theorem IsDispersionRobinEigenpair.integral_flux_eq (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {μ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ τ in (0 : ℝ)..p,
      (derivWithin φ (Icc (0 : ℝ) 1) τ) ^ 2 / (laminarDerivProfile Ω s τ) ^ 3 -
        μ * ((φ τ) ^ 2 / laminarDerivProfile Ω s τ)) =
      derivWithin φ (Icc (0 : ℝ) 1) p * φ p / (laminarDerivProfile Ω s p) ^ 3 := by
  let F : ℝ → ℝ := fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / (laminarDerivProfile Ω s τ) ^ 3 * φ τ
  let F' : ℝ → ℝ := fun τ ↦
    (derivWithin φ (Icc (0 : ℝ) 1) τ) ^ 2 / (laminarDerivProfile Ω s τ) ^ 3 -
      μ * ((φ τ) ^ 2 / laminarDerivProfile Ω s τ)
  have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
  have hdF : ∀ τ ∈ Icc (0 : ℝ) p, HasDerivWithinAt F (F' τ) (Icc (0 : ℝ) p) τ := fun τ hτ ↦ by
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := hsub hτ
    refine (((hφ.2.2.2.2 τ hτ1).mono hsub).mul
      ((hφ.hasDerivWithinAt_phi hτ1).mono hsub)).congr_deriv ?_
    dsimp only [F']; field_simp [laminarDerivProfile_ne_zero_of_admissible hs hτ1]; ring
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hcF' : ContinuousOn F' (Icc (0 : ℝ) 1) :=
    ((hφ.continuousOn_derivWithin.pow 2).div (hcHp.pow 3)
      fun τ hτ ↦ pow_ne_zero 3 (laminarDerivProfile_ne_zero_of_admissible hs hτ)).sub
      (continuousOn_const.mul ((hφ.continuousOn_phi.pow 2).div hcHp
        fun τ hτ ↦ laminarDerivProfile_ne_zero_of_admissible hs hτ))
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc hp.1 hdF (hcF'.mono hsub)]
  dsimp only [F]; rw [hφ.2.2.1, mul_zero, sub_zero, div_mul_eq_mul_div]

/-- Global Rayleigh quotient identity for `IsDispersionRobinEigenpair`:
$\mu \int_0^1 \frac{\varphi^2}{H_p} = \int_0^1 \frac{(\varphi')^2}{H_p^3} - \varphi(1)^2$. -/
theorem IsDispersionRobinEigenpair.rayleigh_identity (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {μ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) :
    μ * (∫ p in (0 : ℝ)..1, (φ p) ^ 2 / laminarDerivProfile Ω s p) =
      (∫ p in (0 : ℝ)..1, (derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 /
        (laminarDerivProfile Ω s p) ^ 3) - (φ 1) ^ 2 := by
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hflux := hφ.integral_flux_eq hΩ hs hp1
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hint1 : IntervalIntegrable (fun τ ↦ (derivWithin φ (Icc (0 : ℝ) 1) τ) ^ 2 /
      (laminarDerivProfile Ω s τ) ^ 3) volume 0 1 :=
    ((hφ.continuousOn_derivWithin.pow 2).div (hcHp.pow 3)
      fun τ hτ ↦ pow_ne_zero 3
        (laminarDerivProfile_ne_zero_of_admissible hs hτ)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun τ ↦ (φ τ) ^ 2 / laminarDerivProfile Ω s τ) volume 0 1 :=
    ((hφ.continuousOn_phi.pow 2).div hcHp
      fun τ hτ ↦ laminarDerivProfile_ne_zero_of_admissible hs hτ).intervalIntegrable_of_Icc
        zero_le_one
  rw [integral_sub hint1 (hint2.const_mul μ), intervalIntegral.integral_const_mul,
    hφ.2.2.2.1] at hflux
  have htop : (laminarDerivProfile Ω s 1) ^ 3 * φ 1 * φ 1 / (laminarDerivProfile Ω s 1) ^ 3 =
      (φ 1) ^ 2 := by
    have hne1 := laminarDerivProfile_ne_zero_of_admissible hs hp1
    field_simp [hne1]
  linarith

/-- Strict positivity of the weighted $L^2$ norm
$\int_0^1 \frac{\varphi(p)^2}{H_p(p; s)}\, dp > 0$ for any `IsDispersionRobinEigenpair`. -/
theorem IsDispersionRobinEigenpair.pos_weighted_sq_integral (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {μ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) :
    0 < ∫ p in (0 : ℝ)..1, (φ p) ^ 2 / laminarDerivProfile Ω s p := by
  obtain ⟨p₀, hp₀, hp₀_ne⟩ := hφ.2.1
  exact integral_pos zero_lt_one
    ((hφ.continuousOn_phi.pow 2).div (continuousOn_laminarDerivProfile hΩ hs)
      fun p hp ↦ laminarDerivProfile_ne_zero_of_admissible hs hp)
    (fun p hp ↦ div_nonneg (sq_nonneg _)
      (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))).le)
    ⟨p₀, hp₀, div_pos (sq_pos_of_ne_zero hp₀_ne) (laminarDerivProfile_pos (hs.radicand_pos hp₀))⟩

/-- Strict positivity of the Dirichlet energy
$\int_0^1 \frac{(\varphi'(p))^2}{H_p(p; s)^3}\, dp > 0$ for any `IsDispersionRobinEigenpair`. -/
theorem IsDispersionRobinEigenpair.pos_dirichlet_energy (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {μ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) :
    0 < ∫ p in (0 : ℝ)..1,
      (derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 / (laminarDerivProfile Ω s p) ^ 3 := by
  have hne_deriv : ∃ p₀ ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc (0 : ℝ) 1) p₀ ≠ 0 := by
    by_contra! hzero
    obtain ⟨p₁, hp₁, hp₁_ne⟩ := hφ.2.1
    have hsub : Icc (0 : ℝ) p₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp₁.2
    have hd : ∀ τ ∈ Icc (0 : ℝ) p₁, HasDerivWithinAt φ 0 (Icc (0 : ℝ) p₁) τ := fun τ hτ ↦ by
      simpa [hzero τ (hsub hτ)] using (hφ.hasDerivWithinAt_phi (hsub hτ)).mono hsub
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hp₁.1 hd continuousOn_const
    rw [intervalIntegral.integral_zero, hφ.2.2.1, sub_zero] at hint
    exact hp₁_ne hint.symm
  obtain ⟨p₀, hp₀, hp₀_ne⟩ := hne_deriv
  exact integral_pos zero_lt_one
    ((hφ.continuousOn_derivWithin.pow 2).div ((continuousOn_laminarDerivProfile hΩ hs).pow 3)
      fun p hp ↦ pow_ne_zero 3 (laminarDerivProfile_ne_zero_of_admissible hs hp))
    (fun p hp ↦ div_nonneg (sq_nonneg _)
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))) 3).le)
    ⟨p₀, hp₀, div_pos (sq_pos_of_ne_zero hp₀_ne)
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp₀)) 3)⟩

/-- Weighted Cauchy–Schwarz trace bound: for any $\varphi \in C^1([0, 1])$ with $\varphi(0) = 0$,
$\varphi(1)^2 \le I(s) \int_0^1 \frac{(\varphi'(p))^2}{H_p(p; s)^3}\, dp$. -/
theorem sq_apply_one_le_dispersion_mul_energy (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ} (hφ_c1 : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1))
    (hφ0 : φ 0 = 0) :
    (φ 1) ^ 2 ≤ laminarDispersionIntegral Ω s *
      ∫ p in (0 : ℝ)..1,
        (derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 / (laminarDerivProfile Ω s p) ^ 3 := by
  set A := laminarDispersionIntegral Ω s; set B := φ 1
  set E := ∫ p in (0 : ℝ)..1,
    (derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 / (laminarDerivProfile Ω s p) ^ 3
  have hc_dw := continuousOn_derivWithin_Icc_of_contDiffOn_one hφ_c1
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hB_int : (∫ p in (0 : ℝ)..1, derivWithin φ (Icc (0 : ℝ) 1) p) = B := by
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one
      (fun p hp ↦ (hφ_c1.differentiableOn one_ne_zero p hp).hasDerivWithinAt) hc_dw,
      hφ0, sub_zero]
  have hnonneg : 0 ≤ ∫ p in (0 : ℝ)..1,
      (laminarDerivProfile Ω s p) ^ 3 *
        (A * (derivWithin φ (Icc (0 : ℝ) 1) p / (laminarDerivProfile Ω s p) ^ 3) - B) ^ 2 :=
    integral_nonneg zero_le_one fun p hp ↦
      mul_nonneg (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).le (sq_nonneg _)
  have hcongr : EqOn
      (fun p ↦ (laminarDerivProfile Ω s p) ^ 3 *
        (A * (derivWithin φ (Icc (0 : ℝ) 1) p / (laminarDerivProfile Ω s p) ^ 3) - B) ^ 2)
      (fun p ↦ A ^ 2 * ((derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 / (laminarDerivProfile Ω s p) ^ 3) -
        2 * A * B * derivWithin φ (Icc (0 : ℝ) 1) p + B ^ 2 * (laminarDerivProfile Ω s p) ^ 3)
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro p hp; dsimp only
    have hne := laminarDerivProfile_ne_zero_of_admissible hs hp
    field_simp [hne]; ring
  have hintE : IntervalIntegrable
      (fun p ↦ (derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 / (laminarDerivProfile Ω s p) ^ 3)
      volume 0 1 :=
    ((hc_dw.pow 2).div (hcHp.pow 3)
      fun p hp ↦ pow_ne_zero 3
        (laminarDerivProfile_ne_zero_of_admissible hs hp)).intervalIntegrable_of_Icc zero_le_one
  have hint_dw := hc_dw.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hint_Hp3 : IntervalIntegrable (fun p ↦ (laminarDerivProfile Ω s p) ^ 3) volume 0 1 :=
    (hcHp.pow 3).intervalIntegrable_of_Icc zero_le_one
  rw [integral_congr hcongr,
    integral_add ((hintE.const_mul (A ^ 2)).sub (hint_dw.const_mul (2 * A * B)))
      (hint_Hp3.const_mul (B ^ 2)),
    integral_sub (hintE.const_mul (A ^ 2)) (hint_dw.const_mul (2 * A * B)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hB_int, ← laminarDispersionIntegral_apply] at hnonneg
  have hAE : 0 ≤ A * E - B ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith) (laminarDispersionIntegral_pos hΩ hs)
  linarith

/-- Supercritical Rayleigh positivity: whenever $I(s) < 1$, every Robin dispersion eigenpair
`IsDispersionRobinEigenpair` satisfies $\mu > 0$. -/
theorem IsDispersionRobinEigenpair.eigenvalue_pos_of_dispersion_lt_one
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {μ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hdisp : laminarDispersionIntegral Ω s < 1) {φ : ℝ → ℝ}
    (hφ : IsDispersionRobinEigenpair Ω s μ φ) : 0 < μ := by
  have hray := hφ.rayleigh_identity hΩ hs
  have hW_pos := hφ.pos_weighted_sq_integral hΩ hs
  have hlt : (φ 1) ^ 2 < ∫ p in (0 : ℝ)..1,
      (derivWithin φ (Icc (0 : ℝ) 1) p) ^ 2 / (laminarDerivProfile Ω s p) ^ 3 :=
    (sq_apply_one_le_dispersion_mul_energy hΩ hs hφ.1 hφ.2.2.1).trans_lt
      (mul_lt_of_lt_one_left (hφ.pos_dirichlet_energy hΩ hs) hdisp)
  exact pos_of_mul_pos_left (by linarith) hW_pos.le

/-- Exact integral formula for the weighted derivative $\varphi_1'(p) / H_p(p; s)^3$ of a
principal dispersion eigenpair on $[0, 1]$. -/
theorem IsPrincipalDispersionEigenpair.div_cube_derivWithin_eq
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {lam : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    {φ : ℝ → ℝ} (h : IsPrincipalDispersionEigenpair Ω s lam φ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    derivWithin φ (Icc (0 : ℝ) 1) p / (laminarDerivProfile Ω s p) ^ 3 =
      φ 1 + lam ^ 2 * ∫ τ in p..1, φ τ / laminarDerivProfile Ω s τ := by
  have hsub : Icc p 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hp.1
  have hc_rhs : ContinuousOn (fun τ ↦ -(lam ^ 2) * (φ τ / laminarDerivProfile Ω s τ))
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (h.robin.continuousOn_phi.div (continuousOn_laminarDerivProfile hΩ hs)
      fun τ hτ ↦ laminarDerivProfile_ne_zero_of_admissible hs hτ)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc hp.2
    (fun τ hτ ↦ (h.robin.2.2.2.2 τ (hsub hτ)).mono hsub) (hc_rhs.mono hsub)
  have htop : derivWithin φ (Icc (0 : ℝ) 1) 1 / (laminarDerivProfile Ω s 1) ^ 3 = φ 1 := by
    rw [h.robin.2.2.2.1, mul_div_cancel_left₀ _ (pow_ne_zero 3
      (laminarDerivProfile_ne_zero_of_admissible hs (right_mem_Icc.mpr zero_le_one)))]
  rw [htop, intervalIntegral.integral_const_mul] at hint
  linarith

/-- Lower bound $\varphi_1'(p) \ge \varphi_1(1) H_p(p; s)^3 > 0$ across $[0, 1]$ for any
`IsPrincipalDispersionEigenpair`. -/
theorem IsPrincipalDispersionEigenpair.derivWithin_ge_apply_one_mul_cube
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {lam : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    {φ : ℝ → ℝ} (h : IsPrincipalDispersionEigenpair Ω s lam φ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    φ 1 * (laminarDerivProfile Ω s p) ^ 3 ≤ derivWithin φ (Icc (0 : ℝ) 1) p := by
  have heq := h.div_cube_derivWithin_eq hΩ hs hp
  have hint_nn : 0 ≤ ∫ τ in p..1, φ τ / laminarDerivProfile Ω s τ := by
    refine integral_nonneg hp.2 fun τ hτ ↦ ?_
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hτ.1, hτ.2⟩
    have hφ_nn : 0 ≤ φ τ := by
      by_cases h0 : τ = 0
      · simp [h0, h.robin.2.2.1]
      · exact (h.phi_pos ⟨lt_of_le_of_ne hτ1.1 (Ne.symm h0), hτ1.2⟩).le
    exact div_nonneg hφ_nn (laminarDerivProfile_pos (hs.radicand_pos hτ1)).le
  exact (le_div_iff₀ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3)).mp
    (by nlinarith [h.lam_pos])

/-- Converse supercriticality: the existence of a principal dispersion eigenpair forces
`laminarDispersionIntegral` to be strictly less than $1$. -/
theorem IsPrincipalDispersionEigenpair.dispersion_lt_one (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {lam : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (h : IsPrincipalDispersionEigenpair Ω s lam φ) : laminarDispersionIntegral Ω s < 1 := by
  have hφ1_pos : 0 < φ 1 := h.phi_pos ⟨zero_lt_one, le_rfl⟩
  have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have heq0 := h.div_cube_derivWithin_eq hΩ hs hp0
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hint_pos : 0 < ∫ τ in (0 : ℝ)..1, φ τ / laminarDerivProfile Ω s τ :=
    integral_pos zero_lt_one
      (h.robin.continuousOn_phi.div hcHp
        fun τ hτ ↦ laminarDerivProfile_ne_zero_of_admissible hs hτ)
      (fun τ hτ ↦ div_nonneg (h.phi_pos hτ).le
        (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hτ))).le)
      ⟨1, hp1, div_pos hφ1_pos (laminarDerivProfile_pos (hs.radicand_pos hp1))⟩
  have hstrict0 : φ 1 * (laminarDerivProfile Ω s 0) ^ 3 < derivWithin φ (Icc (0 : ℝ) 1) 0 :=
    (lt_div_iff₀ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp0)) 3)).mp
      (by nlinarith [pow_pos h.lam_pos 2])
  have hlt_int := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun p ↦ φ 1 * (laminarDerivProfile Ω s p) ^ 3) zero_lt_one
    (continuousOn_const.mul (hcHp.pow 3)) h.robin.continuousOn_derivWithin
    (fun p hp ↦ h.derivWithin_ge_apply_one_mul_cube hΩ hs (Ioc_subset_Icc_self hp))
    ⟨0, hp0, hstrict0⟩
  rw [intervalIntegral.integral_const_mul, ← laminarDispersionIntegral_apply,
    integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one
      (fun p hp ↦ h.robin.hasDerivWithinAt_phi hp) h.robin.continuousOn_derivWithin,
    h.robin.2.2.1, sub_zero] at hlt_int
  exact (mul_lt_iff_lt_one_right hφ1_pos).mp hlt_int

/-- Nonexistence of principal dispersion eigenpairs in the subcritical/critical regime
$I(s) \ge 1$. -/
theorem not_isPrincipalDispersionEigenpair_of_one_le_dispersion
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hs : IsAdmissibleLaminarSpeed Ω s)
    (hdisp : 1 ≤ laminarDispersionIntegral Ω s) (lam : ℝ) (φ : ℝ → ℝ) :
    ¬ IsPrincipalDispersionEigenpair Ω s lam φ :=
  fun h ↦ not_lt_of_ge hdisp (h.dispersion_lt_one hΩ hs)

/-- Linear lower bound $\varphi_1(p) \ge c_1 p$ on $[0, 1]$ with $c_1 > 0$ for any
`IsPrincipalDispersionEigenpair`. -/
theorem IsPrincipalDispersionEigenpair.exists_pos_mul_le_phi (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {lam : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (h : IsPrincipalDispersionEigenpair Ω s lam φ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p ∈ Icc (0 : ℝ) 1, c₁ * p ≤ φ p := by
  have hφ1_pos : 0 < φ 1 := h.phi_pos ⟨zero_lt_one, le_rfl⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (continuousOn_laminarDerivProfile hΩ hs)
  have hm_pos : 0 < laminarDerivProfile Ω s p₀ := laminarDerivProfile_pos (hs.radicand_pos hp₀)
  refine ⟨φ 1 * (laminarDerivProfile Ω s p₀) ^ 3, by positivity, fun p hp ↦ ?_⟩
  have hsub : Icc (0 : ℝ) p ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hp.2
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hp.1
    (fun τ hτ ↦ (h.robin.hasDerivWithinAt_phi (hsub hτ)).mono hsub)
    (h.robin.continuousOn_derivWithin.mono hsub)
  rw [h.robin.2.2.1, sub_zero] at hftc
  have hmono := integral_mono_on hp.1 intervalIntegrable_const
    ((h.robin.continuousOn_derivWithin.mono hsub).intervalIntegrable_of_Icc (μ := volume) hp.1)
    fun τ hτ ↦ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le (hp₀_min (hsub hτ)) 3)
      hφ1_pos.le).trans (h.derivWithin_ge_apply_one_mul_cube hΩ hs (hsub hτ))
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm p _, hftc] at hmono

/-- Linear flux lower bound $\frac{\varphi_1'(p) \varphi_1(p)}{H_p(p; s)^3} \ge c_2 p$ on
$[0, 1]$ with $c_2 > 0$ for any `IsPrincipalDispersionEigenpair`. -/
theorem IsPrincipalDispersionEigenpair.exists_pos_mul_le_flux (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {lam : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ : ℝ → ℝ}
    (h : IsPrincipalDispersionEigenpair Ω s lam φ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ p ∈ Icc (0 : ℝ) 1,
      c₂ * p ≤ derivWithin φ (Icc (0 : ℝ) 1) p * φ p / (laminarDerivProfile Ω s p) ^ 3 := by
  have hφ1_pos : 0 < φ 1 := h.phi_pos ⟨zero_lt_one, le_rfl⟩
  obtain ⟨c₁, hc₁_pos, hφ_ge⟩ := h.exists_pos_mul_le_phi hΩ hs
  refine ⟨φ 1 * c₁, by positivity, fun p hp ↦ ?_⟩
  have hdiv_ge : φ 1 ≤ derivWithin φ (Icc (0 : ℝ) 1) p / (laminarDerivProfile Ω s p) ^ 3 :=
    (le_div_iff₀ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3)).mpr
      (h.derivWithin_ge_apply_one_mul_cube hΩ hs hp)
  calc φ 1 * c₁ * p = φ 1 * (c₁ * p) := by ring
    _ ≤ (derivWithin φ (Icc (0 : ℝ) 1) p / (laminarDerivProfile Ω s p) ^ 3) * φ p :=
      mul_le_mul hdiv_ge (hφ_ge p hp) (mul_nonneg hc₁_pos.le hp.1) (hφ1_pos.le.trans hdiv_ge)
    _ = derivWithin φ (Icc (0 : ℝ) 1) p * φ p / (laminarDerivProfile Ω s p) ^ 3 :=
      div_mul_eq_mul_div _ _ _

/-- Weighted Sturm–Liouville Wronskian derivative identity within $[0, 1]$ for any two Robin
dispersion eigenpairs $(\mu_1, \varphi_1)$ and $(\mu_2, \varphi_2)$. -/
theorem IsDispersionRobinEigenpair.hasDerivWithinAt_wronskian (hs : IsAdmissibleLaminarSpeed Ω s)
    {μ₁ μ₂ : ℝ} {φ₁ φ₂ : ℝ → ℝ} (h₁ : IsDispersionRobinEigenpair Ω s μ₁ φ₁)
    (h₂ : IsDispersionRobinEigenpair Ω s μ₂ φ₂) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun x ↦
        (derivWithin φ₁ (Icc (0 : ℝ) 1) x * φ₂ x - φ₁ x * derivWithin φ₂ (Icc (0 : ℝ) 1) x) /
          (laminarDerivProfile Ω s x) ^ 3)
      ((μ₂ - μ₁) * (φ₁ τ * φ₂ τ / laminarDerivProfile Ω s τ)) (Icc (0 : ℝ) 1) τ := by
  have heqW : EqOn
      (fun x ↦
        (derivWithin φ₁ (Icc (0 : ℝ) 1) x * φ₂ x - φ₁ x * derivWithin φ₂ (Icc (0 : ℝ) 1) x) /
          (laminarDerivProfile Ω s x) ^ 3)
      (fun x ↦
        (derivWithin φ₁ (Icc (0 : ℝ) 1) x / (laminarDerivProfile Ω s x) ^ 3) * φ₂ x -
          φ₁ x * (derivWithin φ₂ (Icc (0 : ℝ) 1) x / (laminarDerivProfile Ω s x) ^ 3))
      (Icc (0 : ℝ) 1) := fun _ _ ↦ by dsimp only; ring
  have hd_sub := ((h₁.2.2.2.2 τ hτ).mul (h₂.hasDerivWithinAt_phi hτ)).sub
    ((h₁.hasDerivWithinAt_phi hτ).mul (h₂.2.2.2.2 τ hτ))
  refine (hd_sub.congr heqW (heqW hτ)).congr_deriv ?_
  have hne := laminarDerivProfile_ne_zero_of_admissible hs hτ
  field_simp [hne]; ring

/-- Uniqueness of the principal spatial decay rate: any two principal dispersion eigenpairs
$(\lambda_1, \varphi_1)$ and $(\widetilde{\lambda}_1, \widetilde{\varphi}_1)$ for $(\Omega, s)$
satisfy $\lambda_1 = \widetilde{\lambda}_1$. -/
theorem IsPrincipalDispersionEigenpair.lam_eq (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {lam₁ lam₂ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsPrincipalDispersionEigenpair Ω s lam₁ φ₁)
    (h₂ : IsPrincipalDispersionEigenpair Ω s lam₂ φ₂) : lam₁ = lam₂ := by
  let W : ℝ → ℝ := fun τ ↦
    (derivWithin φ₁ (Icc 0 1) τ * φ₂ τ - φ₁ τ * derivWithin φ₂ (Icc 0 1) τ) /
      (laminarDerivProfile Ω s τ) ^ 3
  let W' : ℝ → ℝ := fun τ ↦ (lam₂ ^ 2 - lam₁ ^ 2) * (φ₁ τ * φ₂ τ / laminarDerivProfile Ω s τ)
  have hcProd : ContinuousOn (fun τ ↦ φ₁ τ * φ₂ τ / laminarDerivProfile Ω s τ) (Icc (0 : ℝ) 1) :=
    (h₁.robin.continuousOn_phi.mul h₂.robin.continuousOn_phi).div
      (continuousOn_laminarDerivProfile hΩ hs)
      fun τ hτ ↦ laminarDerivProfile_ne_zero_of_admissible hs hτ
  have hW0 : W 0 = 0 := by simp [W, h₁.robin.2.2.1, h₂.robin.2.2.1]
  have hW1 : W 1 = 0 := by dsimp only [W]; rw [h₁.robin.2.2.2.1, h₂.robin.2.2.2.1]; ring
  have hint_full := integral_eq_sub_of_hasDerivWithinAt_Icc (f := W) (f' := W') zero_le_one
    (fun τ hτ ↦ h₁.robin.hasDerivWithinAt_wronskian hs h₂.robin hτ) (continuousOn_const.mul hcProd)
  rw [hW1, hW0, sub_zero, intervalIntegral.integral_const_mul] at hint_full
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hint_pos : 0 < ∫ τ in (0 : ℝ)..1, φ₁ τ * φ₂ τ / laminarDerivProfile Ω s τ :=
    integral_pos zero_lt_one hcProd
      (fun τ hτ ↦ div_nonneg (mul_nonneg (h₁.phi_pos hτ).le (h₂.phi_pos hτ).le)
        (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hτ))).le)
      ⟨1, hp1, div_pos (mul_pos (h₁.phi_pos ⟨zero_lt_one, le_rfl⟩)
        (h₂.phi_pos ⟨zero_lt_one, le_rfl⟩)) (laminarDerivProfile_pos (hs.radicand_pos hp1))⟩
  have h0 := (mul_eq_zero.mp hint_full).resolve_right hint_pos.ne'
  nlinarith [h₁.lam_pos, h₂.lam_pos]

/-- Proportionality of principal dispersion eigenprofiles on $[0, 1]$: any two principal dispersion
eigenpairs $(\lambda_1, \varphi_1)$ and $(\widetilde{\lambda}_1, \widetilde{\varphi}_1)$ for
$(\Omega, s)$ satisfy $\varphi_1(p) = (\varphi_1(1) / \widetilde{\varphi}_1(1))
\widetilde{\varphi}_1(p)$ for all $p \in [0, 1]$. -/
theorem IsPrincipalDispersionEigenpair.phi_eq (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {lam₁ lam₂ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsPrincipalDispersionEigenpair Ω s lam₁ φ₁)
    (h₂ : IsPrincipalDispersionEigenpair Ω s lam₂ φ₂) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    φ₁ p = (φ₁ 1 / φ₂ 1) * φ₂ p := by
  by_cases hp0 : p = 0
  · simp [hp0, h₁.robin.2.2.1, h₂.robin.2.2.1]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
    have hlam_eq := h₁.lam_eq hΩ hs h₂
    let W : ℝ → ℝ := fun τ ↦
      (derivWithin φ₁ (Icc 0 1) τ * φ₂ τ - φ₁ τ * derivWithin φ₂ (Icc 0 1) τ) /
        (laminarDerivProfile Ω s τ) ^ 3
    have hdW_zero : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W 0 (Icc (0 : ℝ) 1) τ := fun τ hτ ↦
      (h₁.robin.hasDerivWithinAt_wronskian hs h₂.robin hτ).congr_deriv (by rw [hlam_eq]; ring)
    have hW0 : W 0 = 0 := by simp [W, h₁.robin.2.2.1, h₂.robin.2.2.1]
    have hW_zero : ∀ τ ∈ Icc (0 : ℝ) 1, W τ = 0 := fun τ hτ ↦ by
      have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hτ.2
      have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hτ.1
        (fun x hx ↦ (hdW_zero x (hsub hx)).mono hsub) continuousOn_const
      simp [hW0] at hftc; exact hftc.symm
    have hsub_p : Icc p 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hp.1
    have hd_quot : ∀ τ ∈ Icc p 1, HasDerivWithinAt (fun x ↦ φ₁ x / φ₂ x) 0 (Icc p 1) τ :=
      fun τ hτ ↦ by
        have hτ1 : τ ∈ Icc (0 : ℝ) 1 := hsub_p hτ
        refine (((h₁.robin.hasDerivWithinAt_phi hτ1).mono hsub_p).div
          ((h₂.robin.hasDerivWithinAt_phi hτ1).mono hsub_p)
          (h₂.phi_pos ⟨hp_pos.trans_le hτ.1, hτ.2⟩).ne').congr_deriv ?_
        have hnum : derivWithin φ₁ (Icc 0 1) τ * φ₂ τ - φ₁ τ * derivWithin φ₂ (Icc 0 1) τ = 0 :=
          (div_eq_zero_iff.mp (hW_zero τ hτ1)).resolve_right
            (pow_ne_zero 3 (laminarDerivProfile_ne_zero_of_admissible hs hτ1))
        rw [hnum, zero_div]
    have hftc_q := integral_eq_sub_of_hasDerivWithinAt_Icc hp.2 hd_quot continuousOn_const
    rw [intervalIntegral.integral_zero] at hftc_q
    exact (div_eq_iff (h₂.phi_pos ⟨hp_pos, hp.2⟩).ne').mp (by linarith)

end DispersionSpectralCalculus

end WaterWave
