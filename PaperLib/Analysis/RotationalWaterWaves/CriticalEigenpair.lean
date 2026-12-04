module

public import PaperLib.Analysis.RotationalWaterWaves.DispersionSpectrum
public import PaperLib.Analysis.ODE.Wronskian

import PaperLib.Analysis.RotationalWaterWaves.StripHolder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Near-Critical Principal Dispersion Eigenpairs

For a $C^1([0, 1])$ vorticity $\omega$ and an admissible critical laminar speed $s_c$ satisfying
$I(s_c) = 1$, this module constructs the near-critical principal Sturm–Liouville dispersion
eigenpair $(\lambda_1(s), \varphi_1(\cdot; s))$ for supercritical speeds $s \in (s_c, s_c + \delta)$
via Dyson-propagator shooting and proves quantitative bounds $\lambda_1(s)^2 \le C (1 - I(s)) \to 0$
together with uniform $C^2([0, 1])$ and KdV-coefficient bounds on $\varphi_1$.

## Main declarations

- `WaterWave.clampedLaminarDeriv`: continuous global extension of `laminarDerivProfile Ω s` from
  $[0, 1]$ to $\mathbb{R}$.
- `WaterWave.slShoot`: fundamental shooting trajectory $(\psi, \chi)$ solving
  $\psi' = H_p^3 \chi$, $\chi' = -\mu \psi / H_p$ with $(\psi(0), \chi(0)) = (0, 1)$.
- `WaterWave.exists_critical_eigenpair_family`: uniform near-critical existence of normalized
  principal eigenpairs $(\lambda_1(s), \varphi_1(\cdot; s))$ with quantitative decay-rate,
  derivative, and KdV-coefficient bounds.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Clamped laminar shear profile and uniform near-critical bounds -/

section ClampedLaminar

/-- Continuous global extension of `laminarDerivProfile Ω s` from $[0, 1]$ to $\mathbb{R}$ by
clamping the vertical coordinate to $[0, 1]$. -/
noncomputable def clampedLaminarDeriv (Ω : ℝ → ℝ) (s p : ℝ) : ℝ :=
  laminarDerivProfile Ω s (Set.projIcc (0 : ℝ) 1 zero_le_one p)

lemma clampedLaminarDeriv_eq_of_mem_Icc (Ω : ℝ → ℝ) (s : ℝ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    clampedLaminarDeriv Ω s p = laminarDerivProfile Ω s p := by
  simp [clampedLaminarDeriv, Set.projIcc_of_mem zero_le_one hp]

theorem continuous_clampedLaminarDeriv {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    Continuous (clampedLaminarDeriv Ω s) :=
  (continuousOn_laminarDerivProfile hΩ hs).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun p ↦
      (Set.projIcc (0 : ℝ) 1 zero_le_one p).2

/-- Uniform positivity, upper bound, and derivative bounds for `laminarDerivProfile` on
$[s_c, s_c + 1] \times [0, 1]$ when $\omega \in C^1([0, 1])$ and $s_c$ is admissible. -/
theorem exists_uniform_laminar_bounds {ω : ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1))
    {s_c : ℝ} (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c) :
    ∃ m₀ M₀ Mω : ℝ, 0 < m₀ ∧ m₀ ≤ M₀ ∧ 0 ≤ Mω ∧
      (∀ s ∈ Icc s_c (s_c + 1), IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) ∧
      (∀ s ∈ Icc s_c (s_c + 1), ∀ p ∈ Icc (0 : ℝ) 1,
        m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
        laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀) ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        |ω p| ≤ Mω ∧ |derivWithin ω (Icc (0 : ℝ) 1) p| ≤ Mω) := by
  set Ω := vorticityPrimitive ω
  have hω_cont : ContinuousOn ω (Icc (0 : ℝ) 1) := hω.continuousOn
  have hΩ_cont : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω_cont
  have hadm : ∀ s ∈ Icc s_c (s_c + 1), IsAdmissibleLaminarSpeed Ω s :=
    fun s hs ↦ hsc.of_le hs.1
  have hcont_unc := continuousOn_uncurry_laminarDerivProfile hΩ_cont hadm
  have hcomp : IsCompact (Icc s_c (s_c + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc s_c (s_c + 1) ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(s_c, 0), ⟨left_mem_Icc.mpr (by linarith), left_mem_Icc.mpr zero_le_one⟩⟩
  obtain ⟨z_min, hz_min, hmin⟩ := hcomp.exists_isMinOn hne hcont_unc
  obtain ⟨z_max, hz_max, hmax⟩ := hcomp.exists_isMaxOn hne hcont_unc
  have hm₀_pos : 0 < laminarDerivProfile Ω z_min.1 z_min.2 :=
    laminarDerivProfile_pos ((hadm z_min.1 hz_min.1).radicand_pos hz_min.2)
  have hm₀_le :
      laminarDerivProfile Ω z_min.1 z_min.2 ≤ laminarDerivProfile Ω z_max.1 z_max.2 :=
    hmin hz_max
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hω_cont
  have hω'_cont : ContinuousOn (derivWithin ω (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) ω (Icc (0 : ℝ) 1) := hω
    exact contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp
      h1).2.2
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hω'_cont
  refine ⟨laminarDerivProfile Ω z_min.1 z_min.2, laminarDerivProfile Ω z_max.1 z_max.2,
    max (max B₀ B₁) 0, hm₀_pos, hm₀_le, le_max_right _ _, hadm,
    fun s hs p hp ↦
      ⟨hmin (show (s, p) ∈ Icc s_c (s_c + 1) ×ˢ Icc (0 : ℝ) 1 from ⟨hs, hp⟩),
       hmax (show (s, p) ∈ Icc s_c (s_c + 1) ×ˢ Icc (0 : ℝ) 1 from ⟨hs, hp⟩)⟩,
    fun p hp ↦
      ⟨(hB₀ p hp).trans (le_trans (le_max_left _ _) (le_max_left _ _)),
       (hB₁ p hp).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩⟩

end ClampedLaminar

/-! ### Shooting ODE for the Sturm–Liouville dispersion problem -/

section ShootingODE

/-- The linear operator path $M(p)(\psi, \chi) = (a(p)^3 \chi, -\mu \psi / a(p))$ on
$\mathbb{R} \times \mathbb{R}$ governing the Sturm–Liouville shooting system. -/
noncomputable def slMatrix (Ω : ℝ → ℝ) (s μ p : ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let a := clampedLaminarDeriv Ω s p
  (a ^ 3) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) +
    (-μ / a) • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

@[simp] lemma slMatrix_apply (Ω : ℝ → ℝ) (s μ p : ℝ) (v : ℝ × ℝ) :
    slMatrix Ω s μ p v =
      (clampedLaminarDeriv Ω s p ^ 3 * v.2, -μ / clampedLaminarDeriv Ω s p * v.1) := by
  simp [slMatrix, ContinuousLinearMap.prod_apply]

lemma continuous_slMatrix {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (μ : ℝ) :
    Continuous (slMatrix Ω s μ) := by
  have ha := continuous_clampedLaminarDeriv hΩ hs
  have ha_ne : ∀ p : ℝ, clampedLaminarDeriv Ω s p ≠ 0 := fun p ↦
    (laminarDerivProfile_pos (hs.radicand_pos (Set.projIcc (0 : ℝ) 1 zero_le_one p).2)).ne'
  exact ((ha.pow 3).smul continuous_const).add
    ((continuous_const.div ha ha_ne).smul continuous_const)

/-- The fundamental shooting solution $(\psi(p; \mu), \chi(p; \mu))$ solving
$\psi' = a^3 \chi$, $\chi' = -\mu \psi / a$ with $(\psi(0), \chi(0)) = (0, 1)$. -/
noncomputable def slShoot (Ω : ℝ → ℝ) (s μ p : ℝ) : ℝ × ℝ :=
  TauCeti.linearPropagator (slMatrix Ω s μ) p 0 (0, 1)

lemma slShoot_zero (Ω : ℝ → ℝ) (s μ : ℝ) : slShoot Ω s μ 0 = (0, 1) := by
  simp [slShoot, TauCeti.linearPropagator_zero_right, TauCeti.dysonSeriesLeft_zero]

theorem hasDerivAt_slShoot {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (μ p : ℝ) :
    HasDerivAt (slShoot Ω s μ) (slMatrix Ω s μ p (slShoot Ω s μ p)) p :=
  TauCeti.hasDerivAt_linearPropagator_apply (continuous_slMatrix hΩ hs μ) 0 (0, 1) p

lemma hasDerivAt_slShoot_fst {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (μ p : ℝ) :
    HasDerivAt (fun τ ↦ (slShoot Ω s μ τ).1)
      (clampedLaminarDeriv Ω s p ^ 3 * (slShoot Ω s μ p).2) p :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (p := slShoot Ω s μ p)).comp_hasDerivAt p
    (hasDerivAt_slShoot hΩ hs μ p)).congr_deriv (by simp [slMatrix_apply])

lemma hasDerivAt_slShoot_snd {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (μ p : ℝ) :
    HasDerivAt (fun τ ↦ (slShoot Ω s μ τ).2)
      (-μ / clampedLaminarDeriv Ω s p * (slShoot Ω s μ p).1) p :=
  ((hasFDerivAt_snd (𝕜 := ℝ) (p := slShoot Ω s μ p)).comp_hasDerivAt p
    (hasDerivAt_slShoot hΩ hs μ p)).congr_deriv (by simp [slMatrix_apply])

/-- At $\mu = 0$, the shooting trajectory is $(\int_0^p a(\tau)^3\,d\tau, 1)$. -/
theorem slShoot_zero_mu {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    slShoot Ω s 0 p = (∫ τ in (0 : ℝ)..p, laminarDerivProfile Ω s τ ^ 3, 1) := by
  have ha := continuous_clampedLaminarDeriv hΩ hs
  set w : ℝ → ℝ × ℝ := fun t ↦
    (∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3, 1)
  have hw0 : w 0 = (0, 1) := by simp [w]
  have hwd : ∀ t : ℝ, HasDerivAt w (slMatrix Ω s 0 t (w t)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..τ, clampedLaminarDeriv Ω s u ^ 3)
        (clampedLaminarDeriv Ω s t ^ 3) t :=
      ((ha.pow 3).integral_hasStrictDerivAt 0 t).hasDerivAt
    have hd2 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    refine (HasDerivAt.prodMk hd1 hd2).congr_deriv ?_
    simp [w, slMatrix_apply]
  have heq : w p = slShoot Ω s 0 p := by
    have h := TauCeti.eq_linearPropagator_apply (continuous_slMatrix hΩ hs 0) hwd p 0
    simpa [slShoot, hw0] using h
  rw [← heq]
  refine Prod.ext ?_ rfl
  refine integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hp.1] at hτ
  rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s ⟨hτ.1, hτ.2.trans hp.2⟩]

/-- Gronwall bound on $[0, 1]$ for any $C^1$ path $y : \mathbb{R} \to \mathbb{R} \times \mathbb{R}$
with $y(0) = 0$ satisfying $\|y'(t)\| \le K \|y(t)\| + B$ on $[0, 1]$. -/
private lemma gronwall_pair_Icc {y y' : ℝ → ℝ × ℝ} {K B : ℝ} (hK : 0 < K)
    (hy0 : y 0 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (y' t) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖y' t‖ ≤ K * ‖y t‖ + B)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ‖y p‖ ≤ (B / K) * (Real.exp (K * p) - 1) := by
  have hcont : ContinuousOn y (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt y (y' t) (Ici t) t := fun t ht ↦
    (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
  have h0 : ‖y 0‖ ≤ 0 := by simp [hy0]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := y) (f' := y') (a := 0) (b := 1) (δ := 0) (K := K) (ε := B)
    hcont hder h0 (fun t ht ↦ hbound t ⟨ht.1, ht.2.le⟩) p hp
  simpa [gronwallBound, hK.ne', mul_zero, zero_add, sub_zero] using hgron

/-- Uniform norm bound on `slMatrix Ω s μ p` when $m_0 \le a_s \le M_0$. -/
private lemma norm_slMatrix_apply_le {Ω : ℝ → ℝ} {s m₀ M₀ : ℝ}
    (hm₀ : 0 < m₀) (hbdd : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p ∧
      laminarDerivProfile Ω s p ≤ M₀) (μ p : ℝ) (v : ℝ × ℝ) :
    ‖slMatrix Ω s μ p v‖ ≤ max (M₀ ^ 3) (|μ| / m₀) * ‖v‖ := by
  have hp' := (Set.projIcc (0 : ℝ) 1 zero_le_one p).2
  have ha_lo : m₀ ≤ clampedLaminarDeriv Ω s p := (hbdd _ hp').1
  have ha_hi : clampedLaminarDeriv Ω s p ≤ M₀ := (hbdd _ hp').2
  have ha_pos : 0 < clampedLaminarDeriv Ω s p := hm₀.trans_le ha_lo
  have hM₀ : 0 < M₀ := ha_pos.trans_le ha_hi
  rw [slMatrix_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · rw [abs_mul, abs_of_pos (pow_pos ha_pos 3)]
    calc clampedLaminarDeriv Ω s p ^ 3 * |v.2|
        ≤ M₀ ^ 3 * ‖v‖ := mul_le_mul (pow_le_pow_left₀ ha_pos.le ha_hi 3)
          (le_max_right _ _) (abs_nonneg _) (by positivity)
      _ ≤ max (M₀ ^ 3) (|μ| / m₀) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v)
  · rw [abs_mul, abs_div, abs_neg, abs_of_pos ha_pos]
    calc |μ| / clampedLaminarDeriv Ω s p * |v.1|
        ≤ (|μ| / m₀) * ‖v‖ := mul_le_mul
          (div_le_div_of_nonneg_left (abs_nonneg μ) hm₀ ha_lo)
          (le_max_left _ _) (abs_nonneg _) (by positivity)
      _ ≤ max (M₀ ^ 3) (|μ| / m₀) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- Uniform bound on `slShoot Ω s μ p` for $|\mu| \le 1$ and $p \in [0, 1]$. -/
private lemma norm_slShoot_le {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ M₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀)
    (hbdd : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p ∧
      laminarDerivProfile Ω s p ≤ M₀)
    {μ : ℝ} (hμ : |μ| ≤ 1) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ‖slShoot Ω s μ p‖ ≤ Real.exp (max (M₀ ^ 3) (1 / m₀) * p) := by
  set K := max (M₀ ^ 3) (1 / m₀)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hcont : ContinuousOn (slShoot Ω s μ) (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hasDerivAt_slShoot hΩ hs μ t).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (slShoot Ω s μ) (slMatrix Ω s μ t (slShoot Ω s μ t)) (Ici t) t :=
    fun t _ ↦ (hasDerivAt_slShoot hΩ hs μ t).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖slMatrix Ω s μ t (slShoot Ω s μ t)‖ ≤ K * ‖slShoot Ω s μ t‖ + 0 := by
    intro t _
    rw [add_zero]
    refine (norm_slMatrix_apply_le hm₀ hbdd μ t _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (max_le_max_left _ (div_le_div_of_nonneg_right hμ hm₀.le)) (norm_nonneg _)
  have h0 : ‖slShoot Ω s μ 0‖ ≤ 1 := by simp [slShoot_zero]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := slShoot Ω s μ) (a := 0) (b := 1) (δ := 1) (K := K) (ε := 0)
    hcont hder h0 hbound p hp
  simpa [gronwallBound, hK.ne', sub_zero] using hgron

/-- Lipschitz continuity of $\mu \mapsto \mathrm{slShoot}(\Omega, s, \mu, p)$ on $[-1, 1]$ with a
uniform constant depending only on $(m_0, M_0)$. -/
private lemma norm_slShoot_sub_le {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ M₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀)
    (hbdd : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p ∧
      laminarDerivProfile Ω s p ≤ M₀)
    {μ₁ μ₂ : ℝ} (hμ₁ : |μ₁| ≤ 1) (hμ₂ : |μ₂| ≤ 1)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ‖slShoot Ω s μ₁ p - slShoot Ω s μ₂ p‖ ≤
      (Real.exp (max (M₀ ^ 3) (1 / m₀)) / m₀ *
        (Real.exp (max (M₀ ^ 3) (1 / m₀)) - 1) /
          max (M₀ ^ 3) (1 / m₀)) * |μ₁ - μ₂| := by
  set K := max (M₀ ^ 3) (1 / m₀)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set B := (Real.exp K / m₀) * |μ₁ - μ₂|
  have hB : 0 ≤ B := by positivity
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ slShoot Ω s μ₁ τ - slShoot Ω s μ₂ τ)
        (slMatrix Ω s μ₁ t (slShoot Ω s μ₁ t) -
          slMatrix Ω s μ₂ t (slShoot Ω s μ₂ t)) t :=
    fun t _ ↦ (hasDerivAt_slShoot hΩ hs μ₁ t).sub (hasDerivAt_slShoot hΩ hs μ₂ t)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖slMatrix Ω s μ₁ t (slShoot Ω s μ₁ t) -
          slMatrix Ω s μ₂ t (slShoot Ω s μ₂ t)‖ ≤
        K * ‖slShoot Ω s μ₁ t - slShoot Ω s μ₂ t‖ + B := by
    intro t ht
    have hsplit :
        slMatrix Ω s μ₁ t (slShoot Ω s μ₁ t) - slMatrix Ω s μ₂ t (slShoot Ω s μ₂ t) =
        slMatrix Ω s μ₁ t (slShoot Ω s μ₁ t - slShoot Ω s μ₂ t) +
          (slMatrix Ω s μ₁ t (slShoot Ω s μ₂ t) -
            slMatrix Ω s μ₂ t (slShoot Ω s μ₂ t)) := by
      rw [map_sub]; abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_slMatrix_apply_le hm₀ hbdd μ₁ t _).trans ?_
      exact mul_le_mul_of_nonneg_right
        (max_le_max_left _ (div_le_div_of_nonneg_right hμ₁ hm₀.le)) (norm_nonneg _)
    · have ha_lo : m₀ ≤ clampedLaminarDeriv Ω s t :=
        (hbdd _ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2).1
      have ha_pos : 0 < clampedLaminarDeriv Ω s t := hm₀.trans_le ha_lo
      have hdiff_eq :
          slMatrix Ω s μ₁ t (slShoot Ω s μ₂ t) - slMatrix Ω s μ₂ t (slShoot Ω s μ₂ t) =
          (0, -(μ₁ - μ₂) / clampedLaminarDeriv Ω s t * (slShoot Ω s μ₂ t).1) := by
        ext <;> simp [slMatrix_apply]; ring
      rw [hdiff_eq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
        abs_mul, abs_div, abs_neg, abs_of_pos ha_pos]
      have h2 := norm_slShoot_le hΩ hs hm₀ hbdd hμ₂ ht
      have hexp : Real.exp (K * t) ≤ Real.exp K :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have hv1 : |(slShoot Ω s μ₂ t).1| ≤ Real.exp K :=
        (le_max_left _ _ : |(slShoot Ω s μ₂ t).1| ≤
          ‖slShoot Ω s μ₂ t‖).trans (h2.trans hexp)
      calc |μ₁ - μ₂| / clampedLaminarDeriv Ω s t * |(slShoot Ω s μ₂ t).1|
          ≤ (|μ₁ - μ₂| / m₀) * Real.exp K := mul_le_mul
            (div_le_div_of_nonneg_left (abs_nonneg _) hm₀ ha_lo) hv1
            (abs_nonneg _) (by positivity)
        _ = B := by dsimp only [B]; ring
  have hgron := gronwall_pair_Icc hK (by simp [slShoot_zero]) hd hbound hp
  refine hgron.trans ?_
  have hexp : Real.exp (K * p) - 1 ≤ Real.exp K - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [hp.2])) 1
  have hrew : B / K * (Real.exp K - 1) =
      Real.exp K / m₀ * (Real.exp K - 1) / K * |μ₁ - μ₂| := by dsimp only [B]; ring
  rw [← hrew]
  exact mul_le_mul_of_nonneg_left hexp (div_nonneg hB hK.le)

/-- First-order Taylor expansion of `slShoot Ω s μ` around $\mu = 0$ with a uniform $O(\mu^2)$
remainder bound on $[0, 1]$. -/
private lemma slShoot_taylor_error {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ M₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀)
    (hbdd : ∀ p ∈ Icc (0 : ℝ) 1, m₀ ≤ laminarDerivProfile Ω s p ∧
      laminarDerivProfile Ω s p ≤ M₀) {μ : ℝ} (hμ : |μ| ≤ 1) :
    let Φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3
    let χ₁ : ℝ → ℝ :=
      fun t ↦ -∫ τ in (0 : ℝ)..t, Φ τ / clampedLaminarDeriv Ω s τ
    let ψ₁ : ℝ → ℝ :=
      fun t ↦ ∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3 * χ₁ τ
    ∀ p ∈ Icc (0 : ℝ) 1,
      ‖slShoot Ω s μ p - (Φ p + μ * ψ₁ p, 1 + μ * χ₁ p)‖ ≤
        ((M₀ ^ 6 / m₀ ^ 2) / max (M₀ ^ 3) (1 / m₀) *
          (Real.exp (max (M₀ ^ 3) (1 / m₀)) - 1)) * μ ^ 2 := by
  intro Φ χ₁ ψ₁ p hp
  have hM₀ : 0 < M₀ := hm₀.trans_le ((hbdd 0 (left_mem_Icc.mpr zero_le_one)).1.trans
    (hbdd 0 (left_mem_Icc.mpr zero_le_one)).2)
  have ha := continuous_clampedLaminarDeriv hΩ hs
  have ha_ne : ∀ t : ℝ, clampedLaminarDeriv Ω s t ≠ 0 := fun t ↦
    (laminarDerivProfile_pos (hs.radicand_pos (Set.projIcc (0 : ℝ) 1 zero_le_one t).2)).ne'
  have hΦ_cont : Continuous Φ := intervalIntegral.continuous_primitive (fun a b ↦
    (ha.pow 3).intervalIntegrable a b) 0
  have hχ₁_cont : Continuous χ₁ := (intervalIntegral.continuous_primitive (fun a b ↦
    (hΦ_cont.div ha ha_ne).intervalIntegrable a b) 0).neg
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (clampedLaminarDeriv Ω s t ^ 3) t := fun t ↦
    ((ha.pow 3).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hχ₁_deriv : ∀ t : ℝ,
      HasDerivAt χ₁ (-(Φ t / clampedLaminarDeriv Ω s t)) t := fun t ↦
    (((hΦ_cont.div ha ha_ne).integral_hasStrictDerivAt 0 t).hasDerivAt).neg
  have hψ₁_deriv : ∀ t : ℝ,
      HasDerivAt ψ₁ (clampedLaminarDeriv Ω s t ^ 3 * χ₁ t) t := fun t ↦
    (((ha.pow 3).mul hχ₁_cont).integral_hasStrictDerivAt 0 t).hasDerivAt
  set R : ℝ → ℝ × ℝ :=
    fun t ↦ slShoot Ω s μ t - (Φ t + μ * ψ₁ t, 1 + μ * χ₁ t)
  set K := max (M₀ ^ 3) (1 / m₀)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR0 : R 0 = 0 := by simp [R, slShoot_zero, Φ, χ₁, ψ₁]
  have hRd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt R (slMatrix Ω s μ t (R t) +
        (0, -μ ^ 2 / clampedLaminarDeriv Ω s t * ψ₁ t)) t := by
    intro t _
    have h1 : HasDerivAt (fun τ ↦ (Φ τ + μ * ψ₁ τ, 1 + μ * χ₁ τ))
        (clampedLaminarDeriv Ω s t ^ 3 + μ * (clampedLaminarDeriv Ω s t ^ 3 * χ₁ t),
          0 + μ * -(Φ t / clampedLaminarDeriv Ω s t)) t :=
      HasDerivAt.prodMk ((hΦ_deriv t).add ((hψ₁_deriv t).const_mul μ))
        ((hasDerivAt_const t (1 : ℝ)).add ((hχ₁_deriv t).const_mul μ))
    refine ((hasDerivAt_slShoot hΩ hs μ t).sub h1).congr_deriv ?_
    ext <;> simp [R, slMatrix_apply] <;> ring
  have hΦ_le : ∀ t ∈ Icc (0 : ℝ) 1, |Φ t| ≤ M₀ ^ 3 := fun t ht ↦ by
    have h1 : ‖∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3‖ ≤
        M₀ ^ 3 * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ by
        have hτ' := (Set.projIcc (0 : ℝ) 1 zero_le_one τ).2
        dsimp only [clampedLaminarDeriv]
        rw [Real.norm_eq_abs, abs_of_pos (pow_pos (hm₀.trans_le (hbdd _ hτ').1) 3)]
        exact pow_le_pow_left₀ (hm₀.trans_le (hbdd _ hτ').1).le (hbdd _ hτ').2 3
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hχ₁_le : ∀ t ∈ Icc (0 : ℝ) 1, |χ₁ t| ≤ M₀ ^ 3 / m₀ := fun t ht ↦ by
    dsimp only [χ₁]
    rw [abs_neg]
    have h1 : ‖∫ τ in (0 : ℝ)..t, Φ τ / clampedLaminarDeriv Ω s τ‖ ≤
        (M₀ ^ 3 / m₀) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        have ha_lo : m₀ ≤ clampedLaminarDeriv Ω s τ :=
          (hbdd _ (Set.projIcc (0 : ℝ) 1 zero_le_one τ).2).1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hm₀.trans_le ha_lo)]
        exact div_le_div₀ (by positivity) (hΦ_le τ hτ1) hm₀ ha_lo
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hψ₁_le : ∀ t ∈ Icc (0 : ℝ) 1, |ψ₁ t| ≤ M₀ ^ 6 / m₀ := fun t ht ↦ by
    have h1 : ‖∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3 * χ₁ τ‖ ≤
        (M₀ ^ 6 / m₀) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        have hτ' := (Set.projIcc (0 : ℝ) 1 zero_le_one τ).2
        dsimp only [clampedLaminarDeriv]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (hm₀.trans_le (hbdd _ hτ').1) 3)]
        calc laminarDerivProfile Ω s (Set.projIcc (0 : ℝ) 1 zero_le_one τ) ^ 3 * |χ₁ τ|
            ≤ M₀ ^ 3 * (M₀ ^ 3 / m₀) := mul_le_mul
              (pow_le_pow_left₀ (hm₀.trans_le (hbdd _ hτ').1).le (hbdd _ hτ').2 3)
              (hχ₁_le τ hτ1) (abs_nonneg _) (by positivity)
          _ = M₀ ^ 6 / m₀ := by ring
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_of_le_one_right (by positivity) ht.2)
  set B := (M₀ ^ 6 / m₀ ^ 2) * μ ^ 2
  have hB : 0 ≤ B := by positivity
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖slMatrix Ω s μ t (R t) + (0, -μ ^ 2 / clampedLaminarDeriv Ω s t * ψ₁ t)‖ ≤
        K * ‖R t‖ + B := fun t ht ↦ by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_slMatrix_apply_le hm₀ hbdd μ t _).trans ?_
      exact mul_le_mul_of_nonneg_right
        (max_le_max_left _ (div_le_div_of_nonneg_right hμ hm₀.le)) (norm_nonneg _)
    · have ha_lo : m₀ ≤ clampedLaminarDeriv Ω s t :=
        (hbdd _ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2).1
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
        abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg μ), abs_of_pos (hm₀.trans_le ha_lo)]
      calc μ ^ 2 / clampedLaminarDeriv Ω s t * |ψ₁ t|
          ≤ (μ ^ 2 / m₀) * (M₀ ^ 6 / m₀) := mul_le_mul
            (div_le_div_of_nonneg_left (sq_nonneg μ) hm₀ ha_lo) (hψ₁_le t ht)
            (abs_nonneg _) (by positivity)
        _ = B := by dsimp only [B]; ring
  have hgron := gronwall_pair_Icc hK hR0 hRd hbound hp
  refine hgron.trans ?_
  have hexp : Real.exp (K * p) - 1 ≤ Real.exp K - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith [hp.2])) 1
  have hrew : B / K * (Real.exp K - 1) = (M₀ ^ 6 / m₀ ^ 2) / K * (Real.exp K - 1) * μ ^ 2 := by
    dsimp only [B]; ring
  rw [← hrew]
  exact mul_le_mul_of_nonneg_left hexp (div_nonneg hB hK.le)

/-- Integration-by-parts identity for the first-order slope $\chi_1(1) - \psi_1(1)$ of the
Robin shooting function at $\mu = 0$. -/
private lemma first_order_shooting_slope {Ω : ℝ → ℝ}
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) :
    let Φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3
    let χ₁ : ℝ → ℝ :=
      fun t ↦ -∫ τ in (0 : ℝ)..t, Φ τ / clampedLaminarDeriv Ω s τ
    let ψ₁ : ℝ → ℝ :=
      fun t ↦ ∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3 * χ₁ τ
    χ₁ 1 - ψ₁ 1 = -(∫ τ in (0 : ℝ)..1, Φ τ ^ 2 / laminarDerivProfile Ω s τ) -
      (1 - laminarDispersionIntegral Ω s) *
        (∫ τ in (0 : ℝ)..1, Φ τ / laminarDerivProfile Ω s τ) := by
  intro Φ χ₁ ψ₁
  have ha := continuous_clampedLaminarDeriv hΩ hs
  have ha_ne : ∀ t : ℝ, clampedLaminarDeriv Ω s t ≠ 0 := fun t ↦
    (laminarDerivProfile_pos (hs.radicand_pos (Set.projIcc (0 : ℝ) 1 zero_le_one t).2)).ne'
  have hΦ_cont : Continuous Φ := intervalIntegral.continuous_primitive (fun a b ↦
    (ha.pow 3).intervalIntegrable a b) 0
  have hχ₁_cont : Continuous χ₁ := (intervalIntegral.continuous_primitive (fun a b ↦
    (hΦ_cont.div ha ha_ne).intervalIntegrable a b) 0).neg
  have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt Φ (clampedLaminarDeriv Ω s t ^ 3) (Icc (0 : ℝ) 1) t :=
    fun t _ ↦ ((ha.pow 3).integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
  have hχ₁_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt χ₁ (-(Φ t / clampedLaminarDeriv Ω s t)) (Icc (0 : ℝ) 1) t :=
    fun t _ ↦
      (((hΦ_cont.div ha ha_ne).integral_hasStrictDerivAt 0 t).hasDerivAt.neg).hasDerivWithinAt
  have hprod_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ Φ τ * χ₁ τ)
        (clampedLaminarDeriv Ω s t ^ 3 * χ₁ t - Φ t ^ 2 / clampedLaminarDeriv Ω s t)
        (Icc (0 : ℝ) 1) t := fun t ht ↦
    ((hΦ_deriv t ht).mul (hχ₁_deriv t ht)).congr_deriv (by ring)
  have hc1 : ContinuousOn (fun t ↦ clampedLaminarDeriv Ω s t ^ 3 * χ₁ t) (Icc (0 : ℝ) 1) :=
    ((ha.pow 3).mul hχ₁_cont).continuousOn
  have hc2 : ContinuousOn (fun t ↦ Φ t ^ 2 / clampedLaminarDeriv Ω s t) (Icc (0 : ℝ) 1) :=
    ((hΦ_cont.pow 2).div ha ha_ne).continuousOn
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hprod_d (hc1.sub hc2)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc zero_le_one)
    (hc2.intervalIntegrable_of_Icc zero_le_one)] at hftc
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ1 : Φ 1 = laminarDispersionIntegral Ω s := by
    rw [laminarDispersionIntegral_apply]
    refine integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s hτ]
  have hsq_eq : (∫ τ in (0 : ℝ)..1, Φ τ ^ 2 / clampedLaminarDeriv Ω s τ) =
      ∫ τ in (0 : ℝ)..1, Φ τ ^ 2 / laminarDerivProfile Ω s τ :=
    integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s hτ]
  have hχ₁_eq : χ₁ 1 = -(∫ τ in (0 : ℝ)..1, Φ τ / laminarDerivProfile Ω s τ) := by
    dsimp only [χ₁]; congr 1
    refine integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s hτ]
  have hψ₁_eq :
      ψ₁ 1 = ∫ τ in (0 : ℝ)..1, clampedLaminarDeriv Ω s τ ^ 3 * χ₁ τ := rfl
  rw [hΦ0, zero_mul, sub_zero, hΦ1, hsq_eq, ← hψ₁_eq] at hftc
  rw [hχ₁_eq] at hftc ⊢
  linarith

end ShootingODE

/-! ### Existence and uniform bounds for the near-critical principal eigenpair family -/

section NearCriticalEigenpair

private lemma integral_sq_zero_one : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) (Icc (0 : ℝ) 1) t := fun t _ ↦
    (((hasDerivAt_pow 3 t).div_const 3).hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr_deriv
      (by ring)
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hd (continuousOn_id.pow 2)]
  norm_num

/-- For sufficiently small supercritical gap $1 - I(s) > 0$, intermediate-value shooting produces
an eigenvalue $\mu_1 \in (0, C_{\mathrm{lam}} (1 - I(s))]$ with $\chi(1; \mu_1) = \psi(1; \mu_1)$
and uniform smallness $\mu_1 \le 1/4$ and $C_{\mathrm{lip}} \mu_1 \le 1/2$. -/
private lemma exists_shooting_eigenvalue {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s m₀ M₀ : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀)
    (hbdd_s : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile Ω s p ∧ laminarDerivProfile Ω s p ≤ M₀)
    (hIs_lt : laminarDispersionIntegral Ω s < 1)
    (hgap_lt :
      let K := max (M₀ ^ 3) (1 / m₀)
      let C_err := (M₀ ^ 6 / m₀ ^ 2) / K * (Real.exp K - 1)
      let C_lip := Real.exp K / m₀ * (Real.exp K - 1) / K
      let C_lam := 2 / (m₀ ^ 6 / (3 * M₀))
      1 - laminarDispersionIntegral Ω s <
        min (1 / (4 * C_lam))
          (min (1 / (2 * (C_lip + 1) * C_lam))
            (1 / (8 * (C_err + 1) * C_lam ^ 2)))) :
    let K := max (M₀ ^ 3) (1 / m₀)
    let C_lip := Real.exp K / m₀ * (Real.exp K - 1) / K
    let C_lam := 2 / (m₀ ^ 6 / (3 * M₀))
    ∃ μ₁ : ℝ, 0 < μ₁ ∧ μ₁ ≤ C_lam * (1 - laminarDispersionIntegral Ω s) ∧
      μ₁ ≤ 1 / 4 ∧ C_lip * μ₁ ≤ 1 / 2 ∧
      (slShoot Ω s μ₁ 1).2 = (slShoot Ω s μ₁ 1).1 := by
  intro K C_lip C_lam
  have hM₀ : 0 < M₀ := hm₀.trans_le hm₀M₀
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set C_err := (M₀ ^ 6 / m₀ ^ 2) / K * (Real.exp K - 1)
  have hexp_ge : 0 ≤ Real.exp K - 1 := sub_nonneg.mpr (Real.one_le_exp hK.le)
  have hC_err_nn : 0 ≤ C_err := by positivity
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  set β_lo : ℝ := m₀ ^ 6 / (3 * M₀)
  have hβ_lo : 0 < β_lo := by positivity
  have hC_lam : 0 < C_lam := by dsimp only [C_lam]; positivity
  set gap : ℝ := 1 - laminarDispersionIntegral Ω s
  have hgap_pos : 0 < gap := sub_pos.mpr hIs_lt
  set μ_max : ℝ := C_lam * gap
  have hμ_max_pos : 0 < μ_max := mul_pos hC_lam hgap_pos
  have hgap1 : gap ≤ 1 / (4 * C_lam) := hgap_lt.le.trans (min_le_left _ _)
  have hgap2 : gap ≤ 1 / (2 * (C_lip + 1) * C_lam) :=
    hgap_lt.le.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hgap3 : gap < 1 / (8 * (C_err + 1) * C_lam ^ 2) :=
    hgap_lt.trans_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hμ_max_le_quarter : μ_max ≤ 1 / 4 := by
    calc μ_max = C_lam * gap := rfl
      _ ≤ C_lam * (1 / (4 * C_lam)) := mul_le_mul_of_nonneg_left hgap1 hC_lam.le
      _ = 1 / 4 := by field_simp [hC_lam.ne']
  have hμ_max_le_one : μ_max ≤ 1 := by linarith
  set D : ℝ → ℝ := fun μ ↦ (slShoot Ω s μ 1).2 - (slShoot Ω s μ 1).1
  have hD_cont : ContinuousOn D (Icc 0 μ_max) := by
    rw [Metric.continuousOn_iff]
    intro μ₁ hμ₁ ε hε
    refine ⟨ε / (2 * C_lip + 1), by positivity, fun μ₂ hμ₂ hdist ↦ ?_⟩
    have h1 : |μ₁| ≤ 1 := by rw [abs_of_nonneg hμ₁.1]; exact hμ₁.2.trans hμ_max_le_one
    have h2 : |μ₂| ≤ 1 := by rw [abs_of_nonneg hμ₂.1]; exact hμ₂.2.trans hμ_max_le_one
    have hsub := norm_slShoot_sub_le hΩ hs hm₀ hbdd_s h2 h1 (right_mem_Icc.mpr zero_le_one)
    rw [Real.dist_eq] at hdist ⊢
    have hD_diff : |D μ₂ - D μ₁| ≤ 2 * ‖slShoot Ω s μ₂ 1 - slShoot Ω s μ₁ 1‖ := by
      set v := slShoot Ω s μ₂ 1 - slShoot Ω s μ₁ 1
      have heq : D μ₂ - D μ₁ = v.2 - v.1 := by
        dsimp only [D, v]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq]
      calc |v.2 - v.1| ≤ |v.2| + |v.1| := abs_sub _ _
        _ ≤ ‖v‖ + ‖v‖ := add_le_add (le_max_right _ _) (le_max_left _ _)
        _ = 2 * ‖v‖ := by ring
    calc |D μ₂ - D μ₁|
        ≤ 2 * (C_lip * |μ₂ - μ₁|) :=
          hD_diff.trans (mul_le_mul_of_nonneg_left hsub zero_le_two)
      _ ≤ (2 * C_lip + 1) * |μ₂ - μ₁| := by nlinarith [abs_nonneg (μ₂ - μ₁)]
      _ < (2 * C_lip + 1) * (ε / (2 * C_lip + 1)) :=
          mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hD_zero : D 0 = gap := by
    dsimp only [D, gap]
    rw [slShoot_zero_mu hΩ hs (right_mem_Icc.mpr zero_le_one), laminarDispersionIntegral_apply]
  have hD_max_neg : D μ_max < 0 := by
    set Φ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3
    set χ₁ : ℝ → ℝ :=
      fun t ↦ -∫ τ in (0 : ℝ)..t, Φ τ / clampedLaminarDeriv Ω s τ
    set ψ₁ : ℝ → ℝ :=
      fun t ↦ ∫ τ in (0 : ℝ)..t, clampedLaminarDeriv Ω s τ ^ 3 * χ₁ τ
    have hΦ_lo : ∀ τ ∈ Icc (0 : ℝ) 1, m₀ ^ 3 * τ ≤ Φ τ := fun τ hτ ↦ by
      have hconst : m₀ ^ 3 * τ = ∫ _ in (0 : ℝ)..τ, m₀ ^ 3 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hτ.1 intervalIntegrable_const
        (((continuous_clampedLaminarDeriv hΩ hs).pow 3).intervalIntegrable 0 τ) fun u hu ↦ ?_
      rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s ⟨hu.1, hu.2.trans hτ.2⟩]
      exact pow_le_pow_left₀ hm₀.le (hbdd_s u ⟨hu.1, hu.2.trans hτ.2⟩).1 3
    have hΦ_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ Φ τ := fun τ hτ ↦
      (mul_nonneg (pow_pos hm₀ 3).le hτ.1).trans (hΦ_lo τ hτ)
    have hβ_ge : β_lo ≤ ∫ τ in (0 : ℝ)..1, Φ τ ^ 2 / laminarDerivProfile Ω s τ := by
      have hpow_int : (∫ τ in (0 : ℝ)..1, (m₀ ^ 6 / M₀) * τ ^ 2) = β_lo := by
        rw [intervalIntegral.integral_const_mul, integral_sq_zero_one]
        dsimp only [β_lo]; ring
      rw [← hpow_int]
      have ha_c := continuous_clampedLaminarDeriv hΩ hs
      have hΦ_c : Continuous Φ := intervalIntegral.continuous_primitive (fun a b ↦
        (ha_c.pow 3).intervalIntegrable a b) 0
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
        (((hΦ_c.continuousOn.pow 2).div (continuousOn_laminarDerivProfile hΩ hs) fun τ hτ ↦
          (laminarDerivProfile_pos (hs.radicand_pos hτ)).ne').intervalIntegrable_of_Icc
          zero_le_one) fun τ hτ ↦ ?_
      have h1 : (m₀ ^ 3 * τ) ^ 2 ≤ Φ τ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (pow_pos hm₀ 3).le hτ.1) (hΦ_lo τ hτ) 2
      have h2 : (m₀ ^ 6 / M₀) * τ ^ 2 = (m₀ ^ 3 * τ) ^ 2 / M₀ := by ring
      rw [h2]
      exact div_le_div₀ (sq_nonneg _) h1 (laminarDerivProfile_pos (hs.radicand_pos hτ))
        (hbdd_s τ hτ).2
    have hΦ_div_nn : 0 ≤ ∫ τ in (0 : ℝ)..1, Φ τ / laminarDerivProfile Ω s τ :=
      intervalIntegral.integral_nonneg zero_le_one fun τ hτ ↦
        div_nonneg (hΦ_nn τ hτ) (laminarDerivProfile_pos (hs.radicand_pos hτ)).le
    have hslope := first_order_shooting_slope hΩ hs
    have hslope_le : χ₁ 1 - ψ₁ 1 ≤ -β_lo := by
      change χ₁ 1 - ψ₁ 1 = _ at hslope
      have hprod_nn : 0 ≤ gap * ∫ τ in (0 : ℝ)..1, Φ τ / laminarDerivProfile Ω s τ :=
        mul_nonneg hgap_pos.le hΦ_div_nn
      dsimp only [gap] at hprod_nn
      linarith
    have hΦ1 : Φ 1 = laminarDispersionIntegral Ω s := by
      rw [laminarDispersionIntegral_apply]
      refine integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s hτ]
    have htay := slShoot_taylor_error hΩ hs hm₀ hbdd_s
      (by rw [abs_of_pos hμ_max_pos]; exact hμ_max_le_one) 1 (right_mem_Icc.mpr zero_le_one)
    dsimp only at htay
    have hD_err : |D μ_max - (gap + μ_max * (χ₁ 1 - ψ₁ 1))| ≤ 2 * C_err * μ_max ^ 2 := by
      set v := slShoot Ω s μ_max 1 - (Φ 1 + μ_max * ψ₁ 1, 1 + μ_max * χ₁ 1)
      have heq : D μ_max - (gap + μ_max * (χ₁ 1 - ψ₁ 1)) = v.2 - v.1 := by
        dsimp only [D, gap, v]; simp only [Prod.fst_sub, Prod.snd_sub]; rw [← hΦ1]; ring
      rw [heq]
      have hv_le : ‖v‖ ≤ C_err * μ_max ^ 2 := htay
      calc |v.2 - v.1| ≤ |v.2| + |v.1| := abs_sub _ _
        _ ≤ ‖v‖ + ‖v‖ := add_le_add (le_max_right _ _) (le_max_left _ _)
        _ ≤ 2 * C_err * μ_max ^ 2 := by linarith
    have hquad : 2 * C_err * μ_max ^ 2 < gap := by
      have h8pos : 0 < 8 * (C_err + 1) * C_lam ^ 2 := by positivity
      have h2 : 8 * (C_err + 1) * C_lam ^ 2 * gap < 1 := by
        have hmul := mul_lt_mul_of_pos_left hgap3 h8pos
        rwa [mul_one_div_cancel h8pos.ne'] at hmul
      have h3 : 2 * C_err * μ_max ^ 2 ≤ 2 * (C_err + 1) * C_lam ^ 2 * gap * gap := by
        have h1 : C_err ≤ C_err + 1 := le_add_of_nonneg_right zero_le_one
        have hnn : 0 ≤ 2 * C_lam ^ 2 * gap ^ 2 := by positivity
        calc 2 * C_err * μ_max ^ 2 = C_err * (2 * C_lam ^ 2 * gap ^ 2) := by
              dsimp only [μ_max]; ring
          _ ≤ (C_err + 1) * (2 * C_lam ^ 2 * gap ^ 2) := mul_le_mul_of_nonneg_right h1 hnn
          _ = 2 * (C_err + 1) * C_lam ^ 2 * gap * gap := by ring
      have h4 : 2 * (C_err + 1) * C_lam ^ 2 * gap < 1 := by
        have : 0 ≤ (C_err + 1) * C_lam ^ 2 * gap := by positivity
        linarith
      exact h3.trans_lt ((mul_lt_mul_of_pos_right h4 hgap_pos).trans_eq (one_mul gap))
    have hlin : gap + μ_max * (χ₁ 1 - ψ₁ 1) ≤ -gap := by
      have h1 : μ_max * (χ₁ 1 - ψ₁ 1) ≤ μ_max * (-β_lo) :=
        mul_le_mul_of_nonneg_left hslope_le hμ_max_pos.le
      have h2 : μ_max * (-β_lo) = -2 * gap := by
        dsimp only [μ_max, C_lam, β_lo]; field_simp [hm₀.ne', hM₀.ne']
      linarith
    have hup := (abs_le.mp hD_err).2
    linarith
  obtain ⟨μ₁, hμ₁_mem, hD_μ₁⟩ := intermediate_value_Icc' hμ_max_pos.le hD_cont
    ⟨hD_max_neg.le, hD_zero.symm ▸ hgap_pos.le⟩
  have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁_mem.1 fun h ↦ by
    rw [← h, hD_zero] at hD_μ₁; linarith
  have hlip_μ₁ : C_lip * μ₁ ≤ 1 / 2 := by
    have h1 : C_lip * μ₁ ≤ (C_lip + 1) * C_lam * gap := by
      calc C_lip * μ₁ ≤ C_lip * μ_max := mul_le_mul_of_nonneg_left hμ₁_mem.2 hC_lip_nn
        _ ≤ (C_lip + 1) * μ_max :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hμ_max_pos.le
        _ = (C_lip + 1) * C_lam * gap := by dsimp only [μ_max]; ring
    have h2 : (C_lip + 1) * C_lam * gap ≤ 1 / 2 := by
      have hpos : 0 < (C_lip + 1) * C_lam := by positivity
      calc (C_lip + 1) * C_lam * gap
          ≤ (C_lip + 1) * C_lam * (1 / (2 * (C_lip + 1) * C_lam)) :=
            mul_le_mul_of_nonneg_left hgap2 hpos.le
        _ = 1 / 2 := by field_simp [show C_lip + 1 ≠ 0 by positivity, hC_lam.ne']
    exact h1.trans h2
  exact ⟨μ₁, hμ₁_pos, hμ₁_mem.2, hμ₁_mem.2.trans hμ_max_le_quarter, hlip_μ₁,
    sub_eq_zero.mp hD_μ₁⟩

/-- Given a shooting eigenvalue $\mu_1 \in (0, 1/4]$ with $\chi(1; \mu_1) = \psi(1; \mu_1)$ and
$C_{\mathrm{lip}} \mu_1 \le 1/2$, normalizes the trajectory to obtain a principal dispersion
eigenpair $(\lambda_1, \varphi_1)$ with uniform $C^2([0, 1])$ and KdV-coefficient bounds. -/
private lemma eigenpair_of_shooting_root {ω : ℝ → ℝ} (hω_cont : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s m₀ M₀ Mω μ₁ : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hm₀ : 0 < m₀) (hm₀M₀ : m₀ ≤ M₀) (hMω : 0 ≤ Mω)
    (hbdd_s : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
      laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀)
    (hω_bdd : ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ Mω ∧ |derivWithin ω (Icc (0 : ℝ) 1) p| ≤ Mω)
    (hμ₁_pos : 0 < μ₁) (hμ₁_le : μ₁ ≤ 1 / 4)
    (hlip_μ₁ :
      let K := max (M₀ ^ 3) (1 / m₀)
      (Real.exp K / m₀ * (Real.exp K - 1) / K) * μ₁ ≤ 1 / 2)
    (hroot : (slShoot (vorticityPrimitive ω) s μ₁ 1).2 =
      (slShoot (vorticityPrimitive ω) s μ₁ 1).1) :
    let ψ_lo : ℝ := m₀ ^ 3 / 2
    let ψ_hi : ℝ := 2 * M₀ ^ 3
    let cφ : ℝ := (m₀ ^ 3 / 2) / ψ_hi
    let Cφ : ℝ := max (max (2 * M₀ ^ 3 / ψ_lo)
      ((6 * Mω * M₀ ^ 5 + 2 * M₀ ^ 5) / ψ_lo)) (max cφ 1)
    let m₁ : ℝ := cφ ^ 2 / (3 * M₀)
    let M₁ : ℝ := Cφ ^ 2 / m₀
    let k₁ : ℝ := cφ ^ 3 / M₀ ^ 4
    let K₁ : ℝ := Cφ ^ 3 / m₀ ^ 4
    ∃ lam : ℝ, ∃ φ : ℝ → ℝ,
      IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ ∧
      φ 1 = 1 ∧ lam ^ 2 = μ₁ ∧ ContDiffOn ℝ 2 φ (Icc (0 : ℝ) 1) ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
        cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧
        derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ ∧
        |derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p| ≤ Cφ) ∧
      m₁ ≤ (∫ p in (0 : ℝ)..1,
        φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) ∧
      (∫ p in (0 : ℝ)..1,
        φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) ≤ M₁ ∧
      k₁ ≤ (∫ p in (0 : ℝ)..1,
        derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 4) ∧
      (∫ p in (0 : ℝ)..1,
        derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 /
          laminarDerivProfile (vorticityPrimitive ω) s p ^ 4) ≤ K₁ := by
  intro ψ_lo ψ_hi cφ Cφ m₁ M₁ k₁ K₁
  set Ω := vorticityPrimitive ω
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω_cont
  have hM₀ : 0 < M₀ := hm₀.trans_le hm₀M₀
  have hψ_lo : 0 < ψ_lo := by positivity
  have hψ_hi : 0 < ψ_hi := by positivity
  have hcφ : 0 < cφ := by positivity
  have hμ₁_le_one : μ₁ ≤ 1 := by linarith
  have hμ₁_abs : |μ₁| ≤ 1 := by rw [abs_of_pos hμ₁_pos]; exact hμ₁_le_one
  have hχ_bounds : ∀ p ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (slShoot Ω s μ₁ p).2 ∧
      (slShoot Ω s μ₁ p).2 ≤ 3 / 2 := fun p hp ↦ by
    have hsub := norm_slShoot_sub_le hΩ hs hm₀ hbdd_s hμ₁_abs (μ₂ := 0) (by norm_num) hp
    rw [sub_zero, abs_of_pos hμ₁_pos, slShoot_zero_mu hΩ hs hp] at hsub
    have hclose : |(slShoot Ω s μ₁ p).2 - 1| ≤ 1 / 2 :=
      (le_max_right _ _ : |(slShoot Ω s μ₁ p).2 - 1| ≤ _).trans (hsub.trans hlip_μ₁)
    have hle := abs_le.mp hclose
    exact ⟨by linarith, by linarith⟩
  have hψ_deriv_bounds : ∀ p ∈ Icc (0 : ℝ) 1,
      m₀ ^ 3 / 2 ≤ clampedLaminarDeriv Ω s p ^ 3 * (slShoot Ω s μ₁ p).2 ∧
      clampedLaminarDeriv Ω s p ^ 3 * (slShoot Ω s μ₁ p).2 ≤ 2 * M₀ ^ 3 := fun p hp ↦ by
    rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s hp]
    have ha3_lo : m₀ ^ 3 ≤ laminarDerivProfile Ω s p ^ 3 :=
      pow_le_pow_left₀ hm₀.le (hbdd_s p hp).1 3
    have ha3_hi : laminarDerivProfile Ω s p ^ 3 ≤ M₀ ^ 3 :=
      pow_le_pow_left₀ (hm₀.trans_le (hbdd_s p hp).1).le (hbdd_s p hp).2 3
    refine ⟨?_, ?_⟩
    · have ha3_nn : 0 ≤ laminarDerivProfile Ω s p ^ 3 :=
        pow_nonneg (hm₀.trans_le (hbdd_s p hp).1).le 3
      have hmul := mul_le_mul ha3_lo (hχ_bounds p hp).1 (by norm_num) ha3_nn
      linarith
    · have hχ2 : (slShoot Ω s μ₁ p).2 ≤ 2 := by linarith [(hχ_bounds p hp).2]
      have hmul := mul_le_mul ha3_hi hχ2 (by linarith [(hχ_bounds p hp).1]) (by positivity)
      linarith
  have hχ_cont : Continuous (fun τ ↦ (slShoot Ω s μ₁ τ).2) :=
    continuous_snd.comp
      (((TauCeti.continuous_linearPropagator (continuous_slMatrix hΩ hs μ₁)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have hψ_cont : Continuous (fun τ ↦ (slShoot Ω s μ₁ τ).1) :=
    continuous_fst.comp
      (((TauCeti.continuous_linearPropagator (continuous_slMatrix hΩ hs μ₁)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have hψ_bounds : ∀ p ∈ Icc (0 : ℝ) 1,
      (m₀ ^ 3 / 2) * p ≤ (slShoot Ω s μ₁ p).1 ∧
      (slShoot Ω s μ₁ p).1 ≤ 2 * M₀ ^ 3 * p := by
    intro p hp
    have hcont_d :
        Continuous (fun τ ↦ clampedLaminarDeriv Ω s τ ^ 3 * (slShoot Ω s μ₁ τ).2) :=
      ((continuous_clampedLaminarDeriv hΩ hs).pow 3).mul hχ_cont
    have hftc : (slShoot Ω s μ₁ p).1 =
        ∫ τ in (0 : ℝ)..p, clampedLaminarDeriv Ω s τ ^ 3 * (slShoot Ω s μ₁ τ).2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hasDerivAt_slShoot_fst hΩ hs μ₁ τ)
        (hcont_d.intervalIntegrable 0 p)
      rw [show (slShoot Ω s μ₁ 0).1 = 0 by simp [slShoot_zero], sub_zero] at h
      exact h.symm
    rw [hftc]
    constructor
    · calc (m₀ ^ 3 / 2) * p = ∫ _ in (0 : ℝ)..p, (m₀ ^ 3 / 2) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        _ ≤ _ := intervalIntegral.integral_mono_on hp.1 intervalIntegrable_const
            (hcont_d.intervalIntegrable 0 p) fun τ hτ ↦
              (hψ_deriv_bounds τ ⟨hτ.1, hτ.2.trans hp.2⟩).1
    · calc _ ≤ ∫ _ in (0 : ℝ)..p, (2 * M₀ ^ 3) :=
            intervalIntegral.integral_mono_on hp.1 (hcont_d.intervalIntegrable 0 p)
              intervalIntegrable_const fun τ hτ ↦
                (hψ_deriv_bounds τ ⟨hτ.1, hτ.2.trans hp.2⟩).2
        _ = 2 * M₀ ^ 3 * p := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hψ1_lo : ψ_lo ≤ (slShoot Ω s μ₁ 1).1 := by
    simpa [ψ_lo] using (hψ_bounds 1 (right_mem_Icc.mpr zero_le_one)).1
  have hψ1_hi : (slShoot Ω s μ₁ 1).1 ≤ ψ_hi := by
    simpa [ψ_hi] using (hψ_bounds 1 (right_mem_Icc.mpr zero_le_one)).2
  have hψ1_pos : 0 < (slShoot Ω s μ₁ 1).1 := hψ_lo.trans_le hψ1_lo
  set lam : ℝ := Real.sqrt μ₁
  set φ : ℝ → ℝ := fun p ↦ (slShoot Ω s μ₁ p).1 / (slShoot Ω s μ₁ 1).1
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hμ₁_pos
  have hlam_sq : lam ^ 2 = μ₁ := Real.sq_sqrt hμ₁_pos.le
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hφ_deriv : ∀ p : ℝ, HasDerivAt φ
      (clampedLaminarDeriv Ω s p ^ 3 * (slShoot Ω s μ₁ p).2 / (slShoot Ω s μ₁ 1).1) p :=
    fun p ↦ (hasDerivAt_slShoot_fst hΩ hs μ₁ p).div_const _
  have hφ_dw : ∀ p ∈ Icc (0 : ℝ) 1, derivWithin φ (Icc (0 : ℝ) 1) p =
      laminarDerivProfile Ω s p ^ 3 * (slShoot Ω s μ₁ p).2 / (slShoot Ω s μ₁ 1).1 :=
    fun p hp ↦ by
      rw [(hφ_deriv p).hasDerivWithinAt.derivWithin (huniq p hp),
        clampedLaminarDeriv_eq_of_mem_Icc Ω s hp]
  have hφ'_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin φ (Icc (0 : ℝ) 1))
        ((3 * ω p * laminarDerivProfile Ω s p ^ 5 * (slShoot Ω s μ₁ p).2 -
          μ₁ * laminarDerivProfile Ω s p ^ 2 * (slShoot Ω s μ₁ p).1) /
          (slShoot Ω s μ₁ 1).1) (Icc (0 : ℝ) 1) p := by
    intro p hp
    have hd_a : HasDerivWithinAt (laminarDerivProfile Ω s)
        (ω p * laminarDerivProfile Ω s p ^ 3) (Icc (0 : ℝ) 1) p :=
      hasDerivWithinAt_laminarDerivProfile_Icc hω_cont hs hp
    have hd_a3 : HasDerivWithinAt (fun τ ↦ laminarDerivProfile Ω s τ ^ 3)
        (3 * laminarDerivProfile Ω s p ^ 2 * (ω p * laminarDerivProfile Ω s p ^ 3))
        (Icc (0 : ℝ) 1) p :=
      (HasDerivWithinAt.pow hd_a 3).congr_deriv (by norm_num)
    have hd_χ : HasDerivWithinAt (fun τ ↦ (slShoot Ω s μ₁ τ).2)
        (-μ₁ / laminarDerivProfile Ω s p * (slShoot Ω s μ₁ p).1) (Icc (0 : ℝ) 1) p := by
      simpa [clampedLaminarDeriv_eq_of_mem_Icc Ω s hp] using
        (hasDerivAt_slShoot_snd hΩ hs μ₁ p).hasDerivWithinAt
    have hd_prod := (hd_a3.mul hd_χ).div_const (slShoot Ω s μ₁ 1).1
    have hne_a : laminarDerivProfile Ω s p ≠ 0 := (hm₀.trans_le (hbdd_s p hp).1).ne'
    refine (hd_prod.congr_deriv ?_).congr (fun τ hτ ↦ hφ_dw τ hτ) (hφ_dw p hp)
    field_simp [hne_a, hψ1_pos.ne']; ring
  have hφ_c2 : ContDiffOn ℝ 2 φ (Icc (0 : ℝ) 1) := by
    have hφ'_c1 : ContDiffOn ℝ 1 (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
        contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun p hp ↦ (hφ'_deriv p hp).differentiableWithinAt, by simp,
        contDiffOn_zero.mpr ?_⟩
      have hc2 : ContinuousOn (fun p ↦
          (3 * ω p * laminarDerivProfile Ω s p ^ 5 * (slShoot Ω s μ₁ p).2 -
            μ₁ * laminarDerivProfile Ω s p ^ 2 * (slShoot Ω s μ₁ p).1) /
            (slShoot Ω s μ₁ 1).1) (Icc (0 : ℝ) 1) := by
        have hcHp := continuousOn_laminarDerivProfile hΩ hs
        exact ((((continuousOn_const.mul hω_cont).mul (hcHp.pow 5)).mul hχ_cont.continuousOn).sub
          ((continuousOn_const.mul (hcHp.pow 2)).mul hψ_cont.continuousOn)).div_const _
      exact hc2.congr fun p hp ↦ (hφ'_deriv p hp).derivWithin (huniq p hp)
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin huniq]
    exact ⟨fun p hp ↦ (hφ_deriv p).differentiableAt.differentiableWithinAt, by simp, hφ'_c1⟩
  have hprinc : IsPrincipalDispersionEigenpair Ω s lam φ := by
    refine ⟨hlam_pos, ⟨hφ_c2.of_le one_le_two,
      ⟨1, right_mem_Icc.mpr zero_le_one, by simp [φ, hψ1_pos.ne']⟩,
      by simp [φ, slShoot_zero], ?_, ?_⟩, ?_⟩
    · rw [hφ_dw 1 (right_mem_Icc.mpr zero_le_one)]
      simp only [φ, hroot]; field_simp [hψ1_pos.ne']
    · intro p hp
      have heq : EqOn
          (fun τ ↦ derivWithin φ (Icc (0 : ℝ) 1) τ / laminarDerivProfile Ω s τ ^ 3)
          (fun τ ↦ (slShoot Ω s μ₁ τ).2 / (slShoot Ω s μ₁ 1).1) (Icc (0 : ℝ) 1) :=
        fun τ hτ ↦ by
          dsimp only
          rw [hφ_dw τ hτ]
          have hne : laminarDerivProfile Ω s τ ≠ 0 := (hm₀.trans_le (hbdd_s τ hτ).1).ne'
          field_simp [hne, hψ1_pos.ne']
      have hd := ((hasDerivAt_slShoot_snd hΩ hs μ₁ p).div_const
        (slShoot Ω s μ₁ 1).1).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
      refine (hd.congr_deriv ?_).congr heq (heq hp)
      rw [clampedLaminarDeriv_eq_of_mem_Icc Ω s hp, hlam_sq]
      dsimp only [φ]; ring
    · intro p hp
      exact div_pos ((mul_pos (by positivity) hp.1).trans_le
        (hψ_bounds p (Ioc_subset_Icc_self hp)).1) hψ1_pos
  have hφ_pt : ∀ p ∈ Icc (0 : ℝ) 1,
      cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
      cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧ derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ ∧
      |derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p| ≤ Cφ := by
    intro p hp
    have h1 : cφ * p ≤ φ p := by
      dsimp only [φ, cφ]
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ ((mul_nonneg (by positivity) hp.1).trans (hψ_bounds p hp).1)
        (hψ_bounds p hp).1 hψ1_pos hψ1_hi
    have h2 : φ p ≤ Cφ := by
      have hle : φ p ≤ 2 * M₀ ^ 3 / ψ_lo := by
        dsimp only [φ]
        calc (slShoot Ω s μ₁ p).1 / (slShoot Ω s μ₁ 1).1
            ≤ (2 * M₀ ^ 3 * p) / ψ_lo :=
              div_le_div₀ (mul_nonneg (by positivity) hp.1) (hψ_bounds p hp).2 hψ_lo hψ1_lo
          _ ≤ (2 * M₀ ^ 3 * 1) / ψ_lo :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp.2 (by positivity)) hψ_lo.le
          _ = 2 * M₀ ^ 3 / ψ_lo := by ring
      exact hle.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    have h3 : cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p := by
      rw [hφ_dw p hp, ← clampedLaminarDeriv_eq_of_mem_Icc Ω s hp]
      exact div_le_div₀ ((by positivity : (0 : ℝ) ≤ m₀ ^ 3 / 2).trans (hψ_deriv_bounds p hp).1)
        (hψ_deriv_bounds p hp).1 hψ1_pos hψ1_hi
    have h4 : derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ := by
      rw [hφ_dw p hp, ← clampedLaminarDeriv_eq_of_mem_Icc Ω s hp]
      have hle :
          clampedLaminarDeriv Ω s p ^ 3 * (slShoot Ω s μ₁ p).2 / (slShoot Ω s μ₁ 1).1 ≤
            2 * M₀ ^ 3 / ψ_lo :=
        div_le_div₀ (by positivity) (hψ_deriv_bounds p hp).2 hψ_lo hψ1_lo
      exact hle.trans (le_trans (le_max_left _ _) (le_max_left _ _))
    have h5 : |derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p| ≤ Cφ := by
      rw [(hφ'_deriv p hp).derivWithin (huniq p hp), abs_div, abs_of_pos hψ1_pos]
      have ha_pos := hm₀.trans_le (hbdd_s p hp).1
      have ha_hi := (hbdd_s p hp).2
      have hnum : |3 * ω p * laminarDerivProfile Ω s p ^ 5 * (slShoot Ω s μ₁ p).2 -
          μ₁ * laminarDerivProfile Ω s p ^ 2 * (slShoot Ω s μ₁ p).1| ≤
          6 * Mω * M₀ ^ 5 + 2 * M₀ ^ 5 := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (pow_pos ha_pos 5),
            abs_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hχ_bounds p hp).1)]
          have h1' : 3 * |ω p| * laminarDerivProfile Ω s p ^ 5 ≤ 3 * Mω * M₀ ^ 5 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hω_bdd p hp).1 (by norm_num))
              (pow_le_pow_left₀ ha_pos.le ha_hi 5) (by positivity) (by positivity)
          have h2' : (slShoot Ω s μ₁ p).2 ≤ 2 := by linarith [(hχ_bounds p hp).2]
          calc 3 * |ω p| * laminarDerivProfile Ω s p ^ 5 * (slShoot Ω s μ₁ p).2
              ≤ (3 * Mω * M₀ ^ 5) * 2 := mul_le_mul h1' h2'
                (by linarith [(hχ_bounds p hp).1]) (by positivity)
            _ = 6 * Mω * M₀ ^ 5 := by ring
        · rw [abs_mul, abs_mul, abs_of_pos hμ₁_pos, abs_of_pos (pow_pos ha_pos 2)]
          have hψ_nn : 0 ≤ (slShoot Ω s μ₁ p).1 :=
            (mul_nonneg (by positivity) hp.1).trans (hψ_bounds p hp).1
          rw [abs_of_nonneg hψ_nn]
          have hψ_le' : (slShoot Ω s μ₁ p).1 ≤ 2 * M₀ ^ 3 :=
            (hψ_bounds p hp).2.trans (by nlinarith [hp.2])
          have ha2 : laminarDerivProfile Ω s p ^ 2 ≤ M₀ ^ 2 :=
            pow_le_pow_left₀ ha_pos.le ha_hi 2
          calc μ₁ * laminarDerivProfile Ω s p ^ 2 * (slShoot Ω s μ₁ p).1
              ≤ 1 * M₀ ^ 2 * (2 * M₀ ^ 3) := mul_le_mul
                (mul_le_mul hμ₁_le_one ha2 (by positivity) zero_le_one)
                hψ_le' hψ_nn (by positivity)
            _ = 2 * M₀ ^ 5 := by ring
      have hdiv := div_le_div₀ (by positivity) hnum hψ_lo hψ1_lo
      exact hdiv.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    exact ⟨h1, h2, h3, h4, h5⟩
  have hcHp := continuousOn_laminarDerivProfile hΩ hs
  have hint_M : IntervalIntegrable (fun p ↦ φ p ^ 2 / laminarDerivProfile Ω s p) volume 0 1 :=
    ((hprinc.robin.continuousOn_phi.pow 2).div hcHp fun p hp ↦
      (hm₀.trans_le (hbdd_s p hp).1).ne').intervalIntegrable_of_Icc zero_le_one
  have hint_K : IntervalIntegrable (fun p ↦
      derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 / laminarDerivProfile Ω s p ^ 4) volume 0 1 :=
    ((hprinc.robin.continuousOn_derivWithin.pow 3).div (hcHp.pow 4) fun p hp ↦
      pow_ne_zero 4 (hm₀.trans_le (hbdd_s p hp).1).ne').intervalIntegrable_of_Icc zero_le_one
  have hM_lo : m₁ ≤ ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p := by
    have hpow : (∫ p in (0 : ℝ)..1, (cφ ^ 2 / M₀) * p ^ 2) = m₁ := by
      rw [intervalIntegral.integral_const_mul, integral_sq_zero_one]; dsimp only [m₁]; ring
    rw [← hpow]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1) hint_M fun p hp ↦ ?_
    have h1 : (cφ * p) ^ 2 ≤ φ p ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hcφ.le hp.1) (hφ_pt p hp).1 2
    rw [show (cφ ^ 2 / M₀) * p ^ 2 = (cφ * p) ^ 2 / M₀ by ring]
    exact div_le_div₀ (sq_nonneg _) h1 (hm₀.trans_le (hbdd_s p hp).1) (hbdd_s p hp).2
  have hM_hi : (∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p) ≤ M₁ := by
    have hconst : (∫ _ in (0 : ℝ)..1, M₁) = M₁ := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one hint_M intervalIntegrable_const
      fun p hp ↦ ?_
    have hφ_nn : 0 ≤ φ p := (mul_nonneg hcφ.le hp.1).trans (hφ_pt p hp).1
    exact div_le_div₀ (by positivity)
      (pow_le_pow_left₀ hφ_nn (hφ_pt p hp).2.1 2) hm₀ (hbdd_s p hp).1
  have hK_lo : k₁ ≤ ∫ p in (0 : ℝ)..1,
      derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 / laminarDerivProfile Ω s p ^ 4 := by
    have hconst : (∫ _ in (0 : ℝ)..1, k₁) = k₁ := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_K
      fun p hp ↦ ?_
    exact div_le_div₀ (pow_nonneg (hcφ.le.trans (hφ_pt p hp).2.2.1) 3)
      (pow_le_pow_left₀ hcφ.le (hφ_pt p hp).2.2.1 3)
      (pow_pos (hm₀.trans_le (hbdd_s p hp).1) 4)
      (pow_le_pow_left₀ (hm₀.trans_le (hbdd_s p hp).1).le (hbdd_s p hp).2 4)
  have hK_hi : (∫ p in (0 : ℝ)..1,
      derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 / laminarDerivProfile Ω s p ^ 4) ≤ K₁ := by
    have hconst : (∫ _ in (0 : ℝ)..1, K₁) = K₁ := by simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on zero_le_one hint_K intervalIntegrable_const
      fun p hp ↦ ?_
    have hd_nn : 0 ≤ derivWithin φ (Icc (0 : ℝ) 1) p := hcφ.le.trans (hφ_pt p hp).2.2.1
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hd_nn (hφ_pt p hp).2.2.2.1 3)
      (pow_pos hm₀ 4) (pow_le_pow_left₀ hm₀.le (hbdd_s p hp).1 4)
  exact ⟨lam, φ, hprinc, by simp [φ, hψ1_pos.ne'], hlam_sq, hφ_c2, hφ_pt,
    hM_lo, hM_hi, hK_lo, hK_hi⟩

/-- For any $\omega \in C^1([0, 1])$ and admissible critical speed $s_c$ ($I(s_c) = 1$), there
exists $\delta_0 \in (0, 1]$ and uniform positive constants such that every
$s \in (s_c, s_c + \delta_0)$ admits a normalized principal dispersion eigenpair
$(\lambda_1(s), \varphi_1(\cdot; s))$ with $\varphi_1(1) = 1$,
$\lambda_1(s)^2 \le C_\lambda (1 - I(s)) \to 0$, uniform positive bounds on $\varphi_1'$,
$M_1 = \int_0^1 \varphi_1^2 / H_p$, and $K_1 = \int_0^1 (\varphi_1')^3 / H_p^4$,
and uniform $C^2([0, 1])$ bounds on $\varphi_1$. -/
theorem exists_critical_eigenpair_family {ω : ℝ → ℝ}
    (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1))
    {s_c : ℝ} (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c)
    (hcrit : laminarDispersionIntegral (vorticityPrimitive ω) s_c = 1) :
    ∃ δ₀ m₀ M₀ Mω cφ Cφ C_lam m₁ M₁ k₁ K₁ : ℝ,
      0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < m₀ ∧ m₀ ≤ M₀ ∧ 0 ≤ Mω ∧ 0 < cφ ∧ cφ ≤ Cφ ∧ 0 < C_lam ∧
      0 < m₁ ∧ m₁ ≤ M₁ ∧ 0 < k₁ ∧ k₁ ≤ K₁ ∧
      (∀ p ∈ Icc (0 : ℝ) 1,
        |ω p| ≤ Mω ∧ |derivWithin ω (Icc (0 : ℝ) 1) p| ≤ Mω) ∧
      ∀ s ∈ Ioo s_c (s_c + δ₀),
        IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s ∧
        (∀ p ∈ Icc (0 : ℝ) 1,
          m₀ ≤ laminarDerivProfile (vorticityPrimitive ω) s p ∧
          laminarDerivProfile (vorticityPrimitive ω) s p ≤ M₀) ∧
        ∃ lam : ℝ, ∃ φ : ℝ → ℝ,
          IsPrincipalDispersionEigenpair (vorticityPrimitive ω) s lam φ ∧
          φ 1 = 1 ∧
          lam ^ 2 ≤ C_lam * (1 - laminarDispersionIntegral (vorticityPrimitive ω) s) ∧
          lam ^ 2 ≤ 1 / 4 ∧
          ContDiffOn ℝ 2 φ (Icc (0 : ℝ) 1) ∧
          (∀ p ∈ Icc (0 : ℝ) 1,
            cφ * p ≤ φ p ∧ φ p ≤ Cφ ∧
            cφ ≤ derivWithin φ (Icc (0 : ℝ) 1) p ∧
            derivWithin φ (Icc (0 : ℝ) 1) p ≤ Cφ ∧
            |derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) p| ≤ Cφ) ∧
          m₁ ≤ (∫ p in (0 : ℝ)..1,
            φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) ∧
          (∫ p in (0 : ℝ)..1,
            φ p ^ 2 / laminarDerivProfile (vorticityPrimitive ω) s p) ≤ M₁ ∧
          k₁ ≤ (∫ p in (0 : ℝ)..1,
            derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 /
              laminarDerivProfile (vorticityPrimitive ω) s p ^ 4) ∧
          (∫ p in (0 : ℝ)..1,
            derivWithin φ (Icc (0 : ℝ) 1) p ^ 3 /
              laminarDerivProfile (vorticityPrimitive ω) s p ^ 4) ≤ K₁ := by
  set Ω := vorticityPrimitive ω
  have hω_cont : ContinuousOn ω (Icc (0 : ℝ) 1) := hω.continuousOn
  have hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1) := continuousOn_vorticityPrimitive_Icc hω_cont
  obtain ⟨m₀, M₀, Mω, hm₀, hm₀M₀, hMω, hadm, hbdd, hω_bdd⟩ :=
    exists_uniform_laminar_bounds hω hsc
  have hM₀ : 0 < M₀ := hm₀.trans_le hm₀M₀
  set K := max (M₀ ^ 3) (1 / m₀)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hexp_ge : 0 ≤ Real.exp K - 1 := sub_nonneg.mpr (Real.one_le_exp hK.le)
  set C_err := (M₀ ^ 6 / m₀ ^ 2) / K * (Real.exp K - 1)
  have hC_err_nn : 0 ≤ C_err := by positivity
  set C_lip := Real.exp K / m₀ * (Real.exp K - 1) / K
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  set C_lam : ℝ := 2 / (m₀ ^ 6 / (3 * M₀))
  have hC_lam : 0 < C_lam := by positivity
  set η_raw : ℝ := min (1 / (4 * C_lam))
    (min (1 / (2 * (C_lip + 1) * C_lam)) (1 / (8 * (C_err + 1) * C_lam ^ 2)))
  have hη_pos : 0 < η_raw := by positivity
  obtain ⟨δ_c, hδ_c, hI_close⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_laminarDispersionIntegral hΩ hsc) η_raw hη_pos
  set δ₀ : ℝ := min (δ_c / 2) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_c) zero_lt_one
  have hδ₀_le : δ₀ ≤ 1 := min_le_right _ _
  set ψ_lo : ℝ := m₀ ^ 3 / 2
  set ψ_hi : ℝ := 2 * M₀ ^ 3
  set cφ : ℝ := (m₀ ^ 3 / 2) / ψ_hi
  have hcφ : 0 < cφ := by positivity
  set Cφ : ℝ := max (max (2 * M₀ ^ 3 / ψ_lo)
    ((6 * Mω * M₀ ^ 5 + 2 * M₀ ^ 5) / ψ_lo)) (max cφ 1)
  have hCφ_ge : cφ ≤ Cφ := le_trans (le_max_left _ _) (le_max_right _ _)
  set m₁ : ℝ := cφ ^ 2 / (3 * M₀)
  set M₁ : ℝ := Cφ ^ 2 / m₀
  set k₁ : ℝ := cφ ^ 3 / M₀ ^ 4
  set K₁ : ℝ := Cφ ^ 3 / m₀ ^ 4
  have hm₁M₁ : m₁ ≤ M₁ := div_le_div₀ (by positivity)
    (pow_le_pow_left₀ hcφ.le hCφ_ge 2) hm₀ (by linarith)
  have hk₁K₁ : k₁ ≤ K₁ := div_le_div₀ (by positivity)
    (pow_le_pow_left₀ hcφ.le hCφ_ge 3) (by positivity) (pow_le_pow_left₀ hm₀.le hm₀M₀ 4)
  refine ⟨δ₀, m₀, M₀, Mω, cφ, Cφ, C_lam, m₁, M₁, k₁, K₁,
    hδ₀_pos, hδ₀_le, hm₀, hm₀M₀, hMω, hcφ, hCφ_ge, hC_lam,
    by positivity, hm₁M₁, by positivity, hk₁K₁, hω_bdd, fun s hs_mem ↦ ?_⟩
  have hs_Icc : s ∈ Icc s_c (s_c + 1) := ⟨hs_mem.1.le, hs_mem.2.le.trans (by linarith)⟩
  have hs : IsAdmissibleLaminarSpeed Ω s := hadm s hs_Icc
  have hbdd_s := hbdd s hs_Icc
  have hIs_lt : laminarDispersionIntegral Ω s < 1 := by
    rw [← hcrit]; exact laminarDispersionIntegral_strictAnti hΩ hsc hs_mem.1
  have hgap_lt : 1 - laminarDispersionIntegral Ω s < η_raw := by
    have hdist : dist s s_c < δ_c := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_mem.1)]
      exact (sub_lt_iff_lt_add'.mpr hs_mem.2).trans_le
        ((min_le_left _ _).trans_lt (half_lt_self hδ_c)).le
    have hclose := hI_close hdist
    rw [Real.dist_eq, hcrit, abs_sub_comm, abs_of_pos (sub_pos.mpr hIs_lt)] at hclose
    exact hclose
  obtain ⟨μ₁, hμ₁_pos, hμ₁_gap, hμ₁_q, hlip_μ₁, hroot⟩ :=
    exists_shooting_eigenvalue hΩ hs hm₀ hm₀M₀ hbdd_s hIs_lt hgap_lt
  obtain ⟨lam, φ, hprinc, hφ1, hlam_sq, hφ_c2, hφ_pt, hM_lo, hM_hi, hK_lo, hK_hi⟩ :=
    eigenpair_of_shooting_root hω_cont hs hm₀ hm₀M₀ hMω hbdd_s hω_bdd hμ₁_pos hμ₁_q
      hlip_μ₁ hroot
  exact ⟨hs, hbdd_s, lam, φ, hprinc, hφ1, by rwa [hlam_sq], by rwa [hlam_sq],
    hφ_c2, hφ_pt, hM_lo, hM_hi, hK_lo, hK_hi⟩

end NearCriticalEigenpair

end WaterWave
