module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs

import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Rescaling
import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevVirial

/-!
# Pohozaev--Nehari Multiplier Identities, Strict Nehari Action Excess, and Constrained Lower Bounds

Lagrange-multiplier energy identities and positivity for focusing nonlinear Schrödinger weak
solutions on open domains $\Omega \subseteq \mathbb{R}^N$, the whole-space Pohozaev--Nehari--energy
identity and ground-state frequency scaling in the mass-subcritical regime, non-strict and strict
Nehari action comparisons against whole-space autonomous ground states, and the constrained lower
bound and strict absence of $S_\rho(\Omega)$-minimizers.

## Main declarations

* `TauCeti.IsWeakSchrodingerSol.lagrangeMultiplier_mul_sq`,
  `TauCeti.IsWeakSchrodingerSol.lagrangeMultiplier_pos`: Lagrange-multiplier energy identity and
  positivity for weak Schrödinger solutions on $S_\rho(\Omega)$.
* `TauCeti.pohozaev_nehari_mul_norm_value_sq_eq`,
  `TauCeti.pohozaev_nehari_norm_value_sq_eq_of_ne_zero`,
  `TauCeti.groundState_freq_eq_rpow_two_mul`, `TauCeti.groundState_freq_eq_rpow_of_sqrt`:
  unconditional Pohozaev--Nehari--energy identity, $L^2$-norm formula, and mass-subcritical
  ground-state frequency scaling laws.
* `TauCeti.autonomousAction_le_schrodingerAction_of_isMassNehariMember`,
  `TauCeti.autonomousAction_lt_schrodingerAction_of_isMassNehariMember`: non-strict and strict
  Nehari action comparisons against whole-space Nehari minimizers.
* `TauCeti.IsAutonomousGroundStateAt.le_schrodingerEnergy_of_mem_massSphere`,
  `TauCeti.IsAutonomousGroundStateAt.lt_schrodingerEnergy_of_mem_massSphere`,
  `TauCeti.IsAutonomousGroundStateAt.ne_schrodingerEnergy_of_mem_massSphere`,
  `TauCeti.IsAutonomousGroundStateAt.not_exists_massSphere_minimizer`: constrained lower bound and
  strict absence of $S_\rho(\Omega)$-minimizers.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Lagrange-multiplier energy identity and positivity -/

section LagrangeMultiplier

/-- Lagrange-multiplier energy identity for a weak solution $u \in S_\rho(\Omega)$ of
$-\Delta u + \lambda u + V u = |u|^{p-2} u$ with $p > 2$. -/
theorem IsWeakSchrodingerSol.lagrangeMultiplier_mul_sq {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam ρ : ℝ} (hp : 2 < p) {V : ℝ^[N] → ℝ} {u : H₀¹(Omega)}
    (hu_sph : u ∈ massSphere Omega ρ) (hsol : IsWeakSchrodingerSol Omega p lam V u) :
    lam * ρ ^ 2 =
      -p * schrodingerEnergy Omega p V u +
        ((p - 2) / 2) * ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 +
        ((p - 2) / 2) * ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  obtain ⟨_, _, hneh⟩ := hsol.nehari_eq hp
  rw [mem_massSphere_iff.mp hu_sph] at hneh
  rw [schrodingerEnergy_def]
  field_simp [hp0]
  linarith

/-- Positivity of the Lagrange multiplier $\lambda > 0$ for a weak solution $u \in S_\rho(\Omega)$
with $p > 2$, $V \ge 0$ a.e. on $\Omega$, and negative energy $E(u) < 0$. -/
theorem IsWeakSchrodingerSol.lagrangeMultiplier_pos {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam ρ : ℝ} (hp : 2 < p) {V : ℝ^[N] → ℝ} (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x)
    {u : H₀¹(Omega)} (hu_sph : u ∈ massSphere Omega ρ)
    (hsol : IsWeakSchrodingerSol Omega p lam V u) (hE : schrodingerEnergy Omega p V u < 0) :
    0 < lam := by
  have hmul := hsol.lagrangeMultiplier_mul_sq hp hu_sph
  have hp_pos : 0 < p := zero_lt_two.trans hp
  have hp2_pos : 0 < (p - 2) / 2 := by linarith
  have hgrad_nonneg : 0 ≤ ((p - 2) / 2) * ‖W1p.gradient (u : H¹(Omega))‖ ^ 2 :=
    mul_nonneg hp2_pos.le (sq_nonneg _)
  have hVint_nonneg : 0 ≤ ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 :=
    integral_nonneg_of_ae
      (hV.mono fun x hx ↦ mul_nonneg hx (sq_nonneg (W1p.value (u : H¹(Omega)) x)))
  have hVterm_nonneg : 0 ≤ ((p - 2) / 2) * ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 :=
    mul_nonneg hp2_pos.le hVint_nonneg
  have hnegE_pos : 0 < -p * schrodingerEnergy Omega p V u := by nlinarith
  have hprod_pos : 0 < lam * ρ ^ 2 := by linarith
  by_contra hlam_le
  have hlam_nonpos : lam ≤ 0 := not_lt.mp hlam_le
  have hprod_nonpos : lam * ρ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam_nonpos (sq_nonneg ρ)
  linarith

end LagrangeMultiplier

/-! ### Pohozaev--Nehari--energy identity and ground-state frequency scaling -/

section PohozaevAndFrequencyScaling

private lemma pohozaev_nehari_alg {N : ℕ} {p lam G M Ip E : ℝ} (hp : IsMassSubcritical N p)
    (hneh : G + lam * M = Ip)
    (hpoh : (((N : ℝ) - 2) / 2) * G + ((N : ℝ) / 2) * lam * M = ((N : ℝ) / p) * Ip)
    (hE : E = (1 / 2 : ℝ) * G - (1 / p) * Ip) :
    lam * M = -2 * (1 + massSubcriticalScaleExp N p) * E := by
  have hp' := isMassSubcritical_iff.mp hp
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp'.2.1).ne'
  have hden_pos : 0 < 4 - (N : ℝ) * (p - 2) := hp.four_sub_dim_mul_sub_two_pos
  have hden0 : 4 - (N : ℝ) * (p - 2) ≠ 0 := hden_pos.ne'
  have h1s : 1 + massSubcriticalScaleExp N p =
      (2 * p - (N : ℝ) * (p - 2)) / (4 - (N : ℝ) * (p - 2)) :=
    one_add_massSubcriticalScaleExp hp'.1 hp'.2.2.ne
  have hcomb : (4 - (N : ℝ) * (p - 2)) * (lam * M) + 2 * (2 * p - (N : ℝ) * (p - 2)) * E = 0 := by
    have hpoh' : p * (((N : ℝ) - 2) / 2 * G + (N : ℝ) / 2 * lam * M) = (N : ℝ) * Ip := by
      have hmul := congrArg (p * ·) hpoh
      rwa [← mul_assoc, mul_div_cancel₀ _ hp0] at hmul
    have hE' : 2 * p * E = p * G - 2 * Ip := by
      have hmul := congrArg (2 * p * ·) hE
      rw [mul_sub] at hmul
      have h1 : 2 * p * ((1 / 2 : ℝ) * G) = p * G := by ring
      have h2 : 2 * p * ((1 / p) * Ip) = 2 * Ip := by field_simp [hp0]
      rw [h1, h2] at hmul
      exact hmul
    have hmul0 :
        2 * p * ((4 - (N : ℝ) * (p - 2)) * (lam * M) +
          2 * (2 * p - (N : ℝ) * (p - 2)) * E) = 0 := by
      calc 2 * p * ((4 - (N : ℝ) * (p - 2)) * (lam * M) +
            2 * (2 * p - (N : ℝ) * (p - 2)) * E)
          = (4 - (N : ℝ) * (p - 2)) * (2 * p * (lam * M)) +
            2 * (2 * p - (N : ℝ) * (p - 2)) * (2 * p * E) := by ring
        _ = (4 - (N : ℝ) * (p - 2)) * (2 * p * (lam * M)) +
            2 * (2 * p - (N : ℝ) * (p - 2)) * (p * G - 2 * Ip) := by rw [hE']
        _ = 8 * p * (G + lam * M - Ip) -
            4 * (p - 2) *
              (p * (((N : ℝ) - 2) / 2 * G + (N : ℝ) / 2 * lam * M) - (N : ℝ) * Ip) := by ring
        _ = 0 := by rw [hneh, hpoh']; ring
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero hp0)
  rw [h1s]
  field_simp [hden0]
  linarith

/-- Pohozaev--Nehari--energy identity
$\lambda \|v\|_{L^2(\mathbb{R}^N)}^2 = -2(1 + s(N, p)) E_\infty(v)$ for every autonomous
whole-space weak solution $v \in H^1(\mathbb{R}^N)$ in the mass-subcritical regime. -/
theorem pohozaev_nehari_mul_norm_value_sq_eq {N : ℕ} {p lam : ℝ}
    (hp : IsMassSubcritical N p) {v : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam v) :
    lam * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 =
      -2 * (1 + massSubcriticalScaleExp N p) * autonomousEnergy ⊤Ω[N] p v := by
  have hp' := isMassSubcritical_iff.mp hp
  have hweak : IsWeakSchrodingerSol ⊤Ω[N] p lam 0 v := isAutonomousLimitSol_iff.mp hsol
  obtain ⟨_, _, hneh⟩ := hweak.nehari_eq hp'.2.1
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at hneh
  have hpoh := pohozaev_wholeSpace_identity_proof hp.isEnergySubcritical hsol
  have hE : autonomousEnergy ⊤Ω[N] p v =
      (1 / 2 : ℝ) * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 -
        (1 / p) * ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p := by
    rw [autonomousEnergy_def]
    simp only [Opens.coe_top, setIntegral_univ]
  exact pohozaev_nehari_alg hp hneh hpoh hE

/-- Exact $L^2$-norm formula
$\|v\|_{L^2(\mathbb{R}^N)}^2 = 2 \frac{1 + s(N, p)}{\lambda} (-E_\infty(v))$ for an autonomous
whole-space weak solution at nonzero frequency $\lambda \ne 0$ in the mass-subcritical regime. -/
theorem pohozaev_nehari_norm_value_sq_eq_of_ne_zero {N : ℕ} {p lam : ℝ}
    (hp : IsMassSubcritical N p) (hlam : lam ≠ 0) {v : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam v) :
    ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 =
      2 * ((1 + massSubcriticalScaleExp N p) / lam) * (-autonomousEnergy ⊤Ω[N] p v) := by
  have hmul := pohozaev_nehari_mul_norm_value_sq_eq hp hsol
  field_simp [hlam]
  linarith

/-- Mass-subcritical ground-state frequency scaling law $\lambda_{\rho^2} = \rho^{2 s(N, p)}
\lambda_1$ relating autonomous ground-state configurations at masses $1$ and $\rho > 0$. -/
theorem groundState_freq_eq_rpow_two_mul {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ)
    {w₁ w_ρ : H₀¹(⊤Ω[N])} {w₁_rad w_ρ_rad : ℝ → ℝ} {m₁ lam₁ c₁ m_ρ lam_ρ c_ρ : ℝ}
    (hw₁ : IsAutonomousGroundStateAt p 1 w₁ w₁_rad m₁ lam₁ c₁)
    (hw_ρ : IsAutonomousGroundStateAt p ρ w_ρ w_ρ_rad m_ρ lam_ρ c_ρ) :
    lam_ρ = ρ ^ (2 * massSubcriticalScaleExp N p) * lam₁ := by
  have hw₁' := isAutonomousGroundStateAt_iff.mp hw₁
  have hw_ρ' := isAutonomousGroundStateAt_iff.mp hw_ρ
  have h1 := pohozaev_nehari_mul_norm_value_sq_eq hp hw₁'.1.2.1
  rw [mem_massSphere_iff.mp hw₁'.1.1, one_pow, mul_one, ← hw₁'.2.1.2.1] at h1
  have hρ_eq := pohozaev_nehari_mul_norm_value_sq_eq hp hw_ρ'.1.2.1
  rw [mem_massSphere_iff.mp hw_ρ'.1.1, ← hw_ρ'.2.1.2.1] at hρ_eq
  have hm_inf := hw₁.sInf_autonomousEnergy_rescaled hp (pow_pos hρ 2)
  rw [Real.sqrt_sq hρ.le, mul_one] at hm_inf
  have hm_eq : m_ρ = rescaledGroundStateEnergy N p m₁ (ρ ^ 2) :=
    hw_ρ'.2.1.2.2.1.trans hm_inf.symm
  have hpow : (ρ ^ 2) ^ (1 + massSubcriticalScaleExp N p) =
      ρ ^ 2 * ρ ^ (2 * massSubcriticalScaleExp N p) := by
    rw [Real.rpow_add (pow_pos hρ 2), Real.rpow_one]
    congr 1
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le, Nat.cast_ofNat]
  rw [rescaledGroundStateEnergy_def, hpow] at hm_eq
  have hmul : lam_ρ * ρ ^ 2 = (ρ ^ (2 * massSubcriticalScaleExp N p) * lam₁) * ρ ^ 2 := by
    calc lam_ρ * ρ ^ 2
        = -2 * (1 + massSubcriticalScaleExp N p) * m_ρ := hρ_eq
      _ = -2 * (1 + massSubcriticalScaleExp N p) *
            (ρ ^ 2 * ρ ^ (2 * massSubcriticalScaleExp N p) * m₁) := by rw [hm_eq]
      _ = ρ ^ (2 * massSubcriticalScaleExp N p) *
            (-2 * (1 + massSubcriticalScaleExp N p) * m₁) * ρ ^ 2 := by ring
      _ = (ρ ^ (2 * massSubcriticalScaleExp N p) * lam₁) * ρ ^ 2 := by rw [← h1]
  exact mul_right_cancel₀ (pow_ne_zero 2 hρ.ne') hmul

/-- Mass-subcritical ground-state frequency scaling law $\lambda_\mu = \mu^{s(N, p)} \lambda_1$
for ground-state configurations at masses $1$ and $\sqrt{\mu}$ ($\mu > 0$). -/
theorem groundState_freq_eq_rpow_of_sqrt {N : ℕ} {p μ : ℝ}
    (hp : IsMassSubcritical N p) (hμ : 0 < μ)
    {w₁ w_μ : H₀¹(⊤Ω[N])} {w₁_rad w_μ_rad : ℝ → ℝ} {m₁ lam₁ c₁ m_μ lam_μ c_μ : ℝ}
    (hw₁ : IsAutonomousGroundStateAt p 1 w₁ w₁_rad m₁ lam₁ c₁)
    (hw_μ : IsAutonomousGroundStateAt p √μ w_μ w_μ_rad m_μ lam_μ c_μ) :
    lam_μ = μ ^ massSubcriticalScaleExp N p * lam₁ := by
  have h := groundState_freq_eq_rpow_two_mul hp (Real.sqrt_pos.mpr hμ) hw₁ hw_μ
  have hpow : (√μ) ^ (2 * massSubcriticalScaleExp N p) = μ ^ massSubcriticalScaleExp N p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hμ.le]
    congr 1
    ring
  rwa [hpow] at h

end PohozaevAndFrequencyScaling

/-! ### Non-strict and strict Nehari action comparisons -/

section NehariComparisons

private lemma integrable_and_integral_abs_rpow_extendByZeroL {N : ℕ} {Omega : Opens ℝ^[N]}
    {p : ℝ} (hp : 0 < p) {v : H₀¹(Omega)}
    (hint : Integrable (fun x ↦ |W1p.value (v : H¹(Omega)) x| ^ p) (volume.restrict Omega)) :
    Integrable
      (fun x ↦ |W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x| ^ p)
      (volume.restrict ⊤Ω[N]) ∧
    (∫ x in (⊤Ω[N] : Set ℝ^[N]),
      |W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x| ^ p) =
    ∫ x in Omega, |W1p.value (v : H¹(Omega)) x| ^ p := by
  have heq :
      (fun x : ℝ^[N] ↦
        |W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (fun x ↦ |W1p.value (v : H¹(Omega)) x| ^ p) :=
    (W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) v).mono fun x hx ↦ by
      dsimp only
      rw [hx]
      by_cases hxΩ : x ∈ (Omega : Set ℝ^[N]) <;> simp [hxΩ, Real.zero_rpow hp.ne']
  have hint_ind :
      Integrable ((Omega : Set ℝ^[N]).indicator (fun x ↦ |W1p.value (v : H¹(Omega)) x| ^ p))
        volume :=
    (integrable_indicator_iff Omega.isOpen.measurableSet).mpr hint
  refine ⟨by simpa only [Opens.coe_top, Measure.restrict_univ] using hint_ind.congr heq.symm, ?_⟩
  simp only [Opens.coe_top, setIntegral_univ]
  rw [integral_congr_ae heq, integral_indicator Omega.isOpen.measurableSet]

private lemma integrable_and_integral_abs_rpow_smul_top {N : ℕ} {p t : ℝ} (ht : 0 < t)
    {u : H₀¹(⊤Ω[N])}
    (hint : Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) (volume.restrict ⊤Ω[N])) :
    Integrable (fun x ↦ |W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p)
      (volume.restrict ⊤Ω[N]) ∧
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p) =
    t ^ p * ∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  have hsmul : (W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] fun x ↦ t * W1p.value (u : H¹(⊤Ω[N])) x := by
    have hcoe : ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) = t • (u : H¹(⊤Ω[N])) := rfl
    rw [hcoe]
    exact (W1p.value_smul_ae t (u : H¹(⊤Ω[N]))).mono fun x hx ↦ by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have heq : (fun x : ℝ^[N] ↦ |W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p)
      =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])]
      fun x ↦ t ^ p * |W1p.value (u : H¹(⊤Ω[N])) x| ^ p :=
    hsmul.mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
  exact ⟨(hint.const_mul (t ^ p)).congr heq.symm,
    (integral_congr_ae heq).trans (integral_const_mul (t ^ p) _)⟩

private lemma norm_gradient_smul_top {N : ℕ} {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ = t * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ := by
  have hgrad : W1p.gradient ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      t • W1p.gradient (u : H¹(⊤Ω[N])) :=
    W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) t (u : H¹(⊤Ω[N]))
  rw [hgrad, norm_smul, Real.norm_of_nonneg ht.le]

private lemma norm_value_smul_top {N : ℕ} {t : ℝ} (ht : 0 < t) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ = t * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := by
  have hval : W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
      t • W1p.value (u : H¹(⊤Ω[N])) :=
    W1p.value_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) t (u : H¹(⊤Ω[N]))
  rw [hval, norm_smul, Real.norm_of_nonneg ht.le]

private lemma nehari_top_of_parts {N : ℕ} {p lam B : ℝ} (hp : 0 < p) {z : H₀¹(⊤Ω[N])}
    (hz_ne : z ≠ 0)
    (hz_int : Integrable (fun x ↦ |W1p.value (z : H¹(⊤Ω[N])) x| ^ p) (volume.restrict ⊤Ω[N]))
    (hquad : ‖W1p.gradient (z : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (z : H¹(⊤Ω[N]))‖ ^ 2 = B)
    (hintp : (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (z : H¹(⊤Ω[N])) x| ^ p) = B) :
    IsMassNehariMember ⊤Ω[N] p lam 0 z ∧
      autonomousAction ⊤Ω[N] p lam z = ((p - 2) / (2 * p)) * B := by
  refine ⟨isMassNehariMember_iff.mpr ⟨hz_ne, ?_, hz_int, ?_⟩, ?_⟩
  · have h0 : (fun x : ℝ^[N] ↦ (0 : ℝ^[N] → ℝ) x *
        (W1p.value (z : H¹(⊤Ω[N])) x) ^ 2) = 0 :=
      funext fun _ ↦ by simp
    rw [h0]
    exact integrable_zero _ _ _
  · simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
    exact hquad.trans hintp.symm
  · rw [autonomousAction_def, autonomousEnergy_def, hintp]
    have hp0 : p ≠ 0 := hp.ne'
    have hlin : (1 / 2 : ℝ) * ‖W1p.gradient (z : H¹(⊤Ω[N]))‖ ^ 2 +
        (lam / 2) * ‖W1p.value (z : H¹(⊤Ω[N]))‖ ^ 2 = (1 / 2 : ℝ) * B := by
      rw [← hquad]
      ring
    calc (1 / 2 : ℝ) * ‖W1p.gradient (z : H¹(⊤Ω[N]))‖ ^ 2 - (1 / p) * B +
          (lam / 2) * ‖W1p.value (z : H¹(⊤Ω[N]))‖ ^ 2
        = (1 / 2 : ℝ) * B - (1 / p) * B := by linarith
      _ = ((p - 2) / (2 * p)) * B := by field_simp [hp0]

private lemma nehari_smul_top_exists {N : ℕ} {p lam t A : ℝ} (hp : 0 < p) (ht : 0 < t)
    {u : H₀¹(⊤Ω[N])} (hu_ne : u ≠ 0)
    (hu_int : Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) (volume.restrict ⊤Ω[N]))
    (hA : ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ 2 = A)
    (hscale : t ^ p * (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) =
      t ^ 2 * A) :
    ∃ z : H₀¹(⊤Ω[N]), (t = 1 → z = u) ∧
      IsMassNehariMember ⊤Ω[N] p lam 0 z ∧
      autonomousAction ⊤Ω[N] p lam z = ((p - 2) / (2 * p)) * (t ^ 2 * A) := by
  obtain ⟨hz_int, hz_eq⟩ := integrable_and_integral_abs_rpow_smul_top ht hu_int
  have hng := norm_gradient_smul_top ht u
  have hnv := norm_value_smul_top ht u
  have hz_quad : ‖W1p.gradient ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 +
      lam * ‖W1p.value ((t • u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ 2 = t ^ 2 * A := by
    rw [hng, hnv, ← hA]
    ring
  obtain ⟨hneh, hact⟩ :=
    nehari_top_of_parts hp (smul_ne_zero ht.ne' hu_ne) hz_int hz_quad (hz_eq.trans hscale)
  exact ⟨t • u, fun ht1 ↦ by rw [ht1, one_smul], hneh, hact⟩

private lemma nehari_scale_scalar {p A I_V : ℝ} (hp : 2 < p) (hA : 0 < A) (hIV : 0 ≤ I_V) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (I_V = 0 → t = 1) ∧ t ^ p * (A + I_V) = t ^ 2 * A := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hAIV_pos : 0 < A + I_V := by linarith
  have hratio_pos : 0 < A / (A + I_V) := div_pos hA hAIV_pos
  have hratio_le : A / (A + I_V) ≤ 1 := (div_le_one hAIV_pos).mpr (by linarith)
  let t : ℝ := (A / (A + I_V)) ^ (1 / (p - 2))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hratio_pos _
  have ht_le : t ≤ 1 := Real.rpow_le_one hratio_pos.le hratio_le (div_nonneg zero_le_one hp2.le)
  have ht_one_of : I_V = 0 → t = 1 := fun h0 ↦ by
    dsimp only [t]
    rw [h0, add_zero, div_self hA.ne', Real.one_rpow]
  have ht_rpow : t ^ (p - 2) = A / (A + I_V) := by
    dsimp only [t]
    rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hp2.ne', Real.rpow_one]
  have ht_mul : t ^ p * (A + I_V) = t ^ 2 * A := by
    have htp : t ^ p = t ^ 2 * t ^ (p - 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos, Nat.cast_ofNat]
      congr 1
      ring
    rw [htp, ht_rpow, mul_assoc, div_mul_cancel₀ _ hAIV_pos.ne']
  exact ⟨t, ht_pos, ht_le, ht_one_of, ht_mul⟩

private lemma schrodingerAction_of_nehari_eq {N : ℕ} {Omega : Opens ℝ^[N]} {p lam A I_V : ℝ}
    (hp : 0 < p) {V : ℝ^[N] → ℝ} {v : H₀¹(Omega)}
    (hA : ‖W1p.gradient (v : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (v : H¹(Omega))‖ ^ 2 = A)
    (hIV : (∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) = I_V)
    (hIp : (∫ x in Omega, |W1p.value (v : H¹(Omega)) x| ^ p) = A + I_V) :
    schrodingerAction Omega p lam V v = ((p - 2) / (2 * p)) * (A + I_V) := by
  rw [schrodingerAction_def, schrodingerEnergy_def, hIV, hIp]
  have hp0 : p ≠ 0 := hp.ne'
  have hsum : (1 / 2 : ℝ) * ‖W1p.gradient (v : H¹(Omega))‖ ^ 2 + (1 / 2 : ℝ) * I_V +
      (lam / 2) * ‖W1p.value (v : H¹(Omega))‖ ^ 2 = (1 / 2 : ℝ) * (A + I_V) := by
    rw [← hA]
    ring
  calc (1 / 2 : ℝ) * ‖W1p.gradient (v : H¹(Omega))‖ ^ 2 + (1 / 2 : ℝ) * I_V -
        (1 / p) * (A + I_V) + (lam / 2) * ‖W1p.value (v : H¹(Omega))‖ ^ 2
      = (1 / 2 : ℝ) * (A + I_V) - (1 / p) * (A + I_V) := by linarith
    _ = ((p - 2) / (2 * p)) * (A + I_V) := by field_simp [hp0]

private lemma extendByZeroL_ne_zero_of_ne_zero {N : ℕ} {Omega : Opens ℝ^[N]} {v : H₀¹(Omega)}
    (hv : v ≠ 0) : W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v ≠ 0 := by
  have hval_ne : W1p.value (v : H¹(Omega)) ≠ 0 := fun h0 ↦ hv <|
    W1p0.ext_value (mu := volume) (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero])
  intro h0
  have hn : ‖W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N]))‖ = 0 := by
    rw [h0, Submodule.coe_zero, W1p.value_zero, norm_zero]
  rw [W1p0.norm_value_extendByZeroL (E := ℝ^[N]) (mu := volume) (p := 2)
    (le_top : Omega ≤ ⊤Ω[N]) v] at hn
  exact (norm_ne_zero_iff.mpr hval_ne) hn

private lemma nehari_scale_data {N : ℕ} {Omega : Opens ℝ^[N]} {p lam : ℝ} (hp : 2 < p)
    (hlam : 0 < lam) {V : ℝ^[N] → ℝ} (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x)
    {v : H₀¹(Omega)} (hv : IsMassNehariMember Omega p lam V v) :
    ∃ z : H₀¹(⊤Ω[N]), ∃ t A : ℝ,
      (t = 1 → z = W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v) ∧
      0 < A ∧
      0 ≤ ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2 ∧
      0 < t ∧ t ≤ 1 ∧
      ((∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) = 0 → t = 1) ∧
      IsMassNehariMember ⊤Ω[N] p lam 0 z ∧
      autonomousAction ⊤Ω[N] p lam z = ((p - 2) / (2 * p)) * (t ^ 2 * A) ∧
      schrodingerAction Omega p lam V v =
        ((p - 2) / (2 * p)) *
          (A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) := by
  have hp0 : 0 < p := zero_lt_two.trans hp
  have hv' := isMassNehariMember_iff.mp hv
  have hval_ne : W1p.value (v : H¹(Omega)) ≠ 0 := fun h0 ↦ hv'.1 <|
    W1p0.ext_value (mu := volume) (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero])
  have hA_pos : 0 < ‖W1p.gradient (v : H¹(Omega))‖ ^ 2 +
      lam * ‖W1p.value (v : H¹(Omega))‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hlam (pow_pos (norm_pos_iff.mpr hval_ne) 2))
  have hIV_nonneg : 0 ≤ ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2 :=
    integral_nonneg_of_ae
      (hV.mono fun x hx ↦ mul_nonneg hx (sq_nonneg (W1p.value (v : H¹(Omega)) x)))
  refine (nehari_scale_scalar hp hA_pos hIV_nonneg).elim fun t ht ↦ ?_
  have hv_ext_ne := extendByZeroL_ne_zero_of_ne_zero hv'.1
  have hext := integrable_and_integral_abs_rpow_extendByZeroL hp0 hv'.2.2.1
  have hA_ext : ‖W1p.gradient (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N]))‖ ^ 2 +
      lam * ‖W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N]))‖ ^ 2 =
      ‖W1p.gradient (v : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (v : H¹(Omega))‖ ^ 2 := by
    rw [W1p0.norm_gradient_extendByZeroL (E := ℝ^[N]) (mu := volume) (p := 2)
      (le_top : Omega ≤ ⊤Ω[N]) v,
      W1p0.norm_value_extendByZeroL (E := ℝ^[N]) (mu := volume) (p := 2)
      (le_top : Omega ≤ ⊤Ω[N]) v]
  have hscale : t ^ p * (∫ x in (⊤Ω[N] : Set ℝ^[N]),
      |W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x| ^ p) =
      t ^ 2 * (‖W1p.gradient (v : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (v : H¹(Omega))‖ ^ 2) := by
    rw [hext.2, ← hv'.2.2.2, ht.2.2.2]
  refine (nehari_smul_top_exists hp0 ht.1 hv_ext_ne hext.1 hA_ext hscale).elim fun z hz ↦ ?_
  have hv_act := schrodingerAction_of_nehari_eq hp0 rfl rfl hv'.2.2.2.symm
  exact ⟨z, t, ‖W1p.gradient (v : H¹(Omega))‖ ^ 2 + lam * ‖W1p.value (v : H¹(Omega))‖ ^ 2,
    hz.1, hA_pos, hIV_nonneg, ht.1, ht.2.1, ht.2.2.1, hz.2.1, hz.2.2, hv_act⟩

private lemma ae_abs_eq_rad_of_eq_pm_translateUniv {N : ℕ} {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    (hw_ae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖)
    {u : H₀¹(⊤Ω[N])} {y : ℝ^[N]}
    (hu : u = W1p0.translateUniv y w ∨ u = -W1p0.translateUniv y w) :
    ∀ᵐ x : ℝ^[N], |W1p.value (u : H¹(⊤Ω[N])) x| = |w_rad ‖x - y‖| := by
  have htr_w : (W1p.value (W1p0.translateUniv y w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ w_rad ‖x - y‖ :=
    (W1p0.value_translateUniv_ae y w).trans
      ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp hw_ae)
  rcases hu with rfl | rfl
  · exact htr_w.mono fun x hx ↦ congrArg abs hx
  · have hneg := W1p.value_neg_ae (mu := volume) (Omega := ⊤Ω[N]) (p := 2)
      (W1p0.translateUniv y w : H¹(⊤Ω[N]))
    simp only [Opens.coe_top, Measure.restrict_univ] at hneg
    filter_upwards [hneg, htr_w] with x hx1 hx2
    have hcoe : ((-W1p0.translateUniv y w : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
        -(W1p0.translateUniv y w : H¹(⊤Ω[N])) := rfl
    rw [hcoe, hx1, Pi.neg_apply, abs_neg, hx2]

/-- Non-strict Nehari action comparison $E_{\lambda,\infty}(w) \le E_\lambda(v)$ for any
whole-space Nehari minimizer $w$ and any $v \in \mathcal{N}_\lambda(\Omega; V)$ with $p > 2$,
$\lambda > 0$, and $V \ge 0$ a.e. on $\Omega$. -/
theorem autonomousAction_le_schrodingerAction_of_isMassNehariMember {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam : ℝ} (hp : 2 < p) (hlam : 0 < lam) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) {w : H₀¹(⊤Ω[N])}
    (hw_min : ∀ z : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 z →
      autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam z)
    {v : H₀¹(Omega)} (hv : IsMassNehariMember Omega p lam V v) :
    autonomousAction ⊤Ω[N] p lam w ≤ schrodingerAction Omega p lam V v := by
  obtain ⟨z, t, A, _, hA_pos, hIV_nonneg, ht_pos, ht_le, _, hz_neh, hz_act, hv_act⟩ :=
    nehari_scale_data hp hlam hV hv
  have hcoeff_pos : 0 < (p - 2) / (2 * p) := div_pos (sub_pos.mpr hp) (by linarith)
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have ht2A_le : t ^ 2 * A ≤ A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2 := by
    nlinarith
  have hchain : ((p - 2) / (2 * p)) * (t ^ 2 * A) ≤
      ((p - 2) / (2 * p)) * (A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) :=
    mul_le_mul_of_nonneg_left ht2A_le hcoeff_pos.le
  have hle_z := hw_min z hz_neh
  rw [hz_act] at hle_z
  rw [hv_act]
  exact hle_z.trans hchain

/-- Strict Nehari action comparison $E_{\lambda,\infty}(w) < E_\lambda(v)$ when $w$ is a positive
radial whole-space Nehari minimizer unique up to sign and translation, and either
$\int_\Omega V v^2 \, dx > 0$ or the zero-extension $\widetilde{v}$ vanishes on a set of positive
Lebesgue measure. -/
theorem autonomousAction_lt_schrodingerAction_of_isMassNehariMember {N : ℕ} {Omega : Opens ℝ^[N]}
    {p lam : ℝ} (hp : 2 < p) (hlam : 0 < lam) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    (hw_min : ∀ z : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 z →
      autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam z)
    (hw_ae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖)
    (hw_pos : ∀ r : ℝ, 0 ≤ r → 0 < w_rad r)
    (hw_uniq : ∀ z : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 z →
      autonomousAction ⊤Ω[N] p lam z = autonomousAction ⊤Ω[N] p lam w →
      ∃ y : ℝ^[N], z = W1p0.translateUniv y w ∨ z = -W1p0.translateUniv y w)
    {v : H₀¹(Omega)} (hv : IsMassNehariMember Omega p lam V v)
    (hstrict : (0 < ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) ∨
      0 < volume {x : ℝ^[N] |
        W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x = 0}) :
    autonomousAction ⊤Ω[N] p lam w < schrodingerAction Omega p lam V v := by
  have hle := autonomousAction_le_schrodingerAction_of_isMassNehariMember hp hlam hV hw_min hv
  refine lt_of_le_of_ne hle ?_
  intro heq
  obtain ⟨z, t, A, hz_def, hA_pos, hIV_nonneg, ht_pos, ht_le, ht_one_of, hz_neh, hz_act, hv_act⟩ :=
    nehari_scale_data hp hlam hV hv
  have hcoeff_pos : 0 < (p - 2) / (2 * p) := div_pos (sub_pos.mpr hp) (by linarith)
  have ht2_le : t ^ 2 ≤ 1 := by nlinarith
  have hle_z : autonomousAction ⊤Ω[N] p lam w ≤ ((p - 2) / (2 * p)) * (t ^ 2 * A) := by
    have h := hw_min z hz_neh
    rwa [hz_act] at h
  have ht2A_le : t ^ 2 * A ≤ A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2 := by
    nlinarith
  have hchain : ((p - 2) / (2 * p)) * (t ^ 2 * A) ≤
      ((p - 2) / (2 * p)) * (A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) :=
    mul_le_mul_of_nonneg_left ht2A_le hcoeff_pos.le
  have hz_eq_w : autonomousAction ⊤Ω[N] p lam z = autonomousAction ⊤Ω[N] p lam w := by
    rw [hz_act, heq, hv_act]
    linarith
  have ht2A_eq : t ^ 2 * A = A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2 := by
    have hmul_eq : ((p - 2) / (2 * p)) * (t ^ 2 * A) =
        ((p - 2) / (2 * p)) * (A + ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) := by
      linarith [heq, hv_act]
    exact mul_left_cancel₀ hcoeff_pos.ne' hmul_eq
  have hIV_zero : (∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) = 0 := by nlinarith
  have ht_one : t = 1 := ht_one_of hIV_zero
  rcases hstrict with hIV_pos | hzero_pos
  · exact hIV_pos.ne' hIV_zero
  · have hz_eq_ext : z = W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v := hz_def ht_one
    obtain ⟨y, hy⟩ := hw_uniq z hz_neh hz_eq_w
    have hae_pos : ∀ᵐ x : ℝ^[N],
        W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x ≠ 0 := by
      filter_upwards [ae_abs_eq_rad_of_eq_pm_translateUniv hw_ae (hz_eq_ext ▸ hy)] with x hx
      have hw_rpos : 0 < w_rad ‖x - y‖ := hw_pos _ (norm_nonneg _)
      intro h0
      rw [h0, abs_zero, abs_of_pos hw_rpos] at hx
      exact hw_rpos.ne hx
    have hvol_zero : volume {x : ℝ^[N] |
        W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x = 0} = 0 := by
      have hae' : ∀ᵐ x : ℝ^[N],
          ¬(W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x = 0) := hae_pos
      simpa only [ae_iff, Classical.not_not] using hae'
    exact hzero_pos.ne' hvol_zero

end NehariComparisons

/-! ### Constrained lower bound and strict absence of mass-sphere minimizers -/

section MassSphereLowerBound

/-- Constrained lower bound $m \le E(u)$ for every $u \in S_\rho(\Omega)$ when $p > 0$, $V \ge 0$
a.e. on $\Omega$, and $(w, w_{\mathrm{rad}}, m, \lambda_\infty, c_1)$ is an autonomous ground-state
configuration at $(p, \rho)$ on $\mathbb{R}^N$. -/
theorem IsAutonomousGroundStateAt.le_schrodingerEnergy_of_mem_massSphere {N : ℕ}
    {Omega : Opens ℝ^[N]} {p ρ : ℝ} (hp : 0 < p) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    {m lam_inf c₁ : ℝ} (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    {u : H₀¹(Omega)} (hu : u ∈ massSphere Omega ρ) :
    m ≤ schrodingerEnergy Omega p V u := by
  have hw' := isAutonomousGroundStateAt_iff.mp hw
  let u_ext : H₀¹(⊤Ω[N]) := W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u
  have hu_ext_sph : u_ext ∈ massSphere ⊤Ω[N] ρ :=
    (extendByZeroL_mem_massSphere_iff (le_top : Omega ≤ ⊤Ω[N])).mpr hu
  have hm_le : m ≤ autonomousEnergy ⊤Ω[N] p u_ext := by
    rw [hw'.2.1.2.2.1]
    exact csInf_le hw'.2.1.1 ⟨u_ext, hu_ext_sph, rfl⟩
  calc m ≤ autonomousEnergy ⊤Ω[N] p u_ext := hm_le
    _ = autonomousEnergy Omega p u := autonomousEnergy_extendByZeroL_top hp u
    _ ≤ schrodingerEnergy Omega p V u := autonomousEnergy_le_schrodingerEnergy p hV u

/-- Strict constrained excess $m < E(u)$ for every $u \in S_\rho(\Omega)$ with $V u^2 \in
L^1(\Omega)$ whenever $\mathcal{L}^N(\mathbb{R}^N \setminus \Omega) > 0$ or $V$ does not vanish
a.e. on $\Omega$. -/
theorem IsAutonomousGroundStateAt.lt_schrodingerEnergy_of_mem_massSphere {N : ℕ}
    {Omega : Opens ℝ^[N]} {p ρ : ℝ} (hp : 0 < p) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    {m lam_inf c₁ : ℝ} (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    {u : H₀¹(Omega)} (hu : u ∈ massSphere Omega ρ)
    (hVu_int : Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2)
      (volume.restrict Omega))
    (hstrict : 0 < volume (Omega : Set ℝ^[N])ᶜ ∨ ¬(V =ᵐ[volume.restrict Omega] 0)) :
    m < schrodingerEnergy Omega p V u := by
  have hle := hw.le_schrodingerEnergy_of_mem_massSphere hp hV hu
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hw' := isAutonomousGroundStateAt_iff.mp hw
  let u_ext : H₀¹(⊤Ω[N]) := W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) u
  have hu_ext_sph : u_ext ∈ massSphere ⊤Ω[N] ρ :=
    (extendByZeroL_mem_massSphere_iff (le_top : Omega ≤ ⊤Ω[N])).mpr hu
  have hm_le : m ≤ autonomousEnergy ⊤Ω[N] p u_ext := by
    rw [hw'.2.1.2.2.1]
    exact csInf_le hw'.2.1.1 ⟨u_ext, hu_ext_sph, rfl⟩
  have hext_eq : autonomousEnergy ⊤Ω[N] p u_ext = autonomousEnergy Omega p u :=
    autonomousEnergy_extendByZeroL_top hp u
  have hdecomp := schrodingerEnergy_eq_autonomousEnergy_add Omega p V u
  have hVint_nonneg : 0 ≤ ∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2 :=
    integral_nonneg_of_ae
      (hV.mono fun x hx ↦ mul_nonneg hx (sq_nonneg (W1p.value (u : H¹(Omega)) x)))
  have hu_ext_en : autonomousEnergy ⊤Ω[N] p u_ext = m := by linarith
  have hVint_zero : (∫ x in Omega, V x * (W1p.value (u : H¹(Omega)) x) ^ 2) = 0 := by linarith
  obtain ⟨y, hy⟩ := hw'.2.1.2.2.2.2 u_ext hu_ext_sph hu_ext_en
  have hind_pos : ∀ᵐ x : ℝ^[N],
      0 < |(Omega : Set ℝ^[N]).indicator (W1p.value (u : H¹(Omega)) : ℝ^[N] → ℝ) x| := by
    filter_upwards [W1p0.value_extendByZeroL_top_ae (mu := volume) (p := 2) u,
      ae_abs_eq_rad_of_eq_pm_translateUniv hw'.2.2.1.2.2.2.2.1 hy] with x hx1 hx2
    have hw_rpos : 0 < w_rad ‖x - y‖ := hw'.2.2.1.2.2.1 _ (norm_nonneg _)
    rw [← hx1, hx2, abs_of_pos hw_rpos]
    exact hw_rpos
  rcases hstrict with hcompl_pos | hV_ne
  · have hae_mem : ∀ᵐ x : ℝ^[N], x ∈ (Omega : Set ℝ^[N]) := by
      filter_upwards [hind_pos] with x hx
      by_contra hxΩ
      rw [Set.indicator_of_notMem hxΩ, abs_zero] at hx
      exact lt_irrefl 0 hx
    have hcompl_zero : volume (Omega : Set ℝ^[N])ᶜ = 0 := by
      have hset : (Omega : Set ℝ^[N])ᶜ = {a : ℝ^[N] | a ∉ (Omega : Set ℝ^[N])} := rfl
      rw [hset]
      exact ae_iff.mp hae_mem
    exact hcompl_pos.ne' hcompl_zero
  · apply hV_ne
    have hu_pos_ae : ∀ᵐ x ∂volume.restrict (Omega : Set ℝ^[N]),
        0 < (W1p.value (u : H¹(Omega)) x) ^ 2 := by
      rw [ae_restrict_iff' Omega.isOpen.measurableSet]
      filter_upwards [hind_pos] with x hx hxΩ
      rw [Set.indicator_of_mem hxΩ] at hx
      exact sq_pos_of_ne_zero (abs_pos.mp hx)
    have hprod_nonneg : (0 : ℝ^[N] → ℝ) ≤ᵐ[volume.restrict (Omega : Set ℝ^[N])]
        fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2 :=
      hV.mono fun x hx ↦ mul_nonneg hx (sq_nonneg _)
    have hprod_zero : (fun x : ℝ^[N] ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2)
        =ᵐ[volume.restrict (Omega : Set ℝ^[N])] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hprod_nonneg hVu_int).mp hVint_zero
    filter_upwards [hprod_zero, hu_pos_ae] with x hxz hup
    change V x * (W1p.value (u : H¹(Omega)) x) ^ 2 = 0 at hxz
    exact (mul_eq_zero.mp hxz).resolve_right hup.ne'

/-- Non-attainment $E(u) \ne m$ for every $u \in S_\rho(\Omega)$ with $V u^2 \in L^1(\Omega)$
whenever $\mathcal{L}^N(\mathbb{R}^N \setminus \Omega) > 0$ or $V$ does not vanish a.e. on
$\Omega$. -/
theorem IsAutonomousGroundStateAt.ne_schrodingerEnergy_of_mem_massSphere {N : ℕ}
    {Omega : Opens ℝ^[N]} {p ρ : ℝ} (hp : 0 < p) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    {m lam_inf c₁ : ℝ} (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    {u : H₀¹(Omega)} (hu : u ∈ massSphere Omega ρ)
    (hVu_int : Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2)
      (volume.restrict Omega))
    (hstrict : 0 < volume (Omega : Set ℝ^[N])ᶜ ∨ ¬(V =ᵐ[volume.restrict Omega] 0)) :
    schrodingerEnergy Omega p V u ≠ m :=
  (hw.lt_schrodingerEnergy_of_mem_massSphere hp hV hu hVu_int hstrict).ne'

/-- Strict absence of $S_\rho(\Omega)$-minimizers with $V u^2 \in L^1(\Omega)$ whenever
$\mathcal{L}^N(\mathbb{R}^N \setminus \Omega) > 0$ or $V$ does not vanish a.e. on $\Omega$. -/
theorem IsAutonomousGroundStateAt.not_exists_massSphere_minimizer {N : ℕ}
    {Omega : Opens ℝ^[N]} {p ρ : ℝ} (hp : 0 < p) {V : ℝ^[N] → ℝ}
    (hV : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    {m lam_inf c₁ : ℝ} (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hstrict : 0 < volume (Omega : Set ℝ^[N])ᶜ ∨ ¬(V =ᵐ[volume.restrict Omega] 0)) :
    ¬ ∃ u : H₀¹(Omega), u ∈ massSphere Omega ρ ∧
      Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) ∧
      schrodingerEnergy Omega p V u = m := by
  rintro ⟨u, hu_sph, hVu_int, hu_eq⟩
  exact hw.ne_schrodingerEnergy_of_mem_massSphere hp hV hu_sph hVu_int hstrict hu_eq

end MassSphereLowerBound

end TauCeti
