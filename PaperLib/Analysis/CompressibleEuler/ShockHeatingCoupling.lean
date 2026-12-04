module

public import PaperLib.Analysis.CompressibleEuler.RayleighHeating
public import PaperLib.Analysis.CompressibleEuler.ShockMach

/-!
# Shock–Rayleigh Heating Coupling, Stationary Merger, and Choking-Root Conjecture

Theory of coupling a one-dimensional polytropic Lax $1$-shock to a downstream steady Rayleigh
heating jump:

1. **Stationary normal-shock and Rayleigh-heating merger ($M_1 = M_{**}$)**:
   `isOneShock_zero_of_mach_eq_supersonicChokingMach` and `stationaryNormalShock_heating_merger`
   proving that at $M_\gamma(W_1) = M_{**}(\gamma, k)$ ($k(\gamma^2 - 1) < 1$), a stationary
   normal shock $s = 0$ followed by subsonic Rayleigh heating produces the exact same sonic
   downstream state as direct supersonic Rayleigh heating.
2. **Shock–Rayleigh coupling and choking demarcation residuals ($X$ and $Y$)**:
   `couplingBeta`, `couplingTau`, `shockHeatingResidual`, and `chokingResidual`, together with
   acoustic-limit and zero-heating evaluations (`shockHeatingResidual_self`,
   `chokingResidual_zero_heating`).
3. **Canonical choking-root bound conjecture (`ChokingRootBoundConjecture`)**:
   open analytic conjecture (Changsheng Yu, Chengliang Feng, Zhiqiang Zeng, and Tiegang Liu,
   *Commun. Nonlinear Sci. Numer. Simul.* **111** (2022), 106519, Conjecture 4.1) asserting that
   for $\gamma > 1$, $k > 0$, and $k(\gamma^2 - 1) < 1$, every root $M \ge M_*(\gamma, k)$ of
   $Y(\gamma, k, M) = 0$ satisfies $M \le M_{**}(\gamma, k)$.

## Main declarations

- `CompressibleEuler.isOneShock_zero_of_mach_eq_supersonicChokingMach`,
  `CompressibleEuler.stationaryNormalShock_heating_merger`
- `CompressibleEuler.couplingBeta`, `CompressibleEuler.couplingBeta_pos`,
  `CompressibleEuler.couplingTau`, `CompressibleEuler.couplingTau_pos`
- `CompressibleEuler.shockHeatingResidual`, `CompressibleEuler.shockHeatingResidual_self`,
  `CompressibleEuler.chokingResidual`, `CompressibleEuler.chokingResidual_zero_heating`
- `CompressibleEuler.ChokingRootBoundConjecture`,
  `CompressibleEuler.chokingRootBoundConjecture_def`,
  `CompressibleEuler.chokingRootBoundConjecture_iff`
-/

noncomputable section

namespace CompressibleEuler

/-! ### 1. Stationary Normal Shock and Rayleigh-Heating Merger ($M_1 = M_{**}$) -/

section StationaryMerger

/-- At $M_\gamma(s_1) = M_{**}(\gamma, k)$ with $u_1 > 0$, $k > 0$, and $k(\gamma^2 - 1) < 1$,
the stationary normal shock post-state $s_4$ satisfies `IsOneShock γ 0 s₁ s₄` with $0 < s_4.u$
and $M_\gamma(s_4) = M_*(\gamma, k)$. -/
public theorem isOneShock_zero_of_mach_eq_supersonicChokingMach {γ k : ℝ} {s₁ : PrimState}
    (hs₁ : IsPrimAdmissible γ s₁) (hu₁ : 0 < s₁.u) (hk : 0 < k) (hkγ : k * (γ ^ 2 - 1) < 1)
    (hM₁ : s₁.mach γ = supersonicChokingMach γ k) :
    let M₁ := s₁.mach γ
    let s₄ : PrimState :=
      ⟨s₁.rho * shockDensityRatio' γ M₁ 0, s₁.u * shockVelRatio γ M₁ 0,
        s₁.p * shockPressureRatio γ M₁ 0⟩
    IsOneShock γ 0 s₁ s₄ ∧ 0 < s₄.u ∧ s₄.mach γ = subsonicChokingMach γ k := by
  rcases (isPrimAdmissible_iff γ s₁).mp hs₁ with ⟨hγ, hρ₁, hp₁⟩
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hM₁_gt1 : 1 < s₁.mach γ := hM₁ ▸ one_lt_supersonicChokingMach hγ hk hkγ
  have hM₁_sq : 1 < s₁.mach γ ^ 2 := one_lt_pow₀ hM₁_gt1 two_ne_zero
  have hf1_pos : 0 < shockDensityRatio' γ (s₁.mach γ) 0 := by
    rw [shockDensityRatio_def', sub_zero]; positivity
  have hf2_pos : 0 < shockPressureRatio γ (s₁.mach γ) 0 := by
    rw [shockPressureRatio_def, sub_zero]
    exact div_pos (by nlinarith only [hγ, hM₁_sq]) hγp
  have hf4_pos : 0 < shockVelRatio γ (s₁.mach γ) 0 := by
    rw [shockVelRatio_def, shockRelVelRatio_def]; simp only [zero_div, zero_mul, add_zero, sub_zero]
    positivity
  have hρ₄ : 0 < s₁.rho * shockDensityRatio' γ (s₁.mach γ) 0 := mul_pos hρ₁ hf1_pos
  have hu₄ : 0 < s₁.u * shockVelRatio γ (s₁.mach γ) 0 := mul_pos hu₁ hf4_pos
  have hp₄ : 0 < s₁.p * shockPressureRatio γ (s₁.mach γ) 0 := mul_pos hp₁ hf2_pos
  have ha₁ := s₁.soundSpeed_pos hγ0 hρ₁ hp₁
  have ha₁_sq := s₁.soundSpeed_sq hγ0.le hρ₁ hp₁.le
  have hM₁_eq : s₁.mach γ = s₁.u / s₁.soundSpeed γ := by
    rw [PrimState.mach_def, abs_of_pos hu₁]
  have hu₁_eq : s₁.u = s₁.mach γ * s₁.soundSpeed γ := ((eq_div_iff ha₁.ne').mp hM₁_eq).symm
  have hp_eq : s₁.p = s₁.rho * s₁.soundSpeed γ ^ 2 / γ := by
    rw [ha₁_sq]; field_simp [hγ0.ne', hρ₁.ne']
  let s₄ : PrimState :=
    ⟨s₁.rho * shockDensityRatio' γ (s₁.mach γ) 0, s₁.u * shockVelRatio γ (s₁.mach γ) 0,
      s₁.p * shockPressureRatio γ (s₁.mach γ) 0⟩
  have hrh : IsJumpRH γ 0 s₁ s₄ := by
    rw [isJumpRH_iff_components]
    dsimp [s₄]
    rw [shockDensityRatio_def', shockVelRatio_def, shockRelVelRatio_def, shockPressureRatio_def]
    simp only [sub_zero, zero_div, zero_mul, add_zero]
    have hM₁_ne : s₁.mach γ ≠ 0 := (zero_lt_one.trans hM₁_gt1).ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_eq_zero]; field_simp [hγp.ne', hM₁_ne]
    · rw [sub_eq_zero, hu₁_eq, hp_eq]; field_simp [hγ0.ne', hγp.ne', hM₁_ne]; ring
    · rw [sub_eq_zero, hu₁_eq, hp_eq]; field_simp [hγ0.ne', hγ1.ne', hγp.ne', hM₁_ne]; ring
  have hM₄_eq : s₄.mach γ = subsonicChokingMach γ k := by
    have hM₄_sq : s₄.mach γ ^ 2 = subsonicChokingMach γ k ^ 2 := by
      rw [PrimState.mach_def, div_pow, sq_abs, s₄.soundSpeed_sq hγ0.le hρ₄ hp₄.le,
        subsonicChokingMach_sq_eq_prandtl hγ hk.le hkγ, ← hM₁]
      dsimp [s₄]
      rw [shockDensityRatio_def', shockVelRatio_def, shockRelVelRatio_def, shockPressureRatio_def]
      simp only [sub_zero, zero_div, zero_mul, add_zero]
      rw [hu₁_eq, hp_eq]
      field_simp [hγ0.ne', hγp.ne', hρ₁.ne', ha₁.ne', (zero_lt_one.trans hM₁_gt1).ne']
    exact (sq_eq_sq₀ (s₄.mach_nonneg γ) (subsonicChokingMach_pos hγ hk.le).le).mp hM₄_sq
  have hLaxL : (0 : ℝ) < s₁.u - s₁.soundSpeed γ := by
    rw [hu₁_eq]; nlinarith [hM₁_gt1, ha₁]
  have hLaxR : s₄.u - s₄.soundSpeed γ < 0 := by
    have hM₄_lt1 : s₄.mach γ < 1 := hM₄_eq ▸ subsonicChokingMach_lt_one hγ hk
    have ha₄ := s₄.soundSpeed_pos hγ0 hρ₄ hp₄
    rw [PrimState.mach_def, abs_of_pos hu₄, div_lt_one ha₄] at hM₄_lt1; linarith
  have hshock : IsOneShock γ 0 s₁ s₄ := by
    rw [isOneShock_iff, isPrimAdmissible_iff, isPrimAdmissible_iff]
    exact ⟨⟨hγ, hρ₁, hp₁⟩, ⟨hγ, hρ₄, hp₄⟩, hrh, hLaxR, hLaxL⟩
  exact ⟨hshock, hu₄, hM₄_eq⟩

/-- Stationary normal-shock and heating merger at $M_\gamma(s_1) = M_{**}(\gamma, k)$:
for $k > 0$, $k(\gamma^2 - 1) < 1$, and $\gamma$-admissible $s_1$ with $u_1 > 0$ and
$M_\gamma(s_1) = M_{**}(\gamma, k)$, any stationary normal shock $s_1 \xrightarrow{s=0} s_4$
followed by subsonic physical heating $s_4 \xrightarrow{H} s_{5,\mathrm{sub}}$ produces
$M_\gamma(s_4) = M_*(\gamma, k)$, $M_\gamma(s_{5,\mathrm{sub}}) = 1$, and the exact same downstream
state as direct supersonic physical heating $s_1 \xrightarrow{H} s_{5,\mathrm{sup}}$, with
$u_5 / u_1 = (\gamma + M_{**}^{-2})/(\gamma + 1)$ and
$p_5 / p_1 = M_{**}^2(\gamma + M_{**}^{-2})/(\gamma + 1)$. -/
public theorem stationaryNormalShock_heating_merger {γ k : ℝ} {s₁ s₄ s₅_sub s₅_sup : PrimState}
    (hk : 0 < k) (hkγ : k * (γ ^ 2 - 1) < 1) (hu₁ : 0 < s₁.u)
    (hM₁ : s₁.mach γ = supersonicChokingMach γ k)
    (hshock : IsOneShock γ 0 s₁ s₄)
    (hsub : IsPhysicalHeating γ k s₄ s₅_sub)
    (hsup : IsPhysicalHeating γ k s₁ s₅_sup) :
    s₄.mach γ = subsonicChokingMach γ k ∧ s₅_sub = s₅_sup ∧ s₅_sub.mach γ = 1 ∧
      s₅_sub.u / s₁.u = (γ + 1 / s₁.mach γ ^ 2) / (γ + 1) ∧
      s₅_sub.p / s₁.p = s₁.mach γ ^ 2 * (γ + 1 / s₁.mach γ ^ 2) / (γ + 1) := by
  have hs₁ := ((isOneShock_iff γ 0 s₁ s₄).mp hshock).1
  have hs₄ := ((isOneShock_iff γ 0 s₁ s₄).mp hshock).2.1
  rcases (isPrimAdmissible_iff γ s₁).mp hs₁ with ⟨hγ, hρ₁, hp₁⟩
  have hρ₄ : 0 < s₄.rho := ((isPrimAdmissible_iff γ s₄).mp hs₄).2.1
  have hγp : 0 < γ + 1 := by linarith
  have hu₄ : 0 < s₄.u := by
    have hmass := ((isJumpRH_iff_components γ 0 s₁ s₄).mp
      ((isOneShock_iff γ 0 s₁ s₄).mp hshock).2.2.1).1
    rw [zero_mul, sub_eq_zero] at hmass
    exact (mul_pos_iff_of_pos_left hρ₄).mp (hmass ▸ mul_pos hρ₁ hu₁)
  have hrat := isOneShock_mach_ratios hshock hu₁ hu₄
  dsimp only at hrat; rw [zero_div] at hrat
  have hM₁_gt1 : 1 < s₁.mach γ := hM₁ ▸ one_lt_supersonicChokingMach hγ hk hkγ
  have hM₁_ne : s₁.mach γ ≠ 0 := (zero_lt_one.trans hM₁_gt1).ne'
  have hrt_lt : Real.sqrt ((γ - 1) / (2 * γ)) < s₁.mach γ := by
    have hlt1 : Real.sqrt ((γ - 1) / (2 * γ)) < 1 :=
      Real.sqrt_lt' one_pos |>.mpr (by rw [one_pow, div_lt_one (by linarith)]; linarith)
    exact hlt1.trans hM₁_gt1
  have hM₄_eq : s₄.mach γ = subsonicChokingMach γ k := by
    have hsq : s₄.mach γ ^ 2 = subsonicChokingMach γ k ^ 2 := by
      rw [hrat.2.2.2.2.2.2, shockPostMach_zero hγ hrt_lt, Real.sq_sqrt (by
        have hM₁_sq : 1 < s₁.mach γ ^ 2 := one_lt_pow₀ hM₁_gt1 two_ne_zero
        have h1 : 0 < (γ - 1) * s₁.mach γ ^ 2 + 2 := by have := sub_pos.mpr hγ; positivity
        have h2 : 0 < 2 * γ * s₁.mach γ ^ 2 - γ + 1 := by nlinarith only [hγ, hM₁_sq]
        positivity), hM₁, ← subsonicChokingMach_sq_eq_prandtl hγ hk.le hkγ]
    exact (sq_eq_sq₀ (s₄.mach_nonneg γ) (subsonicChokingMach_pos hγ hk.le).le).mp hsq
  have hM₄_ne : s₄.mach γ ≠ 0 := hM₄_eq ▸ (subsonicChokingMach_pos hγ hk.le).ne'
  have hM₄_lt1 : s₄.mach γ < 1 := hM₄_eq ▸ subsonicChokingMach_lt_one hγ hk
  have hsub_eq := isPhysicalHeating_subsonic_eq hk.le hsub hM₄_lt1
  have hsup_eq := isPhysicalHeating_supersonic_eq hk.le hsup hM₁_gt1
  have hI_sub := heatingDiscriminant_eq_zero_of_eq_subsonicChokingMach hγ hk.le hM₄_eq
  have hI_sup := heatingDiscriminant_eq_zero_of_eq_supersonicChokingMach hγ hk.le hkγ hM₁
  have hM₅_sub : s₅_sub.mach γ = 1 := hsub_eq.2.2.2.2.2 hM₄_eq
  have hu_sup : s₅_sup.u / s₁.u = (γ + 1 / s₁.mach γ ^ 2) / (γ + 1) := by
    rw [hsup_eq.1, supersonicHeatVelRatio_def, hI_sup, add_zero]
  have hp_sup : s₅_sup.p / s₁.p = s₁.mach γ ^ 2 * (γ + 1 / s₁.mach γ ^ 2) / (γ + 1) := by
    rw [hsup_eq.2.1, supersonicHeatPressRatio_def, hI_sup, mul_zero, sub_zero]; ring
  have hM₄_sq : s₄.mach γ ^ 2 =
      ((γ - 1) * s₁.mach γ ^ 2 + 2) / (2 * γ * s₁.mach γ ^ 2 - γ + 1) := by
    rw [hM₄_eq, hM₁, subsonicChokingMach_sq_eq_prandtl hγ hk.le hkγ]
  have hM₁_sq : 1 < s₁.mach γ ^ 2 := one_lt_pow₀ hM₁_gt1 two_ne_zero
  have hden : 2 * γ * s₁.mach γ ^ 2 - γ + 1 ≠ 0 := by nlinarith only [hγ, hM₁_sq]
  have hnum : (γ - 1) * s₁.mach γ ^ 2 + 2 ≠ 0 := by
    have := sub_pos.mpr hγ; positivity
  have hu_sub : s₅_sub.u / s₁.u = (γ + 1 / s₁.mach γ ^ 2) / (γ + 1) := by
    rw [show s₅_sub.u / s₁.u = (s₅_sub.u / s₄.u) * (s₄.u / s₁.u) by field_simp [hu₁.ne', hu₄.ne'],
      hsub_eq.1, subsonicHeatVelRatio_def, hI_sub, sub_zero, hrat.2.2.2.2.1, shockVelRatio_def,
      shockRelVelRatio_def]
    simp only [sub_zero, zero_div, zero_mul, add_zero]
    rw [show γ + 1 / s₄.mach γ ^ 2 =
        ((γ + 1) * (γ * s₁.mach γ ^ 2 + 1)) / ((γ - 1) * s₁.mach γ ^ 2 + 2) by
      rw [hM₄_sq, one_div_div, add_div' _ _ _ hnum]; ring]
    field_simp [hγp.ne', hM₁_ne, hnum]
  have hp_sub : s₅_sub.p / s₁.p = s₁.mach γ ^ 2 * (γ + 1 / s₁.mach γ ^ 2) / (γ + 1) := by
    have hp₄ := ((isOneShock_iff γ 0 s₁ s₄).mp hshock).2.1
    have hp₄_ne : s₄.p ≠ 0 := ((isPrimAdmissible_iff γ s₄).mp hp₄).2.2.ne'
    have hpsi : subsonicHeatPressRatio γ k (s₄.mach γ) =
        (γ * s₁.mach γ ^ 2 + 1) / (2 * γ * s₁.mach γ ^ 2 - γ + 1) := by
      rw [subsonicHeatPressRatio_def, hI_sub, mul_zero, add_zero]
      have h1 : s₄.mach γ ^ 2 / (γ + 1) * (γ + 1 / s₄.mach γ ^ 2) =
          (γ * s₄.mach γ ^ 2 + 1) / (γ + 1) := by field_simp [hγp.ne', hM₄_ne]
      rw [h1, hM₄_sq, mul_div_assoc', div_add_one hden,
        show (γ * ((γ - 1) * s₁.mach γ ^ 2 + 2) + (2 * γ * s₁.mach γ ^ 2 - γ + 1)) =
          (γ + 1) * (γ * s₁.mach γ ^ 2 + 1) by ring,
        div_div, mul_comm (2 * γ * s₁.mach γ ^ 2 - γ + 1) (γ + 1), ← div_div,
        mul_div_cancel_left₀ _ hγp.ne']
    rw [show s₅_sub.p / s₁.p = (s₅_sub.p / s₄.p) * (s₄.p / s₁.p) by field_simp [hp₁.ne', hp₄_ne],
      hsub_eq.2.1, hpsi, hrat.2.2.1, shockPressureRatio_def]
    simp only [sub_zero]
    rw [div_mul_div_cancel₀ hden]
    field_simp [hγp.ne', hM₁_ne]
  have hs₅_eq : s₅_sub = s₅_sup := by
    have hmass_sub := ((isHeatingBalance_iff γ k s₄ s₅_sub).mp
      ((isPhysicalHeating_iff γ k s₄ s₅_sub).mp hsub).2.2.1).2.2.1
    have hmass_shock := ((isJumpRH_iff_components γ 0 s₁ s₄).mp
      ((isOneShock_iff γ 0 s₁ s₄).mp hshock).2.2.1).1
    have hmass_sup := ((isHeatingBalance_iff γ k s₁ s₅_sup).mp
      ((isPhysicalHeating_iff γ k s₁ s₅_sup).mp hsup).2.2.1).2.2.1
    have hu₅_eq : s₅_sub.u = s₅_sup.u := mul_right_cancel₀ (inv_ne_zero hu₁.ne')
      (by simpa [div_eq_mul_inv] using hu_sub.trans hu_sup.symm)
    have hp₅_eq : s₅_sub.p = s₅_sup.p := mul_right_cancel₀ (inv_ne_zero hp₁.ne')
      (by simpa [div_eq_mul_inv] using hp_sub.trans hp_sup.symm)
    have hρ₅_eq : s₅_sub.rho = s₅_sup.rho := by
      have h1 : s₅_sub.rho * s₅_sub.u = s₁.rho * s₁.u := by linarith
      have hu₅_ne : s₅_sup.u ≠ 0 := ((isHeatingBalance_iff γ k s₁ s₅_sup).mp
        ((isPhysicalHeating_iff γ k s₁ s₅_sup).mp hsup).2.2.1).2.1
      rw [hu₅_eq] at h1
      exact mul_right_cancel₀ hu₅_ne (h1.trans hmass_sup)
    exact PrimState.ext hρ₅_eq hu₅_eq hp₅_eq
  exact ⟨hM₄_eq, hs₅_eq, hM₅_sub, hu_sub, hp_sub⟩

end StationaryMerger

/-! ### 2. Shock–Rayleigh Coupling Residuals and Choking-Root Conjecture -/

section CouplingResidualsAndConjecture

/-- Gas-dynamics Rankine–Hugoniot coupling constant $\beta(\gamma) = 2 / (\gamma - 1)$. -/
@[expose] public def couplingBeta (γ : ℝ) : ℝ := 2 / (γ - 1)

public theorem couplingBeta_def (γ : ℝ) : couplingBeta γ = 2 / (γ - 1) := rfl

/-- Positivity of `couplingBeta γ` for $\gamma > 1$. -/
public theorem couplingBeta_pos {γ : ℝ} (hγ : 1 < γ) : 0 < couplingBeta γ := by
  rw [couplingBeta_def]; exact div_pos two_pos (sub_pos.mpr hγ)

/-- Gas-dynamics Rankine–Hugoniot coupling constant $\tau(\gamma) = (\gamma + 1) / (\gamma - 1)$. -/
@[expose] public def couplingTau (γ : ℝ) : ℝ := (γ + 1) / (γ - 1)

public theorem couplingTau_def (γ : ℝ) : couplingTau γ = (γ + 1) / (γ - 1) := rfl

/-- Positivity of `couplingTau γ` for $\gamma > 1$. -/
public theorem couplingTau_pos {γ : ℝ} (hγ : 1 < γ) : 0 < couplingTau γ := by
  rw [couplingTau_def]; exact div_pos (by linarith) (sub_pos.mpr hγ)

/-- Dimensionless velocity-jump residual $X(\gamma, k, M_1, M_4)$ coupling an upstream Lax
$1$-shock $W_1 \to W_4$ with subsonic Rayleigh heating $W_4 \to W_5$ and a downstream Lax
$3$-shock returning to $W_1$. -/
@[expose] public def shockHeatingResidual (γ k M₁ M₄ : ℝ) : ℝ :=
  M₁ * (shockVelRatio γ M₁ (shockMachInv γ M₁ M₄) * subsonicHeatVelRatio γ k M₄ - 1) -
    Real.sqrt (couplingBeta γ / γ) *
      ((shockPressureRatio γ M₁ (shockMachInv γ M₁ M₄) * subsonicHeatPressRatio γ k M₄ - 1) /
        Real.sqrt
          (1 + couplingTau γ *
            (shockPressureRatio γ M₁ (shockMachInv γ M₁ M₄) * subsonicHeatPressRatio γ k M₄)))

public theorem shockHeatingResidual_def (γ k M₁ M₄ : ℝ) :
    shockHeatingResidual γ k M₁ M₄ =
      M₁ * (shockVelRatio γ M₁ (shockMachInv γ M₁ M₄) * subsonicHeatVelRatio γ k M₄ - 1) -
        Real.sqrt (couplingBeta γ / γ) *
          ((shockPressureRatio γ M₁ (shockMachInv γ M₁ M₄) *
              subsonicHeatPressRatio γ k M₄ - 1) /
            Real.sqrt
              (1 + couplingTau γ *
                (shockPressureRatio γ M₁ (shockMachInv γ M₁ M₄) *
                  subsonicHeatPressRatio γ k M₄))) := rfl

/-- Evaluation of `shockHeatingResidual` in the acoustic limit $M_4 = M_1$
($M_{SL} = M_1 - 1$). -/
@[simp, grind =]
public theorem shockHeatingResidual_self {γ : ℝ} (hγ : 1 < γ) (k : ℝ) {M₁ : ℝ} (hM₁ : 0 < M₁) :
    shockHeatingResidual γ k M₁ M₁ =
      M₁ * (subsonicHeatVelRatio γ k M₁ - 1) -
        Real.sqrt (couplingBeta γ / γ) *
          ((subsonicHeatPressRatio γ k M₁ - 1) /
            Real.sqrt (1 + couplingTau γ * subsonicHeatPressRatio γ k M₁)) := by
  have hγp : γ + 1 ≠ 0 := by linarith
  rw [shockHeatingResidual_def, shockMachInv_self hγ hM₁, shockVelRatio_sub_one hγp,
    shockPressureRatio_sub_one hγp, one_mul, one_mul]

/-- Thermal-choking demarcation curve $Y(\gamma, k, M_1) = X(\gamma, k, M_1, M_*(\gamma, k))$. -/
@[expose] public def chokingResidual (γ k M₁ : ℝ) : ℝ :=
  shockHeatingResidual γ k M₁ (subsonicChokingMach γ k)

public theorem chokingResidual_def (γ k M₁ : ℝ) :
    chokingResidual γ k M₁ = shockHeatingResidual γ k M₁ (subsonicChokingMach γ k) := rfl

/-- Vanishing of `chokingResidual` at zero heating and sonic incoming flow ($k = 0$, $M_1 = 1$). -/
@[simp, grind =]
public theorem chokingResidual_zero_heating {γ : ℝ} (hγ : 1 < γ) : chokingResidual γ 0 1 = 0 := by
  have hγp : γ + 1 ≠ 0 := by linarith
  rw [chokingResidual_def, subsonicChokingMach_zero,
    shockHeatingResidual_self hγ 0 zero_lt_one, subsonicHeatVelRatio_def,
    subsonicHeatPressRatio_def, heatingDiscriminant_zero_heating]
  have hphi : (γ + 1 / (1 : ℝ) ^ 2 - |1 / (1 : ℝ) ^ 2 - 1|) / (γ + 1) = 1 := by
    norm_num [div_self hγp]
  have hpsi : (1 : ℝ) ^ 2 / (γ + 1) * (γ + 1 / (1 : ℝ) ^ 2 + γ * |1 / (1 : ℝ) ^ 2 - 1|) = 1 := by
    norm_num [inv_mul_cancel₀ hγp]
  rw [hphi, hpsi]; simp

/-- Open conjecture on the choking demarcation root (Changsheng Yu, Chengliang Feng, Zhiqiang Zeng,
and Tiegang Liu, *Commun. Nonlinear Sci. Numer. Simul.* **111** (2022), 106519):
for every adiabatic index $\gamma > 1$ and heating parameter $k > 0$ with $k(\gamma^2 - 1) < 1$,
every root $M \ge M_*(\gamma, k)$ of $Y(\gamma, k, M) = 0$ satisfies $M \le M_{**}(\gamma, k)$. -/
@[expose] public def ChokingRootBoundConjecture : Prop :=
  ∀ γ k M : ℝ, 1 < γ → 0 < k → k * (γ ^ 2 - 1) < 1 →
    subsonicChokingMach γ k ≤ M → chokingResidual γ k M = 0 → M ≤ supersonicChokingMach γ k

public theorem chokingRootBoundConjecture_def :
    ChokingRootBoundConjecture =
      (∀ γ k M : ℝ, 1 < γ → 0 < k → k * (γ ^ 2 - 1) < 1 →
        subsonicChokingMach γ k ≤ M → chokingResidual γ k M = 0 →
        M ≤ supersonicChokingMach γ k) := rfl

public theorem chokingRootBoundConjecture_iff :
    ChokingRootBoundConjecture ↔
      ∀ γ k M : ℝ, 1 < γ → 0 < k → k * (γ ^ 2 - 1) < 1 →
        subsonicChokingMach γ k ≤ M → chokingResidual γ k M = 0 →
        M ≤ supersonicChokingMach γ k := Iff.rfl

end CouplingResidualsAndConjecture

end CompressibleEuler

end
