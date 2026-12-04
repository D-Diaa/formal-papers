module

public import PaperLib.Analysis.CompressibleEuler.EntropyPair

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Compressible Euler Riemann Waves, Hyperbolicity, Shocks, and Rarefactions

Theory of the 1D non-isentropic ideal-gas compressible Euler equations ($\gamma > 1$)
on `eulerAdmissibleSet 1`: conservative/primitive conversions, sound speed, Mach number, strict
hyperbolicity of the $3 \times 3$ flux Jacobian, Rankine–Hugoniot jump relations, Lax 1- and
3-shock curves with converse uniqueness, Prandtl's normal-shock Mach relation, 1- and
3-rarefaction waves, Riemann invariants, contact discontinuities, and $\gamma = 7/5$ air witnesses.

## Main declarations

- States, sound speed, Mach: `CompressibleEuler.eulerSoundSpeed`, `CompressibleEuler.eulerMach1D`,
  `CompressibleEuler.primToCons1D`, `CompressibleEuler.consToPrim1D`,
  `CompressibleEuler.primToCons1D_mem_eulerAdmissibleSet_iff`,
  `CompressibleEuler.consToPrim1D_primToCons1D`, `CompressibleEuler.primToCons1D_consToPrim1D`,
  `CompressibleEuler.eulerFlux_primToCons1D`, `CompressibleEuler.eulerSoundSpeed_pos`,
  `CompressibleEuler.eulerMach1D_sq_eq`, `CompressibleEuler.eulerSoundSpeed_primToCons1D`,
  `CompressibleEuler.eulerMach1D_primToCons1D`
- Hyperbolicity: `CompressibleEuler.eulerCharSpeeds1D`, `CompressibleEuler.eulerJacobian1D`,
  `CompressibleEuler.hasFDerivAt_eulerFlux1D_matrix`,
  `CompressibleEuler.eulerCharSpeeds1D_strictMono`, `CompressibleEuler.eulerRightEigenvectors1D`,
  `CompressibleEuler.eulerJacobian1D_mulVec_eulerRightEigenvectors1D`,
  `CompressibleEuler.linearIndependent_eulerRightEigenvectors1D`
- Shocks & Prandtl: `CompressibleEuler.IsEulerRankineHugoniot1D`,
  `CompressibleEuler.IsLaxOneShock1D`, `CompressibleEuler.IsLaxThreeShock1D`,
  `CompressibleEuler.shockDensityRatio`, `CompressibleEuler.shockOneVelocity`,
  `CompressibleEuler.shockThreeVelocity`, `CompressibleEuler.shockOneState`,
  `CompressibleEuler.shockThreeState`, `CompressibleEuler.shockOneSpeed`,
  `CompressibleEuler.shockThreeSpeed`, `CompressibleEuler.shockOneState_mem_eulerAdmissibleSet`,
  `CompressibleEuler.shockThreeState_mem_eulerAdmissibleSet`,
  `CompressibleEuler.isEulerRankineHugoniot1D_shockOneState`,
  `CompressibleEuler.isLaxOneShock1D_shockOneState`,
  `CompressibleEuler.isEulerRankineHugoniot1D_shockThreeState`,
  `CompressibleEuler.isLaxThreeShock1D_shockThreeState`,
  `CompressibleEuler.eq_shockOneState_of_isLaxOneShock1D`,
  `CompressibleEuler.eq_shockThreeState_of_isLaxThreeShock1D`,
  `CompressibleEuler.prandtlMachSq`, `CompressibleEuler.isEulerRankineHugoniot1D_zero_mach_sq`
- Rarefactions & contacts: `CompressibleEuler.rarefactionDensity`,
  `CompressibleEuler.rarefactionOneVelocity`, `CompressibleEuler.rarefactionThreeVelocity`,
  `CompressibleEuler.rarefactionOneState`, `CompressibleEuler.rarefactionThreeState`,
  `CompressibleEuler.riemannInvariantOne`, `CompressibleEuler.riemannInvariantThree`,
  `CompressibleEuler.rarefactionOneState_mem_eulerAdmissibleSet`,
  `CompressibleEuler.rarefactionThreeState_mem_eulerAdmissibleSet`,
  `CompressibleEuler.idealGasSpecificEntropy_rarefactionOneState`,
  `CompressibleEuler.idealGasSpecificEntropy_rarefactionThreeState`,
  `CompressibleEuler.riemannInvariantOne_rarefactionOneState`,
  `CompressibleEuler.riemannInvariantThree_rarefactionThreeState`,
  `CompressibleEuler.strictAntiOn_charSpeedOne_rarefactionOneState`,
  `CompressibleEuler.strictMonoOn_charSpeedThree_rarefactionThreeState`,
  `CompressibleEuler.strictAntiOn_eulerMach1D_rarefactionOneState`,
  `CompressibleEuler.IsEulerContact1D`,
  `CompressibleEuler.IsEulerContact1D.isEulerRankineHugoniot1D`
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### 1. Conservative/Primitive States, Sound Speed, and Mach Number -/

section StatesSoundSpeedMach

private lemma norm_sq_fin_one (m : EuclideanSpace ℝ (Fin 1)) : ‖m‖ ^ 2 = (m 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma fin_one_euclid_ext {m₁ m₂ : EuclideanSpace ℝ (Fin 1)} (h : m₁ 0 = m₂ 0) :
    m₁ = m₂ := by ext i; fin_cases i; exact h

/-- Local acoustic sound speed $a(\mathbf{U}) = \sqrt{\gamma p(\mathbf{U}) / \rho}$. -/
def eulerSoundSpeed {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  Real.sqrt (γ * eulerPressureOfCons γ U / U.1)

/-- Local signed Mach number $M(\mathbf{U}) = u(\mathbf{U}) / a(\mathbf{U})$ in 1D. -/
def eulerMach1D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  velocityOfCons U 0 / eulerSoundSpeed γ U

/-- Map from 1D primitive variables $(\rho, u, p)$ to conservative Euler variables. -/
def primToCons1D (γ ρ u p : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (ρ, WithLp.toLp 2 (fun _ : Fin 1 ↦ ρ * u), p / (γ - 1) + ρ * u ^ 2 / 2)

/-- Map from 1D conservative variables $\mathbf{U}$ to primitive variables $(\rho, u, p)$. -/
def consToPrim1D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ × ℝ × ℝ :=
  (U.1, velocityOfCons U 0, eulerPressureOfCons γ U)

section
variable {d : ℕ} (γ ρ u p : ℝ) (Ud : ℝ × EuclideanSpace ℝ (Fin d) × ℝ)
  (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
theorem eulerSoundSpeed_def :
    eulerSoundSpeed γ Ud = Real.sqrt (γ * eulerPressureOfCons γ Ud / Ud.1) := rfl
/-- The local sound speed is always nonnegative. -/
theorem eulerSoundSpeed_nonneg : 0 ≤ eulerSoundSpeed γ Ud := Real.sqrt_nonneg _
/-- Bridge from `eulerSoundSpeed` to `polytropicSoundSpeedSq`. -/
theorem eulerSoundSpeed_eq_sqrt_polytropicSoundSpeedSq :
    eulerSoundSpeed γ Ud =
      Real.sqrt (polytropicSoundSpeedSq γ Ud.1 (eulerPressureOfCons γ Ud)) := by
  rw [eulerSoundSpeed_def, polytropicSoundSpeedSq_def]
theorem eulerMach1D_def : eulerMach1D γ U = velocityOfCons U 0 / eulerSoundSpeed γ U := rfl
theorem primToCons1D_def : primToCons1D γ ρ u p =
    (ρ, WithLp.toLp 2 (fun _ : Fin 1 ↦ ρ * u), p / (γ - 1) + ρ * u ^ 2 / 2) := rfl
@[simp, grind =] theorem primToCons1D_fst : (primToCons1D γ ρ u p).1 = ρ := rfl
@[simp, grind =] theorem primToCons1D_momentum_apply (i : Fin 1) :
    (primToCons1D γ ρ u p).2.1 i = ρ * u := rfl
@[simp, grind =] theorem primToCons1D_energy :
    (primToCons1D γ ρ u p).2.2 = p / (γ - 1) + ρ * u ^ 2 / 2 := rfl
theorem consToPrim1D_def :
    consToPrim1D γ U = (U.1, velocityOfCons U 0, eulerPressureOfCons γ U) := rfl
@[simp, grind =] theorem consToPrim1D_fst : (consToPrim1D γ U).1 = U.1 := rfl
@[simp, grind =] theorem consToPrim1D_snd_fst : (consToPrim1D γ U).2.1 = velocityOfCons U 0 := rfl
@[simp, grind =] theorem consToPrim1D_snd_snd :
    (consToPrim1D γ U).2.2 = eulerPressureOfCons γ U := rfl
end

/-- Strict positivity of `eulerSoundSpeed` on `eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem eulerSoundSpeed_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    0 < eulerSoundSpeed γ U := by
  rw [eulerSoundSpeed_def]
  exact Real.sqrt_pos.mpr
    (div_pos (mul_pos (lt_trans zero_lt_one hγ) (eulerPressureOfCons_pos hγ hU)) hU.1)

/-- Squared acoustic sound speed $a(\mathbf{U})^2 = \gamma p(\mathbf{U}) / \rho$ on
`eulerAdmissibleSet d` for $\gamma > 1$. -/
theorem eulerSoundSpeed_sq {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    eulerSoundSpeed γ U ^ 2 = γ * eulerPressureOfCons γ U / U.1 := by
  rw [eulerSoundSpeed_def]
  exact Real.sq_sqrt
    (div_pos (mul_pos (lt_trans zero_lt_one hγ) (eulerPressureOfCons_pos hγ hU)) hU.1).le

/-- Specific total enthalpy identity $(E + p(\mathbf{U})) / \rho =
a(\mathbf{U})^2 / (\gamma - 1) + \frac{1}{2} \|\mathbf{u}(\mathbf{U})\|^2$. -/
theorem totalEnthalpy_eq_soundSpeed_sq {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    (U.2.2 + eulerPressureOfCons γ U) / U.1 =
      eulerSoundSpeed γ U ^ 2 / (γ - 1) + ‖velocityOfCons U‖ ^ 2 / 2 := by
  have hρ := hU.1.ne'; have hγ1 := (sub_pos.mpr hγ).ne'
  rw [eulerSoundSpeed_sq hγ hU, totalEnergy_eq_internal_add_kinetic U,
    eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ]
  field_simp [hρ, hγ1]; ring

/-- Squared 1D Mach number $M(\mathbf{U})^2 = \rho u(\mathbf{U})^2 / (\gamma p(\mathbf{U}))$. -/
theorem eulerMach1D_sq_eq {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hU : U ∈ eulerAdmissibleSet 1) :
    eulerMach1D γ U ^ 2 = U.1 * velocityOfCons U 0 ^ 2 / (γ * eulerPressureOfCons γ U) := by
  have hρ := hU.1.ne'; have hγ0 := (lt_trans zero_lt_one hγ).ne'
  have hp := (eulerPressureOfCons_pos hγ hU).ne'
  rw [eulerMach1D_def, div_pow, eulerSoundSpeed_sq hγ hU]; field_simp [hρ, hγ0, hp]

/-- Velocity component of `primToCons1D γ ρ u p` equals $u$ when $\rho \ne 0$. -/
theorem velocityOfCons_primToCons1D {γ ρ u p : ℝ} (hρ : ρ ≠ 0) :
    velocityOfCons (primToCons1D γ ρ u p) 0 = u := by
  rw [velocityOfCons_apply, primToCons1D_fst, primToCons1D_momentum_apply,
    mul_div_cancel_left₀ u hρ]

/-- Kinetic energy density of `primToCons1D γ ρ u p` equals $\frac{1}{2}\rho u^2$. -/
theorem kineticEnergyOfCons_primToCons1D {γ ρ u p : ℝ} (hρ : ρ ≠ 0) :
    kineticEnergyOfCons (primToCons1D γ ρ u p) = ρ * u ^ 2 / 2 := by
  rw [kineticEnergyOfCons_def, norm_sq_fin_one, primToCons1D_fst, primToCons1D_momentum_apply]
  field_simp [hρ]

/-- Pressure of `primToCons1D γ ρ u p` recovers $p$ when $\gamma \ne 1$ and $\rho \ne 0$. -/
theorem eulerPressureOfCons_primToCons1D {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerPressureOfCons γ (primToCons1D γ ρ u p) = p := by
  have hγ1 := sub_ne_zero.mpr hγ
  rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons, internalEnergyOfCons_def,
    kineticEnergyOfCons_primToCons1D hρ, primToCons1D_energy]
  field_simp [hγ1]; ring

/-- A primitive state $(\rho, u, p)$ lies in `eulerAdmissibleSet 1` (for $\gamma > 1$) iff
$\rho > 0$ and $p > 0$. -/
theorem primToCons1D_mem_eulerAdmissibleSet_iff {γ ρ u p : ℝ} (hγ : 1 < γ) :
    primToCons1D γ ρ u p ∈ eulerAdmissibleSet 1 ↔ 0 < ρ ∧ 0 < p := by
  rw [mem_eulerAdmissibleSet_iff, primToCons1D_fst]; have hγ1 := sub_pos.mpr hγ
  constructor
  · rintro ⟨hρ, hint⟩
    have hke : ‖(primToCons1D γ ρ u p).2.1‖ ^ 2 / (2 * ρ) = ρ * u ^ 2 / 2 := by
      simpa [kineticEnergyOfCons_def] using kineticEnergyOfCons_primToCons1D hρ.ne'
    rw [primToCons1D_energy, hke] at hint
    exact ⟨hρ, (div_pos_iff_of_pos_right hγ1).mp (by linarith)⟩
  · rintro ⟨hρ, hp⟩
    have hke : ‖(primToCons1D γ ρ u p).2.1‖ ^ 2 / (2 * ρ) = ρ * u ^ 2 / 2 := by
      simpa [kineticEnergyOfCons_def] using kineticEnergyOfCons_primToCons1D hρ.ne'
    rw [primToCons1D_energy, hke]; exact ⟨hρ, by have := div_pos hp hγ1; linarith⟩

/-- Right-inverse identity `consToPrim1D γ (primToCons1D γ ρ u p) = (ρ, u, p)`. -/
theorem consToPrim1D_primToCons1D {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    consToPrim1D γ (primToCons1D γ ρ u p) = (ρ, u, p) := by
  rw [consToPrim1D_def, primToCons1D_fst, velocityOfCons_primToCons1D hρ,
    eulerPressureOfCons_primToCons1D hγ hρ]

/-- Left-inverse identity `primToCons1D` after `consToPrim1D` for $\gamma \ne 1$, $\rho \ne 0$. -/
theorem primToCons1D_consToPrim1D {γ : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : γ ≠ 1) (hρ : U.1 ≠ 0) :
    primToCons1D γ (consToPrim1D γ U).1 (consToPrim1D γ U).2.1 (consToPrim1D γ U).2.2 = U := by
  have hγ1 := sub_ne_zero.mpr hγ; rcases U with ⟨ρ, m, E⟩
  simp only [consToPrim1D_fst, consToPrim1D_snd_fst, consToPrim1D_snd_snd]
  refine Prod.ext rfl (Prod.ext (fin_one_euclid_ext ?_) ?_)
  · rw [primToCons1D_momentum_apply, velocityOfCons_apply]; exact mul_div_cancel₀ (m 0) hρ
  · rw [primToCons1D_energy, eulerPressureOfCons_def, velocityOfCons_apply, norm_sq_fin_one]
    field_simp [hγ1, hρ]; ring

/-- Primitive-variable formula for the 1D inviscid Euler flux `eulerFlux γ 0`. -/
theorem eulerFlux_primToCons1D {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFlux γ 0 (primToCons1D γ ρ u p) =
      (ρ * u, WithLp.toLp 2 (fun _ : Fin 1 ↦ ρ * u ^ 2 + p),
        (p / (γ - 1) + ρ * u ^ 2 / 2 + p) * u) := by
  have hp := eulerPressureOfCons_primToCons1D (u := u) (p := p) hγ hρ
  refine Prod.ext (by rw [eulerFlux_fst, primToCons1D_momentum_apply])
    (Prod.ext (fin_one_euclid_ext ?_) ?_)
  · rw [eulerFlux_momentum, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, primToCons1D_fst, primToCons1D_momentum_apply, hp,
      show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1 by simp, mul_one]
    change (ρ * u / ρ) * (ρ * u) + p = ρ * u ^ 2 + p; field_simp [hρ]
  · rw [eulerFlux_energy, primToCons1D_fst, primToCons1D_momentum_apply, primToCons1D_energy, hp,
      mul_div_cancel_left₀ u hρ]

/-- Sound speed on `primToCons1D γ ρ u p` equals $\sqrt{\gamma p / \rho}$. -/
theorem eulerSoundSpeed_primToCons1D {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerSoundSpeed γ (primToCons1D γ ρ u p) = Real.sqrt (γ * p / ρ) := by
  rw [eulerSoundSpeed_def, primToCons1D_fst, eulerPressureOfCons_primToCons1D hγ hρ]

/-- Mach number on `primToCons1D γ ρ u p` equals $u / \sqrt{\gamma p / \rho}$. -/
theorem eulerMach1D_primToCons1D {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerMach1D γ (primToCons1D γ ρ u p) = u / Real.sqrt (γ * p / ρ) := by
  rw [eulerMach1D_def, velocityOfCons_primToCons1D hρ, eulerSoundSpeed_primToCons1D hγ hρ]

end StatesSoundSpeedMach

/-! ### 2. 1D Flux Jacobian and Strict Hyperbolicity -/

section Hyperbolicity1D

/-- Characteristic wave speeds $(u - a, u, u + a)$ of the 1D compressible Euler system. -/
def eulerCharSpeeds1D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Fin 3 → ℝ :=
  let u := velocityOfCons U 0; let a := eulerSoundSpeed γ U; ![u - a, u, u + a]

/-- Exact $3 \times 3$ conservative flux Jacobian $\partial \mathbf{F}_0 / \partial \mathbf{U}$ in
`consToFin` coordinates $(\rho, m_0, E)$. -/
def eulerJacobian1D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := velocityOfCons U 0; let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
  Matrix.of ![![0, 1, 0], ![((γ - 3) / 2) * u ^ 2, (3 - γ) * u, γ - 1],
    ![u * ((γ - 1) * (u ^ 2 / 2) - H), H - (γ - 1) * u ^ 2, γ * u]]

/-- Explicit right eigenvectors $r_0, r_1, r_2 \in \mathbb{R}^3$ of `eulerJacobian1D γ U`. -/
def eulerRightEigenvectors1D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Fin 3 → Fin 3 → ℝ :=
  let u := velocityOfCons U 0; let a := eulerSoundSpeed γ U
  let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
  ![![1, u - a, H - u * a], ![1, u, u ^ 2 / 2], ![1, u + a, H + u * a]]

section
variable (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
theorem eulerCharSpeeds1D_def : eulerCharSpeeds1D γ U =
    ![velocityOfCons U 0 - eulerSoundSpeed γ U, velocityOfCons U 0,
      velocityOfCons U 0 + eulerSoundSpeed γ U] := rfl
@[simp, grind =] theorem eulerCharSpeeds1D_zero :
    eulerCharSpeeds1D γ U 0 = velocityOfCons U 0 - eulerSoundSpeed γ U := rfl
@[simp, grind =] theorem eulerCharSpeeds1D_one :
    eulerCharSpeeds1D γ U 1 = velocityOfCons U 0 := rfl
@[simp, grind =] theorem eulerCharSpeeds1D_two :
    eulerCharSpeeds1D γ U 2 = velocityOfCons U 0 + eulerSoundSpeed γ U := rfl
theorem eulerJacobian1D_def : eulerJacobian1D γ U =
    let u := velocityOfCons U 0; let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
    Matrix.of ![![0, 1, 0], ![((γ - 3) / 2) * u ^ 2, (3 - γ) * u, γ - 1],
      ![u * ((γ - 1) * (u ^ 2 / 2) - H), H - (γ - 1) * u ^ 2, γ * u]] := rfl
theorem eulerRightEigenvectors1D_def : eulerRightEigenvectors1D γ U =
    let u := velocityOfCons U 0; let a := eulerSoundSpeed γ U
    let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
    ![![1, u - a, H - u * a], ![1, u, u ^ 2 / 2], ![1, u + a, H + u * a]] := rfl
end

/-- Strict hyperbolicity in 1D: $\lambda_1 < \lambda_2 < \lambda_3$ for $\gamma > 1$ on
`eulerAdmissibleSet 1`. -/
theorem eulerCharSpeeds1D_strictMono {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hU : U ∈ eulerAdmissibleSet 1) :
    StrictMono (eulerCharSpeeds1D γ U) := by
  have ha := eulerSoundSpeed_pos hγ hU; rw [Fin.strictMono_iff_lt_succ]
  intro i; fin_cases i
  · change eulerCharSpeeds1D γ U 0 < eulerCharSpeeds1D γ U 1
    rw [eulerCharSpeeds1D_zero, eulerCharSpeeds1D_one]; linarith
  · change eulerCharSpeeds1D γ U 1 < eulerCharSpeeds1D γ U 2
    rw [eulerCharSpeeds1D_one, eulerCharSpeeds1D_two]; linarith

private lemma eulerJacobian1D_mulVec_eq (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
    (r0 r1 r2 : ℝ) :
    let u := velocityOfCons U 0; let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
    eulerJacobian1D γ U *ᵥ ![r0, r1, r2] =
      ![r1, ((γ - 3) / 2) * u ^ 2 * r0 + (3 - γ) * u * r1 + (γ - 1) * r2,
        u * ((γ - 1) * (u ^ 2 / 2) - H) * r0 + (H - (γ - 1) * u ^ 2) * r1 + γ * u * r2] := by
  ext i; fin_cases i
  · change (eulerJacobian1D γ U *ᵥ ![r0, r1, r2]) 0 = r1
    simp [eulerJacobian1D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (eulerJacobian1D γ U *ᵥ ![r0, r1, r2]) 1 = _
    simp [eulerJacobian1D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (eulerJacobian1D γ U *ᵥ ![r0, r1, r2]) 2 = _
    simp [eulerJacobian1D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- In `consToFin` coordinates, `eulerJacobian1D γ U` is the exact Fréchet derivative of
`v ↦ consToFin (eulerFlux γ 0 (finToCons v))` at `consToFin U` when $\rho \ne 0$. -/
theorem hasFDerivAt_eulerFlux1D_matrix (γ : ℝ) {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hρ : U.1 ≠ 0) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ consToFin (eulerFlux γ 0 (finToCons v)))
      (Matrix.toLin' (eulerJacobian1D γ U)).toContinuousLinearMap (consToFin U) := by
  rcases hasFDerivAt_eulerFlux γ (0 : Fin 1) hρ with ⟨DF, hDF, hDF_apply⟩
  let toFinCLM := (consToFin (d := 1)).toContinuousLinearMap
  let fromFinCLM := (finToCons (d := 1)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun v : Fin 3 → ℝ ↦ consToFin (eulerFlux γ 0 (finToCons v)))
      (toFinCLM.comp (DF.comp fromFinCLM)) (consToFin U) := by
    have h1 : HasFDerivAt (fun W ↦ toFinCLM W) toFinCLM
        (eulerFlux γ 0 (finToCons (consToFin U))) := toFinCLM.hasFDerivAt
    have h2 : HasFDerivAt (eulerFlux γ 0) DF (finToCons (consToFin U)) := by
      rwa [finToCons_consToFin]
    exact h1.comp (consToFin U) (h2.comp (consToFin U) fromFinCLM.hasFDerivAt)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rcases hDF_apply (finToCons v) with ⟨h0, h1, h2⟩
  have hnorm_u := norm_sq_fin_one (velocityOfCons U)
  have hs0 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  have hv_vec : v = ![v 0, v 1, v 2] := by ext j; fin_cases j <;> rfl
  change consToFin (DF (finToCons v)) = eulerJacobian1D γ U *ᵥ v
  conv_rhs => rw [hv_vec, eulerJacobian1D_mulVec_eq]
  have hm : v (0 : Fin 1).castSucc.succ = v 1 := rfl
  have he : v (Fin.last (1 + 1)) = v 2 := rfl
  ext i; fin_cases i
  · change consToFin (DF (finToCons v)) 0 = v 1
    rw [consToFin_zero_idx, h0, finToCons_momentum_apply]; rfl
  · change consToFin (DF (finToCons v)) (0 : Fin 1).castSucc.succ =
      ((γ - 3) / 2) * velocityOfCons U 0 ^ 2 * v 0 + (3 - γ) * velocityOfCons U 0 * v 1 +
        (γ - 1) * v 2
    rw [consToFin_momentum_idx, h1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, mul_one, consInner_def,
      finToCons_fst, finToCons_momentum_apply, finToCons_energy, hnorm_u, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, velocityOfCons_apply, PiLp.neg_apply,
      hm, he]; field_simp [hρ]; ring
  · change consToFin (DF (finToCons v)) (Fin.last 2) =
      velocityOfCons U 0 * ((γ - 1) * (velocityOfCons U 0 ^ 2 / 2) -
        (U.2.2 + eulerPressureOfCons γ U) / U.1) * v 0 +
      ((U.2.2 + eulerPressureOfCons γ U) / U.1 - (γ - 1) * velocityOfCons U 0 ^ 2) * v 1 +
      γ * velocityOfCons U 0 * v 2
    rw [consToFin_last_idx, h2]
    simp only [consInner_def, finToCons_fst, finToCons_momentum_apply, finToCons_energy,
      hnorm_u, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
      velocityOfCons_apply, PiLp.neg_apply, hm, he]; field_simp [hρ]; ring

private lemma vec3_eq_smul {a0 a1 a2 b0 b1 b2 c : ℝ}
    (h0 : a0 = c * b0) (h1 : a1 = c * b1) (h2 : a2 = c * b2) :
    ![a0, a1, a2] = c • ![b0, b1, b2] := by ext i; fin_cases i <;> simp [h0, h1, h2]

private lemma eulerJacobian1D_mulVec_acoustic {γ : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU : U ∈ eulerAdmissibleSet 1) {s : ℝ} (hs : s ^ 2 = eulerSoundSpeed γ U ^ 2) :
    let u := velocityOfCons U 0; let H := (U.2.2 + eulerPressureOfCons γ U) / U.1
    eulerJacobian1D γ U *ᵥ ![1, u + s, H + u * s] = (u + s) • ![1, u + s, H + u * s] := by
  have hH : (γ - 1) * ((U.2.2 + eulerPressureOfCons γ U) / U.1 - velocityOfCons U 0 ^ 2 / 2) =
      s ^ 2 := by
    have h1 := totalEnthalpy_eq_soundSpeed_sq hγ hU; rw [norm_sq_fin_one, ← hs] at h1
    have hγ1 := (sub_pos.mpr hγ).ne'; field_simp [hγ1] at h1 ⊢; linear_combination h1
  dsimp only; rw [eulerJacobian1D_mulVec_eq]
  exact vec3_eq_smul (by ring) (by linear_combination hH)
    (by linear_combination velocityOfCons U 0 * hH)

/-- Exact right-eigenvector equation $A(\mathbf{U}) r_k = \lambda_k r_k$ for all $k \in
\mathrm{Fin}\,3$ whenever $\gamma > 1$ and $\mathbf{U} \in \mathcal{G}_1$. -/
theorem eulerJacobian1D_mulVec_eulerRightEigenvectors1D {γ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU : U ∈ eulerAdmissibleSet 1)
    (k : Fin 3) :
    eulerJacobian1D γ U *ᵥ eulerRightEigenvectors1D γ U k =
      eulerCharSpeeds1D γ U k • eulerRightEigenvectors1D γ U k := by
  match k with
  | 0 => simpa [eulerRightEigenvectors1D_def, eulerCharSpeeds1D_zero, sub_eq_add_neg, neg_mul] using
      eulerJacobian1D_mulVec_acoustic hγ hU (s := -eulerSoundSpeed γ U) (by ring)
  | 1 =>
    dsimp only [eulerRightEigenvectors1D_def, eulerCharSpeeds1D_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [eulerJacobian1D_mulVec_eq]; exact vec3_eq_smul (by ring) (by ring) (by ring)
  | 2 => simpa [eulerRightEigenvectors1D_def, eulerCharSpeeds1D_two] using
      eulerJacobian1D_mulVec_acoustic hγ hU (s := eulerSoundSpeed γ U) rfl

/-- Linear independence of the three right eigenvectors `eulerRightEigenvectors1D γ U` in
$\mathbb{R}^3$ for $\gamma > 1$ and $\mathbf{U} \in \mathcal{G}_1$. -/
theorem linearIndependent_eulerRightEigenvectors1D {γ : ℝ}
    {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU : U ∈ eulerAdmissibleSet 1) :
    LinearIndependent ℝ (eulerRightEigenvectors1D γ U) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  set u := velocityOfCons U 0; set a := eulerSoundSpeed γ U
  set H := (U.2.2 + eulerPressureOfCons γ U) / U.1; have ha := eulerSoundSpeed_pos hγ hU
  have hHsub : H - u ^ 2 / 2 = a ^ 2 / (γ - 1) := by
    have h1 := totalEnthalpy_eq_soundSpeed_sq hγ hU; rw [norm_sq_fin_one] at h1
    change H = a ^ 2 / (γ - 1) + u ^ 2 / 2 at h1; linarith
  have hcomp : ∀ i : Fin 3, ∑ k : Fin 3, c k * eulerRightEigenvectors1D γ U k i = 0 :=
    fun i ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc i
  have h0 : c 0 + c 1 + c 2 = 0 := by
    simpa [Fin.sum_univ_three, eulerRightEigenvectors1D_def] using hcomp 0
  have hc20 : c 2 = c 0 := by
    have h1 := hcomp 1
    simp only [Fin.sum_univ_three, eulerRightEigenvectors1D_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 - u * h0 :
      (c 2 - c 0) * a = 0)).resolve_right ha.ne')
  have hc1 : c 1 = -(2 * c 0) := by linarith
  have hc0 : c 0 = 0 := by
    have h2 := hcomp 2
    simp only [Fin.sum_univ_three, eulerRightEigenvectors1D_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hc20, hc1] at h2
    have hpos : 0 < a ^ 2 / (γ - 1) := div_pos (sq_pos_of_pos ha) (sub_pos.mpr hγ)
    have h2' : 2 * c 0 * (a ^ 2 / (γ - 1)) = 0 := by rw [← hHsub]; linarith
    linarith [(mul_eq_zero.mp h2').resolve_right hpos.ne']
  intro k; fin_cases k <;> simp [hc0, hc1, hc20]

end Hyperbolicity1D

/-! ### 3. Rankine–Hugoniot Jumps, Lax Shocks, and Prandtl Normal Shock -/

section RankineHugoniotShocks

/-- Rankine–Hugoniot jump condition $\mathbf{F}_0(\mathbf{U}_2) - \mathbf{F}_0(\mathbf{U}_1) =
\sigma (\mathbf{U}_2 - \mathbf{U}_1)$ for a 1D wave of speed $\sigma$. -/
def IsEulerRankineHugoniot1D (γ σ : ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  eulerFlux γ 0 U₂ - eulerFlux γ 0 U₁ = σ • (U₂ - U₁)

/-- Lax 1-shock admissibility predicate connecting $\mathbf{U}_1$ and $\mathbf{U}_2$ at speed
$\sigma$: both lie in `eulerAdmissibleSet 1`, satisfy Rankine–Hugoniot, and satisfy
$\lambda_1(\mathbf{U}_1) > \sigma > \lambda_1(\mathbf{U}_2)$. -/
def IsLaxOneShock1D (γ σ : ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
    IsEulerRankineHugoniot1D γ σ U₁ U₂ ∧
    eulerCharSpeeds1D γ U₁ 0 > σ ∧ σ > eulerCharSpeeds1D γ U₂ 0

/-- Lax 3-shock admissibility predicate connecting $\mathbf{U}_1$ and $\mathbf{U}_2$ at speed
$\sigma$: both lie in `eulerAdmissibleSet 1`, satisfy Rankine–Hugoniot, and satisfy
$\lambda_3(\mathbf{U}_1) > \sigma > \lambda_3(\mathbf{U}_2)$. -/
def IsLaxThreeShock1D (γ σ : ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
    IsEulerRankineHugoniot1D γ σ U₁ U₂ ∧
    eulerCharSpeeds1D γ U₁ 2 > σ ∧ σ > eulerCharSpeeds1D γ U₂ 2

/-- Hugoniot density compression ratio $\frac{(\gamma - 1) p_0 + (\gamma + 1) p}
{(\gamma - 1) p + (\gamma + 1) p_0}$. -/
def shockDensityRatio (γ p₀ p : ℝ) : ℝ :=
  ((γ - 1) * p₀ + (γ + 1) * p) / ((γ - 1) * p + (γ + 1) * p₀)

/-- Post-shock 1-wave velocity parametrization. -/
def shockOneVelocity (γ ρ₀ u₀ p₀ p : ℝ) : ℝ :=
  u₀ - (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / ((γ + 1) * p + (γ - 1) * p₀)))

/-- Post-shock 3-wave velocity parametrization. -/
def shockThreeVelocity (γ ρ₀ u₀ p₀ p : ℝ) : ℝ :=
  u₀ + (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / ((γ + 1) * p + (γ - 1) * p₀)))

/-- Conservative state along the 1-shock Hugoniot curve from $\mathbf{U}_0$ at pressure $p$. -/
def shockOneState (γ : ℝ) (U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let ρ₀ := U₀.1; let u₀ := velocityOfCons U₀ 0; let p₀ := eulerPressureOfCons γ U₀
  primToCons1D γ (ρ₀ * shockDensityRatio γ p₀ p) (shockOneVelocity γ ρ₀ u₀ p₀ p) p

/-- Conservative state along the 3-shock Hugoniot curve from $\mathbf{U}_0$ at pressure $p$. -/
def shockThreeState (γ : ℝ) (U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let ρ₀ := U₀.1; let u₀ := velocityOfCons U₀ 0; let p₀ := eulerPressureOfCons γ U₀
  primToCons1D γ (ρ₀ * shockDensityRatio γ p₀ p) (shockThreeVelocity γ ρ₀ u₀ p₀ p) p

/-- Exact 1-shock propagation speed $\sigma_1(\mathbf{U}_0, p)$. -/
def shockOneSpeed (γ : ℝ) (U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) : ℝ :=
  velocityOfCons U₀ 0 -
    Real.sqrt (((γ + 1) * p + (γ - 1) * eulerPressureOfCons γ U₀) / (2 * U₀.1))

/-- Exact 3-shock propagation speed $\sigma_3(\mathbf{U}_0, p)$. -/
def shockThreeSpeed (γ : ℝ) (U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) : ℝ :=
  velocityOfCons U₀ 0 +
    Real.sqrt (((γ + 1) * p + (γ - 1) * eulerPressureOfCons γ U₀) / (2 * U₀.1))

/-- Prandtl normal-shock downstream squared Mach number formula. -/
def prandtlMachSq (γ M : ℝ) : ℝ := ((γ - 1) * M ^ 2 + 2) / (2 * γ * M ^ 2 + 1 - γ)

section
variable (γ σ ρ₀ u₀ p₀ p M : ℝ) (U₀ U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
theorem isEulerRankineHugoniot1D_def : IsEulerRankineHugoniot1D γ σ U₁ U₂ =
    (eulerFlux γ 0 U₂ - eulerFlux γ 0 U₁ = σ • (U₂ - U₁)) := rfl
@[simp, grind =] theorem isEulerRankineHugoniot1D_iff : IsEulerRankineHugoniot1D γ σ U₁ U₂ ↔
    eulerFlux γ 0 U₂ - eulerFlux γ 0 U₁ = σ • (U₂ - U₁) := Iff.rfl
theorem isEulerRankineHugoniot1D_self : IsEulerRankineHugoniot1D γ σ U₀ U₀ := by
  simp [isEulerRankineHugoniot1D_iff]
theorem isLaxOneShock1D_def : IsLaxOneShock1D γ σ U₁ U₂ =
    (U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
      IsEulerRankineHugoniot1D γ σ U₁ U₂ ∧
      eulerCharSpeeds1D γ U₁ 0 > σ ∧ σ > eulerCharSpeeds1D γ U₂ 0) := rfl
@[simp, grind =] theorem isLaxOneShock1D_iff : IsLaxOneShock1D γ σ U₁ U₂ ↔
    U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
      IsEulerRankineHugoniot1D γ σ U₁ U₂ ∧
      eulerCharSpeeds1D γ U₁ 0 > σ ∧ σ > eulerCharSpeeds1D γ U₂ 0 := Iff.rfl
theorem isLaxThreeShock1D_def : IsLaxThreeShock1D γ σ U₁ U₂ =
    (U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
      IsEulerRankineHugoniot1D γ σ U₁ U₂ ∧
      eulerCharSpeeds1D γ U₁ 2 > σ ∧ σ > eulerCharSpeeds1D γ U₂ 2) := rfl
@[simp, grind =] theorem isLaxThreeShock1D_iff : IsLaxThreeShock1D γ σ U₁ U₂ ↔
    U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
      IsEulerRankineHugoniot1D γ σ U₁ U₂ ∧
      eulerCharSpeeds1D γ U₁ 2 > σ ∧ σ > eulerCharSpeeds1D γ U₂ 2 := Iff.rfl
theorem shockDensityRatio_def : shockDensityRatio γ p₀ p =
    ((γ - 1) * p₀ + (γ + 1) * p) / ((γ - 1) * p + (γ + 1) * p₀) := rfl
theorem shockOneVelocity_def : shockOneVelocity γ ρ₀ u₀ p₀ p =
    u₀ - (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / ((γ + 1) * p + (γ - 1) * p₀))) := rfl
@[simp, grind =] theorem shockOneVelocity_self : shockOneVelocity γ ρ₀ u₀ p p = u₀ := by
  simp [shockOneVelocity_def]
theorem shockThreeVelocity_def : shockThreeVelocity γ ρ₀ u₀ p₀ p =
    u₀ + (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / ((γ + 1) * p + (γ - 1) * p₀))) := rfl
@[simp, grind =] theorem shockThreeVelocity_self : shockThreeVelocity γ ρ₀ u₀ p p = u₀ := by
  simp [shockThreeVelocity_def]
theorem shockOneState_def : shockOneState γ U₀ p =
    primToCons1D γ (U₀.1 * shockDensityRatio γ (eulerPressureOfCons γ U₀) p)
      (shockOneVelocity γ U₀.1 (velocityOfCons U₀ 0) (eulerPressureOfCons γ U₀) p) p := rfl
theorem shockThreeState_def : shockThreeState γ U₀ p =
    primToCons1D γ (U₀.1 * shockDensityRatio γ (eulerPressureOfCons γ U₀) p)
      (shockThreeVelocity γ U₀.1 (velocityOfCons U₀ 0) (eulerPressureOfCons γ U₀) p) p := rfl
theorem shockOneSpeed_def : shockOneSpeed γ U₀ p = velocityOfCons U₀ 0 -
    Real.sqrt (((γ + 1) * p + (γ - 1) * eulerPressureOfCons γ U₀) / (2 * U₀.1)) := rfl
theorem shockThreeSpeed_def : shockThreeSpeed γ U₀ p = velocityOfCons U₀ 0 +
    Real.sqrt (((γ + 1) * p + (γ - 1) * eulerPressureOfCons γ U₀) / (2 * U₀.1)) := rfl
theorem prandtlMachSq_def :
    prandtlMachSq γ M = ((γ - 1) * M ^ 2 + 2) / (2 * γ * M ^ 2 + 1 - γ) := rfl
end

/-- Symmetry of `IsEulerRankineHugoniot1D` under exchanging left and right states. -/
theorem isEulerRankineHugoniot1D_symm {γ σ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (h : IsEulerRankineHugoniot1D γ σ U₁ U₂) : IsEulerRankineHugoniot1D γ σ U₂ U₁ := by
  rw [isEulerRankineHugoniot1D_iff] at h ⊢
  calc eulerFlux γ 0 U₁ - eulerFlux γ 0 U₂ = -(eulerFlux γ 0 U₂ - eulerFlux γ 0 U₁) := by abel
    _ = -(σ • (U₂ - U₁)) := by rw [h]
    _ = σ • (U₁ - U₂) := by rw [← smul_neg, neg_sub]

@[simp, grind =] theorem shockDensityRatio_self {γ p : ℝ} (hγ : γ ≠ 0) (hp : p ≠ 0) :
    shockDensityRatio γ p p = 1 := by
  rw [shockDensityRatio_def, show (γ - 1) * p + (γ + 1) * p = 2 * γ * p by ring]
  exact div_self (mul_ne_zero (mul_ne_zero two_ne_zero hγ) hp)

/-- Positivity of `shockDensityRatio` for $\gamma > 1$ and $p_0, p > 0$. -/
theorem shockDensityRatio_pos {γ p₀ p : ℝ} (hγ : 1 < γ) (hp₀ : 0 < p₀) (hp : 0 < p) :
    0 < shockDensityRatio γ p₀ p := by
  rw [shockDensityRatio_def]
  have : 0 < γ - 1 := sub_pos.mpr hγ
  have : 0 < γ + 1 := by linarith
  positivity

@[simp, grind =] theorem prandtlMachSq_one {γ : ℝ} (hγ : γ + 1 ≠ 0) : prandtlMachSq γ 1 = 1 := by
  rw [prandtlMachSq_def, show (γ - 1) * 1 ^ 2 + 2 = γ + 1 by ring,
    show 2 * γ * 1 ^ 2 + 1 - γ = γ + 1 by ring, div_self hγ]

/-- Physical admissibility of `shockOneState γ U₀ p` for $\gamma > 1$, $\mathbf{U}_0 \in
\mathcal{G}_1$, and $p > 0$. -/
theorem shockOneState_mem_eulerAdmissibleSet {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {p : ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    shockOneState γ U₀ p ∈ eulerAdmissibleSet 1 := by
  rw [shockOneState_def, primToCons1D_mem_eulerAdmissibleSet_iff hγ]
  exact ⟨mul_pos hU₀.1 (shockDensityRatio_pos hγ (eulerPressureOfCons_pos hγ hU₀) hp), hp⟩

/-- Physical admissibility of `shockThreeState γ U₀ p` for $\gamma > 1$, $\mathbf{U}_0 \in
\mathcal{G}_1$, and $p > 0$. -/
theorem shockThreeState_mem_eulerAdmissibleSet {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {p : ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    shockThreeState γ U₀ p ∈ eulerAdmissibleSet 1 := by
  rw [shockThreeState_def, primToCons1D_mem_eulerAdmissibleSet_iff hγ]
  exact ⟨mul_pos hU₀.1 (shockDensityRatio_pos hγ (eulerPressureOfCons_pos hγ hU₀) hp), hp⟩

private lemma rh_energy_identity {γ σ ρ₁ u₁ p₁ ρ₂ u₂ p₂ : ℝ}
    (hγ1 : γ - 1 ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) :
    (p₂ / (γ - 1) + ρ₂ * u₂ ^ 2 / 2 + p₂) * u₂ -
        (p₁ / (γ - 1) + ρ₁ * u₁ ^ 2 / 2 + p₁) * u₁ -
      σ * ((p₂ / (γ - 1) + ρ₂ * u₂ ^ 2 / 2) - (p₁ / (γ - 1) + ρ₁ * u₁ ^ 2 / 2)) =
    ρ₂ * (u₂ - σ) * (p₂ / ((γ - 1) * ρ₂) - p₁ / ((γ - 1) * ρ₁)) +
      (p₁ / ((γ - 1) * ρ₁) + u₁ ^ 2 / 2) * (ρ₂ * (u₂ - σ) - ρ₁ * (u₁ - σ)) +
      (u₂ + u₁) / 2 * (ρ₂ * (u₂ - σ) * (u₂ - u₁) + (p₂ - p₁)) +
      (p₂ + p₁) / 2 * (u₂ - u₁) := by field_simp [hγ1, hρ₁, hρ₂]; ring

private lemma sqrt_inv_rho_two_div {ρ₀ D : ℝ} (hρ₀ : 0 < ρ₀) (hD : 0 < D) :
    Real.sqrt (1 / ρ₀ * (2 / D)) = 1 / (ρ₀ * Real.sqrt (D / (2 * ρ₀))) := by
  have hinv : 1 / ρ₀ * (2 / D) = (ρ₀ ^ 2 * (D / (2 * ρ₀)))⁻¹ := by field_simp [hρ₀.ne', hD.ne']
  rw [hinv, Real.sqrt_inv, Real.sqrt_mul (sq_nonneg ρ₀), Real.sqrt_sq hρ₀.le, one_div]

private lemma primToCons1D_recover {γ : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : γ ≠ 1) (hρ : U.1 ≠ 0) :
    primToCons1D γ U.1 (velocityOfCons U 0) (eulerPressureOfCons γ U) = U := by
  simpa only [consToPrim1D_fst, consToPrim1D_snd_fst, consToPrim1D_snd_snd] using
    primToCons1D_consToPrim1D (γ := γ) hγ hρ

private lemma isEulerRankineHugoniot1D_shockBranch {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ} (sgn : ℝ) (hsgn : sgn ^ 2 = 1)
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    let ρ₀ := U₀.1; let u₀ := velocityOfCons U₀ 0; let p₀ := eulerPressureOfCons γ U₀
    let D := (γ + 1) * p + (γ - 1) * p₀; let ρ := ρ₀ * shockDensityRatio γ p₀ p
    let u := u₀ + sgn * (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / D))
    let σ := u₀ + sgn * Real.sqrt (D / (2 * ρ₀))
    IsEulerRankineHugoniot1D γ σ U₀ (primToCons1D γ ρ u p) := by
  intro ρ₀ u₀ p₀ D ρ u σ
  have hp₀ : 0 < p₀ := eulerPressureOfCons_pos hγ hU₀; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hD : 0 < D := by positivity
  have hN : 0 < (γ - 1) * p + (γ + 1) * p₀ := by positivity
  have hρ₀ : 0 < ρ₀ := hU₀.1; have hρ : 0 < ρ := mul_pos hρ₀ (shockDensityRatio_pos hγ hp₀ hp)
  set s := sgn * Real.sqrt (D / (2 * ρ₀))
  have hs_sq : s ^ 2 = D / (2 * ρ₀) := by rw [mul_pow, hsgn, one_mul, Real.sq_sqrt (by positivity)]
  have hs_ne : s ≠ 0 := fun h0 ↦ (div_pos hD (mul_pos two_pos hρ₀)).ne'
    (by rw [← hs_sq, h0, zero_pow two_ne_zero])
  have hsqrt_pos := Real.sqrt_pos.mpr (div_pos hD (mul_pos two_pos hρ₀))
  have hu_eq : u - u₀ = (p - p₀) / (ρ₀ * s) := by
    dsimp only [u]; rw [sqrt_inv_rho_two_div hρ₀ hD]
    have h1 : u₀ + sgn * (p - p₀) * (1 / (ρ₀ * Real.sqrt (D / (2 * ρ₀)))) - u₀ =
        (p - p₀) * sgn ^ 2 / (ρ₀ * s) := by
      simp only [s]; field_simp [hρ₀.ne', hs_ne, hsqrt_pos.ne']; ring
    rw [h1, hsgn, mul_one]
  have hrel : ρ * (u - σ) = ρ₀ * (u₀ - σ) := by
    rw [show u - σ = (u - u₀) - s by dsimp only [σ]; ring,
      show u₀ - σ = -s by dsimp only [σ]; ring, hu_eq]
    dsimp only [ρ]; rw [shockDensityRatio_def]
    field_simp [hρ₀.ne', hs_ne, hN.ne']; rw [hs_sq]; dsimp only [D]; field_simp [hρ₀.ne']; ring
  have hmass : ρ * u - ρ₀ * u₀ = σ * (ρ - ρ₀) := by linear_combination hrel
  have hmom : ρ * (u - σ) * (u - u₀) + (p - p₀) = 0 := by
    rw [hrel, show u₀ - σ = -s by dsimp only [σ]; ring, hu_eq]; field_simp [hρ₀.ne', hs_ne]; ring
  have hen : (p / ((γ - 1) * ρ) - p₀ / ((γ - 1) * ρ₀)) +
      (p + p₀) / 2 * (1 / ρ - 1 / ρ₀) = 0 := by
    dsimp only [ρ]; rw [shockDensityRatio_def]; field_simp [hγ1.ne', hρ₀.ne', hD.ne', hN.ne']; ring
  rw [← primToCons1D_recover hγ.ne' hρ₀.ne', isEulerRankineHugoniot1D_iff,
    eulerFlux_primToCons1D hγ.ne' hρ₀.ne', eulerFlux_primToCons1D hγ.ne' hρ.ne']
  refine Prod.ext hmass (Prod.ext (fin_one_euclid_ext ?_) ?_)
  · change (ρ * u ^ 2 + p) - (ρ₀ * u₀ ^ 2 + p₀) = σ * (ρ * u - ρ₀ * u₀)
    linear_combination hmom + u₀ * hmass
  · change (p / (γ - 1) + ρ * u ^ 2 / 2 + p) * u -
        (p₀ / (γ - 1) + ρ₀ * u₀ ^ 2 / 2 + p₀) * u₀ =
      σ * ((p / (γ - 1) + ρ * u ^ 2 / 2) - (p₀ / (γ - 1) + ρ₀ * u₀ ^ 2 / 2))
    have hu_diff : u - u₀ = ρ * (u - σ) * (1 / ρ - 1 / ρ₀) +
        (ρ * (u - σ) - ρ₀ * (u₀ - σ)) / ρ₀ := by field_simp [hρ₀.ne', hρ.ne']; ring
    apply sub_eq_zero.mp
    rw [rh_energy_identity hγ1.ne' hρ₀.ne' hρ.ne', hmom, hu_diff, hrel, sub_self, mul_zero,
      add_zero, zero_div, add_zero]
    linear_combination ρ₀ * (u₀ - σ) * hen

/-- Along the 1-shock curve, `shockOneState γ U₀ p` satisfies `IsEulerRankineHugoniot1D` from
$\mathbf{U}_0$ at speed `shockOneSpeed γ U₀ p` for $\gamma > 1$, $\mathbf{U}_0 \in \mathcal{G}_1$,
and $p_0 \le p$. -/
theorem isEulerRankineHugoniot1D_shockOneState {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {p : ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : eulerPressureOfCons γ U₀ ≤ p) :
    IsEulerRankineHugoniot1D γ (shockOneSpeed γ U₀ p) U₀ (shockOneState γ U₀ p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le (eulerPressureOfCons_pos hγ hU₀) hp
  have h := isEulerRankineHugoniot1D_shockBranch (-1) (by norm_num) hγ hU₀ hp_pos
  dsimp only at h
  have hσ : velocityOfCons U₀ 0 + (-1) * Real.sqrt (((γ + 1) * p + (γ - 1) *
      eulerPressureOfCons γ U₀) / (2 * U₀.1)) = shockOneSpeed γ U₀ p := by
    rw [shockOneSpeed_def]; ring
  have hU : primToCons1D γ (U₀.1 * shockDensityRatio γ (eulerPressureOfCons γ U₀) p)
      (velocityOfCons U₀ 0 + (-1) * (p - eulerPressureOfCons γ U₀) *
        Real.sqrt (1 / U₀.1 * (2 / ((γ + 1) * p + (γ - 1) * eulerPressureOfCons γ U₀)))) p =
      shockOneState γ U₀ p := by
    rw [shockOneState_def, shockOneVelocity_def]
    refine Prod.ext rfl (Prod.ext (fin_one_euclid_ext ?_) ?_) <;>
      simp only [primToCons1D_momentum_apply, primToCons1D_energy] <;> ring
  rwa [hσ, hU] at h

/-- Along the 3-shock curve, `shockThreeState γ U₀ p` satisfies `IsEulerRankineHugoniot1D` to
$\mathbf{U}_0$ at speed `shockThreeSpeed γ U₀ p` for $\gamma > 1$, $\mathbf{U}_0 \in \mathcal{G}_1$,
and $p_0 \le p$. -/
theorem isEulerRankineHugoniot1D_shockThreeState {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {p : ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : eulerPressureOfCons γ U₀ ≤ p) :
    IsEulerRankineHugoniot1D γ (shockThreeSpeed γ U₀ p) (shockThreeState γ U₀ p) U₀ := by
  have hp_pos : 0 < p := lt_of_lt_of_le (eulerPressureOfCons_pos hγ hU₀) hp
  apply isEulerRankineHugoniot1D_symm
  convert isEulerRankineHugoniot1D_shockBranch 1 (by norm_num) hγ hU₀ hp_pos using 1 <;>
    simp [shockThreeSpeed_def, shockThreeState_def, shockThreeVelocity_def]

private lemma shockBranch_lax_ineqs {γ ρ₀ p₀ p : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hp : p₀ < p) :
    let D := (γ + 1) * p + (γ - 1) * p₀; let R := shockDensityRatio γ p₀ p
    let s := Real.sqrt (D / (2 * ρ₀))
    Real.sqrt (γ * p₀ / ρ₀) < s ∧
      s - (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / D)) < Real.sqrt (γ * p / (ρ₀ * R)) := by
  intro D R s; set N := (γ - 1) * p + (γ + 1) * p₀
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hp_pos : 0 < p := lt_trans hp₀ hp
  have hD : 0 < D := by positivity
  have hN : 0 < N := by positivity
  have hR : 0 < R := shockDensityRatio_pos hγ hp₀ hp_pos
  have hs_pos := Real.sqrt_pos.mpr (div_pos hD (mul_pos two_pos hρ₀))
  have hs_sq : s ^ 2 = D / (2 * ρ₀) := Real.sq_sqrt (by positivity)
  have hR_eq : R = D / N := by dsimp only [R, D, N]; rw [shockDensityRatio_def]; ring
  have hrel : s - (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / D)) = s / R := by
    rw [sqrt_inv_rho_two_div hρ₀ hD, hR_eq]
    have hsub : ρ₀ * s ^ 2 - (p - p₀) = N / 2 := by
      rw [hs_sq]; dsimp only [D, N]; field_simp [hρ₀.ne']; ring
    have hs2 : 2 * ρ₀ * s ^ 2 = D := by rw [hs_sq]; field_simp [hρ₀.ne']
    calc s - (p - p₀) * (1 / (ρ₀ * Real.sqrt (D / (2 * ρ₀))))
        = (ρ₀ * s ^ 2 - (p - p₀)) / (ρ₀ * s) := by
          change s - (p - p₀) * (1 / (ρ₀ * s)) = _; field_simp [hρ₀.ne', hs_pos.ne']
      _ = (N / 2) / (ρ₀ * s) := by rw [hsub]
      _ = (s * N) / (2 * ρ₀ * s ^ 2) := by field_simp [hρ₀.ne', hs_pos.ne']
      _ = s / (D / N) := by rw [hs2]; field_simp [hD.ne', hN.ne']
  refine ⟨Real.sqrt_lt_sqrt (by positivity) ?_, ?_⟩
  · rw [div_lt_div_iff₀ hρ₀ (mul_pos two_pos hρ₀)]
    have h1 : γ * p₀ * 2 < D := by dsimp only [D]; nlinarith
    nlinarith
  · rw [hrel, show s / R = Real.sqrt (D / (2 * ρ₀) / R ^ 2) by
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]]
    refine Real.sqrt_lt_sqrt (by positivity) ?_; rw [hR_eq]
    have hdiff : γ * p / (ρ₀ * (D / N)) - D / (2 * ρ₀) / (D / N) ^ 2 =
        N * (γ + 1) * (p - p₀) / (2 * ρ₀ * D) := by field_simp [hρ₀.ne', hD.ne', hN.ne']; ring
    have hpos : 0 < N * (γ + 1) * (p - p₀) / (2 * ρ₀ * D) := by
      have : 0 < p - p₀ := sub_pos.mpr hp; positivity
    linarith

/-- For $\gamma > 1$, $\mathbf{U}_0 \in \mathcal{G}_1$, and $p_0 < p$,
$(\mathbf{U}_0, \mathrm{shockOneState}(\gamma, \mathbf{U}_0, p))$ at speed
`shockOneSpeed γ U₀ p` satisfies Lax 1-shock admissibility `IsLaxOneShock1D`. -/
theorem isLaxOneShock1D_shockOneState {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : eulerPressureOfCons γ U₀ < p) :
    IsLaxOneShock1D γ (shockOneSpeed γ U₀ p) U₀ (shockOneState γ U₀ p) := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀; have hp_pos : 0 < p := lt_trans hp₀ hp
  have hρ : U₀.1 * shockDensityRatio γ (eulerPressureOfCons γ U₀) p ≠ 0 :=
    (mul_pos hU₀.1 (shockDensityRatio_pos hγ hp₀ hp_pos)).ne'
  have hineq := shockBranch_lax_ineqs hγ hU₀.1 hp₀ hp; rw [isLaxOneShock1D_iff]
  refine ⟨hU₀, shockOneState_mem_eulerAdmissibleSet hγ hU₀ hp_pos,
    isEulerRankineHugoniot1D_shockOneState hγ hU₀ hp.le, ?_, ?_⟩
  · rw [eulerCharSpeeds1D_zero, shockOneSpeed_def, eulerSoundSpeed_def]; linarith [hineq.1]
  · rw [eulerCharSpeeds1D_zero, shockOneState_def, velocityOfCons_primToCons1D hρ,
      eulerSoundSpeed_primToCons1D hγ.ne' hρ, shockOneVelocity_def, shockOneSpeed_def]
    linarith [hineq.2]

/-- For $\gamma > 1$, $\mathbf{U}_0 \in \mathcal{G}_1$, and $p_0 < p$,
$(\mathrm{shockThreeState}(\gamma, \mathbf{U}_0, p), \mathbf{U}_0)$ at speed
`shockThreeSpeed γ U₀ p` satisfies Lax 3-shock admissibility `IsLaxThreeShock1D`. -/
theorem isLaxThreeShock1D_shockThreeState {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : eulerPressureOfCons γ U₀ < p) :
    IsLaxThreeShock1D γ (shockThreeSpeed γ U₀ p) (shockThreeState γ U₀ p) U₀ := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀; have hp_pos : 0 < p := lt_trans hp₀ hp
  have hρ : U₀.1 * shockDensityRatio γ (eulerPressureOfCons γ U₀) p ≠ 0 :=
    (mul_pos hU₀.1 (shockDensityRatio_pos hγ hp₀ hp_pos)).ne'
  have hineq := shockBranch_lax_ineqs hγ hU₀.1 hp₀ hp; rw [isLaxThreeShock1D_iff]
  refine ⟨shockThreeState_mem_eulerAdmissibleSet hγ hU₀ hp_pos, hU₀,
    isEulerRankineHugoniot1D_shockThreeState hγ hU₀ hp.le, ?_, ?_⟩
  · rw [eulerCharSpeeds1D_two, shockThreeState_def, velocityOfCons_primToCons1D hρ,
      eulerSoundSpeed_primToCons1D hγ.ne' hρ, shockThreeVelocity_def, shockThreeSpeed_def]
    linarith [hineq.2]
  · rw [eulerCharSpeeds1D_two, shockThreeSpeed_def, eulerSoundSpeed_def]; linarith [hineq.1]

private lemma rh_prim_relations {γ σ : ℝ} {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₁ : U₁ ∈ eulerAdmissibleSet 1) (hU₂ : U₂ ∈ eulerAdmissibleSet 1)
    (hrh : IsEulerRankineHugoniot1D γ σ U₁ U₂) :
    let ρ₁ := U₁.1; let u₁ := velocityOfCons U₁ 0; let p₁ := eulerPressureOfCons γ U₁
    let ρ₂ := U₂.1; let u₂ := velocityOfCons U₂ 0; let p₂ := eulerPressureOfCons γ U₂
    let M := ρ₁ * (u₁ - σ)
    ρ₂ * (u₂ - σ) = M ∧ M * (u₂ - u₁) + (p₂ - p₁) = 0 ∧
      (M ≠ 0 → ρ₂ = ρ₁ * shockDensityRatio γ p₁ p₂ ∧
        (U₁ ≠ U₂ → p₂ ≠ p₁ ∧ M ^ 2 = ρ₁ * ((γ + 1) * p₂ + (γ - 1) * p₁) / 2)) := by
  intro ρ₁ u₁ p₁ ρ₂ u₂ p₂ M
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hp₁ : 0 < p₁ := eulerPressureOfCons_pos hγ hU₁
  have hp₂ : 0 < p₂ := eulerPressureOfCons_pos hγ hU₂
  have hρ₁ : 0 < ρ₁ := hU₁.1; have hρ₂ : 0 < ρ₂ := hU₂.1
  have hU₁' : primToCons1D γ ρ₁ u₁ p₁ = U₁ := primToCons1D_recover hγ.ne' hρ₁.ne'
  have hU₂' : primToCons1D γ ρ₂ u₂ p₂ = U₂ := primToCons1D_recover hγ.ne' hρ₂.ne'
  have hflux₁ := eulerFlux_primToCons1D (u := u₁) (p := p₁) hγ.ne' hρ₁.ne'
  have hflux₂ := eulerFlux_primToCons1D (u := u₂) (p := p₂) hγ.ne' hρ₂.ne'
  rw [isEulerRankineHugoniot1D_iff, ← hU₁', ← hU₂', hflux₁, hflux₂] at hrh
  have hmass : ρ₂ * u₂ - ρ₁ * u₁ = σ * (ρ₂ - ρ₁) := by
    simpa [primToCons1D_fst] using congrArg Prod.fst hrh
  have hrel : ρ₂ * (u₂ - σ) = M := by dsimp only [M]; linear_combination hmass
  have hmom_raw : (ρ₂ * u₂ ^ 2 + p₂) - (ρ₁ * u₁ ^ 2 + p₁) = σ * (ρ₂ * u₂ - ρ₁ * u₁) := by
    simpa [primToCons1D_momentum_apply] using
      congrArg (fun x : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ x.2.1 0) hrh
  have hmom : M * (u₂ - u₁) + (p₂ - p₁) = 0 := by
    linear_combination hmom_raw - u₁ * hmass + (u₁ - u₂) * hrel
  refine ⟨hrel, hmom, fun hM ↦ ?_⟩
  have hen_raw : (p₂ / (γ - 1) + ρ₂ * u₂ ^ 2 / 2 + p₂) * u₂ -
      (p₁ / (γ - 1) + ρ₁ * u₁ ^ 2 / 2 + p₁) * u₁ =
      σ * ((p₂ / (γ - 1) + ρ₂ * u₂ ^ 2 / 2) - (p₁ / (γ - 1) + ρ₁ * u₁ ^ 2 / 2)) := by
    simpa [primToCons1D_energy] using
      congrArg (fun x : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ x.2.2) hrh
  have hu_diff : u₂ - u₁ = M * (1 / ρ₂ - 1 / ρ₁) := by
    have ha : u₂ - σ = M / ρ₂ := eq_div_of_mul_eq hρ₂.ne' (by linear_combination hrel)
    have hb : u₁ - σ = M / ρ₁ := eq_div_of_mul_eq hρ₁.ne' (by dsimp only [M]; ring)
    rw [show u₂ - u₁ = (u₂ - σ) - (u₁ - σ) by ring, ha, hb]; ring
  have hen : (p₂ / ((γ - 1) * ρ₂) - p₁ / ((γ - 1) * ρ₁)) +
      (p₂ + p₁) / 2 * (1 / ρ₂ - 1 / ρ₁) = 0 := by
    have hid := rh_energy_identity (σ := σ) (u₁ := u₁) (u₂ := u₂) (p₁ := p₁) (p₂ := p₂)
      hγ1.ne' hρ₁.ne' hρ₂.ne'
    rw [hrel, show M - ρ₁ * (u₁ - σ) = 0 by dsimp only [M]; ring, hmom, hu_diff] at hid
    exact (mul_eq_zero.mp (by linear_combination hen_raw - hid)).resolve_left hM
  have hN : 0 < (γ - 1) * p₂ + (γ + 1) * p₁ := by positivity
  have hD : 0 < (γ + 1) * p₂ + (γ - 1) * p₁ := by positivity
  have hρ_ratio : ρ₂ = ρ₁ * shockDensityRatio γ p₁ p₂ := by
    have hlin : ((γ - 1) * p₂ + (γ + 1) * p₁) * ρ₂ = ρ₁ * ((γ - 1) * p₁ + (γ + 1) * p₂) := by
      have hen' := hen; field_simp [hγ1.ne', hρ₁.ne', hρ₂.ne'] at hen'
      linear_combination -hen'
    rw [shockDensityRatio_def]; field_simp [hN.ne']; linear_combination hlin
  refine ⟨hρ_ratio, fun hne ↦ ?_⟩
  have hp_ne : p₂ ≠ p₁ := by
    intro hp_eq; apply hne
    rw [← hU₁', ← hU₂', hp_eq, hρ_ratio, hp_eq,
      shockDensityRatio_self (by linarith) hp₁.ne', mul_one]
    rw [hp_eq, sub_self, add_zero] at hmom
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hmom).resolve_left hM)]
  have hinv_diff : 1 / ρ₁ - 1 / ρ₂ = 2 * (p₂ - p₁) / (ρ₁ * ((γ + 1) * p₂ + (γ - 1) * p₁)) := by
    rw [hρ_ratio, shockDensityRatio_def]; field_simp [hρ₁.ne', hD.ne', hN.ne']; ring
  have hray : M ^ 2 * (2 / (ρ₁ * ((γ + 1) * p₂ + (γ - 1) * p₁))) * (p₂ - p₁) = 1 * (p₂ - p₁) := by
    rw [hu_diff] at hmom
    have h1 : M ^ 2 * (1 / ρ₁ - 1 / ρ₂) = p₂ - p₁ := by linear_combination -hmom
    rw [hinv_diff] at h1; linear_combination h1
  have hray' := mul_right_cancel₀ (sub_ne_zero.mpr hp_ne) hray
  have hden_ne : ρ₁ * ((γ + 1) * p₂ + (γ - 1) * p₁) ≠ 0 := (mul_pos hρ₁ hD).ne'
  field_simp [hden_ne] at hray'; exact ⟨hp_ne, by linear_combination hray' / 2⟩

private lemma eq_shockBranch_of_rh {γ σ sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {U₀ U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hU : U ∈ eulerAdmissibleSet 1)
    (hrh : IsEulerRankineHugoniot1D γ σ U₀ U) (hne : U₀ ≠ U)
    (hgap : eulerSoundSpeed γ U₀ < sgn * (σ - velocityOfCons U₀ 0)) :
    let ρ₀ := U₀.1; let u₀ := velocityOfCons U₀ 0; let p₀ := eulerPressureOfCons γ U₀
    let p := eulerPressureOfCons γ U
    p₀ < p ∧
      σ = u₀ + sgn * Real.sqrt (((γ + 1) * p + (γ - 1) * p₀) / (2 * ρ₀)) ∧
      U = primToCons1D γ (ρ₀ * shockDensityRatio γ p₀ p)
        (u₀ + sgn * (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / ((γ + 1) * p + (γ - 1) * p₀)))) p := by
  intro ρ₀ u₀ p₀ p
  have hρ₀ : 0 < ρ₀ := hU₀.1; have hp₀ : 0 < p₀ := eulerPressureOfCons_pos hγ hU₀
  have hp : 0 < p := eulerPressureOfCons_pos hγ hU
  have ha₀ : 0 < eulerSoundSpeed γ U₀ := eulerSoundSpeed_pos hγ hU₀
  have hM_ne : ρ₀ * (u₀ - σ) ≠ 0 := by
    have : σ - u₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hgap; exact lt_asymm ha₀ hgap
    exact mul_ne_zero hρ₀.ne' (fun h0 ↦ this (by linarith))
  rcases rh_prim_relations hγ hU₀ hU hrh with ⟨_, hmom, hM_impl⟩
  rcases hM_impl hM_ne with ⟨hρ_eq, hne_impl⟩; rcases hne_impl hne with ⟨_, hM_sq⟩
  set D := (γ + 1) * p + (γ - 1) * p₀
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hD : 0 < D := by positivity
  have hsub_sq : (sgn * (σ - u₀)) ^ 2 = D / (2 * ρ₀) := by
    have h1 : ρ₀ * (ρ₀ * (sgn * (σ - u₀)) ^ 2) = ρ₀ * (D / 2) := by
      have hsq : (ρ₀ * (u₀ - σ)) ^ 2 = ρ₀ * (ρ₀ * (sgn * (σ - u₀)) ^ 2) := by
        calc (ρ₀ * (u₀ - σ)) ^ 2 = ρ₀ * (ρ₀ * 1 * (σ - u₀) ^ 2) := by ring
          _ = ρ₀ * (ρ₀ * sgn ^ 2 * (σ - u₀) ^ 2) := by rw [hsgn]
          _ = _ := by ring
      rw [← hsq]; linear_combination hM_sq
    exact eq_div_of_mul_eq (mul_pos two_pos hρ₀).ne'
      (by linear_combination 2 * mul_left_cancel₀ hρ₀.ne' h1)
  have hp_lt : p₀ < p := by
    have hsq_lt : eulerSoundSpeed γ U₀ ^ 2 < (sgn * (σ - u₀)) ^ 2 := by nlinarith
    rw [eulerSoundSpeed_sq hγ hU₀, hsub_sq, div_lt_div_iff₀ hρ₀ (mul_pos two_pos hρ₀)] at hsq_lt
    have hlt : γ * p₀ * 2 < D := by nlinarith [hρ₀]
    dsimp only [D] at hlt; nlinarith
  set s := Real.sqrt (D / (2 * ρ₀))
  have hs_pos := Real.sqrt_pos.mpr (div_pos hD (mul_pos two_pos hρ₀))
  have hsub_eq : sgn * (σ - u₀) = s := by
    dsimp only [s]; rw [← hsub_sq, Real.sqrt_sq (lt_trans ha₀ hgap).le]
  have hσ_eq : σ = u₀ + sgn * s := by
    have : σ - u₀ = sgn * s := by
      calc σ - u₀ = sgn ^ 2 * (σ - u₀) := by rw [hsgn, one_mul]
        _ = sgn * (sgn * (σ - u₀)) := by ring
        _ = sgn * s := by rw [hsub_eq]
    linarith
  have hu_eq : velocityOfCons U 0 = u₀ + sgn * (p - p₀) * Real.sqrt (1 / ρ₀ * (2 / D)) := by
    have h1 : (velocityOfCons U 0 - u₀) * (ρ₀ * s) = sgn * (p - p₀) := by
      rw [show ρ₀ * (u₀ - σ) = -(sgn * (ρ₀ * s)) by rw [hσ_eq]; ring] at hmom
      calc (velocityOfCons U 0 - u₀) * (ρ₀ * s)
          = sgn ^ 2 * ((velocityOfCons U 0 - u₀) * (ρ₀ * s)) := by rw [hsgn, one_mul]
        _ = sgn * (sgn * (ρ₀ * s) * (velocityOfCons U 0 - u₀)) := by ring
        _ = sgn * (p - p₀) := by linear_combination -sgn * hmom
    have h2 := eq_div_of_mul_eq (mul_pos hρ₀ hs_pos).ne' h1
    rw [sqrt_inv_rho_two_div hρ₀ hD]
    linarith [show sgn * (p - p₀) / (ρ₀ * s) = sgn * (p - p₀) * (1 / (ρ₀ * s)) by ring]
  refine ⟨hp_lt, hσ_eq, ?_⟩
  rw [← hρ_eq, ← hu_eq]; exact (primToCons1D_recover hγ.ne' hU.1.ne').symm

/-- Converse uniqueness along the 1-shock curve: every admissible Lax 1-shock
$(\mathbf{U}_0, \mathbf{U})$ has $p > p_0$, speed `shockOneSpeed γ U₀ p`, and right state
`shockOneState γ U₀ p`. -/
theorem eq_shockOneState_of_isLaxOneShock1D {γ σ : ℝ} {U₀ U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (h : IsLaxOneShock1D γ σ U₀ U) :
    eulerPressureOfCons γ U₀ < eulerPressureOfCons γ U ∧
      σ = shockOneSpeed γ U₀ (eulerPressureOfCons γ U) ∧
      U = shockOneState γ U₀ (eulerPressureOfCons γ U) := by
  rcases h with ⟨hU₀, hU, hrh, hlam₁, _⟩
  have hgap : eulerSoundSpeed γ U₀ < (-1) * (σ - velocityOfCons U₀ 0) := by
    rw [eulerCharSpeeds1D_zero] at hlam₁; linarith
  rcases eq_shockBranch_of_rh (sgn := -1) (by norm_num) hγ hU₀ hU hrh
      (fun heq ↦ by subst heq; linarith) hgap with ⟨hp_lt, hσ, hU_eq⟩
  refine ⟨hp_lt, by rw [shockOneSpeed_def]; linarith, ?_⟩
  rw [shockOneState_def, shockOneVelocity_def]
  convert hU_eq using 1; refine Prod.ext rfl (Prod.ext (fin_one_euclid_ext ?_) ?_) <;>
    simp only [primToCons1D_momentum_apply, primToCons1D_energy] <;> ring

/-- Converse uniqueness along the 3-shock curve: every admissible Lax 3-shock
$(\mathbf{U}, \mathbf{U}_0)$ has $p > p_0$, speed `shockThreeSpeed γ U₀ p`, and left state
`shockThreeState γ U₀ p`. -/
theorem eq_shockThreeState_of_isLaxThreeShock1D {γ σ : ℝ}
    {U U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (h : IsLaxThreeShock1D γ σ U U₀) :
    eulerPressureOfCons γ U₀ < eulerPressureOfCons γ U ∧
      σ = shockThreeSpeed γ U₀ (eulerPressureOfCons γ U) ∧
      U = shockThreeState γ U₀ (eulerPressureOfCons γ U) := by
  rcases h with ⟨hU, hU₀, hrh, _, hlam₂⟩
  have hgap : eulerSoundSpeed γ U₀ < (1 : ℝ) * (σ - velocityOfCons U₀ 0) := by
    rw [eulerCharSpeeds1D_two] at hlam₂; linarith
  rcases eq_shockBranch_of_rh (sgn := 1) (by norm_num) hγ hU₀ hU (isEulerRankineHugoniot1D_symm hrh)
      (fun heq ↦ by subst heq; linarith) hgap with ⟨hp_lt, hσ, hU_eq⟩
  refine ⟨hp_lt, by rw [shockThreeSpeed_def]; linarith, ?_⟩
  simpa [shockThreeState_def, shockThreeVelocity_def] using hU_eq

/-- **Prandtl Normal-Shock Relation and Bridge to Normal Shock Ratios**:
For a stationary ($\sigma = 0$) nontrivial Rankine–Hugoniot jump between admissible states
$\mathbf{U}_1, \mathbf{U}_2 \in \mathcal{G}_1$ with $\gamma > 1$ and $u_1 > 0$, one has $u_2 > 0$,
$M_2^2 = \mathrm{prandtlMachSq}(\gamma, M_1)$, and exact agreement with `normalShockDensityRatio`
and `normalShockPressureRatio`. -/
theorem isEulerRankineHugoniot1D_zero_mach_sq {γ : ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₁ : U₁ ∈ eulerAdmissibleSet 1) (hU₂ : U₂ ∈ eulerAdmissibleSet 1)
    (hne : U₁ ≠ U₂) (hu₁ : 0 < velocityOfCons U₁ 0) (hrh : IsEulerRankineHugoniot1D γ 0 U₁ U₂) :
    0 < velocityOfCons U₂ 0 ∧ eulerMach1D γ U₂ ^ 2 = prandtlMachSq γ (eulerMach1D γ U₁) ∧
      U₂.1 / U₁.1 = normalShockDensityRatio γ (eulerMach1D γ U₁) ∧
      eulerPressureOfCons γ U₂ / eulerPressureOfCons γ U₁ =
        normalShockPressureRatio γ (eulerMach1D γ U₁) := by
  set ρ₁ := U₁.1; set u₁ := velocityOfCons U₁ 0; set p₁ := eulerPressureOfCons γ U₁
  set ρ₂ := U₂.1; set u₂ := velocityOfCons U₂ 0; set p₂ := eulerPressureOfCons γ U₂
  have hρ₁ : 0 < ρ₁ := hU₁.1; have hρ₂ : 0 < ρ₂ := hU₂.1
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ; have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hp₁ : 0 < p₁ := eulerPressureOfCons_pos hγ hU₁
  have hp₂ : 0 < p₂ := eulerPressureOfCons_pos hγ hU₂
  rcases rh_prim_relations hγ hU₁ hU₂ hrh with ⟨hrel, _, hM_impl⟩
  rcases hM_impl (mul_pos hρ₁ (by linarith)).ne' with ⟨hρ_eq, hne_impl⟩
  rcases hne_impl hne with ⟨_, hM_sq⟩
  have hmass_eq : ρ₂ * u₂ = ρ₁ * u₁ := by simpa only [sub_zero] using hrel
  have hu₂_pos : 0 < u₂ := pos_of_mul_pos_right (by rw [hmass_eq]; exact mul_pos hρ₁ hu₁) hρ₂.le
  set M₁ := eulerMach1D γ U₁; set M₂ := eulerMach1D γ U₂
  have hM₁_sq : M₁ ^ 2 = ρ₁ * u₁ ^ 2 / (γ * p₁) := eulerMach1D_sq_eq hγ hU₁
  have hM₂_sq : M₂ ^ 2 = ρ₂ * u₂ ^ 2 / (γ * p₂) := eulerMach1D_sq_eq hγ hU₂
  have hM₁_sq_val : M₁ ^ 2 = ((γ + 1) * p₂ + (γ - 1) * p₁) / (2 * γ * p₁) := by
    have h1 : (ρ₁ * u₁) ^ 2 = ρ₁ * ((γ + 1) * p₂ + (γ - 1) * p₁) / 2 := by
      simpa only [sub_zero] using hM_sq
    have h2 := mul_left_cancel₀ hρ₁.ne' (show ρ₁ * (ρ₁ * u₁ ^ 2) =
      ρ₁ * (((γ + 1) * p₂ + (γ - 1) * p₁) / 2) by linear_combination h1)
    rw [hM₁_sq, h2]; ring
  have hp_ratio : p₂ / p₁ = normalShockPressureRatio γ M₁ := by
    rw [normalShockPressureRatio_def, hM₁_sq_val]; field_simp [hγp.ne', hγ0.ne', hp₁.ne']; ring
  have hρ_ratio : ρ₂ / ρ₁ = normalShockDensityRatio γ M₁ := by
    have hN : 0 < (γ - 1) * p₂ + (γ + 1) * p₁ := by positivity
    rw [normalShockDensityRatio_def, show ρ₂ = ρ₁ * shockDensityRatio γ p₁ p₂ from hρ_eq,
      shockDensityRatio_def, hM₁_sq_val]
    have hden : (γ - 1) * (((γ + 1) * p₂ + (γ - 1) * p₁) / (2 * γ * p₁)) + 2 ≠ 0 := by
      have : 0 < ((γ + 1) * p₂ + (γ - 1) * p₁) / (2 * γ * p₁) := by positivity
      positivity
    field_simp [hρ₁.ne', hN.ne', hden, hγ0.ne', hp₁.ne']; ring
  have hM₁_sub_pos : 0 < 2 * γ * M₁ ^ 2 - (γ - 1) := by
    rw [show 2 * γ * M₁ ^ 2 - (γ - 1) = (γ + 1) * (p₂ / p₁) by
      rw [hM₁_sq_val]; field_simp [hγ0.ne', hp₁.ne']; ring]; positivity
  have hprandtl_den : 2 * γ * M₁ ^ 2 + 1 - γ ≠ 0 := by linarith
  have hM₁_pos : 0 < M₁ ^ 2 := by rw [hM₁_sq]; positivity
  have hM₁_ne : M₁ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hM₁_pos; exact lt_irrefl 0 hM₁_pos
  have hden_r : (γ - 1) * M₁ ^ 2 + 2 ≠ 0 := by positivity
  have hM₂_prandtl : M₂ ^ 2 = prandtlMachSq γ M₁ := by
    rw [prandtlMachSq_def, hM₂_sq]
    calc ρ₂ * u₂ ^ 2 / (γ * p₂) = (ρ₂ * u₂) ^ 2 / (γ * ρ₂ * p₂) := by
          field_simp [hρ₂.ne', hγ0.ne', hp₂.ne']
      _ = (ρ₁ * u₁) ^ 2 / (γ * ρ₂ * p₂) := by rw [hmass_eq]
      _ = (ρ₁ * u₁ ^ 2 / (γ * p₁)) * (ρ₁ / ρ₂) * (p₁ / p₂) := by
          field_simp [hρ₁.ne', hρ₂.ne', hγ0.ne', hp₁.ne', hp₂.ne']
      _ = M₁ ^ 2 * (1 / normalShockDensityRatio γ M₁) * (1 / normalShockPressureRatio γ M₁) := by
          rw [← hM₁_sq, ← hρ_ratio, ← hp_ratio]; field_simp [hρ₁.ne', hρ₂.ne', hp₁.ne', hp₂.ne']
      _ = ((γ - 1) * M₁ ^ 2 + 2) / (2 * γ * M₁ ^ 2 + 1 - γ) := by
          rw [normalShockDensityRatio_def, normalShockPressureRatio_def]
          field_simp [hM₁_ne, hden_r, hM₁_sub_pos.ne', hγp.ne', hprandtl_den]; ring
  exact ⟨hu₂_pos, hM₂_prandtl, hρ_ratio, hp_ratio⟩

/-- A stationary supersonic ($M_1 > 1$) Rankine–Hugoniot jump with $u_1 > 0$ is a Lax 1-shock
and strictly lowers the mathematical specific entropy. -/
theorem isEulerRankineHugoniot1D_zero_normalShock_entropy {γ : ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₁ : U₁ ∈ eulerAdmissibleSet 1) (hU₂ : U₂ ∈ eulerAdmissibleSet 1)
    (hne : U₁ ≠ U₂) (hu₁ : 0 < velocityOfCons U₁ 0) (hM₁ : 1 < eulerMach1D γ U₁)
    (hrh : IsEulerRankineHugoniot1D γ 0 U₁ U₂) :
    IsLaxOneShock1D γ 0 U₁ U₂ ∧
      idealGasSpecificEntropy γ U₂.1 (eulerPressureOfCons γ U₂) <
        idealGasSpecificEntropy γ U₁.1 (eulerPressureOfCons γ U₁) := by
  rcases isEulerRankineHugoniot1D_zero_mach_sq hγ hU₁ hU₂ hne hu₁ hrh with
    ⟨_, hM₂_sq, hρ_r, hp_r⟩
  have hM₁_sq : 1 < eulerMach1D γ U₁ ^ 2 := by nlinarith
  have hden : 0 < 2 * γ * eulerMach1D γ U₁ ^ 2 + 1 - γ := by nlinarith
  have hM₂_lt : eulerMach1D γ U₂ ^ 2 < 1 := by
    rw [hM₂_sq, prandtlMachSq_def, div_lt_one hden]; nlinarith
  have hM₂_abs : eulerMach1D γ U₂ < 1 := by nlinarith
  have ha₁ := eulerSoundSpeed_pos hγ hU₁; have ha₂ := eulerSoundSpeed_pos hγ hU₂
  have hlax : IsLaxOneShock1D γ 0 U₁ U₂ := by
    rw [isLaxOneShock1D_iff]; refine ⟨hU₁, hU₂, hrh, ?_, ?_⟩
    · rw [eulerCharSpeeds1D_zero]
      have := (one_lt_div ha₁).mp (by rwa [← eulerMach1D_def]); linarith
    · rw [eulerCharSpeeds1D_zero]
      have := (div_lt_one ha₂).mp (by rwa [← eulerMach1D_def]); linarith
  have hp₁ := eulerPressureOfCons_pos hγ hU₁
  refine ⟨hlax, ?_⟩
  rw [show U₂.1 = U₁.1 * normalShockDensityRatio γ (eulerMach1D γ U₁) by
      rw [← hρ_r]; field_simp [hU₁.1.ne'],
    show eulerPressureOfCons γ U₂ = eulerPressureOfCons γ U₁ *
      normalShockPressureRatio γ (eulerMach1D γ U₁) by rw [← hp_r]; field_simp [hp₁.ne']]
  exact idealGasSpecificEntropy_normalShock_lt hγ hU₁.1 hp₁ hM₁

end RankineHugoniotShocks

/-! ### 4. Rarefaction Curves, Riemann Invariants, and Contact Discontinuities -/

section RarefactionAndContact

/-- Isentropic rarefaction density $\rho(p) = \rho_0 (p / p_0)^{1 / \gamma}$. -/
def rarefactionDensity (γ ρ₀ p₀ p : ℝ) : ℝ := ρ₀ * (p / p₀) ^ (1 / γ)

/-- 1-rarefaction velocity parametrization. -/
def rarefactionOneVelocity (γ ρ₀ u₀ p₀ p : ℝ) : ℝ :=
  u₀ - (2 * Real.sqrt (γ * p₀ / ρ₀) / (γ - 1)) * ((p / p₀) ^ ((γ - 1) / (2 * γ)) - 1)

/-- 3-rarefaction velocity parametrization. -/
def rarefactionThreeVelocity (γ ρ₀ u₀ p₀ p : ℝ) : ℝ :=
  u₀ + (2 * Real.sqrt (γ * p₀ / ρ₀) / (γ - 1)) * ((p / p₀) ^ ((γ - 1) / (2 * γ)) - 1)

/-- Conservative state along the 1-rarefaction curve from $\mathbf{U}_0$ at pressure $p$. -/
def rarefactionOneState (γ : ℝ) (U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let ρ₀ := U₀.1; let u₀ := velocityOfCons U₀ 0; let p₀ := eulerPressureOfCons γ U₀
  primToCons1D γ (rarefactionDensity γ ρ₀ p₀ p) (rarefactionOneVelocity γ ρ₀ u₀ p₀ p) p

/-- Conservative state along the 3-rarefaction curve from $\mathbf{U}_0$ at pressure $p$. -/
def rarefactionThreeState (γ : ℝ) (U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (p : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let ρ₀ := U₀.1; let u₀ := velocityOfCons U₀ 0; let p₀ := eulerPressureOfCons γ U₀
  primToCons1D γ (rarefactionDensity γ ρ₀ p₀ p) (rarefactionThreeVelocity γ ρ₀ u₀ p₀ p) p

/-- 1-Riemann invariant $w_1(\mathbf{U}) = u(\mathbf{U}) + 2 a(\mathbf{U}) / (\gamma - 1)$. -/
def riemannInvariantOne (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  velocityOfCons U 0 + 2 * eulerSoundSpeed γ U / (γ - 1)

/-- 3-Riemann invariant $w_3(\mathbf{U}) = u(\mathbf{U}) - 2 a(\mathbf{U}) / (\gamma - 1)$. -/
def riemannInvariantThree (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  velocityOfCons U 0 - 2 * eulerSoundSpeed γ U / (γ - 1)

/-- Contact discontinuity predicate for two 1D compressible Euler states: both states lie in
`eulerAdmissibleSet 1` and share equal velocity and pressure. -/
def IsEulerContact1D (γ : ℝ) (U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : Prop :=
  U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
    velocityOfCons U₁ 0 = velocityOfCons U₂ 0 ∧ eulerPressureOfCons γ U₁ = eulerPressureOfCons γ U₂

section
variable (γ ρ₀ u₀ p₀ p : ℝ) (U U₀ U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
theorem rarefactionDensity_def : rarefactionDensity γ ρ₀ p₀ p = ρ₀ * (p / p₀) ^ (1 / γ) := rfl
@[simp, grind =] theorem rarefactionDensity_self {γ ρ₀ p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    rarefactionDensity γ ρ₀ p₀ p₀ = ρ₀ := by
  rw [rarefactionDensity_def, div_self hp₀, Real.one_rpow, mul_one]
theorem rarefactionOneVelocity_def : rarefactionOneVelocity γ ρ₀ u₀ p₀ p =
    u₀ - (2 * Real.sqrt (γ * p₀ / ρ₀) / (γ - 1)) * ((p / p₀) ^ ((γ - 1) / (2 * γ)) - 1) := rfl
@[simp, grind =] theorem rarefactionOneVelocity_self {γ ρ₀ u₀ p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    rarefactionOneVelocity γ ρ₀ u₀ p₀ p₀ = u₀ := by
  simp [rarefactionOneVelocity_def, div_self hp₀]
theorem rarefactionThreeVelocity_def : rarefactionThreeVelocity γ ρ₀ u₀ p₀ p =
    u₀ + (2 * Real.sqrt (γ * p₀ / ρ₀) / (γ - 1)) * ((p / p₀) ^ ((γ - 1) / (2 * γ)) - 1) := rfl
@[simp, grind =] theorem rarefactionThreeVelocity_self {γ ρ₀ u₀ p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    rarefactionThreeVelocity γ ρ₀ u₀ p₀ p₀ = u₀ := by
  simp [rarefactionThreeVelocity_def, div_self hp₀]
theorem rarefactionOneState_def : rarefactionOneState γ U₀ p =
    primToCons1D γ (rarefactionDensity γ U₀.1 (eulerPressureOfCons γ U₀) p)
      (rarefactionOneVelocity γ U₀.1 (velocityOfCons U₀ 0) (eulerPressureOfCons γ U₀) p) p := rfl
theorem rarefactionThreeState_def : rarefactionThreeState γ U₀ p =
    primToCons1D γ (rarefactionDensity γ U₀.1 (eulerPressureOfCons γ U₀) p)
      (rarefactionThreeVelocity γ U₀.1 (velocityOfCons U₀ 0) (eulerPressureOfCons γ U₀) p) p := rfl
theorem riemannInvariantOne_def :
    riemannInvariantOne γ U = velocityOfCons U 0 + 2 * eulerSoundSpeed γ U / (γ - 1) := rfl
theorem riemannInvariantThree_def :
    riemannInvariantThree γ U = velocityOfCons U 0 - 2 * eulerSoundSpeed γ U / (γ - 1) := rfl
theorem isEulerContact1D_def :
    IsEulerContact1D γ U₁ U₂ = (U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
      velocityOfCons U₁ 0 = velocityOfCons U₂ 0 ∧
      eulerPressureOfCons γ U₁ = eulerPressureOfCons γ U₂) := rfl
@[simp, grind =] theorem isEulerContact1D_iff :
    IsEulerContact1D γ U₁ U₂ ↔ U₁ ∈ eulerAdmissibleSet 1 ∧ U₂ ∈ eulerAdmissibleSet 1 ∧
      velocityOfCons U₁ 0 = velocityOfCons U₂ 0 ∧
      eulerPressureOfCons γ U₁ = eulerPressureOfCons γ U₂ := Iff.rfl
end

private lemma rarefactionDensity_pos {γ ρ₀ p₀ p : ℝ} (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hp : 0 < p) :
    0 < rarefactionDensity γ ρ₀ p₀ p := by
  rw [rarefactionDensity_def]; exact mul_pos hρ₀ (Real.rpow_pos_of_pos (div_pos hp hp₀) (1 / γ))

private lemma soundSpeed_rarefactionDensity {γ ρ₀ p₀ p : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hp : 0 < p) :
    Real.sqrt (γ * p / rarefactionDensity γ ρ₀ p₀ p) =
      Real.sqrt (γ * p₀ / ρ₀) * (p / p₀) ^ ((γ - 1) / (2 * γ)) := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ; have hpr : 0 < p / p₀ := div_pos hp hp₀
  have hrad : γ * p / rarefactionDensity γ ρ₀ p₀ p =
      (γ * p₀ / ρ₀) * ((p / p₀) ^ ((γ - 1) / (2 * γ))) ^ 2 := by
    rw [rarefactionDensity_def, ← Real.rpow_natCast ((p / p₀) ^ ((γ - 1) / (2 * γ))) 2,
      ← Real.rpow_mul hpr.le]
    have hexp : (γ - 1) / (2 * γ) * (2 : ℕ) = 1 - 1 / γ := by push_cast; field_simp [hγ0.ne']
    rw [hexp, Real.rpow_sub hpr, Real.rpow_one]
    have hpow_ne : (p / p₀) ^ (1 / γ) ≠ 0 := (Real.rpow_pos_of_pos hpr (1 / γ)).ne'
    field_simp [hρ₀.ne', hp₀.ne', hpow_ne]
  rw [hrad, Real.sqrt_mul (div_pos (mul_pos hγ0 hp₀) hρ₀).le,
    Real.sqrt_sq (Real.rpow_nonneg hpr.le _)]

private lemma idealGasSpecificEntropy_rarefactionDensity {γ ρ₀ p₀ p : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hp : 0 < p) :
    idealGasSpecificEntropy γ (rarefactionDensity γ ρ₀ p₀ p) p =
      idealGasSpecificEntropy γ ρ₀ p₀ := by
  have hγ0 : γ ≠ 0 := (lt_trans zero_lt_one hγ).ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hpr : 0 < p / p₀ := div_pos hp hp₀
  rw [idealGasSpecificEntropy_def, idealGasSpecificEntropy_def, rarefactionDensity_def,
    Real.mul_rpow hρ₀.le (Real.rpow_nonneg hpr.le _), ← Real.rpow_mul hpr.le,
    one_div_mul_cancel hγ0, Real.rpow_one]
  congr 2; have hρg : ρ₀ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ₀ γ).ne'
  field_simp [hγ1, hρg, hp₀.ne']

/-- Physical admissibility of `rarefactionOneState γ U₀ p` for $\gamma > 1$, $\mathbf{U}_0 \in
\mathcal{G}_1$, and $p > 0$. -/
theorem rarefactionOneState_mem_eulerAdmissibleSet {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    rarefactionOneState γ U₀ p ∈ eulerAdmissibleSet 1 := by
  rw [rarefactionOneState_def, primToCons1D_mem_eulerAdmissibleSet_iff hγ]
  exact ⟨rarefactionDensity_pos hU₀.1 (eulerPressureOfCons_pos hγ hU₀) hp, hp⟩

/-- Physical admissibility of `rarefactionThreeState γ U₀ p` for $\gamma > 1$, $\mathbf{U}_0 \in
\mathcal{G}_1$, and $p > 0$. -/
theorem rarefactionThreeState_mem_eulerAdmissibleSet {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    rarefactionThreeState γ U₀ p ∈ eulerAdmissibleSet 1 := by
  rw [rarefactionThreeState_def, primToCons1D_mem_eulerAdmissibleSet_iff hγ]
  exact ⟨rarefactionDensity_pos hU₀.1 (eulerPressureOfCons_pos hγ hU₀) hp, hp⟩

/-- Specific entropy is preserved along the 1-rarefaction curve for $\gamma > 1$,
$\mathbf{U}_0 \in \mathcal{G}_1$, and $p > 0$. -/
theorem idealGasSpecificEntropy_rarefactionOneState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    idealGasSpecificEntropy γ (rarefactionOneState γ U₀ p).1
        (eulerPressureOfCons γ (rarefactionOneState γ U₀ p)) =
      idealGasSpecificEntropy γ U₀.1 (eulerPressureOfCons γ U₀) := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀
  have hρ := (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp).ne'
  rw [rarefactionOneState_def, primToCons1D_fst, eulerPressureOfCons_primToCons1D hγ.ne' hρ]
  exact idealGasSpecificEntropy_rarefactionDensity hγ hU₀.1 hp₀ hp

/-- Specific entropy is preserved along the 3-rarefaction curve for $\gamma > 1$,
$\mathbf{U}_0 \in \mathcal{G}_1$, and $p > 0$. -/
theorem idealGasSpecificEntropy_rarefactionThreeState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    idealGasSpecificEntropy γ (rarefactionThreeState γ U₀ p).1
        (eulerPressureOfCons γ (rarefactionThreeState γ U₀ p)) =
      idealGasSpecificEntropy γ U₀.1 (eulerPressureOfCons γ U₀) := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀
  have hρ := (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp).ne'
  rw [rarefactionThreeState_def, primToCons1D_fst, eulerPressureOfCons_primToCons1D hγ.ne' hρ]
  exact idealGasSpecificEntropy_rarefactionDensity hγ hU₀.1 hp₀ hp

/-- `riemannInvariantOne` is constant along the 1-rarefaction curve. -/
theorem riemannInvariantOne_rarefactionOneState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    riemannInvariantOne γ (rarefactionOneState γ U₀ p) = riemannInvariantOne γ U₀ := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀
  have hρ := (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp).ne'
  rw [riemannInvariantOne_def, rarefactionOneState_def, velocityOfCons_primToCons1D hρ,
    eulerSoundSpeed_primToCons1D hγ.ne' hρ, rarefactionOneVelocity_def,
    soundSpeed_rarefactionDensity hγ hU₀.1 hp₀ hp, riemannInvariantOne_def, eulerSoundSpeed_def]
  ring

/-- `riemannInvariantThree` is constant along the 3-rarefaction curve. -/
theorem riemannInvariantThree_rarefactionThreeState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} {p : ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hp : 0 < p) :
    riemannInvariantThree γ (rarefactionThreeState γ U₀ p) = riemannInvariantThree γ U₀ := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀
  have hρ := (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp).ne'
  rw [riemannInvariantThree_def, rarefactionThreeState_def, velocityOfCons_primToCons1D hρ,
    eulerSoundSpeed_primToCons1D hγ.ne' hρ, rarefactionThreeVelocity_def,
    soundSpeed_rarefactionDensity hγ hU₀.1 hp₀ hp, riemannInvariantThree_def, eulerSoundSpeed_def]
  ring

private lemma soundSpeed_rarefaction_lt {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {p₁ p₂ : ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (h12 : p₁ < p₂) :
    let a := fun p ↦ Real.sqrt (γ * p / rarefactionDensity γ U₀.1 (eulerPressureOfCons γ U₀) p)
    a p₁ < a p₂ := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀; have ha₀ := eulerSoundSpeed_pos hγ hU₀; dsimp only
  rw [soundSpeed_rarefactionDensity hγ hU₀.1 hp₀ hp₁,
    soundSpeed_rarefactionDensity hγ hU₀.1 hp₀ hp₂]
  have ha₀' : 0 < Real.sqrt (γ * eulerPressureOfCons γ U₀ / U₀.1) := by
    simpa [eulerSoundSpeed_def] using ha₀
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_pos hp₁ hp₀).le
    (div_lt_div_of_pos_right h12 hp₀) (div_pos (sub_pos.mpr hγ) (by linarith))) ha₀'

private lemma rarefactionOne_soundSpeed_lt {γ : ℝ} {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    {p₁ p₂ : ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (h12 : p₁ < p₂) :
    eulerSoundSpeed γ (rarefactionOneState γ U₀ p₁) <
      eulerSoundSpeed γ (rarefactionOneState γ U₀ p₂) := by
  have hp₀ := eulerPressureOfCons_pos hγ hU₀
  rw [rarefactionOneState_def, rarefactionOneState_def,
    eulerSoundSpeed_primToCons1D hγ.ne' (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp₁).ne',
    eulerSoundSpeed_primToCons1D hγ.ne' (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp₂).ne']
  exact soundSpeed_rarefaction_lt hγ hU₀ hp₁ hp₂ h12

/-- Genuine nonlinearity along the 1-rarefaction curve: $p \mapsto \lambda_1$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_charSpeedOne_rarefactionOneState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) :
    StrictAntiOn (fun p ↦ eulerCharSpeeds1D γ (rarefactionOneState γ U₀ p) 0) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ h12
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have ha_lt := rarefactionOne_soundSpeed_lt hγ hU₀ hp₁ hp₂ h12
  have hri₁ := riemannInvariantOne_rarefactionOneState hγ hU₀ hp₁
  have hri₂ := riemannInvariantOne_rarefactionOneState hγ hU₀ hp₂
  rw [riemannInvariantOne_def] at hri₁ hri₂
  have h1 : eulerCharSpeeds1D γ (rarefactionOneState γ U₀ p₁) 0 = riemannInvariantOne γ U₀ -
      (γ + 1) / (γ - 1) * eulerSoundSpeed γ (rarefactionOneState γ U₀ p₁) := by
    rw [eulerCharSpeeds1D_zero, ← hri₁]; field_simp [hγ1.ne']; ring
  have h2 : eulerCharSpeeds1D γ (rarefactionOneState γ U₀ p₂) 0 = riemannInvariantOne γ U₀ -
      (γ + 1) / (γ - 1) * eulerSoundSpeed γ (rarefactionOneState γ U₀ p₂) := by
    rw [eulerCharSpeeds1D_zero, ← hri₂]; field_simp [hγ1.ne']; ring
  dsimp only; rw [h1, h2]; have : 0 < (γ + 1) / (γ - 1) := div_pos hγp hγ1; nlinarith

/-- Genuine nonlinearity along the 3-rarefaction curve: $p \mapsto \lambda_3$ is strictly
increasing on $(0, \infty)$. -/
theorem strictMonoOn_charSpeedThree_rarefactionThreeState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) :
    StrictMonoOn (fun p ↦ eulerCharSpeeds1D γ (rarefactionThreeState γ U₀ p) 2) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ h12
  have hp₀ := eulerPressureOfCons_pos hγ hU₀
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ; have hγp : 0 < γ + 1 := by linarith
  have hρ₁ := (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp₁).ne'
  have hρ₂ := (rarefactionDensity_pos (γ := γ) hU₀.1 hp₀ hp₂).ne'
  have ha_lt : eulerSoundSpeed γ (rarefactionThreeState γ U₀ p₁) <
      eulerSoundSpeed γ (rarefactionThreeState γ U₀ p₂) := by
    rw [rarefactionThreeState_def, rarefactionThreeState_def,
      eulerSoundSpeed_primToCons1D hγ.ne' hρ₁, eulerSoundSpeed_primToCons1D hγ.ne' hρ₂]
    exact soundSpeed_rarefaction_lt hγ hU₀ hp₁ hp₂ h12
  have hri₁ := riemannInvariantThree_rarefactionThreeState hγ hU₀ hp₁
  have hri₂ := riemannInvariantThree_rarefactionThreeState hγ hU₀ hp₂
  rw [riemannInvariantThree_def] at hri₁ hri₂
  have h1 : eulerCharSpeeds1D γ (rarefactionThreeState γ U₀ p₁) 2 = riemannInvariantThree γ U₀ +
      (γ + 1) / (γ - 1) * eulerSoundSpeed γ (rarefactionThreeState γ U₀ p₁) := by
    rw [eulerCharSpeeds1D_two, ← hri₁]; field_simp [hγ1.ne']; ring
  have h2 : eulerCharSpeeds1D γ (rarefactionThreeState γ U₀ p₂) 2 = riemannInvariantThree γ U₀ +
      (γ + 1) / (γ - 1) * eulerSoundSpeed γ (rarefactionThreeState γ U₀ p₂) := by
    rw [eulerCharSpeeds1D_two, ← hri₂]; field_simp [hγ1.ne']; ring
  dsimp only; rw [h1, h2]; have : 0 < (γ + 1) / (γ - 1) := div_pos hγp hγ1; nlinarith

/-- Along the 1-rarefaction curve from $\mathbf{U}_0 \in \mathcal{G}_1$ with $w_1(\mathbf{U}_0) >
0$, the signed Mach number is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_eulerMach1D_rarefactionOneState {γ : ℝ}
    {U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hγ : 1 < γ) (hU₀ : U₀ ∈ eulerAdmissibleSet 1) (hw₁ : 0 < riemannInvariantOne γ U₀) :
    StrictAntiOn (fun p ↦ eulerMach1D γ (rarefactionOneState γ U₀ p)) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ h12
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have ha₁ := eulerSoundSpeed_pos hγ (rarefactionOneState_mem_eulerAdmissibleSet hγ hU₀ hp₁)
  have ha₂ := eulerSoundSpeed_pos hγ (rarefactionOneState_mem_eulerAdmissibleSet hγ hU₀ hp₂)
  have ha_lt := rarefactionOne_soundSpeed_lt hγ hU₀ hp₁ hp₂ h12
  have hri₁ := riemannInvariantOne_rarefactionOneState hγ hU₀ hp₁
  have hri₂ := riemannInvariantOne_rarefactionOneState hγ hU₀ hp₂
  rw [riemannInvariantOne_def] at hri₁ hri₂
  have hm₁ : eulerMach1D γ (rarefactionOneState γ U₀ p₁) =
      riemannInvariantOne γ U₀ / eulerSoundSpeed γ (rarefactionOneState γ U₀ p₁) - 2 / (γ - 1) := by
    rw [eulerMach1D_def, ← hri₁]; field_simp [ha₁.ne', hγ1.ne']; ring
  have hm₂ : eulerMach1D γ (rarefactionOneState γ U₀ p₂) =
      riemannInvariantOne γ U₀ / eulerSoundSpeed γ (rarefactionOneState γ U₀ p₂) - 2 / (γ - 1) := by
    rw [eulerMach1D_def, ← hri₂]; field_simp [ha₂.ne', hγ1.ne']; ring
  dsimp only; rw [hm₁, hm₂]; linarith [div_lt_div_of_pos_left hw₁ ha₁ ha_lt]

/-- Every 1D contact discontinuity satisfies `IsEulerRankineHugoniot1D` at the shared velocity
$\sigma = u(\mathbf{U}_1)$. -/
theorem IsEulerContact1D.isEulerRankineHugoniot1D {γ : ℝ}
    {U₁ U₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (h : IsEulerContact1D γ U₁ U₂) :
    IsEulerRankineHugoniot1D γ (velocityOfCons U₁ 0) U₁ U₂ := by
  rcases h with ⟨hU₁, hU₂, hu, hp⟩
  rw [isEulerRankineHugoniot1D_iff, eulerFlux_def, eulerFlux_def]
  have hm₁ : U₁.2.1 0 = U₁.1 * velocityOfCons U₁ 0 := by
    rw [velocityOfCons_apply]; field_simp [hU₁.1.ne']
  have hm₂ : U₂.2.1 0 = U₂.1 * velocityOfCons U₁ 0 := by
    rw [hu, velocityOfCons_apply]; field_simp [hU₂.1.ne']
  have hu₁ : U₁.2.1 0 / U₁.1 = velocityOfCons U₁ 0 := (velocityOfCons_apply U₁ 0).symm
  have hu₂ : U₂.2.1 0 / U₂.1 = velocityOfCons U₁ 0 := by rw [← velocityOfCons_apply U₂ 0, hu]
  refine Prod.ext ?_ (Prod.ext (fin_one_euclid_ext ?_) ?_)
  · change U₂.2.1 0 - U₁.2.1 0 = velocityOfCons U₁ 0 * (U₂.1 - U₁.1); rw [hm₁, hm₂]; ring
  · change ((U₂.2.1 0 / U₂.1) * U₂.2.1 0 + eulerPressureOfCons γ U₂ *
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0)) -
        ((U₁.2.1 0 / U₁.1) * U₁.2.1 0 + eulerPressureOfCons γ U₁ *
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0)) =
      velocityOfCons U₁ 0 * (U₂.2.1 0 - U₁.2.1 0)
    rw [hu₁, hu₂, hp]; ring
  · change (U₂.2.2 + eulerPressureOfCons γ U₂) * (U₂.2.1 0 / U₂.1) -
        (U₁.2.2 + eulerPressureOfCons γ U₁) * (U₁.2.1 0 / U₁.1) =
      velocityOfCons U₁ 0 * (U₂.2.2 - U₁.2.2)
    rw [hu₁, hu₂, hp]; ring

end RarefactionAndContact

/-! ### 5. Domain-Authentic 1D Air ($\gamma = 7 / 5$) Witnesses -/

section AirWitnesses

/-- Concrete supersonic 1D air state ($\gamma = 7/5$, $\rho = 1$, $u = 2$, $p = 5/7$, $a = 1$,
$M = 2$). -/
def sampleAirState1D : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := primToCons1D (7 / 5) 1 2 (5 / 7)

theorem sampleAirState1D_def : sampleAirState1D = primToCons1D (7 / 5) 1 2 (5 / 7) := rfl

/-- `sampleAirState1D` lies in `eulerAdmissibleSet 1` with sound speed $1$ and Mach $2$. -/
theorem sampleAirState1D_mem_eulerAdmissibleSet :
    sampleAirState1D ∈ eulerAdmissibleSet 1 ∧ eulerSoundSpeed (7 / 5) sampleAirState1D = 1 ∧
      eulerMach1D (7 / 5) sampleAirState1D = 2 := by
  rw [sampleAirState1D_def, primToCons1D_mem_eulerAdmissibleSet_iff (by norm_num),
    eulerSoundSpeed_primToCons1D (by norm_num) one_ne_zero,
    eulerMach1D_primToCons1D (by norm_num) one_ne_zero]
  norm_num

private lemma sqrt_air_shock :
    Real.sqrt (((7 / 5 + 1 : ℝ) * (45 / 14) + (7 / 5 - 1) * (5 / 7)) / (2 * 1)) = 2 := by
  rw [show ((7 / 5 + 1 : ℝ) * (45 / 14) + (7 / 5 - 1) * (5 / 7)) / (2 * 1) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Positive air ($\gamma = 7/5$) witness: stationary Mach-2 normal Lax 1-shock with $M_2^2 = 1/3$
and strict mathematical specific entropy drop. -/
theorem isLaxOneShock1D_witness_air :
    let U₂ := shockOneState (7 / 5) sampleAirState1D (45 / 14)
    IsLaxOneShock1D (7 / 5) 0 sampleAirState1D U₂ ∧ eulerMach1D (7 / 5) U₂ ^ 2 = 1 / 3 ∧
      idealGasSpecificEntropy (7 / 5) U₂.1 (eulerPressureOfCons (7 / 5) U₂) <
        idealGasSpecificEntropy (7 / 5) sampleAirState1D.1
          (eulerPressureOfCons (7 / 5) sampleAirState1D) := by
  intro U₂
  have hmem := sampleAirState1D_mem_eulerAdmissibleSet.1
  have hp₀ : eulerPressureOfCons (7 / 5) sampleAirState1D = 5 / 7 := by
    rw [sampleAirState1D_def, eulerPressureOfCons_primToCons1D (by norm_num) one_ne_zero]
  have hσ : shockOneSpeed (7 / 5) sampleAirState1D (45 / 14) = 0 := by
    rw [shockOneSpeed_def, sampleAirState1D_def, primToCons1D_fst,
      velocityOfCons_primToCons1D one_ne_zero,
      eulerPressureOfCons_primToCons1D (by norm_num) one_ne_zero, sqrt_air_shock]; norm_num
  have hlax : IsLaxOneShock1D (7 / 5) 0 sampleAirState1D U₂ := by
    rw [← hσ]; exact isLaxOneShock1D_shockOneState (by norm_num) hmem (by rw [hp₀]; norm_num)
  have hne : sampleAirState1D ≠ U₂ := by
    intro heq; have hp := congrArg (eulerPressureOfCons (7 / 5)) heq
    have hp₂ : eulerPressureOfCons (7 / 5) U₂ = 45 / 14 := by
      dsimp only [U₂]; rw [shockOneState_def, eulerPressureOfCons_primToCons1D (by norm_num)]
      exact (mul_pos hmem.1 (shockDensityRatio_pos (by norm_num) (by rw [hp₀]; norm_num)
        (by norm_num))).ne'
    linarith [hp₀, hp₂]
  have hu₁ : 0 < velocityOfCons sampleAirState1D 0 := by
    rw [sampleAirState1D_def, velocityOfCons_primToCons1D one_ne_zero]; norm_num
  have hM₁ : 1 < eulerMach1D (7 / 5) sampleAirState1D := by
    rw [sampleAirState1D_mem_eulerAdmissibleSet.2.2]; norm_num
  rcases isEulerRankineHugoniot1D_zero_mach_sq (by norm_num) hmem
      (shockOneState_mem_eulerAdmissibleSet (by norm_num) hmem (by norm_num)) hne hu₁ hlax.2.2.1
    with ⟨_, hM₂_sq, _⟩
  have hM₂_third : eulerMach1D (7 / 5) U₂ ^ 2 = 1 / 3 := by
    rw [hM₂_sq, sampleAirState1D_mem_eulerAdmissibleSet.2.2, prandtlMachSq_def]; norm_num
  exact ⟨hlax, hM₂_third, (isEulerRankineHugoniot1D_zero_normalShock_entropy (by norm_num) hmem
    (shockOneState_mem_eulerAdmissibleSet (by norm_num) hmem (by norm_num))
    hne hu₁ hM₁ hlax.2.2.1).2⟩

/-- Positive air ($\gamma = 7/5$) witness: rightward Mach-2 Lax 3-shock from quiescent air. -/
theorem isLaxThreeShock1D_witness_air :
    let U₀ := primToCons1D (7 / 5) 1 0 (5 / 7)
    IsLaxThreeShock1D (7 / 5) 2 (shockThreeState (7 / 5) U₀ (45 / 14)) U₀ := by
  intro U₀
  have hU₀ : U₀ ∈ eulerAdmissibleSet 1 :=
    (primToCons1D_mem_eulerAdmissibleSet_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hp₀ : eulerPressureOfCons (7 / 5) U₀ = 5 / 7 :=
    eulerPressureOfCons_primToCons1D (by norm_num) one_ne_zero
  have hσ : shockThreeSpeed (7 / 5) U₀ (45 / 14) = 2 := by
    rw [shockThreeSpeed_def, primToCons1D_fst, velocityOfCons_primToCons1D one_ne_zero, hp₀,
      sqrt_air_shock]; norm_num
  rw [← hσ]; exact isLaxThreeShock1D_shockThreeState (by norm_num) hU₀ (by rw [hp₀]; norm_num)

/-- Positive air ($\gamma = 7/5$) witness: 1-rarefaction expansion preserving specific entropy and
1-Riemann invariant while strictly increasing $\lambda_1$. -/
theorem rarefactionOneState_witness_air :
    let U₀ := primToCons1D (7 / 5) 1 0 (5 / 7)
    let U₁ := rarefactionOneState (7 / 5) U₀ (5 / 896)
    U₁ ∈ eulerAdmissibleSet 1 ∧ riemannInvariantOne (7 / 5) U₁ = riemannInvariantOne (7 / 5) U₀ ∧
      idealGasSpecificEntropy (7 / 5) U₁.1 (eulerPressureOfCons (7 / 5) U₁) =
        idealGasSpecificEntropy (7 / 5) U₀.1 (eulerPressureOfCons (7 / 5) U₀) ∧
      eulerCharSpeeds1D (7 / 5) U₀ 0 < eulerCharSpeeds1D (7 / 5) U₁ 0 := by
  intro U₀ U₁
  have hU₀ : U₀ ∈ eulerAdmissibleSet 1 :=
    (primToCons1D_mem_eulerAdmissibleSet_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hp₀ : eulerPressureOfCons (7 / 5) U₀ = 5 / 7 :=
    eulerPressureOfCons_primToCons1D (by norm_num) one_ne_zero
  have hlt : eulerCharSpeeds1D (7 / 5) U₀ 0 < eulerCharSpeeds1D (7 / 5) U₁ 0 := by
    have hself : rarefactionOneState (7 / 5) U₀ (5 / 7) = U₀ := by
      rw [rarefactionOneState_def, primToCons1D_fst, hp₀,
        rarefactionDensity_self (by norm_num), rarefactionOneVelocity_self (by norm_num),
        velocityOfCons_primToCons1D one_ne_zero]
    rw [← hself]
    exact strictAntiOn_charSpeedOne_rarefactionOneState (by norm_num) hU₀
      (by norm_num : (0 : ℝ) < 5 / 896) (by norm_num : (0 : ℝ) < 5 / 7) (by norm_num)
  exact ⟨rarefactionOneState_mem_eulerAdmissibleSet (by norm_num) hU₀ (by norm_num),
    riemannInvariantOne_rarefactionOneState (by norm_num) hU₀ (by norm_num),
    idealGasSpecificEntropy_rarefactionOneState (by norm_num) hU₀ (by norm_num), hlt⟩

/-- Positive air ($\gamma = 7/5$) contact discontinuity witness. -/
theorem isEulerContact1D_witness_air :
    let U₂ := primToCons1D (7 / 5) 3 2 (5 / 7)
    IsEulerContact1D (7 / 5) sampleAirState1D U₂ ∧
      IsEulerRankineHugoniot1D (7 / 5) 2 sampleAirState1D U₂ := by
  intro U₂
  have hc : IsEulerContact1D (7 / 5) sampleAirState1D U₂ := by
    rw [isEulerContact1D_iff]
    refine ⟨sampleAirState1D_mem_eulerAdmissibleSet.1,
      (primToCons1D_mem_eulerAdmissibleSet_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩,
      ?_, ?_⟩
    · rw [sampleAirState1D_def, velocityOfCons_primToCons1D one_ne_zero,
        velocityOfCons_primToCons1D (by norm_num : (3 : ℝ) ≠ 0)]
    · rw [sampleAirState1D_def, eulerPressureOfCons_primToCons1D (by norm_num) one_ne_zero,
        eulerPressureOfCons_primToCons1D (by norm_num) (by norm_num : (3 : ℝ) ≠ 0)]
  have hr := hc.isEulerRankineHugoniot1D
  rw [sampleAirState1D_def, velocityOfCons_primToCons1D one_ne_zero] at hr
  exact ⟨hc, hr⟩

/-- Negative witness: reversing the stationary Mach-2 air normal shock violates
`IsLaxOneShock1D`. -/
theorem not_isLaxOneShock1D_reversed_air :
    ¬ IsLaxOneShock1D (7 / 5) 0 (shockOneState (7 / 5) sampleAirState1D (45 / 14))
        sampleAirState1D := by
  intro hrev; have hlax := isLaxOneShock1D_witness_air.1
  rw [isLaxOneShock1D_iff] at hlax hrev; linarith [hlax.2.2.2.2, hrev.2.2.2.1]

/-- Negative witness: the stationary Mach-2 air shock is not a contact discontinuity. -/
theorem not_isEulerContact1D_shock_air :
    ¬ IsEulerContact1D (7 / 5) sampleAirState1D
        (shockOneState (7 / 5) sampleAirState1D (45 / 14)) := by
  intro hc; rw [isEulerContact1D_iff] at hc
  have hmem := sampleAirState1D_mem_eulerAdmissibleSet.1
  have hp₀ : eulerPressureOfCons (7 / 5) sampleAirState1D = 5 / 7 := by
    rw [sampleAirState1D_def, eulerPressureOfCons_primToCons1D (by norm_num) one_ne_zero]
  have hρ : 0 < sampleAirState1D.1 *
      shockDensityRatio (7 / 5) (eulerPressureOfCons (7 / 5) sampleAirState1D) (45 / 14) :=
    mul_pos hmem.1 (shockDensityRatio_pos (by norm_num) (by rw [hp₀]; norm_num) (by norm_num))
  have hp₂ : eulerPressureOfCons (7 / 5) (shockOneState (7 / 5) sampleAirState1D (45 / 14)) =
      45 / 14 := by
    rw [shockOneState_def, eulerPressureOfCons_primToCons1D (by norm_num) hρ.ne']
  linarith [hc.2.2.2, hp₀, hp₂]

end AirWitnesses

end CompressibleEuler
