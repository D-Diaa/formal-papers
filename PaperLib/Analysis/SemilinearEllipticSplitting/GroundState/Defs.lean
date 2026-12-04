module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Energy

/-!
# Autonomous Ground-State Configurations and Mass-Subcritical Rescaling Definitions

Autonomous radial positive ground-state configurations
$(w, w_{\mathrm{rad}}, m, \lambda_\infty, c_1)$ for the translation-invariant focusing nonlinear
Schrödinger equation $-\Delta w + \lambda_\infty w = |w|^{p-2} w$ on $\mathbb{R}^N$, together with
the mass-subcritical rescaled family ($w_{k\rho^2}$, $w_{k\rho^2,\mathrm{rad}}$, $m_{k\rho^2}$,
$\lambda_{k\rho^2}$, $c_k$) and its definitional and normalization APIs.

## Main declarations

* `TauCeti.IsAutonomousGroundStateAt`: autonomous radial positive ground-state configuration
  $(w, w_{\mathrm{rad}}, m, \lambda_\infty, c_1)$ at exponent $p$ and mass $\rho$ on
  $\mathbb{R}^N$.
* `TauCeti.rescaledGroundState`, `TauCeti.rescaledGroundStateRad`,
  `TauCeti.rescaledGroundStateEnergy`, `TauCeti.rescaledGroundStateFreq`,
  `TauCeti.rescaledYukawaPrefactor`: mass-subcritical rescaled ground-state family and its radial
  profile, energy, frequency, and Yukawa prefactor, with `_def`, `_one`, and a.e. value lemmas.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Autonomous radial ground-state configurations and mass-subcritical rescaling -/

section GroundStateConfig

/-- Autonomous radial positive ground-state configuration
$(w, w_{\mathrm{rad}}, m, \lambda_\infty, c_1)$ at exponent $p$ and mass $\rho$ on
$\mathbb{R}^N$. -/
def IsAutonomousGroundStateAt {N : ℕ} (p ρ : ℝ) (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ)
    (m lam_inf c₁ : ℝ) : Prop :=
  (w ∈ massSphere ⊤Ω[N] ρ ∧ IsAutonomousLimitSol p lam_inf w ∧ 0 < lam_inf ∧ 0 < c₁) ∧
  (BddBelow (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
    m = autonomousEnergy ⊤Ω[N] p w ∧
    m = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
    m < 0 ∧
    ∀ u ∈ massSphere ⊤Ω[N] ρ, autonomousEnergy ⊤Ω[N] p u = m →
      ∃ y : ℝ^[N], u = W1p0.translateUniv y w ∨ u = -W1p0.translateUniv y w) ∧
  (ContDiff ℝ 2 w_rad ∧
    ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) ∧
    (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
    StrictAntiOn w_rad (Ici 0) ∧
    ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
    ((W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      ∇ (fun x : ℝ^[N] ↦ w_rad ‖x‖))) ∧
  (Tendsto (fun r : ℝ ↦ w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
      atTop (𝓝 c₁) ∧
    Tendsto (fun r : ℝ ↦ deriv w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
      atTop (𝓝 (-c₁ * √lam_inf)))

/-- Definitional equality for `TauCeti.IsAutonomousGroundStateAt`. -/
theorem isAutonomousGroundStateAt_def {N : ℕ} (p ρ : ℝ) (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ)
    (m lam_inf c₁ : ℝ) :
    IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ =
      ((w ∈ massSphere ⊤Ω[N] ρ ∧ IsAutonomousLimitSol p lam_inf w ∧ 0 < lam_inf ∧ 0 < c₁) ∧
      (BddBelow (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
        m = autonomousEnergy ⊤Ω[N] p w ∧
        m = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
        m < 0 ∧
        ∀ u ∈ massSphere ⊤Ω[N] ρ, autonomousEnergy ⊤Ω[N] p u = m →
          ∃ y : ℝ^[N], u = W1p0.translateUniv y w ∨ u = -W1p0.translateUniv y w) ∧
      (ContDiff ℝ 2 w_rad ∧
        ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) ∧
        (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
        StrictAntiOn w_rad (Ici 0) ∧
        ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
        ((W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
          ∇ (fun x : ℝ^[N] ↦ w_rad ‖x‖))) ∧
      (Tendsto (fun r : ℝ ↦ w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
          atTop (𝓝 c₁) ∧
        Tendsto (fun r : ℝ ↦ deriv w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
          atTop (𝓝 (-c₁ * √lam_inf)))) := by
  rfl

/-- Characterization of an autonomous radial positive ground-state configuration
`TauCeti.IsAutonomousGroundStateAt`. -/
@[grind =]
theorem isAutonomousGroundStateAt_iff {N : ℕ} {p ρ : ℝ} {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    {m lam_inf c₁ : ℝ} :
    IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ ↔
      (w ∈ massSphere ⊤Ω[N] ρ ∧ IsAutonomousLimitSol p lam_inf w ∧ 0 < lam_inf ∧ 0 < c₁) ∧
      (BddBelow (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
        m = autonomousEnergy ⊤Ω[N] p w ∧
        m = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
        m < 0 ∧
        ∀ u ∈ massSphere ⊤Ω[N] ρ, autonomousEnergy ⊤Ω[N] p u = m →
          ∃ y : ℝ^[N], u = W1p0.translateUniv y w ∨ u = -W1p0.translateUniv y w) ∧
      (ContDiff ℝ 2 w_rad ∧
        ContDiff ℝ 2 (fun x : ℝ^[N] ↦ w_rad ‖x‖) ∧
        (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
        StrictAntiOn w_rad (Ici 0) ∧
        ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
        ((W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
          ∇ (fun x : ℝ^[N] ↦ w_rad ‖x‖))) ∧
      (Tendsto (fun r : ℝ ↦ w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
          atTop (𝓝 c₁) ∧
        Tendsto (fun r : ℝ ↦ deriv w_rad r * Real.exp (√lam_inf * r) * r ^ (((N : ℝ) - 1) / 2))
          atTop (𝓝 (-c₁ * √lam_inf))) := by
  rfl

/-- Mass-rescaled ground state $w_{k\rho^2} = k^{s(N,p)/(p-2)} D_{k^{s(N,p)/2}} w$ for $k > 0$,
and $0$ for $k \le 0$. -/
def rescaledGroundState {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) (k : ℝ) : H₀¹(⊤Ω[N]) :=
  if hk : 0 < k then
    (k ^ (massSubcriticalScaleExp N p / (p - 2))) •
      W1p0.dilateUniv (N := N) (k ^ (massSubcriticalScaleExp N p / 2))
        (Real.rpow_pos_of_pos hk _) w
  else 0

/-- Definitional equality for `TauCeti.rescaledGroundState`. -/
theorem rescaledGroundState_def {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) (k : ℝ) :
    rescaledGroundState p w k =
      if hk : 0 < k then
        (k ^ (massSubcriticalScaleExp N p / (p - 2))) •
          W1p0.dilateUniv (N := N) (k ^ (massSubcriticalScaleExp N p / 2))
            (Real.rpow_pos_of_pos hk _) w
      else 0 := by
  rfl

/-- For $k \le 0$, the mass-rescaled ground state vanishes. -/
theorem rescaledGroundState_of_nonpos {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) {k : ℝ} (hk : k ≤ 0) :
    rescaledGroundState p w k = 0 := by
  rw [rescaledGroundState_def, dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)]

/-- At $k = 0$, the mass-rescaled ground state is $0$. -/
@[grind =]
theorem rescaledGroundState_zero {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) :
    rescaledGroundState p w 0 = 0 :=
  rescaledGroundState_of_nonpos p w le_rfl

private lemma rescaledGroundState_of_pos {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) {k : ℝ} (hk : 0 < k) :
    rescaledGroundState p w k =
      (k ^ (massSubcriticalScaleExp N p / (p - 2))) •
        W1p0.dilateUniv (N := N) (k ^ (massSubcriticalScaleExp N p / 2))
          (Real.rpow_pos_of_pos hk _) w := by
  exact (rescaledGroundState_def p w k).trans (dite_eq_left hk)

/-- Almost-everywhere value formula for `rescaledGroundState` at $k > 0$. -/
theorem value_rescaledGroundState_ae {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) {k : ℝ} (hk : 0 < k) :
    (W1p.value (rescaledGroundState p w k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ k ^ (massSubcriticalScaleExp N p / (p - 2)) *
        W1p.value (w : H¹(⊤Ω[N])) ((k ^ (massSubcriticalScaleExp N p / 2)) • x) := by
  rw [rescaledGroundState_of_pos p w hk]
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht w
  have hsmul := W1p.value_smul_ae c (v : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
  have hdil := W1p0.value_dilateUniv_ae (N := N) t ht w
  filter_upwards [hsmul, hdil] with x hx1 hx2
  change W1p.value (c • (v : H¹(⊤Ω[N]))) x = c * W1p.value (w : H¹(⊤Ω[N])) (t • x)
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- At $k = 1$, the mass-rescaled ground state equals $w$. -/
@[grind =]
theorem rescaledGroundState_one {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) :
    rescaledGroundState p w 1 = w := by
  refine W1p0.ext_value (mu := volume) (Omega := ⊤Ω[N]) (p := 2) (Lp.ext ?_)
  have hval : (W1p.value (rescaledGroundState p w 1 : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) := by
    have hc : (1 : ℝ) ^ (massSubcriticalScaleExp N p / (p - 2)) = 1 := Real.one_rpow _
    have ht : (1 : ℝ) ^ (massSubcriticalScaleExp N p / 2) = 1 := Real.one_rpow _
    exact (value_rescaledGroundState_ae p w zero_lt_one).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, hc, ht, one_mul, one_smul]
  simpa only [Opens.coe_top, Measure.restrict_univ] using hval

/-- Mass-rescaled radial profile $w_{k\rho^2,\mathrm{rad}}(r) =
k^{s(N,p)/(p-2)} w_{\mathrm{rad}}(k^{s(N,p)/2} r)$. -/
def rescaledGroundStateRad (N : ℕ) (p : ℝ) (w_rad : ℝ → ℝ) (k r : ℝ) : ℝ :=
  k ^ (massSubcriticalScaleExp N p / (p - 2)) *
    w_rad (k ^ (massSubcriticalScaleExp N p / 2) * r)

/-- Definitional equality for `TauCeti.rescaledGroundStateRad`. -/
theorem rescaledGroundStateRad_def (N : ℕ) (p : ℝ) (w_rad : ℝ → ℝ) (k r : ℝ) :
    rescaledGroundStateRad N p w_rad k r =
      k ^ (massSubcriticalScaleExp N p / (p - 2)) *
        w_rad (k ^ (massSubcriticalScaleExp N p / 2) * r) := by
  rfl

/-- At $k = 1$, the mass-rescaled radial profile equals $w_{\mathrm{rad}}(r)$. -/
@[simp, grind =]
theorem rescaledGroundStateRad_one (N : ℕ) (p : ℝ) (w_rad : ℝ → ℝ) (r : ℝ) :
    rescaledGroundStateRad N p w_rad 1 r = w_rad r := by
  simp [rescaledGroundStateRad_def]

/-- Mass-rescaled ground-state energy $m_{k\rho^2} = k^{1 + s(N,p)} m$. -/
def rescaledGroundStateEnergy (N : ℕ) (p m k : ℝ) : ℝ :=
  k ^ (1 + massSubcriticalScaleExp N p) * m

/-- Definitional equality for `TauCeti.rescaledGroundStateEnergy`. -/
theorem rescaledGroundStateEnergy_def (N : ℕ) (p m k : ℝ) :
    rescaledGroundStateEnergy N p m k = k ^ (1 + massSubcriticalScaleExp N p) * m := by
  rfl

/-- At $k = 1$, the mass-rescaled ground-state energy equals $m$. -/
@[simp, grind =]
theorem rescaledGroundStateEnergy_one (N : ℕ) (p m : ℝ) :
    rescaledGroundStateEnergy N p m 1 = m := by
  simp [rescaledGroundStateEnergy_def]

/-- Mass-rescaled ground-state frequency $\lambda_{k\rho^2} = k^{s(N,p)} \lambda_\infty$. -/
def rescaledGroundStateFreq (N : ℕ) (p lam_inf k : ℝ) : ℝ :=
  k ^ massSubcriticalScaleExp N p * lam_inf

/-- Definitional equality for `TauCeti.rescaledGroundStateFreq`. -/
theorem rescaledGroundStateFreq_def (N : ℕ) (p lam_inf k : ℝ) :
    rescaledGroundStateFreq N p lam_inf k = k ^ massSubcriticalScaleExp N p * lam_inf := by
  rfl

/-- At $k = 1$, the mass-rescaled ground-state frequency equals $\lambda_\infty$. -/
@[simp, grind =]
theorem rescaledGroundStateFreq_one (N : ℕ) (p lam_inf : ℝ) :
    rescaledGroundStateFreq N p lam_inf 1 = lam_inf := by
  simp [rescaledGroundStateFreq_def]

/-- Mass-rescaled Yukawa prefactor
$c_k = c_1 k^{s(N,p)(1/(p-2) - (N-1)/4)}$. -/
def rescaledYukawaPrefactor (N : ℕ) (p c₁ k : ℝ) : ℝ :=
  c₁ * k ^ (massSubcriticalScaleExp N p * (1 / (p - 2) - ((N : ℝ) - 1) / 4))

/-- Definitional equality for `TauCeti.rescaledYukawaPrefactor`. -/
theorem rescaledYukawaPrefactor_def (N : ℕ) (p c₁ k : ℝ) :
    rescaledYukawaPrefactor N p c₁ k =
      c₁ * k ^ (massSubcriticalScaleExp N p * (1 / (p - 2) - ((N : ℝ) - 1) / 4)) := by
  rfl

/-- At $k = 1$, the mass-rescaled Yukawa prefactor equals $c_1$. -/
@[simp, grind =]
theorem rescaledYukawaPrefactor_one (N : ℕ) (p c₁ : ℝ) :
    rescaledYukawaPrefactor N p c₁ 1 = c₁ := by
  simp [rescaledYukawaPrefactor_def]

end GroundStateConfig

end TauCeti
