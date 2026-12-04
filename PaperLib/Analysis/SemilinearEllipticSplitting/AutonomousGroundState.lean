module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs
public import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevNehari
public import PaperLib.Analysis.Sobolev.CoordRegularity

import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevVirial
import PaperLib.Analysis.SemilinearEllipticSplitting.UniqueContinuation
import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof
import PaperLib.Analysis.SemilinearEllipticSplitting.YukawaAsymptotics

/-!
# Autonomous Whole-Space Focusing NLS Theorems and Unconditional Corollaries

Unconditional theorems under standard Lean axioms for the translation-invariant focusing nonlinear
Schrödinger equation $-\Delta w + \lambda w = |w|^{p-2} w$ on $\mathbb{R}^N$ — Berestycki--Lions /
Cazenave--Lions mass-constrained radial positive ground states with exact Yukawa asymptotics, Kwong
fixed-frequency positive radial uniqueness and Nehari action minimization, the whole-space Pohozaev
virial identity, and Esteban--Lions directional monotonicity nonexistence — together with their
standard corollaries.

## Main declarations

* `TauCeti.berestyckiLions_massGroundState`: mass-subcritical existence, orbital uniqueness, radial
  monotonicity, and exact Yukawa decay of autonomous ground states on $S_\rho(\mathbb{R}^N)$.
* `TauCeti.kwong_fixedFreq_uniqueness`: energy-subcritical existence, radial strict monotonicity,
  positive orbital uniqueness, and Nehari action minimization at fixed frequency $\lambda > 0$.
* `TauCeti.pohozaev_wholeSpace_identity`: energy-subcritical whole-space Pohozaev virial identity
  for every autonomous weak solution $v \in H^1(\mathbb{R}^N)$.
* `TauCeti.estebanLions_monotone_nonexistence`: Esteban--Lions directional monotonicity
  nonexistence for $-\Delta u + \lambda u - V u = |u|^{p-2} u$ on $\mathbb{R}^N$.
* `TauCeti.estebanLions_monotone_nonexistence_of_nonpos`: sign-dual Esteban--Lions nonexistence
  for $-\Delta u + \lambda u + V u = |u|^{p-2} u$ when $\partial_\nu V \le 0$ a.e.
* `TauCeti.not_isAutonomousGroundStateAt_of_nonpos`: frequency-positivity separation for
  autonomous ground-state configurations.
* `TauCeti.autonomousLimitSol_eq_zero_of_nonpos_freq`: nonpositive-frequency vanishing ($v = 0$)
  for every energy-subcritical autonomous whole-space weak solution at $\lambda \le 0$.
* `TauCeti.exists_massSphere_strict_lowerBound`,
  `TauCeti.exists_fixedFreq_nehari_action_lowerBound`: unconditional constrained mass-sphere lower
  bounds with strict non-attainment and fixed-frequency Nehari action identities and lower bounds.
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

/-! ### Canonical autonomous whole-space focusing NLS theorems -/

section AutonomousMegatheorems

/-- **Mass-constrained autonomous ground states** (Berestycki--Lions 1983, *Arch. Ration. Mech.
Anal.* 82, 313--345; Cazenave--Lions 1982, *Comm. Math. Phys.* 85, 549--561; Kwong 1989,
*Arch. Ration. Mech. Anal.* 105, 243--266): for every mass-subcritical pair $(N, p)$ and mass
$\rho > 0$, there exists an autonomous radial positive ground-state configuration
$(w, w_{\mathrm{rad}}, m, \lambda_\infty, c_1)$ at $(p, \rho)$ on $\mathbb{R}^N$. -/
theorem berestyckiLions_massGroundState {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (m lam_inf c₁ : ℝ),
      IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ :=
  berestyckiLions_massGroundState_proof hp hρ

/-- **Kwong fixed-frequency uniqueness and Nehari minimization** (Gidas--Ni--Nirenberg 1981,
*Adv. Math. Suppl. Stud.* 7A, 369--402; Berestycki--Lions 1983; Kwong 1989, *Arch. Ration. Mech.
Anal.* 105, 243--266): for every energy-subcritical pair $(N, p)$ and frequency $\lambda > 0$,
$-\Delta w + \lambda w = |w|^{p-2} w$ on $\mathbb{R}^N$ admits a nonzero strictly decreasing
positive $C^2$ radial solution $w \in H^1(\mathbb{R}^N)$ that is unique up to spatial translation
among nonzero a.e.-nonnegative autonomous solutions and minimizes the autonomous action
$E_{\lambda,\infty}$ over the Nehari manifold $\mathcal{N}_{\lambda,\infty}(\mathbb{R}^N)$
uniquely up to sign and translation. -/
theorem kwong_fixedFreq_uniqueness {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      w ≠ 0 ∧
      ContDiff ℝ 2 w_rad ∧
      IsAutonomousLimitSol p lam w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      (∀ v : H₀¹(⊤Ω[N]), v ≠ 0 →
        (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v : H¹(⊤Ω[N])) x) →
        IsAutonomousLimitSol p lam v →
        ∃ y : ℝ^[N], v = W1p0.translateUniv y w) ∧
      (∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
        autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v ∧
        (autonomousAction ⊤Ω[N] p lam v = autonomousAction ⊤Ω[N] p lam w ↔
          ∃ y : ℝ^[N], v = W1p0.translateUniv y w ∨ v = -W1p0.translateUniv y w)) :=
  kwong_fixedFreq_uniqueness_proof hp hlam

/-- **Whole-space Pohozaev virial identity** (Pohozaev 1965, *Soviet Math. Dokl.* 6, 1408--1411;
Berestycki--Lions 1983, *Arch. Ration. Mech. Anal.* 82, 313--345): for every energy-subcritical
pair $(N, p)$, every $\lambda \in \mathbb{R}$, and every autonomous whole-space weak solution
$v \in H^1(\mathbb{R}^N)$ of $-\Delta v + \lambda v = |v|^{p-2} v$,
$\frac{N - 2}{2} \|\nabla v\|_{L^2(\mathbb{R}^N)}^2
+ \frac{N}{2} \lambda \|v\|_{L^2(\mathbb{R}^N)}^2
= \frac{N}{p} \int_{\mathbb{R}^N} |v(x)|^p \, dx$. -/
theorem pohozaev_wholeSpace_identity {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) {v : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam v) :
    (((N : ℝ) - 2) / 2) * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 +
      ((N : ℝ) / 2) * lam * ‖W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 =
    ((N : ℝ) / p) * ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p :=
  pohozaev_wholeSpace_identity_proof hp hsol

/-- **Esteban--Lions directional monotonicity nonexistence** (Esteban--Lions 1982, *Proc. Roy. Soc.
Edinburgh Sect. A* 93, 1--14; Jerison--Kenig 1985, *Ann. of Math.* 121, 463--494): for every
energy-subcritical pair $(N, p)$, $\rho > 0$, $\lambda \in \mathbb{R}$, $\nu \in \mathbb{R}^N
\setminus \{0\}$, $\ell \ge \max(1, N / 2)$ ($\ell \ne 1$ when $N = 2$), and
$V \in L^\infty(\mathbb{R}^N)$ with weak directional derivative $\partial_\nu V = d_V \in
L^\ell(\mathbb{R}^N)$ satisfying $d_V \ge 0$ a.e. and $d_V \not\equiv 0$ a.e., the equation
$-\Delta u + \lambda u - V u = |u|^{p-2} u$ admits no weak solution $u \in S_\rho(\mathbb{R}^N)$
possessing a $C^1 \cap H^2$ coordinate representative. -/
theorem estebanLions_monotone_nonexistence {N : ℕ} {p ρ lam : ℝ}
    {ν : ℝ^[N]} {ℓ : ℝ≥0∞} {V d_V : ℝ^[N] → ℝ}
    (hp : IsEnergySubcritical N p) (hρ : 0 < ρ) (hν : ν ≠ 0)
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1)
    (hV : MemLp V ⊤ volume) (hdV : MemLp d_V ℓ volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν)
    (hnonneg : ∀ᵐ x : ℝ^[N], 0 ≤ d_V x) (hne : ¬(d_V =ᵐ[volume] 0))
    {u : H₀¹(⊤Ω[N])} (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_reg : PaperLib.Sobolev.HasC1H2CoordRep u) :
    ¬ IsWeakSchrodingerSol ⊤Ω[N] p lam (-V) u := by
  have hinv_pos : 0 < ‖ν‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hν)
  have hwd' : HasWeakLineDerivOn volume ⊤Ω[N] V (‖ν‖⁻¹ • d_V) (‖ν‖⁻¹ • ν) :=
    hwd.smul_direction ‖ν‖⁻¹
  have hdV' : MemLp (‖ν‖⁻¹ • d_V) ℓ volume := hdV.const_smul ‖ν‖⁻¹
  have hnonneg' : ∀ᵐ x : ℝ^[N], 0 ≤ (‖ν‖⁻¹ • d_V) x :=
    hnonneg.mono fun x hx ↦ mul_nonneg hinv_pos.le hx
  have hne' : ¬((‖ν‖⁻¹ • d_V) =ᵐ[volume] 0) := fun h ↦ hne <| h.mono fun x hx ↦ by
    have hx' : ‖ν‖⁻¹ * d_V x = 0 := hx
    exact (mul_eq_zero.mp hx').resolve_left hinv_pos.ne'
  exact estebanLions_monotone_nonexistence_proof hp hρ hℓ hℓ2 hV hdV' hwd' hnonneg' hne'
    hu_sph hu_reg

end AutonomousMegatheorems

/-! ### Standard corollaries of the autonomous whole-space theorems -/

section AutonomousCorollaries

/-- Sign-dual Esteban--Lions nonexistence for $-\Delta u + \lambda u + V u = |u|^{p-2} u$ on
$\mathbb{R}^N$ when $\partial_\nu V = d_V \le 0$ a.e. and $d_V$ does not vanish a.e. -/
theorem estebanLions_monotone_nonexistence_of_nonpos {N : ℕ} {p ρ lam : ℝ}
    {ν : ℝ^[N]} {ℓ : ℝ≥0∞} {V d_V : ℝ^[N] → ℝ}
    (hp : IsEnergySubcritical N p) (hρ : 0 < ρ) (hν : ν ≠ 0)
    (hℓ : max (1 : ℝ≥0∞) (ENNReal.ofReal ((N : ℝ) / 2)) ≤ ℓ) (hℓ2 : N = 2 → ℓ ≠ 1)
    (hV : MemLp V ⊤ volume) (hdV : MemLp d_V ℓ volume)
    (hwd : HasWeakLineDerivOn volume ⊤Ω[N] V d_V ν)
    (hnonpos : ∀ᵐ x : ℝ^[N], d_V x ≤ 0) (hne : ¬(d_V =ᵐ[volume] 0))
    {u : H₀¹(⊤Ω[N])} (hu_sph : u ∈ massSphere ⊤Ω[N] ρ)
    (hu_reg : PaperLib.Sobolev.HasC1H2CoordRep u) :
    ¬ IsWeakSchrodingerSol ⊤Ω[N] p lam V u := by
  have hnonneg : ∀ᵐ x : ℝ^[N], 0 ≤ (-d_V) x :=
    hnonpos.mono fun x hx ↦ neg_nonneg.mpr hx
  have hneg_ne : ¬((-d_V) =ᵐ[volume] 0) := by
    intro h0
    apply hne
    filter_upwards [h0] with x hx
    simpa only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] using hx
  have h := estebanLions_monotone_nonexistence (lam := lam) hp hρ hν hℓ hℓ2 hV.neg hdV.neg hwd.neg
    hnonneg hneg_ne hu_sph hu_reg
  rwa [neg_neg] at h

/-- Frequency-positivity separation: no tuple with $\lambda_\infty \le 0$ is an autonomous radial
positive ground-state configuration. -/
theorem not_isAutonomousGroundStateAt_of_nonpos {N : ℕ} {p ρ : ℝ} {w : H₀¹(⊤Ω[N])}
    {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ} (hlam : lam_inf ≤ 0) :
    ¬ IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ :=
  fun h ↦ not_lt_of_ge hlam (isAutonomousGroundStateAt_iff.mp h).1.2.2.1

private lemma two_mul_dim_sub_mul_pos {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) :
    0 < 2 * (N : ℝ) - ((N : ℝ) - 2) * p := by
  obtain ⟨hN, hp2, hN3⟩ := isEnergySubcritical_iff.mp hp
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases h3 : 3 ≤ N
  · have hlt := hN3 h3
    rw [sobolevCriticalExp_def] at hlt
    have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr h3
      linarith
    have hmul := (lt_div_iff₀ hN2_pos).mp hlt
    linarith
  · have hle : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
    nlinarith

private lemma pohozaev_nehari_nonpos_zero_grad {N : ℕ} {p lam G M Ip : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : lam ≤ 0) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hneh : G + lam * M = Ip)
    (hpoh : (((N : ℝ) - 2) / 2) * G + ((N : ℝ) / 2) * lam * M = ((N : ℝ) / p) * Ip) :
    G = 0 ∧ Ip ≤ 0 := by
  obtain ⟨hN, hp2, _⟩ := isEnergySubcritical_iff.mp hp
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcoeff_pos : 0 < 2 * (N : ℝ) - ((N : ℝ) - 2) * p := two_mul_dim_sub_mul_pos hp
  have hcomb : (2 * (N : ℝ) - ((N : ℝ) - 2) * p) * G +
      (N : ℝ) * (p - 2) * (-lam) * M = 0 := by
    have hpoh' : 2 * p * ((((N : ℝ) - 2) / 2) * G + ((N : ℝ) / 2) * lam * M) =
        2 * (N : ℝ) * Ip := by
      have hmul := congrArg (2 * p * ·) hpoh
      have hrhs : 2 * p * (((N : ℝ) / p) * Ip) = 2 * (N : ℝ) * Ip := by
        field_simp [hp0]
      exact hmul.trans hrhs
    rw [← hneh] at hpoh'
    linarith
  have hterm1 : 0 ≤ (2 * (N : ℝ) - ((N : ℝ) - 2) * p) * G := mul_nonneg hcoeff_pos.le hG
  have hterm2 : 0 ≤ (N : ℝ) * (p - 2) * (-lam) * M := by
    have hp_sub : 0 ≤ p - 2 := by linarith
    have hneg_lam : 0 ≤ -lam := by linarith
    positivity
  have hprod0 : (2 * (N : ℝ) - ((N : ℝ) - 2) * p) * G = 0 := by linarith
  have hG0 : G = 0 := (mul_eq_zero.mp hprod0).resolve_left hcoeff_pos.ne'
  refine ⟨hG0, ?_⟩
  have hlamM : lam * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hM
  linarith

/-- Nonpositive-frequency vanishing: for every energy-subcritical pair $(N, p)$ and $\lambda \le 0$,
the only autonomous whole-space weak solution $v \in H^1(\mathbb{R}^N)$ of
$-\Delta v + \lambda v = |v|^{p-2} v$ is $v = 0$. -/
theorem autonomousLimitSol_eq_zero_of_nonpos_freq {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : lam ≤ 0) {v : H₀¹(⊤Ω[N])}
    (hsol : IsAutonomousLimitSol p lam v) :
    v = 0 := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := zero_lt_two.trans hp2
  obtain ⟨_, hint, hneh⟩ := (isAutonomousLimitSol_iff.mp hsol).nehari_eq hp2
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at hneh
  have hpoh := pohozaev_wholeSpace_identity hp hsol
  have hIp_le : (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) ≤ 0 :=
    (pohozaev_nehari_nonpos_zero_grad hp hlam (sq_nonneg _) (sq_nonneg _) hneh hpoh).2
  have hnonneg : ∀ x : ℝ^[N], 0 ≤ |W1p.value (v : H¹(⊤Ω[N])) x| ^ p :=
    fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hIp_ge : 0 ≤ ∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p :=
    integral_nonneg hnonneg
  have hIp_zero : (∫ x : ℝ^[N], |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) = 0 :=
    le_antisymm hIp_le hIp_ge
  have hint_vol : Integrable (fun x : ℝ^[N] ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hint
  have hae_pow : (fun x : ℝ^[N] ↦ |W1p.value (v : H¹(⊤Ω[N])) x| ^ p) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnonneg) hint_vol).mp hIp_zero
  have hae_val : (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume.restrict ⊤Ω[N]]
      (W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) := by
    have hz : (W1p.value ((0 : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
      rw [Submodule.coe_zero, W1p.value_zero]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.coeFn_zero ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))
    simp only [Opens.coe_top, Measure.restrict_univ]
    filter_upwards [hae_pow, hz] with x hxp hxz
    change |W1p.value (v : H¹(⊤Ω[N])) x| ^ p = 0 at hxp
    have habs : |W1p.value (v : H¹(⊤Ω[N])) x| = 0 :=
      (Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hxp
    rw [abs_eq_zero.mp habs, hxz, Pi.zero_apply]
  exact W1p0.ext_value (mu := volume) (p := 2) (Lp.ext hae_val)

/-- Unconditional constrained mass-sphere ground-state lower bound and strict non-attainment: for
every mass-subcritical pair $(N, p)$ and mass $\rho > 0$, there exists an autonomous ground-state
configuration $(w, w_{\mathrm{rad}}, m, \lambda_\infty, c_1)$ at $(p, \rho)$ with
$m = E_\infty(w) = \inf_{S_\rho(\mathbb{R}^N)} E_\infty < 0$ such that on every open domain
$\Omega \subseteq \mathbb{R}^N$ and for every potential $V \ge 0$ a.e. on $\Omega$, one has
$m \le E(u)$ for every $u \in S_\rho(\Omega)$, and whenever
$\mathcal{L}^N(\mathbb{R}^N \setminus \Omega) > 0$ or $V$ does not vanish a.e. on $\Omega$, every
$u \in S_\rho(\Omega)$ with $V u^2 \in L^1(\Omega)$ satisfies $m < E(u)$ and no such $u$ attains
$E(u) = m$. -/
theorem exists_massSphere_strict_lowerBound {N : ℕ} {p ρ : ℝ}
    (hp : IsMassSubcritical N p) (hρ : 0 < ρ) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ) (m lam_inf c₁ : ℝ),
      IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁ ∧
      m = sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] ρ) ∧
      m < 0 ∧
      ∀ {Omega : Opens ℝ^[N]} {V : ℝ^[N] → ℝ},
        (∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) →
        (∀ u ∈ massSphere Omega ρ, m ≤ schrodingerEnergy Omega p V u) ∧
        ((0 < volume (Omega : Set ℝ^[N])ᶜ ∨ ¬(V =ᵐ[volume.restrict Omega] 0)) →
          (∀ u ∈ massSphere Omega ρ,
            Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) →
            m < schrodingerEnergy Omega p V u) ∧
          ¬ ∃ u : H₀¹(Omega), u ∈ massSphere Omega ρ ∧
            Integrable (fun x ↦ V x * (W1p.value (u : H¹(Omega)) x) ^ 2) (volume.restrict Omega) ∧
            schrodingerEnergy Omega p V u = m) := by
  obtain ⟨w, w_rad, m, lam_inf, c₁, hw⟩ := berestyckiLions_massGroundState hp hρ
  have hp0 : 0 < p := zero_lt_two.trans (isMassSubcritical_iff.mp hp).2.1
  refine ⟨w, w_rad, m, lam_inf, c₁, hw, (isAutonomousGroundStateAt_iff.mp hw).2.1.2.2.1,
    (isAutonomousGroundStateAt_iff.mp hw).2.1.2.2.2.1, fun {Omega V} hV ↦ ?_⟩
  exact ⟨fun u hu ↦ hw.le_schrodingerEnergy_of_mem_massSphere hp0 hV hu,
    fun hstrict ↦
      ⟨fun u hu hVu_int ↦ hw.lt_schrodingerEnergy_of_mem_massSphere hp0 hV hu hVu_int hstrict,
        hw.not_exists_massSphere_minimizer hp0 hV hstrict⟩⟩

private lemma autonomousAction_pos_of_isAutonomousLimitSol {N : ℕ} {p lam : ℝ}
    (hp : 2 < p) (hlam : 0 < lam) {w : H₀¹(⊤Ω[N])}
    (hw_ne : w ≠ 0) (hw_sol : IsAutonomousLimitSol p lam w) :
    0 < autonomousAction ⊤Ω[N] p lam w := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  obtain ⟨_, _, hneh⟩ := (isAutonomousLimitSol_iff.mp hw_sol).nehari_eq hp
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at hneh
  have hval_ne : W1p.value (w : H¹(⊤Ω[N])) ≠ 0 := fun h0 ↦ hw_ne <|
    W1p0.ext_value (mu := volume) (p := 2) (by rwa [Submodule.coe_zero, W1p.value_zero])
  have hA_pos : 0 < ‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 +
      lam * ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hlam (pow_pos (norm_pos_iff.mpr hval_ne) 2))
  have hact : autonomousAction ⊤Ω[N] p lam w =
      ((p - 2) / (2 * p)) *
        (‖W1p.gradient (w : H¹(⊤Ω[N]))‖ ^ 2 + lam * ‖W1p.value (w : H¹(⊤Ω[N]))‖ ^ 2) := by
    rw [autonomousAction_def, autonomousEnergy_def, ← hneh]
    field_simp [hp0]
    ring
  rw [hact]
  exact mul_pos (div_pos (sub_pos.mpr hp) (by linarith)) hA_pos

private lemma autonomousAction_eq_of_isAutonomousLimitSol {N : ℕ} {p lam : ℝ} (hp : 2 < p)
    {w : H₀¹(⊤Ω[N])} (hsol : IsAutonomousLimitSol p lam w) :
    autonomousAction ⊤Ω[N] p lam w =
      ((p - 2) / (2 * p)) * ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  obtain ⟨_, _, hneh⟩ := (isAutonomousLimitSol_iff.mp hsol).nehari_eq hp
  simp only [Opens.coe_top, Measure.restrict_univ, Pi.zero_apply, zero_mul, integral_zero,
    add_zero] at hneh
  rw [autonomousAction_def, autonomousEnergy_def]
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hcoeff : (1 / 2 : ℝ) - 1 / p = (p - 2) / (2 * p) := by
    field_simp [hp0]
  linear_combination (1 / 2 : ℝ) * hneh +
    (∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p) * hcoeff

/-- Unconditional fixed-frequency Nehari action lower bound and strict excess: for every
energy-subcritical pair $(N, p)$ and frequency $\lambda > 0$, there exists a nonzero radial
positive autonomous ground state $w \in H^1(\mathbb{R}^N)$ (uniquely minimizing
$E_{\lambda,\infty}$ on $\mathcal{N}_{\lambda,\infty}(\mathbb{R}^N)$ up to sign and translation)
with $E_{\lambda,\infty}(w) = \frac{p - 2}{2 p} \int_{\mathbb{R}^N} |w|^p \, dx > 0$ such that
for every open domain $\Omega \subseteq \mathbb{R}^N$, every potential $V \ge 0$ a.e. on
$\Omega$, and every $v \in \mathcal{N}_\lambda(\Omega; V)$, one has
$E_{\lambda,\infty}(w) \le E_\lambda(v)$, with strict inequality whenever
$\int_\Omega V v^2 \, dx > 0$ or the zero-extension $\widetilde{v}$ vanishes on a set of positive
Lebesgue measure. -/
theorem exists_fixedFreq_nehari_action_lowerBound {N : ℕ} {p lam : ℝ}
    (hp : IsEnergySubcritical N p) (hlam : 0 < lam) :
    ∃ (w : H₀¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      w ≠ 0 ∧
      ContDiff ℝ 2 w_rad ∧
      IsAutonomousLimitSol p lam w ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      (∀ v : H₀¹(⊤Ω[N]), IsMassNehariMember ⊤Ω[N] p lam 0 v →
        autonomousAction ⊤Ω[N] p lam w ≤ autonomousAction ⊤Ω[N] p lam v ∧
        (autonomousAction ⊤Ω[N] p lam v = autonomousAction ⊤Ω[N] p lam w ↔
          ∃ y : ℝ^[N], v = W1p0.translateUniv y w ∨ v = -W1p0.translateUniv y w)) ∧
      autonomousAction ⊤Ω[N] p lam w =
        ((p - 2) / (2 * p)) * ∫ x : ℝ^[N], |W1p.value (w : H¹(⊤Ω[N])) x| ^ p ∧
      0 < autonomousAction ⊤Ω[N] p lam w ∧
      ∀ {Omega : Opens ℝ^[N]} {V : ℝ^[N] → ℝ},
        (∀ᵐ x ∂volume.restrict Omega, 0 ≤ V x) →
        (∀ v : H₀¹(Omega), IsMassNehariMember Omega p lam V v →
          autonomousAction ⊤Ω[N] p lam w ≤ schrodingerAction Omega p lam V v) ∧
        (∀ v : H₀¹(Omega), IsMassNehariMember Omega p lam V v →
          ((0 < ∫ x in Omega, V x * (W1p.value (v : H¹(Omega)) x) ^ 2) ∨
            0 < volume {x : ℝ^[N] |
              W1p.value (W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v : H¹(⊤Ω[N])) x = 0}) →
          autonomousAction ⊤Ω[N] p lam w < schrodingerAction Omega p lam V v) := by
  have hkw0 := kwong_fixedFreq_uniqueness hp hlam
  obtain ⟨w, w_rad, hkw⟩ := hkw0
  have hw_ne : w ≠ 0 := hkw.1
  have hw_cd : ContDiff ℝ 2 w_rad := hkw.2.1
  have hw_sol : IsAutonomousLimitSol p lam w := hkw.2.2.1
  have hw_pos : ∀ r : ℝ, 0 ≤ r → 0 < w_rad r := hkw.2.2.2.1
  have hw_anti : StrictAntiOn w_rad (Ici 0) := hkw.2.2.2.2.1
  have hw_ae : (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖ :=
    hkw.2.2.2.2.2.1
  have hw_min := hkw.2.2.2.2.2.2.2
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  refine ⟨w, w_rad, hw_ne, hw_cd, hw_sol, hw_pos, hw_anti, hw_ae, hw_min,
    autonomousAction_eq_of_isAutonomousLimitSol hp2 hw_sol,
    autonomousAction_pos_of_isAutonomousLimitSol hp2 hlam hw_ne hw_sol, ?_⟩
  intro Omega V hV
  refine ⟨?_, ?_⟩
  · intro v hv
    exact autonomousAction_le_schrodingerAction_of_isMassNehariMember hp2 hlam hV
      (fun z hz ↦ (hw_min z hz).1) hv
  · intro v hv hstrict
    exact autonomousAction_lt_schrodingerAction_of_isMassNehariMember hp2 hlam hV
      (fun z hz ↦ (hw_min z hz).1) hw_ae hw_pos (fun z hz heq ↦ (hw_min z hz).2.mp heq) hv
      hstrict

end AutonomousCorollaries

end TauCeti
