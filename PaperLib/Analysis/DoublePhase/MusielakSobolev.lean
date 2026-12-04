/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Double-Phase Musielak–Orlicz–Sobolev Spaces, Vitali Convergence, and Lavrentiev's Phenomenon

Functional-analytic and measure-theoretic foundation for double-phase variational problems over
open subsets $\Omega$ of a finite-dimensional real inner product space:
1. **Integrand, modular, and Luxemburg seminorm**: $M(x, t) = t^p + a(x) t^q$, its extended-real
   modular, real Dirichlet energy on $W^{1,1}(\Omega)$, Luxemburg seminorm, and norm-modular
   convergence equivalence.
2. **Energy space $W(\Omega)$**: `DoublePhase.MemDoublePhaseW` on `TauCeti.W1p0 volume Ω 1`,
   submodule closure, test-function inclusion, $W(\Omega)$-norm vs $L^1(\Omega)$ + modular
   gradient convergence, and nontrivial positive/negative witnesses.
3. **Generalized Vitali and Carathéodory convergence**: Carathéodory superposition measurability,
   $\Delta_2$-modular Vitali sufficiency, the full Vitali equivalence for $M(x, t)$, and Vitali
   integral convergence for Carathéodory functionals.
4. **Two-sided Stampacchia truncation and Lavrentiev principle**: two-sided truncation $T_k u$ on
   $W^{1,1}(\Omega)$ and $W^{1,1}_0(\Omega)$, modular/$W(\Omega)$ convergence, and absence of
   Lavrentiev's gap from smooth density.

## Main declarations

* `DoublePhase.doublePhaseIntegrand`, `DoublePhase.doublePhaseModular`,
  `DoublePhase.doublePhaseEnergy`, `DoublePhase.doublePhaseLuxemburgNorm`,
  `DoublePhase.tendsto_doublePhaseLuxemburgNorm_zero_iff_tendsto_modular`
* `DoublePhase.MemDoublePhaseW`, `DoublePhase.DoublePhaseW`, `DoublePhase.doublePhaseWSubmodule`,
  `DoublePhase.doublePhaseWNorm`, `DoublePhase.tendstoInDoublePhaseW_iff_L1_and_modular`
* `DoublePhase.tendsto_modular_of_unifIntegrable_and_tendstoInMeasure`,
  `DoublePhase.tendsto_doublePhaseModular_iff_unifIntegrable_and_tendstoInMeasure`,
  `DoublePhase.tendsto_integral_caratheodory_of_tendstoInMeasure_and_unifIntegrable`
* `DoublePhase.truncW1p`, `DoublePhase.truncW1p0`, `DoublePhase.tendsto_truncW1p0_doublePhaseW`,
  `DoublePhase.lavrentiev_eq_of_dense_testFunction_general`
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

namespace DoublePhase

/-! ### Double-phase integrand -/

section Integrand

variable {α : Type*}

/-- The pointwise double-phase integrand $M(x, t) = t^p + a(x) t^q$. -/
def doublePhaseIntegrand (p q : ℝ) (a : α → ℝ) (x : α) (t : ℝ) : ℝ := t ^ p + a x * t ^ q

theorem doublePhaseIntegrand_def (p q : ℝ) (a : α → ℝ) :
    doublePhaseIntegrand p q a = fun x t ↦ t ^ p + a x * t ^ q := by rfl

@[simp, grind =]
theorem doublePhaseIntegrand_apply (p q : ℝ) (a : α → ℝ) (x : α) (t : ℝ) :
    doublePhaseIntegrand p q a x t = t ^ p + a x * t ^ q := by rfl

/-- For positive exponents $p, q > 0$, the double-phase integrand vanishes at $t = 0$. -/
theorem doublePhaseIntegrand_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : α → ℝ) (x : α) :
    doublePhaseIntegrand p q a x 0 = 0 := by simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

/-- The double-phase integrand is nonnegative for $a(x) \ge 0$ and $t \ge 0$. -/
theorem doublePhaseIntegrand_nonneg {p q : ℝ} {a : α → ℝ} {x : α} {t : ℝ}
    (ha : 0 ≤ a x) (ht : 0 ≤ t) : 0 ≤ doublePhaseIntegrand p q a x t := by
  simp only [doublePhaseIntegrand_apply]; positivity

/-- Pointwise monotonicity of $t \mapsto M(x, t)$ on $[0, \infty)$ for $p, q, a(x) \ge 0$. -/
theorem doublePhaseIntegrand_le_of_le {p q : ℝ} {a : α → ℝ} {x : α} {s t : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a x) (hs : 0 ≤ s) (hst : s ≤ t) :
    doublePhaseIntegrand p q a x s ≤ doublePhaseIntegrand p q a x t := by
  simp only [doublePhaseIntegrand_apply]
  exact add_le_add (Real.rpow_le_rpow hs hst hp)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hq) ha)

/-- For $p, q \ge 0$ and $a(x) \ge 0$, $t \mapsto M(x, t)$ is monotone on $[0, \infty)$. -/
theorem doublePhaseIntegrand_mono {p q : ℝ} {a : α → ℝ} {x : α}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a x) : MonotoneOn (doublePhaseIntegrand p q a x) (Ici 0) :=
  fun _ hs _ _ hst ↦ doublePhaseIntegrand_le_of_le hp hq ha hs hst

/-- Continuity of $t \mapsto M(x, t)$ on $\mathbb{R}$ for $p, q \ge 0$. -/
theorem continuous_doublePhaseIntegrand {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a : α → ℝ) (x : α) :
    Continuous (doublePhaseIntegrand p q a x) :=
  (Real.continuous_rpow_const hp).add (continuous_const.mul (Real.continuous_rpow_const hq))

/-- Uniform $\Delta_2$ doubling bound $M(x, 2 t) \le 2^q M(x, t)$ for $p \le q$ and $t \ge 0$. -/
theorem doublePhaseIntegrand_two_mul_le {p q : ℝ} (a : α → ℝ) (x : α) {t : ℝ}
    (hpq : p ≤ q) (ht : 0 ≤ t) :
    doublePhaseIntegrand p q a x (2 * t) ≤ 2 ^ q * doublePhaseIntegrand p q a x t := by
  simp only [doublePhaseIntegrand_apply, Real.mul_rpow zero_le_two ht, mul_add]
  nlinarith [mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le one_le_two hpq) (Real.rpow_nonneg ht p)]

/-- Quasi-subadditivity $M(x, s + t) \le 2^q (M(x, s) + M(x, t))$ for $0 \le p \le q$ and
$a(x), s, t \ge 0$. -/
theorem doublePhaseIntegrand_add_le {p q : ℝ} {a : α → ℝ} {x : α} {s t : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (ha : 0 ≤ a x) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    doublePhaseIntegrand p q a x (s + t) ≤
      2 ^ q * (doublePhaseIntegrand p q a x s + doublePhaseIntegrand p q a x t) := by
  have hmax : 0 ≤ max s t := hs.trans (le_max_left s t)
  refine (doublePhaseIntegrand_le_of_le hp (hp.trans hpq) ha (add_nonneg hs ht)
    (by linarith [le_max_left s t, le_max_right s t])).trans
    ((doublePhaseIntegrand_two_mul_le a x hpq hmax).trans ?_)
  gcongr; rcases max_cases s t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
  · exact le_add_of_nonneg_right (doublePhaseIntegrand_nonneg ha ht)
  · exact le_add_of_nonneg_left (doublePhaseIntegrand_nonneg ha hs)

/-- Homogeneous scaling bound $M(x, c t) \le \max(c^p, c^q) M(x, t)$ for $a(x), c, t \ge 0$. -/
theorem doublePhaseIntegrand_smul_le {p q : ℝ} {a : α → ℝ} {x : α} {c t : ℝ}
    (ha : 0 ≤ a x) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    doublePhaseIntegrand p q a x (c * t) ≤
      max (c ^ p) (c ^ q) * doublePhaseIntegrand p q a x t := by
  simp only [doublePhaseIntegrand_apply, Real.mul_rpow hc ht, mul_add]
  have hcq : a x * (c ^ q * t ^ q) ≤ max (c ^ p) (c ^ q) * (a x * t ^ q) := by
    rw [← mul_assoc, mul_comm (a x) (c ^ q), mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg ha (Real.rpow_nonneg ht q))
  linarith [mul_le_mul_of_nonneg_right (le_max_left (c ^ p) (c ^ q)) (Real.rpow_nonneg ht p)]

end Integrand

/-! ### Double-phase modular, Dirichlet energy, and Luxemburg seminorm -/

section ModularAndLuxemburg

/-- Strong measurability of $x \mapsto M(x, \|\xi(x)\|)$ from measurability of $a$ and $\xi$. -/
theorem aestronglyMeasurable_doublePhaseIntegrand_norm {X G : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup G] {μ : Measure X} {p q : ℝ} {a : X → ℝ} {ξ : X → G}
    (ha : AEStronglyMeasurable a μ) (hξ : AEStronglyMeasurable ξ μ) :
    AEStronglyMeasurable (fun x ↦ doublePhaseIntegrand p q a x ‖ξ x‖) μ :=
  (hξ.norm.aemeasurable.pow_const p).aestronglyMeasurable.add
    (ha.mul (hξ.norm.aemeasurable.pow_const q).aestronglyMeasurable)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The extended-real double-phase modular
$\varrho_M(\xi) = \int_\Omega^{\ast} (|\xi(x)|^p + a(x) |\xi(x)|^q)\,dx$ on $\Omega \subseteq F$. -/
def doublePhaseModular (Ω : Set F) (p q : ℝ) (a : F → ℝ) (ξ : F → F) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (doublePhaseIntegrand p q a x ‖ξ x‖)

theorem doublePhaseModular_def (Ω : Set F) (p q : ℝ) (a : F → ℝ) (ξ : F → F) :
    doublePhaseModular Ω p q a ξ =
      ∫⁻ x in Ω, ENNReal.ofReal (doublePhaseIntegrand p q a x ‖ξ x‖) := by rfl

/-- For positive exponents $p, q > 0$, the modular of the zero vector field vanishes. -/
theorem doublePhaseModular_zero (Ω : Set F) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ) :
    doublePhaseModular Ω p q a 0 = 0 := by
  simp [doublePhaseModular_def, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

private lemma doublePhaseModular_smul_le {Ω : Set F} {p q : ℝ} {a : F → ℝ} {ξ : F → F}
    (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x) {c : ℝ} (hc : 0 ≤ c) :
    doublePhaseModular Ω p q a (fun x ↦ c • ξ x) ≤
      ENNReal.ofReal (max (c ^ p) (c ^ q)) * doublePhaseModular Ω p q a ξ := by
  have hC : 0 ≤ max (c ^ p) (c ^ q) := (Real.rpow_nonneg hc p).trans (le_max_left _ _)
  rw [doublePhaseModular_def, doublePhaseModular_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ha_nonneg.mono fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_mul hC, norm_smul, Real.norm_of_nonneg hc]
  exact ENNReal.ofReal_le_ofReal (doublePhaseIntegrand_smul_le hx hc (norm_nonneg _))

/-- When $a \ge 0$ a.e. on $\Omega$ and $a, \xi$ are a.e. strongly measurable on $\Omega$,
Bochner integrability of $x \mapsto M(x, \|\xi(x)\|)$ on $\Omega$ is equivalent to finiteness of
`doublePhaseModular`. -/
theorem integrableOn_doublePhaseIntegrand_iff_modular_lt_top {Ω : Set F} {p q : ℝ}
    {a : F → ℝ} {ξ : F → F} (ha_meas : AEStronglyMeasurable a (volume.restrict Ω))
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x) :
    IntegrableOn (fun x ↦ doublePhaseIntegrand p q a x ‖ξ x‖) Ω volume ↔
      doublePhaseModular Ω p q a ξ < ⊤ := by
  have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x ↦ doublePhaseIntegrand p q a x ‖ξ x‖ :=
    ha_nonneg.mono fun x hx ↦ doublePhaseIntegrand_nonneg hx (norm_nonneg _)
  exact ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal hnn).mp h.hasFiniteIntegral, fun h ↦
    ⟨aestronglyMeasurable_doublePhaseIntegrand_norm ha_meas hξ_meas,
      (hasFiniteIntegral_iff_ofReal hnn).mpr h⟩⟩

/-- The real-valued double-phase Dirichlet energy
$\mathcal{F}[u] = \int_\Omega M(x, \|\nabla u(x)\|)\,dx$ for $u \in W^{1,1}(\Omega)$. -/
def doublePhaseEnergy (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p volume Ω 1) : ℝ :=
  ∫ x in (Ω : Set F), doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u x‖

theorem doublePhaseEnergy_def (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p volume Ω 1) :
    doublePhaseEnergy Ω p q a u =
      ∫ x in (Ω : Set F), doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u x‖ := by rfl

/-- When $a \ge 0$ is a.e. strongly measurable on $\Omega$ and the gradient modular is finite, the
real double-phase energy equals `(doublePhaseModular ...).toReal`. -/
theorem doublePhaseEnergy_eq_toReal {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    {u : TauCeti.W1p volume Ω 1}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (hmod : doublePhaseModular (Ω : Set F) p q a (TauCeti.W1p.gradient u) < ⊤) :
    doublePhaseEnergy Ω p q a u =
      (doublePhaseModular (Ω : Set F) p q a (TauCeti.W1p.gradient u)).toReal := by
  have ha_ae := ae_restrict_of_forall_mem (μ := volume) Ω.isOpen.measurableSet ha_nonneg
  have hnn : 0 ≤ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u x‖ :=
    ha_ae.mono fun x hx ↦ doublePhaseIntegrand_nonneg hx (norm_nonneg _)
  have hint := (integrableOn_doublePhaseIntegrand_iff_modular_lt_top ha_meas
    (Lp.aestronglyMeasurable _) ha_ae).mpr hmod
  have hof : ENNReal.ofReal (doublePhaseEnergy Ω p q a u) =
      doublePhaseModular (Ω : Set F) p q a (TauCeti.W1p.gradient u) :=
    ofReal_integral_eq_lintegral_ofReal hint hnn
  have he_nn : 0 ≤ doublePhaseEnergy Ω p q a u := by
    rw [doublePhaseEnergy_def]; exact integral_nonneg_of_ae hnn
  rw [← hof, ENNReal.toReal_ofReal he_nn]

/-- The extended-real Luxemburg seminorm
$\|\xi\|_{L_M(\Omega)} = \inf\{\lambda > 0 : \varrho_M(\lambda^{-1}\xi) \le 1\}$. -/
def doublePhaseLuxemburgENorm (Ω : Set F) (p q : ℝ) (a : F → ℝ) (ξ : F → F) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam)
    (_ : doublePhaseModular Ω p q a (fun x ↦ (lam : ℝ)⁻¹ • ξ x) ≤ 1), (lam : ℝ≥0∞)

theorem doublePhaseLuxemburgENorm_def (Ω : Set F) (p q : ℝ) (a : F → ℝ) (ξ : F → F) :
    doublePhaseLuxemburgENorm Ω p q a ξ = ⨅ (lam : ℝ≥0) (_ : 0 < lam)
      (_ : doublePhaseModular Ω p q a (fun x ↦ (lam : ℝ)⁻¹ • ξ x) ≤ 1), (lam : ℝ≥0∞) := by rfl

private lemma doublePhaseLuxemburgENorm_congr_ae {Ω : Set F} {p q : ℝ} {a : F → ℝ} {ξ₁ ξ₂ : F → F}
    (h : ξ₁ =ᵐ[volume.restrict Ω] ξ₂) :
    doublePhaseLuxemburgENorm Ω p q a ξ₁ = doublePhaseLuxemburgENorm Ω p q a ξ₂ := by
  refine iInf_congr fun lam ↦ iInf_congr fun _ ↦ ?_
  have hm : doublePhaseModular Ω p q a (fun x ↦ (lam : ℝ)⁻¹ • ξ₁ x) =
      doublePhaseModular Ω p q a (fun x ↦ (lam : ℝ)⁻¹ • ξ₂ x) :=
    lintegral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hm]

/-- The real-valued Luxemburg seminorm on vector fields $\xi : F \to F$. -/
def doublePhaseLuxemburgNorm (Ω : Set F) (p q : ℝ) (a : F → ℝ) (ξ : F → F) : ℝ :=
  (doublePhaseLuxemburgENorm Ω p q a ξ).toReal

theorem doublePhaseLuxemburgNorm_def (Ω : Set F) (p q : ℝ) (a : F → ℝ) (ξ : F → F) :
    doublePhaseLuxemburgNorm Ω p q a ξ = (doublePhaseLuxemburgENorm Ω p q a ξ).toReal := by rfl

private lemma doublePhaseLuxemburgENorm_le_of_modular_le_one {Ω : Set F} {p q : ℝ} {a : F → ℝ}
    {ξ : F → F} {lam : ℝ≥0} (hlam : 0 < lam)
    (hmod : doublePhaseModular Ω p q a (fun x ↦ (lam : ℝ)⁻¹ • ξ x) ≤ 1) :
    doublePhaseLuxemburgENorm Ω p q a ξ ≤ (lam : ℝ≥0∞) :=
  iInf_le_of_le lam (iInf_le_of_le hlam (iInf_le_of_le hmod le_rfl))

/-- For $p, q > 0$, the extended Luxemburg seminorm of the zero vector field is $0$. -/
theorem doublePhaseLuxemburgENorm_zero (Ω : Set F) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ) :
    doublePhaseLuxemburgENorm Ω p q a 0 = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]; refine doublePhaseLuxemburgENorm_le_of_modular_le_one hε ?_
  have hzero : (fun x : F ↦ (ε : ℝ)⁻¹ • (0 : F → F) x) = 0 := by ext; simp
  rw [hzero, doublePhaseModular_zero Ω hp hq a]; exact zero_le_one

/-- For $p, q > 0$, the real Luxemburg seminorm of the zero vector field is $0$. -/
theorem doublePhaseLuxemburgNorm_zero (Ω : Set F) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ) :
    doublePhaseLuxemburgNorm Ω p q a 0 = 0 := by
  rw [doublePhaseLuxemburgNorm_def, doublePhaseLuxemburgENorm_zero Ω hp hq a, ENNReal.toReal_zero]

/-- Exact unit-ball characterization of the Luxemburg seminorm for measurable $a \ge 0$ and $\xi$:
for $r > 0$, $\|\xi\|_{L_M(\Omega)} \le r \iff \varrho_M(r^{-1}\xi) \le 1$. -/
theorem doublePhaseLuxemburgENorm_le_iff_modular_le {Ω : Set F} {p q : ℝ} {a : F → ℝ} {ξ : F → F}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha_meas : AEStronglyMeasurable a (volume.restrict Ω))
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict Ω))
    (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x) {r : ℝ≥0} (hr : 0 < r) :
    doublePhaseLuxemburgENorm Ω p q a ξ ≤ (r : ℝ≥0∞) ↔
      doublePhaseModular Ω p q a (fun x ↦ (r : ℝ)⁻¹ • ξ x) ≤ 1 := by
  refine ⟨fun hle ↦ ?_, doublePhaseLuxemburgENorm_le_of_modular_le_one hr⟩
  have hstep : ∀ s : ℝ≥0, r < s →
      doublePhaseModular Ω p q a (fun x ↦ (s : ℝ)⁻¹ • ξ x) ≤ 1 := fun s hrs ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.mpr hrs)
    simp only [doublePhaseLuxemburgENorm_def, iInf_lt_iff] at hlt
    obtain ⟨lam, hlam, hmod, hlam_lt⟩ := hlt
    have hinv : (s : ℝ)⁻¹ ≤ (lam : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hlam) (by exact_mod_cast (ENNReal.coe_lt_coe.mp hlam_lt).le)
    refine le_trans (lintegral_mono_ae (ha_nonneg.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)) hmod
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _))]
    exact doublePhaseIntegrand_le_of_le hp hq hx
      (mul_nonneg (inv_nonneg.mpr s.coe_nonneg) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  let sSeq : ℕ → ℝ≥0 := fun n ↦ r + ⟨1 / ((n : ℝ) + 1), by positivity⟩
  let aPos : F → ℝ := fun y ↦ max (a y) 0
  have haPos_meas : AEStronglyMeasurable aPos (volume.restrict Ω) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable ha_meas
  let gSeq : ℕ → F → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (doublePhaseIntegrand p q aPos x ‖(sSeq n : ℝ)⁻¹ • ξ x‖)
  have hg_meas : ∀ n, AEMeasurable (gSeq n) (volume.restrict Ω) := fun n ↦
    (aestronglyMeasurable_doublePhaseIntegrand_norm haPos_meas
      (hξ_meas.const_smul (sSeq n : ℝ)⁻¹)).aemeasurable.ennreal_ofReal
  have hs_pos : ∀ n, 0 < (sSeq n : ℝ) := fun n ↦ by
    have hr_pos : (0 : ℝ) < r := hr; change 0 < (r : ℝ) + 1 / ((n : ℝ) + 1); positivity
  have hg_mono : Monotone gSeq := fun m n hmn x ↦ by
    apply ENNReal.ofReal_le_ofReal
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _))]
    have hs_anti : (sSeq n : ℝ) ≤ (sSeq m : ℝ) := by
      change (r : ℝ) + 1 / ((n : ℝ) + 1) ≤ (r : ℝ) + 1 / ((m : ℝ) + 1); gcongr
    exact doublePhaseIntegrand_le_of_le hp hq (le_max_right _ _)
      (mul_nonneg (inv_nonneg.mpr (sSeq m).coe_nonneg) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (inv_anti₀ (hs_pos n) hs_anti) (norm_nonneg _))
  have hsup : ∀ x, (⨆ n, gSeq n x) =
      ENNReal.ofReal (doublePhaseIntegrand p q aPos x ‖(r : ℝ)⁻¹ • ξ x‖) := fun x ↦ by
    apply tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn x)
    have htend_s : Tendsto (fun n : ℕ ↦ (sSeq n : ℝ)) atTop (𝓝 (r : ℝ)) := by
      change Tendsto (fun n : ℕ ↦ (r : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r : ℝ))
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ENNReal.tendsto_ofReal
      ((continuous_doublePhaseIntegrand hp hq aPos x).continuousAt.tendsto.comp
        (((htend_s.inv₀ (by exact_mod_cast hr.ne')).smul tendsto_const_nhds).norm))
  have ha_eq : ∀ s : ℝ, doublePhaseModular Ω p q a (fun x ↦ s • ξ x) =
      ∫⁻ x in Ω, ENNReal.ofReal (doublePhaseIntegrand p q aPos x ‖s • ξ x‖) := fun s ↦
    lintegral_congr_ae (ha_nonneg.mono fun x hx ↦ by simp [aPos, max_eq_left hx])
  rw [ha_eq]; simp_rw [← hsup]
  rw [lintegral_iSup' hg_meas (Eventually.of_forall fun x m n hmn ↦ hg_mono hmn x)]
  refine iSup_le fun n ↦ (ha_eq (sSeq n : ℝ)⁻¹) ▸ hstep (sSeq n) ?_
  rw [← NNReal.coe_lt_coe]; change (r : ℝ) < (r : ℝ) + 1 / ((n : ℝ) + 1)
  linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-- Upper comparison bound for small modular: if $p \le q$, $a \ge 0$ a.e., $0 < \varepsilon \le 1$,
and $\varrho_M(\xi) \le \varepsilon^q$, then $\|\xi\|_{L_M(\Omega)} \le \varepsilon$. -/
theorem doublePhaseLuxemburgENorm_le_of_modular_le {Ω : Set F} {p q : ℝ} {a : F → ℝ} {ξ : F → F}
    (hpq : p ≤ q) (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x) {ε : ℝ≥0} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hmod : doublePhaseModular Ω p q a ξ ≤ ENNReal.ofReal ((ε : ℝ) ^ q)) :
    doublePhaseLuxemburgENorm Ω p q a ξ ≤ (ε : ℝ≥0∞) := by
  refine doublePhaseLuxemburgENorm_le_of_modular_le_one hε0 ?_
  have hε_pos : (0 : ℝ) < ε := hε0
  have hd := doublePhaseModular_smul_le (p := p) (q := q) (ξ := ξ) ha_nonneg
    (inv_nonneg.mpr ε.coe_nonneg)
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hε_pos).mpr hε1) hpq)] at hd
  refine (hd.trans (mul_le_mul_right hmod _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) ε.coe_nonneg,
    inv_mul_cancel₀ hε_pos.ne', Real.one_rpow, ENNReal.ofReal_one]

/-- Upper comparison bound for small Luxemburg norm: if $0 \le p \le q$, $a \ge 0$ a.e.,
$\varepsilon \le 1$, and $\|\xi\|_{L_M} < \varepsilon$, then $\varrho_M(\xi) \le \varepsilon^p$. -/
theorem doublePhaseModular_le_of_luxemburgENorm_lt {Ω : Set F} {p q : ℝ} {a : F → ℝ} {ξ : F → F}
    (hp : 0 ≤ p) (hpq : p ≤ q) (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x)
    {ε : ℝ≥0} (hε1 : ε ≤ 1) (hlt : doublePhaseLuxemburgENorm Ω p q a ξ < (ε : ℝ≥0∞)) :
    doublePhaseModular Ω p q a ξ ≤ ENNReal.ofReal ((ε : ℝ) ^ p) := by
  simp only [doublePhaseLuxemburgENorm_def, iInf_lt_iff] at hlt
  obtain ⟨lam, hlam, hmod, hlam_lt⟩ := hlt
  have hlam_pos : (0 : ℝ) < lam := hlam
  have hlam_le_ε : (lam : ℝ) ≤ ε := by exact_mod_cast (ENNReal.coe_lt_coe.mp hlam_lt).le
  have hxi : ξ = fun x ↦ (lam : ℝ) • ((lam : ℝ)⁻¹ • ξ x) := by
    ext x; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  have hd := doublePhaseModular_smul_le (p := p) (q := q) (ξ := fun x ↦ (lam : ℝ)⁻¹ • ξ x)
    ha_nonneg lam.coe_nonneg
  rw [← hxi, max_eq_left (Real.rpow_le_rpow_of_exponent_ge hlam_pos (hlam_le_ε.trans hε1) hpq)]
    at hd
  refine (hd.trans (mul_le_mul_right hmod _)).trans ?_
  rw [mul_one]; exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow lam.coe_nonneg hlam_le_ε hp)

/-- For $0 < p \le q$ and $a \ge 0$ a.e., finiteness of the Luxemburg seminorm is equivalent to
finiteness of the double-phase modular. -/
theorem doublePhaseLuxemburgENorm_lt_top_iff {Ω : Set F} {p q : ℝ} {a : F → ℝ} {ξ : F → F}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x) :
    doublePhaseLuxemburgENorm Ω p q a ξ < ⊤ ↔ doublePhaseModular Ω p q a ξ < ⊤ := by
  refine ⟨fun hlt ↦ ?_, fun hmod ↦ ?_⟩
  · simp only [doublePhaseLuxemburgENorm_def, iInf_lt_iff] at hlt
    obtain ⟨lam, hlam, hmod, -⟩ := hlt; have hlam_pos : (0 : ℝ) < lam := hlam
    have hxi : ξ = fun x ↦ (lam : ℝ) • ((lam : ℝ)⁻¹ • ξ x) := by
      ext x; rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
    have hd := doublePhaseModular_smul_le (p := p) (q := q) (ξ := fun x ↦ (lam : ℝ)⁻¹ • ξ x)
      ha_nonneg lam.coe_nonneg
    rw [← hxi] at hd
    exact (hd.trans (mul_le_mul_right hmod _)).trans_lt (by simp [ENNReal.ofReal_lt_top])
  · let M : ℝ := (doublePhaseModular Ω p q a ξ).toReal + 1
    have hM1 : 1 ≤ M := le_add_of_nonneg_left ENNReal.toReal_nonneg
    let lam : ℝ≥0 := ⟨M ^ (1 / p), by positivity⟩
    have hlam1 : (1 : ℝ) ≤ lam := Real.one_le_rpow hM1 (by positivity)
    have hlam_pos : 0 < lam := zero_lt_one.trans_le (by exact_mod_cast hlam1)
    refine (doublePhaseLuxemburgENorm_le_of_modular_le_one hlam_pos ?_).trans_lt ENNReal.coe_lt_top
    have hinv_pos : 0 < (lam : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hlam_pos)
    have hd := doublePhaseModular_smul_le (p := p) (q := q) (ξ := ξ) ha_nonneg hinv_pos.le
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hinv_pos (inv_le_one_of_one_le₀ hlam1) hpq)]
      at hd
    have hpow : ((lam : ℝ)⁻¹) ^ p = M⁻¹ := by
      rw [Real.inv_rpow lam.coe_nonneg, show (lam : ℝ) = M ^ (1 / p) from rfl,
        ← Real.rpow_mul (zero_le_one.trans hM1), one_div_mul_cancel hp.ne', Real.rpow_one]
    refine hd.trans ?_
    rw [hpow, ← ENNReal.ofReal_toReal hmod.ne, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.mpr ((inv_mul_le_iff₀ (zero_lt_one.trans_le hM1)).mpr (by linarith))

private lemma tendsto_doublePhaseLuxemburgENorm_zero_iff_tendsto_modular_ae {Ω : Set F} {p q : ℝ}
    {a : F → ℝ} {ξ : ℕ → F → F} (hp : 0 < p) (hpq : p ≤ q)
    (ha_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ a x) :
    Tendsto (fun k ↦ doublePhaseLuxemburgENorm Ω p q a (ξ k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ doublePhaseModular Ω p q a (ξ k)) atTop (𝓝 0) := by
  refine ⟨fun hnorm ↦ ENNReal.tendsto_atTop_zero.mpr fun δ hδ ↦ ?_,
    fun hmod ↦ ENNReal.tendsto_atTop_zero.mpr fun δ hδ ↦ ?_⟩ <;>
  · have hm_ne_top : min δ 1 ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
    let r : ℝ := (min δ 1).toReal
    have hr0 : 0 < r := ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne' hm_ne_top
    have hr1 : r ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
    first
    | (let ε : ℝ≥0 := ⟨r ^ (1 / p), by positivity⟩
       have hε0 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast Real.rpow_pos_of_pos hr0 (1 / p)
       have hε1 : ε ≤ 1 := by exact_mod_cast Real.rpow_le_one hr0.le hr1 (by positivity)
       obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hnorm).2 (ε : ℝ≥0∞) hε0)
       refine ⟨N, fun k hk ↦ (doublePhaseModular_le_of_luxemburgENorm_lt hp.le hpq ha_nonneg hε1
         (hN k hk)).trans ?_⟩
       have hεp : (ε : ℝ) ^ p = r := by
         change (r ^ (1 / p)) ^ p = r
         rw [← Real.rpow_mul hr0.le, one_div_mul_cancel hp.ne', Real.rpow_one]
       rw [hεp, ENNReal.ofReal_toReal hm_ne_top]; exact min_le_left δ 1)
    | (let ε : ℝ≥0 := ⟨r, hr0.le⟩
       have hεq_pos : 0 < ENNReal.ofReal ((ε : ℝ) ^ q) :=
         ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 q)
       obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hmod).2 _ hεq_pos)
       refine ⟨N, fun k hk ↦ (doublePhaseLuxemburgENorm_le_of_modular_le hpq ha_nonneg
         (by exact_mod_cast hr0) (by exact_mod_cast hr1) (hN k hk).le).trans ?_⟩
       rw [← ENNReal.ofReal_coe_nnreal, show (ε : ℝ) = r from rfl, ENNReal.ofReal_toReal hm_ne_top]
       exact min_le_left δ 1)

/-- Equivalence of extended Luxemburg seminorm convergence to $0$ and modular convergence to $0$
on a measurable set $\Omega$ for $0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
theorem tendsto_doublePhaseLuxemburgENorm_zero_iff_tendsto_modular {Ω : Set F} {p q : ℝ}
    {a : F → ℝ} {ξ : ℕ → F → F} (hΩ : MeasurableSet Ω) (hp : 0 < p) (hpq : p ≤ q)
    (ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x) :
    Tendsto (fun k ↦ doublePhaseLuxemburgENorm Ω p q a (ξ k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ doublePhaseModular Ω p q a (ξ k)) atTop (𝓝 0) :=
  tendsto_doublePhaseLuxemburgENorm_zero_iff_tendsto_modular_ae hp hpq
    (ae_restrict_of_forall_mem hΩ ha_nonneg)

/-- Equivalence of real-valued Luxemburg norm convergence to $0$ and real-valued modular integral
convergence to $0$ when each term is integrable on $\Omega$. -/
theorem tendsto_doublePhaseLuxemburgNorm_zero_iff_tendsto_modular {Ω : Set F} {p q : ℝ}
    {a : F → ℝ} {ξ : ℕ → F → F} (hΩ : MeasurableSet Ω) (hp : 0 < p) (hpq : p ≤ q)
    (ha_nonneg : ∀ x ∈ Ω, 0 ≤ a x)
    (hint : ∀ k, IntegrableOn (fun x ↦ doublePhaseIntegrand p q a x ‖ξ k x‖) Ω volume) :
    Tendsto (fun k ↦ doublePhaseLuxemburgNorm Ω p q a (ξ k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ ∫ x in Ω, doublePhaseIntegrand p q a x ‖ξ k x‖) atTop (𝓝 0) := by
  have ha_ae := ae_restrict_of_forall_mem (μ := volume) hΩ ha_nonneg
  have hmod_lt : ∀ k, doublePhaseModular Ω p q a (ξ k) < ⊤ := fun k ↦
    (hasFiniteIntegral_iff_ofReal (ha_ae.mono fun x hx ↦
      doublePhaseIntegrand_nonneg (p := p) (q := q) hx (norm_nonneg _))).mp
      (hint k).hasFiniteIntegral
  have hlux_lt : ∀ k, doublePhaseLuxemburgENorm Ω p q a (ξ k) < ⊤ := fun k ↦
    (doublePhaseLuxemburgENorm_lt_top_iff hp hpq ha_ae).mpr (hmod_lt k)
  have hint_eq : ∀ k, ∫ x in Ω, doublePhaseIntegrand p q a x ‖ξ k x‖ =
      (doublePhaseModular Ω p q a (ξ k)).toReal := fun k ↦
    integral_eq_lintegral_of_nonneg_ae
      (ha_ae.mono fun x hx ↦ doublePhaseIntegrand_nonneg (p := p) (q := q) hx (norm_nonneg _))
      (hint k).aestronglyMeasurable
  have toReal_zero_iff : ∀ z : ℕ → ℝ≥0∞, (∀ k, z k < ⊤) →
      (Tendsto (fun k ↦ (z k).toReal) atTop (𝓝 0) ↔ Tendsto z atTop (𝓝 0)) := fun z hz ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h⟩
    have hof := ENNReal.tendsto_ofReal h; rw [ENNReal.ofReal_zero] at hof
    exact hof.congr fun k ↦ ENNReal.ofReal_toReal (hz k).ne
  simp_rw [doublePhaseLuxemburgNorm_def, hint_eq]
  rw [toReal_zero_iff _ hlux_lt, toReal_zero_iff _ hmod_lt]
  exact tendsto_doublePhaseLuxemburgENorm_zero_iff_tendsto_modular_ae hp hpq ha_ae

end ModularAndLuxemburg

/-! ### Canonical homogeneous double-phase energy space $W(\Omega)$ -/

section EnergySpace

private lemma aestronglyMeasurable_doublePhaseIntegrand_of_zero_imp {X G : Type*}
    [MeasurableSpace X] [NormedAddCommGroup G] {μ : Measure X} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {a : X → ℝ} {g₁ g₂ h : X → G} (hg₁ : AEStronglyMeasurable g₁ μ)
    (hg₂ : AEStronglyMeasurable g₂ μ) (hh : AEStronglyMeasurable h μ)
    (hf₁ : AEStronglyMeasurable (fun x ↦ doublePhaseIntegrand p q a x ‖g₁ x‖) μ)
    (hf₂ : AEStronglyMeasurable (fun x ↦ doublePhaseIntegrand p q a x ‖g₂ x‖) μ)
    (hzero : ∀ᵐ x ∂μ, g₁ x = 0 → g₂ x = 0 → h x = 0) :
    AEStronglyMeasurable (fun x ↦ doublePhaseIntegrand p q a x ‖h x‖) μ := by
  let S₁ : Set X := {x | 0 < ‖g₁ x‖}
  let S₂ : Set X := {x | ‖g₁ x‖ ≤ 0} ∩ {x | 0 < ‖g₂ x‖}
  have hs₁ : NullMeasurableSet S₁ μ := nullMeasurableSet_lt aemeasurable_const hg₁.norm.aemeasurable
  have hs₂ : NullMeasurableSet S₂ μ :=
    (nullMeasurableSet_le hg₁.norm.aemeasurable aemeasurable_const).inter
      (nullMeasurableSet_lt aemeasurable_const hg₂.norm.aemeasurable)
  let r (g : X → G) (x : X) : ℝ := (doublePhaseIntegrand p q a x ‖g x‖ - ‖g x‖ ^ p) / ‖g x‖ ^ q
  have hr_meas : ∀ {g : X → G}, AEStronglyMeasurable g μ →
      AEStronglyMeasurable (fun x ↦ doublePhaseIntegrand p q a x ‖g x‖) μ →
      AEStronglyMeasurable (r g) μ := fun hg hf ↦
    ((hf.aemeasurable.sub (hg.norm.aemeasurable.pow_const p)).div
      (hg.norm.aemeasurable.pow_const q)).aestronglyMeasurable
  let aAux : X → ℝ := S₁.indicator (r g₁) + S₂.indicator (r g₂)
  have haAux : AEStronglyMeasurable aAux μ :=
    ((hr_meas hg₁ hf₁).indicator₀ hs₁).add ((hr_meas hg₂ hf₂).indicator₀ hs₂)
  refine (aestronglyMeasurable_doublePhaseIntegrand_norm (p := p) (q := q) haAux hh).congr ?_
  filter_upwards [hzero] with x hx0
  by_cases h1 : 0 < ‖g₁ x‖
  · have hm1 : x ∈ S₁ := h1; have hm2 : x ∉ S₂ := fun hm ↦ not_le.mpr h1 hm.1
    have ha_eq : aAux x = a x := by
      change S₁.indicator (r g₁) x + S₂.indicator (r g₂) x = a x
      rw [indicator_of_mem hm1, indicator_of_notMem hm2, add_zero]
      simp [r, (Real.rpow_pos_of_pos h1 q).ne']
    rw [doublePhaseIntegrand_apply, doublePhaseIntegrand_apply, ha_eq]
  · by_cases h2 : 0 < ‖g₂ x‖
    · have hm1 : x ∉ S₁ := h1; have hm2 : x ∈ S₂ := ⟨not_lt.mp h1, h2⟩
      have ha_eq : aAux x = a x := by
        change S₁.indicator (r g₁) x + S₂.indicator (r g₂) x = a x
        rw [indicator_of_notMem hm1, indicator_of_mem hm2, zero_add]
        simp [r, (Real.rpow_pos_of_pos h2 q).ne']
      rw [doublePhaseIntegrand_apply, doublePhaseIntegrand_apply, ha_eq]
    · rw [hx0 (norm_eq_zero.mp (le_antisymm (not_lt.mp h1) (norm_nonneg _)))
          (norm_eq_zero.mp (le_antisymm (not_lt.mp h2) (norm_nonneg _))),
        norm_zero, doublePhaseIntegrand_zero hp hq, doublePhaseIntegrand_zero hp hq]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Canonical membership predicate for the homogeneous double-phase Sobolev energy space
$W(\Omega) = \{u \in W^{1,1}_0(\Omega) : \int_\Omega M(x, \|\nabla u(x)\|)\,dx < \infty\}$. -/
def MemDoublePhaseW (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p0 volume Ω 1) : Prop :=
  IntegrableOn (fun x ↦ doublePhaseIntegrand p q a x
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1) x‖) (Ω : Set F) volume

theorem memDoublePhaseW_def (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p0 volume Ω 1) :
    MemDoublePhaseW Ω p q a u ↔ IntegrableOn (fun x ↦ doublePhaseIntegrand p q a x
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1) x‖) (Ω : Set F) volume := by rfl

@[simp, grind =]
theorem memDoublePhaseW_iff (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p0 volume Ω 1) :
    MemDoublePhaseW Ω p q a u ↔ IntegrableOn (fun x ↦ doublePhaseIntegrand p q a x
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1) x‖) (Ω : Set F) volume := by rfl

/-- The subtype of elements of $W^{1,1}_0(\Omega)$ belonging to $W(\Omega)$. -/
abbrev DoublePhaseW (Ω : Opens F) (p q : ℝ) (a : F → ℝ) : Type _ :=
  {u : TauCeti.W1p0 volume Ω 1 // MemDoublePhaseW Ω p q a u}

/-- When $a \ge 0$ is a.e. strongly measurable on $\Omega$, membership in $W(\Omega)$ is equivalent
to finiteness of `doublePhaseModular` on the weak gradient. -/
theorem memDoublePhaseW_iff_modular_lt_top {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    {u : TauCeti.W1p0 volume Ω 1} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x) :
    MemDoublePhaseW Ω p q a u ↔ doublePhaseModular (Ω : Set F) p q a
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1)) < ⊤ :=
  integrableOn_doublePhaseIntegrand_iff_modular_lt_top ha_meas (Lp.aestronglyMeasurable _)
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet ha_nonneg)

/-- For $p, q > 0$, the zero Sobolev function belongs to $W(\Omega)$. -/
theorem MemDoublePhaseW.zero (Ω : Opens F) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ) :
    MemDoublePhaseW Ω p q a 0 := by
  rw [memDoublePhaseW_iff]
  have hgrad : TauCeti.W1p.gradient ((0 : TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1) = 0 :=
    by rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  rw [hgrad]; refine (integrableOn_zero (s := (Ω : Set F)) (μ := volume)).congr_fun_ae ?_
  filter_upwards [Lp.coeFn_zero F 1 (volume.restrict (Ω : Set F))] with x hx
  rw [hx, Pi.zero_apply, norm_zero, doublePhaseIntegrand_zero hp hq]

/-- Scalar multiplication preserves $W(\Omega)$ for $p, q > 0$ and $a \ge 0$ on $\Omega$. -/
theorem MemDoublePhaseW.smul {Ω : Opens F} {p q : ℝ} {a : F → ℝ} {u : TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hq : 0 < q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x) (c : ℝ)
    (hu : MemDoublePhaseW Ω p q a u) : MemDoublePhaseW Ω p q a (c • u) := by
  rw [memDoublePhaseW_iff] at hu ⊢
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1)
  let gcu := TauCeti.W1p.gradient ((c • u : TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1)
  have hgcu_ae : (gcu : F → F) =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ c • gu x := by
    have heq : gcu = c • gu := by
      change TauCeti.W1p.gradient (c • u.1) = c • gu
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
    rw [heq]; exact Lp.coeFn_smul c gu
  have hmeas := aestronglyMeasurable_doublePhaseIntegrand_of_zero_imp hp hq
    (Lp.aestronglyMeasurable gu) (Lp.aestronglyMeasurable gu) (Lp.aestronglyMeasurable gcu)
    hu.aestronglyMeasurable hu.aestronglyMeasurable
    (hgcu_ae.mono fun x hx hg0 _ ↦ by dsimp only at hx; rw [hx, hg0, smul_zero])
  refine (hu.const_mul (max (|c| ^ p) (|c| ^ q))).mono' hmeas ?_
  filter_upwards [hgcu_ae, ae_restrict_of_forall_mem Ω.isOpen.measurableSet ha_nonneg] with x hx hax
  rw [Real.norm_of_nonneg (doublePhaseIntegrand_nonneg hax (norm_nonneg _)), hx, norm_smul,
    Real.norm_eq_abs]
  exact doublePhaseIntegrand_smul_le hax (abs_nonneg c) (norm_nonneg _)

/-- Negation preserves $W(\Omega)$ for $p, q > 0$ and $a \ge 0$ on $\Omega$. -/
theorem MemDoublePhaseW.neg {Ω : Opens F} {p q : ℝ} {a : F → ℝ} {u : TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hq : 0 < q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (hu : MemDoublePhaseW Ω p q a u) : MemDoublePhaseW Ω p q a (-u) := by
  simpa using hu.smul hp hq ha_nonneg (-1 : ℝ)

/-- Addition preserves $W(\Omega)$ for $0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
theorem MemDoublePhaseW.add {Ω : Opens F} {p q : ℝ} {a : F → ℝ} {u v : TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (hu : MemDoublePhaseW Ω p q a u) (hv : MemDoublePhaseW Ω p q a v) :
    MemDoublePhaseW Ω p q a (u + v) := by
  have hq : 0 < q := hp.trans_le hpq
  rw [memDoublePhaseW_iff] at hu hv ⊢
  let gu := TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1)
  let gv := TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 1)
  let guv := TauCeti.W1p.gradient ((u + v : TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1)
  have hguv_ae : (guv : F → F) =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ gu x + gv x := by
    have heq : guv = gu + gv := TauCeti.W1p.gradient_add u.1 v.1
    rw [heq]; exact Lp.coeFn_add gu gv
  have hmeas := aestronglyMeasurable_doublePhaseIntegrand_of_zero_imp hp hq
    (Lp.aestronglyMeasurable gu) (Lp.aestronglyMeasurable gv) (Lp.aestronglyMeasurable guv)
    hu.aestronglyMeasurable hv.aestronglyMeasurable
    (hguv_ae.mono fun x hx h1 h2 ↦ by dsimp only at hx; rw [hx, h1, h2, add_zero])
  refine ((hu.add hv).const_mul (2 ^ q)).mono' hmeas ?_
  filter_upwards [hguv_ae, ae_restrict_of_forall_mem Ω.isOpen.measurableSet ha_nonneg] with x hx hax
  rw [Real.norm_of_nonneg (doublePhaseIntegrand_nonneg hax (norm_nonneg _))]
  exact (doublePhaseIntegrand_le_of_le hp.le hq.le hax (norm_nonneg _)
    (by rw [hx]; exact norm_add_le _ _)).trans
    (doublePhaseIntegrand_add_le hp.le hpq hax (norm_nonneg _) (norm_nonneg _))

/-- Subtraction preserves $W(\Omega)$ for $0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
theorem MemDoublePhaseW.sub {Ω : Opens F} {p q : ℝ} {a : F → ℝ} {u v : TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (hu : MemDoublePhaseW Ω p q a u) (hv : MemDoublePhaseW Ω p q a v) :
    MemDoublePhaseW Ω p q a (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hp hpq ha_nonneg (hv.neg hp (hp.trans_le hpq) ha_nonneg)

/-- The homogeneous double-phase energy space $W(\Omega)$ as an $\mathbb{R}$-submodule of
`TauCeti.W1p0 volume Ω 1` for $0 < p \le q$ and $a \ge 0$ on $\Omega$. -/
def doublePhaseWSubmodule (Ω : Opens F) {p q : ℝ} {a : F → ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x) :
    Submodule ℝ (TauCeti.W1p0 volume Ω 1) where
  carrier := {u | MemDoublePhaseW Ω p q a u}
  zero_mem' := MemDoublePhaseW.zero Ω hp (hp.trans_le hpq) a
  add_mem' hu hv := hu.add hp hpq ha_nonneg hv
  smul_mem' c _ hu := hu.smul hp (hp.trans_le hpq) ha_nonneg c

@[simp, grind =]
theorem mem_doublePhaseWSubmodule_iff {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (u : TauCeti.W1p0 volume Ω 1) :
    u ∈ doublePhaseWSubmodule Ω hp hpq ha_nonneg ↔ MemDoublePhaseW Ω p q a u := Iff.rfl

/-- Every smooth compactly supported test function $\varphi \in C_c^\infty(\Omega)$ belongs to
$W(\Omega)$ whenever $p, q > 0$ and $a$ is locally integrable on $\Omega$. -/
theorem memDoublePhaseW_ofTestFunction_of_locallyIntegrableOn {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha_loc : LocallyIntegrableOn a (Ω : Set F) volume) (φ : 𝓓(Ω, ℝ)) :
    MemDoublePhaseW Ω p q a ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  rw [memDoublePhaseW_iff]
  let K : Set F := tsupport (φ : F → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport
  have ha_ind : Integrable (K.indicator a) (volume.restrict (Ω : Set F)) :=
    ((integrable_indicator_iff hK_cpt.isClosed.measurableSet).mpr
      (ha_loc.integrableOn_compact_subset φ.tsupport_subset hK_cpt)).mono_measure
      Measure.restrict_le_self
  have hgrad_cont := TauCeti.continuous_gradient_testFunction φ
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hgrad_cont.continuousOn
  let B : ℝ := max M 0
  have hgrad_zero : ∀ x ∉ K, ∇ (φ : F → ℝ) x = 0 := fun x hxK ↦
    Function.notMem_support.mp fun hs ↦ hxK ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ)
      (Function.support_comp_subset (map_zero (InnerProductSpace.toDual ℝ F).symm) _ hs))
  have hgrad_ae : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ)
      =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ ∇ (φ : F → ℝ) x := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]; exact TauCeti.gradientTestFunctionLp_apply_ae 1 φ
  have hind_K : Integrable (K.indicator (fun _ : F ↦ B ^ p)) (volume.restrict (Ω : Set F)) :=
    ((integrable_indicator_iff hK_cpt.isClosed.measurableSet).mpr
      (integrableOn_const hK_cpt.measure_lt_top.ne)).mono_measure Measure.restrict_le_self
  have hae_eq : (fun x ↦ doublePhaseIntegrand p q a x
      ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x‖)
      =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ doublePhaseIntegrand p q (K.indicator a) x ‖∇ (φ : F → ℝ) x‖ := by
    filter_upwards [hgrad_ae] with x hx
    rw [hx, doublePhaseIntegrand_apply, doublePhaseIntegrand_apply]
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hgrad_zero x hxK, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
  refine (hind_K.add (ha_ind.norm.const_mul (B ^ q))).mono'
    ((aestronglyMeasurable_doublePhaseIntegrand_norm ha_ind.aestronglyMeasurable
      hgrad_cont.aestronglyMeasurable).congr hae_eq.symm) ?_
  filter_upwards [hae_eq] with x hx
  rw [hx, Pi.add_apply]; by_cases hxK : x ∈ K
  · simp only [doublePhaseIntegrand_apply, indicator_of_mem hxK]
    have hb : ‖∇ (φ : F → ℝ) x‖ ≤ B := (hM x hxK).trans (le_max_left M 0)
    have hp_le := Real.rpow_le_rpow (norm_nonneg _) hb hp.le
    have hq_le := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hb hq.le)
      (norm_nonneg (a x))
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    linarith
  · simp [hxK, hgrad_zero x hxK, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

/-- Every smooth compactly supported test function $\varphi \in C_c^\infty(\Omega)$ belongs to
$W(\Omega)$ when $p, q > 0$ and $a$ is bounded and a.e. strongly measurable on $\Omega$. -/
theorem memDoublePhaseW_ofTestFunction {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha_bdd : ∃ C, ∀ x ∈ (Ω : Set F), |a x| ≤ C) (φ : 𝓓(Ω, ℝ)) :
    MemDoublePhaseW Ω p q a ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ := by
  obtain ⟨C, hC⟩ := ha_bdd
  refine memDoublePhaseW_ofTestFunction_of_locallyIntegrableOn hp hq
    ((locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr fun K hKΩ hK ↦ ?_) φ
  refine (integrableOn_const hK.measure_lt_top.ne (C := max C 0)).mono'
    (ha_meas.mono_measure (Measure.restrict_mono hKΩ le_rfl)) ?_
  filter_upwards [ae_restrict_of_forall_mem hK.isClosed.measurableSet fun x hx ↦ hC x (hKΩ hx)]
    with x hx
  rw [Real.norm_eq_abs]; exact hx.trans (le_max_left C 0)

/-- The Luxemburg-type Sobolev norm
$\|u\|_{W(\Omega)} = \|u\|_{L^1(\Omega)} + \|\nabla u\|_{L_M(\Omega)}$ on $W^{1,1}_0(\Omega)$. -/
def doublePhaseWNorm (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p0 volume Ω 1) : ℝ :=
  ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1)‖ +
    doublePhaseLuxemburgNorm (Ω : Set F) p q a (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1))

theorem doublePhaseWNorm_def (Ω : Opens F) (p q : ℝ) (a : F → ℝ) (u : TauCeti.W1p0 volume Ω 1) :
    doublePhaseWNorm Ω p q a u = ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1)‖ +
      doublePhaseLuxemburgNorm (Ω : Set F) p q a
        (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1)) := by rfl

/-- For $p, q > 0$, the $W(\Omega)$-norm of $0$ is $0$. -/
theorem doublePhaseWNorm_zero (Ω : Opens F) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ) :
    doublePhaseWNorm Ω p q a 0 = 0 := by
  have hval : TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1) = 0 := by
    rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hgrad : TauCeti.W1p.gradient ((0 : TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1) = 0 :=
    by rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  rw [doublePhaseWNorm_def, hval, hgrad, norm_zero, zero_add, doublePhaseLuxemburgNorm_def,
    doublePhaseLuxemburgENorm_congr_ae (Lp.coeFn_zero F 1 (volume.restrict (Ω : Set F))),
    doublePhaseLuxemburgENorm_zero (Ω : Set F) hp hq a, ENNReal.toReal_zero]

/-- Convergence $u_k \to u$ in the strong topology of $W(\Omega)$. -/
def TendstoInDoublePhaseW (Ω : Opens F) (p q : ℝ) (a : F → ℝ)
    (uSeq : ℕ → TauCeti.W1p0 volume Ω 1) (u : TauCeti.W1p0 volume Ω 1) : Prop :=
  Tendsto (fun k ↦ doublePhaseWNorm Ω p q a (uSeq k - u)) atTop (𝓝 0)

theorem tendstoInDoublePhaseW_def (Ω : Opens F) (p q : ℝ) (a : F → ℝ)
    (uSeq : ℕ → TauCeti.W1p0 volume Ω 1) (u : TauCeti.W1p0 volume Ω 1) :
    TendstoInDoublePhaseW Ω p q a uSeq u ↔
      Tendsto (fun k ↦ doublePhaseWNorm Ω p q a (uSeq k - u)) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem tendstoInDoublePhaseW_iff (Ω : Opens F) (p q : ℝ) (a : F → ℝ)
    (uSeq : ℕ → TauCeti.W1p0 volume Ω 1) (u : TauCeti.W1p0 volume Ω 1) :
    TendstoInDoublePhaseW Ω p q a uSeq u ↔
      Tendsto (fun k ↦ doublePhaseWNorm Ω p q a (uSeq k - u)) atTop (𝓝 0) := by rfl

/-- **Equivalence of $W(\Omega)$-norm convergence and $L^1$ + modular convergence**: for
$0 < p \le q$, $a \ge 0$ on $\Omega$, and $u_k, u \in W(\Omega)$, $u_k \to u$ in $W(\Omega)$ iff
$u_k \to u$ in $L^1(\Omega)$ and $\int_\Omega M(x, \|\nabla(u_k - u)(x)\|)\,dx \to 0$. -/
theorem tendstoInDoublePhaseW_iff_L1_and_modular {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    {uSeq : ℕ → TauCeti.W1p0 volume Ω 1} {u : TauCeti.W1p0 volume Ω 1}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    (huSeq : ∀ k, MemDoublePhaseW Ω p q a (uSeq k)) (hu : MemDoublePhaseW Ω p q a u) :
    TendstoInDoublePhaseW Ω p q a uSeq u ↔
      Tendsto (fun k ↦ TauCeti.W1p.value (uSeq k : TauCeti.W1p volume Ω 1)) atTop
          (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1))) ∧
        Tendsto (fun k ↦ ∫ x in (Ω : Set F), doublePhaseIntegrand p q a x
          ‖TauCeti.W1p.gradient ((uSeq k - u : TauCeti.W1p0 volume Ω 1) :
            TauCeti.W1p volume Ω 1) x‖) atTop (𝓝 0) := by
  have hval_eq : ∀ k, ‖TauCeti.W1p.value ((uSeq k - u : TauCeti.W1p0 volume Ω 1) :
      TauCeti.W1p volume Ω 1)‖ =
      ‖TauCeti.W1p.value (uSeq k : TauCeti.W1p volume Ω 1) -
        TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1)‖ := fun k ↦ by
    rw [AddSubgroupClass.coe_sub, ← TauCeti.W1p.valueL_apply, map_sub,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have hadd_zero : ∀ A B : ℕ → ℝ, (∀ k, 0 ≤ A k) → (∀ k, 0 ≤ B k) →
      (Tendsto (fun k ↦ A k + B k) atTop (𝓝 0) ↔
        Tendsto A atTop (𝓝 0) ∧ Tendsto B atTop (𝓝 0)) := fun A B hA hB ↦
    ⟨fun h ↦ ⟨squeeze_zero hA (fun k ↦ le_add_of_nonneg_right (hB k)) h,
      squeeze_zero hB (fun k ↦ le_add_of_nonneg_left (hA k)) h⟩,
      fun ⟨ha, hb⟩ ↦ by simpa using ha.add hb⟩
  rw [tendstoInDoublePhaseW_iff]; simp_rw [doublePhaseWNorm_def]
  rw [hadd_zero _ _ (fun _ ↦ norm_nonneg _)
    (fun _ ↦ by rw [doublePhaseLuxemburgNorm_def]; exact ENNReal.toReal_nonneg)]
  simp_rw [hval_eq, ← tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_doublePhaseLuxemburgNorm_zero_iff_tendsto_modular Ω.isOpen.measurableSet hp hpq
    ha_nonneg (fun k ↦ (memDoublePhaseW_iff Ω p q a (uSeq k - u)).mp
      ((huSeq k).sub hp hpq ha_nonneg hu))]

/-- Non-vacuity positive witness: on any nonempty open $\Omega \subseteq F$, there exists a nonzero
$u \in W^{1,1}_0(\Omega)$ in $W(\Omega)$ when $p, q > 0$ and $a$ is locally integrable. -/
theorem exists_ne_zero_memDoublePhaseW {Ω : Opens F} (hΩ : (Ω : Set F).Nonempty)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : F → ℝ)
    (ha_loc : LocallyIntegrableOn a (Ω : Set F) volume) :
    ∃ u : TauCeti.W1p0 volume Ω 1, u ≠ 0 ∧ MemDoublePhaseW Ω p q a u := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, -, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  refine ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, fun hu0 ↦ ?_,
    memDoublePhaseW_ofTestFunction_of_locallyIntegrableOn hp hq ha_loc φ⟩
  have hphi0 : φ = 0 :=
    TauCeti.W1p.ofTestFunctionₗ_injective (by simpa using congrArg Subtype.val hu0)
  have hgx0 : g x = 0 := by simpa [φ] using congrArg (fun ψ : 𝓓(Ω, ℝ) ↦ ψ x) hphi0
  linarith

/-- Non-vacuity negative witness: on $(-1, 1) \subset \mathbb{R}$, for any $p \in \mathbb{R}$ and
$q > 1$ with $a \equiv 1$, there exists $u \in W^{1,1}_0((-1, 1))$ with $u \notin W((-1, 1))$. -/
theorem exists_not_memDoublePhaseW_unitBall (p : ℝ) {q : ℝ} (hq : 1 < q) :
    let Ω : Opens ℝ := ⟨Metric.ball (0 : ℝ) 1, Metric.isOpen_ball⟩
    ∃ u : TauCeti.W1p0 volume Ω 1, ¬ MemDoublePhaseW Ω p q (fun _ ↦ 1) u := by
  intro Ω
  have hΩ_eq : Ω = ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ := by ext x; simp [Ω, Real.ball_eq_Ioo]
  rw [hΩ_eq]; let Ω' : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  let g : ℝ → ℝ := (Ioo 0 1).indicator fun x ↦ x ^ (-1 / q)
  have hg01 : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / q)) (Ioo 0 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hq0).mpr hq)
  have hgi : IntegrableOn g (Ioo (-1) 1) volume :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hg01).mono_measure Measure.restrict_le_self
  let c₀ : ℝ := (∫ s in (-1 : ℝ)..1, g s) / 2
  let w : ℝ → ℝ := fun t ↦ g t - c₀
  have hwi : IntegrableOn w (Ioo (-1) 1) volume :=
    hgi.sub (integrableOn_const (by rw [Real.volume_Ioo]; norm_num))
  have hw0 : ∫ s in (-1 : ℝ)..1, w s = 0 := by
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hgi)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    dsimp [c₀]; ring
  let v : ℝ → ℝ := fun t ↦ ∫ s in (-1 : ℝ)..t, w s
  have hvc : ContinuousOn v (Icc (-1) 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hwi (by norm_num)
  have hv_lp : MemLp v 1 (volume.restrict (Ω' : Set ℝ)) :=
    hvc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 1
  have hw_lp : MemLp w 1 (volume.restrict (Ω' : Set ℝ)) := memLp_one_iff_integrable.mpr hwi
  have hdf : TauCeti.HasWeakFDerivOn volume Ω' (hv_lp.toLp v)
      (fun x ↦ innerSL ℝ ((hw_lp.toLp w) x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun r ↦ ?_
    have hr : TauCeti.HasWeakLineDerivOn volume Ω' v (r • w) r := by
      simpa using (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hwi).smul_direction r
    refine (hr.congr_ae hv_lp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hw_lp.coeFn_toLp] with x hx; simp [hx, innerSL_apply_apply]
  let u₁ : TauCeti.W1p volume Ω' 1 := TauCeti.W1p.mk (hv_lp.toLp v) (hw_lp.toLp w) hdf
  have hu₁_mem0 : u₁ ∈ TauCeti.w1p0Submodule volume Ω' 1 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.one_ne_top
      (by simpa [Ω'] using Metric.isBounded_Ioo (-1 : ℝ) 1)
      (g := v) (by simpa [Ω', closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] using hvc)
      (fun t ht ↦ ?_) (by rw [TauCeti.W1p.value_mk]; exact hv_lp.coeFn_toLp)
    simp only [Ω', Opens.coe_mk, frontier_Ioo (by norm_num : (-1 : ℝ) < 1),
      mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl; · exact intervalIntegral.integral_same
    · exact hw0
  refine ⟨⟨u₁, hu₁_mem0⟩, fun hu_mem ↦ ?_⟩
  rw [memDoublePhaseW_iff] at hu_mem
  have hsub01 : Ioo (0 : ℝ) 1 ⊆ (Ω' : Set ℝ) := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hrec_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ ↦
        (2 : ℝ) ^ q * (doublePhaseIntegrand p q (fun _ ↦ 1) x ‖TauCeti.W1p.gradient u₁ x‖ +
          |c₀| ^ q)) (Ioo 0 1) volume :=
      ((hu_mem.mono_set hsub01).add
        (integrableOn_const (by rw [Real.volume_Ioo]; norm_num))).const_mul (2 ^ q)
    refine hdom.mono' ((measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable) ?_
    have hw_ae01 : (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] w := by
      rw [TauCeti.W1p.gradient_mk]
      exact hw_lp.coeFn_toLp.filter_mono (ae_mono (Measure.restrict_mono hsub01 le_rfl))
    filter_upwards [hw_ae01, ae_restrict_mem measurableSet_Ioo] with x hwx hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    have htri : x ^ (-1 / q) ≤ ‖w x‖ + |c₀| := by
      have hw_def : x ^ (-1 / q) = w x + c₀ := by simp [w, g, indicator_of_mem hx]
      rw [hw_def, Real.norm_eq_abs]; exact (le_abs_self _).trans (abs_add_le _ _)
    have h2q : (‖w x‖ + |c₀|) ^ q ≤ (2 : ℝ) ^ q * (‖w x‖ ^ q + |c₀| ^ q) := by
      simpa only [doublePhaseIntegrand_apply, zero_mul, add_zero] using
        doublePhaseIntegrand_add_le (a := fun _ : ℝ ↦ (0 : ℝ)) (x := x) (p := q) (q := q)
          hq0.le le_rfl le_rfl (norm_nonneg (w x)) (abs_nonneg c₀)
    calc
      x ^ (-1 : ℝ) = (x ^ (-1 / q)) ^ q := by
        rw [← Real.rpow_mul hx.1.le, neg_div, neg_mul, div_mul_cancel₀ 1 hq0.ne']
      _ ≤ (‖w x‖ + |c₀|) ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hx.1.le _) htri hq0.le
      _ ≤ (2 : ℝ) ^ q * (‖w x‖ ^ q + |c₀| ^ q) := h2q
      _ ≤ (2 : ℝ) ^ q * (doublePhaseIntegrand p q (fun _ ↦ 1) x ‖TauCeti.W1p.gradient u₁ x‖ +
            |c₀| ^ q) := by
          gcongr; rw [hwx, doublePhaseIntegrand_apply, one_mul]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) p)
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrec_int) (by norm_num)

end EnergySpace

/-! ### Carathéodory measurability and generalized Vitali convergence -/

section Vitali

/-- **Carathéodory superposition measurability**: if $G(x, y, z)$ is a.e. strongly measurable in
$x$ for each fixed $(y, z)$ and continuous in $(y, z)$ for $\mu$-a.e. $x$, then
$x \mapsto G(x, u(x), g(x))$ is a.e. strongly measurable for a.e. strongly measurable $u, g$. -/
theorem aestronglyMeasurable_caratheodory {X Y Z E : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [PseudoMetrizableSpace E] {μ : Measure X} {G : X → Y → Z → E}
    (hG_meas : ∀ y z, AEStronglyMeasurable (fun x ↦ G x y z) μ)
    (hG_cont : ∀ᵐ x ∂μ, Continuous (fun p : Y × Z ↦ G x p.1 p.2))
    {u : X → Y} {g : X → Z} (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ G x (u x) (g x)) μ := by
  let fg : X → Y × Z := fun x ↦ (u x, g x)
  have hfg : AEStronglyMeasurable fg μ := hu.prodMk hg
  let sSeq : ℕ → SimpleFunc X (Y × Z) := hfg.stronglyMeasurable_mk.approx
  have hs_meas : ∀ n, AEStronglyMeasurable (fun x ↦ G x (sSeq n x).1 (sSeq n x).2) μ := fun n ↦ by
    have hsum : (fun x ↦ G x (sSeq n x).1 (sSeq n x).2) =
        fun x ↦ ∑ p ∈ (sSeq n).range, ((sSeq n) ⁻¹' {p}).indicator (fun y ↦ G y p.1 p.2) x := by
      ext x; rw [Finset.sum_eq_single (sSeq n x)]; · simp
      · exact fun p _ hp_ne ↦ indicator_of_notMem (by simpa [eq_comm] using hp_ne) _
      · exact fun hnot ↦ False.elim (hnot ((sSeq n).mem_range_self x))
    rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦
      (hG_meas p.1 p.2).indicator ((sSeq n).measurableSet_fiber p)
  refine aestronglyMeasurable_of_tendsto_ae atTop hs_meas ?_
  filter_upwards [hG_cont, hfg.ae_eq_mk] with x hcont hmk
  exact (hcont.tendsto (fg x)).comp (hmk ▸ hfg.stronglyMeasurable_mk.tendsto_approx x)

private lemma unifIntegrable_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} {f : ι → X → ℝ} (hf : UnifIntegrable f 1 μ) (c : ℝ) :
    UnifIntegrable (fun i x ↦ c * f i x) 1 μ := by
  refine unifIntegrable_iff.mpr fun ε hε ↦ ?_
  by_cases hc : c = 0
  · exact ⟨1, zero_lt_one, fun i s _ ↦ by simp [hc]⟩
  · obtain ⟨δ, hδ, hbound⟩ :=
      unifIntegrable_iff.mp hf (ε / ‖c‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top)
    exact ⟨δ, hδ, fun i s hμs ↦ ((eLpNorm_const_smul c (f i) 1 (μ.restrict s)).trans_le
      (mul_le_mul_right (hbound i s hμs) ‖c‖ₑ)).trans_eq
        (ENNReal.mul_div_cancel (eNorm_pos.mpr hc).ne' eNorm_ne_top)⟩

private lemma norm_integral_le_toReal_eLpNorm_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) : ‖∫ x, f x ∂μ‖ ≤ (eLpNorm f 1 μ).toReal := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  exact norm_integral_le_integral_norm f

/-- **Generalized $\Delta_2$-modular Vitali convergence (sufficiency)**: on a finite measure space,
if $\Phi(x, \cdot)$ is nonnegative, monotone, and continuous on $[0, \infty)$ with $\Phi(x, 0) = 0$
and uniform $\Delta_2$ growth $\Phi(x, 2 t) \le C \Phi(x, t)$, then $\xi_k \to \xi_0$ in measure and
uniform integrability of $\{\Phi(\cdot, \|\xi_k\|)\}_k$ imply
$\int \Phi(x, \|\xi_k - \xi_0\|)\,d\mu \to 0$. -/
theorem tendsto_modular_of_unifIntegrable_and_tendstoInMeasure {X G : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup G] {μ : Measure X} [IsFiniteMeasure μ] {Φ : X → ℝ → ℝ}
    (hΦ_zero : ∀ x, Φ x 0 = 0) (hΦ_nonneg : ∀ x, ∀ t ≥ 0, 0 ≤ Φ x t)
    (hΦ_mono : ∀ x, MonotoneOn (Φ x) (Ici 0)) (hΦ_cont : ∀ x, ContinuousOn (Φ x) (Ici 0))
    (hΦ_delta2 : ∃ C > 0, ∀ x, ∀ t ≥ 0, Φ x (2 * t) ≤ C * Φ x t) {ξ : ℕ → X → G} {ξ₀ : X → G}
    (hξ_int : ∀ k, Integrable (fun x ↦ Φ x ‖ξ k x‖) μ) (hξ₀_int : Integrable (fun x ↦ Φ x ‖ξ₀ x‖) μ)
    (hdiff_meas : ∀ k, AEStronglyMeasurable (fun x ↦ Φ x ‖ξ k x - ξ₀ x‖) μ)
    (h_tm : TendstoInMeasure μ ξ atTop ξ₀) (h_ui : UnifIntegrable (fun k x ↦ Φ x ‖ξ k x‖) 1 μ) :
    Tendsto (fun k ↦ ∫ x, Φ x ‖ξ k x - ξ₀ x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := hΦ_delta2
  let f : ℕ → X → ℝ := fun k x ↦ Φ x ‖ξ k x - ξ₀ x‖
  have hf_bound : ∀ k x, ‖f k x‖ ≤ C * Φ x ‖ξ k x‖ + C * Φ x ‖ξ₀ x‖ := fun k x ↦ by
    rw [Real.norm_of_nonneg (hΦ_nonneg x _ (norm_nonneg _))]
    have hmax_nn : 0 ≤ max ‖ξ k x‖ ‖ξ₀ x‖ := (norm_nonneg _).trans (le_max_left _ _)
    have h1 : ‖ξ k x - ξ₀ x‖ ≤ 2 * max ‖ξ k x‖ ‖ξ₀ x‖ := by
      linarith [norm_sub_le (ξ k x) (ξ₀ x), le_max_left ‖ξ k x‖ ‖ξ₀ x‖, le_max_right ‖ξ k x‖ ‖ξ₀ x‖]
    refine (hΦ_mono x (norm_nonneg _) (mul_nonneg zero_le_two hmax_nn) h1).trans
      ((hC x _ hmax_nn).trans ?_)
    rw [← mul_add]; gcongr
    rcases max_cases ‖ξ k x‖ ‖ξ₀ x‖ with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact le_add_of_nonneg_right (hΦ_nonneg x _ (norm_nonneg _))
    · rw [hm]; exact le_add_of_nonneg_left (hΦ_nonneg x _ (norm_nonneg _))
  have hf_ui : UnifIntegrable f 1 μ := by
    have hui0 : UnifIntegrable (fun _ : ℕ ↦ fun x ↦ C * Φ x ‖ξ₀ x‖) 1 μ :=
      unifIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.mpr (hξ₀_int.const_mul C))
    refine ((unifIntegrable_const_mul h_ui C).add hui0).ae_mono hdiff_meas fun k ↦
      Eventually.of_forall fun x ↦ ?_
    have hrhs_nn : 0 ≤ C * Φ x ‖ξ k x‖ + C * Φ x ‖ξ₀ x‖ :=
      add_nonneg (mul_nonneg hC_pos.le (hΦ_nonneg x _ (norm_nonneg _)))
        (mul_nonneg hC_pos.le (hΦ_nonneg x _ (norm_nonneg _)))
    exact eNorm_le_iff_norm_le.mpr ((hf_bound k x).trans_eq (Real.norm_of_nonneg hrhs_nn).symm)
  have heLp : Tendsto (fun k ↦ eLpNorm (f k) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, -, hae⟩ := (h_tm.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    simpa only [sub_zero] using tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
      (fun j ↦ hdiff_meas (ns (ms j))) (MemLp.zero (p := 1) (μ := μ)) (hf_ui.comp (ns ∘ ms)) <| by
        filter_upwards [hae] with x hx
        have hnhds : Tendsto (fun j ↦ ‖ξ (ns (ms j)) x - ξ₀ x‖) atTop (𝓝[≥] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_iff_norm_sub_tendsto_zero.mp hx) (Eventually.of_forall fun _ ↦ norm_nonneg _)
        have ht := (hΦ_cont x 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto.comp hnhds
        rwa [hΦ_zero x] at ht
  exact squeeze_zero_norm (fun k ↦ norm_integral_le_toReal_eLpNorm_one
    ((((hξ_int k).const_mul C).add (hξ₀_int.const_mul C)).mono' (hdiff_meas k)
      (Eventually.of_forall (hf_bound k))))
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp)

/-- **Generalized Vitali Convergence Theorem for the double-phase modular**: on a finite measure
space with $1 \le p \le q$ and $a \ge 0$ $\mu$-a.e., $\int M(x, \|\xi_k - \xi_0\|)\,d\mu \to 0$
holds iff $\{M(\cdot, \|\xi_k\|)\}_k$ is uniformly integrable and $\xi_k \to \xi_0$ in measure. -/
theorem tendsto_doublePhaseModular_iff_unifIntegrable_and_tendstoInMeasure {X G : Type*}
    [MeasurableSpace X] [SeminormedAddCommGroup G] {μ : Measure X} [IsFiniteMeasure μ]
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {a : X → ℝ} (ha_meas : AEStronglyMeasurable a μ) (ha_nonneg : ∀ᵐ x ∂μ, 0 ≤ a x)
    {ξ : ℕ → X → G} {ξ₀ : X → G}
    (hξ_meas : ∀ k, AEStronglyMeasurable (ξ k) μ) (hξ₀_meas : AEStronglyMeasurable ξ₀ μ)
    (hξ_int : ∀ k, Integrable (fun x ↦ doublePhaseIntegrand p q a x ‖ξ k x‖) μ)
    (hξ₀_int : Integrable (fun x ↦ doublePhaseIntegrand p q a x ‖ξ₀ x‖) μ) :
    Tendsto (fun k ↦ ∫ x, doublePhaseIntegrand p q a x ‖ξ k x - ξ₀ x‖ ∂μ) atTop (𝓝 0) ↔
      UnifIntegrable (fun k x ↦ doublePhaseIntegrand p q a x ‖ξ k x‖) 1 μ ∧
        TendstoInMeasure μ ξ atTop ξ₀ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  refine ⟨fun hlim ↦ ?_, fun ⟨hui, htm⟩ ↦ ?_⟩
  · let f : ℕ → X → ℝ := fun k x ↦ doublePhaseIntegrand p q a x ‖ξ k x - ξ₀ x‖
    have hf_meas : ∀ k, AEStronglyMeasurable (f k) μ := fun k ↦
      aestronglyMeasurable_doublePhaseIntegrand_norm ha_meas ((hξ_meas k).sub hξ₀_meas)
    have hf_nn : ∀ k, 0 ≤ᵐ[μ] f k := fun _ ↦
      ha_nonneg.mono fun x hx ↦ doublePhaseIntegrand_nonneg hx (norm_nonneg _)
    have hf_int : ∀ k, Integrable (f k) μ := fun k ↦ by
      refine (((hξ_int k).add hξ₀_int).const_mul (2 ^ q)).mono' (hf_meas k) ?_
      filter_upwards [ha_nonneg] with x hx
      rw [Real.norm_of_nonneg (doublePhaseIntegrand_nonneg hx (norm_nonneg _))]
      exact (doublePhaseIntegrand_le_of_le hp0.le hq0.le hx (norm_nonneg _) (norm_sub_le _ _)).trans
        (doublePhaseIntegrand_add_le hp0.le hpq hx (norm_nonneg _) (norm_nonneg _))
    have heLp_eq : ∀ k, ∫ x, f k x ∂μ = (eLpNorm (f k) 1 μ).toReal := fun k ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (hf_nn k) (hf_meas k),
        eLpNorm_one_eq_lintegral_eNorm (hf_meas k)]
      exact congrArg ENNReal.toReal
        (lintegral_congr_ae ((hf_nn k).mono fun x hx ↦ (Real.eNorm_of_nonneg hx).symm))
    have heLp_zero : Tendsto (fun k ↦ eLpNorm (f k) 1 μ) atTop (𝓝 0) := by
      have hof := ENNReal.tendsto_ofReal (hlim.congr heLp_eq)
      rw [ENNReal.ofReal_zero] at hof
      exact hof.congr fun k ↦
        ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr (hf_int k)).eLpNorm_lt_top.ne
    have hf_ui : UnifIntegrable f 1 μ := unifIntegrable_of_tendsto_Lp_zero le_rfl ENNReal.one_ne_top
      (fun k ↦ memLp_one_iff_integrable.mpr (hf_int k)) heLp_zero
    have hξ_ui : UnifIntegrable (fun k x ↦ doublePhaseIntegrand p q a x ‖ξ k x‖) 1 μ := by
      have hui0 : UnifIntegrable (fun _ : ℕ ↦ fun x ↦ 2 ^ q * doublePhaseIntegrand p q a x ‖ξ₀ x‖)
          1 μ := unifIntegrable_const le_rfl ENNReal.one_ne_top
        (memLp_one_iff_integrable.mpr (hξ₀_int.const_mul (2 ^ q)))
      refine ((unifIntegrable_const_mul hf_ui (2 ^ q)).add hui0).ae_mono
        (fun k ↦ (hξ_int k).aestronglyMeasurable) fun k ↦ ?_
      filter_upwards [ha_nonneg] with x hx
      have htri : ‖ξ k x‖ ≤ ‖ξ k x - ξ₀ x‖ + ‖ξ₀ x‖ := by
        simpa using norm_add_le (ξ k x - ξ₀ x) (ξ₀ x)
      have hnn := doublePhaseIntegrand_nonneg (p := p) (q := q) hx (norm_nonneg (ξ k x))
      have hdom : doublePhaseIntegrand p q a x ‖ξ k x‖ ≤
          2 ^ q * f k x + 2 ^ q * doublePhaseIntegrand p q a x ‖ξ₀ x‖ := by
        rw [← mul_add]
        exact (doublePhaseIntegrand_le_of_le hp0.le hq0.le hx (norm_nonneg _) htri).trans
          (doublePhaseIntegrand_add_le hp0.le hpq hx (norm_nonneg _) (norm_nonneg _))
      exact eNorm_le_iff_norm_le.mpr ((Real.norm_of_nonneg hnn).trans_le
        (hdom.trans_eq (Real.norm_of_nonneg (hnn.trans hdom)).symm))
    refine ⟨hξ_ui, tendstoInMeasure_iff_norm.mpr fun ε hε ↦ ?_⟩
    have hεp : 0 < ENNReal.ofReal (ε ^ p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε p)
    have hmarkov : ∀ k, μ {x | ε ≤ ‖ξ k x - ξ₀ x‖} ≤
        eLpNorm (f k) 1 μ / ENNReal.ofReal (ε ^ p) := fun k ↦ by
      rw [ENNReal.le_div_iff_mul_le (.inl hεp.ne') (.inl ENNReal.ofReal_ne_top),
        mul_comm, eLpNorm_one_eq_lintegral_eNorm (hf_meas k)]
      have hs : ({x | ε ≤ ‖ξ k x - ξ₀ x‖} : Set X) =ᵐ[μ]
          ({x | ε ≤ ‖ξ k x - ξ₀ x‖} ∩ {x | 0 ≤ a x}) := by
        filter_upwards [ha_nonneg] with x hx; simp [hx]
      rw [measure_congr hs]
      refine le_trans (mul_le_mul_right (measure_mono fun x (hx : x ∈ _) ↦ ?_) _)
        (mul_meas_ge_le_lintegral₀ (hf_meas k).aemeasurable.eNorm (ENNReal.ofReal (ε ^ p)))
      have hpow_le : ε ^ p ≤ f k x := (Real.rpow_le_rpow hε.le hx.1 hp0.le).trans
        (le_add_of_nonneg_right (mul_nonneg hx.2 (Real.rpow_nonneg (norm_nonneg _) q)))
      exact (ENNReal.ofReal_le_ofReal hpow_le).trans_eq
        (Real.eNorm_of_nonneg (doublePhaseIntegrand_nonneg hx.2 (norm_nonneg _))).symm
    have hdiv0 : Tendsto (fun k ↦ eLpNorm (f k) 1 μ / ENNReal.ofReal (ε ^ p)) atTop (𝓝 0) := by
      simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const heLp_zero (.inr hεp.ne')
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0 (fun _ ↦ zero_le)
      hmarkov
  · let aPos : X → ℝ := fun x ↦ max (a x) 0
    have haPos_meas : AEStronglyMeasurable aPos μ :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable ha_meas
    have ha_eq : ∀ g : X → G, (fun x ↦ doublePhaseIntegrand p q aPos x ‖g x‖) =ᵐ[μ]
        fun x ↦ doublePhaseIntegrand p q a x ‖g x‖ := fun g ↦
      ha_nonneg.mono fun x hx ↦ by simp [aPos, max_eq_left hx]
    exact (tendsto_modular_of_unifIntegrable_and_tendstoInMeasure
      (Φ := doublePhaseIntegrand p q aPos) (fun x ↦ doublePhaseIntegrand_zero hp0 hq0 aPos x)
      (fun x _ ht ↦ doublePhaseIntegrand_nonneg (le_max_right _ _) ht)
      (fun x ↦ doublePhaseIntegrand_mono hp0.le hq0.le (le_max_right _ _))
      (fun x ↦ (continuous_doublePhaseIntegrand hp0.le hq0.le aPos x).continuousOn)
      ⟨2 ^ q, by positivity, fun x _ ht ↦ doublePhaseIntegrand_two_mul_le aPos x hpq ht⟩
      (fun k ↦ (hξ_int k).congr (ha_eq (ξ k)).symm) (hξ₀_int.congr (ha_eq ξ₀).symm)
      (fun k ↦ aestronglyMeasurable_doublePhaseIntegrand_norm haPos_meas
        ((hξ_meas k).sub hξ₀_meas))
      htm (hui.ae_eq fun k ↦ (ha_eq (ξ k)).symm)).congr
      fun k ↦ integral_congr_ae (ha_eq (fun x ↦ ξ k x - ξ₀ x))

/-- **Carathéodory Vitali Convergence Theorem**: on a finite measure space, if $G(x, \cdot, \cdot)$
is continuous $\mu$-a.e., $u_k \to u$ and $g_k \to g$ in measure, each $G(\cdot, u_k, g_k)$ and
$G(\cdot, u, g)$ is integrable, and $\{G(\cdot, u_k, g_k)\}_k$ is uniformly integrable, then
$\int G(x, u_k(x), g_k(x))\,d\mu \to \int G(x, u(x), g(x))\,d\mu$. -/
theorem tendsto_integral_caratheodory_of_tendstoInMeasure_and_unifIntegrable
    {X Y Z : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] {G : X → Y → Z → ℝ}
    (hG_cont : ∀ᵐ x ∂μ, Continuous (fun p : Y × Z ↦ G x p.1 p.2))
    {uSeq : ℕ → X → Y} {u : X → Y} {gSeq : ℕ → X → Z} {g : X → Z}
    (hu_tm : TendstoInMeasure μ uSeq atTop u) (hg_tm : TendstoInMeasure μ gSeq atTop g)
    (h_int : ∀ k, Integrable (fun x ↦ G x (uSeq k x) (gSeq k x)) μ)
    (h₀_int : Integrable (fun x ↦ G x (u x) (g x)) μ)
    (h_ui : UnifIntegrable (fun k x ↦ G x (uSeq k x) (gSeq k x)) 1 μ) :
    Tendsto (fun k ↦ ∫ x, G x (uSeq k x) (gSeq k x) ∂μ) atTop
      (𝓝 (∫ x, G x (u x) (g x) ∂μ)) := by
  let H : ℕ → X → ℝ := fun k x ↦ G x (uSeq k x) (gSeq k x)
  let H₀ : X → ℝ := fun x ↦ G x (u x) (g x)
  have heLp : Tendsto (fun k ↦ eLpNorm (H k - H₀) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨m₁, hm₁, hu_ae⟩ := (hu_tm.comp hns).exists_seq_tendsto_ae
    obtain ⟨m₂, hm₂, hg_ae⟩ := ((hg_tm.comp hns).comp hm₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨m₁ ∘ m₂, tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
      (fun j ↦ (h_int (ns (m₁ (m₂ j)))).aestronglyMeasurable) (memLp_one_iff_integrable.mpr h₀_int)
      (h_ui.comp (ns ∘ m₁ ∘ m₂)) ?_⟩
    filter_upwards [hG_cont, hu_ae, hg_ae] with x hcont hux hgx
    exact (hcont.tendsto (u x, g x)).comp ((hux.comp hm₂.tendsto_atTop).prodMk_nhds hgx)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp)
  rw [← integral_sub (h_int k) h₀_int]
  exact norm_integral_le_toReal_eLpNorm_one ((h_int k).sub h₀_int)

end Vitali

/-! ### Two-sided Stampacchia truncation -/

section Truncation

private lemma sub_posPart_add_neg_posPart_eq {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    t - max (t - k) 0 + max (-t - k) 0 = min k (max (-k) t) := by
  rcases lt_or_ge k t with hkt | htk
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left hkt.le]; ring
  · rcases lt_or_ge t (-k) with htnk | hnkt
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left htnk.le,
        min_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right hnkt,
        min_eq_right htk]; ring

private lemma abs_min_max_neg_eq {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    |min k (max (-k) t)| = min k |t| := by
  rcases lt_or_ge k t with hkt | htk
  · rw [max_eq_right (by linarith), min_eq_left hkt.le, abs_of_nonneg hk,
      min_eq_left (hkt.le.trans (le_abs_self t))]
  · rcases lt_or_ge t (-k) with htnk | hnkt
    · rw [max_eq_left htnk.le, min_eq_right (by linarith), abs_neg, abs_of_nonneg hk,
        min_eq_left (by linarith [neg_le_abs t])]
    · rw [max_eq_right hnkt, min_eq_right htk, min_eq_right (abs_le.mpr ⟨hnkt, htk⟩)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Two-sided Stampacchia truncation $T_k u = \min(k, \max(-k, u))$ on $W^{1,1}(\Omega)$. -/
def truncW1p {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p volume Ω 1) :
    TauCeti.W1p volume Ω 1 :=
  u - TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk u +
    TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk (-u)

theorem truncW1p_def {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p volume Ω 1) :
    truncW1p hk u = u - TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk u +
      TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk (-u) := by rfl

/-- Almost everywhere on $\Omega$, `truncW1p hk u` equals $\min(k, \max(-k, u(x)))$. -/
theorem value_truncW1p_ae {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p volume Ω 1) :
    TauCeti.W1p.value (truncW1p hk u) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ min k (max (-k) (TauCeti.W1p.value u x)) := by
  rw [truncW1p_def]
  filter_upwards [TauCeti.W1p.value_add_ae (u - TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk u)
      (TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk (-u)),
    TauCeti.W1p.value_sub_ae u (TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk u),
    TauCeti.W1p.value_posPartAbove_ae ENNReal.one_ne_top hk u,
    TauCeti.W1p.value_posPartAbove_ae ENNReal.one_ne_top hk (-u),
    TauCeti.W1p.value_neg_ae u] with x hadd hsub hpos hnegpos hneg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hadd hsub hneg
  rw [hadd, hsub, hpos, hnegpos, hneg]; exact sub_posPart_add_neg_posPart_eq hk _

/-- Pointwise a.e. amplitude bounds $|T_k u(x)| \le k$ and $|T_k u(x)| \le |u(x)|$ on $\Omega$. -/
theorem abs_value_truncW1p_le_ae {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set F),
      |TauCeti.W1p.value (truncW1p hk u) x| ≤ k ∧
        |TauCeti.W1p.value (truncW1p hk u) x| ≤ |TauCeti.W1p.value u x| := by
  filter_upwards [value_truncW1p_ae hk u] with x hx
  rw [hx, abs_min_max_neg_eq hk]; exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- Almost everywhere on $\Omega$, $\nabla(T_k u) = \mathbf{1}_{\{|u| < k\}} \nabla u$. -/
theorem gradient_truncW1p_ae {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p volume Ω 1) :
    TauCeti.W1p.gradient (truncW1p hk u) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ if |TauCeti.W1p.value u x| < k then TauCeti.W1p.gradient u x else 0 := by
  rw [truncW1p_def, TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_sub]
  let g := TauCeti.W1p.gradient u; let v := TauCeti.W1p.value u
  filter_upwards [Lp.coeFn_add
      (g - TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk u))
      (TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk (-u))),
    Lp.coeFn_sub g (TauCeti.W1p.gradient (TauCeti.W1p.posPartAbove ENNReal.one_ne_top hk u)),
    TauCeti.W1p.gradient_posPartAbove_ae ENNReal.one_ne_top hk u,
    TauCeti.W1p.gradient_posPartAbove_ae ENNReal.one_ne_top hk (-u),
    TauCeti.W1p.value_neg_ae u, Lp.coeFn_neg g,
    TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u k,
    TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.one_ne_top u (-k)]
    with x hadd hsub hpos hnegpos hvneg hgneg hlev_k hlev_nk
  have hgneg' : TauCeti.W1p.gradient (-u) x = -g x := by rw [TauCeti.W1p.gradient_neg]; exact hgneg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hadd hsub hvneg
  have hneg_mem : x ∈ {y | k < TauCeti.W1p.value (-u) y} ↔ v x < -k := by
    change k < TauCeti.W1p.value (-u) x ↔ v x < -k; rw [hvneg]; constructor <;> intro h <;> linarith
  rw [hadd, hsub, hpos, hnegpos]; split_ifs with habs
  · obtain ⟨hl, hr⟩ := abs_lt.mp habs
    rw [indicator_of_notMem (not_lt.mpr hr.le),
      indicator_of_notMem (hneg_mem.not.mpr (not_lt.mpr hl.le)), sub_zero, add_zero]
  · rcases lt_trichotomy (v x) k with hvk_lt | hvk_eq | hvk_gt
    · rcases lt_trichotomy (v x) (-k) with hvnk_lt | hvnk_eq | hvnk_gt
      · rw [indicator_of_notMem (not_lt.mpr hvk_lt.le), indicator_of_mem (hneg_mem.mpr hvnk_lt),
          hgneg', sub_zero, add_neg_cancel]
      · rw [indicator_of_notMem (not_lt.mpr hvk_lt.le),
          indicator_of_notMem (hneg_mem.not.mpr (by linarith)), hlev_nk hvnk_eq, sub_zero, add_zero]
      · exact False.elim (habs (abs_lt.mpr ⟨hvnk_gt, hvk_lt⟩))
    · rw [indicator_of_notMem (by change ¬ k < v x; linarith),
        indicator_of_notMem (hneg_mem.not.mpr (by linarith)), hlev_k hvk_eq, sub_zero, add_zero]
    · rw [indicator_of_mem hvk_gt, indicator_of_notMem (hneg_mem.not.mpr (by linarith)),
        sub_self, zero_add]

/-- Almost everywhere on $\Omega$, $\nabla(T_k u - u) = -\mathbf{1}_{\{|u| \ge k\}} \nabla u$. -/
theorem gradient_truncW1p_sub_self_ae {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k)
    (u : TauCeti.W1p volume Ω 1) :
    TauCeti.W1p.gradient (truncW1p hk u - u) =ᵐ[volume.restrict (Ω : Set F)]
      fun x ↦ if |TauCeti.W1p.value u x| < k then 0 else -TauCeti.W1p.gradient u x := by
  rw [TauCeti.W1p.gradient_sub]
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (truncW1p hk u)) (TauCeti.W1p.gradient u),
    gradient_truncW1p_ae hk u] with x hsub htr
  rw [hsub, Pi.sub_apply, htr]; split_ifs <;> simp

/-- Pointwise a.e. gradient contraction $\|\nabla(T_k u)(x)\| \le \|\nabla u(x)\|$ on $\Omega$. -/
theorem norm_gradient_truncW1p_le_ae {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k)
    (u : TauCeti.W1p volume Ω 1) :
    ∀ᵐ x ∂volume.restrict (Ω : Set F),
      ‖TauCeti.W1p.gradient (truncW1p hk u) x‖ ≤ ‖TauCeti.W1p.gradient u x‖ := by
  filter_upwards [gradient_truncW1p_ae hk u] with x hx; rw [hx]; split_ifs <;> simp

/-- Two-sided Stampacchia truncation at level $k \ge 0$ preserves $W^{1,1}_0(\Omega)$. -/
theorem truncW1p_mem_w1p0Submodule {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k)
    {u : TauCeti.W1p volume Ω 1} (hu : u ∈ TauCeti.w1p0Submodule volume Ω 1) :
    truncW1p hk u ∈ TauCeti.w1p0Submodule volume Ω 1 := by
  rw [truncW1p_def]
  exact (TauCeti.w1p0Submodule volume Ω 1).toSubmodule.add_mem
    ((TauCeti.w1p0Submodule volume Ω 1).toSubmodule.sub_mem hu
      (TauCeti.W1p.posPartAbove_mem_w1p0Submodule ENNReal.one_ne_top hk hu))
    (TauCeti.W1p.posPartAbove_mem_w1p0Submodule ENNReal.one_ne_top hk
      ((TauCeti.w1p0Submodule volume Ω 1).toSubmodule.neg_mem hu))

/-- Two-sided Stampacchia truncation $T_k u$ on $W^{1,1}_0(\Omega)$ at level $k \ge 0$. -/
def truncW1p0 {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p0 volume Ω 1) :
    TauCeti.W1p0 volume Ω 1 := ⟨truncW1p hk u.1, truncW1p_mem_w1p0Submodule hk u.2⟩

theorem truncW1p0_def {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p0 volume Ω 1) :
    truncW1p0 hk u = ⟨truncW1p hk u.1, truncW1p_mem_w1p0Submodule hk u.2⟩ := by rfl

@[simp, grind =]
theorem coe_truncW1p0 {Ω : Opens F} {k : ℝ} (hk : 0 ≤ k) (u : TauCeti.W1p0 volume Ω 1) :
    (truncW1p0 hk u : TauCeti.W1p volume Ω 1) = truncW1p hk u.1 := by rfl

/-- Two-sided truncation preserves $W(\Omega)$ for $p, q > 0$. -/
theorem MemDoublePhaseW.truncW1p0 {Ω : Opens F} {p q : ℝ} {a : F → ℝ} {k : ℝ} (hk : 0 ≤ k)
    {u : TauCeti.W1p0 volume Ω 1} (hp : 0 < p) (hq : 0 < q) (hu : MemDoublePhaseW Ω p q a u) :
    MemDoublePhaseW Ω p q a (DoublePhase.truncW1p0 hk u) := by
  rw [memDoublePhaseW_iff] at hu ⊢
  let S : Set F := {x | |TauCeti.W1p.value u.1 x| < k}
  have hS : NullMeasurableSet S (volume.restrict (Ω : Set F)) :=
    nullMeasurableSet_lt (Lp.aestronglyMeasurable (TauCeti.W1p.value u.1)).norm.aemeasurable
      aemeasurable_const
  refine (hu.indicator₀ hS).congr ?_
  filter_upwards [gradient_truncW1p_ae hk u.1] with x hx
  rw [coe_truncW1p0, hx]; by_cases h : |TauCeti.W1p.value u.1 x| < k
  · have hm : x ∈ S := h; simp only [h, ↓reduceIte, indicator_of_mem hm]
  · have hm : x ∉ S := h
    simp only [h, ↓reduceIte, indicator_of_notMem hm, norm_zero, doublePhaseIntegrand_zero hp hq]

/-- **General modular truncation convergence**: for $u \in W^{1,1}_0(\Omega)$ and any $\Phi$
vanishing at $\xi = 0$ on $\Omega$ with $x \mapsto \Phi(x, -\nabla u(x))$ integrable on $\Omega$,
$T_k u \to u$ in $L^1(\Omega)$ and $\int_\Omega \Phi(x, \nabla(T_k u - u)(x))\,dx \to 0$. -/
theorem tendsto_truncW1p0_general {Ω : Opens F} (u : TauCeti.W1p0 volume Ω 1) {Φ : F → F → ℝ}
    (hΦ_zero : ∀ x ∈ (Ω : Set F), Φ x 0 = 0) (hΦ_int : IntegrableOn
      (fun x ↦ Φ x (-TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1) x)) (Ω : Set F) volume) :
    Tendsto (fun k : ℕ ↦
        TauCeti.W1p.value (truncW1p0 (Nat.cast_nonneg k) u : TauCeti.W1p volume Ω 1))
      atTop (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1))) ∧
    Tendsto (fun k : ℕ ↦ ∫ x in (Ω : Set F), Φ x (TauCeti.W1p.gradient
      ((truncW1p0 (Nat.cast_nonneg k) u - u : TauCeti.W1p0 volume Ω 1) :
        TauCeti.W1p volume Ω 1) x)) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set F)
  let v := TauCeti.W1p.value u.1; let g := TauCeti.W1p.gradient u.1
  refine ⟨(Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr ?_, ?_⟩
  · refine (tendsto_lintegral_norm_of_dominated_convergence (μ := μ)
      (F := fun k : ℕ ↦ fun x ↦ (TauCeti.W1p.value (truncW1p (Nat.cast_nonneg k) u.1) : F → ℝ) x)
      (f := (v : F → ℝ)) (bound := fun x ↦ ‖v x‖) (fun _ ↦ Lp.aestronglyMeasurable _)
      (memLp_one_iff_integrable.mp (Lp.memLp v)).norm.hasFiniteIntegral
      (fun k ↦ (abs_value_truncW1p_le_ae (Nat.cast_nonneg k) u.1).mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hx.2) ?_).congr fun k ↦ ?_
    · filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ value_truncW1p_ae (Nat.cast_nonneg k) u.1]
        with x hx
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |v x|) fun k hk ↦ ?_
      obtain ⟨h1, h2⟩ := abs_le.mp ((Nat.le_ceil |v x|).trans (Nat.cast_le.mpr hk))
      rw [hx k, max_eq_right h1, min_eq_right h2]
    · rw [coe_truncW1p0, eLpNorm_one_eq_lintegral_eNorm
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
      exact lintegral_congr_ae
        (Eventually.of_forall fun x ↦ by dsimp only; rw [Pi.sub_apply, ofReal_norm])
  · let f₀ : F → ℝ := fun x ↦ Φ x (-g x)
    let S : ℕ → Set F := fun k ↦ {y | (k : ℝ) ≤ |v y|}
    let fk : ℕ → F → ℝ := fun k x ↦ Φ x (TauCeti.W1p.gradient
      ((truncW1p0 (Nat.cast_nonneg k) u - u : TauCeti.W1p0 volume Ω 1) :
        TauCeti.W1p volume Ω 1) x)
    have hfk_ae : ∀ k : ℕ, fk k =ᵐ[μ] (S k).indicator f₀ := fun k ↦ by
      filter_upwards [gradient_truncW1p_sub_self_ae (Nat.cast_nonneg k) u.1,
        ae_restrict_of_forall_mem Ω.isOpen.measurableSet hΦ_zero] with x hgx hx0
      change Φ x (TauCeti.W1p.gradient (truncW1p (Nat.cast_nonneg k) u.1 - u.1) x) =
        (S k).indicator f₀ x
      rw [hgx]; split_ifs with hlt
      · have hm : x ∉ S k := not_le.mpr hlt; rw [hx0, indicator_of_notMem hm]
      · have hm : x ∈ S k := not_lt.mp hlt; rw [indicator_of_mem hm]
    have hfk_meas : ∀ k, AEStronglyMeasurable (fk k) μ := fun k ↦
      (hΦ_int.aestronglyMeasurable.indicator₀ (nullMeasurableSet_le aemeasurable_const
        (Lp.aestronglyMeasurable v).norm.aemeasurable)).congr (hfk_ae k).symm
    have hfk_tend : ∀ᵐ x ∂μ, Tendsto (fun k ↦ fk k x) atTop (𝓝 0) := by
      filter_upwards [ae_all_iff.mpr hfk_ae] with x hx
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |v x| + 1) fun k hk ↦ ?_
      have hm : x ∉ S k :=
        not_le.mpr ((Nat.le_ceil |v x|).trans_lt (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk)))
      rw [hx k, indicator_of_notMem hm]
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x ↦ ‖f₀ x‖)
      hfk_meas hΦ_int.norm
      (fun k ↦ (hfk_ae k).mono fun x hx ↦ hx ▸ norm_indicator_le_norm_self f₀ x) hfk_tend

/-- **Stampacchia truncation convergence in $W(\Omega)$**: for $0 < p \le q$, $a \ge 0$ on
$\Omega$, and any $u \in W(\Omega)$, $T_k u \to u$ in $W(\Omega)$ as $k \to \infty$. -/
theorem tendsto_truncW1p0_doublePhaseW {Ω : Opens F} {p q : ℝ} {a : F → ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x)
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u) :
    TendstoInDoublePhaseW Ω p q a (fun k : ℕ ↦ truncW1p0 (Nat.cast_nonneg k) u) u := by
  have hq : 0 < q := hp.trans_le hpq
  rw [tendstoInDoublePhaseW_iff_L1_and_modular hp hpq ha_nonneg
    (fun k ↦ hu.truncW1p0 (Nat.cast_nonneg k) hp hq) hu]
  refine tendsto_truncW1p0_general u (Φ := fun x ξ ↦ doublePhaseIntegrand p q a x ‖ξ‖)
    (fun x _ ↦ by rw [norm_zero, doublePhaseIntegrand_zero hp hq]) ?_
  simpa only [norm_neg] using (memDoublePhaseW_iff Ω p q a u).mp hu

end Truncation

/-! ### Abstract absence of Lavrentiev's phenomenon from smooth density -/

section Lavrentiev

private lemma tendstoInMeasure_congr_ae {X E : Type*} [MeasurableSpace X]
    [SeminormedAddCommGroup E] {μ : Measure X} {f f' : ℕ → X → E} {g g' : X → E}
    (hf : ∀ k, f k =ᵐ[μ] f' k) (hg : g =ᵐ[μ] g') (h : TendstoInMeasure μ f atTop g) :
    TendstoInMeasure μ f' atTop g' := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  exact fun ε hε ↦ (h ε hε).congr fun k ↦ measure_congr
    (by filter_upwards [hf k, hg] with x hfk hgx; simp [hfk, hgx])

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Abstract absence of Lavrentiev's phenomenon for Carathéodory functionals**: on a
finite-measure open set $\Omega$ with $1 \le p \le q$ and measurable $a \ge 0$, if $G$ is
Carathéodory satisfying $\nu M(x, \|\xi\|) \le G(x, z, \xi) \le L (M(x, \|\xi\|) + \Lambda(x))$
with $\nu, L > 0$ and $\Lambda \in L^1(\Omega)$, $\mathcal{G}[u_0] < \infty$, and
$C_c^\infty(\Omega)$ is sequentially dense in $S \subseteq W(\Omega)$ under `TendstoInDoublePhaseW`,
then $\inf_{u \in S} \mathcal{G}[u_0 + u] = \inf_{\varphi} \mathcal{G}[u_0 + \varphi]$. -/
theorem lavrentiev_eq_of_dense_testFunction_general {Ω : Opens F}
    [IsFiniteMeasure (volume.restrict (Ω : Set F))]
    {p q ν L : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hν : 0 < ν) (hL : 0 < L) {a Λ : F → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x) (hΛ_int : IntegrableOn Λ (Ω : Set F) volume)
    {G : F → ℝ → F → ℝ}
    (hG_meas : ∀ z ξ, AEStronglyMeasurable (fun x ↦ G x z ξ) (volume.restrict (Ω : Set F)))
    (hG_cont : ∀ᵐ x ∂volume.restrict (Ω : Set F), Continuous (fun r : ℝ × F ↦ G x r.1 r.2))
    (hG_sandwich : ∀ x ∈ (Ω : Set F), ∀ z ξ,
      ν * doublePhaseIntegrand p q a x ‖ξ‖ ≤ G x z ξ ∧
        G x z ξ ≤ L * (doublePhaseIntegrand p q a x ‖ξ‖ + Λ x))
    {u₀ : TauCeti.W1p volume Ω 1} (hu₀ : IntegrableOn
      (fun x ↦ G x (TauCeti.W1p.value u₀ x) (TauCeti.W1p.gradient u₀ x)) (Ω : Set F) volume)
    {S : Set (TauCeti.W1p0 volume Ω 1)}
    (hS_test : ∀ φ : 𝓓(Ω, ℝ), (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : TauCeti.W1p0 volume Ω 1) ∈ S)
    (hS_sub : ∀ u ∈ S, MemDoublePhaseW Ω p q a u)
    (hS_dense : ∀ u ∈ S, ∃ φSeq : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φSeq k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φSeq k)⟩) u) :
    (⨅ u : S, ∫ x in (Ω : Set F),
        G x (TauCeti.W1p.value (u₀ + u.1.1) x) (TauCeti.W1p.gradient (u₀ + u.1.1) x)) =
      ⨅ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set F),
        G x (TauCeti.W1p.value (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x)
          (TauCeti.W1p.gradient (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hq0 : 0 < q := hp0.trans_le hpq
  let μ := volume.restrict (Ω : Set F)
  let J : TauCeti.W1p volume Ω 1 → ℝ := fun w ↦
    ∫ x in (Ω : Set F), G x (TauCeti.W1p.value (u₀ + w) x) (TauCeti.W1p.gradient (u₀ + w) x)
  have hΩ_mem : ∀ᵐ x ∂μ, x ∈ (Ω : Set F) := ae_restrict_mem Ω.isOpen.measurableSet
  have hu₀_mod : IntegrableOn
      (fun x ↦ doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u₀ x‖) (Ω : Set F) volume := by
    refine (hu₀.const_mul ν⁻¹).mono' (aestronglyMeasurable_doublePhaseIntegrand_norm ha_meas
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u₀))) ?_
    filter_upwards [hΩ_mem] with x hxΩ
    rw [Real.norm_of_nonneg (doublePhaseIntegrand_nonneg (ha_nonneg x hxΩ) (norm_nonneg _))]
    exact (le_inv_mul_iff₀ hν).mpr (hG_sandwich x hxΩ _ _).1
  let B₀ : F → ℝ := fun x ↦
    L * 2 ^ q * doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u₀ x‖ + L * Λ x
  have hB₀_int : Integrable B₀ μ := (hu₀_mod.const_mul (L * 2 ^ q)).add (hΛ_int.const_mul L)
  have hG_dom : ∀ w : TauCeti.W1p volume Ω 1, ∀ᵐ x ∂μ,
      0 ≤ G x (TauCeti.W1p.value (u₀ + w) x) (TauCeti.W1p.gradient (u₀ + w) x) ∧
      G x (TauCeti.W1p.value (u₀ + w) x) (TauCeti.W1p.gradient (u₀ + w) x) ≤
        L * 2 ^ q * doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient w x‖ + B₀ x := fun w ↦ by
    filter_upwards [hΩ_mem, TauCeti.W1p.gradient_add u₀ w ▸
      Lp.coeFn_add (TauCeti.W1p.gradient u₀) (TauCeti.W1p.gradient w)] with x hxΩ hg_add
    have hsand := hG_sandwich x hxΩ (TauCeti.W1p.value (u₀ + w) x) (TauCeti.W1p.gradient (u₀ + w) x)
    refine ⟨(mul_nonneg hν.le
      (doublePhaseIntegrand_nonneg (ha_nonneg x hxΩ) (norm_nonneg _))).trans hsand.1, ?_⟩
    have htri : ‖TauCeti.W1p.gradient (u₀ + w) x‖ ≤
        ‖TauCeti.W1p.gradient u₀ x‖ + ‖TauCeti.W1p.gradient w x‖ := by
      rw [hg_add, Pi.add_apply]; exact norm_add_le _ _
    have hmod_sum := (doublePhaseIntegrand_le_of_le hp0.le hq0.le (ha_nonneg x hxΩ)
      (norm_nonneg _) htri).trans
      (doublePhaseIntegrand_add_le hp0.le hpq (ha_nonneg x hxΩ) (norm_nonneg _) (norm_nonneg _))
    have hstep := hsand.2.trans (mul_le_mul_of_nonneg_left (add_le_add_left hmod_sum _) hL.le)
    dsimp [B₀]; linarith
  have hJ_int : ∀ w : TauCeti.W1p0 volume Ω 1, MemDoublePhaseW Ω p q a w → IntegrableOn
      (fun x ↦ G x (TauCeti.W1p.value (u₀ + w.1) x) (TauCeti.W1p.gradient (u₀ + w.1) x))
      (Ω : Set F) volume := fun w hw ↦ by
    refine ((((memDoublePhaseW_iff Ω p q a w).mp hw).const_mul (L * 2 ^ q)).add hB₀_int).mono'
      (aestronglyMeasurable_caratheodory hG_meas hG_cont
        (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hG_dom w.1] with x ⟨hnn, hle⟩; rw [Real.norm_of_nonneg hnn]; exact hle
  have hJ_nonneg : ∀ w : TauCeti.W1p volume Ω 1, 0 ≤ J w := fun w ↦
    integral_nonneg_of_ae ((hG_dom w).mono fun _ h ↦ h.1)
  have hbdd_S : BddBelow (range fun u : S ↦ J u.1.1) := ⟨0, by rintro _ ⟨_, rfl⟩; exact hJ_nonneg _⟩
  have hbdd_D : BddBelow (range fun φ : 𝓓(Ω, ℝ) ↦ J (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact hJ_nonneg _⟩
  have hS_ne : Nonempty S := ⟨⟨_, hS_test 0⟩⟩
  refine le_antisymm (le_ciInf fun φ ↦ ciInf_le hbdd_S ⟨⟨_,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, hS_test φ⟩) (le_ciInf fun ⟨u, huS⟩ ↦ ?_)
  have huW : MemDoublePhaseW Ω p q a u := hS_sub u huS
  obtain ⟨φSeq, hφ_conv⟩ := hS_dense u huS
  let wSeq : ℕ → TauCeti.W1p0 volume Ω 1 := fun k ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φSeq k),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φSeq k)⟩
  have hwW : ∀ k, MemDoublePhaseW Ω p q a (wSeq k) := fun k ↦ hS_sub _ (hS_test (φSeq k))
  obtain ⟨hval_L1, hgrad_mod⟩ :=
    (tendstoInDoublePhaseW_iff_L1_and_modular hp0 hpq ha_nonneg hwW huW).mp hφ_conv
  have hgrad_mod' : Tendsto (fun k ↦ ∫ x, doublePhaseIntegrand p q a x
      ‖TauCeti.W1p.gradient (wSeq k).1 x - TauCeti.W1p.gradient u.1 x‖ ∂μ) atTop (𝓝 0) := by
    refine hgrad_mod.congr fun k ↦ integral_congr_ae ?_
    have hsub_ae : TauCeti.W1p.gradient ((wSeq k - u : TauCeti.W1p0 volume Ω 1) :
        TauCeti.W1p volume Ω 1) =ᵐ[μ]
        fun x ↦ TauCeti.W1p.gradient (wSeq k).1 x - TauCeti.W1p.gradient u.1 x := by
      rw [AddSubgroupClass.coe_sub, TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [hsub_ae] with x hx; rw [hx]
  obtain ⟨hgrad_ui, hgrad_tm⟩ :=
    (tendsto_doublePhaseModular_iff_unifIntegrable_and_tendstoInMeasure hp hpq ha_meas
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet ha_nonneg)
      (fun _ ↦ Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      (fun k ↦ (memDoublePhaseW_iff Ω p q a (wSeq k)).mp (hwW k))
      ((memDoublePhaseW_iff Ω p q a u).mp huW)).mp hgrad_mod'
  have hu_tm : TendstoInMeasure μ (fun k x ↦ TauCeti.W1p.value (u₀ + (wSeq k).1) x) atTop
      (fun x ↦ TauCeti.W1p.value (u₀ + u.1) x) :=
    tendstoInMeasure_of_tendsto_Lp
      (by simpa only [← TauCeti.W1p.valueL_apply, map_add] using tendsto_const_nhds.add hval_L1)
  have hg_tm : TendstoInMeasure μ (fun k x ↦ TauCeti.W1p.gradient (u₀ + (wSeq k).1) x) atTop
      (fun x ↦ TauCeti.W1p.gradient (u₀ + u.1) x) :=
    tendstoInMeasure_congr_ae
      (fun k ↦ (TauCeti.W1p.gradient_add u₀ (wSeq k).1 ▸ Lp.coeFn_add _ _).symm)
      ((TauCeti.W1p.gradient_add u₀ u.1 ▸ Lp.coeFn_add _ _).symm)
      (by rw [tendstoInMeasure_iff_norm] at hgrad_tm ⊢; simpa using hgrad_tm)
  have hH_ui : UnifIntegrable (fun k x ↦ G x (TauCeti.W1p.value (u₀ + (wSeq k).1) x)
      (TauCeti.W1p.gradient (u₀ + (wSeq k).1) x)) 1 μ := by
    have hui_c : UnifIntegrable (fun _ : ℕ ↦ B₀) 1 μ :=
      unifIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hB₀_int)
    refine ((unifIntegrable_const_mul hgrad_ui (L * 2 ^ q)).add hui_c).ae_mono
      (fun k ↦ (hJ_int (wSeq k) (hwW k)).aestronglyMeasurable) fun k ↦ ?_
    filter_upwards [hG_dom (wSeq k).1] with x ⟨hnn, hle⟩
    exact eNorm_le_iff_norm_le.mpr
      ((Real.norm_of_nonneg hnn).trans_le (hle.trans_eq (Real.norm_of_nonneg (hnn.trans hle)).symm))
  exact ge_of_tendsto'
    (tendsto_integral_caratheodory_of_tendstoInMeasure_and_unifIntegrable hG_cont hu_tm hg_tm
      (fun k ↦ hJ_int (wSeq k) (hwW k)) (hJ_int u huW) hH_ui)
    fun k ↦ ciInf_le hbdd_D (φSeq k)

/-- **Absence of Lavrentiev's phenomenon for the double-phase Dirichlet energy**: specialization
of `lavrentiev_eq_of_dense_testFunction_general` to the double-phase energy $\mathcal{F}$. -/
theorem lavrentiev_eq_of_dense_testFunction_energy {Ω : Opens F}
    [IsFiniteMeasure (volume.restrict (Ω : Set F))] {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha_nonneg : ∀ x ∈ (Ω : Set F), 0 ≤ a x) {u₀ : TauCeti.W1p volume Ω 1}
    (hu₀ : IntegrableOn
      (fun x ↦ doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u₀ x‖) (Ω : Set F) volume)
    {S : Set (TauCeti.W1p0 volume Ω 1)}
    (hS_test : ∀ φ : 𝓓(Ω, ℝ), (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : TauCeti.W1p0 volume Ω 1) ∈ S)
    (hS_sub : ∀ u ∈ S, MemDoublePhaseW Ω p q a u)
    (hS_dense : ∀ u ∈ S, ∃ φSeq : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φSeq k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φSeq k)⟩) u) :
    (⨅ u : S, doublePhaseEnergy Ω p q a (u₀ + u.1.1)) =
      ⨅ φ : 𝓓(Ω, ℝ), doublePhaseEnergy Ω p q a
        (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) := by
  simp_rw [doublePhaseEnergy_def]
  exact lavrentiev_eq_of_dense_testFunction_general (ν := 1) (L := 1) (Λ := 0)
    (G := fun x _ ξ ↦ doublePhaseIntegrand p q a x ‖ξ‖)
    hp hpq zero_lt_one zero_lt_one ha_meas ha_nonneg
    (integrableOn_zero (s := (Ω : Set F)) (μ := volume))
    (fun _ _ ↦ aestronglyMeasurable_doublePhaseIntegrand_norm ha_meas aestronglyMeasurable_const)
    (Eventually.of_forall fun x ↦ (continuous_doublePhaseIntegrand (zero_le_one.trans hp)
      ((zero_le_one.trans hp).trans hpq) a x).comp continuous_snd.norm)
    (fun _ _ _ _ ↦ by simp) hu₀ hS_test hS_sub hS_dense

end Lavrentiev

end DoublePhase
