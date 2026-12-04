/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FluidKinetic.BoltzmannVlasovKinetic
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Massive Relativistic Kinematics, Lorentz–Gravity Characteristics, and Confinement Weights

This module develops general massive relativistic single-particle and two-species Vlasov–Maxwell
kinematics under external gravitational or background fields, proved under standard Lean axioms:

1. **Massive relativistic energy, velocity, mass-shell degeneracy, and Doppler positivity**:
   `massiveEnergy` $v^0_m(v) = \sqrt{m^2 + \lVert v\rVert^2}$, `massiveVelocity`
   $\hat{v}_m(v) = (m^2 + \lVert v\rVert^2)^{-1/2} v$, physical $(m, c)$-scaled counterparts
   `massiveMomentumZeroScaled` and `massiveVelocityScaled`, subluminal strict inequality
   $\lVert \hat{v}_m(v)\rVert < 1$ for $m \ne 0$, the exact mass-shell degeneracy identity
   $1 - \lVert \hat{v}_m(v)\rVert^2 = m^2 / (v^0_m(v))^2$, light-cone Doppler positivity
   $1 + \langle \hat{v}_m(v), \omega\rangle \ge 1 - \lVert \hat{v}_m(v)\rVert > 0$ for
   $\lVert \omega\rVert \le 1$, exact Fréchet derivatives $D_v v^0_m(v) = \langle \hat{v}_m(v),
   \cdot\rangle$ and $D_v \hat{v}_m(v)[w] = (v^0_m(v))^{-1}(w - \langle \hat{v}_m(v), w\rangle
   \hat{v}_m(v))$, and the directional momentum derivative identity for the retarded
   Glassey–Strauss magnetic kernel `glasseyStraussMagKernel`.
2. **Massive Lorentz–gravity force, Liouville incompressibility, and mechanical energy ODE**:
   `e3Vec`, `massiveLorentzForceWithExt`, `massiveLorentzGravityForce`, magnetic workless
   orthogonality, momentum-space divergence-free Liouville identity
   $\mathrm{div}_v F_{\mathrm{Lor}, m} = 0$, gravitational mechanical energy
   `mechanicalEnergy` $H_{m, g}(x, v) = \sqrt{m^2 + \lVert v\rVert^2} + m g x_3$, characteristic
   predicate `IsMassiveLorentzGravityCharOn`, and the exact characteristic energy balance
   $\frac{d}{ds} H_{m, g}(X(s), V(s)) = q \langle \hat{v}_m(V(s)), E(s, X(s))\rangle$.
3. **Gravitational confinement travel-time bounds and Jüttner–Maxwell weight comparison**:
   `juttnerGravityWeight`, the general characteristic travel-time inequality
   $b - a \le \frac{2}{(\kappa - \eta) m g} H_{m, g}(X(t_0), V(t_0))$ under vertical deceleration
   $\dot{V}_3 \le -\kappa m g$ and electric power bound $|\dot{H}_{m, g}| \le \eta m g$ with
   $0 \le \eta < \kappa$, concrete specializations to $(\kappa, \eta) = (7/8, 1/16)$ (constant
   $32 / 13$) and $(3/4, 1/8)$ (constant $16 / 5$), and two-sided exponential weight-ratio bounds.
4. **Two-species charge and current moments and massive algebraic-decay integrability**:
   `twoSpeciesCharge`, `twoSpeciesCurrent`, and Lebesgue integrability of momentum profiles
   decaying like $(v^0_m(v))^{-r}$ for $r > \dim_{\mathbb{R}} V$.

## Main declarations

* `KineticTransport.massiveEnergy`, `KineticTransport.massiveVelocity`,
  `KineticTransport.massiveMomentumZeroScaled`, `KineticTransport.massiveVelocityScaled`,
  `KineticTransport.one_sub_norm_massiveVelocity_sq`, `KineticTransport.dopplerFactor_pos`,
  `KineticTransport.hasFDerivAt_massiveEnergy`, `KineticTransport.hasFDerivAt_massiveVelocity`,
  `KineticTransport.glasseyStraussMagKernel`,
  `KineticTransport.fderiv_glasseyStraussMagKernel_apply`
* `KineticTransport.e3Vec`, `KineticTransport.massiveLorentzForceWithExt`,
  `KineticTransport.massiveLorentzGravityForce`,
  `KineticTransport.euclidDiv3_massiveLorentzForceWithExt_eq_zero`,
  `KineticTransport.mechanicalEnergy`, `KineticTransport.IsMassiveLorentzGravityCharOn`,
  `KineticTransport.hasDerivWithinAt_mechanicalEnergy_along_char`
* `KineticTransport.juttnerGravityWeight`,
  `KineticTransport.travel_time_le_of_vertical_deceleration`,
  `KineticTransport.travel_time_le_stationary_32_div_13`,
  `KineticTransport.travel_time_le_dynamical_16_div_5`,
  `KineticTransport.juttnerGravityWeight_ratio_le`
* `KineticTransport.twoSpeciesCharge`, `KineticTransport.twoSpeciesCurrent`,
  `KineticTransport.integrable_of_norm_le_massiveEnergy_rpow`
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

private lemma abs_apply_le_norm_ed3 (u : Ed3) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  have hsq : |u i| ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i <;> dsimp <;>
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1), sq_nonneg (u.ofLp 2)]
  nlinarith [abs_nonneg (u i), norm_nonneg u]

/-! ### 1. Massive Relativistic Energy, Velocity, Calculus, and Glassey–Strauss Kernel -/

section MassiveKinematics

variable {V : Type*} [NormedAddCommGroup V]

/-- Normalized massive relativistic energy $v^0_m(v) = \sqrt{m^2 + \lVert v\rVert^2}$ (speed of
light normalized to $1$). -/
def massiveEnergy (m : ℝ) (v : V) : ℝ := Real.sqrt (m ^ 2 + ‖v‖ ^ 2)

/-- Definitional unfolding of `massiveEnergy`. -/
lemma massiveEnergy_def (m : ℝ) (v : V) :
    massiveEnergy m v = Real.sqrt (m ^ 2 + ‖v‖ ^ 2) := rfl

/-- Temporal component $v^0_{m, c}(v) = \sqrt{m^2 c^2 + \lVert v\rVert^2}$ of the relativistic
four-momentum with rest mass $m$ and speed of light $c$. -/
def massiveMomentumZeroScaled (m c : ℝ) (v : V) : ℝ := Real.sqrt (m ^ 2 * c ^ 2 + ‖v‖ ^ 2)

/-- Definitional unfolding of `massiveMomentumZeroScaled`. -/
lemma massiveMomentumZeroScaled_def (m c : ℝ) (v : V) :
    massiveMomentumZeroScaled m c v = Real.sqrt (m ^ 2 * c ^ 2 + ‖v‖ ^ 2) := rfl

@[simp, grind =]
lemma massiveMomentumZeroScaled_one (m : ℝ) (v : V) :
    massiveMomentumZeroScaled m 1 v = massiveEnergy m v := by
  simp [massiveMomentumZeroScaled_def, massiveEnergy_def]

@[simp, grind =]
lemma massiveEnergy_zero_momentum (m : ℝ) : massiveEnergy m (0 : V) = |m| := by
  simp [massiveEnergy_def, Real.sqrt_sq_eq_abs]

/-- At zero momentum and nonnegative mass $m \ge 0$, `massiveEnergy m 0 = m`. -/
lemma massiveEnergy_zero_of_nonneg {m : ℝ} (hm : 0 ≤ m) : massiveEnergy m (0 : V) = m := by
  rw [massiveEnergy_zero_momentum, abs_of_nonneg hm]

@[simp, grind =]
lemma massiveEnergy_neg_mass (m : ℝ) (v : V) : massiveEnergy (-m) v = massiveEnergy m v := by
  simp [massiveEnergy_def]

@[simp, grind =]
lemma massiveEnergy_neg (m : ℝ) (v : V) : massiveEnergy m (-v) = massiveEnergy m v := by
  simp [massiveEnergy_def]

/-- Nonnegativity $0 \le v^0_m(v)$ of massive relativistic energy. -/
theorem massiveEnergy_nonneg (m : ℝ) (v : V) : 0 ≤ massiveEnergy m v :=
  Real.sqrt_nonneg _

/-- Squared mass-shell relation $(v^0_m(v))^2 = m^2 + \lVert v\rVert^2$. -/
theorem sq_massiveEnergy (m : ℝ) (v : V) : (massiveEnergy m v) ^ 2 = m ^ 2 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lower bound $|m| \le v^0_m(v)$ on massive relativistic energy. -/
theorem abs_le_massiveEnergy (m : ℝ) (v : V) : |m| ≤ massiveEnergy m v := by
  rw [← Real.sqrt_sq_eq_abs, massiveEnergy_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v‖])

/-- Lower bound $m \le v^0_m(v)$ for every $m \in \mathbb{R}$. -/
theorem le_massiveEnergy (m : ℝ) (v : V) : m ≤ massiveEnergy m v :=
  (le_abs_self m).trans (abs_le_massiveEnergy m v)

/-- Momentum norm domination $\lVert v\rVert \le v^0_m(v)$. -/
theorem norm_le_massiveEnergy (m : ℝ) (v : V) : ‖v‖ ≤ massiveEnergy m v := by
  rw [← Real.sqrt_sq (norm_nonneg v), massiveEnergy_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])

/-- Strict positivity $0 < v^0_m(v)$ whenever $m \ne 0$. -/
theorem massiveEnergy_pos {m : ℝ} (hm : m ≠ 0) (v : V) : 0 < massiveEnergy m v :=
  (abs_pos.mpr hm).trans_le (abs_le_massiveEnergy m v)

/-- Strict domination $\lVert v\rVert < v^0_m(v)$ whenever $m \ne 0$. -/
theorem norm_lt_massiveEnergy {m : ℝ} (hm : m ≠ 0) (v : V) : ‖v‖ < massiveEnergy m v := by
  have hsq : ‖v‖ ^ 2 < (massiveEnergy m v) ^ 2 := by
    rw [sq_massiveEnergy]
    linarith [sq_pos_of_ne_zero hm]
  exact lt_of_pow_lt_pow_left₀ 2 (massiveEnergy_nonneg m v) hsq

section NormedSpace

variable [NormedSpace ℝ V]

/-- Normalized massive relativistic velocity $\hat{v}_m(v) = (m^2 + \lVert v\rVert^2)^{-1/2} v$. -/
def massiveVelocity (m : ℝ) (v : V) : V := (massiveEnergy m v)⁻¹ • v

/-- Definitional unfolding of `massiveVelocity`. -/
lemma massiveVelocity_def (m : ℝ) (v : V) :
    massiveVelocity m v = (massiveEnergy m v)⁻¹ • v := rfl

/-- Physical massive relativistic velocity $\hat{v}_{m, c}(v) = \frac{c v}{\sqrt{m^2 c^2 +
\lVert v\rVert^2}}$ with rest mass $m$ and speed of light $c$. -/
def massiveVelocityScaled (m c : ℝ) (v : V) : V :=
  (c / massiveMomentumZeroScaled m c v) • v

/-- Definitional unfolding of `massiveVelocityScaled`. -/
lemma massiveVelocityScaled_def (m c : ℝ) (v : V) :
    massiveVelocityScaled m c v = (c / massiveMomentumZeroScaled m c v) • v := rfl

@[simp, grind =]
lemma massiveVelocityScaled_one (m : ℝ) (v : V) :
    massiveVelocityScaled m 1 v = massiveVelocity m v := by
  simp [massiveVelocityScaled_def, massiveVelocity_def, one_div]

@[simp, grind =]
lemma massiveVelocity_zero (m : ℝ) : massiveVelocity m (0 : V) = 0 := by
  simp [massiveVelocity_def]

@[simp, grind =]
lemma massiveVelocity_neg (m : ℝ) (v : V) : massiveVelocity m (-v) = -massiveVelocity m v := by
  simp [massiveVelocity_def]

/-- Subluminal speed bound $\lVert \hat{v}_m(v)\rVert \le 1$ for all $m \in \mathbb{R}$. -/
theorem norm_massiveVelocity_le_one (m : ℝ) (v : V) : ‖massiveVelocity m v‖ ≤ 1 := by
  have hnn : 0 ≤ (massiveEnergy m v)⁻¹ := inv_nonneg.mpr (massiveEnergy_nonneg m v)
  rw [massiveVelocity_def, norm_smul, Real.norm_of_nonneg hnn]
  by_cases hE : massiveEnergy m v = 0
  · simp [hE]
  · have hpos : 0 < massiveEnergy m v :=
      lt_of_le_of_ne (massiveEnergy_nonneg m v) (Ne.symm hE)
    exact (inv_mul_le_iff₀ hpos).mpr (by simpa using norm_le_massiveEnergy m v)

/-- Explicit squared norm
$\lVert \hat{v}_m(v)\rVert^2 = \lVert v\rVert^2 / (m^2 + \lVert v\rVert^2)$ for $m \ne 0$. -/
theorem norm_massiveVelocity_sq {m : ℝ} (hm : m ≠ 0) (v : V) :
    ‖massiveVelocity m v‖ ^ 2 = ‖v‖ ^ 2 / (m ^ 2 + ‖v‖ ^ 2) := by
  have hpos : 0 < massiveEnergy m v := massiveEnergy_pos hm v
  rw [massiveVelocity_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow,
    inv_pow, sq_massiveEnergy, inv_mul_eq_div]

/-- **Mass-shell relativistic degeneracy identity**: for $m \ne 0$,
$1 - \lVert \hat{v}_m(v)\rVert^2 = m^2 / (v^0_m(v))^2$. -/
theorem one_sub_norm_massiveVelocity_sq {m : ℝ} (hm : m ≠ 0) (v : V) :
    1 - ‖massiveVelocity m v‖ ^ 2 = m ^ 2 / (massiveEnergy m v) ^ 2 := by
  have hdenom : m ^ 2 + ‖v‖ ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < m ^ 2 + ‖v‖ ^ 2)
  rw [norm_massiveVelocity_sq hm, sq_massiveEnergy]
  field_simp [hdenom]
  ring

/-- Strict subluminal bound $\lVert \hat{v}_m(v)\rVert < 1$ for nonzero rest mass $m \ne 0$. -/
theorem norm_massiveVelocity_lt_one {m : ℝ} (hm : m ≠ 0) (v : V) :
    ‖massiveVelocity m v‖ < 1 := by
  have hpos : 0 < massiveEnergy m v := massiveEnergy_pos hm v
  have hsq : ‖massiveVelocity m v‖ ^ 2 < 1 ^ 2 := by
    have h1 := one_sub_norm_massiveVelocity_sq hm v
    have hfrac : 0 < m ^ 2 / (massiveEnergy m v) ^ 2 :=
      div_pos (sq_pos_of_ne_zero hm) (pow_pos hpos 2)
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

/-- Scaled subluminal speed bound $\lVert \hat{v}_{m, c}(v)\rVert \le c$ for $c \ge 0$. -/
theorem norm_massiveVelocityScaled_le {m c : ℝ} (hc : 0 ≤ c) (v : V) :
    ‖massiveVelocityScaled m c v‖ ≤ c := by
  rw [massiveVelocityScaled_def, norm_smul]
  have hden : 0 ≤ massiveMomentumZeroScaled m c v := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (div_nonneg hc hden)]
  by_cases hd : massiveMomentumZeroScaled m c v = 0
  · simp [hd, hc]
  · have hdpos : 0 < massiveMomentumZeroScaled m c v := lt_of_le_of_ne hden (Ne.symm hd)
    rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
    have hle : ‖v‖ ≤ massiveMomentumZeroScaled m c v := by
      rw [← Real.sqrt_sq (norm_nonneg v), massiveMomentumZeroScaled_def]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (m * c)])
    exact mul_le_mul_of_nonneg_left hle hc

end NormedSpace

section InnerProduct

variable [InnerProductSpace ℝ V]

/-- Lower bound $1 - \lVert \hat{v}_m(v)\rVert \le 1 + \langle \hat{v}_m(v), \omega\rangle$ on the
relativistic light-cone Doppler factor whenever $\lVert \omega\rVert \le 1$. -/
theorem one_sub_norm_massiveVelocity_le_doppler (m : ℝ) {ω : V} (hω : ‖ω‖ ≤ 1) (v : V) :
    1 - ‖massiveVelocity m v‖ ≤ 1 + inner ℝ (massiveVelocity m v) ω := by
  have hcs : -inner ℝ (massiveVelocity m v) ω ≤ ‖massiveVelocity m v‖ * ‖ω‖ := by
    have h1 := neg_le_abs (inner ℝ (massiveVelocity m v) ω)
    rw [← Real.norm_eq_abs] at h1
    exact h1.trans (norm_inner_le_norm _ _)
  have hmul : ‖massiveVelocity m v‖ * ‖ω‖ ≤ ‖massiveVelocity m v‖ :=
    mul_le_of_le_one_right (norm_nonneg _) hω
  linarith

/-- Strict positivity $0 < 1 + \langle \hat{v}_m(v), \omega\rangle$ of the relativistic Doppler
denominator for $m \ne 0$ and $\lVert \omega\rVert \le 1$. -/
theorem dopplerFactor_pos {m : ℝ} (hm : m ≠ 0) {ω : V} (hω : ‖ω‖ ≤ 1) (v : V) :
    0 < 1 + inner ℝ (massiveVelocity m v) ω :=
  (sub_pos.mpr (norm_massiveVelocity_lt_one hm v)).trans_le
    (one_sub_norm_massiveVelocity_le_doppler m hω v)

/-- Exact Fréchet derivative $D_v v^0_m(v) = \langle \hat{v}_m(v), \cdot\rangle$ of the massive
relativistic energy for $m \ne 0$. -/
theorem hasFDerivAt_massiveEnergy {m : ℝ} (hm : m ≠ 0) (v : V) :
    HasFDerivAt (massiveEnergy m) (innerSL ℝ (massiveVelocity m v)) v := by
  have hpos : 0 < m ^ 2 + ‖v‖ ^ 2 := by positivity
  have hnsq : HasFDerivAt (fun u : V ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    have h1 := (hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)
    have h2 : (fun u : V ↦ ‖u‖ ^ 2) = fun u : V ↦ inner ℝ u u :=
      funext fun u ↦ (real_inner_self_eq_norm_sq u).symm
    rw [h2]
    refine h1.congr_fderiv ?_
    ext w
    simp [two_mul, real_inner_comm]
  have hquad : HasFDerivAt (fun u : V ↦ m ^ 2 + ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    simpa using hnsq.const_add (m ^ 2)
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt v hquad
  change HasFDerivAt (massiveEnergy m) _ v at hcomp
  refine hcomp.congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, massiveVelocity_def, massiveEnergy_def,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hsqrt_ne : Real.sqrt (m ^ 2 + ‖v‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsqrt_ne]

/-- Pointwise `fderiv` formula for `massiveEnergy`. -/
theorem fderiv_massiveEnergy {m : ℝ} (hm : m ≠ 0) (v : V) :
    fderiv ℝ (massiveEnergy m) v = innerSL ℝ (massiveVelocity m v) :=
  (hasFDerivAt_massiveEnergy hm v).fderiv

/-- Exact Fréchet derivative of the massive relativistic velocity $\hat{v}_m$ for $m \ne 0$:
$D_v \hat{v}_m(v)[w] = (v^0_m(v))^{-1} (w - \langle \hat{v}_m(v), w\rangle \hat{v}_m(v))$. -/
theorem hasFDerivAt_massiveVelocity {m : ℝ} (hm : m ≠ 0) (v : V) :
    HasFDerivAt (massiveVelocity m)
      ((massiveEnergy m v)⁻¹ •
        (ContinuousLinearMap.id ℝ V -
          (innerSL ℝ (massiveVelocity m v)).smulRight (massiveVelocity m v))) v := by
  have hEpos : 0 < massiveEnergy m v := massiveEnergy_pos hm v
  have hinv : HasFDerivAt (fun u : V ↦ (massiveEnergy m u)⁻¹)
      (-((massiveEnergy m v) ^ 2)⁻¹ • innerSL ℝ (massiveVelocity m v)) v := by
    have h1 := (hasDerivAt_inv hEpos.ne').comp_hasFDerivAt v (hasFDerivAt_massiveEnergy hm v)
    refine h1.congr_fderiv ?_
    ext w
    simp [smul_eq_mul, mul_comm]
  have hprod := hinv.smul (hasFDerivAt_id v)
  change HasFDerivAt (massiveVelocity m) _ v at hprod
  refine hprod.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, neg_apply, id_eq, smul_eq_mul,
    neg_smul, sub_eq_add_neg]
  rw [massiveVelocity_def m v, ← inv_pow, smul_add, smul_neg, smul_smul, smul_smul]
  congr 3
  ring

/-- Directional Fréchet derivative evaluation for `massiveVelocity`. -/
theorem fderiv_massiveVelocity_apply {m : ℝ} (hm : m ≠ 0) (v w : V) :
    fderiv ℝ (massiveVelocity m) v w =
      (massiveEnergy m v)⁻¹ •
        (w - inner ℝ (massiveVelocity m v) w • massiveVelocity m v) := by
  rw [(hasFDerivAt_massiveVelocity hm v).fderiv]
  simp

end InnerProduct

end MassiveKinematics

/-! ### 2. Retarded Glassey–Strauss Magnetic Kernel Momentum Derivative -/

section GlasseyStraussKernel

private lemma inner_comm_real {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (x y : W) : inner ℝ x y = inner ℝ y x := by
  simp [real_inner_comm]

/-- Retarded magnetic potential-curl kernel
$G_m(Y, v) = \frac{Y}{\lVert Y\rVert^2} \times \frac{\hat{v}_m(v)}{1 + \langle \hat{v}_m(v),
Y / \lVert Y\rVert\rangle}$ on $\mathbb{R}^3 \times \mathbb{R}^3$. -/
def glasseyStraussMagKernel (m : ℝ) (Y v : Ed3) : Ed3 :=
  euclidCross3 ((‖Y‖ ^ 2)⁻¹ • Y)
    ((1 + inner ℝ (massiveVelocity m v) (‖Y‖⁻¹ • Y))⁻¹ • massiveVelocity m v)

/-- Definitional unfolding of `glasseyStraussMagKernel`. -/
lemma glasseyStraussMagKernel_def (m : ℝ) (Y v : Ed3) :
    glasseyStraussMagKernel m Y v =
      euclidCross3 ((‖Y‖ ^ 2)⁻¹ • Y)
        ((1 + inner ℝ (massiveVelocity m v) (‖Y‖⁻¹ • Y))⁻¹ • massiveVelocity m v) := rfl

private def euclidCross3RightCLM (a : Ed3) : Ed3 →L[ℝ] Ed3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ euclidCross3 a u
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring }

@[simp]
private lemma euclidCross3RightCLM_apply (a u : Ed3) :
    euclidCross3RightCLM a u = euclidCross3 a u := rfl

/-- **Momentum directional derivative of the Glassey–Strauss magnetic kernel**: for $m \ne 0$ and
$Y \ne 0$, letting $\omega = \lVert Y\rVert^{-1} Y$,
$(K \cdot \nabla_v) G_m(Y, v) = \frac{1}{v^0_m(v)(1 + \langle \hat{v}_m(v), \omega\rangle)}
\frac{Y}{\lVert Y\rVert^2} \times \bigl(K - \frac{\langle \hat{v}_m(v) + \omega, K\rangle}
{1 + \langle \hat{v}_m(v), \omega\rangle} \hat{v}_m(v)\bigr)$. -/
theorem fderiv_glasseyStraussMagKernel_apply {m : ℝ} (hm : m ≠ 0) {Y : Ed3} (hY : Y ≠ 0)
    (v K : Ed3) :
    let ω : Ed3 := ‖Y‖⁻¹ • Y
    let d : ℝ := 1 + inner ℝ (massiveVelocity m v) ω
    fderiv ℝ (glasseyStraussMagKernel m Y) v K =
      (massiveEnergy m v * d)⁻¹ •
        euclidCross3 ((‖Y‖ ^ 2)⁻¹ • Y)
          (K - (inner ℝ (massiveVelocity m v + ω) K / d) • massiveVelocity m v) := by
  intro ω d
  have hω : ‖ω‖ ≤ 1 := by
    simp only [ω, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY)]
  have hd_pos : 0 < d := dopplerFactor_pos hm hω v
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hE_ne : massiveEnergy m v ≠ 0 := (massiveEnergy_pos hm v).ne'
  have hvel := hasFDerivAt_massiveVelocity hm v
  have hdop : HasFDerivAt (fun u : Ed3 ↦ 1 + inner ℝ (massiveVelocity m u) ω)
      ((innerSL ℝ ω).comp (fderiv ℝ (massiveVelocity m) v)) v := by
    have hlin : HasFDerivAt (fun w : Ed3 ↦ inner ℝ w ω) (innerSL ℝ ω) (massiveVelocity m v) := by
      simpa [real_inner_comm] using (innerSL ℝ ω).hasFDerivAt (x := massiveVelocity m v)
    simpa using (hlin.comp v hvel.differentiableAt.hasFDerivAt).const_add 1
  have hinv_dop : HasFDerivAt (fun u : Ed3 ↦ (1 + inner ℝ (massiveVelocity m u) ω)⁻¹)
      (-(d ^ 2)⁻¹ • ((innerSL ℝ ω).comp (fderiv ℝ (massiveVelocity m) v))) v := by
    have h1 := (hasDerivAt_inv hd_ne).comp_hasFDerivAt v hdop
    refine h1.congr_fderiv ?_
    ext w
    simp [d, smul_eq_mul]
  have hquot := hinv_dop.smul hvel
  have hcross := (euclidCross3RightCLM ((‖Y‖ ^ 2)⁻¹ • Y)).hasFDerivAt.comp v hquot
  change HasFDerivAt (glasseyStraussMagKernel m Y) _ v at hcross
  rw [hcross.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    fderiv_massiveVelocity_apply hm, euclidCross3RightCLM_apply]
  have hpull : ∀ (c : ℝ) (u : Ed3),
      c • euclidCross3 ((‖Y‖ ^ 2)⁻¹ • Y) u = euclidCross3 ((‖Y‖ ^ 2)⁻¹ • Y) (c • u) :=
    fun c u ↦ ((euclidCross3RightCLM ((‖Y‖ ^ 2)⁻¹ • Y)).map_smul c u).symm
  rw [hpull]
  congr 1
  have hinner_ω : inner ℝ ω
      ((massiveEnergy m v)⁻¹ • (K - inner ℝ (massiveVelocity m v) K • massiveVelocity m v)) =
      (massiveEnergy m v)⁻¹ *
        (inner ℝ ω K - (d - 1) * inner ℝ (massiveVelocity m v) K) := by
    rw [inner_smul_right, inner_sub_right, inner_smul_right,
      inner_comm_real ω (massiveVelocity m v)]
    dsimp only [d]
    ring
  rw [hinner_ω, inner_add_left]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  change (1 + inner ℝ (massiveVelocity m v) ω)⁻¹ * _ + _ = _
  rw [show 1 + inner ℝ (massiveVelocity m v) ω = d from rfl]
  field_simp [hd_ne, hE_ne]
  ring

end GlasseyStraussKernel

/-! ### 3. Massive Lorentz–Gravity Force, Liouville Theorem, and Mechanical Energy ODE -/

section LorentzGravity

/-- Standard upward vertical basis vector $\hat{e}_3 = (0, 0, 1)^\top \in \mathbb{R}^3$. -/
def e3Vec : Ed3 := EuclideanSpace.single 2 1

/-- Definitional unfolding of `e3Vec`. -/
lemma e3Vec_def : e3Vec = EuclideanSpace.single 2 1 := rfl

@[simp, grind =]
lemma e3Vec_zero : e3Vec 0 = 0 := by simp [e3Vec_def]

@[simp, grind =]
lemma e3Vec_one : e3Vec 1 = 0 := by simp [e3Vec_def]

@[simp, grind =]
lemma e3Vec_two : e3Vec 2 = 1 := by simp [e3Vec_def]

@[simp]
lemma norm_e3Vec : ‖e3Vec‖ = 1 := by simp [e3Vec_def]

@[simp, grind =]
lemma inner_e3Vec_right (u : Ed3) : inner ℝ u e3Vec = u 2 := by
  simp [e3Vec_def, EuclideanSpace.inner_single_right]

@[simp, grind =]
lemma inner_e3Vec_left (u : Ed3) : inner ℝ e3Vec u = u 2 := by
  simp [e3Vec_def, EuclideanSpace.inner_single_left]

/-- Massive relativistic Lorentz force with charge $q$, rest mass $m$, electromagnetic fields
$(E, B)$, and momentum-independent external force $F_{\mathrm{ext}} \in \mathbb{R}^3$:
$F(v) = q (E + \hat{v}_m(v) \times B) + F_{\mathrm{ext}}$. -/
def massiveLorentzForceWithExt (q m : ℝ) (E B F_ext v : Ed3) : Ed3 :=
  q • (E + euclidCross3 (massiveVelocity m v) B) + F_ext

/-- Definitional unfolding of `massiveLorentzForceWithExt`. -/
lemma massiveLorentzForceWithExt_def (q m : ℝ) (E B F_ext v : Ed3) :
    massiveLorentzForceWithExt q m E B F_ext v =
      q • (E + euclidCross3 (massiveVelocity m v) B) + F_ext := rfl

/-- Massive relativistic Lorentz–gravity force with charge $q$, rest mass $m$, downward
gravitational acceleration $-m g \hat{e}_3$, and electromagnetic fields $(E, B)$:
$F_{q, m, g}(E, B, v) = q (E + \hat{v}_m(v) \times B) - m g \hat{e}_3$. -/
def massiveLorentzGravityForce (q m g : ℝ) (E B v : Ed3) : Ed3 :=
  massiveLorentzForceWithExt q m E B (-(m * g) • e3Vec) v

/-- Explicit expansion of `massiveLorentzGravityForce`. -/
lemma massiveLorentzGravityForce_def (q m g : ℝ) (E B v : Ed3) :
    massiveLorentzGravityForce q m g E B v =
      q • (E + euclidCross3 (massiveVelocity m v) B) - (m * g) • e3Vec := by
  simp [massiveLorentzGravityForce, massiveLorentzForceWithExt_def, sub_eq_add_neg]

/-- **Magnetic workless identity**: the magnetic Lorentz term $q (\hat{v}_m(v) \times B)$ is
orthogonal to $\hat{v}_m(v)$, so $\langle F_{q, m, g}(E, B, v), \hat{v}_m(v)\rangle =
q \langle E, \hat{v}_m(v)\rangle - m g (\hat{v}_m(v))_3$. -/
theorem inner_massiveLorentzGravityForce_massiveVelocity (q m g : ℝ) (E B v : Ed3) :
    inner ℝ (massiveLorentzGravityForce q m g E B v) (massiveVelocity m v) =
      q * inner ℝ E (massiveVelocity m v) - m * g * massiveVelocity m v 2 := by
  rw [massiveLorentzGravityForce_def, inner_sub_left, inner_smul_left, inner_add_left,
    inner_euclidCross3_left, inner_smul_left, inner_e3Vec_left]
  simp

private def massiveCrossLeftCLM (B : Ed3) : Ed3 →L[ℝ] Ed3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ euclidCross3 u B
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [euclidCross3_def] <;> ring }

@[simp]
private lemma massiveCrossLeftCLM_apply (B u : Ed3) :
    massiveCrossLeftCLM B u = euclidCross3 u B := rfl

/-- **Momentum-space Liouville incompressibility**: for $m \ne 0$ and any $q \in \mathbb{R}$ and
$E, B, F_{\mathrm{ext}} \in \mathbb{R}^3$, $v \mapsto q (E + \hat{v}_m(v) \times B) +
F_{\mathrm{ext}}$ is identically divergence-free on $\mathbb{R}^3_v$. -/
theorem euclidDiv3_massiveLorentzForceWithExt_eq_zero {q m : ℝ} (hm : m ≠ 0)
    (E B F_ext v : Ed3) :
    euclidDiv3 (massiveLorentzForceWithExt q m E B F_ext) v = 0 := by
  have hmag : HasFDerivAt (fun u : Ed3 ↦ euclidCross3 (massiveVelocity m u) B)
      ((massiveCrossLeftCLM B).comp
        ((massiveEnergy m v)⁻¹ •
          (ContinuousLinearMap.id ℝ Ed3 -
            (innerSL ℝ (massiveVelocity m v)).smulRight (massiveVelocity m v)))) v :=
    (massiveCrossLeftCLM B).hasFDerivAt.comp v (hasFDerivAt_massiveVelocity hm v)
  have htot : HasFDerivAt (massiveLorentzForceWithExt q m E B F_ext)
      (q • ((massiveCrossLeftCLM B).comp
        ((massiveEnergy m v)⁻¹ •
          (ContinuousLinearMap.id ℝ Ed3 -
            (innerSL ℝ (massiveVelocity m v)).smulRight (massiveVelocity m v))))) v := by
    have h1 := ((hmag.const_add E).const_smul q).add_const F_ext
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [euclidDiv3_def, htot.fderiv, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    massiveCrossLeftCLM_apply]
  change inner ℝ (q • euclidCross3 _ B) (EuclideanSpace.single 0 1) +
      inner ℝ (q • euclidCross3 _ B) (EuclideanSpace.single 1 1) +
      inner ℝ (q • euclidCross3 _ B) (EuclideanSpace.single 2 1) = 0
  simp only [inner_smul_left, EuclideanSpace.inner_single_right, euclidCross3_def,
    RCLike.conj_to_real]
  simp
  ring

/-- Momentum-space divergence-free identity for `massiveLorentzGravityForce`. -/
theorem euclidDiv3_massiveLorentzGravityForce_eq_zero {q m g : ℝ} (hm : m ≠ 0)
    (E B v : Ed3) :
    euclidDiv3 (massiveLorentzGravityForce q m g E B) v = 0 :=
  euclidDiv3_massiveLorentzForceWithExt_eq_zero hm E B (-(m * g) • e3Vec) v

/-- Relativistic particle mechanical energy $H_{m, g}(x, v) = \sqrt{m^2 + \lVert v\rVert^2} +
m g x_3$ under downward vertical gravity $g$. -/
def mechanicalEnergy (m g : ℝ) (x v : Ed3) : ℝ :=
  massiveEnergy m v + m * g * x 2

/-- Definitional unfolding of `mechanicalEnergy`. -/
lemma mechanicalEnergy_def (m g : ℝ) (x v : Ed3) :
    mechanicalEnergy m g x v = massiveEnergy m v + m * g * x 2 := rfl

/-- Nonnegativity of `mechanicalEnergy` on the closed upper half-space $x_3 \ge 0$ for
$m, g \ge 0$. -/
theorem mechanicalEnergy_nonneg {m g : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g) {x : Ed3} (hx : 0 ≤ x 2)
    (v : Ed3) :
    0 ≤ mechanicalEnergy m g x v := by
  rw [mechanicalEnergy_def]
  exact add_nonneg (massiveEnergy_nonneg m v) (mul_nonneg (mul_nonneg hm hg) hx)

/-- Domination $v^0_m(v) \le H_{m, g}(x, v)$ on $x_3 \ge 0$ for $m, g \ge 0$. -/
theorem massiveEnergy_le_mechanicalEnergy {m g : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g) {x : Ed3}
    (hx : 0 ≤ x 2) (v : Ed3) :
    massiveEnergy m v ≤ mechanicalEnergy m g x v := by
  rw [mechanicalEnergy_def]
  linarith [mul_nonneg (mul_nonneg hm hg) hx]

/-- Characteristic trajectory $(X, V)$ on $I \subseteq \mathbb{R}$ anchored at $(\tau, x, v)$ for
a relativistic particle of charge $q$ and mass $m$ under $(E, B)$ and downward gravity $-m g
\hat{e}_3$. -/
def IsMassiveLorentzGravityCharOn (q m g : ℝ) (E B : ℝ → Ed3 → Ed3) (I : Set ℝ) (τ : ℝ)
    (x v : Ed3) (X V : ℝ → Ed3) : Prop :=
  X τ = x ∧ V τ = v ∧
    (∀ s ∈ I, HasDerivWithinAt X (massiveVelocity m (V s)) I s) ∧
    (∀ s ∈ I, HasDerivWithinAt V (massiveLorentzGravityForce q m g (E s (X s)) (B s (X s)) (V s))
      I s)

@[simp, grind =]
lemma isMassiveLorentzGravityCharOn_iff {q m g : ℝ} {E B : ℝ → Ed3 → Ed3} {I : Set ℝ} {τ : ℝ}
    {x v : Ed3} {X V : ℝ → Ed3} :
    IsMassiveLorentzGravityCharOn q m g E B I τ x v X V ↔
      X τ = x ∧ V τ = v ∧
        (∀ s ∈ I, HasDerivWithinAt X (massiveVelocity m (V s)) I s) ∧
        (∀ s ∈ I, HasDerivWithinAt V
          (massiveLorentzGravityForce q m g (E s (X s)) (B s (X s)) (V s)) I s) := Iff.rfl

/-- **Exact mechanical energy ODE along relativistic Lorentz–gravity characteristics**:
$\frac{d}{ds}(v^0_m(V(s)) + m g X_3(s)) = q \langle \hat{v}_m(V(s)), E(s, X(s))\rangle$, showing
that neither the magnetic field nor gravity performs net work on $H_{m, g}$. -/
theorem hasDerivWithinAt_mechanicalEnergy_along_char {q m g : ℝ} (hm : m ≠ 0)
    {E B : ℝ → Ed3 → Ed3} {I : Set ℝ} {τ s : ℝ} {x v : Ed3} {X V : ℝ → Ed3}
    (hchar : IsMassiveLorentzGravityCharOn q m g E B I τ x v X V) (hs : s ∈ I) :
    HasDerivWithinAt (fun r ↦ mechanicalEnergy m g (X r) (V r))
      (q * inner ℝ (massiveVelocity m (V s)) (E s (X s))) I s := by
  obtain ⟨_, _, hdX, hdV⟩ := hchar
  have hdE : HasDerivWithinAt (fun r ↦ massiveEnergy m (V r))
      (inner ℝ (massiveVelocity m (V s))
        (massiveLorentzGravityForce q m g (E s (X s)) (B s (X s)) (V s))) I s := by
    have hc := (hasFDerivAt_massiveEnergy hm (V s)).comp_hasDerivWithinAt s (hdV s hs)
    exact hc
  have hdX3 : HasDerivWithinAt (fun r ↦ X r 2) (massiveVelocity m (V s) 2) I s := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt s
      (hdX s hs)
    exact hc
  have hsum := hdE.add (hdX3.const_mul (m * g))
  change HasDerivWithinAt (fun r ↦ mechanicalEnergy m g (X r) (V r)) _ I s at hsum
  refine hsum.congr_deriv ?_
  rw [inner_comm_real (massiveVelocity m (V s))
      (massiveLorentzGravityForce q m g (E s (X s)) (B s (X s)) (V s)),
    inner_massiveLorentzGravityForce_massiveVelocity, inner_comm_real (E s (X s))]
  ring

end LorentzGravity

/-! ### 4. Gravitational Confinement Travel-Time Bounds and Jüttner–Maxwell Weight Comparison -/

section GravitationalConfinement

/-- Spatial-momentum Jüttner–Maxwell exponential weight
$w_{m, g, \beta, \alpha}(x, v) = \exp\bigl(\beta (v^0_m(v) + m g x_3) +
\alpha \sqrt{x_1^2 + x_2^2}\bigr)$ on $\mathbb{R}^3_x \times \mathbb{R}^3_v$. -/
def juttnerGravityWeight (m g β α : ℝ) (x v : Ed3) : ℝ :=
  Real.exp (β * mechanicalEnergy m g x v + α * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2))

/-- Definitional unfolding of `juttnerGravityWeight`. -/
lemma juttnerGravityWeight_def (m g β α : ℝ) (x v : Ed3) :
    juttnerGravityWeight m g β α x v =
      Real.exp (β * mechanicalEnergy m g x v + α * Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)) := rfl

/-- Strict positivity of `juttnerGravityWeight`. -/
theorem juttnerGravityWeight_pos (m g β α : ℝ) (x v : Ed3) :
    0 < juttnerGravityWeight m g β α x v :=
  Real.exp_pos _

/-- Lower bound $1 \le w_{m, g, \beta, \alpha}(x, v)$ on $x_3 \ge 0$ for nonnegative parameters. -/
theorem one_le_juttnerGravityWeight {m g β α : ℝ} (hm : 0 ≤ m) (hg : 0 ≤ g) (hβ : 0 ≤ β)
    (hα : 0 ≤ α) {x : Ed3} (hx : 0 ≤ x 2) (v : Ed3) :
    1 ≤ juttnerGravityWeight m g β α x v := by
  rw [juttnerGravityWeight_def, Real.one_le_exp_iff]
  exact add_nonneg (mul_nonneg hβ (mechanicalEnergy_nonneg hm hg hx v))
    (mul_nonneg hα (Real.sqrt_nonneg _))

/-- **Gravitational confinement travel-time bound**: if a trajectory $(X, V)$ on $[a, b]$
($a \le t_0 \le b$) remains in the closed upper half-space at the endpoints ($X_3(a) \ge 0$,
$X_3(b) \ge 0$), experiences uniform downward vertical deceleration $\dot{V}_3(s) \le -\kappa m g$,
and has mechanical energy drift $|\dot{H}_{m, g}(s)| \le \eta m g$ with $m > 0$, $g > 0$, and
$0 \le \eta < \kappa$, then
$b - a \le \frac{1}{\kappa m g}(V_3(a) - V_3(b))$ and
$b - a \le \frac{2}{(\kappa - \eta) m g} H_{m, g}(X(t_0), V(t_0))$. -/
theorem travel_time_le_of_vertical_deceleration {m g κ η a b t₀ : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hη : 0 ≤ η) (hκ : η < κ) (hat : a ≤ t₀) (htb : t₀ ≤ b) {X V : ℝ → Ed3}
    (hXa : 0 ≤ X a 2) (hXb : 0 ≤ X b 2)
    (hV3_cont : ContinuousOn (fun s ↦ V s 2) (Icc a b))
    (hH_cont : ContinuousOn (fun s ↦ mechanicalEnergy m g (X s) (V s)) (Icc a b))
    (hV3_dec : ∀ s ∈ Ioo a b, ∃ dV3,
      HasDerivAt (fun r ↦ V r 2) dV3 s ∧ dV3 ≤ -κ * m * g)
    (hH_lip : ∀ s ∈ Ioo a b, ∃ dH,
      HasDerivAt (fun r ↦ mechanicalEnergy m g (X r) (V r)) dH s ∧
        |dH| ≤ η * m * g) :
    b - a ≤ (V a 2 - V b 2) / (κ * m * g) ∧
      b - a ≤ 2 / ((κ - η) * m * g) * mechanicalEnergy m g (X t₀) (V t₀) := by
  have hκpos : 0 < κ := lt_of_le_of_lt hη hκ
  have hκmg : 0 < κ * m * g := mul_pos (mul_pos hκpos hm) hg
  have hab : a ≤ b := hat.trans htb
  let φ : ℝ → ℝ := fun s ↦ V s 2 + κ * m * g * s
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    hV3_cont.add (continuousOn_const.mul continuousOn_id)
  have hφ_anti : AntitoneOn φ (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hφ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dV3, hd, _⟩ := hV3_dec s hs
      exact (hd.add ((hasDerivAt_id s).const_mul
        (κ * m * g))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dV3, hd, hle⟩ := hV3_dec s hs
      have htot := hd.add ((hasDerivAt_id s).const_mul (κ * m * g))
      change HasDerivAt φ (dV3 + κ * m * g * 1) s at htot
      rw [htot.deriv]
      linarith
  have hφ_ab : φ b ≤ φ a := hφ_anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hstep1 : b - a ≤ (V a 2 - V b 2) / (κ * m * g) := by
    rw [le_div_iff₀ hκmg]
    dsimp only [φ] at hφ_ab
    nlinarith
  let H : ℝ → ℝ := fun s ↦ mechanicalEnergy m g (X s) (V s)
  have hH_upper : AntitoneOn (fun s ↦ H s - η * m * g * s) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hH_cont.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dH, hd, _⟩ := hH_lip s hs
      exact (hd.sub ((hasDerivAt_id s).const_mul
        (η * m * g))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dH, hd, hle⟩ := hH_lip s hs
      have htot := hd.sub ((hasDerivAt_id s).const_mul (η * m * g))
      change HasDerivAt (fun r ↦ H r - η * m * g * r) (dH - η * m * g * 1) s at htot
      rw [htot.deriv]
      linarith [(abs_le.mp hle).2]
  have hH_lower : MonotoneOn (fun s ↦ H s + η * m * g * s) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hH_cont.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dH, hd, _⟩ := hH_lip s hs
      exact (hd.add ((hasDerivAt_id s).const_mul
        (η * m * g))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨dH, hd, hle⟩ := hH_lip s hs
      have htot := hd.add ((hasDerivAt_id s).const_mul (η * m * g))
      change HasDerivAt (fun r ↦ H r + η * m * g * r) (dH + η * m * g * 1) s at htot
      rw [htot.deriv]
      linarith [(abs_le.mp hle).1]
  have ht₀_mem : t₀ ∈ Icc a b := ⟨hat, htb⟩
  have hHb : H b - η * m * g * b ≤ H t₀ - η * m * g * t₀ :=
    hH_upper ht₀_mem (right_mem_Icc.mpr hab) htb
  have hHa : H a + η * m * g * a ≤ H t₀ + η * m * g * t₀ :=
    hH_lower (left_mem_Icc.mpr hab) ht₀_mem hat
  have hVa : V a 2 ≤ H a := by
    have h1 : V a 2 ≤ ‖V a‖ := (le_abs_self _).trans (abs_apply_le_norm_ed3 (V a) 2)
    exact h1.trans ((norm_le_massiveEnergy m (V a)).trans
      (massiveEnergy_le_mechanicalEnergy hm.le hg.le hXa (V a)))
  have hVb : -V b 2 ≤ H b := by
    have h1 : -V b 2 ≤ ‖V b‖ := (neg_le_abs _).trans (abs_apply_le_norm_ed3 (V b) 2)
    exact h1.trans ((norm_le_massiveEnergy m (V b)).trans
      (massiveEnergy_le_mechanicalEnergy hm.le hg.le hXb (V b)))
  have hsum_V : V a 2 - V b 2 ≤ 2 * H t₀ + η * m * g * (b - a) := by linarith
  have hdiff_pos : 0 < (κ - η) * m * g := mul_pos (mul_pos (sub_pos.mpr hκ) hm) hg
  refine ⟨hstep1, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hdiff_pos]
  have hmul1 : (b - a) * (κ * m * g) ≤ V a 2 - V b 2 := (le_div_iff₀ hκmg).mp hstep1
  nlinarith

/-- Stationary half-space specialization ($\kappa = 7/8$, $\eta = 1/16$), yielding the sharp
travel-time constant $\frac{2}{7/8 - 1/16} = \frac{32}{13}$. -/
theorem travel_time_le_stationary_32_div_13 {m g a b t₀ : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hat : a ≤ t₀) (htb : t₀ ≤ b) {X V : ℝ → Ed3} (hXa : 0 ≤ X a 2) (hXb : 0 ≤ X b 2)
    (hV3_cont : ContinuousOn (fun s ↦ V s 2) (Icc a b))
    (hH_cont : ContinuousOn (fun s ↦ mechanicalEnergy m g (X s) (V s)) (Icc a b))
    (hV3_dec : ∀ s ∈ Ioo a b, ∃ dV3,
      HasDerivAt (fun r ↦ V r 2) dV3 s ∧ dV3 ≤ -(7 / 8 : ℝ) * m * g)
    (hH_lip : ∀ s ∈ Ioo a b, ∃ dH,
      HasDerivAt (fun r ↦ mechanicalEnergy m g (X r) (V r)) dH s ∧
        |dH| ≤ (1 / 16 : ℝ) * m * g) :
    b - a ≤ 32 / (13 * m * g) * mechanicalEnergy m g (X t₀) (V t₀) := by
  have h := (travel_time_le_of_vertical_deceleration hm hg (by norm_num : (0 : ℝ) ≤ 1 / 16)
    (by norm_num : (1 / 16 : ℝ) < 7 / 8) hat htb hXa hXb hV3_cont hH_cont hV3_dec hH_lip).2
  convert h using 2
  ring

/-- Dynamical specialization ($\kappa = 3/4$, $\eta = 1/8$), yielding the sharp travel-time
constant $\frac{2}{3/4 - 1/8} = \frac{16}{5}$. -/
theorem travel_time_le_dynamical_16_div_5 {m g a b t₀ : ℝ} (hm : 0 < m) (hg : 0 < g)
    (hat : a ≤ t₀) (htb : t₀ ≤ b) {X V : ℝ → Ed3} (hXa : 0 ≤ X a 2) (hXb : 0 ≤ X b 2)
    (hV3_cont : ContinuousOn (fun s ↦ V s 2) (Icc a b))
    (hH_cont : ContinuousOn (fun s ↦ mechanicalEnergy m g (X s) (V s)) (Icc a b))
    (hV3_dec : ∀ s ∈ Ioo a b, ∃ dV3,
      HasDerivAt (fun r ↦ V r 2) dV3 s ∧ dV3 ≤ -(3 / 4 : ℝ) * m * g)
    (hH_lip : ∀ s ∈ Ioo a b, ∃ dH,
      HasDerivAt (fun r ↦ mechanicalEnergy m g (X r) (V r)) dH s ∧
        |dH| ≤ (1 / 8 : ℝ) * m * g) :
    b - a ≤ 16 / (5 * m * g) * mechanicalEnergy m g (X t₀) (V t₀) := by
  have h := (travel_time_le_of_vertical_deceleration hm hg (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 3 / 4) hat htb hXa hXb hV3_cont hH_cont hV3_dec hH_lip).2
  convert h using 2
  ring

/-- **Jüttner–Maxwell weight-ratio comparison**: if the exponent $\Phi(s) = \beta H_{m, g}(X(s),
V(s)) + \alpha \sqrt{X_1(s)^2 + X_2(s)^2}$ is $L$-Lipschitz on $[a, b]$, then for all
$s, s' \in [a, b]$,
$w(Z(s')) / w(Z(s)) \le \exp(L |s' - s|) \le \exp(L (b - a))$. -/
theorem juttnerGravityWeight_ratio_le {m g β α L a b s s' : ℝ} (hL : 0 ≤ L)
    {X V : ℝ → Ed3} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b)
    (hlip : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      |(β * mechanicalEnergy m g (X t₁) (V t₁) + α * Real.sqrt ((X t₁ 0) ^ 2 + (X t₁ 1) ^ 2)) -
        (β * mechanicalEnergy m g (X t₂) (V t₂) + α * Real.sqrt ((X t₂ 0) ^ 2 + (X t₂ 1) ^ 2))| ≤
        L * |t₁ - t₂|) :
    juttnerGravityWeight m g β α (X s') (V s') / juttnerGravityWeight m g β α (X s) (V s) ≤
      Real.exp (L * (b - a)) := by
  rw [juttnerGravityWeight_def, juttnerGravityWeight_def, ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have h1 := (le_abs_self _).trans (hlip s' hs' s hs)
  have habs : |s' - s| ≤ b - a := by
    rw [abs_le]
    exact ⟨by linarith [hs.1, hs.2, hs'.1, hs'.2], by linarith [hs.1, hs.2, hs'.1, hs'.2]⟩
  exact h1.trans (mul_le_mul_of_nonneg_left habs hL)

end GravitationalConfinement

/-! ### 5. Two-Species Charge/Current Moments and Massive Bracket Integrability -/

section TwoSpeciesMoments

/-- Two-species electric charge density $\rho(x) = e \int_{\mathbb{R}^3} (F_+(v) - F_-(v))\,dv$. -/
def twoSpeciesCharge (e_charge : ℝ) (F_pos F_neg : Ed3 → ℝ) : ℝ :=
  e_charge * ∫ v : Ed3, (F_pos v - F_neg v)

/-- Definitional unfolding of `twoSpeciesCharge`. -/
lemma twoSpeciesCharge_def (e_charge : ℝ) (F_pos F_neg : Ed3 → ℝ) :
    twoSpeciesCharge e_charge F_pos F_neg = e_charge * ∫ v : Ed3, (F_pos v - F_neg v) := rfl

/-- Two-species relativistic electric current density
$J(x) = e \int_{\mathbb{R}^3} (F_+(v)\,\hat{v}_{m_+, c}(v) - F_-(v)\,\hat{v}_{m_-, c}(v))\,dv$. -/
def twoSpeciesCurrent (e_charge c m_pos m_neg : ℝ) (F_pos F_neg : Ed3 → ℝ) : Ed3 :=
  e_charge • ∫ v : Ed3,
    (F_pos v • massiveVelocityScaled m_pos c v - F_neg v • massiveVelocityScaled m_neg c v)

/-- Definitional unfolding of `twoSpeciesCurrent`. -/
lemma twoSpeciesCurrent_def (e_charge c m_pos m_neg : ℝ) (F_pos F_neg : Ed3 → ℝ) :
    twoSpeciesCurrent e_charge c m_pos m_neg F_pos F_neg =
      e_charge • ∫ v : Ed3,
        (F_pos v • massiveVelocityScaled m_pos c v -
          F_neg v • massiveVelocityScaled m_neg c v) := rfl

@[simp]
lemma twoSpeciesCharge_zero (e_charge : ℝ) : twoSpeciesCharge e_charge 0 0 = 0 := by
  simp [twoSpeciesCharge_def]

@[simp]
lemma twoSpeciesCurrent_zero (e_charge c m_pos m_neg : ℝ) :
    twoSpeciesCurrent e_charge c m_pos m_neg 0 0 = 0 := by
  simp [twoSpeciesCurrent_def]

/-- **Massive algebraic-decay integrability**: on any finite-dimensional real normed space $V$ with
additive Haar measure $\mu$, if $m \ne 0$, $r > \dim_{\mathbb{R}} V$, and $f : V \to E$ is
$\mu$-a.e. strongly measurable with $\lVert f(v)\rVert \le C (v^0_m(v))^{-r}$, then $f$ is
Bochner integrable with respect to $\mu$. -/
theorem integrable_of_norm_le_massiveEnergy_rpow {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] {μ : Measure V} [μ.IsAddHaarMeasure] {m r C : ℝ} (hm : m ≠ 0)
    (hr : (Module.finrank ℝ V : ℝ) < r) {f : V → E} (hf_meas : AEStronglyMeasurable f μ)
    (hf_bound : ∀ v : V, ‖f v‖ ≤ C * (massiveEnergy m v) ^ (-r)) :
    Integrable f μ := by
  have hint_weight : Integrable (fun v : V ↦ max C 0 * (m ^ 2 + ‖v‖ ^ 2) ^ (-r / 2)) μ :=
    (TauCeti.integrable_rpow_neg_sq_add_norm_sq μ hm hr).const_mul (max C 0)
  refine hint_weight.mono' hf_meas (Eventually.of_forall fun v ↦ ?_)
  have hpos : 0 < m ^ 2 + ‖v‖ ^ 2 := by positivity
  have hrpow : (massiveEnergy m v) ^ (-r) = (m ^ 2 + ‖v‖ ^ 2) ^ (-r / 2) := by
    rw [massiveEnergy_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    ring_nf
  calc ‖f v‖ ≤ C * (massiveEnergy m v) ^ (-r) := hf_bound v
    _ ≤ max C 0 * (massiveEnergy m v) ^ (-r) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg (massiveEnergy_nonneg m v) (-r))
    _ = max C 0 * (m ^ 2 + ‖v‖ ^ 2) ^ (-r / 2) := by rw [hrpow]

/-- Continuity of `massiveEnergy m` on any real normed space. -/
theorem continuous_massiveEnergy {V : Type*} [NormedAddCommGroup V] (m : ℝ) :
    Continuous (massiveEnergy m : V → ℝ) :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- Continuity of `massiveVelocity m` when $m \ne 0$. -/
theorem continuous_massiveVelocity {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℝ} (hm : m ≠ 0) :
    Continuous (massiveVelocity m : V → V) :=
  ((continuous_massiveEnergy m).inv₀ fun v ↦ (massiveEnergy_pos hm v).ne').smul continuous_id

/-- Subluminal integrability preservation: if $g : \mathrm{Ed3} \to \mathbb{R}$ is integrable with
respect to $\mu$, then $v \mapsto g(v) \cdot \hat{v}_m(v)$ is Bochner integrable for all
$m \in \mathbb{R}$. -/
theorem integrable_smul_massiveVelocity {μ : Measure Ed3} (m : ℝ) {g : Ed3 → ℝ}
    (hg : Integrable g μ) :
    Integrable (fun v : Ed3 ↦ g v • massiveVelocity m v) μ := by
  have hmeas_v : Measurable (massiveVelocity m : Ed3 → Ed3) :=
    ((continuous_massiveEnergy m).measurable.inv).smul measurable_id
  refine hg.norm.mono' (hg.1.smul hmeas_v.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg (g v)) (norm_massiveVelocity_le_one m v)

end TwoSpeciesMoments

end KineticTransport
