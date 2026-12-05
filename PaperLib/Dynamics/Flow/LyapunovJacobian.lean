/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multiplicative Flow Cocycles, Geometric Potential, Lyapunov Exponents, and Free Energy

Continuous-time positive multiplicative flow cocycles, expanding cocycles, the infinitesimal
geometric unstable potential $\varphi^{(u)}$, upper and lower Lyapunov exponents in `EReal`,
Lyapunov regularity, periodic-orbit and isometric-orbit evaluations, Fubini integral invariance,
Ruelle–Pesin free-energy bridges, and affine pressure calculus for scaled potentials
$t \mapsto t \cdot \varphi$, proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.IsMultiplicativeFlowCocycle`: positive multiplicative cocycle over a
  continuous-time flow `g : ℝ → X → X`.
* `PaperLib.Dynamics.IsExpandingCocycle`: forward-expanding cocycle predicate (`1 ≤ J t v` for
  `0 ≤ t`).
* `PaperLib.Dynamics.flowGeometricPotential`: infinitesimal geometric potential
  $\varphi^{(u)}(v) = -\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \log J(t, v)$.
* `PaperLib.Dynamics.upperLyapunovExp`, `PaperLib.Dynamics.lowerLyapunovExp`,
  `PaperLib.Dynamics.IsLyapunovRegular`: upper and lower Lyapunov exponents in `EReal` and
  Lyapunov regularity.
* `PaperLib.Dynamics.expCocycle`: constant-growth exponential cocycle `J(t, v) = exp (lam * t)`.

## Main results

* `PaperLib.Dynamics.isMultiplicativeFlowCocycle_exp_flowBirkhoffIntegral`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.nat_mul_period`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.zpow_mul_period`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.isExpandingCocycle_iff_monotone`:
  cocycle laws, periodic-orbit power laws, and monotonicity characterization of expansion.
* `PaperLib.Dynamics.flowGeometricPotential_eq_neg_deriv`,
  `PaperLib.Dynamics.IsExpandingCocycle.flowGeometricPotential_nonpos`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.hasDerivAt_log`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.log_eq_neg_flowBirkhoffIntegral`,
  `PaperLib.Dynamics.integral_flowBirkhoffIntegral`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.integral_log_eq_neg_mul_integral`:
  differentiation along orbits, cocycle-to-Birkhoff-integral recovery, and Fubini integral
  invariance under flow-invariant `SFinite` measures.
* `PaperLib.Dynamics.isLyapunovRegular_iff_upper_lower_eq`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.upperLyapunovExp_flow_apply`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.lowerLyapunovExp_flow_apply`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.isLyapunovRegular_flow_apply_iff`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.isLyapunovRegular_of_periodic_of_bdd`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.isLyapunovRegular_of_periodic_of_continuousOn`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.isLyapunovRegular_of_periodic_of_isExpanding`,
  `PaperLib.Dynamics.IsMultiplicativeFlowCocycle.isLyapunovRegular_iff_tendsto_birkhoffAverage`:
  flow-invariance of Lyapunov exponents, periodic-orbit regularity, and Birkhoff-average
  equivalence.
* `PaperLib.Dynamics.measureFreeEnergy_smul`,
  `PaperLib.Dynamics.measureFreeEnergy_smul_eq_affine`,
  `PaperLib.Dynamics.flowMeasureVarPressure_eq_zero_of_ruelle_pesin`,
  `PaperLib.Dynamics.le_flowMeasureVarPressure_smul_of_pesin`,
  `PaperLib.Dynamics.sSup_smul_image_eq_mul_sInf`,
  `PaperLib.Dynamics.flowMeasureVarPressure_smul_sub_sSup_nonneg_of_pesin`,
  `PaperLib.Dynamics.flowMeasureVarPressure_smul_sub_sSup_ge_of_neg`,
  `PaperLib.Dynamics.flowMeasureVarPressure_smul_convex_comb`,
  `PaperLib.Dynamics.antitone_flowMeasureVarPressure_smul_of_nonpos`:
  Ruelle–Pesin free-energy bridges and affine pressure calculus for scaled potentials.
* `PaperLib.Dynamics.exists_expanding_multiplicativeFlowCocycle_real`,
  `PaperLib.Dynamics.not_isMultiplicativeFlowCocycle_zero_real`,
  `PaperLib.Dynamics.exists_isMultiplicativeFlowCocycle_not_isExpandingCocycle_real`,
  `PaperLib.Dynamics.not_isLyapunovRegular_exp_mul_sin_real`:
  concrete separation examples on `ℝ`.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995. doi:10.1017/cbo9780511809187
* L. Barreira and Y. Pesin, *Nonuniform Hyperbolicity: Dynamics of Systems with Nonzero
  Lyapunov Exponents*, Cambridge University Press, 2007. doi:10.1017/cbo9781107326026
* G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999.
  doi:10.1007/978-1-4612-1600-1
* Y. B. Pesin, *Characteristic Lyapunov exponents and smooth ergodic theory*,
  Russian Mathematical Surveys 32(4) (1977), 55–114. doi:10.1070/rm1977v032n04abeh001639
* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*,
  Inventiones Mathematicae 29 (1975), 181–202; reprinted in *The Theory of Chaotic Attractors*,
  Springer, 2004. doi:10.1007/978-0-387-21830-4_5
* G. Knieper, *The uniqueness of the measure of maximal entropy for geodesic flows on rank 1
  manifolds*, Annals of Mathematics 148(1) (1998), 291–314. doi:10.2307/120995
-/

public section

open Dynamics Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### 1. Multiplicative and Expanding Flow Cocycles -/

section MultiplicativeCocycle
variable {X : Type*}

/-- Positive multiplicative cocycle `J : ℝ → X → ℝ` over `g : ℝ → X → X`:
`J 0 v = 1`, `0 < J t v`, and `J (s + t) v = J s (g t v) * J t v`. -/
def IsMultiplicativeFlowCocycle (g : ℝ → X → X) (J : ℝ → X → ℝ) : Prop :=
  (∀ v : X, J 0 v = 1) ∧ (∀ t : ℝ, ∀ v : X, 0 < J t v) ∧
    (∀ s t : ℝ, ∀ v : X, J (s + t) v = J s (g t v) * J t v)

lemma isMultiplicativeFlowCocycle_def (g : ℝ → X → X) (J : ℝ → X → ℝ) :
    IsMultiplicativeFlowCocycle g J = ((∀ v : X, J 0 v = 1) ∧ (∀ t : ℝ, ∀ v : X, 0 < J t v) ∧
      (∀ s t : ℝ, ∀ v : X, J (s + t) v = J s (g t v) * J t v)) := by
  rw [IsMultiplicativeFlowCocycle]

@[grind =] lemma isMultiplicativeFlowCocycle_iff {g : ℝ → X → X} {J : ℝ → X → ℝ} :
    IsMultiplicativeFlowCocycle g J ↔ (∀ v : X, J 0 v = 1) ∧ (∀ t : ℝ, ∀ v : X, 0 < J t v) ∧
      (∀ s t : ℝ, ∀ v : X, J (s + t) v = J s (g t v) * J t v) := by
  rw [IsMultiplicativeFlowCocycle]

/-- Forward-expanding cocycle predicate: `1 ≤ J t v` for all `t ≥ 0` and `v : X`. -/
def IsExpandingCocycle (J : ℝ → X → ℝ) : Prop := ∀ t : ℝ, 0 ≤ t → ∀ v : X, 1 ≤ J t v

lemma isExpandingCocycle_def (J : ℝ → X → ℝ) :
    IsExpandingCocycle J = ∀ t : ℝ, 0 ≤ t → ∀ v : X, 1 ≤ J t v := by rw [IsExpandingCocycle]

@[grind =] lemma isExpandingCocycle_iff {J : ℝ → X → ℝ} :
    IsExpandingCocycle J ↔ ∀ t : ℝ, 0 ≤ t → ∀ v : X, 1 ≤ J t v := by rw [IsExpandingCocycle]

private lemma flow_nat_mul_period {g : ℝ → X → X} (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {T : ℝ} {v : X} (hper : g T v = v) : ∀ n : ℕ, 1 ≤ n → g ((n : ℝ) * T) v = v := by
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simpa using hper
  | succ k ih =>
    have hs : (((k + 1 + 1 : ℕ) : ℝ) * T) = T + (((k + 1 : ℕ) : ℝ) * T) := by push_cast; ring
    rw [hs, hadd, ih (by omega), hper]

/-- The constant-one function is a multiplicative flow cocycle over any `g`. -/
theorem isMultiplicativeFlowCocycle_one (g : ℝ → X → X) :
    IsMultiplicativeFlowCocycle g (fun _ _ ↦ 1) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ by ring⟩

/-- The constant-one cocycle is expanding. -/
theorem isExpandingCocycle_one : IsExpandingCocycle (fun (_ : ℝ) (_ : X) ↦ (1 : ℝ)) :=
  fun _ _ _ ↦ le_rfl

/-- The exponential of an orbit-continuous Birkhoff integral is a multiplicative flow cocycle. -/
theorem isMultiplicativeFlowCocycle_exp_flowBirkhoffIntegral {g : ℝ → X → X}
    (hadd : ∀ s t x, g (s + t) x = g s (g t x)) {φ : X → ℝ} (hφ : IsOrbitContinuous g φ) :
    IsMultiplicativeFlowCocycle g (fun t v ↦ Real.exp (flowBirkhoffIntegral g φ t v)) := by
  refine ⟨fun v ↦ by simp, fun _ _ ↦ Real.exp_pos _, fun s t v ↦ ?_⟩
  dsimp only; rw [← Real.exp_add, add_comm s t, flowBirkhoffIntegral_add hadd hφ t s v, add_comm]

namespace IsMultiplicativeFlowCocycle
variable {g : ℝ → X → X} {J J₁ J₂ : ℝ → X → ℝ}

lemma zero_apply (hJ : IsMultiplicativeFlowCocycle g J) (v : X) : J 0 v = 1 := hJ.1 v

lemma pos (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) : 0 < J t v := hJ.2.1 t v

lemma ne_zero (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) : J t v ≠ 0 := (hJ.pos t v).ne'

lemma nonneg (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) : 0 ≤ J t v := (hJ.pos t v).le

lemma mul_add (hJ : IsMultiplicativeFlowCocycle g J) (s t : ℝ) (v : X) :
    J (s + t) v = J s (g t v) * J t v := hJ.2.2 s t v

/-- Time-reversal identity `J (-t) v = (J t (g (-t) v))⁻¹`. -/
theorem neg_apply (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) :
    J (-t) v = (J t (g (-t) v))⁻¹ := by
  have h := hJ.mul_add t (-t) v; rw [add_neg_cancel, hJ.zero_apply] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- Inverse cocycle identity `(J t v)⁻¹ = J (-t) (g t v)`. -/
theorem inv_apply (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) :
    (J t v)⁻¹ = J (-t) (g t v) := by
  have h := hJ.mul_add (-t) t v; rw [neg_add_cancel, hJ.zero_apply] at h
  exact (eq_inv_of_mul_eq_one_left h.symm).symm

/-- Quotient cocycle identity `J (s - t) (g t v) = J s v / J t v`. -/
theorem sub_apply (hJ : IsMultiplicativeFlowCocycle g J) (s t : ℝ) (v : X) :
    J (s - t) (g t v) = J s v / J t v := by
  have h := hJ.mul_add (s - t) t v; rw [sub_add_cancel] at h
  exact eq_div_of_mul_eq (hJ.ne_zero t v) h.symm

lemma log_zero (hJ : IsMultiplicativeFlowCocycle g J) (v : X) : Real.log (J 0 v) = 0 := by
  rw [hJ.zero_apply, Real.log_one]

/-- Additive logarithmic cocycle law. -/
theorem log_add (hJ : IsMultiplicativeFlowCocycle g J) (s t : ℝ) (v : X) :
    Real.log (J (s + t) v) = Real.log (J s (g t v)) + Real.log (J t v) := by
  rw [hJ.mul_add, Real.log_mul (hJ.ne_zero s (g t v)) (hJ.ne_zero t v)]

lemma log_neg (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) :
    Real.log (J (-t) v) = -Real.log (J t (g (-t) v)) := by rw [hJ.neg_apply, Real.log_inv]

lemma log_neg_apply (hJ : IsMultiplicativeFlowCocycle g J) (t : ℝ) (v : X) :
    Real.log (J (-t) (g t v)) = -Real.log (J t v) := by rw [← hJ.inv_apply, Real.log_inv]

lemma log_sub_apply (hJ : IsMultiplicativeFlowCocycle g J) (s t : ℝ) (v : X) :
    Real.log (J (s - t) (g t v)) = Real.log (J s v) - Real.log (J t v) := by
  rw [hJ.sub_apply, Real.log_div (hJ.ne_zero s v) (hJ.ne_zero t v)]

/-- Pointwise product of multiplicative flow cocycles is a multiplicative flow cocycle. -/
theorem mul (h₁ : IsMultiplicativeFlowCocycle g J₁) (h₂ : IsMultiplicativeFlowCocycle g J₂) :
    IsMultiplicativeFlowCocycle g (fun t v ↦ J₁ t v * J₂ t v) :=
  ⟨fun v ↦ by dsimp only; rw [h₁.zero_apply, h₂.zero_apply, mul_one],
   fun t v ↦ mul_pos (h₁.pos t v) (h₂.pos t v),
   fun s t v ↦ by dsimp only; rw [h₁.mul_add, h₂.mul_add]; ring⟩

/-- Pointwise inverse of a multiplicative flow cocycle is a multiplicative flow cocycle. -/
theorem inv (hJ : IsMultiplicativeFlowCocycle g J) :
    IsMultiplicativeFlowCocycle g (fun t v ↦ (J t v)⁻¹) :=
  ⟨fun v ↦ by dsimp only; rw [hJ.zero_apply, inv_one],
   fun t v ↦ inv_pos.mpr (hJ.pos t v), fun s t v ↦ by dsimp only; rw [hJ.mul_add, mul_inv]⟩

/-- Any real power `J ^ r` of a multiplicative flow cocycle is a multiplicative flow cocycle. -/
theorem rpow (hJ : IsMultiplicativeFlowCocycle g J) (r : ℝ) :
    IsMultiplicativeFlowCocycle g (fun t v ↦ (J t v) ^ r) :=
  ⟨fun v ↦ by dsimp only; rw [hJ.zero_apply, Real.one_rpow],
   fun t v ↦ Real.rpow_pos_of_pos (hJ.pos t v) r, fun s t v ↦ by
     dsimp only; rw [hJ.mul_add, Real.mul_rpow (hJ.nonneg s (g t v)) (hJ.nonneg t v)]⟩

/-- Periodic-orbit power law `J (n * T) v = (J T v) ^ n` for `n : ℕ`. -/
theorem nat_mul_period (hJ : IsMultiplicativeFlowCocycle g J)
    (hadd : ∀ s t x, g (s + t) x = g s (g t x)) {T : ℝ} {v : X} (hper : g T v = v) (n : ℕ) :
    J ((n : ℝ) * T) v = (J T v) ^ n := by
  induction n with
  | zero => simp [hJ.zero_apply]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hs : (((m + 1 + 1 : ℕ) : ℝ) * T) = T + (((m + 1 : ℕ) : ℝ) * T) := by push_cast; ring
      rw [hs, hJ.mul_add, flow_nat_mul_period hadd hper (m + 1) (by omega), ih]; ring

/-- Logarithmic periodic-orbit scaling `log (J (n * T) v) = n * log (J T v)` for `n : ℕ`. -/
theorem log_nat_mul_period (hJ : IsMultiplicativeFlowCocycle g J)
    (hadd : ∀ s t x, g (s + t) x = g s (g t x)) {T : ℝ} {v : X} (hper : g T v = v) (n : ℕ) :
    Real.log (J ((n : ℝ) * T) v) = (n : ℝ) * Real.log (J T v) := by
  rw [hJ.nat_mul_period hadd hper n, Real.log_pow]

/-- Integer-multiple periodic-orbit power law `J (k * T) v = (J T v) ^ k` for `k : ℤ`. -/
theorem zpow_mul_period (hJ : IsMultiplicativeFlowCocycle g J)
    (hadd : ∀ s t x, g (s + t) x = g s (g t x)) {T : ℝ} {v : X}
    (h0 : g 0 v = v) (hper : g T v = v) (k : ℤ) : J ((k : ℝ) * T) v = (J T v) ^ k := by
  cases k with
  | ofNat n => simpa using hJ.nat_mul_period hadd hper n
  | negSucc n =>
    have hpn : g (-T) v = v := by
      have h := hadd (-T) T v; rw [neg_add_cancel, h0, hper] at h; exact h.symm
    have hs : ((Int.negSucc n : ℤ) : ℝ) * T = ((n + 1 : ℕ) : ℝ) * (-T) := by push_cast; ring
    rw [hs, hJ.nat_mul_period hadd hpn (n + 1), hJ.neg_apply, hpn, inv_pow, zpow_negSucc]
end IsMultiplicativeFlowCocycle

namespace IsExpandingCocycle
variable {g : ℝ → X → X} {J : ℝ → X → ℝ}

lemma one_le (hexp : IsExpandingCocycle J) {t : ℝ} (ht : 0 ≤ t) (v : X) : 1 ≤ J t v := hexp t ht v

lemma log_nonneg (hexp : IsExpandingCocycle J) {t : ℝ} (ht : 0 ≤ t) (v : X) :
    0 ≤ Real.log (J t v) := Real.log_nonneg (hexp.one_le ht v)

/-- A multiplicative expanding cocycle satisfies `J t v ≤ 1` for all `t ≤ 0`. -/
theorem le_one_of_nonpos (hJ : IsMultiplicativeFlowCocycle g J) (hexp : IsExpandingCocycle J)
    {t : ℝ} (ht : t ≤ 0) (v : X) : J t v ≤ 1 := by
  have h1 : 1 ≤ J (-t) (g t v) := hexp.one_le (neg_nonneg.mpr ht) (g t v)
  rw [← hJ.inv_apply] at h1; exact (one_le_inv₀ (hJ.pos t v)).mp h1

/-- A multiplicative expanding cocycle is monotone in time along every orbit. -/
theorem monotone (hJ : IsMultiplicativeFlowCocycle g J) (hexp : IsExpandingCocycle J) (v : X) :
    Monotone (fun t : ℝ ↦ J t v) := fun t₁ t₂ ht ↦ by
  dsimp only
  have hs : t₂ = (t₂ - t₁) + t₁ := by ring
  rw [hs, hJ.mul_add]
  exact le_mul_of_one_le_left (hJ.nonneg t₁ v) (hexp.one_le (sub_nonneg.mpr ht) (g t₁ v))

/-- The logarithm of a multiplicative expanding cocycle is monotone in time along every orbit. -/
theorem monotone_log (hJ : IsMultiplicativeFlowCocycle g J) (hexp : IsExpandingCocycle J) (v : X) :
    Monotone (fun t : ℝ ↦ Real.log (J t v)) :=
  fun t₁ _ ht ↦ Real.log_le_log (hJ.pos t₁ v) (hexp.monotone hJ v ht)
end IsExpandingCocycle

/-- A multiplicative flow cocycle is expanding iff it is monotone in time along every orbit. -/
theorem IsMultiplicativeFlowCocycle.isExpandingCocycle_iff_monotone {g : ℝ → X → X}
    {J : ℝ → X → ℝ} (hJ : IsMultiplicativeFlowCocycle g J) :
    IsExpandingCocycle J ↔ ∀ v : X, Monotone (fun t : ℝ ↦ J t v) :=
  ⟨fun hexp ↦ hexp.monotone hJ, fun hmono t ht v ↦ by rw [← hJ.zero_apply v]; exact hmono v ht⟩

end MultiplicativeCocycle

/-! ### 2. Infinitesimal Geometric Potential and Cocycle-to-Integral Identity -/

section GeometricPotential
variable {X : Type*}

/-- Infinitesimal geometric potential
$\varphi^{(u)}(v) = -\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \log J(t, v)$. -/
noncomputable def flowGeometricPotential (J : ℝ → X → ℝ) (v : X) : ℝ :=
  -deriv (fun t : ℝ ↦ Real.log (J t v)) 0

lemma flowGeometricPotential_def (J : ℝ → X → ℝ) (v : X) :
    flowGeometricPotential J v = -deriv (fun t : ℝ ↦ Real.log (J t v)) 0 := by
  rw [flowGeometricPotential]

/-- Local congruence of `flowGeometricPotential` under eventual equality near `0`. -/
theorem flowGeometricPotential_congr_nhds {J₁ J₂ : ℝ → X → ℝ} {v : X}
    (h : (fun t : ℝ ↦ J₁ t v) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ J₂ t v)) :
    flowGeometricPotential J₁ v = flowGeometricPotential J₂ v := by
  rw [flowGeometricPotential_def, flowGeometricPotential_def]
  exact congrArg Neg.neg (Filter.EventuallyEq.deriv_eq (h.fun_comp Real.log))

/-- If `J 0 v = 1` and `t ↦ J t v` has derivative `d` at `0`, then `φ^(u)(v) = -d`. -/
theorem flowGeometricPotential_eq_neg_of_hasDerivAt {J : ℝ → X → ℝ} {v : X} {d : ℝ}
    (h0 : J 0 v = 1) (hd : HasDerivAt (fun t : ℝ ↦ J t v) d 0) :
    flowGeometricPotential J v = -d := by
  have hlog := hd.log (by rw [h0]; exact one_ne_zero)
  rw [h0, div_one] at hlog; rw [flowGeometricPotential_def, hlog.deriv]

/-- Equivalent form via `deriv (J · v) 0` when `J 0 v = 1` and differentiable at `0`. -/
theorem flowGeometricPotential_eq_neg_deriv {J : ℝ → X → ℝ} {v : X}
    (h0 : J 0 v = 1) (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ J t v) 0) :
    flowGeometricPotential J v = -deriv (fun t : ℝ ↦ J t v) 0 :=
  flowGeometricPotential_eq_neg_of_hasDerivAt h0 hdiff.hasDerivAt

/-- Vanishing when `J t v = 1` in a neighborhood of `0`. -/
theorem flowGeometricPotential_eq_zero_of_eventually_eq_one {J : ℝ → X → ℝ} {v : X}
    (h : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), J t v = 1) : flowGeometricPotential J v = 0 := by
  rw [flowGeometricPotential_congr_nhds (J₂ := fun _ _ ↦ 1) h, flowGeometricPotential_def]; simp

/-- Vanishing on an isometric / flat orbit (`∀ t, J t v = 1`). -/
theorem flowGeometricPotential_eq_zero_of_eq_one {J : ℝ → X → ℝ} {v : X}
    (h : ∀ t : ℝ, J t v = 1) : flowGeometricPotential J v = 0 :=
  flowGeometricPotential_eq_zero_of_eventually_eq_one (Eventually.of_forall h)

@[simp, grind =] theorem flowGeometricPotential_one (v : X) :
    flowGeometricPotential (fun (_ : ℝ) (_ : X) ↦ (1 : ℝ)) v = 0 :=
  flowGeometricPotential_eq_zero_of_eq_one fun _ ↦ rfl

/-- Additivity of `flowGeometricPotential` under pointwise cocycle multiplication. -/
theorem flowGeometricPotential_mul {J₁ J₂ : ℝ → X → ℝ} {v : X}
    (h₁0 : J₁ 0 v = 1) (h₂0 : J₂ 0 v = 1) (h₁d : DifferentiableAt ℝ (fun t : ℝ ↦ J₁ t v) 0)
    (h₂d : DifferentiableAt ℝ (fun t : ℝ ↦ J₂ t v) 0) :
    flowGeometricPotential (fun t x ↦ J₁ t x * J₂ t x) v =
      flowGeometricPotential J₁ v + flowGeometricPotential J₂ v := by
  have hmul := h₁d.hasDerivAt.mul h₂d.hasDerivAt
  have h0 : J₁ 0 v * J₂ 0 v = 1 := by rw [h₁0, h₂0, mul_one]
  rw [flowGeometricPotential_eq_neg_of_hasDerivAt h0 hmul,
    flowGeometricPotential_eq_neg_deriv h₁0 h₁d,
    flowGeometricPotential_eq_neg_deriv h₂0 h₂d, h₁0, h₂0]; ring

/-- Negation of `flowGeometricPotential` under pointwise cocycle inversion. -/
theorem flowGeometricPotential_inv (J : ℝ → X → ℝ) (v : X) :
    flowGeometricPotential (fun t x ↦ (J t x)⁻¹) v = -flowGeometricPotential J v := by
  have hlog : (fun t : ℝ ↦ Real.log ((J t v)⁻¹)) = -(fun t : ℝ ↦ Real.log (J t v)) := by
    ext t; exact Real.log_inv (J t v)
  rw [flowGeometricPotential_def, hlog, deriv.neg, flowGeometricPotential_def]

/-- Scalar homogeneity of `flowGeometricPotential` under real powers `J ^ r`. -/
theorem flowGeometricPotential_rpow {J : ℝ → X → ℝ} {v : X} (r : ℝ)
    (h0 : J 0 v = 1) (hpos : ∀ t : ℝ, 0 < J t v)
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ J t v) 0) :
    flowGeometricPotential (fun t x ↦ (J t x) ^ r) v = r * flowGeometricPotential J v := by
  have hlog : (fun t : ℝ ↦ Real.log ((J t v) ^ r)) = fun t : ℝ ↦ r * Real.log (J t v) := by
    ext t; rw [Real.log_rpow (hpos t)]
  rw [flowGeometricPotential_def, hlog, deriv_const_mul _ (hd.log (by rw [h0]; exact one_ne_zero)),
    flowGeometricPotential_def]; ring

/-- Nonpositivity of `flowGeometricPotential J v` when `J 0 v = 1` and `1 ≤ J t v` on `𝓝[>] 0`. -/
theorem flowGeometricPotential_nonpos_of_eventually_one_le {J : ℝ → X → ℝ} {v : X}
    (h0 : J 0 v = 1) (hexp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 1 ≤ J t v)
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ J t v) 0) : flowGeometricPotential J v ≤ 0 := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (J t v)) (deriv (fun t : ℝ ↦ J t v) 0) 0 := by
    simpa [h0] using hd.hasDerivAt.log (by rw [h0]; exact one_ne_zero)
  have hsl : Tendsto (slope (fun t : ℝ ↦ Real.log (J t v)) 0) (𝓝[>] 0)
      (𝓝 (deriv (fun t : ℝ ↦ J t v) 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp hlog).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ slope (fun s : ℝ ↦ Real.log (J s v)) 0 t := by
    filter_upwards [hexp, self_mem_nhdsWithin] with t ht htpos
    simp only [slope_def_field, h0, Real.log_one, sub_zero]
    exact div_nonneg (Real.log_nonneg ht) (le_of_lt htpos)
  rw [flowGeometricPotential_eq_neg_deriv h0 hd]; linarith [ge_of_tendsto hsl hnonneg]

/-- Nonpositivity of `flowGeometricPotential` for expanding multiplicative cocycles. -/
theorem IsExpandingCocycle.flowGeometricPotential_nonpos {g : ℝ → X → X} {J : ℝ → X → ℝ}
    (hJ : IsMultiplicativeFlowCocycle g J) (hexp : IsExpandingCocycle J) {v : X}
    (hd : DifferentiableAt ℝ (fun t : ℝ ↦ J t v) 0) : flowGeometricPotential J v ≤ 0 := by
  refine flowGeometricPotential_nonpos_of_eventually_one_le (hJ.zero_apply v) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with t ht; exact hexp.one_le (le_of_lt ht) v

namespace IsMultiplicativeFlowCocycle
variable {g : ℝ → X → X} {J : ℝ → X → ℝ}

/-- Orbit-wise derivative identity: `u ↦ log (J u v)` has derivative `-φ^(u)(g t v)` at `t`. -/
theorem hasDerivAt_log (hJ : IsMultiplicativeFlowCocycle g J) {v : X} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0) :
    HasDerivAt (fun u : ℝ ↦ Real.log (J u v)) (-flowGeometricPotential J (g t v)) t := by
  have hlog0 : HasDerivAt (fun s : ℝ ↦ Real.log (J s (g t v)))
      (-flowGeometricPotential J (g t v)) (t - t) := by
    rw [sub_self]; have h := (hdiff.log (hJ.ne_zero 0 (g t v))).hasDerivAt
    rwa [flowGeometricPotential_def, neg_neg]
  have hcomp : HasDerivAt (fun u : ℝ ↦ Real.log (J (u - t) (g t v)))
      (-flowGeometricPotential J (g t v)) t := by
    simpa [Function.comp_def] using hlog0.comp_sub_const t
  refine (hcomp.add_const (Real.log (J t v))).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ?_)
  have hu : u = (u - t) + t := by ring
  conv_lhs => rw [hu]
  exact hJ.log_add (u - t) t v

/-- Companion derivative identity: `u ↦ J u v` has derivative `-φ^(u)(g t v) * J t v` at `t`. -/
theorem hasDerivAt_apply (hJ : IsMultiplicativeFlowCocycle g J) {v : X} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0) :
    HasDerivAt (fun u : ℝ ↦ J u v) (-flowGeometricPotential J (g t v) * J t v) t := by
  have hexp := (hJ.hasDerivAt_log hdiff).exp; rw [Real.exp_log (hJ.pos t v), mul_comm] at hexp
  exact hexp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (Real.exp_log (hJ.pos u v)).symm)

/-- Fundamental cocycle-to-integral identity (sharp interval-integrable version). -/
theorem log_eq_neg_flowBirkhoff_of_integrable
    (hJ : IsMultiplicativeFlowCocycle g J) {v : X} {T : ℝ}
    (hdiff : ∀ t ∈ Set.uIcc 0 T, DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0)
    (hint : IntervalIntegrable (fun t : ℝ ↦ flowGeometricPotential J (g t v)) volume 0 T) :
    Real.log (J T v) = -flowBirkhoffIntegral g (flowGeometricPotential J) T v := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hJ.hasDerivAt_log (hdiff t ht)) hint.neg
  rw [hJ.log_zero, sub_zero, intervalIntegral.integral_neg] at hftc
  rw [flowBirkhoffIntegral_def, hftc]

/-- Uniform expansion lower bound: `φ^(u)(g t v) ≤ -c` on `[0, T]` implies `c * T ≤ log (J T v)`. -/
theorem mul_le_log_of_flowGeometricPotential_le (hJ : IsMultiplicativeFlowCocycle g J)
    {v : X} {T c : ℝ} (hT : 0 ≤ T)
    (hdiff : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0)
    (hint : IntervalIntegrable (fun t : ℝ ↦ flowGeometricPotential J (g t v)) volume 0 T)
    (hbound : ∀ t ∈ Set.Icc 0 T, flowGeometricPotential J (g t v) ≤ -c) :
    c * T ≤ Real.log (J T v) := by
  rw [hJ.log_eq_neg_flowBirkhoff_of_integrable (by rwa [Set.uIcc_of_le hT]) hint,
    flowBirkhoffIntegral_def]
  have hle := intervalIntegral.integral_mono_on hT hint intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle; linarith

section OrbitContinuous
variable (hJ : IsMultiplicativeFlowCocycle g J) {v : X}
  (hdiff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0)
  (hcont : IsOrbitContinuous g (flowGeometricPotential J))
include hJ hdiff hcont
/-- Cocycle-to-integral identity under orbit-continuity of `flowGeometricPotential J`. -/
theorem log_eq_neg_flowBirkhoffIntegral (T : ℝ) :
    Real.log (J T v) = -flowBirkhoffIntegral g (flowGeometricPotential J) T v :=
  hJ.log_eq_neg_flowBirkhoff_of_integrable (fun t _ ↦ hdiff t)
    (hcont.intervalIntegrable v 0 T)

/-- Equivalently, `flowBirkhoffIntegral g (flowGeometricPotential J) T v = -log (J T v)`. -/
theorem flowBirkhoffIntegral_flowGeometricPotential (T : ℝ) :
    flowBirkhoffIntegral g (flowGeometricPotential J) T v = -Real.log (J T v) := by
  linarith [hJ.log_eq_neg_flowBirkhoffIntegral hdiff hcont T]

/-- Exponential recovery `J T v = exp (-flowBirkhoffIntegral g (flowGeometricPotential J) T v)`. -/
theorem eq_exp_neg_flowBirkhoffIntegral (T : ℝ) :
    J T v = Real.exp (-flowBirkhoffIntegral g (flowGeometricPotential J) T v) := by
  rw [← hJ.log_eq_neg_flowBirkhoffIntegral hdiff hcont T, Real.exp_log (hJ.pos T v)]

/-- Birkhoff average of `flowGeometricPotential J` equals `-(1 / T) * log (J T v)`. -/
theorem birkhoffAverage_flowGeometricPotential (T : ℝ) :
    (1 / T) * flowBirkhoffIntegral g (flowGeometricPotential J) T v =
      -(1 / T) * Real.log (J T v) := by
  rw [hJ.flowBirkhoffIntegral_flowGeometricPotential hdiff hcont T]; ring
end OrbitContinuous
end IsMultiplicativeFlowCocycle

section InvariantMeasureIntegral
variable [MeasurableSpace X]

private lemma integrable_comp_mp {f : X → X} {μ : Measure X} {φ : X → ℝ}
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) : Integrable (fun v ↦ φ (f v)) μ := by
  have hφ' : Integrable φ (μ.map f) := by rwa [hf.map_eq]
  exact (integrable_map_measure hφ'.aestronglyMeasurable hf.aemeasurable).mp hφ'

private lemma integral_comp_mp {f : X → X} {μ : Measure X} {φ : X → ℝ}
    (hf : MeasurePreserving f μ μ) (hφ : Integrable φ μ) : ∫ v, φ (f v) ∂μ = ∫ v, φ v ∂μ := by
  have hφ' : Integrable φ (μ.map f) := by rwa [hf.map_eq]
  have h := integral_map hf.aemeasurable hφ'.aestronglyMeasurable; rw [hf.map_eq] at h; exact h.symm

private lemma integral_integral_Ioc_flow {g : ℝ → X → X} {μ : Measure X} [SFinite μ]
    {φ : X → ℝ} {a b : ℝ} (hab : a ≤ b) (hmp : ∀ t : ℝ, MeasurePreserving (g t) μ μ)
    (hφ : Integrable φ μ) (hmeas : AEStronglyMeasurable (fun p : X × ℝ ↦ φ (g p.2 p.1))
      (μ.prod (volume.restrict (Set.Ioc a b)))) :
    ∫ v, (∫ t in Set.Ioc a b, φ (g t v)) ∂μ = (b - a) * ∫ v, φ v ∂μ := by
  have hprod : Integrable (fun p : X × ℝ ↦ φ (g p.2 p.1))
      (μ.prod (volume.restrict (Set.Ioc a b))) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun t ↦ integrable_comp_mp (hmp t) hφ, ?_⟩
    have hn : (fun t : ℝ ↦ ∫ v, ‖φ (g t v)‖ ∂μ) = fun _ ↦ ∫ v, ‖φ v‖ ∂μ := by
      ext t; exact integral_comp_mp (hmp t) hφ.norm
    rw [hn]; exact integrable_const _
  rw [integral_integral_swap hprod]
  have hc : (fun t : ℝ ↦ ∫ v, φ (g t v) ∂μ) = fun _ ↦ ∫ v, φ v ∂μ := by
    ext t; exact integral_comp_mp (hmp t) hφ
  rw [hc, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]

/-- Fubini invariance for continuous-time Birkhoff integrals under a flow-invariant `SFinite`
measure `μ`: `∫ v, flowBirkhoffIntegral g φ T v ∂μ = T * ∫ v, φ v ∂μ`. -/
theorem integral_flowBirkhoffIntegral {g : ℝ → X → X} {μ : Measure X} [SFinite μ] {φ : X → ℝ}
    (T : ℝ) (hmp : ∀ t : ℝ, MeasurePreserving (g t) μ μ) (hφ : Integrable φ μ)
    (hmeas : AEStronglyMeasurable (fun p : X × ℝ ↦ φ (g p.2 p.1))
      (μ.prod (volume.restrict (Set.uIoc 0 T)))) :
    ∫ v, flowBirkhoffIntegral g φ T v ∂μ = T * ∫ v, φ v ∂μ := by
  rcases le_total 0 T with hT | hT
  · simp_rw [flowBirkhoffIntegral_def, intervalIntegral.integral_of_le hT]
    rw [Set.uIoc_of_le hT] at hmeas; simpa using integral_integral_Ioc_flow hT hmp hφ hmeas
  · simp_rw [flowBirkhoffIntegral_def, intervalIntegral.integral_of_ge hT]
    rw [integral_neg]; rw [Set.uIoc_of_ge hT] at hmeas
    rw [integral_integral_Ioc_flow hT hmp hφ hmeas]; ring

section CocycleIntegralInvariance
variable {g : ℝ → X → X} {J : ℝ → X → ℝ} {μ : Measure X} [SFinite μ]
  (hJ : IsMultiplicativeFlowCocycle g J) {T : ℝ}
  (hmp : ∀ t : ℝ, MeasurePreserving (g t) μ μ)
  (hdiff : ∀ v : X, ∀ t ∈ Set.uIcc 0 T, DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0)
  (hint : ∀ v : X, IntervalIntegrable
    (fun t : ℝ ↦ flowGeometricPotential J (g t v)) volume 0 T)
  (hφ : Integrable (flowGeometricPotential J) μ)
  (hmeas : AEStronglyMeasurable (fun p : X × ℝ ↦ flowGeometricPotential J (g p.2 p.1))
    (μ.prod (volume.restrict (Set.uIoc 0 T))))
include hJ hmp hdiff hint hφ hmeas
/-- Integrated cocycle-to-potential identity for a flow-invariant measure `μ`:
`∫ v, log (J T v) ∂μ = -T * ∫ v, flowGeometricPotential J v ∂μ`. -/
theorem IsMultiplicativeFlowCocycle.integral_log_eq_neg_mul_integral :
    ∫ v, Real.log (J T v) ∂μ = -T * ∫ v, flowGeometricPotential J v ∂μ := by
  have hlog : ∀ v, Real.log (J T v) = -flowBirkhoffIntegral g (flowGeometricPotential J) T v :=
    fun v ↦ hJ.log_eq_neg_flowBirkhoff_of_integrable (hdiff v) (hint v)
  simp_rw [hlog]; rw [integral_neg, integral_flowBirkhoffIntegral T hmp hφ hmeas]; ring

/-- Time-`T` integral recovery of `∫ φ^(u) dμ` for any `T ≠ 0`. -/
theorem IsMultiplicativeFlowCocycle.integral_potential_eq_neg_div_integral_log
    (hT : T ≠ 0) :
    ∫ v, flowGeometricPotential J v ∂μ = -(1 / T) * ∫ v, Real.log (J T v) ∂μ := by
  rw [hJ.integral_log_eq_neg_mul_integral hmp hdiff hint hφ hmeas]
  field_simp [hT]
end CocycleIntegralInvariance
end InvariantMeasureIntegral
end GeometricPotential

/-! ### 3. Lyapunov Exponents and Regularity -/

section LyapunovExponents
variable {X : Type*}

/-- Upper Lyapunov exponent $\limsup_{t \to +\infty} \frac{1}{t} \log J(t, v)$ in `EReal`. -/
noncomputable def upperLyapunovExp (J : ℝ → X → ℝ) (v : X) : EReal :=
  limsup (fun t : ℝ ↦ ((Real.log (J t v) / t : ℝ) : EReal)) atTop

lemma upperLyapunovExp_def (J : ℝ → X → ℝ) (v : X) :
    upperLyapunovExp J v = limsup (fun t : ℝ ↦ ((Real.log (J t v) / t : ℝ) : EReal)) atTop := by
  rw [upperLyapunovExp]

/-- Lower Lyapunov exponent $\liminf_{t \to +\infty} \frac{1}{t} \log J(t, v)$ in `EReal`. -/
noncomputable def lowerLyapunovExp (J : ℝ → X → ℝ) (v : X) : EReal :=
  liminf (fun t : ℝ ↦ ((Real.log (J t v) / t : ℝ) : EReal)) atTop

lemma lowerLyapunovExp_def (J : ℝ → X → ℝ) (v : X) :
    lowerLyapunovExp J v = liminf (fun t : ℝ ↦ ((Real.log (J t v) / t : ℝ) : EReal)) atTop := by
  rw [lowerLyapunovExp]

/-- Lyapunov regularity with finite exponent `χ : ℝ`:
$\lim_{t \to +\infty} \frac{1}{t} \log J(t, v) = \chi$. -/
def IsLyapunovRegular (J : ℝ → X → ℝ) (v : X) (χ : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ Real.log (J t v) / t) atTop (𝓝 χ)

lemma isLyapunovRegular_def (J : ℝ → X → ℝ) (v : X) (χ : ℝ) :
    IsLyapunovRegular J v χ = Tendsto (fun t : ℝ ↦ Real.log (J t v) / t) atTop (𝓝 χ) := by
  rw [IsLyapunovRegular]

@[simp, grind =] lemma isLyapunovRegular_iff {J : ℝ → X → ℝ} {v : X} {χ : ℝ} :
    IsLyapunovRegular J v χ ↔ Tendsto (fun t : ℝ ↦ Real.log (J t v) / t) atTop (𝓝 χ) := by
  rw [IsLyapunovRegular]

/-- The lower Lyapunov exponent never exceeds the upper Lyapunov exponent. -/
theorem lowerLyapunovExp_le_upperLyapunovExp (J : ℝ → X → ℝ) (v : X) :
    lowerLyapunovExp J v ≤ upperLyapunovExp J v := liminf_le_limsup

/-- Uniqueness of the Lyapunov exponent at a Lyapunov-regular point. -/
theorem IsLyapunovRegular.unique {J : ℝ → X → ℝ} {v : X} {χ₁ χ₂ : ℝ}
    (h₁ : IsLyapunovRegular J v χ₁) (h₂ : IsLyapunovRegular J v χ₂) : χ₁ = χ₂ :=
  tendsto_nhds_unique h₁ h₂

lemma IsLyapunovRegular.upperLyapunovExp_eq {J : ℝ → X → ℝ} {v : X} {χ : ℝ}
    (h : IsLyapunovRegular J v χ) : upperLyapunovExp J v = (χ : EReal) :=
  (EReal.tendsto_coe.mpr h).limsup_eq

lemma IsLyapunovRegular.lowerLyapunovExp_eq {J : ℝ → X → ℝ} {v : X} {χ : ℝ}
    (h : IsLyapunovRegular J v χ) : lowerLyapunovExp J v = (χ : EReal) :=
  (EReal.tendsto_coe.mpr h).liminf_eq

/-- Exact characterization: `IsLyapunovRegular J v χ` iff upper and lower exponents equal `χ`. -/
theorem isLyapunovRegular_iff_upper_lower_eq {J : ℝ → X → ℝ} {v : X} {χ : ℝ} :
    IsLyapunovRegular J v χ ↔
      upperLyapunovExp J v = (χ : EReal) ∧ lowerLyapunovExp J v = (χ : EReal) :=
  ⟨fun h ↦ ⟨h.upperLyapunovExp_eq, h.lowerLyapunovExp_eq⟩,
   fun ⟨hu, hl⟩ ↦ EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hl.ge hu.le)⟩

/-- Nonnegativity of `lowerLyapunovExp` for expanding cocycles. -/
theorem IsExpandingCocycle.lowerLyapunovExp_nonneg {J : ℝ → X → ℝ}
    (hexp : IsExpandingCocycle J) (v : X) : (0 : EReal) ≤ lowerLyapunovExp J v :=
  le_liminf_of_le (by isBoundedDefault) ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
    EReal.coe_nonneg.mpr (div_nonneg (hexp.log_nonneg ht.le v) ht.le))

/-- Nonnegativity of `upperLyapunovExp` for expanding cocycles. -/
theorem IsExpandingCocycle.upperLyapunovExp_nonneg {J : ℝ → X → ℝ}
    (hexp : IsExpandingCocycle J) (v : X) : (0 : EReal) ≤ upperLyapunovExp J v :=
  (hexp.lowerLyapunovExp_nonneg v).trans (lowerLyapunovExp_le_upperLyapunovExp J v)

/-- Every Lyapunov-regular point of an expanding cocycle has nonnegative exponent `0 ≤ χ`. -/
theorem IsExpandingCocycle.lyapunovExp_nonneg {J : ℝ → X → ℝ}
    (hexp : IsExpandingCocycle J) {v : X} {χ : ℝ} (hreg : IsLyapunovRegular J v χ) : 0 ≤ χ := by
  have h := hexp.lowerLyapunovExp_nonneg v; rw [hreg.lowerLyapunovExp_eq] at h
  exact EReal.coe_nonneg.mp h

/-- Isometric orbit regularity when `J t v = 1` eventually as `t → +∞`. -/
theorem isLyapunovRegular_zero_of_eventually_eq_one {J : ℝ → X → ℝ} {v : X}
    (h : ∀ᶠ t : ℝ in atTop, J t v = 1) : IsLyapunovRegular J v 0 :=
  tendsto_const_nhds.congr' (h.mono fun _ ht ↦ by simp [ht])

/-- Isometric orbit regularity when `∀ t, J t v = 1`. -/
theorem isLyapunovRegular_zero_of_eq_one {J : ℝ → X → ℝ} {v : X}
    (h : ∀ t : ℝ, J t v = 1) : IsLyapunovRegular J v 0 :=
  isLyapunovRegular_zero_of_eventually_eq_one (Eventually.of_forall h)

@[simp] theorem upperLyapunovExp_one (v : X) :
    upperLyapunovExp (fun (_ : ℝ) (_ : X) ↦ (1 : ℝ)) v = 0 :=
  (isLyapunovRegular_zero_of_eq_one fun _ ↦ rfl).upperLyapunovExp_eq

@[simp] theorem lowerLyapunovExp_one (v : X) :
    lowerLyapunovExp (fun (_ : ℝ) (_ : X) ↦ (1 : ℝ)) v = 0 :=
  (isLyapunovRegular_zero_of_eq_one fun _ ↦ rfl).lowerLyapunovExp_eq

private lemma limsup_coe_le_of_mul_shift {f h : ℝ → ℝ} {s c : ℝ}
    (hrel : ∀ᶠ t : ℝ in atTop, t * h t = (t + s) * f (t + s) + c) :
    limsup (fun t : ℝ ↦ ((h t : ℝ) : EReal)) atTop ≤
      limsup (fun t : ℝ ↦ ((f t : ℝ) : EReal)) atTop := by
  set L := limsup (fun t : ℝ ↦ ((f t : ℝ) : EReal)) atTop
  have hbound : ∀ b : ℝ, L < (b : EReal) →
      limsup (fun t : ℝ ↦ ((h t : ℝ) : EReal)) atTop ≤ (b : EReal) := by
    intro b hLb
    obtain ⟨a, hLa, hab⟩ : ∃ a : ℝ, L < (a : EReal) ∧ a < b := by
      cases hL : L with
      | bot => exact ⟨b - 1, EReal.bot_lt_coe (b - 1), by linarith⟩
      | top => simp [hL] at hLb
      | coe r =>
        have hrb : r < b := by simpa [hL] using hLb
        exact ⟨(r + b) / 2, by rw [EReal.coe_lt_coe_iff]; linarith, by linarith⟩
    have hf_shift : ∀ᶠ t : ℝ in atTop, f (t + s) < a :=
      (tendsto_atTop_add_const_right atTop s tendsto_id).eventually
        ((eventually_lt_of_limsup_lt hLa).mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht)
    have h0 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + s / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := s)).div_atTop tendsto_id)
    have h1 : Tendsto (fun t : ℝ ↦ (t + s) / t) atTop (𝓝 1) :=
      h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by field_simp [ht.ne'])
    have ht_lim : Tendsto (fun t : ℝ ↦ ((t + s) / t) * a + c / t) atTop (𝓝 a) := by
      simpa using (h1.mul_const a).add ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hrel, hf_shift, ht_lim.eventually (Iio_mem_nhds hab),
      eventually_gt_atTop (max 0 (-s))] with t hrt hfs hblt ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hts : 0 < t + s := by linarith [lt_of_le_of_lt (le_max_right _ _) ht]
    have hht : h t = ((t + s) / t) * f (t + s) + c / t := by field_simp [ht0.ne'] at hrt ⊢; linarith
    exact EReal.coe_le_coe_iff.mpr ((by rw [hht]; gcongr : h t ≤ _).trans hblt.le)
  cases hL : L with
  | top => exact le_top
  | coe r =>
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    cases y with
    | bot => exact absurd hy not_lt_bot | top => exact le_top | coe b => exact hbound b (hL ▸ hy)
  | bot =>
    cases hval : limsup (fun t : ℝ ↦ ((h t : ℝ) : EReal)) atTop with
    | bot => exact le_rfl
    | top => exact absurd (hbound 0 (by rw [hL]; exact EReal.bot_lt_coe 0)) (by simp [hval])
    | coe r =>
      have hb := hbound (r - 1) (by rw [hL]; exact EReal.bot_lt_coe (r - 1))
      rw [hval, EReal.coe_le_coe_iff] at hb; linarith

private lemma le_liminf_coe_of_mul_shift {f h : ℝ → ℝ} {s c : ℝ}
    (hrel : ∀ᶠ t : ℝ in atTop, t * h t = (t + s) * f (t + s) + c) :
    liminf (fun t : ℝ ↦ ((f t : ℝ) : EReal)) atTop ≤
      liminf (fun t : ℝ ↦ ((h t : ℝ) : EReal)) atTop := by
  have hsup := limsup_coe_le_of_mul_shift (f := fun t ↦ -f t) (h := fun t ↦ -h t) (s := s) (c := -c)
    (hrel.mono fun _ ht ↦ by linarith)
  have hneg : ∀ u : ℝ → ℝ, limsup (fun t : ℝ ↦ ((-u t : ℝ) : EReal)) atTop =
      -liminf (fun t : ℝ ↦ ((u t : ℝ) : EReal)) atTop := fun u ↦ by
    have : (fun t : ℝ ↦ ((-u t : ℝ) : EReal)) = -(fun t : ℝ ↦ ((u t : ℝ) : EReal)) := by ext; simp
    rw [this, EReal.limsup_neg]
  rw [hneg h, hneg f] at hsup; exact EReal.neg_le_neg_iff.mp hsup

private lemma mul_shift_log_div_fwd {g : ℝ → X → X} {J : ℝ → X → ℝ}
    (hJ : IsMultiplicativeFlowCocycle g J) (s : ℝ) (v : X) :
    ∀ᶠ t : ℝ in atTop, t * (Real.log (J t (g s v)) / t) =
      (t + s) * (Real.log (J (t + s) v) / (t + s)) + (-Real.log (J s v)) := by
  filter_upwards [eventually_gt_atTop (max 0 (-s))] with t ht
  have ht0 : t ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) ht).ne'
  have hts : t + s ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) ht]
  rw [mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ hts, hJ.log_add t s v]; ring

private lemma mul_shift_log_div_bwd {g : ℝ → X → X} {J : ℝ → X → ℝ}
    (hJ : IsMultiplicativeFlowCocycle g J) (s : ℝ) (v : X) :
    ∀ᶠ t : ℝ in atTop, t * (Real.log (J t v) / t) =
      (t + -s) * (Real.log (J (t + -s) (g s v)) / (t + -s)) + Real.log (J s v) := by
  filter_upwards [eventually_gt_atTop (max 0 s)] with t ht
  have ht0 : t ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) ht).ne'
  have hts : t + -s ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right _ _) ht]
  rw [mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ hts]
  have h := hJ.log_add (t + -s) s v
  have hadd : (t + -s) + s = t := by ring
  rwa [hadd] at h

namespace IsMultiplicativeFlowCocycle
variable {g : ℝ → X → X} {J : ℝ → X → ℝ} (hJ : IsMultiplicativeFlowCocycle g J)
include hJ

/-- Unconditional flow-invariance of the upper Lyapunov exponent (including `⊥` and `⊤`). -/
theorem upperLyapunovExp_flow_apply (s : ℝ) (v : X) :
    upperLyapunovExp J (g s v) = upperLyapunovExp J v :=
  le_antisymm (limsup_coe_le_of_mul_shift (mul_shift_log_div_fwd hJ s v))
    (limsup_coe_le_of_mul_shift (mul_shift_log_div_bwd hJ s v))

/-- Unconditional flow-invariance of the lower Lyapunov exponent (including `⊥` and `⊤`). -/
theorem lowerLyapunovExp_flow_apply (s : ℝ) (v : X) :
    lowerLyapunovExp J (g s v) = lowerLyapunovExp J v :=
  le_antisymm (le_liminf_coe_of_mul_shift (mul_shift_log_div_bwd hJ s v))
    (le_liminf_coe_of_mul_shift (mul_shift_log_div_fwd hJ s v))

/-- Flow-invariance of Lyapunov regularity along `g`. -/
theorem isLyapunovRegular_flow_apply_iff (s : ℝ) (v : X) (χ : ℝ) :
    IsLyapunovRegular J (g s v) χ ↔ IsLyapunovRegular J v χ := by
  rw [isLyapunovRegular_iff_upper_lower_eq, isLyapunovRegular_iff_upper_lower_eq,
    hJ.upperLyapunovExp_flow_apply s v, hJ.lowerLyapunovExp_flow_apply s v]

/-- Periodic-orbit Lyapunov regularity under boundedness of `log (J r v)` on `[0, T]`. -/
theorem isLyapunovRegular_of_periodic_of_bdd (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {T : ℝ} (hT : 0 < T) {v : X} (hper : g T v = v) {C : ℝ}
    (hbdd : ∀ r ∈ Set.Icc 0 T, |Real.log (J r v)| ≤ C) :
    IsLyapunovRegular J v (Real.log (J T v) / T) := by
  rw [isLyapunovRegular_iff, Metric.tendsto_atTop]; intro ε hε; set L := Real.log (J T v) / T
  refine ⟨max T ((C + T * |L|) / ε + 1), fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht; have ht0 : 0 < t := hT.trans_le htT
  set n : ℕ := ⌊t / T⌋₊; have hn_pos : 1 ≤ n := Nat.floor_pos.mpr ((one_le_div hT).mpr htT)
  set r : ℝ := t - (n : ℝ) * T
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht0.le hT.le))]
  have hrT : r < T := by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hlog : Real.log (J t v) = Real.log (J r v) + (n : ℝ) * Real.log (J T v) := by
    have he : t = r + (n : ℝ) * T := by ring
    conv_lhs => rw [he]
    rw [hJ.log_add r ((n : ℝ) * T) v, flow_nat_mul_period hadd hper n hn_pos,
      hJ.log_nat_mul_period hadd hper n]
  have hdiff : Real.log (J t v) / t - L = (Real.log (J r v) - r * L) / t := by
    have h1 : (n : ℝ) * Real.log (J T v) = (t - r) * L := by
      have : (n : ℝ) * T = t - r := by ring
      calc (n : ℝ) * Real.log (J T v) = ((n : ℝ) * T) * (Real.log (J T v) / T) := by
            field_simp [hT.ne']
        _ = (t - r) * L := by rw [this]
    rw [hlog, h1]; field_simp [ht0.ne']; ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos ht0]
  have hnum : |Real.log (J r v) - r * L| ≤ C + T * |L| :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg hr0]; gcongr; exact hbdd r ⟨hr0, hrT.le⟩)
  have hbig : (C + T * |L|) / ε < t := lt_of_lt_of_le (lt_add_one _) ((le_max_right T _).trans ht)
  exact (div_lt_iff₀ ht0).mpr (hnum.trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hε).mp hbig))

/-- Periodic-orbit Lyapunov regularity when `r ↦ J r v` is continuous on `[0, T]`. -/
theorem isLyapunovRegular_of_periodic_of_continuousOn (hadd : ∀ s t x, g (s + t) x = g s (g t x))
    {T : ℝ} (hT : 0 < T) {v : X} (hper : g T v = v)
    (hcont : ContinuousOn (fun r : ℝ ↦ J r v) (Set.Icc 0 T)) :
    IsLyapunovRegular J v (Real.log (J T v) / T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.log fun r _ ↦ hJ.ne_zero r v)
  exact hJ.isLyapunovRegular_of_periodic_of_bdd hadd hT hper (C := C)
    fun r hr ↦ by simpa [Real.norm_eq_abs] using hC r hr

/-- Periodic-orbit Lyapunov regularity for expanding cocycles without continuity assumptions. -/
theorem isLyapunovRegular_of_periodic_of_isExpanding (hexp : IsExpandingCocycle J)
    (hadd : ∀ s t x, g (s + t) x = g s (g t x)) {T : ℝ} (hT : 0 < T) {v : X} (hper : g T v = v) :
    IsLyapunovRegular J v (Real.log (J T v) / T) :=
  hJ.isLyapunovRegular_of_periodic_of_bdd hadd hT hper (C := Real.log (J T v)) fun r hr ↦ by
    rw [abs_of_nonneg (hexp.log_nonneg hr.1 v)]; exact hexp.monotone_log hJ v hr.2

/-- Equivalence between Lyapunov regularity and Birkhoff-average convergence of `φ^(u)`. -/
theorem isLyapunovRegular_iff_tendsto_birkhoffAverage {v : X}
    (hdiff : ∀ t : ℝ, DifferentiableAt ℝ (fun s : ℝ ↦ J s (g t v)) 0)
    (hcont : IsOrbitContinuous g (flowGeometricPotential J)) (χ : ℝ) :
    IsLyapunovRegular J v χ ↔
      Tendsto (fun T : ℝ ↦ (1 / T) * flowBirkhoffIntegral g (flowGeometricPotential J) T v)
        atTop (𝓝 (-χ)) := by
  have heq : (fun T : ℝ ↦ (1 / T) * flowBirkhoffIntegral g (flowGeometricPotential J) T v) =
      fun T : ℝ ↦ -(Real.log (J T v) / T) := by
    ext T; rw [hJ.birkhoffAverage_flowGeometricPotential hdiff hcont T]; ring
  rw [heq, isLyapunovRegular_iff]; exact ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩
end IsMultiplicativeFlowCocycle
end LyapunovExponents

/-! ### 4. Ruelle–Pesin Free-Energy Bridges and Affine Pressure Calculus -/

section FreeEnergyAndPressureCalculus
variable {M : Type*} [MeasurableSpace M]

/-- Scaling the potential in `measureFreeEnergy` scales the integral term linearly. -/
theorem measureFreeEnergy_smul (f : M → M) (t : ℝ) (φ : M → ℝ) (μ : Measure M) :
    measureFreeEnergy f (t • φ) μ =
      (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal + t * ∫ x, φ x ∂μ := by
  rw [measureFreeEnergy_def]
  have hs : ∫ x, (t • φ) x ∂μ = t * ∫ x, φ x ∂μ := by
    simpa [Pi.smul_apply, smul_eq_mul] using integral_const_mul t φ
  rw [hs]

/-- Fundamental affine identity: `h_μ + t ∫ φ dμ = (1 - t) h_μ + t (h_μ + ∫ φ dμ)`. -/
theorem measureFreeEnergy_smul_eq_affine (f : M → M) (t : ℝ) (φ : M → ℝ) (μ : Measure M) :
    measureFreeEnergy f (t • φ) μ =
      (1 - t) * (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal +
        t * measureFreeEnergy f φ μ := by rw [measureFreeEnergy_smul, measureFreeEnergy_def]; ring

/-- Exact affine combination law in the temperature parameter when `a + b = 1`. -/
theorem measureFreeEnergy_smul_affine_comb (f : M → M) (φ : M → ℝ) (μ : Measure M)
    {a b : ℝ} (hab : a + b = 1) (t₁ t₂ : ℝ) :
    measureFreeEnergy f ((a * t₁ + b * t₂) • φ) μ =
      a * measureFreeEnergy f (t₁ • φ) μ + b * measureFreeEnergy f (t₂ • φ) μ := by
  rw [measureFreeEnergy_smul, measureFreeEnergy_smul, measureFreeEnergy_smul]
  linear_combination (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal * hab.symm

/-- Under Pesin's identity `measureFreeEnergy f φ μ = 0`, `F_μ(t • φ) = (1 - t) h_μ(f).toReal`. -/
theorem measureFreeEnergy_smul_of_pesin {f : M → M} {φ : M → ℝ} {μ : Measure M}
    (hpesin : measureFreeEnergy f φ μ = 0) (t : ℝ) :
    measureFreeEnergy f (t • φ) μ =
      (1 - t) * (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal := by
  rw [measureFreeEnergy_smul_eq_affine, hpesin, mul_zero, add_zero]

/-- If `measureFreeEnergy f φ μ = 0` and `h_μ(f).toReal > 0`, then `F_μ(t • φ) > 0` for `t < 1`. -/
theorem measureFreeEnergy_smul_pos_of_pesin {f : M → M} {φ : M → ℝ} {μ : Measure M}
    (hpesin : measureFreeEnergy f φ μ = 0)
    (hpos : 0 < (MeasureTheory.kolmogorovSinaiEntropy f μ).toReal) {t : ℝ} (ht : t < 1) :
    0 < measureFreeEnergy f (t • φ) μ := by
  rw [measureFreeEnergy_smul_of_pesin hpesin t]; exact mul_pos (sub_pos.mpr ht) hpos

/-- Antitonicity of `t ↦ measureFreeEnergy f (t • φ) μ` when `∫ φ dμ ≤ 0`. -/
theorem measureFreeEnergy_smul_antitone_of_integral_nonpos {f : M → M} {φ : M → ℝ} {μ : Measure M}
    (hneg : ∫ x, φ x ∂μ ≤ 0) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    measureFreeEnergy f (t₂ • φ) μ ≤ measureFreeEnergy f (t₁ • φ) μ := by
  rw [measureFreeEnergy_smul, measureFreeEnergy_smul]; linarith [mul_le_mul_of_nonpos_right ht hneg]

/-- Sign-flip identity for `sSup` under multiplication by a negative scalar `t < 0`. -/
theorem sSup_smul_image_eq_mul_sInf {α : Type*} {Λ : Set α} {φ : α → ℝ}
    (hne : Λ.Nonempty) (hbdd : BddBelow (φ '' Λ)) {t : ℝ} (ht : t < 0) :
    sSup ((t • φ) '' Λ) = t * sInf (φ '' Λ) := by
  have hub : ∀ y ∈ (t • φ) '' Λ, y ≤ t * sInf (φ '' Λ) := fun _ ⟨x, hx, he⟩ ↦
    he ▸ mul_le_mul_of_nonpos_left (csInf_le hbdd ⟨x, hx, rfl⟩) ht.le
  apply le_antisymm (csSup_le (hne.image _) hub)
  have hbdd_sup : BddAbove ((t • φ) '' Λ) := ⟨t * sInf (φ '' Λ), hub⟩
  have hlb : (sSup ((t • φ) '' Λ)) / t ≤ sInf (φ '' Λ) := le_csInf (hne.image φ) fun _ ⟨x, hx, he⟩ ↦
    he ▸ (div_le_iff_of_neg ht).mpr (by
      have hle : t * φ x ≤ sSup ((t • φ) '' Λ) := le_csSup hbdd_sup ⟨x, hx, rfl⟩; linarith)
  have hmul := mul_le_mul_of_nonpos_left hlb ht.le; rwa [mul_div_cancel₀ _ ht.ne] at hmul

section VarPressure
variable {g : ℝ → M → M} {Λ : Set M} {φ : M → ℝ}

/-- For `t ≠ 0`, `flowInvariantProbMeasures g Λ (t • φ) = flowInvariantProbMeasures g Λ φ`. -/
theorem flowInvariantProbMeasures_smul_of_ne_zero (g : ℝ → M → M) (Λ : Set M) (φ : M → ℝ)
    {t : ℝ} (ht : t ≠ 0) :
    flowInvariantProbMeasures g Λ (t • φ) = flowInvariantProbMeasures g Λ φ := by
  ext μ; simp only [mem_flowInvariantProbMeasures_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ by simpa [inv_smul_smul₀ ht] using h.smul t⁻¹, fun h ↦ h.smul t⟩

/-- Every admissible measure for `φ` is admissible for `0`. -/
theorem flowInvariantProbMeasures_subset_zero (g : ℝ → M → M) (Λ : Set M) (φ : M → ℝ) :
    flowInvariantProbMeasures g Λ φ ⊆ flowInvariantProbMeasures g Λ 0 := fun μ hμ ↦ by
  simp only [mem_flowInvariantProbMeasures_iff] at hμ ⊢
  exact ⟨hμ.1, hμ.2.1, hμ.2.2.1, integrable_zero M ℝ μ⟩

/-- Any measure admissible for `φ` is admissible for `t • φ` for every `t : ℝ`. -/
theorem mem_flowInvariantProbMeasures_smul {μ : Measure M}
    (hμ : μ ∈ flowInvariantProbMeasures g Λ φ) (t : ℝ) :
    μ ∈ flowInvariantProbMeasures g Λ (t • φ) := by
  simp only [mem_flowInvariantProbMeasures_iff] at hμ ⊢
  exact ⟨hμ.1, hμ.2.1, hμ.2.2.1, hμ.2.2.2.smul t⟩

/-- Bounded measurable potentials have the same admissible invariant probability measures as `0`. -/
theorem flowInvariantProbMeasures_eq_zero_of_bounded (hmeas : Measurable φ) {C : ℝ}
    (hbdd : ∀ x ∈ Λ, |φ x| ≤ C) :
    flowInvariantProbMeasures g Λ φ = flowInvariantProbMeasures g Λ 0 := by
  apply Set.Subset.antisymm (flowInvariantProbMeasures_subset_zero g Λ φ)
  rintro μ ⟨hprob, hinv, hsupp, _⟩
  exact ⟨hprob, hinv, hsupp, Integrable.of_bound hmeas.aestronglyMeasurable C
    ((ae_iff.mpr hsupp).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hbdd x hx)⟩

private lemma flowInvariantProbMeasures_smul_eq_zero_of_bounded (hmeas : Measurable φ) {C : ℝ}
    (hbdd : ∀ x ∈ Λ, |φ x| ≤ C) (s : ℝ) :
    flowInvariantProbMeasures g Λ (s • φ) = flowInvariantProbMeasures g Λ 0 := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [flowInvariantProbMeasures_smul_of_ne_zero g Λ φ hs,
      flowInvariantProbMeasures_eq_zero_of_bounded hmeas hbdd]

/-- Ruelle's inequality plus a Pesin equilibrium state implies zero variational pressure. -/
theorem flowMeasureVarPressure_eq_zero_of_ruelle_pesin
    (hruelle : ∀ μ ∈ flowInvariantProbMeasures g Λ φ, measureFreeEnergy (g 1) φ μ ≤ 0)
    {μ₀ : Measure M} (hμ₀ : μ₀ ∈ flowInvariantProbMeasures g Λ φ)
    (hpesin : measureFreeEnergy (g 1) φ μ₀ = 0) : flowMeasureVarPressure g Λ φ = 0 := by
  have hbdd : BddAbove ((measureFreeEnergy (g 1) φ) '' flowInvariantProbMeasures g Λ φ) :=
    ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact hruelle μ hμ⟩
  refine le_antisymm ?_ (hpesin ▸ le_flowMeasureVarPressure_of_bddAbove hbdd hμ₀)
  rw [flowMeasureVarPressure_def]
  exact csSup_le ⟨_, μ₀, hμ₀, rfl⟩ (by rintro _ ⟨μ, hμ, rfl⟩; exact hruelle μ hμ)

/-- Lower bound on variational pressure `P(t • φ)` from a Pesin measure `μ₀`. -/
theorem le_flowMeasureVarPressure_smul_of_pesin {μ₀ : Measure M}
    (hμ₀ : μ₀ ∈ flowInvariantProbMeasures g Λ φ) (hpesin : measureFreeEnergy (g 1) φ μ₀ = 0)
    (t : ℝ) (hbdd : BddAbove ((measureFreeEnergy (g 1) (t • φ)) ''
      flowInvariantProbMeasures g Λ (t • φ))) :
    (1 - t) * (MeasureTheory.kolmogorovSinaiEntropy (g 1) μ₀).toReal ≤
      flowMeasureVarPressure g Λ (t • φ) := by
  rw [← measureFreeEnergy_smul_of_pesin hpesin t]
  exact le_flowMeasureVarPressure_of_bddAbove hbdd (mem_flowInvariantProbMeasures_smul hμ₀ t)

/-- Strict positivity of `P(t • φ)` for `t < 1` given a positive-entropy Pesin measure `μ₀`. -/
theorem flowMeasureVarPressure_smul_pos_of_pesin {μ₀ : Measure M}
    (hμ₀ : μ₀ ∈ flowInvariantProbMeasures g Λ φ) (hpesin : measureFreeEnergy (g 1) φ μ₀ = 0)
    (hpos : 0 < (MeasureTheory.kolmogorovSinaiEntropy (g 1) μ₀).toReal) {t : ℝ} (ht : t < 1)
    (hbdd : BddAbove ((measureFreeEnergy (g 1) (t • φ)) ''
      flowInvariantProbMeasures g Λ (t • φ))) : 0 < flowMeasureVarPressure g Λ (t • φ) :=
  (mul_pos (sub_pos.mpr ht) hpos).trans_le
    (le_flowMeasureVarPressure_smul_of_pesin hμ₀ hpesin t hbdd)

/-- Nonpositive potential pressure-gap bound for `0 ≤ t` from a Pesin measure `μ₀`. -/
theorem flowMeasureVarPressure_smul_sub_sSup_nonneg_of_pesin (hne : Λ.Nonempty)
    (hnonpos : ∀ x ∈ Λ, φ x ≤ 0) {μ₀ : Measure M} (hμ₀ : μ₀ ∈ flowInvariantProbMeasures g Λ φ)
    (hpesin : measureFreeEnergy (g 1) φ μ₀ = 0) {t : ℝ} (ht0 : 0 ≤ t)
    (hbdd : BddAbove ((measureFreeEnergy (g 1) (t • φ)) ''
      flowInvariantProbMeasures g Λ (t • φ))) :
    (1 - t) * (MeasureTheory.kolmogorovSinaiEntropy (g 1) μ₀).toReal ≤
      flowMeasureVarPressure g Λ (t • φ) - sSup ((t • φ) '' Λ) := by
  have hsup_le : sSup ((t • φ) '' Λ) ≤ 0 := csSup_le (hne.image _) fun _ ⟨x, hx, he⟩ ↦
    he ▸ mul_nonpos_of_nonneg_of_nonpos ht0 (hnonpos x hx)
  linarith [le_flowMeasureVarPressure_smul_of_pesin hμ₀ hpesin t hbdd]

/-- Sharp pressure-gap lower bound for `t < 0` when `φ ≤ 0` on `Λ`. -/
theorem le_flowMeasureVarPressure_smul_sub_sSup_of_neg (hne : Λ.Nonempty)
    (hnonpos : ∀ x ∈ Λ, φ x ≤ 0) (hbdd_below : BddBelow (φ '' Λ)) {t : ℝ} (ht : t < 0)
    {μ : Measure M} (hμ : μ ∈ flowInvariantProbMeasures g Λ φ)
    (hbdd : BddAbove ((measureFreeEnergy (g 1) (t • φ)) ''
      flowInvariantProbMeasures g Λ (t • φ))) :
    (MeasureTheory.kolmogorovSinaiEntropy (g 1) μ).toReal + (-t) * sInf (φ '' Λ) ≤
      flowMeasureVarPressure g Λ (t • φ) - sSup ((t • φ) '' Λ) := by
  rw [sSup_smul_image_eq_mul_sInf hne hbdd_below ht]
  have hP := le_flowMeasureVarPressure_of_bddAbove hbdd (mem_flowInvariantProbMeasures_smul hμ t)
  rw [measureFreeEnergy_smul] at hP
  have hae : ∀ᵐ x ∂μ, φ x ≤ 0 := (ae_iff.mpr hμ.2.2.1).mono fun x hx ↦ hnonpos x hx
  have ht0 : 0 ≤ t * ∫ x, φ x ∂μ := mul_nonneg_of_nonpos_of_nonpos ht.le (integral_nonpos_of_ae hae)
  linarith

/-- Supremum pressure-gap lower bound for `t < 0`:
`P(0) + (-t) * sInf (φ '' Λ) ≤ P(t • φ) - sSup ((t • φ) '' Λ)`. -/
theorem flowMeasureVarPressure_smul_sub_sSup_ge_of_neg (hne : Λ.Nonempty) (hmeas : Measurable φ)
    (hnonpos : ∀ x ∈ Λ, φ x ≤ 0) {C : ℝ} (hbdd_phi : ∀ x ∈ Λ, |φ x| ≤ C)
    (hI_ne : (flowInvariantProbMeasures g Λ 0).Nonempty) {t : ℝ} (ht : t < 0)
    (hbdd : BddAbove ((measureFreeEnergy (g 1) (t • φ)) ''
      flowInvariantProbMeasures g Λ (t • φ))) :
    flowMeasureVarPressure g Λ 0 + (-t) * sInf (φ '' Λ) ≤
      flowMeasureVarPressure g Λ (t • φ) - sSup ((t • φ) '' Λ) := by
  have hbb : BddBelow (φ '' Λ) :=
    ⟨-C, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_of_abs_le (hbdd_phi x hx)⟩
  have heq := flowInvariantProbMeasures_eq_zero_of_bounded (g := g) hmeas hbdd_phi
  have hs : flowMeasureVarPressure g Λ 0 ≤
      flowMeasureVarPressure g Λ (t • φ) - sSup ((t • φ) '' Λ) - (-t) * sInf (φ '' Λ) := by
    rw [flowMeasureVarPressure_def]; refine csSup_le (hI_ne.image _) ?_
    rintro _ ⟨μ, hμ0, rfl⟩; rw [measureFreeEnergy_zero]
    linarith [le_flowMeasureVarPressure_smul_sub_sSup_of_neg hne hnonpos hbb ht
      (heq.symm ▸ hμ0) hbdd]
  linarith

/-- Convexity of `t ↦ flowMeasureVarPressure g Λ (t • φ)` for bounded measurable `φ`. -/
theorem flowMeasureVarPressure_smul_convex_comb (hmeas : Measurable φ) {C : ℝ}
    (hbdd_phi : ∀ x ∈ Λ, |φ x| ≤ C) (hI_ne : (flowInvariantProbMeasures g Λ 0).Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (t₁ t₂ : ℝ)
    (hbdd₁ : BddAbove ((measureFreeEnergy (g 1) (t₁ • φ)) ''
      flowInvariantProbMeasures g Λ (t₁ • φ)))
    (hbdd₂ : BddAbove ((measureFreeEnergy (g 1) (t₂ • φ)) ''
      flowInvariantProbMeasures g Λ (t₂ • φ))) :
    flowMeasureVarPressure g Λ ((a * t₁ + b * t₂) • φ) ≤
      a * flowMeasureVarPressure g Λ (t₁ • φ) + b * flowMeasureVarPressure g Λ (t₂ • φ) := by
  have heq := flowInvariantProbMeasures_smul_eq_zero_of_bounded (g := g) hmeas hbdd_phi
  rw [flowMeasureVarPressure_def, heq]; refine csSup_le (hI_ne.image _) ?_
  rintro _ ⟨μ, hμ0, rfl⟩; rw [measureFreeEnergy_smul_affine_comb (g 1) φ μ hab t₁ t₂]
  have h1 := le_flowMeasureVarPressure_of_bddAbove hbdd₁ ((heq t₁).symm ▸ hμ0)
  have h2 := le_flowMeasureVarPressure_of_bddAbove hbdd₂ ((heq t₂).symm ▸ hμ0)
  nlinarith

/-- Antitonicity of `t ↦ flowMeasureVarPressure g Λ (t • φ)` when `φ ≤ 0` is bounded measurable. -/
theorem antitone_flowMeasureVarPressure_smul_of_nonpos (hmeas : Measurable φ)
    (hnonpos : ∀ x ∈ Λ, φ x ≤ 0) {C : ℝ} (hbdd_phi : ∀ x ∈ Λ, |φ x| ≤ C)
    (hI_ne : (flowInvariantProbMeasures g Λ 0).Nonempty) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hbdd₁ : BddAbove ((measureFreeEnergy (g 1) (t₁ • φ)) ''
      flowInvariantProbMeasures g Λ (t₁ • φ))) :
    flowMeasureVarPressure g Λ (t₂ • φ) ≤ flowMeasureVarPressure g Λ (t₁ • φ) := by
  have heq := flowInvariantProbMeasures_smul_eq_zero_of_bounded (g := g) hmeas hbdd_phi
  rw [flowMeasureVarPressure_def, heq]; refine csSup_le (hI_ne.image _) ?_
  rintro _ ⟨μ, hμ0, rfl⟩
  have hae : ∀ᵐ x ∂μ, φ x ≤ 0 := (ae_iff.mpr hμ0.2.2.1).mono fun x hx ↦ hnonpos x hx
  exact (measureFreeEnergy_smul_antitone_of_integral_nonpos (f := g 1)
    (integral_nonpos_of_ae hae) ht).trans
    (le_flowMeasureVarPressure_of_bddAbove hbdd₁ ((heq t₁).symm ▸ hμ0))
end VarPressure
end FreeEnergyAndPressureCalculus

/-! ### 5. Concrete Non-Vacuity and Separation Witnesses -/

section ConcreteWitnesses
variable {X : Type*}

/-- Exponential cocycle `J(t, v) = exp (lam * t)` with constant growth rate `lam : ℝ`. -/
noncomputable def expCocycle (lam : ℝ) : ℝ → X → ℝ := fun t _ ↦ Real.exp (lam * t)

lemma expCocycle_def (lam : ℝ) (t : ℝ) (v : X) : expCocycle lam t v = Real.exp (lam * t) := by
  rw [expCocycle]

@[simp, grind =] lemma expCocycle_apply (lam : ℝ) (t : ℝ) (v : X) :
    expCocycle lam t v = Real.exp (lam * t) := by rw [expCocycle]

/-- `expCocycle lam` is a multiplicative flow cocycle over any map `g : ℝ → X → X`. -/
theorem isMultiplicativeFlowCocycle_expCocycle (g : ℝ → X → X) (lam : ℝ) :
    IsMultiplicativeFlowCocycle g (expCocycle lam) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ Real.exp_pos _, fun s t _ ↦ by
    simp only [expCocycle_apply, ← Real.exp_add]; ring_nf⟩

/-- On any nonempty space `X`, `expCocycle lam` is expanding iff `0 ≤ lam`. -/
theorem isExpandingCocycle_expCocycle_iff [Nonempty X] (lam : ℝ) :
    IsExpandingCocycle (expCocycle (X := X) lam) ↔ 0 ≤ lam := by
  refine ⟨fun hexp ↦ ?_, fun hlam t ht _ ↦ Real.one_le_exp (mul_nonneg hlam ht)⟩
  obtain ⟨v⟩ := ‹Nonempty X›; simpa using Real.one_le_exp_iff.mp (hexp.one_le zero_le_one v)

@[simp] theorem flowGeometricPotential_expCocycle (lam : ℝ) (v : X) :
    flowGeometricPotential (expCocycle lam) v = -lam := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (lam * Real.exp (lam * 0)) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ lam * t) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
    simpa [mul_comm] using hmul.exp
  exact flowGeometricPotential_eq_neg_of_hasDerivAt (by simp) (by simpa [expCocycle_apply] using hd)

/-- `expCocycle lam` is Lyapunov regular with exponent `lam` at every point. -/
theorem isLyapunovRegular_expCocycle (lam : ℝ) (v : X) :
    IsLyapunovRegular (expCocycle lam) v lam := by
  rw [isLyapunovRegular_iff]
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  simp only [expCocycle_apply, Real.log_exp]; field_simp [ht.ne']

/-- Exact Birkhoff-integral recovery on `expCocycle lam`. -/
theorem log_expCocycle_eq_neg_birkhoff (g : ℝ → X → X) (lam T : ℝ) (v : X) :
    Real.log (expCocycle lam T v) =
      -flowBirkhoffIntegral g (flowGeometricPotential (expCocycle lam)) T v := by
  have hpot : flowGeometricPotential (expCocycle (X := X) lam) = fun _ ↦ -lam := by
    ext x; exact flowGeometricPotential_expCocycle lam x
  rw [expCocycle_apply, Real.log_exp, hpot, flowBirkhoffIntegral_const]; ring

/-- Positive expanding witness on the nontrivial carrier `ℝ`. -/
theorem exists_expanding_multiplicativeFlowCocycle_real :
    ∃ J : ℝ → ℝ → ℝ, IsMultiplicativeFlowCocycle (fun t x ↦ x + t) J ∧
      IsExpandingCocycle J ∧ (∀ v, flowGeometricPotential J v = -1) ∧
      (∀ v, IsLyapunovRegular J v 1) :=
  ⟨expCocycle 1, isMultiplicativeFlowCocycle_expCocycle _ 1,
    (isExpandingCocycle_expCocycle_iff (X := ℝ) 1).mpr zero_le_one,
    fun v ↦ flowGeometricPotential_expCocycle 1 v, fun v ↦ isLyapunovRegular_expCocycle 1 v⟩

/-- Separation witness (non-cocycle): the zero function on `ℝ` is not a flow cocycle. -/
theorem not_isMultiplicativeFlowCocycle_zero_real :
    ¬ IsMultiplicativeFlowCocycle (fun t (x : ℝ) ↦ x + t) (fun _ _ ↦ 0) := fun h ↦ by
  have h0 : (0 : ℝ) = 1 := h.zero_apply 0; norm_num at h0

/-- Separation witness (non-expanding cocycle): `expCocycle (-1)` on `ℝ` is not expanding. -/
theorem exists_isMultiplicativeFlowCocycle_not_isExpandingCocycle_real :
    ∃ J : ℝ → ℝ → ℝ, IsMultiplicativeFlowCocycle (fun t x ↦ x + t) J ∧
      ¬ IsExpandingCocycle J :=
  ⟨expCocycle (-1), isMultiplicativeFlowCocycle_expCocycle _ (-1), by
    rw [isExpandingCocycle_expCocycle_iff]; norm_num⟩

/-- Separation witness (non-regular exponent): `exp (t * sin t)` on `ℝ` is not Lyapunov regular. -/
theorem not_isLyapunovRegular_exp_mul_sin_real :
    ¬ ∃ χ : ℝ, IsLyapunovRegular (fun t (_ : ℝ) ↦ Real.exp (t * Real.sin t)) 0 χ := by
  rintro ⟨χ, hreg⟩
  have hsin : Tendsto Real.sin atTop (𝓝 χ) := hreg.congr' ((eventually_gt_atTop (0 : ℝ)).mono
    fun t ht ↦ by rw [Real.log_exp, mul_div_cancel_left₀ _ ht.ne'])
  have ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * Real.pi)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hb := tendsto_atTop_add_const_right atTop (Real.pi / 2) ha
  have h0 : Tendsto (fun n : ℕ ↦ Real.sin ((n : ℝ) * (2 * Real.pi))) atTop (𝓝 0) := by
    have : (fun n : ℕ ↦ Real.sin ((n : ℝ) * (2 * Real.pi))) = fun _ ↦ 0 := by
      ext n; have he : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [he, Real.sin_nat_mul_pi]
    rw [this]; exact tendsto_const_nhds
  have h1 : Tendsto (fun n : ℕ ↦ Real.sin ((n : ℝ) * (2 * Real.pi) + Real.pi / 2))
      atTop (𝓝 1) := by
    have : (fun n : ℕ ↦ Real.sin ((n : ℝ) * (2 * Real.pi) + Real.pi / 2)) = fun _ ↦ 1 := by
      ext n; rw [Real.sin_add_pi_div_two]; exact Real.cos_nat_mul_two_pi n
    rw [this]; exact tendsto_const_nhds
  linarith [tendsto_nhds_unique (hsin.comp ha) h0, tendsto_nhds_unique (hsin.comp hb) h1]

-- Non-vacuous Ruelle–Pesin example on the nontrivial measurable carrier `ℝ`.
example : flowMeasureVarPressure (fun (_ : ℝ) (x : ℝ) ↦ x) ({0} : Set ℝ) 0 = 0 :=
  flowMeasureVarPressure_id_singleton (0 : ℝ) 0

end ConcreteWitnesses
end PaperLib.Dynamics
