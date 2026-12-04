/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Billiard.ChordGenerating
public import TauCeti.Analysis.Fourier.FourierCoeffOn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Planar Billiard Rational Caustics, Moser–Levi Variational Theory, and Tabachnikov's Conjecture

This module builds on `PaperLib.Dynamics.Billiard.ChordGenerating` to formalize rotational
rational caustics, Moser–Levi circle-homeomorphism conjugacy, Birkhoff's $1/2$-caustic
characterization of constant-width bodies and its even-harmonic Fourier formulation, Euclidean disc
caustics, and Tabachnikov's perturbative caustic rigidity conjecture. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.IsCircleHomeoLift`: orientation-preserving lifts $u \colon \mathbb{R} \to
  \mathbb{R}$ of circle homeomorphisms of period $2\pi$, with bundled `toHomeomorph` and
  `toAddCircleHomeomorph`.
- `PaperLib.Dynamics.IsRationalCaustic`, `PaperLib.Dynamics.rationalCausticSet`: rotational
  $n/m$-rational caustic lifts for a planar support function $p$.
- `PaperLib.Dynamics.moserLeviError`: the Moser–Levi $1/m$-caustic Lagrangian error functional.
- `PaperLib.Dynamics.IsDiscSupportFun`: origin-interior Euclidean disc support functions
  $p(t) = R + a\cos t + b\sin t$ ($R > 0$, $a^2 + b^2 < R^2$).
- `PaperLib.Dynamics.TabachnikovCausticConjecture`: perturbative Tabachnikov $C^k$ caustic
  rigidity conjecture.

## Main results

- `PaperLib.Dynamics.nonempty_rationalCausticSet_one_iff`,
  `PaperLib.Dynamics.nonempty_rationalCausticSet_one_iff_addCircleHomeomorph`: Moser–Levi
  equivalence theorem for rotational $1/m$-rational caustics ($m \ge 2$).
- `PaperLib.Dynamics.hasConstantWidth_iff_innerSupportFun_add_pi`,
  `PaperLib.Dynamics.const_eq_pi_inv_mul_intervalIntegral_of_add_pi`,
  `PaperLib.Dynamics.exists_add_pi_eq_const_iff_even_fourierCoeffOn_eq_zero`,
  `PaperLib.Dynamics.nonempty_rationalCausticSet_half_iff_exists_add_pi_eq_const`,
  `PaperLib.Dynamics.nonempty_rationalCausticSet_half_iff_hasConstantWidth`,
  `PaperLib.Dynamics.nonempty_rationalCausticSet_half_iff_even_fourierCoeffOn_eq_zero`:
  Birkhoff's $1/2$-caustic characterization of constant-width planar convex bodies and vanishing
  nonzero even Fourier modes.
- `PaperLib.Dynamics.isPlanarSupportFun_of_isDiscSupportFun`,
  `PaperLib.Dynamics.planarSupportCurve_of_disc`,
  `PaperLib.Dynamics.planarSupportBody_eq_closedBall_of_disc`,
  `PaperLib.Dynamics.billiardChordLen_of_disc`,
  `PaperLib.Dynamics.moserLeviError_of_disc_id`,
  `PaperLib.Dynamics.nonempty_rationalCausticSet_of_isDiscSupportFun`: geometric reconstruction,
  chord length, and universal $1/m$-rational caustics of Euclidean discs.

## References

* S. Tabachnikov, *Geometry and Billiards* (2005), Student Mathematical Library 30, American
  Mathematical Society, Providence, RI, doi:10.1090/stml/030.
* E. Gutkin and A. Katok, *Caustics for inner and outer billiards* (1995), Communications in
  Mathematical Physics 173(1), pp. 101–133, doi:10.1007/bf02100183.
* V. Kaloshin and K. Zhang, *Density of convex billiards with rational caustics* (2018),
  Nonlinearity 31(11), pp. 5214–5234, doi:10.1088/1361-6544/aadc12.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Cambridge University Press, doi:10.1017/cbo9780511809187.

## Tags

billiard, rational caustic, Moser-Levi, constant width, Tabachnikov conjecture
-/

public section

open Set Real MeasureTheory
open scoped Pointwise RealInnerProductSpace Topology Interval

namespace PaperLib.Dynamics

open _root_.Dynamics

private lemma ne_int_mul_two_pi_of_mem_Ioo {x : ℝ} (hpos : 0 < x) (hlt : x < 2 * Real.pi)
    (k : ℤ) : x ≠ k * (2 * Real.pi) := by
  intro hk
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
    nlinarith [Real.two_pi_pos]
  · simp at hk; linarith
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hk_pos
    nlinarith [Real.two_pi_pos]

private lemma inner_euclideanFinTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-! ### Rotational $n/m$-rational caustics and Moser–Levi Lagrangian error -/

/-- A continuous strictly increasing lift $u \colon \mathbb{R} \to \mathbb{R}$ of an
orientation-preserving circle homeomorphism of period $2\pi$. -/
def IsCircleHomeoLift (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ StrictMono u ∧ ∀ t : ℝ, u (t + 2 * Real.pi) = u t + 2 * Real.pi

/-- Definitional unfolding of `PaperLib.Dynamics.IsCircleHomeoLift`. -/
theorem isCircleHomeoLift_def (u : ℝ → ℝ) :
    IsCircleHomeoLift u =
      (Continuous u ∧ StrictMono u ∧ ∀ t : ℝ, u (t + 2 * Real.pi) = u t + 2 * Real.pi) := (rfl)

/-- Logical characterization of `PaperLib.Dynamics.IsCircleHomeoLift`. -/
@[grind =]
theorem isCircleHomeoLift_iff {u : ℝ → ℝ} :
    IsCircleHomeoLift u ↔
      Continuous u ∧ StrictMono u ∧ ∀ t : ℝ, u (t + 2 * Real.pi) = u t + 2 * Real.pi := Iff.rfl

/-- Continuity of a circle homeomorphism lift `IsCircleHomeoLift`. -/
@[fun_prop]
theorem IsCircleHomeoLift.continuous {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) : Continuous u :=
  hu.1

/-- Strict monotonicity of a circle homeomorphism lift `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.strictMono {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) : StrictMono u :=
  hu.2.1

/-- Fundamental $2\pi$-equivariance of `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.map_add_two_pi {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) (t : ℝ) :
    u (t + 2 * Real.pi) = u t + 2 * Real.pi :=
  hu.2.2 t

/-- The identity map is an `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.id : IsCircleHomeoLift id :=
  ⟨continuous_id, strictMono_id, fun _ ↦ rfl⟩

/-- Composition of two `IsCircleHomeoLift` maps is an `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.comp {u v : ℝ → ℝ} (hu : IsCircleHomeoLift u)
    (hv : IsCircleHomeoLift v) : IsCircleHomeoLift (u ∘ v) :=
  ⟨hu.continuous.comp hv.continuous, hu.strictMono.comp hv.strictMono, fun t ↦ by
    simp only [Function.comp_apply, hv.map_add_two_pi, hu.map_add_two_pi]⟩

/-- Every natural iterate of an `IsCircleHomeoLift` is an `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.iterate {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) (j : ℕ) :
    IsCircleHomeoLift (u^[j]) := by
  induction j with
  | zero => exact IsCircleHomeoLift.id
  | succ j ih =>
    rw [Function.iterate_succ']
    exact hu.comp ih

/-- Integer-period shift identity for `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.map_add_int_mul_two_pi {u : ℝ → ℝ} (hu : IsCircleHomeoLift u)
    (t : ℝ) (k : ℤ) : u (t + k * (2 * Real.pi)) = u t + k * (2 * Real.pi) :=
  AddCircle.lift_add_int_mul hu.map_add_two_pi t k

/-- Subtraction-period shift identity for `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.map_sub_two_pi {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) (t : ℝ) :
    u (t - 2 * Real.pi) = u t - 2 * Real.pi := by
  simpa [sub_eq_add_neg] using hu.map_add_int_mul_two_pi t (-1)

/-- Every `IsCircleHomeoLift` is bijective on $\mathbb{R}$. -/
theorem IsCircleHomeoLift.bijective {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) :
    Function.Bijective u := by
  refine ⟨hu.strictMono.injective, fun y ↦ ?_⟩
  obtain ⟨k, hlo, hhi⟩ := exists_shift_two_pi (u 0) y
  have h0 : u (0 + k * (2 * Real.pi)) ≤ y := by rw [hu.map_add_int_mul_two_pi]; linarith
  have h1 : y ≤ u (0 + (k + 1 : ℤ) * (2 * Real.pi)) := by
    rw [hu.map_add_int_mul_two_pi]; push_cast; linarith
  have hab : (0 : ℝ) + k * (2 * Real.pi) ≤ 0 + (k + 1 : ℤ) * (2 * Real.pi) := by
    push_cast; linarith [Real.two_pi_pos]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hu.continuous.continuousOn ⟨h0, h1⟩
  exact ⟨x, hx⟩

/-- Bundled real-line homeomorphism `ℝ ≃ₜ ℝ` induced by `IsCircleHomeoLift`. -/
noncomputable def IsCircleHomeoLift.toHomeomorph {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) :
    ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective u hu.strictMono hu.bijective.2).toHomeomorph

/-- Applying `hu.toHomeomorph` evaluates `u`. -/
@[simp, grind =]
theorem IsCircleHomeoLift.coe_toHomeomorph {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) :
    (hu.toHomeomorph : ℝ → ℝ) = u := (rfl)

/-- Pointwise evaluation of `hu.toHomeomorph`. -/
@[grind =]
theorem IsCircleHomeoLift.toHomeomorph_apply {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) (t : ℝ) :
    hu.toHomeomorph t = u t := (rfl)

/-- The inverse of `hu.toHomeomorph` is again an `IsCircleHomeoLift`. -/
theorem IsCircleHomeoLift.symm {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) :
    IsCircleHomeoLift hu.toHomeomorph.symm := by
  refine ⟨hu.toHomeomorph.symm.continuous,
    (StrictMono.orderIsoOfSurjective u hu.strictMono hu.bijective.2).symm.strictMono, fun y ↦ ?_⟩
  apply hu.strictMono.injective
  have hl : u (hu.toHomeomorph.symm (y + 2 * Real.pi)) = y + 2 * Real.pi :=
    hu.toHomeomorph.apply_symm_apply (y + 2 * Real.pi)
  have hr : u (hu.toHomeomorph.symm y + 2 * Real.pi) = y + 2 * Real.pi := by
    rw [hu.map_add_two_pi, show u (hu.toHomeomorph.symm y) = hu.toHomeomorph
      (hu.toHomeomorph.symm y) from rfl, hu.toHomeomorph.apply_symm_apply]
  exact hl.trans hr.symm

private lemma periodic_coe_addCircle {u : ℝ → ℝ}
    (hper : ∀ t, u (t + 2 * Real.pi) = u t + 2 * Real.pi) :
    Function.Periodic (fun t : ℝ ↦ (u t : AddCircle (2 * Real.pi))) (2 * Real.pi) := fun t ↦ by
  dsimp only; rw [hper, AddCircle.coe_add_period]

/-- Bundled circle homeomorphism `AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi)` induced by
`IsCircleHomeoLift`. -/
noncomputable def IsCircleHomeoLift.toAddCircleHomeomorph {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) :
    AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) :=
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  AddCircle.homeomorphOfLift (T := 2 * Real.pi) (periodic_coe_addCircle hu.map_add_two_pi).lift
    hu.strictMono hu.continuous hu.map_add_two_pi
    fun t ↦ (periodic_coe_addCircle hu.map_add_two_pi).lift_coe t

/-- Evaluation of `hu.toAddCircleHomeomorph` on `(t : AddCircle (2 * Real.pi))`. -/
@[simp, grind =]
theorem IsCircleHomeoLift.toAddCircleHomeomorph_coe {u : ℝ → ℝ} (hu : IsCircleHomeoLift u)
    (t : ℝ) :
    hu.toAddCircleHomeomorph (t : AddCircle (2 * Real.pi)) = (u t : AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change AddCircle.homeomorphOfLift (T := 2 * Real.pi)
      (periodic_coe_addCircle hu.map_add_two_pi).lift hu.strictMono hu.continuous
      hu.map_add_two_pi (fun s ↦ (periodic_coe_addCircle hu.map_add_two_pi).lift_coe s)
      (t : AddCircle (2 * Real.pi)) = (u t : AddCircle (2 * Real.pi))
  rw [AddCircle.coe_homeomorphOfLift]
  exact (periodic_coe_addCircle hu.map_add_two_pi).lift_coe t

/-- Increment bounds on a `1/m`-step of `IsCircleHomeoLift` for $m \ge 2$. -/
theorem IsCircleHomeoLift.sub_mem_Ioo_of_two_le {u : ℝ → ℝ} (hu : IsCircleHomeoLift u) {m : ℕ}
    (hm : 2 ≤ m) (t : ℝ) :
    0 < u (t + 2 * Real.pi / m) - u t ∧ u (t + 2 * Real.pi / m) - u t < 2 * Real.pi := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hstep_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
  have hstep_lt : 2 * Real.pi / m < 2 * Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    nlinarith [Real.two_pi_pos]
  refine ⟨sub_pos.mpr (hu.strictMono (by linarith)), ?_⟩
  have hlt := hu.strictMono (show t + 2 * Real.pi / m < t + 2 * Real.pi by linarith)
  rw [hu.map_add_two_pi] at hlt; linarith

/-- Rotational $n/m$-rational caustic predicate for a boundary angle advance $\tau$. -/
def IsRationalCaustic (n m : ℕ) (p τ : ℝ → ℝ) : Prop :=
  2 ≤ m ∧ 0 < n ∧ n < m ∧ IsCircleHomeoLift τ ∧
    (∀ θ : ℝ, τ^[m] θ = θ + n * (2 * Real.pi)) ∧
    ∀ θ : ℝ, IsElasticBilliardStep p θ (τ θ) (τ (τ θ))

/-- Definitional unfolding of `PaperLib.Dynamics.IsRationalCaustic`. -/
theorem isRationalCaustic_def (n m : ℕ) (p τ : ℝ → ℝ) :
    IsRationalCaustic n m p τ =
      (2 ≤ m ∧ 0 < n ∧ n < m ∧ IsCircleHomeoLift τ ∧
        (∀ θ : ℝ, τ^[m] θ = θ + n * (2 * Real.pi)) ∧
        ∀ θ : ℝ, IsElasticBilliardStep p θ (τ θ) (τ (τ θ))) := (rfl)

/-- Logical characterization of `PaperLib.Dynamics.IsRationalCaustic`. -/
@[grind =]
theorem isRationalCaustic_iff {n m : ℕ} {p τ : ℝ → ℝ} :
    IsRationalCaustic n m p τ ↔
      2 ≤ m ∧ 0 < n ∧ n < m ∧ IsCircleHomeoLift τ ∧
        (∀ θ : ℝ, τ^[m] θ = θ + n * (2 * Real.pi)) ∧
        ∀ θ : ℝ, IsElasticBilliardStep p θ (τ θ) (τ (τ θ)) := Iff.rfl

/-- Lift component of `IsRationalCaustic`. -/
theorem IsRationalCaustic.isCircleHomeoLift {n m : ℕ} {p τ : ℝ → ℝ}
    (hτ : IsRationalCaustic n m p τ) : IsCircleHomeoLift τ :=
  (isRationalCaustic_iff.mp hτ).2.2.2.1

/-- Iterating the bundled homeomorphism of a rotational rational caustic produces a bi-infinite
elastic billiard orbit from any starting angle $\theta \in \mathbb{R}$. -/
theorem IsRationalCaustic.isElasticBilliardOrbit {n m : ℕ} {p τ : ℝ → ℝ}
    (hτ : IsRationalCaustic n m p τ) (θ : ℝ) :
    IsElasticBilliardOrbit p (fun k : ℤ ↦ (hτ.isCircleHomeoLift.toHomeomorph ^ k) θ) := by
  rw [isElasticBilliardOrbit_iff]
  intro k
  set H := hτ.isCircleHomeoLift.toHomeomorph
  have hstep : ∀ j : ℤ, (H ^ (j + 1)) θ = τ ((H ^ j) θ) := fun j ↦ by
    rw [show j + 1 = 1 + j by ring, zpow_add, zpow_one, Homeomorph.mul_apply,
      IsCircleHomeoLift.coe_toHomeomorph]
  have h1 : (H ^ k) θ = τ ((H ^ (k - 1)) θ) := by
    simpa [sub_add_cancel] using hstep (k - 1)
  have h2 : (H ^ (k + 1)) θ = τ (τ ((H ^ (k - 1)) θ)) := by
    rw [hstep k, h1]
  change IsElasticBilliardStep p ((H ^ (k - 1)) θ) ((H ^ k) θ) ((H ^ (k + 1)) θ)
  rw [h1, h2]
  exact (isRationalCaustic_iff.mp hτ).2.2.2.2.2 ((H ^ (k - 1)) θ)

/-- The set of rotational $n/m$-rational caustic lifts $\tau$ for a support function $p$. -/
def rationalCausticSet (n m : ℕ) (p : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {τ | IsRationalCaustic n m p τ}

/-- Definitional unfolding of `PaperLib.Dynamics.rationalCausticSet`. -/
theorem rationalCausticSet_def (n m : ℕ) (p : ℝ → ℝ) :
    rationalCausticSet n m p = {τ | IsRationalCaustic n m p τ} := (rfl)

/-- Membership in `PaperLib.Dynamics.rationalCausticSet`. -/
@[simp, grind =]
theorem mem_rationalCausticSet_iff {n m : ℕ} {p τ : ℝ → ℝ} :
    τ ∈ rationalCausticSet n m p ↔ IsRationalCaustic n m p τ := Iff.rfl

/-- The Moser–Levi $1/m$-caustic Lagrangian error functional:
$E_m(p, u)(t) = \partial_1 L_p(u(t), u(t + 2\pi/m)) + \partial_2 L_p(u(t - 2\pi/m), u(t))$. -/
noncomputable def moserLeviError (m : ℕ) (p u : ℝ → ℝ) (t : ℝ) : ℝ :=
  billiardChordPartial₁ p (u t) (u (t + 2 * Real.pi / m)) +
    billiardChordPartial₂ p (u (t - 2 * Real.pi / m)) (u t)

/-- Definitional unfolding of `PaperLib.Dynamics.moserLeviError`. -/
theorem moserLeviError_def (m : ℕ) (p u : ℝ → ℝ) :
    moserLeviError m p u = fun t ↦
      billiardChordPartial₁ p (u t) (u (t + 2 * Real.pi / m)) +
        billiardChordPartial₂ p (u (t - 2 * Real.pi / m)) (u t) := (rfl)

/-- Pointwise evaluation of `PaperLib.Dynamics.moserLeviError`. -/
@[grind =]
theorem moserLeviError_apply (m : ℕ) (p u : ℝ → ℝ) (t : ℝ) :
    moserLeviError m p u t =
      billiardChordPartial₁ p (u t) (u (t + 2 * Real.pi / m)) +
        billiardChordPartial₂ p (u (t - 2 * Real.pi / m)) (u t) := (rfl)

private lemma averagedConjugacy_spec {τ : ℝ → ℝ} (hτ : IsCircleHomeoLift τ) {m : ℕ}
    (hm : 2 ≤ m) (hτ_iter : ∀ θ : ℝ, τ^[m] θ = θ + 2 * Real.pi) :
    IsCircleHomeoLift
        (fun θ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (τ^[j] θ - 2 * Real.pi * j / m)) ∧
      ∀ θ : ℝ,
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (τ^[j] (τ θ) - 2 * Real.pi * j / m) =
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (τ^[j] θ - 2 * Real.pi * j / m) +
            2 * Real.pi / m := by
  set v : ℝ → ℝ := fun θ ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (τ^[j] θ - 2 * Real.pi * j / m)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hv_cont : Continuous v := by
    have hsum_c : ∀ k : ℕ, Continuous fun θ : ℝ ↦
        ∑ j ∈ Finset.range k, (τ^[j] θ - 2 * Real.pi * j / m) := by
      intro k; induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((hτ.iterate k).continuous.sub continuous_const)
    exact continuous_const.mul (hsum_c m)
  have hv_mono : StrictMono v := fun a b hab ↦
    mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩
      fun j _ ↦ sub_lt_sub_right ((hτ.iterate j).strictMono hab) _)
      (inv_pos.mpr hm_pos)
  have hv_per : ∀ θ : ℝ, v (θ + 2 * Real.pi) = v θ + 2 * Real.pi := fun θ ↦ by
    dsimp only [v]
    have hsum : ∑ j ∈ Finset.range m, (τ^[j] (θ + 2 * Real.pi) - 2 * Real.pi * j / m) =
        (∑ j ∈ Finset.range m, (τ^[j] θ - 2 * Real.pi * j / m)) + m * (2 * Real.pi) := by
      calc ∑ j ∈ Finset.range m, (τ^[j] (θ + 2 * Real.pi) - 2 * Real.pi * j / m)
          = ∑ j ∈ Finset.range m, ((τ^[j] θ - 2 * Real.pi * j / m) + 2 * Real.pi) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [(hτ.iterate j).map_add_two_pi]; ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum]; field_simp [hm_pos.ne']
  refine ⟨⟨hv_cont, hv_mono, hv_per⟩, fun θ ↦ ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
  have hm'_pos : ((m' + 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
  have h1 : ∑ j ∈ Finset.range (m' + 1),
        (τ^[j] (τ θ) - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ)) =
      (∑ j ∈ Finset.range m', (τ^[j + 1] θ - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ))) +
        (τ^[m' + 1] θ - 2 * Real.pi * (m' : ℝ) / (m' + 1 : ℕ)) := by
    rw [Finset.sum_range_succ, ← Function.iterate_succ_apply]
    congr 1
  have h2 : ∑ j ∈ Finset.range (m' + 1),
        (τ^[j] θ - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ)) =
      θ + (∑ j ∈ Finset.range m', (τ^[j + 1] θ - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ))) -
        (m' : ℝ) * (2 * Real.pi / (m' + 1 : ℕ)) := by
    rw [Finset.sum_range_succ']
    have hsub : ∑ j ∈ Finset.range m',
          (τ^[j + 1] θ - 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (m' + 1 : ℕ)) =
        (∑ j ∈ Finset.range m', (τ^[j + 1] θ - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ))) -
          (m' : ℝ) * (2 * Real.pi / (m' + 1 : ℕ)) := by
      calc ∑ j ∈ Finset.range m',
            (τ^[j + 1] θ - 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (m' + 1 : ℕ))
          = ∑ j ∈ Finset.range m', ((τ^[j + 1] θ - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ)) -
              2 * Real.pi / (m' + 1 : ℕ)) :=
            Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsub]; simp only [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    ring
  set S := ∑ j ∈ Finset.range m', (τ^[j + 1] θ - 2 * Real.pi * (j : ℝ) / (m' + 1 : ℕ))
  rw [h1, h2, hτ_iter θ]
  have hdiff : S + (θ + 2 * Real.pi - 2 * Real.pi * (m' : ℝ) / (m' + 1 : ℕ)) =
      (θ + S - (m' : ℝ) * (2 * Real.pi / (m' + 1 : ℕ))) + 2 * Real.pi := by ring
  rw [hdiff]; field_simp [hm'_pos]

/-- **Moser–Levi Equivalence Theorem (degree-$1$ lift form)**: for a strictly positive $C^2$ planar
support function $p$ and $m \ge 2$, $p$ admits a rotational $1/m$-rational caustic if and only if
there exists an `IsCircleHomeoLift u` satisfying `moserLeviError m p u t = 0` for all $t$. -/
theorem nonempty_rationalCausticSet_one_iff {p : ℝ → ℝ} (hp : ConvexBody.IsPlanarSupportFun p)
    {m : ℕ} (hm : 2 ≤ m) :
    (rationalCausticSet 1 m p).Nonempty ↔
      ∃ u : ℝ → ℝ, IsCircleHomeoLift u ∧ ∀ t : ℝ, moserLeviError m p u t = 0 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  constructor
  · -- Step 1: Forward direction via the averaged conjugacy $v = m⁻¹ \sum (\tau^j - 2\pi j/m)$.
    rintro ⟨τ, hτ_mem⟩
    rw [mem_rationalCausticSet_iff, isRationalCaustic_iff] at hτ_mem
    rcases hτ_mem with ⟨_, _, _, hτ, hτ_iter, hτ_step⟩
    have hτ_iter' : ∀ θ : ℝ, τ^[m] θ = θ + 2 * Real.pi := fun θ ↦ by
      simpa [Nat.cast_one, one_mul] using hτ_iter θ
    set v : ℝ → ℝ := fun θ ↦
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (τ^[j] θ - 2 * Real.pi * j / m)
    obtain ⟨hv_raw, hv_conj⟩ := averagedConjugacy_spec hτ hm hτ_iter'
    have hv : IsCircleHomeoLift v := hv_raw
    set u : ℝ → ℝ := ⇑hv.toHomeomorph.symm
    have hu : IsCircleHomeoLift u := hv.symm
    refine ⟨u, hu, fun t ↦ ?_⟩
    have hτu : ∀ s : ℝ, τ (u s) = u (s + 2 * Real.pi / m) := fun s ↦ by
      apply hv.strictMono.injective
      rw [show v (τ (u s)) = v (u s) + 2 * Real.pi / m from hv_conj (u s)]
      have huv : ∀ x : ℝ, v (u x) = x := hv.toHomeomorph.apply_symm_apply
      rw [huv, huv]
    set θ₀ : ℝ := u (t - 2 * Real.pi / m)
    have hu_cur : u t = τ θ₀ := by dsimp only [θ₀]; rw [hτu, sub_add_cancel]
    have hu_next : u (t + 2 * Real.pi / m) = τ (τ θ₀) := by rw [← hτu t, hu_cur]
    obtain ⟨hp1, hl1⟩ := hu.sub_mem_Ioo_of_two_le hm (t - 2 * Real.pi / m)
    rw [sub_add_cancel] at hp1 hl1
    obtain ⟨hp2, hl2⟩ := hu.sub_mem_Ioo_of_two_le hm t
    rw [moserLeviError_apply]
    change billiardChordPartial₁ p (u t) (u (t + 2 * Real.pi / m)) +
      billiardChordPartial₂ p θ₀ (u t) = 0
    rw [← isElasticBilliardStep_iff_partial_add_eq_zero hp
      (ne_int_mul_two_pi_of_mem_Ioo hp1 hl1) (ne_int_mul_two_pi_of_mem_Ioo hp2 hl2),
      hu_cur, hu_next]
    exact hτ_step θ₀
  · -- Step 2: Converse via $\tau(\theta) = u(u^{-1}(\theta) + 2\pi / m)$.
    rintro ⟨u, hu, herr⟩
    set v : ℝ → ℝ := ⇑hu.toHomeomorph.symm
    have hv : IsCircleHomeoLift v := hu.symm
    have huv : ∀ s : ℝ, u (v s) = s := hu.toHomeomorph.apply_symm_apply
    have hvu : ∀ s : ℝ, v (u s) = s := hu.toHomeomorph.symm_apply_apply
    set τ : ℝ → ℝ := fun θ ↦ u (v θ + 2 * Real.pi / m)
    have hτ : IsCircleHomeoLift τ :=
      ⟨hu.continuous.comp (hv.continuous.add continuous_const),
        fun a b hab ↦ hu.strictMono (by linarith [hv.strictMono hab]), fun θ ↦ by
          dsimp only [τ]
          rw [hv.map_add_two_pi, show v θ + 2 * Real.pi + 2 * Real.pi / m =
              (v θ + 2 * Real.pi / m) + 2 * Real.pi by ring, hu.map_add_two_pi]⟩
    have hτ_iter_gen : ∀ (j : ℕ) (θ : ℝ), τ^[j] θ = u (v θ + j * (2 * Real.pi / m)) := by
      intro j; induction j with
      | zero => intro θ; simp [huv]
      | succ j ih =>
        intro θ; rw [Function.iterate_succ_apply', ih θ]; dsimp only [τ]
        rw [hvu]; congr 1; push_cast; ring
    have hτ_m : ∀ θ : ℝ, τ^[m] θ = θ + (1 : ℕ) * (2 * Real.pi) := fun θ ↦ by
      rw [hτ_iter_gen m θ, show (m : ℝ) * (2 * Real.pi / m) = 2 * Real.pi by
        field_simp [hm_pos.ne'], hu.map_add_two_pi, huv, Nat.cast_one, one_mul]
    refine ⟨τ, ?_⟩
    rw [mem_rationalCausticSet_iff, isRationalCaustic_iff]
    refine ⟨hm, zero_lt_one, by omega, hτ, hτ_m, fun θ ↦ ?_⟩
    set t : ℝ := v θ + 2 * Real.pi / m
    have hθ_eq : θ = u (t - 2 * Real.pi / m) := by dsimp [t]; rw [add_sub_cancel_right, huv]
    have hτ1_eq : τ θ = u t := rfl
    have hτ2_eq : τ (τ θ) = u (t + 2 * Real.pi / m) := by
      have := hτ_iter_gen 2 θ
      rw [Function.iterate_succ_apply', Function.iterate_one] at this
      rw [this]; dsimp [t]; congr 1; ring
    obtain ⟨hp1, hl1⟩ := hu.sub_mem_Ioo_of_two_le hm (t - 2 * Real.pi / m)
    rw [sub_add_cancel] at hp1 hl1
    obtain ⟨hp2, hl2⟩ := hu.sub_mem_Ioo_of_two_le hm t
    have hPrev : ∀ k : ℤ, τ θ - θ ≠ k * (2 * Real.pi) := by
      rw [hτ1_eq, hθ_eq]; exact ne_int_mul_two_pi_of_mem_Ioo hp1 hl1
    have hNext : ∀ k : ℤ, τ (τ θ) - τ θ ≠ k * (2 * Real.pi) := by
      rw [hτ2_eq, hτ1_eq]; exact ne_int_mul_two_pi_of_mem_Ioo hp2 hl2
    rw [isElasticBilliardStep_iff_partial_add_eq_zero hp hPrev hNext, hτ2_eq, hτ1_eq, hθ_eq]
    exact herr t

/-- **Moser–Levi Equivalence Theorem (`AddCircle (2 * Real.pi)` homeomorphism form)**: for a
strictly positive $C^2$ planar support function $p$ and $m \ge 2$, $p$ admits a rotational
$1/m$-rational caustic if and only if there exists a circle homeomorphism
$h \colon \mathbb{R}/2\pi\mathbb{Z} \simeq_{\mathrm{top}} \mathbb{R}/2\pi\mathbb{Z}$ with a
continuous lift $u \colon \mathbb{R} \to \mathbb{R}$ satisfying `moserLeviError m p u t = 0`
everywhere. -/
theorem nonempty_rationalCausticSet_one_iff_addCircleHomeomorph {p : ℝ → ℝ}
    (hp : ConvexBody.IsPlanarSupportFun p) {m : ℕ} (hm : 2 ≤ m) :
    (rationalCausticSet 1 m p).Nonempty ↔
      ∃ h : AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi),
        ∃ u : ℝ → ℝ, Continuous u ∧
          (∀ t : ℝ, (u t : AddCircle (2 * Real.pi)) = h (t : AddCircle (2 * Real.pi))) ∧
          ∀ t : ℝ, moserLeviError m p u t = 0 := by
  rw [nonempty_rationalCausticSet_one_iff hp hm]
  constructor
  · rintro ⟨u, hu, herr⟩
    exact ⟨hu.toAddCircleHomeomorph, u, hu.continuous,
      fun t ↦ (hu.toAddCircleHomeomorph_coe t).symm, herr⟩
  · rintro ⟨h, u, hu_cont, hu_lift, herr⟩
    rcases AddCircle.strictMono_or_strictAnti_of_lift (T := 2 * Real.pi) hu_cont
      (fun t ↦ (hu_lift t).symm) with ⟨hsm, hper⟩ | ⟨hsa, hper⟩
    · exact ⟨u, ⟨hu_cont, hsm, hper⟩, herr⟩
    · refine ⟨fun t ↦ u (-t), ⟨hu_cont.comp continuous_neg,
        fun a b hab ↦ hsa (neg_lt_neg hab), fun t ↦ ?_⟩, fun t ↦ ?_⟩
      · have hstep := hper (-(t + 2 * Real.pi))
        rw [show -(t + 2 * Real.pi) + 2 * Real.pi = -t by ring] at hstep; linarith
      · rw [moserLeviError_apply, show -(t + 2 * Real.pi / m) = -t - 2 * Real.pi / m by ring,
          show -(t - 2 * Real.pi / m) = -t + 2 * Real.pi / m by ring,
          ← billiardChordPartial₂_eq_swap,
          billiardChordPartial₂_eq_swap p (u (-t + 2 * Real.pi / m)), add_comm]
        exact herr (-t)

/-! ### Constant-width $1/2$-caustic characterization and Fourier odd-mode characterization -/

/-- Planar unit-circle characterization of constant width: a planar convex body
$K \subseteq \mathbb{R}^2$ has constant width $\omega$ if and only if
$H_K(e(t)) + H_K(e(t + \pi)) = \omega$ for all $t \in \mathbb{R}$. -/
theorem hasConstantWidth_iff_innerSupportFun_add_pi
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (ω : ℝ) :
    K.HasConstantWidth ω ↔
      ∀ t : ℝ, K.innerSupportFun (ConvexBody.planarUnitVec t) +
        K.innerSupportFun (ConvexBody.planarUnitVec (t + Real.pi)) = ω := by
  let iso := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  have he_pi : ∀ t : ℝ, ConvexBody.planarUnitVec (t + Real.pi) = -ConvexBody.planarUnitVec t :=
    fun t ↦ by ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  have hwidth_eq : ∀ t : ℝ,
      K.innerSupportFun (ConvexBody.planarUnitVec t) +
        K.innerSupportFun (ConvexBody.planarUnitVec (t + Real.pi)) =
      K.width (iso (ConvexBody.planarUnitVec t)) := fun t ↦ by
    rw [he_pi, K.innerSupportFun_eq_supportFun_toDual, K.innerSupportFun_eq_supportFun_toDual,
      map_neg, ConvexBody.width_def]
  rw [ConvexBody.hasConstantWidth_iff]
  refine ⟨fun hcw t ↦ ?_, fun hall f hf ↦ ?_⟩
  · rw [hwidth_eq]; apply hcw; rw [LinearIsometryEquiv.norm_map, ConvexBody.norm_planarUnitVec]
  · obtain ⟨t, ht⟩ := exists_planarUnitVec_of_norm_eq_one
      (show ‖iso.symm f‖ = 1 by rw [LinearIsometryEquiv.norm_map, hf])
    rw [show f = iso (ConvexBody.planarUnitVec t) by rw [ht, iso.apply_symm_apply], ← hwidth_eq]
    exact hall t

/-- Average formula for a continuous function satisfying $p(t) + p(t + \pi) = \omega$:
$\omega = \pi^{-1} \int_0^{2\pi} p(t)\,dt$ and $\hat{p}(0) = \omega / 2$. -/
theorem const_eq_pi_inv_mul_intervalIntegral_of_add_pi {p : ℝ → ℝ} (hp_cont : Continuous p)
    {ω : ℝ} (hω : ∀ t : ℝ, p t + p (t + Real.pi) = ω) :
    ω = Real.pi⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), p t ∧
      fourierCoeffOn Real.two_pi_pos (fun t ↦ (p t : ℂ)) 0 = (ω / 2 : ℂ) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable p volume a b := fun a b ↦
    hp_cont.intervalIntegrable a b
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hint 0 Real.pi)
    (hint Real.pi (2 * Real.pi))).symm
  have hshift : ∫ t in Real.pi..(2 * Real.pi), p t = ∫ t in (0 : ℝ)..Real.pi, p (t + Real.pi) := by
    have := (intervalIntegral.integral_comp_add_right (fun t ↦ p t) Real.pi
      (a := 0) (b := Real.pi)).symm
    rwa [zero_add, ← two_mul] at this
  have hsum_int : ∫ t in (0 : ℝ)..(2 * Real.pi), p t = Real.pi * ω := by
    have hint_sh : IntervalIntegrable (fun t ↦ p (t + Real.pi)) volume 0 Real.pi :=
      (hp_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 Real.pi
    have hadd := intervalIntegral.integral_add (hint 0 Real.pi) hint_sh
    rw [hsplit, hshift, ← hadd]
    simp_rw [hω]; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  refine ⟨by rw [hsum_int, inv_mul_cancel_left₀ Real.pi_ne_zero], ?_⟩
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero, one_div]
  rw [intervalIntegral.integral_ofReal, hsum_int, Complex.real_smul]
  push_cast
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_c]

private lemma fourierCoeffOn_shift_pi {p : ℝ → ℝ} (hp_per : Function.Periodic p (2 * Real.pi))
    (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun t ↦ (p (t + Real.pi) : ℂ)) n =
      Complex.exp (n * Real.pi * Complex.I) *
        fourierCoeffOn Real.two_pi_pos (fun t ↦ (p t : ℂ)) n := by
  set fc : ℝ → ℂ := fun t ↦ (p t : ℂ)
  set gc : ℝ → ℂ := fun t ↦ (p (t + Real.pi) : ℂ)
  have hfc_per : Function.Periodic fc (2 * Real.pi) := fun t ↦ by simp [fc, hp_per t]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, Complex.real_smul]
  set ψ : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (2 * Real.pi)) * fc x
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := fun x ↦ by
    dsimp only [ψ]; rw [AddCircle.coe_add_period, hfc_per x]
  have hper_int : ∫ x in Real.pi..(Real.pi + 2 * Real.pi), ψ x =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ψ x := by
    simpa only [zero_add] using hψ_per.intervalIntegral_add_eq Real.pi 0
  have hcomp := intervalIntegral.integral_comp_add_right ψ Real.pi (a := 0) (b := 2 * Real.pi)
  rw [zero_add, show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring, hper_int] at hcomp
  have hpoint : ∀ x : ℝ,
      (fourier (-n) (x : AddCircle (2 * Real.pi)) : ℂ) • gc x =
        Complex.exp (n * Real.pi * Complex.I) * ψ (x + Real.pi) := fun x ↦ by
    dsimp only [ψ, gc, fc]; rw [smul_eq_mul, fourier_coe_apply, fourier_coe_apply]; push_cast
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (-n) * x / (2 * Real.pi)) =
        Complex.exp (n * Real.pi * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (-n) * (x + Real.pi) / (2 * Real.pi)) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hpi_ne]; ring
    rw [hexp, mul_assoc]
  have hcast : ∀ f : ℝ → ℂ,
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (fourier (-n) (x : AddCircle (2 * Real.pi - 0)) : ℂ) • f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (fourier (-n) (x : AddCircle (2 * Real.pi)) : ℂ) * f x := fun f ↦
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [smul_eq_mul, fourier_coe_apply, fourier_coe_apply, sub_zero]
  have hI_eq :
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        (fourier (-n) (x : AddCircle (2 * Real.pi - 0)) : ℂ) • gc x) =
      Complex.exp (n * Real.pi * Complex.I) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (fourier (-n) (x : AddCircle (2 * Real.pi - 0)) : ℂ) • fc x := by
    rw [hcast gc, hcast fc]
    calc (∫ x in (0 : ℝ)..(2 * Real.pi),
          (fourier (-n) (x : AddCircle (2 * Real.pi)) : ℂ) * gc x)
        = ∫ x in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (n * Real.pi * Complex.I) * ψ (x + Real.pi) :=
          intervalIntegral.integral_congr fun x _ ↦ by
            have hp := hpoint x; rwa [smul_eq_mul] at hp
      _ = Complex.exp (n * Real.pi * Complex.I) *
            ∫ x in (0 : ℝ)..(2 * Real.pi), ψ (x + Real.pi) :=
          intervalIntegral.integral_const_mul _ _
      _ = Complex.exp (n * Real.pi * Complex.I) * ∫ x in (0 : ℝ)..(2 * Real.pi), ψ x := by
          rw [hcomp]
  rw [hI_eq]; ring

/-- Fourier characterization of constant antipodal sum: for a continuous $2\pi$-periodic function
$p \colon \mathbb{R} \to \mathbb{R}$, $p(t) + p(t + \pi)$ is constant if and only if every nonzero
even Fourier coefficient $\hat{p}(2k)$ ($k \ne 0$) vanishes on $[0, 2\pi]$. -/
theorem exists_add_pi_eq_const_iff_even_fourierCoeffOn_eq_zero {p : ℝ → ℝ}
    (hp_cont : Continuous p) (hp_per : Function.Periodic p (2 * Real.pi)) :
    (∃ ω : ℝ, ∀ t : ℝ, p t + p (t + Real.pi) = ω) ↔
      ∀ k : ℤ, k ≠ 0 → fourierCoeffOn Real.two_pi_pos (fun t ↦ (p t : ℂ)) (2 * k) = 0 := by
  set fc : ℝ → ℂ := fun t ↦ (p t : ℂ)
  set gc : ℝ → ℂ := fun t ↦ (p (t + Real.pi) : ℂ)
  have hfc_cont : Continuous fc := Complex.continuous_ofReal.comp hp_cont
  have hgc_cont : Continuous gc := hfc_cont.comp (continuous_id.add continuous_const)
  have hfourier_sum : ∀ n : ℤ,
      fourierCoeffOn Real.two_pi_pos (fun t ↦ fc t + gc t) n =
        (1 + Complex.exp (n * Real.pi * Complex.I)) * fourierCoeffOn Real.two_pi_pos fc n :=
    fun n ↦ by
      rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos
        (hfc_cont.intervalIntegrable _ _) (hgc_cont.intervalIntegrable _ _),
        fourierCoeffOn_shift_pi hp_per n]; ring
  have hexp_even : ∀ k : ℤ, Complex.exp ((2 * k : ℤ) * Real.pi * Complex.I) = 1 := fun k ↦ by
    push_cast; rw [show 2 * (k : ℂ) * Real.pi * Complex.I = k * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hexp_odd : ∀ k : ℤ, Complex.exp ((2 * k + 1 : ℤ) * Real.pi * Complex.I) = -1 := fun k ↦ by
    push_cast
    rw [show (2 * (k : ℂ) + 1) * Real.pi * Complex.I =
        k * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  constructor
  · -- Step 1: Constant antipodal sum forces $(1 + (-1)^{2k}) \hat{p}(2k) = 0$ for $k \ne 0$.
    rintro ⟨ω, hω⟩ k hk
    have hsum_const : (fun t ↦ fc t + gc t) = fun _ ↦ (ω : ℂ) := funext fun t ↦ by
      dsimp only [fc, gc]; exact_mod_cast hω t
    have hc_coeff : fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ (ω : ℂ)) (2 * k) = 0 := by
      have h := TauCeti.fourierCoeffOn_const_add_mul_fourier Real.two_pi_pos (ω : ℂ) 0 0 (2 * k)
      have h2k : (2 * k : ℤ) ≠ 0 := mul_ne_zero (by decide) hk
      simpa [h2k] using h
    have h2 := hfourier_sum (2 * k)
    rw [hsum_const, hc_coeff, hexp_even k] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)
  · -- Step 2: Vanishing nonzero even modes matches Fourier coefficients with the constant $c_0$.
    intro heven
    set c₀ : ℂ := fourierCoeffOn Real.two_pi_pos (fun t ↦ fc t + gc t) 0
    have hall_coeff : ∀ n : ℤ,
        fourierCoeffOn Real.two_pi_pos (fun t ↦ fc t + gc t) n =
          fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ c₀) n := fun n ↦ by
      have hconst := TauCeti.fourierCoeffOn_const_add_mul_fourier Real.two_pi_pos c₀ 0 0 n
      simp only [zero_mul, add_zero, Pi.single_apply] at hconst
      rw [hconst]
      split_ifs with hn0
      · simp [hn0, c₀]
      · rw [add_zero, hfourier_sum n]
        rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [heven k (fun hk0 ↦ hn0 (by simp [hk0])), mul_zero]
        · rw [hexp_odd k]; ring
    have heq_Icc := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos
      (hfc_cont.add hgc_cont).continuousOn continuousOn_const hall_coeff
    have h0 : fc 0 + gc 0 = c₀ := heq_Icc ⟨le_rfl, Real.two_pi_pos.le⟩
    refine ⟨p 0 + p Real.pi, fun t ↦ ?_⟩
    obtain ⟨k, hs⟩ := exists_shift_two_pi 0 t; rw [zero_add] at hs
    have hper_sum : Function.Periodic (fun x ↦ p x + p (x + Real.pi)) (2 * Real.pi) := fun x ↦ by
      dsimp only; rw [hp_per x, show x + 2 * Real.pi + Real.pi = (x + Real.pi) + 2 * Real.pi by
        ring, hp_per (x + Real.pi)]
    rw [periodic_shift_eq hper_sum k t]
    have hs_eq : fc (t - k * (2 * Real.pi)) + gc (t - k * (2 * Real.pi)) = fc 0 + gc 0 :=
      (heq_Icc hs).trans h0.symm
    dsimp only [fc, gc] at hs_eq; rw [zero_add] at hs_eq
    exact Complex.ofReal_inj.mp (by push_cast; exact hs_eq)

private lemma hasDerivAt_add_pi {p : ℝ → ℝ} (hc2 : ContDiff ℝ 2 p) (s : ℝ) :
    HasDerivAt (fun x ↦ p x + p (x + Real.pi)) (deriv p s + deriv p (s + Real.pi)) s := by
  have hp1 : HasDerivAt p (deriv p s) s := (hc2.differentiable (by norm_num) s).hasDerivAt
  have hp2 : HasDerivAt (fun x ↦ p (x + Real.pi)) (deriv p (s + Real.pi)) s :=
    (((hc2.differentiable (by norm_num) (s + Real.pi)).hasDerivAt).comp s
      ((hasDerivAt_id s).add_const Real.pi)).congr_deriv (mul_one _)
  exact hp1.add hp2

/-- **Birkhoff $1/2$-Rational Caustic Equivalence (antipodal sum form)**: for a strictly positive
$C^2$ planar support function $p$, `(rationalCausticSet 1 2 p).Nonempty` holds if and only if
$p(t) + p(t + \pi)$ is constant. -/
theorem nonempty_rationalCausticSet_half_iff_exists_add_pi_eq_const {p : ℝ → ℝ}
    (hp : ConvexBody.IsPlanarSupportFun p) :
    (rationalCausticSet 1 2 p).Nonempty ↔ ∃ ω : ℝ, ∀ t : ℝ, p t + p (t + Real.pi) = ω := by
  have hm2 : 2 ≤ (2 : ℕ) := le_rfl
  rw [nonempty_rationalCausticSet_one_iff hp hm2]
  have hpi_simp : (2 * Real.pi / (2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  have hp_def := hp; rw [ConvexBody.isPlanarSupportFun_def] at hp_def
  rcases hp_def with ⟨_, hper, hc2, hcurv⟩
  constructor
  · -- Step 1: A half-period Moser–Levi conjugacy forces $u(t + \pi) = u(t) + \pi$ and constant sum.
    rintro ⟨u, hu, herr⟩
    have hcurve_shift : ∀ t : ℝ,
        ConvexBody.planarSupportCurve p (u (t - Real.pi)) =
          ConvexBody.planarSupportCurve p (u (t + Real.pi)) := fun t ↦ by
      have hsu : u (t - Real.pi) = u (t + Real.pi) - 2 * Real.pi := by
        simpa [show t + Real.pi - 2 * Real.pi = t - Real.pi by ring] using
          hu.map_sub_two_pi (t + Real.pi)
      rw [hsu]
      exact (periodic_planarSupportCurve hper (u (t + Real.pi) - 2 * Real.pi)).symm.trans
        (by rw [sub_add_cancel])
    have hp2_eq : ∀ t : ℝ,
        billiardChordPartial₂ p (u (t - Real.pi)) (u t) =
          billiardChordPartial₁ p (u t) (u (t + Real.pi)) := fun t ↦ by
      rw [billiardChordPartial₂_eq_swap, billiardChordPartial₁_def, billiardChordPartial₁_def]
      congr 1; ext s; rw [billiardChordLen_def, billiardChordLen_def, hcurve_shift]
    have hp1_zero : ∀ t : ℝ, billiardChordPartial₁ p (u t) (u (t + Real.pi)) = 0 := fun t ↦ by
      have ht := herr t; rw [moserLeviError_apply, hpi_simp, hp2_eq] at ht; linarith
    have hne_u : ∀ t : ℝ,
        ConvexBody.planarSupportCurve p (u t) ≠
          ConvexBody.planarSupportCurve p (u (t + Real.pi)) := fun t heq ↦ by
      obtain ⟨k, hk⟩ := (planarSupportCurve_eq_iff_exists_int hp).mp heq.symm
      obtain ⟨hlo, hhi⟩ := hu.sub_mem_Ioo_of_two_le hm2 t
      rw [hpi_simp] at hlo hhi
      exact ne_int_mul_two_pi_of_mem_Ioo hlo hhi k hk
    have htan_zero : ∀ t : ℝ,
        inner ℝ (ConvexBody.planarSupportCurve p (u t) -
            ConvexBody.planarSupportCurve p (u (t + Real.pi)))
          (ConvexBody.planarTangentVec (u t)) = 0 := fun t ↦ by
      have h1 := hp1_zero t; rw [billiardChordPartial₁_eq_inner hc2 (hne_u t)] at h1
      have hL : billiardChordLen p (u t) (u (t + Real.pi)) ≠ 0 := by
        rw [billiardChordLen_def]
        exact (norm_sub_pos_iff.mpr (hne_u t)).ne'
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hL)).resolve_left
        (hcurv (u t)).ne'
    have htan_zero_pi : ∀ t : ℝ,
        inner ℝ (ConvexBody.planarSupportCurve p (u (t + Real.pi)) -
            ConvexBody.planarSupportCurve p (u t))
          (ConvexBody.planarTangentVec (u (t + Real.pi))) = 0 := fun t ↦ by
      have h1 := htan_zero (t + Real.pi)
      rwa [show t + Real.pi + Real.pi = t + 2 * Real.pi by ring, hu.map_add_two_pi,
        periodic_planarSupportCurve hper] at h1
    have hu_pi : ∀ t : ℝ, u (t + Real.pi) = u t + Real.pi := fun t ↦ by
      set v := ConvexBody.planarSupportCurve p (u t) -
        ConvexBody.planarSupportCurve p (u (t + Real.pi))
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr (hne_u t)
      have hv1 : v = inner ℝ v (ConvexBody.planarUnitVec (u t)) •
          ConvexBody.planarUnitVec (u t) := by
        have hd := decomp_planarFrame v (u t); rwa [htan_zero t, zero_smul, add_zero] at hd
      have hv2 : inner ℝ v (ConvexBody.planarTangentVec (u (t + Real.pi))) = 0 := by
        have hneg : ConvexBody.planarSupportCurve p (u (t + Real.pi)) -
            ConvexBody.planarSupportCurve p (u t) = -v := (neg_sub _ _).symm
        have := htan_zero_pi t; rwa [hneg, inner_neg_left, neg_eq_zero] at this
      rw [hv1, real_inner_smul_left, inner_planarUnitVec_planarTangentVec_diff] at hv2
      have hc_ne : inner ℝ v (ConvexBody.planarUnitVec (u t)) ≠ 0 := fun hc0 ↦
        hv_ne (by rwa [hc0, zero_smul] at hv1)
      have hsin0' : Real.sin (u (t + Real.pi) - u t) = 0 := by
        rw [show u (t + Real.pi) - u t = -(u t - u (t + Real.pi)) by ring, Real.sin_neg,
          (mul_eq_zero.mp hv2).resolve_left hc_ne, neg_zero]
      obtain ⟨hlo, hhi⟩ := hu.sub_mem_Ioo_of_two_le hm2 t; rw [hpi_simp] at hlo hhi
      by_contra hne_pi
      rcases lt_or_gt_of_ne hne_pi with hlt | hgt
      · linarith [Real.sin_pos_of_pos_of_lt_pi hlo (by linarith)]
      · have hpos_sin := Real.sin_pos_of_pos_of_lt_pi
          (show 0 < 2 * Real.pi - (u (t + Real.pi) - u t) by linarith) (by linarith)
        rw [Real.sin_two_pi_sub] at hpos_sin; linarith
    have hderiv_sum : ∀ θ : ℝ, deriv p θ + deriv p (θ + Real.pi) = 0 := fun θ ↦ by
      obtain ⟨t, rfl⟩ := hu.bijective.2 θ
      have ht := htan_zero t
      rw [hu_pi t, inner_sub_planarSupportCurve_planarTangentVec,
        show u t - (u t + Real.pi) = -Real.pi by ring, Real.cos_neg, Real.cos_pi, Real.sin_neg,
        Real.sin_pi] at ht; linarith
    refine ⟨p 0 + p Real.pi, fun θ ↦ ?_⟩
    have hd_zero : ∀ s : ℝ, HasDerivAt (fun x ↦ p x + p (x + Real.pi)) 0 s := fun s ↦
      (hasDerivAt_add_pi hc2 s).congr_deriv (hderiv_sum s)
    simpa [zero_add] using is_const_of_deriv_eq_zero (fun s ↦ (hd_zero s).differentiableAt)
      (fun s ↦ (hd_zero s).deriv) θ 0
  · -- Step 2: Constant antipodal sum implies the identity lift $u = \mathrm{id}$ works.
    rintro ⟨ω, hω⟩
    refine ⟨id, IsCircleHomeoLift.id, fun t ↦ ?_⟩
    have hderiv_sum : ∀ s : ℝ, deriv p s + deriv p (s + Real.pi) = 0 := fun s ↦ by
      have hsum_d := (hasDerivAt_add_pi hc2 s).deriv
      rw [funext hω, deriv_const] at hsum_d; exact hsum_d.symm
    have htan_zero : ∀ s : ℝ,
        inner ℝ (ConvexBody.planarSupportCurve p s -
            ConvexBody.planarSupportCurve p (s + Real.pi))
          (ConvexBody.planarTangentVec s) = 0 := fun s ↦ by
      rw [inner_sub_planarSupportCurve_planarTangentVec,
        show s - (s + Real.pi) = -Real.pi by ring, Real.cos_neg, Real.cos_pi, Real.sin_neg,
        Real.sin_pi]; linarith [hderiv_sum s]
    have hne_pi : ∀ s : ℝ,
        ConvexBody.planarSupportCurve p s ≠ ConvexBody.planarSupportCurve p (s + Real.pi) :=
      fun s heq ↦ by
        obtain ⟨k, hk⟩ := (planarSupportCurve_eq_iff_exists_int hp).mp heq.symm
        exact ne_int_mul_two_pi_of_mem_Ioo Real.pi_pos (by linarith [Real.pi_pos]) k
          (by linarith)
    have hne_sub_pi : ∀ s : ℝ,
        ConvexBody.planarSupportCurve p (s - Real.pi) ≠ ConvexBody.planarSupportCurve p s :=
      fun s heq ↦ hne_pi (s - Real.pi) (by rwa [sub_add_cancel])
    rw [moserLeviError_apply, hpi_simp]; dsimp only [id_eq]
    rw [billiardChordPartial₁_eq_inner hc2 (hne_pi t),
      billiardChordPartial₂_eq_inner hc2 (hne_sub_pi t), htan_zero t]
    have hcurve_eq : ConvexBody.planarSupportCurve p (t - Real.pi) =
        ConvexBody.planarSupportCurve p (t + Real.pi) := by
      have := periodic_planarSupportCurve hper (t - Real.pi)
      rw [show t - Real.pi + 2 * Real.pi = t + Real.pi by ring] at this; exact this.symm
    rw [hcurve_eq, htan_zero t]; simp

/-- **Birkhoff $1/2$-Rational Caustic Equivalence (constant-width form)**: for a strictly positive
$C^2$ planar support function $p$, `(rationalCausticSet 1 2 p).Nonempty` holds if and only if
`ConvexBody.planarSupportBody p hp` has constant width. -/
theorem nonempty_rationalCausticSet_half_iff_hasConstantWidth {p : ℝ → ℝ}
    (hp : ConvexBody.IsPlanarSupportFun p) :
    (rationalCausticSet 1 2 p).Nonempty ↔
      ∃ ω : ℝ, (ConvexBody.planarSupportBody p hp).HasConstantWidth ω := by
  rw [nonempty_rationalCausticSet_half_iff_exists_add_pi_eq_const hp]
  refine exists_congr fun ω ↦ ?_
  rw [hasConstantWidth_iff_innerSupportFun_add_pi]
  simp_rw [ConvexBody.innerSupportFun_planarSupportBody]

/-- **Birkhoff $1/2$-Rational Caustic Equivalence (Fourier even-mode form)**: for a strictly
positive $C^2$ planar support function $p$, `(rationalCausticSet 1 2 p).Nonempty` holds if and only
if every nonzero even Fourier coefficient of $p$ on $[0, 2\pi]$ vanishes. -/
theorem nonempty_rationalCausticSet_half_iff_even_fourierCoeffOn_eq_zero {p : ℝ → ℝ}
    (hp : ConvexBody.IsPlanarSupportFun p) :
    (rationalCausticSet 1 2 p).Nonempty ↔
      ∀ k : ℤ, k ≠ 0 → fourierCoeffOn Real.two_pi_pos (fun t ↦ (p t : ℂ)) (2 * k) = 0 := by
  have hp' := hp; rw [ConvexBody.isPlanarSupportFun_def] at hp'
  rw [nonempty_rationalCausticSet_half_iff_exists_add_pi_eq_const hp,
    exists_add_pi_eq_const_iff_even_fourierCoeffOn_eq_zero hp'.2.2.1.continuous hp'.2.1]

/-! ### Euclidean discs, shifted-disc caustics, and Tabachnikov's Conjecture -/

/-- Support function of an origin-interior Euclidean disc of radius $R > 0$ centered at
$(a, b) \in \mathbb{R}^2$ with $a^2 + b^2 < R^2$: $p(t) = R + a \cos t + b \sin t$. -/
def IsDiscSupportFun (p : ℝ → ℝ) : Prop :=
  ∃ R a b : ℝ, 0 < R ∧ a ^ 2 + b ^ 2 < R ^ 2 ∧
    ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t

/-- Definitional unfolding of `PaperLib.Dynamics.IsDiscSupportFun`. -/
theorem isDiscSupportFun_def (p : ℝ → ℝ) :
    IsDiscSupportFun p =
      (∃ R a b : ℝ, 0 < R ∧ a ^ 2 + b ^ 2 < R ^ 2 ∧
        ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t) := (rfl)

/-- Logical characterization of `PaperLib.Dynamics.IsDiscSupportFun`. -/
@[grind =]
theorem isDiscSupportFun_iff {p : ℝ → ℝ} :
    IsDiscSupportFun p ↔
      ∃ R a b : ℝ, 0 < R ∧ a ^ 2 + b ^ 2 < R ^ 2 ∧
        ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t := Iff.rfl

private lemma deriv_disc_formula (R a b : ℝ) :
    deriv (fun t ↦ R + a * Real.cos t + b * Real.sin t) =
      fun t ↦ -a * Real.sin t + b * Real.cos t := by
  ext t
  have hd : HasDerivAt (fun s ↦ R + a * Real.cos s + b * Real.sin s)
      (0 + a * -Real.sin t + b * Real.cos t) t :=
    ((hasDerivAt_const t R).add ((Real.hasDerivAt_cos t).const_mul a)).add
      ((Real.hasDerivAt_sin t).const_mul b)
  rw [hd.deriv]; ring

private lemma deriv2_disc_formula (R a b : ℝ) :
    deriv (deriv (fun t ↦ R + a * Real.cos t + b * Real.sin t)) =
      fun t ↦ -a * Real.cos t - b * Real.sin t := by
  rw [deriv_disc_formula]; ext t
  have hd : HasDerivAt (fun s ↦ -a * Real.sin s + b * Real.cos s)
      (-a * Real.cos t + b * -Real.sin t) t :=
    ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
  rw [hd.deriv]; ring

/-- Every `IsDiscSupportFun` satisfies `ConvexBody.IsPlanarSupportFun`. -/
theorem isPlanarSupportFun_of_isDiscSupportFun {p : ℝ → ℝ} (hp : IsDiscSupportFun p) :
    ConvexBody.IsPlanarSupportFun p := by
  rcases hp with ⟨R, a, b, hR, hab, hp_eq⟩
  rw [funext hp_eq, ConvexBody.isPlanarSupportFun_def]
  refine ⟨fun t ↦ ?_, fun t ↦ by simp [Real.cos_add_two_pi, Real.sin_add_two_pi],
    (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).add
      (contDiff_const.mul Real.contDiff_sin), fun t ↦ ?_⟩
  · have hcs : (a * Real.cos t + b * Real.sin t) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      have hlag : (a ^ 2 + b ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) -
          (a * Real.cos t + b * Real.sin t) ^ 2 = (a * Real.sin t - b * Real.cos t) ^ 2 := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one] at hlag
      nlinarith [sq_nonneg (a * Real.sin t - b * Real.cos t)]
    nlinarith [abs_lt_of_sq_lt_sq' (lt_of_le_of_lt hcs hab) hR.le]
  · rw [deriv2_disc_formula]; linarith

/-- Support curve of an Euclidean disc $p(t) = R + a \cos t + b \sin t$:
$x_p(t) = (a, b) + R \, e(t)$. -/
theorem planarSupportCurve_of_disc {p : ℝ → ℝ} {R a b : ℝ}
    (hp : ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t) (t : ℝ) :
    ConvexBody.planarSupportCurve p t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] + R • ConvexBody.planarUnitVec t := by
  rw [funext hp, ConvexBody.planarSupportCurve_def, deriv_disc_formula]
  have hcs := Real.cos_sq_add_sin_sq t
  ext i; fin_cases i
  · change (R + a * Real.cos t + b * Real.sin t) * ConvexBody.planarUnitVec t 0 +
        (-a * Real.sin t + b * Real.cos t) * ConvexBody.planarTangentVec t 0 =
      a + R * ConvexBody.planarUnitVec t 0
    simp only [ConvexBody.planarUnitVec_zero_coord, ConvexBody.planarTangentVec_zero_coord]
    calc _ = a * (Real.cos t ^ 2 + Real.sin t ^ 2) + R * Real.cos t := by ring
      _ = _ := by rw [hcs, mul_one]
  · change (R + a * Real.cos t + b * Real.sin t) * ConvexBody.planarUnitVec t 1 +
        (-a * Real.sin t + b * Real.cos t) * ConvexBody.planarTangentVec t 1 =
      b + R * ConvexBody.planarUnitVec t 1
    simp only [ConvexBody.planarUnitVec_one_coord, ConvexBody.planarTangentVec_one_coord]
    calc _ = b * (Real.cos t ^ 2 + Real.sin t ^ 2) + R * Real.sin t := by ring
      _ = _ := by rw [hcs, mul_one]

/-- The reconstructed body `ConvexBody.planarSupportBody` of a disc support function
$p(t) = R + a \cos t + b \sin t$ equals the closed Euclidean ball of radius $R$ centered at
$(a, b)$. -/
theorem planarSupportBody_eq_closedBall_of_disc {p : ℝ → ℝ} {R a b : ℝ} (hR : 0 < R)
    (hab : a ^ 2 + b ^ 2 < R ^ 2)
    (hp_eq : ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t) :
    ConvexBody.planarSupportBody p (isPlanarSupportFun_of_isDiscSupportFun
        (isDiscSupportFun_iff.mpr ⟨R, a, b, hR, hab, hp_eq⟩)) =
      ConvexBody.closedBall ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]) _ hR.le := by
  set hp := isPlanarSupportFun_of_isDiscSupportFun
    (isDiscSupportFun_iff.mpr ⟨R, a, b, hR, hab, hp_eq⟩)
  set c : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]
  have hc0 : c 0 = a := rfl
  have hc1 : c 1 = b := rfl
  rw [ConvexBody.eq_iff_supportFun_eq]
  ext f
  let iso := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
  set v : EuclideanSpace ℝ (Fin 2) := iso.symm f
  have hf_eq : f = iso v := (iso.apply_symm_apply f).symm
  by_cases hv0 : v = 0
  · rw [hf_eq, hv0]; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    obtain ⟨θ, hθ⟩ := exists_planarUnitVec_of_norm_eq_one hunit
    have hv_eq : v = ‖v‖ • ConvexBody.planarUnitVec θ := by
      rw [hθ, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    rw [hf_eq, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ConvexBody.supportFun_closedBall, LinearIsometryEquiv.norm_map,
      InnerProductSpace.toDual_apply_apply, hv_eq, ConvexBody.innerSupportFun_smul_of_nonneg _ _
        hvn.le, ConvexBody.innerSupportFun_planarSupportBody, real_inner_smul_left,
      inner_euclideanFinTwo, ConvexBody.planarUnitVec_zero_coord,
      ConvexBody.planarUnitVec_one_coord, hc0, hc1, hp_eq θ, norm_smul,
      Real.norm_of_nonneg hvn.le, ConvexBody.norm_planarUnitVec, mul_one]
    ring

/-- Chord length of a disc support function $p(t) = R + a \cos t + b \sin t$:
$L_p(t_1, t_2) = R \sqrt{2(1 - \cos(t_1 - t_2))}$. -/
theorem billiardChordLen_of_disc {p : ℝ → ℝ} {R a b : ℝ} (hR : 0 ≤ R)
    (hp : ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t) (t₁ t₂ : ℝ) :
    billiardChordLen p t₁ t₂ = R * Real.sqrt (2 * (1 - Real.cos (t₁ - t₂))) := by
  have hsub : ConvexBody.planarSupportCurve p t₁ - ConvexBody.planarSupportCurve p t₂ =
      R • (ConvexBody.planarUnitVec t₁ - ConvexBody.planarUnitVec t₂) := by
    rw [planarSupportCurve_of_disc hp t₁, planarSupportCurve_of_disc hp t₂,
      add_sub_add_left_eq_sub, smul_sub]
  have hnorm_unit : ‖ConvexBody.planarUnitVec t₁ - ConvexBody.planarUnitVec t₂‖ ^ 2 =
      2 * (1 - Real.cos (t₁ - t₂)) := by
    rw [norm_sub_sq_real, ConvexBody.norm_planarUnitVec, ConvexBody.norm_planarUnitVec,
      ConvexBody.inner_planarUnitVec_planarUnitVec]; ring
  rw [billiardChordLen_def, hsub, norm_smul, Real.norm_of_nonneg hR, ← hnorm_unit,
    Real.sqrt_sq (norm_nonneg _)]

private lemma cos_two_pi_div_lt_one {m : ℕ} (hm : 2 ≤ m) : Real.cos (2 * Real.pi / m) < 1 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hstep_pos : 0 < 2 * Real.pi / m := div_pos Real.two_pi_pos hm_pos
  have hstep_lt : 2 * Real.pi / m < 2 * Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    nlinarith [Real.two_pi_pos]
  by_contra hge; push Not at hge
  have hcos_eq : Real.cos (2 * Real.pi / m) = 1 := le_antisymm (Real.cos_le_one _) hge
  have hsin_sq := Real.cos_sq_add_sin_sq (2 * Real.pi / m); rw [hcos_eq] at hsin_sq
  have hsin_zero : Real.sin (2 * Real.pi / m) = 0 := by nlinarith
  by_cases hpi : 2 * Real.pi / m ≤ Real.pi
  · rcases hpi.lt_or_eq with hlt_pi | heq_pi
    · linarith [Real.sin_pos_of_pos_of_lt_pi hstep_pos hlt_pi]
    · rw [heq_pi, Real.cos_pi] at hcos_eq; norm_num at hcos_eq
  · push Not at hpi
    have hpos_sin := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < 2 * Real.pi - 2 * Real.pi / m by linarith) (by linarith)
    rw [Real.sin_two_pi_sub] at hpos_sin; linarith

/-- For any disc support function $p(t) = R + a \cos t + b \sin t$ with $R \ge 0$ and $m \ge 2$,
the identity circle lift $u = \mathrm{id}$ has identically vanishing Moser–Levi error
`moserLeviError m p id t = 0`. -/
theorem moserLeviError_of_disc_id {p : ℝ → ℝ} {R a b : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : 2 ≤ m)
    (hp : ∀ t : ℝ, p t = R + a * Real.cos t + b * Real.sin t) (t : ℝ) :
    moserLeviError m p id t = 0 := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hzero : ∀ s₁ s₂ : ℝ, billiardChordLen p s₁ s₂ = 0 := fun s₁ s₂ ↦ by
      rw [billiardChordLen_of_disc le_rfl hp]; simp
    simp [moserLeviError_apply, billiardChordPartial₁_def, billiardChordPartial₂_def, hzero]
  · -- Step 1: Verify positive chord lengths and equal forward/backward chord lengths.
    have hc2 : ContDiff ℝ 2 p := by
      rw [funext hp]
      exact (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).add
        (contDiff_const.mul Real.contDiff_sin)
    have hcos_lt : Real.cos (2 * Real.pi / m) < 1 := cos_two_pi_div_lt_one hm
    have hpos_rad : 0 < R * Real.sqrt (2 * (1 - Real.cos (2 * Real.pi / m))) :=
      mul_pos hR_pos (Real.sqrt_pos.mpr (by linarith))
    have hne1 : ConvexBody.planarSupportCurve p t ≠
        ConvexBody.planarSupportCurve p (t + 2 * Real.pi / m) := fun heq ↦ by
      have hL : billiardChordLen p t (t + 2 * Real.pi / m) = 0 := by
        rw [billiardChordLen_def, heq, sub_self, norm_zero]
      rw [billiardChordLen_of_disc hR_pos.le hp,
        show t - (t + 2 * Real.pi / m) = -(2 * Real.pi / m) by ring, Real.cos_neg] at hL; linarith
    have hne2 : ConvexBody.planarSupportCurve p (t - 2 * Real.pi / m) ≠
        ConvexBody.planarSupportCurve p t := fun heq ↦ by
      have hL : billiardChordLen p (t - 2 * Real.pi / m) t = 0 := by
        rw [billiardChordLen_def, heq, sub_self, norm_zero]
      rw [billiardChordLen_of_disc hR_pos.le hp,
        show t - 2 * Real.pi / m - t = -(2 * Real.pi / m) by ring, Real.cos_neg] at hL; linarith
    have hL_eq : billiardChordLen p (t - 2 * Real.pi / m) t =
        billiardChordLen p t (t + 2 * Real.pi / m) := by
      rw [billiardChordLen_of_disc hR_pos.le hp, billiardChordLen_of_disc hR_pos.le hp,
        show t - 2 * Real.pi / m - t = -(2 * Real.pi / m) by ring,
        show t - (t + 2 * Real.pi / m) = -(2 * Real.pi / m) by ring]
    -- Step 2: Tangential projections of adjacent disc chords cancel by $\sin(\pm 2\pi/m)$.
    have hsum_inner :
        inner ℝ (ConvexBody.planarSupportCurve p t -
            ConvexBody.planarSupportCurve p (t + 2 * Real.pi / m))
          (ConvexBody.planarTangentVec t) +
        inner ℝ (ConvexBody.planarSupportCurve p t -
            ConvexBody.planarSupportCurve p (t - 2 * Real.pi / m))
          (ConvexBody.planarTangentVec t) = 0 := by
      rw [planarSupportCurve_of_disc hp t, planarSupportCurve_of_disc hp (t + 2 * Real.pi / m),
        planarSupportCurve_of_disc hp (t - 2 * Real.pi / m), add_sub_add_left_eq_sub,
        add_sub_add_left_eq_sub, ← smul_sub, ← smul_sub, real_inner_smul_left,
        real_inner_smul_left, inner_sub_left, inner_sub_left,
        ConvexBody.inner_planarUnitVec_planarTangentVec, inner_planarUnitVec_planarTangentVec_diff,
        inner_planarUnitVec_planarTangentVec_diff, show t + 2 * Real.pi / m - t = 2 * Real.pi / m
          by ring, show t - 2 * Real.pi / m - t = -(2 * Real.pi / m) by ring, Real.sin_neg]
      ring
    rw [moserLeviError_apply]; dsimp only [id_eq]
    rw [billiardChordPartial₁_eq_inner hc2 hne1, billiardChordPartial₂_eq_inner hc2 hne2, hL_eq,
      ← add_div, ← mul_add, hsum_inner, mul_zero, zero_div]

/-- Every shifted or scaled Euclidean disc (`IsDiscSupportFun p`) admits a rotational
$1/m$-rational caustic for every integer $m \ge 2$. -/
theorem nonempty_rationalCausticSet_of_isDiscSupportFun {p : ℝ → ℝ} (hp : IsDiscSupportFun p)
    {m : ℕ} (hm : 2 ≤ m) : (rationalCausticSet 1 m p).Nonempty := by
  rw [nonempty_rationalCausticSet_one_iff (isPlanarSupportFun_of_isDiscSupportFun hp) hm]
  rcases hp with ⟨R, a, b, hR, _, hp_eq⟩
  exact ⟨id, IsCircleHomeoLift.id, fun t ↦ moserLeviError_of_disc_id hR.le hm hp_eq t⟩

/-- **Perturbative Tabachnikov $C^k$ Caustic Rigidity Conjecture**: for $k \ge 2$, any strictly
positive $C^k$ planar support function $p$ sufficiently $C^k$-close to the unit circle
$p_0 \equiv 1$ that simultaneously possesses rotational $1/2$- and $1/3$-rational caustics is the
support function of a Euclidean disc (`IsDiscSupportFun p`).

References:
- S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library, Vol. 30, American
  Mathematical Society, Providence, RI, 2005. -/
def TabachnikovCausticConjecture (k : ℕ) : Prop :=
  2 ≤ k → ∃ δ > 0, ∀ p : ℝ → ℝ, ConvexBody.IsPlanarSupportFun p → ContDiff ℝ k p →
    (∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j (fun s ↦ p s - 1) t| < δ) →
    (rationalCausticSet 1 2 p).Nonempty → (rationalCausticSet 1 3 p).Nonempty → IsDiscSupportFun p

/-- Definitional unfolding of `PaperLib.Dynamics.TabachnikovCausticConjecture`. -/
theorem tabachnikovCausticConjecture_def (k : ℕ) :
    TabachnikovCausticConjecture k =
      (2 ≤ k → ∃ δ > 0, ∀ p : ℝ → ℝ, ConvexBody.IsPlanarSupportFun p → ContDiff ℝ k p →
        (∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j (fun s ↦ p s - 1) t| < δ) →
        (rationalCausticSet 1 2 p).Nonempty → (rationalCausticSet 1 3 p).Nonempty →
        IsDiscSupportFun p) := (rfl)

/-- Logical characterization of `PaperLib.Dynamics.TabachnikovCausticConjecture`. -/
@[grind =]
theorem tabachnikovCausticConjecture_iff {k : ℕ} :
    TabachnikovCausticConjecture k ↔
      (2 ≤ k → ∃ δ > 0, ∀ p : ℝ → ℝ, ConvexBody.IsPlanarSupportFun p → ContDiff ℝ k p →
        (∀ j ≤ k, ∀ t : ℝ, |iteratedDeriv j (fun s ↦ p s - 1) t| < δ) →
        (rationalCausticSet 1 2 p).Nonempty → (rationalCausticSet 1 3 p).Nonempty →
        IsDiscSupportFun p) := Iff.rfl

end PaperLib.Dynamics
