/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-cost Hopf–Lax semigroup and intermediate Kantorovich potentials

For `p > 1` on a pseudometric space `(X, d)`, this module develops the `p`-power Lagrangian
`L_p(s) = s ^ p / p`, the ground transport cost `c_p(x, y) = d(x, y) ^ p / p`, Young/Legendre
duality, the sharp power-convexity scaling inequality, the symmetric metric `c_p`-transform,
the `EReal`-valued and real-valued metric Hopf–Lax semigroups `Q_a`, intermediate-time Kantorovich
potentials `φ^a`, and interpolation of Kantorovich potentials along Wasserstein geodesics.

## Main declarations

* `TauCeti.powerLagrange`, `TauCeti.powerCost` — power Lagrangian and transport cost, with
  Young/Legendre duality (`mul_le_powerLagrange_add`, `mul_eq_powerLagrange_add_iff_rpow`,
  `mul_eq_powerLagrange_add_iff`, `isGreatest_powerLagrange`) and sharp scaling
  (`add_rpow_div_le_of_pos`, `add_rpow_div_eq_iff_of_pos`, `add_rpow_le_div_add_div`,
  `add_rpow_eq_div_add_div_iff`).
* `TauCeti.powerCTransform` — symmetric infimal `c_p`-transform specializing `cTransform`.
* `TauCeti.metricHopfLax` — `EReal`-valued metric Hopf–Lax operator `Q_a`, with
  `metricHopfLax_add_le`, `metricHopfLax_add_eq`, `metricHopfLax_add_eq_of_isGeodesicSpace`, and
  `metricHopfLax_one_neg_eq_powerCTransform`.
* `TauCeti.metricHopfLaxReal` — real-valued Hopf–Lax operator with explicit `BddBelow` witness
  `bddBelow_metricHopfLaxReal_of_lipschitzWith`, `coe_metricHopfLaxReal`, and
  `lipschitzWith_metricHopfLaxReal`.
* `TauCeti.intermediatePotential` — intermediate-time Kantorovich potentials `φ^a`, with
  `intermediatePotential_eval_geodesic`, `mem_contactSet_rescaled_intermediatePotential`, and
  `intermediatePotential_reverse_eq_neg`.
* `TauCeti.IsKantorovichPotential`, `TauCeti.reversePath` — Kantorovich potential pairs with
  finite-distance guard, path reversal, and intermediate-time interpolation
  (`isKantorovichPotential_intermediatePotential`, `isKantorovichPotential_reverse`,
  `intermediatePotential_reverse_ae_eq_neg`, `intermediatePotential_reverse_eqOn_support`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal unitInterval

namespace TauCeti

/-! ### Power Lagrangian, Legendre conjugate, and convexity scaling -/

section PowerLagrange

/-- The power Lagrangian `L_p(s) = s ^ p / p` for exponent `p : ℝ`. -/
def powerLagrange (p s : ℝ) : ℝ := s ^ p / p

theorem powerLagrange_def (p s : ℝ) : powerLagrange p s = s ^ p / p := (rfl)

theorem powerLagrange_nonneg {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) : 0 ≤ powerLagrange p s :=
  div_nonneg (Real.rpow_nonneg hs p) hp

@[simp] theorem powerLagrange_zero {p : ℝ} (hp : p ≠ 0) : powerLagrange p 0 = 0 := by
  simp [powerLagrange_def, Real.zero_rpow hp]

@[simp] theorem powerLagrange_two (s : ℝ) : powerLagrange 2 s = s ^ 2 / 2 := by
  simp [powerLagrange_def]

/-- For `0 < p`, `powerLagrange p` is strictly increasing on `[0, ∞)`. -/
theorem powerLagrange_strictMonoOn {p : ℝ} (hp : 0 < p) : StrictMonoOn (powerLagrange p) (Ici 0) :=
  fun _ hx _ _ hxy ↦ div_lt_div_of_pos_right (Real.rpow_lt_rpow hx hxy hp) hp

theorem powerLagrange_monotoneOn {p : ℝ} (hp : 0 < p) : MonotoneOn (powerLagrange p) (Ici 0) :=
  (powerLagrange_strictMonoOn hp).monotoneOn

/-- The metric `p`-power transport cost `c_p(x, y) = dist x y ^ p / p`. -/
def powerCost {X : Type*} [PseudoMetricSpace X] (p : ℝ) (z : X × X) : ℝ := dist z.1 z.2 ^ p / p

section PowerCostAPI
variable {X : Type*} [PseudoMetricSpace X]

theorem powerCost_def (p : ℝ) (z : X × X) : powerCost p z = dist z.1 z.2 ^ p / p := (rfl)

theorem powerCost_symm (p : ℝ) (x y : X) : powerCost p (y, x) = powerCost p (x, y) := by
  simp [powerCost_def, dist_comm]

theorem powerCost_nonneg {p : ℝ} (hp : 0 ≤ p) (z : X × X) : 0 ≤ powerCost p z :=
  powerLagrange_nonneg hp dist_nonneg

@[simp] theorem powerCost_self {p : ℝ} (hp : p ≠ 0) (x : X) : powerCost p (x, x) = 0 := by
  simp [powerCost_def, Real.zero_rpow hp]

/-- `powerCost p` is jointly continuous for `0 ≤ p`. -/
theorem continuous_powerCost {p : ℝ} (hp : 0 ≤ p) : Continuous (powerCost (X := X) p) := by
  unfold powerCost; exact (continuous_dist.rpow_const fun _ ↦ Or.inr hp).div_const p

theorem continuous_powerCost_right {p : ℝ} (hp : 0 ≤ p) (x : X) :
    Continuous fun y ↦ powerCost p (x, y) :=
  (continuous_powerCost hp).comp (continuous_const.prodMk continuous_id)

theorem measurable_powerCost [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {p : ℝ} (hp : 0 ≤ p) : Measurable (powerCost (X := X) p) :=
  (continuous_powerCost hp).measurable

end PowerCostAPI

/-- **Young's inequality for `powerLagrange`.** For Hölder conjugates `p, q` and `s, t ≥ 0`,
`s * t ≤ powerLagrange p s + powerLagrange q t`. -/
theorem mul_le_powerLagrange_add {p q s t : ℝ} (hpq : p.HolderConjugate q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : s * t ≤ powerLagrange p s + powerLagrange q t :=
  Real.young_inequality_of_nonneg hs ht hpq

/-- Equality holds in Young's inequality for `powerLagrange` iff `s ^ p = t ^ q`. -/
theorem mul_eq_powerLagrange_add_iff_rpow {p q s t : ℝ} (hpq : p.HolderConjugate q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : s * t = powerLagrange p s + powerLagrange q t ↔ s ^ p = t ^ q :=
  Real.young_inequality_eq_iff_of_nonneg hs ht hpq

/-- Equality holds in Young's inequality for `powerLagrange` iff `s ^ (p - 1) = t`. -/
theorem mul_eq_powerLagrange_add_iff {p q s t : ℝ} (hpq : p.HolderConjugate q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s * t = powerLagrange p s + powerLagrange q t ↔ s ^ (p - 1) = t := by
  rw [mul_eq_powerLagrange_add_iff_rpow hpq hs ht]
  have hpq_mul : (p - 1) * q = p := by
    have h1 := hpq.inv_add_inv_eq_one
    field_simp [hpq.ne_zero, hpq.symm.ne_zero] at h1 ⊢; linarith
  exact ⟨fun h ↦ (Real.rpow_left_inj (Real.rpow_nonneg hs _) ht hpq.symm.pos.ne').1
      (by rw [← Real.rpow_mul hs, hpq_mul, h]),
    fun h ↦ by rw [← h, ← Real.rpow_mul hs, hpq_mul]⟩

/-- **Legendre duality for `powerLagrange`.** `powerLagrange p s` is the maximum of
`s * t - powerLagrange q t` over `t ≥ 0`, attained at `t = s ^ (p - 1)`. -/
theorem isGreatest_powerLagrange {p q s : ℝ} (hpq : p.HolderConjugate q) (hs : 0 ≤ s) :
    IsGreatest {r | ∃ t ≥ 0, r = s * t - powerLagrange q t} (powerLagrange p s) := by
  refine ⟨⟨s ^ (p - 1), Real.rpow_nonneg hs _, ?_⟩, ?_⟩
  · linarith [(mul_eq_powerLagrange_add_iff hpq hs (Real.rpow_nonneg hs _)).2 rfl]
  · rintro r ⟨t, ht, rfl⟩; linarith [mul_le_powerLagrange_add hpq hs ht]

private theorem rpow_eq_mul_rpow_sub_one {p t : ℝ} (ht : 0 < t) : t ^ p = t * t ^ (p - 1) := by
  rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']

private theorem mul_div_rpow_eq_div_rpow_sub_one {p c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    c * (u / c) ^ p = u ^ p / c ^ (p - 1) := by
  rw [Real.div_rpow hu hc.le, Real.rpow_sub hc, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hc p).ne', hc.ne']

/-- **Power-convex scaling inequality.** For `1 < p`, `a, b > 0`, and `u, v ≥ 0`,
`(u + v) ^ p / (a + b) ^ (p - 1) ≤ u ^ p / a ^ (p - 1) + v ^ p / b ^ (p - 1)`. -/
theorem add_rpow_div_le_of_pos {p a b u v : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p / (a + b) ^ (p - 1) ≤ u ^ p / a ^ (p - 1) + v ^ p / b ^ (p - 1) := by
  have hab : 0 < a + b := add_pos ha hb
  have hsum : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
  have hcomb : (a / (a + b)) * (u / a) + (b / (a + b)) * (v / b) = (u + v) / (a + b) := by
    field_simp [ha.ne', hb.ne', hab.ne']
  have hconv := (convexOn_rpow hp.le).2 (div_nonneg hu ha.le) (div_nonneg hv hb.le)
    (div_nonneg ha.le hab.le) (div_nonneg hb.le hab.le) hsum
  simp only [smul_eq_mul] at hconv; rw [hcomb] at hconv
  calc (u + v) ^ p / (a + b) ^ (p - 1)
      = (a + b) * ((u + v) / (a + b)) ^ p :=
        (mul_div_rpow_eq_div_rpow_sub_one hab (add_nonneg hu hv)).symm
    _ ≤ (a + b) * (a / (a + b) * (u / a) ^ p + b / (a + b) * (v / b) ^ p) :=
        mul_le_mul_of_nonneg_left hconv hab.le
    _ = u ^ p / a ^ (p - 1) + v ^ p / b ^ (p - 1) := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hab.ne', ← mul_assoc, mul_div_cancel₀ _ hab.ne',
          mul_div_rpow_eq_div_rpow_sub_one ha hu, mul_div_rpow_eq_div_rpow_sub_one hb hv]

/-- **Equality case in the power-convex scaling inequality.** Equality holds iff `b * u = a * v`. -/
theorem add_rpow_div_eq_iff_of_pos {p a b u v : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p / (a + b) ^ (p - 1) = u ^ p / a ^ (p - 1) + v ^ p / b ^ (p - 1) ↔
      b * u = a * v := by
  have hab : 0 < a + b := add_pos ha hb
  have hsum : a / (a + b) + b / (a + b) = 1 := by field_simp [hab.ne']
  have hcomb : (a / (a + b)) * (u / a) + (b / (a + b)) * (v / b) = (u + v) / (a + b) := by
    field_simp [ha.ne', hb.ne', hab.ne']
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · have hdiv_ne : u / a ≠ v / b := fun h ↦ hne (by linarith [(div_eq_div_iff ha.ne' hb.ne').1 h])
    have hlt := (strictConvexOn_rpow hp).2 (div_nonneg hu ha.le) (div_nonneg hv hb.le)
      hdiv_ne (div_pos ha hab) (div_pos hb hab) hsum
    simp only [smul_eq_mul] at hlt; rw [hcomb] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hab
    rw [mul_div_rpow_eq_div_rpow_sub_one hab (add_nonneg hu hv), mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hab.ne', ← mul_assoc, mul_div_cancel₀ _ hab.ne',
      mul_div_rpow_eq_div_rpow_sub_one ha hu, mul_div_rpow_eq_div_rpow_sub_one hb hv] at hmul
    linarith
  · have hdiv : u / a = v / b := (div_eq_div_iff ha.ne' hb.ne').2 (by linarith)
    have hratio : (u + v) / (a + b) = u / a := by rw [← hcomb, ← hdiv, ← add_mul, hsum, one_mul]
    rw [← mul_div_rpow_eq_div_rpow_sub_one hab (add_nonneg hu hv),
      ← mul_div_rpow_eq_div_rpow_sub_one ha hu, ← mul_div_rpow_eq_div_rpow_sub_one hb hv,
      hratio, ← hdiv]
    ring

/-- **Scaling inequality on `(0, 1)`.** For `1 < p`, `a ∈ (0, 1)`, and `u, v ≥ 0`,
`(u + v) ^ p ≤ u ^ p / a ^ (p - 1) + v ^ p / (1 - a) ^ (p - 1)`. -/
theorem add_rpow_le_div_add_div {p a u v : ℝ} (hp : 1 < p) (ha0 : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ u ^ p / a ^ (p - 1) + v ^ p / (1 - a) ^ (p - 1) := by
  simpa [add_sub_cancel] using add_rpow_div_le_of_pos hp ha0 (sub_pos.2 ha1) hu hv

/-- **Equality characterization on `(0, 1)`.** Equality holds iff `(1 - a) * u = a * v`. -/
theorem add_rpow_eq_div_add_div_iff {p a u v : ℝ} (hp : 1 < p) (ha0 : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p = u ^ p / a ^ (p - 1) + v ^ p / (1 - a) ^ (p - 1) ↔ (1 - a) * u = a * v := by
  simpa [add_sub_cancel] using add_rpow_div_eq_iff_of_pos hp ha0 (sub_pos.2 ha1) hu hv

/-- Scaled triangle inequality for `dist ^ p / (p * t ^ (p - 1))`. -/
theorem powerCost_le_div_add_div {X : Type*} [PseudoMetricSpace X] {p a b : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (x y z : X) :
    dist x y ^ p / (p * (a + b) ^ (p - 1)) ≤
      dist x z ^ p / (p * a ^ (p - 1)) + dist z y ^ p / (p * b ^ (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 := (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow dist_nonneg (dist_triangle x z y) hp0.le)
    (Real.rpow_nonneg (add_pos ha hb).le _)).trans
    (add_rpow_div_le_of_pos hp ha hb dist_nonneg dist_nonneg)
  simpa only [div_div, mul_comm p, add_div] using div_le_div_of_nonneg_right h1 hp0.le

/-- Splitting inequality for `powerCost p` at an intermediate time `a ∈ (0, 1)`. -/
theorem powerCost_le_add_of_mem_Ioo {X : Type*} [PseudoMetricSpace X] {p a : ℝ} (hp : 1 < p)
    (ha0 : 0 < a) (ha1 : a < 1) (x y z : X) :
    powerCost p (x, y) ≤
      dist x z ^ p / (p * a ^ (p - 1)) + dist z y ^ p / (p * (1 - a) ^ (p - 1)) := by
  simpa [powerCost_def, add_sub_cancel] using powerCost_le_div_add_div hp ha0 (sub_pos.2 ha1) x y z

end PowerLagrange

/-! ### Metric `p`-power `c`-transform and Hopf–Lax semigroup -/

section PowerCTransformAndHopfLax

variable {X : Type*} [PseudoMetricSpace X]

/-- The metric `p`-power infimal `c`-transform: `powerCTransform p φ y = ⨅ x, (c_p(x, y) - φ x)`. -/
def powerCTransform (p : ℝ) (φ : X → EReal) (y : X) : EReal :=
  TauCeti.cTransform (powerCost p) φ y

theorem powerCTransform_def (p : ℝ) (φ : X → EReal) (y : X) :
    powerCTransform p φ y = TauCeti.cTransform (powerCost p) φ y := (rfl)

theorem powerCTransform_apply (p : ℝ) (φ : X → EReal) (y : X) :
    powerCTransform p φ y = ⨅ x, ((powerCost p (x, y) : ℝ) : EReal) - φ x :=
  TauCeti.cTransform_apply (powerCost p) φ y

/-- Because `powerCost p` is symmetric, `cTransformSymm (powerCost p)` equals `powerCTransform`. -/
theorem cTransformSymm_powerCost (p : ℝ) (ψ : X → EReal) :
    TauCeti.cTransformSymm (powerCost p) ψ = powerCTransform p ψ := by
  ext x; rw [TauCeti.cTransformSymm_apply, powerCTransform_apply]
  exact iInf_congr fun y ↦ by rw [powerCost_symm]

theorem powerCTransform_le (p : ℝ) (φ : X → EReal) (x y : X) :
    powerCTransform p φ y ≤ (powerCost p (x, y) : EReal) - φ x :=
  TauCeti.cTransform_le (powerCost p) φ x y

theorem add_powerCTransform_le (p : ℝ) (φ : X → EReal) (x y : X) :
    φ x + powerCTransform p φ y ≤ (powerCost p (x, y) : EReal) :=
  TauCeti.add_cTransform_le (powerCost p) φ x y

theorem le_powerCTransform_iff {p : ℝ} {φ ψ : X → EReal} :
    ψ ≤ powerCTransform p φ ↔ ∀ x y, φ x + ψ y ≤ (powerCost p (x, y) : EReal) :=
  TauCeti.le_cTransform_iff

theorem powerCTransform_antitone (p : ℝ) : Antitone (powerCTransform (X := X) p) :=
  TauCeti.cTransform_antitone (powerCost p)

theorem le_powerCTransform_powerCTransform (p : ℝ) (φ : X → EReal) :
    φ ≤ powerCTransform p (powerCTransform p φ) := by
  rw [← cTransformSymm_powerCost]; exact TauCeti.le_cTransformSymm_cTransform (powerCost p) φ

@[simp] theorem powerCTransform_powerCTransform_powerCTransform (p : ℝ) (φ : X → EReal) :
    powerCTransform p (powerCTransform p (powerCTransform p φ)) = powerCTransform p φ := by
  have h := TauCeti.cTransform_cTransformSymm_cTransform (powerCost p) φ
  rwa [cTransformSymm_powerCost] at h

/-- A potential is `powerCost p`-concave iff it is fixed by the double `powerCTransform`. -/
theorem isCConcave_powerCost_iff {p : ℝ} {φ : X → EReal} :
    IsCConcave (powerCost p) φ ↔ powerCTransform p (powerCTransform p φ) = φ := by
  rw [TauCeti.isCConcave_iff, cTransformSymm_powerCost]; rfl

theorem upperSemicontinuous_powerCTransform {p : ℝ} (hp : 0 ≤ p) (φ : X → EReal) :
    UpperSemicontinuous (powerCTransform p φ) :=
  TauCeti.upperSemicontinuous_cTransform_of_continuous (continuous_powerCost_right hp) φ

theorem measurable_powerCTransform [MeasurableSpace X] [OpensMeasurableSpace X]
    {p : ℝ} (hp : 0 ≤ p) (φ : X → EReal) : Measurable (powerCTransform p φ) :=
  (upperSemicontinuous_powerCTransform hp φ).measurable

/-- Extended-real metric Hopf–Lax operator `Q_a` for `L_p`:
`⨅ y, (φ y + dist x y ^ p / (p * a ^ (p - 1)))` for `a > 0`, and `φ x` for `a ≤ 0`. -/
def metricHopfLax (p a : ℝ) (φ : X → EReal) (x : X) : EReal :=
  if a ≤ 0 then φ x else ⨅ y : X, φ y + ((dist x y ^ p / (p * a ^ (p - 1)) : ℝ) : EReal)

theorem metricHopfLax_def (p a : ℝ) (φ : X → EReal) (x : X) :
    metricHopfLax p a φ x =
      if a ≤ 0 then φ x else ⨅ y : X, φ y + ((dist x y ^ p / (p * a ^ (p - 1)) : ℝ) : EReal) :=
  (rfl)

theorem metricHopfLax_of_nonpos {p a : ℝ} (ha : a ≤ 0) (φ : X → EReal) (x : X) :
    metricHopfLax p a φ x = φ x := by simp [metricHopfLax_def, ha]

@[simp] theorem metricHopfLax_zero (p : ℝ) (φ : X → EReal) (x : X) :
    metricHopfLax p 0 φ x = φ x := metricHopfLax_of_nonpos le_rfl φ x

theorem metricHopfLax_of_pos {p a : ℝ} (ha : 0 < a) (φ : X → EReal) (x : X) :
    metricHopfLax p a φ x = ⨅ y : X, φ y + ((dist x y ^ p / (p * a ^ (p - 1)) : ℝ) : EReal) := by
  simp [metricHopfLax_def, ha.not_ge]

theorem metricHopfLax_le {p a : ℝ} (ha : 0 < a) (φ : X → EReal) (x y : X) :
    metricHopfLax p a φ x ≤ φ y + ((dist x y ^ p / (p * a ^ (p - 1)) : ℝ) : EReal) := by
  rw [metricHopfLax_of_pos ha]; exact iInf_le _ y

theorem metricHopfLax_le_self {p : ℝ} (hp : p ≠ 0) (a : ℝ) (φ : X → EReal) (x : X) :
    metricHopfLax p a φ x ≤ φ x := by
  by_cases ha : a ≤ 0
  · rw [metricHopfLax_of_nonpos ha]
  · simpa [Real.zero_rpow hp] using metricHopfLax_le (p := p) (lt_of_not_ge ha) φ x x

theorem le_metricHopfLax {p a : ℝ} (ha : 0 < a) {φ : X → EReal} {x : X} {c : EReal}
    (h : ∀ y : X, c ≤ φ y + ((dist x y ^ p / (p * a ^ (p - 1)) : ℝ) : EReal)) :
    c ≤ metricHopfLax p a φ x := by rw [metricHopfLax_of_pos ha]; exact le_iInf h

theorem metricHopfLax_mono {p a : ℝ} {φ ψ : X → EReal} (h : φ ≤ ψ) (x : X) :
    metricHopfLax p a φ x ≤ metricHopfLax p a ψ x := by
  by_cases ha : a ≤ 0
  · simpa [metricHopfLax_of_nonpos ha] using h x
  · exact le_metricHopfLax (lt_of_not_ge ha) fun y ↦
      (metricHopfLax_le (lt_of_not_ge ha) φ x y).trans (add_le_add (h y) le_rfl)

theorem metricHopfLax_antitone_time {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hab : a ≤ b)
    (φ : X → EReal) (x : X) : metricHopfLax p b φ x ≤ metricHopfLax p a φ x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine le_metricHopfLax ha fun y ↦ (metricHopfLax_le (ha.trans_le hab) φ x y).trans
    (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_left
      (Real.rpow_nonneg dist_nonneg p) (mul_pos hp0 (Real.rpow_pos_of_pos ha _))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab (sub_nonneg.2 hp.le)) hp0.le))))

/-- For `0 < a`, `metricHopfLax p a φ` is the `c`-transform of `-φ` for the rescaled cost. -/
theorem metricHopfLax_eq_cTransform {p a : ℝ} (ha : 0 < a) (φ : X → EReal) (x : X) :
    metricHopfLax p a φ x =
      TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2 ^ p / (p * a ^ (p - 1)))
        (fun y ↦ -φ y) x := by
  rw [metricHopfLax_of_pos ha, TauCeti.cTransform_apply]
  exact iInf_congr fun y ↦ by simp [dist_comm, sub_eq_add_neg, add_comm]

theorem upperSemicontinuous_metricHopfLax {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (φ : X → EReal) :
    UpperSemicontinuous (metricHopfLax p a φ) := by
  rw [show metricHopfLax p a φ =
      TauCeti.cTransform (fun z : X × X ↦ dist z.1 z.2 ^ p / (p * a ^ (p - 1))) (fun y ↦ -φ y)
    from funext (metricHopfLax_eq_cTransform ha φ)]
  exact TauCeti.upperSemicontinuous_cTransform_of_continuous (fun _ ↦
    ((continuous_dist.comp (continuous_const.prodMk continuous_id)).rpow_const
      fun _ ↦ Or.inr hp).div_const _) _

theorem measurable_metricHopfLax [MeasurableSpace X] [OpensMeasurableSpace X]
    {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (φ : X → EReal) : Measurable (metricHopfLax p a φ) :=
  (upperSemicontinuous_metricHopfLax hp ha φ).measurable

/-- At time `a = 1`, `metricHopfLax p 1 (-φ)` equals `powerCTransform p φ`. -/
theorem metricHopfLax_one_neg_eq_powerCTransform (p : ℝ) (φ : X → EReal) (x : X) :
    metricHopfLax p 1 (fun y ↦ -φ y) x = powerCTransform p φ x := by
  rw [metricHopfLax_of_pos zero_lt_one, powerCTransform_apply]
  exact iInf_congr fun y ↦ by
    rw [powerCost_def, dist_comm, Real.one_rpow, mul_one, add_comm, sub_eq_add_neg]

/-- **Semigroup sub-inequality for `metricHopfLax`.** For `1 < p` and `a, b > 0`,
`Q_{a + b} φ ≤ Q_a (Q_b φ)`. -/
theorem metricHopfLax_add_le {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (φ : X → EReal) (x : X) :
    metricHopfLax p (a + b) φ x ≤ metricHopfLax p a (metricHopfLax p b φ) x := by
  refine le_metricHopfLax ha fun z ↦ ?_
  set ca : ℝ := dist x z ^ p / (p * a ^ (p - 1))
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ca)) (.inl (EReal.coe_ne_top ca))]
  refine le_metricHopfLax hb fun y ↦ ?_
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ca)) (.inl (EReal.coe_ne_top ca)),
    add_assoc, ← EReal.coe_add]
  refine (metricHopfLax_le (add_pos ha hb) φ x y).trans (add_le_add le_rfl
    (EReal.coe_le_coe_iff.2 ?_))
  simpa only [add_comm] using powerCost_le_div_add_div hp ha hb x y z

/-- **Semigroup equality for `metricHopfLax` under exact intermediate points.** -/
theorem metricHopfLax_add_eq {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hmid : ∀ x y : X, ∀ θ ∈ Icc (0 : ℝ) 1,
      ∃ z : X, dist x z = θ * dist x y ∧ dist z y = (1 - θ) * dist x y)
    (φ : X → EReal) (x : X) :
    metricHopfLax p (a + b) φ x = metricHopfLax p a (metricHopfLax p b φ) x := by
  refine le_antisymm (metricHopfLax_add_le hp ha hb φ x)
    (le_metricHopfLax (add_pos ha hb) fun y ↦ ?_)
  have hab : 0 < a + b := add_pos ha hb
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨z, hxz, hzy⟩ := hmid x y (a / (a + b))
    ⟨div_nonneg ha.le hab.le, (div_le_one hab).2 (le_add_of_nonneg_right hb.le)⟩
  have h1θ : 1 - a / (a + b) = b / (a + b) := by field_simp [hab.ne']; ring
  have hsum_cost : dist z y ^ p / (p * b ^ (p - 1)) + dist x z ^ p / (p * a ^ (p - 1)) =
      dist x y ^ p / (p * (a + b) ^ (p - 1)) := by
    rw [hzy, h1θ, hxz, Real.mul_rpow (div_nonneg hb.le hab.le) dist_nonneg,
      Real.mul_rpow (div_nonneg ha.le hab.le) dist_nonneg, Real.div_rpow hb.le hab.le,
      Real.div_rpow ha.le hab.le, rpow_eq_mul_rpow_sub_one ha, rpow_eq_mul_rpow_sub_one hb,
      Real.rpow_sub hab, Real.rpow_one]
    have ha1 : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hb1 : b ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    have habp : (a + b) ^ p ≠ 0 := (Real.rpow_pos_of_pos hab _).ne'
    field_simp [hp0.ne', hab.ne']; ring
  calc metricHopfLax p a (metricHopfLax p b φ) x
      ≤ metricHopfLax p b φ z + ((dist x z ^ p / (p * a ^ (p - 1)) : ℝ) : EReal) :=
        metricHopfLax_le ha (metricHopfLax p b φ) x z
    _ ≤ (φ y + ((dist z y ^ p / (p * b ^ (p - 1)) : ℝ) : EReal)) +
          ((dist x z ^ p / (p * a ^ (p - 1)) : ℝ) : EReal) :=
        add_le_add (metricHopfLax_le hb φ z y) le_rfl
    _ = φ y + ((dist x y ^ p / (p * (a + b) ^ (p - 1)) : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add, hsum_cost]

/-- **Semigroup equality on geodesic spaces.** -/
theorem metricHopfLax_add_eq_of_isGeodesicSpace [IsGeodesicSpace X] {p a b : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (φ : X → EReal) (x : X) :
    metricHopfLax p (a + b) φ x = metricHopfLax p a (metricHopfLax p b φ) x := by
  refine metricHopfLax_add_eq hp ha hb (fun u v θ hθ ↦ ?_) φ x
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := IsGeodesicSpace.exists_mem_geodesicPaths u v
  refine ⟨γ ⟨θ, hθ⟩, ?_, ?_⟩
  · have h := (mem_geodesicPaths_iff.1 hγ) 0 ⟨θ, hθ⟩
    rw [hγ0, hγ1] at h; simpa [abs_of_nonneg hθ.1] using h
  · have h := (mem_geodesicPaths_iff.1 hγ) ⟨θ, hθ⟩ 1
    rw [hγ0, hγ1] at h; simpa [abs_of_nonpos (sub_nonpos.2 hθ.2), neg_sub] using h

/-- Real-valued metric Hopf–Lax operator for `L_p` at time `a`. -/
def metricHopfLaxReal (p a : ℝ) (φ : X → ℝ) (x : X) : ℝ :=
  if a ≤ 0 then φ x else ⨅ y : X, (φ y + dist x y ^ p / (p * a ^ (p - 1)))

theorem metricHopfLaxReal_def (p a : ℝ) (φ : X → ℝ) (x : X) :
    metricHopfLaxReal p a φ x =
      if a ≤ 0 then φ x else ⨅ y : X, (φ y + dist x y ^ p / (p * a ^ (p - 1))) := (rfl)

theorem metricHopfLaxReal_of_nonpos {p a : ℝ} (ha : a ≤ 0) (φ : X → ℝ) (x : X) :
    metricHopfLaxReal p a φ x = φ x := by simp [metricHopfLaxReal_def, ha]

@[simp] theorem metricHopfLaxReal_zero (p : ℝ) (φ : X → ℝ) (x : X) :
    metricHopfLaxReal p 0 φ x = φ x := metricHopfLaxReal_of_nonpos le_rfl φ x

theorem metricHopfLaxReal_of_pos {p a : ℝ} (ha : 0 < a) (φ : X → ℝ) (x : X) :
    metricHopfLaxReal p a φ x = ⨅ y : X, (φ y + dist x y ^ p / (p * a ^ (p - 1))) := by
  simp [metricHopfLaxReal_def, ha.not_ge]

theorem metricHopfLaxReal_le {p a : ℝ} (ha : 0 < a) {φ : X → ℝ} {x : X}
    (hbdd : BddBelow (range fun y : X ↦ φ y + dist x y ^ p / (p * a ^ (p - 1)))) (y : X) :
    metricHopfLaxReal p a φ x ≤ φ y + dist x y ^ p / (p * a ^ (p - 1)) := by
  rw [metricHopfLaxReal_of_pos ha]; exact ciInf_le hbdd y

theorem le_metricHopfLaxReal [Nonempty X] {p a : ℝ} (ha : 0 < a) {φ : X → ℝ} {x : X} {c : ℝ}
    (h : ∀ y : X, c ≤ φ y + dist x y ^ p / (p * a ^ (p - 1))) : c ≤ metricHopfLaxReal p a φ x := by
  rw [metricHopfLaxReal_of_pos ha]; exact le_ciInf h

private theorem sub_mul_powerLagrange_le_obj {p q a : ℝ} {L : ℝ≥0} {φ : X → ℝ}
    (hpq : p.HolderConjugate q) (ha : 0 < a) (hL : LipschitzWith L φ) (x y : X) :
    φ x - a * powerLagrange q (L : ℝ) ≤ φ y + dist x y ^ p / (p * a ^ (p - 1)) := by
  have hlip : φ x - φ y ≤ (L : ℝ) * dist x y :=
    (le_abs_self _).trans (Real.dist_eq .. ▸ hL.dist_le_mul x y)
  have hyoung := mul_le_mul_of_nonneg_left
    (mul_le_powerLagrange_add hpq (div_nonneg (dist_nonneg (x := x) (y := y)) ha.le) L.coe_nonneg)
    ha.le
  have hmul : dist x y * (L : ℝ) ≤
      a * powerLagrange p (dist x y / a) + a * powerLagrange q (L : ℝ) := by
    calc dist x y * (L : ℝ) = a * (dist x y / a * (L : ℝ)) := by field_simp [ha.ne']
      _ ≤ a * (powerLagrange p (dist x y / a) + powerLagrange q (L : ℝ)) := hyoung
      _ = _ := mul_add ..
  have hscale : a * powerLagrange p (dist x y / a) = dist x y ^ p / (p * a ^ (p - 1)) := by
    rw [powerLagrange_def, ← mul_div_assoc, mul_div_rpow_eq_div_rpow_sub_one ha dist_nonneg,
      div_div, mul_comm (a ^ (p - 1)) p]
  linarith

/-- **Explicit `BddBelow` witness via Young's inequality** for `LipschitzWith L φ`. -/
theorem bddBelow_metricHopfLaxReal_of_lipschitzWith {p a : ℝ} {L : ℝ≥0} {φ : X → ℝ}
    (hp : 1 < p) (ha : 0 < a) (hL : LipschitzWith L φ) (x : X) :
    BddBelow (range fun y : X ↦ φ y + dist x y ^ p / (p * a ^ (p - 1))) :=
  ⟨φ x - a * powerLagrange (Real.conjExponent p) (L : ℝ),
    forall_mem_range.2 fun y ↦ sub_mul_powerLagrange_le_obj (.conjExponent hp) ha hL x y⟩

/-- Sharp lower bound `φ x - a * powerLagrange q L ≤ metricHopfLaxReal p a φ x`. -/
theorem sub_mul_powerLagrange_le_metricHopfLaxReal [Nonempty X] {p q a : ℝ} {L : ℝ≥0}
    {φ : X → ℝ} (hpq : p.HolderConjugate q) (ha : 0 < a) (hL : LipschitzWith L φ) (x : X) :
    φ x - a * powerLagrange q (L : ℝ) ≤ metricHopfLaxReal p a φ x :=
  le_metricHopfLaxReal ha fun y ↦ sub_mul_powerLagrange_le_obj hpq ha hL x y

/-- Bridge between real-valued `metricHopfLaxReal` and extended-real `metricHopfLax`. -/
theorem coe_metricHopfLaxReal [Nonempty X] {p a : ℝ} {φ : X → ℝ} {x : X}
    (hbdd : 0 < a → BddBelow (range fun y : X ↦ φ y + dist x y ^ p / (p * a ^ (p - 1)))) :
    ((metricHopfLaxReal p a φ x : ℝ) : EReal) = metricHopfLax p a (fun y ↦ (φ y : EReal)) x := by
  by_cases ha : a ≤ 0
  · simp [metricHopfLaxReal_of_nonpos ha, metricHopfLax_of_nonpos ha]
  have ha' : 0 < a := lt_of_not_ge ha
  rw [metricHopfLaxReal_of_pos ha', metricHopfLax_of_pos ha']
  refine le_antisymm (le_iInf fun y ↦ ?_) (le_of_forall_gt_imp_ge_of_dense fun b hlt ↦ ?_)
  · simpa only [EReal.coe_add] using EReal.coe_le_coe_iff.2 (ciInf_le (hbdd ha') y)
  · rcases eq_top_or_lt_top b with rfl | hbt
    · exact le_top
    have hbr : ((b.toReal : ℝ) : EReal) = b :=
      EReal.coe_toReal hbt.ne ((EReal.bot_lt_coe _).trans hlt).ne'
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt
      (by rw [← EReal.coe_lt_coe_iff, hbr]; exact hlt : _ < b.toReal)
    refine (iInf_le _ y).trans ?_
    rw [← hbr]; simpa only [EReal.coe_add] using EReal.coe_le_coe_iff.2 hy.le

private theorem rpow_add_sub_rpow_le {p r d : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (r + d) ^ p - r ^ p ≤ p * (r + d) ^ (p - 1) * d := by
  rcases eq_or_lt_of_le hd with rfl | hd'
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t ↦ p * t ^ (p - 1)) (by linarith : r < r + d)
    (Real.continuous_rpow_const (zero_lt_one.trans hp).le).continuousOn
    fun c _ ↦ by simpa using Real.hasDerivAt_rpow_const (x := c) (p := p) (Or.inr hp.le)
  rw [show r + d - r = d by ring] at hslope
  have hdiff : (r + d) ^ p - r ^ p = p * c ^ (p - 1) * d := ((eq_div_iff hd'.ne').1 hslope).symm
  rw [hdiff]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hr.trans hc.1.le) hc.2.le (sub_nonneg.2 hp.le))
    (zero_lt_one.trans hp).le) hd

/-- Local modulus of continuity for `metricHopfLaxReal p a φ` when `φ` is `L`-Lipschitz. -/
theorem metricHopfLaxReal_sub_le_of_lipschitzWith {p a : ℝ} {L : ℝ≥0} {φ : X → ℝ}
    (hp : 1 < p) (ha : 0 < a) (hL : LipschitzWith L φ) (x₁ x₂ : X) :
    metricHopfLaxReal p a φ x₂ - metricHopfLaxReal p a φ x₁ ≤
      ((a * (p * (L : ℝ)) ^ (1 / (p - 1)) + dist x₁ x₂) / a) ^ (p - 1) * dist x₁ x₂ := by
  have : Nonempty X := ⟨x₁⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hbdd₁ := bddBelow_metricHopfLaxReal_of_lipschitzWith hp ha hL x₁
  have hbdd₂ := bddBelow_metricHopfLaxReal_of_lipschitzWith hp ha hL x₂
  set R : ℝ := a * (p * (L : ℝ)) ^ (1 / (p - 1))
  have hR0 : 0 ≤ R := by positivity
  have hR_pow : R ^ (p - 1) = a ^ (p - 1) * (p * (L : ℝ)) := by
    rw [Real.mul_rpow ha.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : 0 ≤ p * (L : ℝ)), div_mul_cancel₀ _ hp1.ne', Real.rpow_one]
  have hstep : ∀ M : ℝ, R < M → metricHopfLaxReal p a φ x₂ - metricHopfLaxReal p a φ x₁ ≤
      ((M + dist x₁ x₂) / a) ^ (p - 1) * dist x₁ x₂ := by
    intro M hRM; have hM0 : 0 < M := hR0.trans_lt hRM
    have hgapM : 0 < M ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ) := by
      rw [sub_pos, lt_div_iff₀ (mul_pos hp0 (Real.rpow_pos_of_pos ha _))]
      linarith [hR_pow ▸ Real.rpow_lt_rpow hR0 hRM hp1]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set ε : ℝ := min η (M * (M ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ)) / 2)
    have hlt : metricHopfLaxReal p a φ x₁ < metricHopfLaxReal p a φ x₁ + ε :=
      lt_add_of_pos_right _ (lt_min hη (half_pos (mul_pos hM0 hgapM)))
    rw [metricHopfLaxReal_of_pos ha] at hlt
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt hlt; rw [← metricHopfLaxReal_of_pos ha] at hy
    set r : ℝ := dist x₁ y
    have hself : metricHopfLaxReal p a φ x₁ ≤ φ x₁ := by
      simpa [Real.zero_rpow hp0.ne'] using metricHopfLaxReal_le ha hbdd₁ x₁
    have hlip : φ x₁ - φ y ≤ (L : ℝ) * r :=
      (le_abs_self _).trans (Real.dist_eq .. ▸ hL.dist_le_mul x₁ y)
    have hrM : r < M := by
      by_contra! hMr
      have h1 : M ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ) ≤
          r ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ) :=
        sub_le_sub_right (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hM0.le hMr hp1.le) (by positivity)) _
      have h2 := mul_le_mul hMr h1 hgapM.le (hM0.le.trans hMr)
      have h2' : M * (M ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ)) ≤
          r ^ p / (p * a ^ (p - 1)) - (L : ℝ) * r := by
        refine h2.trans_eq ?_
        rw [mul_sub, mul_div_assoc', ← rpow_eq_mul_rpow_sub_one (p := p) (hM0.trans_le hMr),
          mul_comm r (L : ℝ)]
      linarith [min_le_right η (M * (M ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ)) / 2)]
    have htri : dist x₂ y ≤ r + dist x₁ x₂ :=
      (dist_triangle x₂ x₁ y).trans_eq (by rw [dist_comm x₂ x₁, add_comm])
    have hpow_diff : dist x₂ y ^ p - r ^ p ≤ p * (r + dist x₁ x₂) ^ (p - 1) * dist x₁ x₂ :=
      (sub_le_sub_right (Real.rpow_le_rpow dist_nonneg htri hp0.le) _).trans
        (rpow_add_sub_rpow_le hp dist_nonneg dist_nonneg)
    have ha1 : a ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hscale : (dist x₂ y ^ p - r ^ p) / (p * a ^ (p - 1)) ≤
        ((M + dist x₁ x₂) / a) ^ (p - 1) * dist x₁ x₂ :=
      (div_le_div_of_nonneg_right hpow_diff (by positivity)).trans (by
        have heq : (p * (r + dist x₁ x₂) ^ (p - 1) * dist x₁ x₂) / (p * a ^ (p - 1)) =
            ((r + dist x₁ x₂) / a) ^ (p - 1) * dist x₁ x₂ := by
          rw [Real.div_rpow (add_nonneg dist_nonneg dist_nonneg) ha.le]
          dsimp only [r]; field_simp [hp0.ne', ha1]
        rw [heq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (add_le_add hrM.le le_rfl) ha.le) hp1.le) dist_nonneg)
    have hupper := metricHopfLaxReal_le ha hbdd₂ y
    have hsub : dist x₂ y ^ p / (p * a ^ (p - 1)) - r ^ p / (p * a ^ (p - 1)) =
        (dist x₂ y ^ p - r ^ p) / (p * a ^ (p - 1)) := (sub_div ..).symm
    linarith [min_le_left η (M * (M ^ (p - 1) / (p * a ^ (p - 1)) - (L : ℝ)) / 2)]
  have hcont : Continuous fun M : ℝ ↦ ((M + dist x₁ x₂) / a) ^ (p - 1) * dist x₁ x₂ :=
    (((continuous_id.add continuous_const).div_const a).rpow_const fun _ ↦ Or.inr hp1.le).mul
      continuous_const
  exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun M hM ↦ hstep M (mem_Ioi.1 hM))

/-- **Global Lipschitz bound for `metricHopfLaxReal`** with constant `max 2 (2 ^ (p - 1) * p) * L`.
-/
theorem lipschitzWith_metricHopfLaxReal {p : ℝ} (hp : 1 < p) (a : ℝ) {L : ℝ≥0} {φ : X → ℝ}
    (hL : LipschitzWith L φ) :
    LipschitzWith ((max 2 (2 ^ (p - 1) * p)).toNNReal * L) (metricHopfLaxReal p a φ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  by_cases ha : a ≤ 0
  · rw [metricHopfLaxReal_of_nonpos ha, metricHopfLaxReal_of_nonpos ha]
    have h1 : (1 : ℝ) ≤ max 2 (2 ^ (p - 1) * p) := le_trans (by norm_num) (le_max_left _ _)
    exact (hL.dist_le_mul x₁ x₂).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left L.coe_nonneg h1)
        (dist_nonneg (x := x₁) (y := x₂)))
  have ha' : 0 < a := lt_of_not_ge ha
  have hone : ∀ u v : X, metricHopfLaxReal p a φ u - metricHopfLaxReal p a φ v ≤
      max 2 (2 ^ (p - 1) * p) * (L : ℝ) * dist u v := by
    intro u v; have : Nonempty X := ⟨v⟩
    by_cases hL0 : L = 0
    · subst hL0
      have hconst : ∀ y : X, φ y = φ v := fun y ↦ by
        have h0 := hL.dist_le_mul y v; simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at h0
        exact h0
      have heq : ∀ z : X, metricHopfLaxReal p a φ z = φ v := fun z ↦ by
        have hle := metricHopfLaxReal_le ha'
          (bddBelow_metricHopfLaxReal_of_lipschitzWith hp ha' hL z) z
        refine le_antisymm ?_ (le_metricHopfLaxReal ha' fun y ↦ by
          rw [hconst y]; exact le_add_of_nonneg_right (by positivity))
        simpa [hconst z, Real.zero_rpow hp0.ne'] using hle
      simp [heq u, heq v]
    have hLpos : (0 : ℝ) < L := by exact_mod_cast pos_iff_ne_zero.2 hL0
    set R : ℝ := a * (p * (L : ℝ)) ^ (1 / (p - 1))
    by_cases hd : dist v u ≤ R
    · have hstep1 : (R + dist v u) / a ≤ 2 * (p * (L : ℝ)) ^ (1 / (p - 1)) := by
        calc (R + dist v u) / a ≤ (R + R) / a := div_le_div_of_nonneg_right (by linarith) ha'.le
          _ = 2 * (p * (L : ℝ)) ^ (1 / (p - 1)) := by simp only [R]; field_simp [ha'.ne']; ring
      have h2R : ((R + dist v u) / a) ^ (p - 1) ≤ 2 ^ (p - 1) * p * (L : ℝ) := by
        have hpow := Real.rpow_le_rpow (by positivity) hstep1 hp1.le
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ hp1.ne', Real.rpow_one] at hpow; linarith
      calc metricHopfLaxReal p a φ u - metricHopfLaxReal p a φ v
          ≤ ((R + dist v u) / a) ^ (p - 1) * dist v u :=
            metricHopfLaxReal_sub_le_of_lipschitzWith hp ha' hL v u
        _ ≤ (2 ^ (p - 1) * p * (L : ℝ)) * dist v u := mul_le_mul_of_nonneg_right h2R dist_nonneg
        _ ≤ max 2 (2 ^ (p - 1) * p) * (L : ℝ) * dist u v := by
            rw [dist_comm v u]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hLpos.le) dist_nonneg
    · push Not at hd
      have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
      set q : ℝ := Real.conjExponent p
      have hu_le : metricHopfLaxReal p a φ u ≤ φ u := by
        have hle := metricHopfLaxReal_le ha'
          (bddBelow_metricHopfLaxReal_of_lipschitzWith hp ha' hL u) u
        simpa [Real.zero_rpow hp0.ne'] using hle
      have hv_ge := sub_mul_powerLagrange_le_metricHopfLaxReal hpq ha' hL v
      have hlip : φ u - φ v ≤ (L : ℝ) * dist u v :=
        (le_abs_self _).trans (Real.dist_eq .. ▸ hL.dist_le_mul u v)
      have hLq : (L : ℝ) ^ q = (L : ℝ) * (L : ℝ) ^ (1 / (p - 1)) := by
        have hq_exp : q = 1 + 1 / (p - 1) := by
          rw [(Real.holderConjugate_iff_eq_conjExponent hp).1 hpq]; field_simp [hp1.ne']; ring
        rw [hq_exp, Real.rpow_add hLpos, Real.rpow_one]
      have hR_ge : a * (L : ℝ) ^ (1 / (p - 1)) ≤ R := by
        simp only [R]; rw [Real.mul_rpow hp0.le hLpos.le]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hp.le (by positivity))) ha'.le
      have haLq : a * powerLagrange q (L : ℝ) ≤ (L : ℝ) * dist u v := by
        rw [powerLagrange_def, hLq]
        have hinv : 1 / q ≤ 1 := (div_le_one hpq.symm.pos).2 hpq.symm.lt.le
        calc a * ((L : ℝ) * (L : ℝ) ^ (1 / (p - 1)) / q)
            = (1 / q) * ((L : ℝ) * (a * (L : ℝ) ^ (1 / (p - 1)))) := by ring
          _ ≤ 1 * ((L : ℝ) * (a * (L : ℝ) ^ (1 / (p - 1)))) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
          _ ≤ (L : ℝ) * R := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hR_ge hLpos.le
          _ ≤ (L : ℝ) * dist u v := by
              rw [dist_comm u v]; exact mul_le_mul_of_nonneg_left hd.le hLpos.le
      have h2 : 2 * (L : ℝ) * dist u v ≤ max 2 (2 ^ (p - 1) * p) * (L : ℝ) * dist u v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hLpos.le) dist_nonneg
      linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by have h := hone x₂ x₁; rw [dist_comm] at h; linarith, hone x₁ x₂⟩

end PowerCTransformAndHopfLax

/-! ### Intermediate-time Kantorovich potentials -/

section IntermediatePotential

variable {X : Type*} [PseudoMetricSpace X]

/-- Intermediate-time Kantorovich potential `φ^a`: `Q_{1 - a}(-φ^c)` for `a < 1`, and `-φ^c`
for `a ≥ 1`. -/
def intermediatePotential (p a : ℝ) (φ : X → EReal) (x : X) : EReal :=
  if a < 1 then metricHopfLax p (1 - a) (fun y ↦ -powerCTransform p φ y) x
  else -powerCTransform p φ x

theorem intermediatePotential_def (p a : ℝ) (φ : X → EReal) (x : X) :
    intermediatePotential p a φ x =
      if a < 1 then metricHopfLax p (1 - a) (fun y ↦ -powerCTransform p φ y) x
      else -powerCTransform p φ x := (rfl)

theorem intermediatePotential_of_lt_one {p a : ℝ} (ha : a < 1) (φ : X → EReal) (x : X) :
    intermediatePotential p a φ x =
      metricHopfLax p (1 - a) (fun y ↦ -powerCTransform p φ y) x := by
  simp [intermediatePotential_def, ha]

theorem intermediatePotential_of_one_le {p a : ℝ} (ha : 1 ≤ a) (φ : X → EReal) (x : X) :
    intermediatePotential p a φ x = -powerCTransform p φ x := by
  simp [intermediatePotential_def, ha.not_gt]

@[simp] theorem intermediatePotential_one (p : ℝ) (φ : X → EReal) (x : X) :
    intermediatePotential p 1 φ x = -powerCTransform p φ x :=
  intermediatePotential_of_one_le le_rfl φ x

@[simp] theorem intermediatePotential_zero (p : ℝ) (φ : X → EReal) (x : X) :
    intermediatePotential p 0 φ x = powerCTransform p (powerCTransform p φ) x := by
  rw [intermediatePotential_of_lt_one zero_lt_one, sub_zero,
    metricHopfLax_one_neg_eq_powerCTransform]

theorem intermediatePotential_zero_eq_of_isCConcave {p : ℝ} {φ : X → EReal}
    (hφ : IsCConcave (powerCost p) φ) (x : X) : intermediatePotential p 0 φ x = φ x := by
  rw [intermediatePotential_zero, isCConcave_powerCost_iff.1 hφ]

theorem intermediatePotential_apply_of_lt_one {p a : ℝ} (ha : a < 1) (φ : X → EReal) (x : X) :
    intermediatePotential p a φ x =
      ⨅ y : X, ((dist x y ^ p / (p * (1 - a) ^ (p - 1)) : ℝ) : EReal) - powerCTransform p φ y := by
  rw [intermediatePotential_of_lt_one ha, metricHopfLax_of_pos (sub_pos.2 ha)]
  exact iInf_congr fun y ↦ by rw [add_comm, ← sub_eq_add_neg]

theorem upperSemicontinuous_intermediatePotential {p a : ℝ} (hp : 0 ≤ p) (ha : a < 1)
    (φ : X → EReal) : UpperSemicontinuous (intermediatePotential p a φ) := by
  rw [show intermediatePotential p a φ = metricHopfLax p (1 - a) (fun y ↦ -powerCTransform p φ y)
    from funext (intermediatePotential_of_lt_one ha φ)]
  exact upperSemicontinuous_metricHopfLax hp (sub_pos.2 ha) _

theorem measurable_intermediatePotential [MeasurableSpace X] [OpensMeasurableSpace X]
    {p : ℝ} (hp : 0 ≤ p) (a : ℝ) (φ : X → EReal) : Measurable (intermediatePotential p a φ) := by
  by_cases ha : a < 1
  · exact (upperSemicontinuous_intermediatePotential hp ha φ).measurable
  · rw [show intermediatePotential p a φ = fun x ↦ -powerCTransform p φ x from
      funext (intermediatePotential_of_one_le (le_of_not_gt ha) φ)]
    exact (measurable_powerCTransform hp φ).neg

/-- **Finiteness of `powerCTransform` for a dual-feasible real pair.** -/
theorem powerCTransform_ne_bot_ne_top_of_feasible [Nonempty X] {p : ℝ} {φ ψ : X → ℝ}
    (hfeas : ∀ x y, φ x + ψ y ≤ powerCost p (x, y)) (y : X) :
    powerCTransform p (fun x ↦ (φ x : EReal)) y ≠ ⊥ ∧
      powerCTransform p (fun x ↦ (φ x : EReal)) y ≠ ⊤ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hle : (ψ y : EReal) ≤ powerCTransform p (fun x ↦ (φ x : EReal)) y :=
    (le_powerCTransform_iff.2 fun x z ↦ by
      simpa only [EReal.coe_add] using EReal.coe_le_coe_iff.2 (hfeas x z)) y
  have hlt : powerCTransform p (fun x ↦ (φ x : EReal)) y < ⊤ :=
    TauCeti.cTransform_lt_top_of_ne_bot (φ := fun x ↦ (φ x : EReal)) (powerCost p)
      (EReal.coe_ne_bot (φ x₀)) y
  exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle, hlt.ne⟩

/-- **Finiteness of `intermediatePotential` for a dual-feasible real pair.** -/
theorem intermediatePotential_ne_bot_ne_top_of_feasible [Nonempty X] {p a : ℝ} (hp : 1 < p)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {φ ψ : X → ℝ}
    (hfeas : ∀ x y, φ x + ψ y ≤ powerCost p (x, y)) (z : X) :
    intermediatePotential p a (fun x ↦ (φ x : EReal)) z ≠ ⊥ ∧
      intermediatePotential p a (fun x ↦ (φ x : EReal)) z ≠ ⊤ := by
  set φe : X → EReal := fun x ↦ (φ x : EReal)
  have hfc := powerCTransform_ne_bot_ne_top_of_feasible hfeas
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · rw [intermediatePotential_one]
    exact ⟨mt EReal.neg_eq_bot_iff.1 (hfc z).2, mt EReal.neg_eq_top_iff.1 (hfc z).1⟩
  obtain ⟨y₀⟩ := ‹Nonempty X›
  have htop : intermediatePotential p a φe z ≠ ⊤ := by
    have hle : intermediatePotential p a φe z ≤
        ((dist z y₀ ^ p / (p * (1 - a) ^ (p - 1)) : ℝ) : EReal) - powerCTransform p φe y₀ := by
      rw [intermediatePotential_apply_of_lt_one ha1']; exact iInf_le _ y₀
    refine ne_top_of_le_ne_top ?_ hle
    rw [← EReal.coe_toReal (hfc y₀).2 (hfc y₀).1, ← EReal.coe_sub]; exact EReal.coe_ne_top _
  refine ⟨?_, htop⟩
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · rw [intermediatePotential_zero]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (φ z)) (le_powerCTransform_powerCTransform p φe z)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (φ x₀ - dist x₀ z ^ p / (p * a ^ (p - 1)))) ?_
  rw [intermediatePotential_apply_of_lt_one ha1']
  refine le_iInf fun y ↦ ?_
  rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)), add_comm]
  have hadd := add_powerCTransform_le p φe x₀ y
  have hsplit := powerCost_le_add_of_mem_Ioo hp ha0' ha1' x₀ y z
  rw [← EReal.coe_toReal (hfc y).2 (hfc y).1] at hadd ⊢
  rw [show φe x₀ = (φ x₀ : EReal) from rfl, ← EReal.coe_add, EReal.coe_le_coe_iff] at hadd
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Rescaled dual feasibility everywhere (`EReal` form).** -/
theorem rescaled_intermediatePotential_add_powerCTransform_le {p a : ℝ} (ha : a < 1)
    (φ : X → EReal) (z y : X) :
    (((1 - a) ^ (p - 1) : ℝ) : EReal) * intermediatePotential p a φ z +
        (((1 - a) ^ (p - 1) : ℝ) : EReal) * powerCTransform p φ y ≤
      (powerCost p (z, y) : EReal) := by
  set c : ℝ := (1 - a) ^ (p - 1)
  have hc : 0 < c := Real.rpow_pos_of_pos (sub_pos.2 ha) (p - 1)
  have hle : intermediatePotential p a φ z + powerCTransform p φ y ≤
      ((dist z y ^ p / (p * c) : ℝ) : EReal) :=
    EReal.add_le_of_le_sub (by rw [intermediatePotential_apply_of_lt_one ha]; exact iInf_le _ y)
  have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hc.le)
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c),
    ← EReal.coe_mul] at hmul
  refine hmul.trans_eq ?_; congr 1; rw [powerCost_def]; field_simp [hc.ne']

/-- **Rescaled dual feasibility everywhere (real form).** -/
theorem rescaled_intermediatePotential_toReal_add_le {p a : ℝ} (hp : 1 < p)
    (ha0 : 0 ≤ a) (ha1 : a < 1) {φ ψ : X → ℝ}
    (hfeas : ∀ x y, φ x + ψ y ≤ powerCost p (x, y)) (z y : X) :
    (1 - a) ^ (p - 1) * (intermediatePotential p a (fun x ↦ (φ x : EReal)) z).toReal +
        (1 - a) ^ (p - 1) * (powerCTransform p (fun x ↦ (φ x : EReal)) y).toReal ≤
      powerCost p (z, y) := by
  have : Nonempty X := ⟨z⟩
  have h1 := intermediatePotential_ne_bot_ne_top_of_feasible hp ha0 ha1.le hfeas z
  have h2 := powerCTransform_ne_bot_ne_top_of_feasible hfeas y
  have hE := rescaled_intermediatePotential_add_powerCTransform_le (p := p) ha1
    (fun x ↦ (φ x : EReal)) z y
  rw [← EReal.coe_toReal h1.2 h1.1, ← EReal.coe_toReal h2.2 h2.1] at hE
  simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hE

/-- **Pointwise geodesic evaluation of `intermediatePotential`.** -/
theorem intermediatePotential_eval_geodesic {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {φ : X → EReal} {x y z : X}
    (hxz : dist x z = a * dist x y) (hzy : dist z y = (1 - a) * dist x y)
    (hcontact : (x, y) ∈ TauCeti.contactSet (powerCost p) φ (powerCTransform p φ)) :
    intermediatePotential p a φ z = φ x - (((a * dist x y ^ p / p) : ℝ) : EReal) ∧
      intermediatePotential p a φ z =
        (((1 - a) * dist x y ^ p / p : ℝ) : EReal) - powerCTransform p φ y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  obtain ⟨b, b', hbx, hb'y, hbb'⟩ := TauCeti.exists_coe_of_mem_contactSet hcontact
  rw [powerCost_def] at hbb'
  have htarget_eq : φ x - (((a * dist x y ^ p / p) : ℝ) : EReal) =
      (((1 - a) * dist x y ^ p / p : ℝ) : EReal) - powerCTransform p φ y := by
    rw [hbx, hb'y, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring_nf at hbb' ⊢; linarith
  have hcost_zy : dist z y ^ p / (p * (1 - a) ^ (p - 1)) = (1 - a) * dist x y ^ p / p := by
    rw [hzy, Real.mul_rpow h1a.le dist_nonneg, Real.rpow_sub h1a, Real.rpow_one]
    have : (1 - a) ^ p ≠ 0 := (Real.rpow_pos_of_pos h1a p).ne'
    field_simp [hp0.ne', h1a.ne']
  have hupper : intermediatePotential p a φ z ≤
      (((1 - a) * dist x y ^ p / p : ℝ) : EReal) - powerCTransform p φ y := by
    rw [intermediatePotential_apply_of_lt_one ha1]; exact (iInf_le _ y).trans_eq (by rw [hcost_zy])
  have hlower : ((b - a * dist x y ^ p / p : ℝ) : EReal) ≤ intermediatePotential p a φ z := by
    rw [intermediatePotential_apply_of_lt_one ha1]
    refine le_iInf fun y' ↦ ?_
    rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)), add_comm]
    have hsplit : powerCost p (x, y') ≤
        a * dist x y ^ p / p + dist z y' ^ p / (p * (1 - a) ^ (p - 1)) := by
      rcases eq_or_lt_of_le ha0 with rfl | ha0'
      · simp only [zero_mul, zero_div, zero_add, sub_zero, Real.one_rpow, mul_one] at hxz ⊢
        rw [powerCost_def]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg (by linarith [dist_triangle x z y', hxz]) hp0.le) hp0.le
      · have h1 := powerCost_le_add_of_mem_Ioo hp ha0' ha1 x y' z
        have hcost_xz : dist x z ^ p / (p * a ^ (p - 1)) = a * dist x y ^ p / p := by
          rw [hxz, Real.mul_rpow ha0'.le dist_nonneg, Real.rpow_sub ha0', Real.rpow_one]
          have : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha0' p).ne'
          field_simp [hp0.ne', ha0'.ne']
        rwa [hcost_xz] at h1
    rw [← (EReal.addLECancellable_coe (a * dist x y ^ p / p)).add_le_add_iff_right]
    calc powerCTransform p φ y' + ((b - a * dist x y ^ p / p : ℝ) : EReal) +
            ((a * dist x y ^ p / p : ℝ) : EReal)
        = (b : EReal) + powerCTransform p φ y' := by
            rw [add_comm (powerCTransform p φ y'), add_right_comm, ← EReal.coe_add, sub_add_cancel]
      _ ≤ (powerCost p (x, y') : EReal) := hbx ▸ add_powerCTransform_le p φ x y'
      _ ≤ ((a * dist x y ^ p / p + dist z y' ^ p / (p * (1 - a) ^ (p - 1)) : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.2 hsplit
      _ = ((dist z y' ^ p / (p * (1 - a) ^ (p - 1)) : ℝ) : EReal) +
            ((a * dist x y ^ p / p : ℝ) : EReal) := by rw [add_comm, EReal.coe_add]
  have hEq : intermediatePotential p a φ z = φ x - (((a * dist x y ^ p / p) : ℝ) : EReal) :=
    le_antisymm (hupper.trans_eq htarget_eq.symm) (by rw [hbx, ← EReal.coe_sub]; exact hlower)
  exact ⟨hEq, hEq.trans htarget_eq⟩

/-- **Rescaled contact-set membership along a geodesic.** -/
theorem mem_contactSet_rescaled_intermediatePotential {p a : ℝ} (hp : 1 < p)
    (ha0 : 0 ≤ a) (ha1 : a < 1) {φ : X → EReal} {x y z : X}
    (hxz : dist x z = a * dist x y) (hzy : dist z y = (1 - a) * dist x y)
    (hcontact : (x, y) ∈ TauCeti.contactSet (powerCost p) φ (powerCTransform p φ)) :
    (z, y) ∈ TauCeti.contactSet (powerCost p)
      (fun x' ↦ (((1 - a) ^ (p - 1) : ℝ) : EReal) * intermediatePotential p a φ x')
      (fun y' ↦ (((1 - a) ^ (p - 1) : ℝ) : EReal) * powerCTransform p φ y') := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨-, h2⟩ := intermediatePotential_eval_geodesic hp ha0 ha1 hxz hzy hcontact
  obtain ⟨-, b', -, hb'y, -⟩ := TauCeti.exists_coe_of_mem_contactSet hcontact
  rw [TauCeti.mk_mem_contactSet_iff, h2, hb'y, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_eq_coe_iff, powerCost_def, hzy,
    Real.mul_rpow h1a.le dist_nonneg, Real.rpow_sub h1a, Real.rpow_one]
  field_simp [hp0.ne', h1a.ne']; ring

/-- **Pointwise reverse-curve symmetry along a geodesic.** -/
theorem intermediatePotential_reverse_eq_neg {p a : ℝ} (hp : 1 < p) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {φ : X → EReal} {x y z : X}
    (hxz : dist x z = a * dist x y) (hzy : dist z y = (1 - a) * dist x y)
    (hcontact : (x, y) ∈ TauCeti.contactSet (powerCost p) φ (powerCTransform p φ)) :
    intermediatePotential p (1 - a) (powerCTransform p φ) z =
      -intermediatePotential p a φ z := by
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · rw [sub_zero, intermediatePotential_one, intermediatePotential_zero]
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · rw [sub_self, intermediatePotential_zero, intermediatePotential_one,
      powerCTransform_powerCTransform_powerCTransform, neg_neg]
  have hccx : powerCTransform p (powerCTransform p φ) x = φ x := by
    rw [← cTransformSymm_powerCost]
    exact TauCeti.cTransformSymm_cTransform_eq_of_mem_cSuperdifferential
      (cSuperdifferential_def (powerCost p) φ ▸ hcontact)
  have hrev_contact : (y, x) ∈ TauCeti.contactSet (powerCost p) (powerCTransform p φ)
      (powerCTransform p (powerCTransform p φ)) := by
    rw [TauCeti.mk_mem_contactSet_iff, hccx, add_comm, powerCost_symm]
    exact TauCeti.mk_mem_contactSet_iff.1 hcontact
  have hyz : dist y z = (1 - a) * dist y x := by rw [dist_comm y z, dist_comm y x, hzy]
  have hzx : dist z x = (1 - (1 - a)) * dist y x := by
    rw [sub_sub_cancel, dist_comm z x, dist_comm y x, hxz]
  obtain ⟨-, hrev⟩ := intermediatePotential_eval_geodesic hp (sub_nonneg.2 ha1) (by linarith)
    hyz hzx hrev_contact
  obtain ⟨hfwd, -⟩ := intermediatePotential_eval_geodesic hp ha0 ha1' hxz hzy hcontact
  rw [hrev, hccx, sub_sub_cancel, dist_comm y x, hfwd, EReal.neg_sub_coe]

end IntermediatePotential

/-! ### Measure-level Kantorovich duality and Hopf–Lax potentials -/

section KantorovichPotential

/-- A pair of real-valued potentials `(φ, ψ)` is a *Kantorovich potential pair* from `μ` to `ν` for
`powerCost p` when `(φ, ψ)` is dual feasible, integrable against `(μ, ν)`, `W_p(μ, ν) < ∞`
(guarding against `ENNReal.toReal ⊤ = 0`), and `(W_p(μ, ν).toReal) ^ p / p = ∫ φ ∂μ + ∫ ψ ∂ν`. -/
def IsKantorovichPotential {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (p : ℝ) (μ ν : Measure X) (φ ψ : X → ℝ) : Prop :=
  (∀ x y, φ x + ψ y ≤ powerCost p (x, y)) ∧ Integrable φ μ ∧ Integrable ψ ν ∧
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ ∧
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p / p = ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν

theorem isKantorovichPotential_iff {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {p : ℝ} {μ ν : Measure X} {φ ψ : X → ℝ} :
    IsKantorovichPotential p μ ν φ ψ ↔
      (∀ x y, φ x + ψ y ≤ powerCost p (x, y)) ∧ Integrable φ μ ∧ Integrable ψ ν ∧
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ⊤ ∧
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p / p =
          ∫ x, φ x ∂μ + ∫ y, ψ y ∂ν := Iff.rfl

/-- Symmetry of `IsKantorovichPotential` under swapping marginals and potentials. -/
theorem IsKantorovichPotential.symm {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {p : ℝ} {μ ν : Measure X} {φ ψ : X → ℝ}
    (h : IsKantorovichPotential p μ ν φ ψ) : IsKantorovichPotential p ν μ ψ φ := by
  have hcomm := TauCeti.wassersteinEDist_comm (X := X) measurable_edist (ENNReal.ofReal p) ν μ
  refine ⟨fun x y ↦ by rw [add_comm, powerCost_symm]; exact h.1 y x,
    h.2.2.1, h.2.1, hcomm ▸ h.2.2.2.1, ?_⟩
  rw [hcomm, add_comm]; exact h.2.2.2.2

/-- Time reversal on `C(I, X)`, sending `γ` to `t ↦ γ (unitInterval.symm t)`. -/
def reversePath {X : Type*} [TopologicalSpace X] : C(I, X) → C(I, X) :=
  fun γ ↦ γ.comp ⟨unitInterval.symm, continuous_const.sub continuous_subtype_val |>.subtype_mk _⟩

theorem reversePath_def {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (t : I) :
    reversePath γ t = γ (unitInterval.symm t) := (rfl)

@[simp] theorem reversePath_apply {X : Type*} [TopologicalSpace X] (γ : C(I, X)) (t : I) :
    reversePath γ t = γ (unitInterval.symm t) := (rfl)

@[simp] theorem reversePath_reversePath {X : Type*} [TopologicalSpace X] (γ : C(I, X)) :
    reversePath (reversePath γ) = γ := by ext t; simp

theorem continuous_reversePath {X : Type*} [TopologicalSpace X] :
    Continuous (reversePath (X := X)) :=
  ContinuousMap.continuous_precomp
    ⟨unitInterval.symm, continuous_const.sub continuous_subtype_val |>.subtype_mk _⟩

theorem reversePath_mem_geodesicPaths {X : Type*} [PseudoMetricSpace X] {γ : C(I, X)}
    (hγ : γ ∈ geodesicPaths X) : reversePath γ ∈ geodesicPaths X := by
  rw [mem_geodesicPaths_iff]; intro s t; simp only [reversePath_apply]
  have h := (mem_geodesicPaths_iff.1 hγ) (unitInterval.symm s) (unitInterval.symm t)
  have hsymm : |((unitInterval.symm s : I) : ℝ) - (unitInterval.symm t : I)| = |(s : ℝ) - t| := by
    simp only [unitInterval.coe_symm_eq]
    rw [show 1 - (s : ℝ) - (1 - t) = -((s : ℝ) - t) by ring, abs_neg]
  simp only [unitInterval.symm_zero, unitInterval.symm_one, dist_comm (γ 1) (γ 0)]
  rwa [hsymm] at h

theorem timeMarginal_map_reversePath {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (η : Measure C(I, X)) (t : I) :
    (η.map reversePath).timeMarginal t = η.timeMarginal (unitInterval.symm t) := by
  rw [Measure.timeMarginal_def, Measure.timeMarginal_def,
    Measure.map_map (ContinuousMap.measurable_eval t) continuous_reversePath.measurable]; rfl

theorem ae_mem_geodesicPaths_map_reversePath {X : Type*} [PseudoMetricSpace X]
    {η : Measure C(I, X)}
    (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X) :
    ∀ᵐ γ ∂(η.map reversePath), γ ∈ geodesicPaths X :=
  (ae_map_iff continuous_reversePath.measurable.aemeasurable
    isClosed_geodesicPaths.measurableSet).2 (hη.mono fun _ hγ ↦ reversePath_mem_geodesicPaths hγ)

section DynamicHelpers

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

private theorem integrable_and_integral_powerCost_endpoints {p : ℝ} (hp : 1 < p)
    {η : Measure C(I, X)}
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) η.endpointLaw =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1))
    (hfin : TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1) ≠ ⊤) :
    Integrable (fun γ : C(I, X) ↦ powerCost p (γ 0, γ 1)) η ∧
      ∫ γ, powerCost p (γ 0, γ 1) ∂η =
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1)).toReal
          ^ p / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlint : ∫⁻ γ, edist (γ 0) (γ 1) ^ p ∂η =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1) ^ p := by
    have h1 := eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      (μ := η.endpointLaw) measurable_edist.aemeasurable
    rw [ENNReal.toReal_ofReal hp0.le, hopt, Measure.endpointLaw_def,
      lintegral_map (measurable_edist.pow_const _) ContinuousMap.measurable_endpoints] at h1
    exact h1.symm
  have hmeas_d : Measurable fun γ : C(I, X) ↦ dist (γ 0) (γ 1) ^ p :=
    (measurable_dist.comp ContinuousMap.measurable_endpoints).pow_const p
  have hlint_ofReal : ∫⁻ γ, ENNReal.ofReal (dist (γ 0) (γ 1) ^ p) ∂η =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1) ^ p := by
    rw [← hlint]
    exact lintegral_congr fun γ ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
  have hint_d : Integrable (fun γ : C(I, X) ↦ dist (γ 0) (γ 1) ^ p) η :=
    ⟨hmeas_d.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p), hlint_ofReal]
      exact (ENNReal.rpow_ne_top_of_nonneg hp0.le hfin).lt_top⟩
  have hint_eq : ∫ γ, dist (γ 0) (γ 1) ^ p ∂η =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1)).toReal ^
        p := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)
      hmeas_d.aestronglyMeasurable, hlint_ofReal, ENNReal.toReal_rpow]
  refine ⟨by simpa [powerCost_def] using hint_d.div_const p, ?_⟩
  have hdiv := congrArg (· / p) hint_eq
  rw [← integral_div] at hdiv; simpa [powerCost_def] using hdiv

/-- **Complementary slackness for optimal dynamic plans.** If `(φ, ψ)` is a Kantorovich potential
pair between `η.timeMarginal 0` and `η.timeMarginal 1`, and `η` is optimal, then `η`-a.e. path
attains equality in `φ (γ 0) + ψ (γ 1) = powerCost p (γ 0, γ 1)`. -/
theorem ae_mem_contactSet_of_isKantorovichPotential {p : ℝ} (hp : 1 < p)
    {η : Measure C(I, X)} {φ ψ : X → ℝ}
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) η.endpointLaw =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1))
    (hkp : IsKantorovichPotential p (η.timeMarginal 0) (η.timeMarginal 1) φ ψ) :
    ∀ᵐ γ ∂η, φ (γ 0) + ψ (γ 1) = powerCost p (γ 0, γ 1) := by
  obtain ⟨hint_c, hint_c_eq⟩ := integrable_and_integral_powerCost_endpoints hp hopt hkp.2.2.2.1
  have hφ_m : Integrable φ (η.map fun γ ↦ γ 0) := by
    have h := hkp.2.1; rwa [Measure.timeMarginal_def] at h
  have hψ_m : Integrable ψ (η.map fun γ ↦ γ 1) := by
    have h := hkp.2.2.1; rwa [Measure.timeMarginal_def] at h
  have hφ_int : Integrable (fun γ : C(I, X) ↦ φ (γ 0)) η :=
    hφ_m.comp_measurable (ContinuousMap.measurable_eval 0)
  have hψ_int : Integrable (fun γ : C(I, X) ↦ ψ (γ 1)) η :=
    hψ_m.comp_measurable (ContinuousMap.measurable_eval 1)
  have hsum_int : Integrable (fun γ : C(I, X) ↦ φ (γ 0) + ψ (γ 1)) η := hφ_int.add hψ_int
  have hφ_eq : ∫ γ, φ (γ 0) ∂η = ∫ x, φ x ∂(η.timeMarginal 0) := by
    rw [Measure.timeMarginal_def,
      integral_map (ContinuousMap.measurable_eval 0).aemeasurable hφ_m.1]
  have hψ_eq : ∫ γ, ψ (γ 1) ∂η = ∫ y, ψ y ∂(η.timeMarginal 1) := by
    rw [Measure.timeMarginal_def,
      integral_map (ContinuousMap.measurable_eval 1).aemeasurable hψ_m.1]
  have hint_sum : ∫ γ, (φ (γ 0) + ψ (γ 1)) ∂η = ∫ γ, φ (γ 0) ∂η + ∫ γ, ψ (γ 1) ∂η :=
    integral_add hφ_int hψ_int
  have hdiff_zero : ∫ γ, (powerCost p (γ 0, γ 1) - (φ (γ 0) + ψ (γ 1))) ∂η = 0 := by
    rw [integral_sub hint_c hsum_int, hint_sum, hint_c_eq, hφ_eq, hψ_eq, ← hkp.2.2.2.2, sub_self]
  exact ((integral_eq_zero_iff_of_nonneg (fun γ ↦ sub_nonneg.2 (hkp.1 (γ 0) (γ 1)))
    (hint_c.sub hsum_int)).1 hdiff_zero).mono fun γ hγ ↦ by
      dsimp only [Pi.zero_apply] at hγ; linarith

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem contact_of_slackness {p : ℝ} {φ ψ : X → ℝ}
    (hfeas : ∀ x y, φ x + ψ y ≤ powerCost p (x, y)) {x y : X}
    (hcs : φ x + ψ y = powerCost p (x, y)) :
    powerCTransform p (fun t ↦ (φ t : EReal)) y = (ψ y : EReal) ∧
      (x, y) ∈ TauCeti.contactSet (powerCost p) (fun t ↦ (φ t : EReal))
        (powerCTransform p (fun t ↦ (φ t : EReal))) := by
  have hct : powerCTransform p (fun t ↦ (φ t : EReal)) y = (ψ y : EReal) :=
    TauCeti.cTransform_eq_of_mem_contactSet
      (fun x' ↦ by simpa only [EReal.coe_add] using EReal.coe_le_coe_iff.2 (hfeas x' y))
      ((TauCeti.mk_mem_contactSet_coe_iff (powerCost p) φ ψ x y).2 hcs)
  refine ⟨hct, ?_⟩
  rw [TauCeti.mk_mem_contactSet_iff, hct, ← EReal.coe_add, EReal.coe_eq_coe_iff]; exact hcs

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem geodesic_dists {γ : C(I, X)} (hγ : γ ∈ geodesicPaths X) (a : I) :
    dist (γ 0) (γ a) = (a : ℝ) * dist (γ 0) (γ 1) ∧
      dist (γ a) (γ 1) = (1 - (a : ℝ)) * dist (γ 0) (γ 1) :=
  ⟨by simpa [abs_of_nonneg a.2.1] using (mem_geodesicPaths_iff.1 hγ) 0 a,
   by simpa [abs_of_nonpos (sub_nonpos.2 a.2.2), neg_sub] using (mem_geodesicPaths_iff.1 hγ) a 1⟩

/-- Forward interpolation of Kantorovich potentials: under an optimal finite dynamic plan `η`
on geodesics and a Kantorovich potential pair `(φ, ψ)` from `η.timeMarginal 0` to
`η.timeMarginal 1`, for every `a : I` with `(a : ℝ) < 1`,
`((1 - a) ^ (p - 1) • φ^a, (1 - a) ^ (p - 1) • ψ)` is a Kantorovich potential pair from
`η.timeMarginal a` to `η.timeMarginal 1`. -/
theorem isKantorovichPotential_intermediatePotential [StandardBorelSpace X] {p : ℝ} (hp : 1 < p)
    {η : Measure C(I, X)} [IsFiniteMeasure η] (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X)
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) η.endpointLaw =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1))
    {φ ψ : X → ℝ} (hkp : IsKantorovichPotential p (η.timeMarginal 0) (η.timeMarginal 1) φ ψ)
    (a : I) (ha : (a : ℝ) < 1) :
    IsKantorovichPotential p (η.timeMarginal a) (η.timeMarginal 1)
      ((1 - (a : ℝ)) ^ (p - 1) •
        fun x ↦ (intermediatePotential p (a : ℝ) (fun t ↦ (φ t : EReal)) x).toReal)
      ((1 - (a : ℝ)) ^ (p - 1) • ψ) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp.le
  set φe : X → EReal := fun t ↦ (φ t : EReal)
  set φa : X → ℝ := fun x ↦ (intermediatePotential p (a : ℝ) φe x).toReal
  set s : ℝ := (1 - (a : ℝ)) ^ (p - 1)
  have h1a : 0 < 1 - (a : ℝ) := sub_pos.2 ha
  have hW_a : TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal a) (η.timeMarginal 1) =
      ENNReal.ofReal (1 - (a : ℝ)) *
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1) := by
    have h := TauCeti.wassersteinEDist_timeMarginal_eq hη hp1 hopt hkp.2.2.2.1 a 1
    rwa [show edist a 1 = ENNReal.ofReal (1 - (a : ℝ)) by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq, Icc.coe_one,
        abs_of_nonpos (sub_nonpos.2 a.2.2), neg_sub]] at h
  have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal a)
      (η.timeMarginal 1) ≠ ⊤ :=
    hW_a ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkp.2.2.2.1
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty C(I, X) := ⟨fun γ ↦ hX.elim (γ 0)⟩
    have hη0 : η = 0 := Measure.eq_zero_of_isEmpty η
    have hW0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) (0 : Measure X) 0 = 0 :=
      wassersteinEDist_self_of_measurable_edist (measurable_edist (α := X)) (ENNReal.ofReal p) 0
    refine ⟨fun x _ ↦ hX.elim x, Integrable.of_finite, Integrable.of_finite, hW_fin, ?_⟩
    simp only [Measure.timeMarginal_def, hη0, Measure.map_zero, hW0, integral_zero_measure,
      ENNReal.toReal_zero, Real.zero_rpow hp0.ne', zero_div, add_zero]
  have hfeas : ∀ z y, s * φa z + s * ψ y ≤ powerCost p (z, y) := fun z y ↦ by
    have h1 := rescaled_intermediatePotential_toReal_add_le hp a.2.1 ha hkp.1 z y
    have hfin_c := powerCTransform_ne_bot_ne_top_of_feasible hkp.1 y
    have hψ_le : ψ y ≤ (powerCTransform p φe y).toReal := by
      have hE : (ψ y : EReal) ≤ powerCTransform p φe y :=
        (le_powerCTransform_iff.2 fun x' y' ↦ by
          simpa only [EReal.coe_add] using EReal.coe_le_coe_iff.2 (hkp.1 x' y')) y
      rwa [← EReal.coe_toReal hfin_c.2 hfin_c.1, EReal.coe_le_coe_iff] at hE
    nlinarith [mul_le_mul_of_nonneg_left hψ_le (Real.rpow_pos_of_pos h1a (p - 1)).le]
  have hae_eval : ∀ᵐ γ ∂η, φa (γ a) = (1 - (a : ℝ)) * powerCost p (γ 0, γ 1) - ψ (γ 1) := by
    filter_upwards [hη, ae_mem_contactSet_of_isKantorovichPotential hp hopt hkp] with γ hγ hcs
    obtain ⟨hct, hct_mem⟩ := contact_of_slackness hkp.1 hcs
    obtain ⟨hxz, hzy⟩ := geodesic_dists hγ a
    obtain ⟨-, hev⟩ := intermediatePotential_eval_geodesic hp a.2.1 ha hxz hzy hct_mem
    dsimp only [φa]; rw [hev, hct, ← EReal.coe_sub, EReal.toReal_coe, powerCost_def]; ring
  obtain ⟨hint_c, hint_c_eq⟩ := integrable_and_integral_powerCost_endpoints hp hopt hkp.2.2.2.1
  have hψ_m : Integrable ψ (η.map fun γ ↦ γ 1) := by
    have h := hkp.2.2.1; rwa [Measure.timeMarginal_def] at h
  have hψ_int_η : Integrable (fun γ : C(I, X) ↦ ψ (γ 1)) η :=
    hψ_m.comp_measurable (ContinuousMap.measurable_eval 1)
  have hφa_meas : Measurable φa := (measurable_intermediatePotential hp0.le (a : ℝ) φe).ereal_toReal
  have hφa_int : Integrable φa (η.timeMarginal a) := by
    rw [Measure.timeMarginal_def]
    exact (integrable_map_measure hφa_meas.aestronglyMeasurable
      (ContinuousMap.measurable_eval a).aemeasurable).2
      (((hint_c.const_mul (1 - (a : ℝ))).sub hψ_int_η).congr (hae_eval.mono fun _ h ↦ h.symm))
  refine ⟨fun z y ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hfeas z y,
    hφa_int.smul s, hkp.2.2.1.smul s, hW_fin, ?_⟩
  have hint_φa : ∫ x, φa x ∂(η.timeMarginal a) =
      (1 - (a : ℝ)) * ∫ γ, powerCost p (γ 0, γ 1) ∂η - ∫ γ, ψ (γ 1) ∂η := by
    rw [Measure.timeMarginal_def,
      integral_map (ContinuousMap.measurable_eval a).aemeasurable hφa_meas.aestronglyMeasurable,
      integral_congr_ae hae_eval, integral_sub (hint_c.const_mul _) hψ_int_η, integral_const_mul]
  have hint_ψ : ∫ y, ψ y ∂(η.timeMarginal 1) = ∫ γ, ψ (γ 1) ∂η := by
    rw [Measure.timeMarginal_def,
      integral_map (ContinuousMap.measurable_eval 1).aemeasurable hψ_m.1]
  rw [hW_a, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1a.le,
    Real.mul_rpow h1a.le ENNReal.toReal_nonneg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_const_mul, hint_φa, hint_ψ, hint_c_eq,
    rpow_eq_mul_rpow_sub_one h1a]
  ring

/-- Reverse endpoint Kantorovich potential: for the reversed curve,
`((powerCTransform p φ).toReal, φ)` is a Kantorovich potential pair from `η.timeMarginal 1` to
`η.timeMarginal 0`. -/
theorem isKantorovichPotential_reverse {p : ℝ} (hp : 1 < p) {η : Measure C(I, X)}
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) η.endpointLaw =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1))
    {φ ψ : X → ℝ} (hkp : IsKantorovichPotential p (η.timeMarginal 0) (η.timeMarginal 1) φ ψ) :
    IsKantorovichPotential p (η.timeMarginal 1) (η.timeMarginal 0)
      (fun y ↦ (powerCTransform p (fun t ↦ (φ t : EReal)) y).toReal) φ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set φe : X → EReal := fun t ↦ (φ t : EReal)
  set φc : X → ℝ := fun y ↦ (powerCTransform p φe y).toReal
  have hcomm := TauCeti.wassersteinEDist_comm (X := X) measurable_edist (ENNReal.ofReal p)
    (η.timeMarginal 1) (η.timeMarginal 0)
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty C(I, X) := ⟨fun γ ↦ hX.elim (γ 0)⟩
    have hη0 : η = 0 := Measure.eq_zero_of_isEmpty η
    have hW0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) (0 : Measure X) 0 = 0 :=
      wassersteinEDist_self_of_measurable_edist (measurable_edist (α := X)) (ENNReal.ofReal p) 0
    refine ⟨fun y _ ↦ hX.elim y, Integrable.of_finite, Integrable.of_finite, ?_, ?_⟩
    · simp only [Measure.timeMarginal_def, hη0, Measure.map_zero, hW0]; exact ENNReal.zero_ne_top
    · simp only [Measure.timeMarginal_def, hη0, Measure.map_zero, hW0, integral_zero_measure,
        ENNReal.toReal_zero, Real.zero_rpow hp0.ne', zero_div, add_zero]
  have hfeas : ∀ y x, φc y + φ x ≤ powerCost p (y, x) := fun y x ↦ by
    have hfin := powerCTransform_ne_bot_ne_top_of_feasible hkp.1 y
    have hle := add_powerCTransform_le p φe x y
    rw [← EReal.coe_toReal hfin.2 hfin.1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    rw [add_comm, powerCost_symm]; exact hle
  have hae_eq_η : ∀ᵐ γ ∂η, φc (γ 1) = ψ (γ 1) :=
    (ae_mem_contactSet_of_isKantorovichPotential hp hopt hkp).mono fun γ hcs ↦ by
      dsimp only [φc]; rw [(contact_of_slackness hkp.1 hcs).1, EReal.toReal_coe]
  have hφc_meas : Measurable φc := (measurable_powerCTransform hp0.le φe).ereal_toReal
  have hψ_m : Integrable ψ (η.map fun γ ↦ γ 1) := by
    have h := hkp.2.2.1; rwa [Measure.timeMarginal_def] at h
  have hφc_int : Integrable φc (η.timeMarginal 1) := by
    rw [Measure.timeMarginal_def]
    exact (integrable_map_measure hφc_meas.aestronglyMeasurable
      (ContinuousMap.measurable_eval 1).aemeasurable).2
      ((hψ_m.comp_measurable (ContinuousMap.measurable_eval 1)).congr
        (hae_eq_η.mono fun _ h ↦ h.symm))
  have hφc_integral : ∫ y, φc y ∂(η.timeMarginal 1) = ∫ y, ψ y ∂(η.timeMarginal 1) := by
    rw [Measure.timeMarginal_def,
      integral_map (ContinuousMap.measurable_eval 1).aemeasurable hφc_meas.aestronglyMeasurable,
      integral_map (ContinuousMap.measurable_eval 1).aemeasurable hψ_m.1]
    exact integral_congr_ae hae_eq_η
  refine ⟨hfeas, hφc_int, hkp.2.1, hcomm ▸ hkp.2.2.2.1, ?_⟩
  rw [hcomm, hφc_integral, add_comm]; exact hkp.2.2.2.2

/-- Reverse intermediate-time symmetry (`μ^a`-a.e.): the reversed intermediate potential at
`1 - a` equals the negative of the forward intermediate potential at `a`, `η.timeMarginal a`-a.e. -/
theorem intermediatePotential_reverse_ae_eq_neg {p : ℝ} (hp : 1 < p)
    {η : Measure C(I, X)} (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X)
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) η.endpointLaw =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1))
    {φ ψ : X → ℝ} (hkp : IsKantorovichPotential p (η.timeMarginal 0) (η.timeMarginal 1) φ ψ)
    (a : I) :
    (∀ᵐ x ∂(η.timeMarginal a),
      intermediatePotential p (1 - (a : ℝ)) (powerCTransform p (fun t ↦ (φ t : EReal))) x =
        -intermediatePotential p (a : ℝ) (fun t ↦ (φ t : EReal)) x) ∧
    (∀ᵐ x ∂(η.timeMarginal a),
      (intermediatePotential p (1 - (a : ℝ))
        (powerCTransform p (fun t ↦ (φ t : EReal))) x).toReal =
        -(intermediatePotential p (a : ℝ) (fun t ↦ (φ t : EReal)) x).toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set φe : X → EReal := fun t ↦ (φ t : EReal)
  have hset : MeasurableSet {x : X |
      intermediatePotential p (1 - (a : ℝ)) (powerCTransform p φe) x =
        -intermediatePotential p (a : ℝ) φe x} :=
    measurableSet_eq_fun (measurable_intermediatePotential hp0.le (1 - (a : ℝ)) _)
      (measurable_intermediatePotential hp0.le (a : ℝ) φe).neg
  have hae_E : ∀ᵐ x ∂(η.timeMarginal a),
      intermediatePotential p (1 - (a : ℝ)) (powerCTransform p φe) x =
        -intermediatePotential p (a : ℝ) φe x := by
    rw [Measure.ae_timeMarginal_iff hset]
    filter_upwards [hη, ae_mem_contactSet_of_isKantorovichPotential hp hopt hkp] with γ hγ hcs
    obtain ⟨hxz, hzy⟩ := geodesic_dists hγ a
    exact intermediatePotential_reverse_eq_neg hp a.2.1 a.2.2 hxz hzy
      (contact_of_slackness hkp.1 hcs).2
  exact ⟨hae_E, hae_E.mono fun _ hx ↦ by rw [hx, EReal.toReal_neg_eq]⟩

/-- **Everywhere on `support` when continuous.** -/
theorem intermediatePotential_reverse_eqOn_support {p : ℝ} (hp : 1 < p)
    {η : Measure C(I, X)} (hη : ∀ᵐ γ ∂η, γ ∈ geodesicPaths X)
    (hopt : eLpNorm (fun z : X × X ↦ edist z.1 z.2) (ENNReal.ofReal p) η.endpointLaw =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (η.timeMarginal 0) (η.timeMarginal 1))
    {φ ψ : X → ℝ} (hkp : IsKantorovichPotential p (η.timeMarginal 0) (η.timeMarginal 1) φ ψ)
    (a : I)
    (hc₁ : Continuous (intermediatePotential p (1 - (a : ℝ))
      (powerCTransform p (fun t ↦ (φ t : EReal)))))
    (hc₂ : Continuous (intermediatePotential p (a : ℝ) (fun t ↦ (φ t : EReal)))) :
    ∀ x ∈ (η.timeMarginal a).support,
      intermediatePotential p (1 - (a : ℝ)) (powerCTransform p (fun t ↦ (φ t : EReal))) x =
        -intermediatePotential p (a : ℝ) (fun t ↦ (φ t : EReal)) x :=
  Measure.support_subset_of_isClosed (isClosed_eq hc₁ hc₂.neg)
    (intermediatePotential_reverse_ae_eq_neg hp hη hopt hkp a).1

end DynamicHelpers

end KantorovichPotential

/-! ### Concrete `[Nontrivial]` witnesses on `ℝ` -/

section ConcreteWitnesses

private theorem abs_rpow_two (r : ℝ) : |r| ^ (2 : ℝ) = r ^ 2 := by
  norm_cast; exact sq_abs r

/-- Explicit quadratic `c`-transform of a linear potential `x ↦ c * x` on `ℝ`. -/
theorem powerCTransform_two_mul_real (c y : ℝ) :
    powerCTransform 2 (fun x : ℝ ↦ ((c * x : ℝ) : EReal)) y =
      ((-c * y - c ^ 2 / 2 : ℝ) : EReal) := by
  rw [powerCTransform_apply]
  refine le_antisymm ((iInf_le _ (y + c)).trans_eq ?_) (le_iInf fun x ↦ ?_)
  · rw [powerCost_def, Real.dist_eq, show y + c - y = c by ring, abs_rpow_two, ← EReal.coe_sub]
    congr 1; ring
  · rw [powerCost_def, Real.dist_eq, abs_rpow_two, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (x - (y + c))]

/-- Explicit quadratic Hopf–Lax formula for an affine potential `y ↦ k * y + b` on `ℝ`. -/
theorem metricHopfLax_two_affine_real {a : ℝ} (ha : 0 ≤ a) (k b x : ℝ) :
    metricHopfLax 2 a (fun y : ℝ ↦ ((k * y + b : ℝ) : EReal)) x =
      ((k * x + b - a * k ^ 2 / 2 : ℝ) : EReal) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [metricHopfLax_zero]
  rw [metricHopfLax_of_pos ha']
  refine le_antisymm ((iInf_le _ (x - a * k)).trans_eq ?_) (le_iInf fun y ↦ ?_)
  · rw [Real.dist_eq, show x - (x - a * k) = a * k by ring, abs_rpow_two, ← EReal.coe_add]
    congr 1; simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; field_simp [ha'.ne']; ring
  · rw [Real.dist_eq, abs_rpow_two, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hnn : 0 ≤ (y - (x - a * k)) ^ 2 / (2 * a) := by positivity
    have hid : k * y + b + (x - y) ^ 2 / (2 * a) - (k * x + b - a * k ^ 2 / 2) =
        (y - (x - a * k)) ^ 2 / (2 * a) := by field_simp [ha'.ne']; ring
    linarith

/-- Explicit quadratic intermediate potential for `φ(x) = c * x` on `ℝ`. -/
theorem intermediatePotential_two_mul_real {a : ℝ} (ha1 : a ≤ 1) (c x : ℝ) :
    intermediatePotential 2 a (fun t : ℝ ↦ ((c * t : ℝ) : EReal)) x =
      ((c * x + a * c ^ 2 / 2 : ℝ) : EReal) := by
  have hneg : (fun y : ℝ ↦ -powerCTransform 2 (fun t : ℝ ↦ ((c * t : ℝ) : EReal)) y) =
      fun y : ℝ ↦ ((c * y + c ^ 2 / 2 : ℝ) : EReal) := by
    ext y; rw [powerCTransform_two_mul_real, ← EReal.coe_neg]; congr 1; ring
  rcases eq_or_lt_of_le ha1 with rfl | ha1'
  · rw [intermediatePotential_one, powerCTransform_two_mul_real, ← EReal.coe_neg]; congr 1; ring
  · rw [intermediatePotential_of_lt_one ha1', hneg,
      metricHopfLax_two_affine_real (sub_nonneg.2 ha1) c (c ^ 2 / 2) x]
    congr 1; ring

/-- Explicit reverse symmetry for `φ(x) = c * x` on `ℝ` and `a ∈ [0, 1]`. -/
theorem intermediatePotential_two_reverse_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (c z : ℝ) :
    intermediatePotential 2 (1 - a) (powerCTransform 2 (fun t : ℝ ↦ ((c * t : ℝ) : EReal))) z =
      -intermediatePotential 2 a (fun t : ℝ ↦ ((c * t : ℝ) : EReal)) z := by
  have hrev_c : powerCTransform 2 (powerCTransform 2 (fun t : ℝ ↦ ((c * t : ℝ) : EReal))) =
      fun t : ℝ ↦ ((c * t : ℝ) : EReal) := by
    ext t
    rw [show powerCTransform 2 (fun t : ℝ ↦ ((c * t : ℝ) : EReal)) =
        fun y : ℝ ↦ ((-c * y - c ^ 2 / 2 : ℝ) : EReal) from funext (powerCTransform_two_mul_real c),
      powerCTransform_apply]
    refine le_antisymm ((iInf_le _ (t - c)).trans_eq ?_) (le_iInf fun y ↦ ?_)
    · rw [powerCost_def, Real.dist_eq, show t - c - t = -c by ring, abs_neg, abs_rpow_two,
        ← EReal.coe_sub]
      congr 1; ring
    · rw [powerCost_def, Real.dist_eq, abs_rpow_two, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (y - (t - c))]
  rw [intermediatePotential_two_mul_real ha1 c z, ← EReal.coe_neg]
  rcases eq_or_lt_of_le ha0 with rfl | ha0'
  · rw [sub_zero, intermediatePotential_one, hrev_c, ← EReal.coe_neg]; congr 1; ring
  · have hneg : (fun y : ℝ ↦
        -powerCTransform 2 (powerCTransform 2 (fun t : ℝ ↦ ((c * t : ℝ) : EReal))) y) =
        fun y : ℝ ↦ ((-c * y + 0 : ℝ) : EReal) := by
      ext y; rw [hrev_c, ← EReal.coe_neg]; congr 1; ring
    rw [intermediatePotential_of_lt_one (by linarith), hneg, sub_sub_cancel,
      metricHopfLax_two_affine_real ha0 (-c) 0 z]
    congr 1; ring

/-- **Positive concrete witness on `ℝ` (`p = 2`, `φ(x) = -2 * x`, `x = 0`, `y = 2`).** -/
theorem witness_real_quadratic_positive (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let φ : ℝ → EReal := fun t ↦ ((-2 * t : ℝ) : EReal)
    ((0 : ℝ), (2 : ℝ)) ∈ TauCeti.contactSet (powerCost 2) φ (powerCTransform 2 φ) ∧
      intermediatePotential 2 a φ (2 * a) = ((-2 * a : ℝ) : EReal) ∧
      (((1 - a) : ℝ) : EReal) * intermediatePotential 2 a φ (2 * a) +
          (((1 - a) : ℝ) : EReal) * powerCTransform 2 φ 2 = (powerCost 2 (2 * a, 2) : EReal) ∧
      intermediatePotential 2 (1 - a) (powerCTransform 2 φ) (2 * a) =
        -intermediatePotential 2 a φ (2 * a) ∧
      IsKantorovichPotential 2 (Measure.dirac (0 : ℝ)) (Measure.dirac (2 : ℝ))
        (fun x ↦ -2 * x) (fun y ↦ 2 * y - 2) := by
  intro φ
  have hct : powerCTransform 2 φ 2 = ((2 : ℝ) : EReal) := by
    rw [show φ = fun t : ℝ ↦ (((-2 : ℝ) * t : ℝ) : EReal) from rfl, powerCTransform_two_mul_real]
    congr 1; norm_num
  have hip : intermediatePotential 2 a φ (2 * a) = ((-2 * a : ℝ) : EReal) := by
    rw [show φ = fun t : ℝ ↦ (((-2 : ℝ) * t : ℝ) : EReal) from rfl,
      intermediatePotential_two_mul_real ha1.le (-2) (2 * a)]
    congr 1; ring
  have hW := TauCeti.wassersteinEDist_dirac_dirac (p := ENNReal.ofReal 2) (by norm_num) (0 : ℝ) 2
  refine ⟨?_, hip, ?_, intermediatePotential_two_reverse_real ha0 ha1.le (-2) (2 * a), ?_⟩
  · rw [TauCeti.mk_mem_contactSet_iff, hct, powerCost_def, Real.dist_eq, abs_rpow_two]
    dsimp only [φ]; rw [← EReal.coe_add]; congr 1; norm_num
  · rw [hip, hct, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff,
      powerCost_def, Real.dist_eq, abs_rpow_two]; ring
  · refine ⟨fun x y ↦ ?_, integrable_dirac (by simp), integrable_dirac (by simp),
        hW ▸ edist_ne_top 0 2, ?_⟩
    · rw [powerCost_def, Real.dist_eq, abs_rpow_two]; nlinarith [sq_nonneg (x - y + 2)]
    · rw [hW, edist_dist, ENNReal.toReal_ofReal dist_nonneg, integral_dirac, integral_dirac,
        Real.dist_eq]
      norm_num

/-- **Negative witness (off-geodesic strict inequality).** At `z = 0 ≠ 1`, `(1/2) φ^{1/2}(0) +
(1/2) φ^c(2) = 3/2 < 2 = c_2(0, 2)`. -/
theorem witness_real_quadratic_off_geodesic :
    let φ : ℝ → EReal := fun t ↦ ((-2 * t : ℝ) : EReal)
    ((1 / 2 : ℝ) : EReal) * intermediatePotential 2 (1 / 2) φ 0 +
        ((1 / 2 : ℝ) : EReal) * powerCTransform 2 φ 2 <
      (powerCost 2 ((0 : ℝ), 2) : EReal) := by
  intro φ
  have hip : intermediatePotential 2 (1 / 2) φ 0 = ((1 : ℝ) : EReal) := by
    rw [show φ = fun t : ℝ ↦ (((-2 : ℝ) * t : ℝ) : EReal) from rfl,
      intermediatePotential_two_mul_real (by norm_num) (-2) 0]
    congr 1; norm_num
  have hct : powerCTransform 2 φ 2 = ((2 : ℝ) : EReal) := by
    rw [show φ = fun t : ℝ ↦ (((-2 : ℝ) * t : ℝ) : EReal) from rfl, powerCTransform_two_mul_real]
    congr 1; norm_num
  rw [hip, hct, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff,
    powerCost_def, Real.dist_eq, abs_rpow_two]
  norm_num

/-- **Negative witness (suboptimal feasible pair).** `(0, 0)` fails `IsKantorovichPotential`
between `dirac 0` and `dirac 2`. -/
theorem witness_not_isKantorovichPotential_zero :
    ¬ IsKantorovichPotential 2 (Measure.dirac (0 : ℝ)) (Measure.dirac (2 : ℝ)) 0 0 := by
  intro h
  have hW := TauCeti.wassersteinEDist_dirac_dirac (p := ENNReal.ofReal 2) (by norm_num) (0 : ℝ) 2
  have heq := h.2.2.2.2
  rw [hW, edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at heq; norm_num at heq

/-- **Negative witness (infinite Wasserstein distance guard).** Unequal masses `(dirac 0, 0)` have
`W_2 = ⊤`, rejected by the `≠ ⊤` guard in `IsKantorovichPotential`. -/
theorem witness_not_isKantorovichPotential_unequal_mass :
    ¬ IsKantorovichPotential 2 (Measure.dirac (0 : ℝ)) (0 : Measure ℝ) 0 0 := by
  intro h
  have htop : TauCeti.wassersteinEDist (ENNReal.ofReal 2) (Measure.dirac (0 : ℝ)) 0 = ⊤ := by
    rw [TauCeti.wassersteinEDist_eq_top_iff]; intro π hπ
    have hm1 : π univ = 1 := by
      have hm := congrArg (fun m : Measure ℝ ↦ m univ) hπ.fst_eq
      simpa [Measure.fst_apply] using hm
    have hm2 : π univ = 0 := by
      have hm := congrArg (fun m : Measure ℝ ↦ m univ) hπ.snd_eq
      simpa [Measure.snd_apply] using hm
    exact (one_ne_zero (hm1.symm.trans hm2)).elim
  exact h.2.2.2.1 htop

/-- **Negative witnesses (strict Young and scaling inequalities).** -/
theorem witness_strict_young_and_scaling :
    (1 : ℝ) * 2 < powerLagrange 2 1 + powerLagrange 2 2 ∧
      ((0 : ℝ) + 2) ^ (2 : ℝ) <
        (0 : ℝ) ^ (2 : ℝ) / (1 / 2 : ℝ) ^ (2 - 1 : ℝ) +
          (2 : ℝ) ^ (2 : ℝ) / (1 - 1 / 2 : ℝ) ^ (2 - 1 : ℝ) :=
  ⟨by rw [powerLagrange_two, powerLagrange_two]; norm_num, by norm_num⟩

end ConcreteWitnesses

end TauCeti

end
