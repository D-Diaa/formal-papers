module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicB1Extension
public import PaperLib.Analysis.Complex.BekolleBonami.RubioDeFrancia
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicFactorization
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicOscillation

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Core $1 < p \le 2$ Constructive Dyadic Extension

This module implements the core $1 < p \le 2$ constructive dyadic $B_p$ extension operator
`Complex.dyadicPowerExtCore` via Rubio de Francia dualization (`Complex.rfSeries`) and
Coifman–Rochberg maximal powers, together with its quantitative $B_p$ characteristic bound,
pointwise dyadic bounded hyperbolic oscillation bound, origin bounds, and joint $(\alpha, z)$
measurability. It is re-exported and dualized to all $1 < p < \infty$ in
`PaperLib.Analysis.Complex.BekolleBonami.DyadicExtension`.

## Main declarations

* `Complex.dyadicPowerExtCore`, `Complex.measurable_dyadicPowerExtCore_prod`: constructive
  $1 < p \le 2$ extension operator and joint $(\alpha, z)$-measurability.
* `Complex.dyadicPowerExtCoreCharBound`, `Complex.dyadicPowerExtCoreOscBound`,
  `Complex.dyadicPowerExtCoreZeroLower`, `Complex.dyadicPowerExtCoreZeroUpper`,
  `Complex.dyadicPowerExtCore_extension`: quantitative $B_p$, pointwise oscillation, and origin
  bounds for `dyadicPowerExtCore`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

private lemma ennreal_rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {r : ℝ} (hr : r ≤ 0) (hab : a ≤ b) :
    b ^ r ≤ a ^ r := by
  calc b ^ r = (b ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
    _ ≤ (a ^ (-r))⁻¹ := ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hr))
    _ = a ^ r := by rw [← ENNReal.rpow_neg, neg_neg]

private lemma ennreal_le_mul_inv_of_mul_le {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (h : a * c ≤ b) : a ≤ b * c⁻¹ := by
  calc a = c⁻¹ * (a * c) := by
        rw [mul_comm a c, ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * b := mul_le_mul_right h c⁻¹
    _ = b * c⁻¹ := mul_comm _ _

private lemma measurable_rfSeries {α : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (p q : ℝ)
    {w : ℂ → ℝ≥0∞} (hw : Measurable w) : Measurable (rfSeries α Ω p q w) := by
  have hm := measurable_rfSeries_prod
    (Ω := fun _ : ℝ ↦ Ω) (hΩ.preimage measurable_snd) p q
    (w := fun _ : ℝ ↦ w) (hw.comp measurable_snd)
  have heq : rfSeries α Ω p q w =
      (fun x : ℝ × ℂ ↦ rfSeries x.1 ((fun _ : ℝ ↦ Ω) x.1) p q ((fun _ : ℝ ↦ w) x.1) x.2) ∘
        (fun z : ℂ ↦ (α, z)) := by
    ext z; rfl
  rw [heq]
  exact hm.comp (measurable_const.prodMk measurable_id)

/-- Core constructive $1 < p \le 2$ dyadic extension operator, agreeing with `w` on `Ω` and given
outside `Ω` by Coifman–Rochberg maximal powers applied to the Rubio de Francia series `rfSeries`. -/
noncomputable def dyadicPowerExtCore (α : ℝ) (Ω : Set ℂ) (p q : ℝ)
    (w : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  @ite _ (z ∈ Ω) (Classical.propDecidable _) (w z) <|
    let R := rfSeries α Ω p q w
    let δ := (3 * q + 1) / (4 * q)
    let γ := 2 * (q + 1) / (3 * q + 1)
    let m1 := dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
      (Ω.indicator (fun u ↦ R u * w u ^ (δ * q / p))) z
    let m2 := dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
      (Ω.indicator (fun u ↦ R u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p)))) z
    (m1 ^ γ * (m2 ^ γ) ^ (1 - p)) ^ (1 / ((q + 1) / 2))

/-- Definitional unfolding of `dyadicPowerExtCore`. -/
lemma dyadicPowerExtCore_def (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) :
    dyadicPowerExtCore α Ω p q w = fun z ↦
      @ite _ (z ∈ Ω) (Classical.propDecidable _) (w z)
        ((dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator fun u ↦ rfSeries α Ω p q w u *
            w u ^ ((3 * q + 1) / (4 * q) * q / p)) z ^ (2 * (q + 1) / (3 * q + 1)) *
          (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator fun u ↦
            rfSeries α Ω p q w u ^ (1 / (p - 1)) * w u ^ (-((3 * q + 1) / (4 * q) * q / p))) z ^
            (2 * (q + 1) / (3 * q + 1))) ^ (1 - p)) ^ (1 / ((q + 1) / 2))) := rfl

/-- Pointwise evaluation formula for `dyadicPowerExtCore`. -/
lemma dyadicPowerExtCore_apply (α : ℝ) (Ω : Set ℂ) (p q : ℝ) (w : ℂ → ℝ≥0∞) (z : ℂ) :
    dyadicPowerExtCore α Ω p q w z =
      @ite _ (z ∈ Ω) (Classical.propDecidable _) (w z)
        ((dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator fun u ↦ rfSeries α Ω p q w u *
            w u ^ ((3 * q + 1) / (4 * q) * q / p)) z ^ (2 * (q + 1) / (3 * q + 1)) *
          (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator fun u ↦
            rfSeries α Ω p q w u ^ (1 / (p - 1)) * w u ^ (-((3 * q + 1) / (4 * q) * q / p))) z ^
            (2 * (q + 1) / (3 * q + 1))) ^ (1 - p)) ^ (1 / ((q + 1) / 2))) := rfl

@[simp, grind =]
lemma dyadicPowerExtCore_of_mem {α : ℝ} {Ω : Set ℂ} {p q : ℝ}
    {w : ℂ → ℝ≥0∞} {z : ℂ} (hz : z ∈ Ω) :
    dyadicPowerExtCore α Ω p q w z = w z := by
  simp [dyadicPowerExtCore_apply, hz]

@[simp, grind =]
lemma dyadicPowerExtCore_of_notMem {α : ℝ} {Ω : Set ℂ} {p q : ℝ}
    {w : ℂ → ℝ≥0∞} {z : ℂ} (hz : z ∉ Ω) :
    dyadicPowerExtCore α Ω p q w z =
      (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator fun u ↦ rfSeries α Ω p q w u *
          w u ^ ((3 * q + 1) / (4 * q) * q / p)) z ^ (2 * (q + 1) / (3 * q + 1)) *
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator fun u ↦
          rfSeries α Ω p q w u ^ (1 / (p - 1)) * w u ^ (-((3 * q + 1) / (4 * q) * q / p))) z ^
          (2 * (q + 1) / (3 * q + 1))) ^ (1 - p)) ^ (1 / ((q + 1) / 2)) := by
  simp [dyadicPowerExtCore_apply, hz]

/-- Joint measurability of `dyadicPowerExtCore` in `(α, z)` for a parameterized family. -/
lemma measurable_dyadicPowerExtCore_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1}) (p q : ℝ)
    {w : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun x : ℝ × ℂ ↦ dyadicPowerExtCore x.1 (Ω x.1) p q (w x.1) x.2) := by
  let D : Set (ℝ × ℂ) := {x : ℝ × ℂ | x.2 ∈ Ω x.1}
  let δ := (3 * q + 1) / (4 * q)
  let γ := 2 * (q + 1) / (3 * q + 1)
  have hR := measurable_rfSeries_prod hΩ p q hw
  have hf1 : Measurable (Function.uncurry fun α u ↦
      rfSeries α (Ω α) p q (w α) u * w α u ^ (δ * q / p)) :=
    hR.mul (hw.pow_const _)
  have hf2 : Measurable (Function.uncurry fun α u ↦
      rfSeries α (Ω α) p q (w α) u ^ (1 / (p - 1)) * w α u ^ (-(δ * q / p))) :=
    (hR.pow_const _).mul (hw.pow_const _)
  have hm1 := measurable_dyadicBekolleBonamiMaximal_ball_indicator_prod hΩ hf1
  have hm2 := measurable_dyadicBekolleBonamiMaximal_ball_indicator_prod hΩ hf2
  have hout : Measurable (fun x : ℝ × ℂ ↦
      (dyadicBekolleBonamiMaximal x.1 (ball (0 : ℂ) 1)
          ((Ω x.1).indicator (fun u ↦ rfSeries x.1 (Ω x.1) p q (w x.1) u *
            w x.1 u ^ (δ * q / p))) x.2 ^ γ *
        (dyadicBekolleBonamiMaximal x.1 (ball (0 : ℂ) 1)
          ((Ω x.1).indicator (fun u ↦ rfSeries x.1 (Ω x.1) p q (w x.1) u ^ (1 / (p - 1)) *
            w x.1 u ^ (-(δ * q / p)))) x.2 ^ γ) ^ (1 - p)) ^ (1 / ((q + 1) / 2))) :=
    ((hm1.pow_const γ).mul ((hm2.pow_const γ).pow_const (1 - p))).pow_const _
  have hsum : Measurable (D.indicator (Function.uncurry w) +
      Dᶜ.indicator (fun x : ℝ × ℂ ↦
        (dyadicBekolleBonamiMaximal x.1 (ball (0 : ℂ) 1)
            ((Ω x.1).indicator (fun u ↦ rfSeries x.1 (Ω x.1) p q (w x.1) u *
              w x.1 u ^ (δ * q / p))) x.2 ^ γ *
          (dyadicBekolleBonamiMaximal x.1 (ball (0 : ℂ) 1)
            ((Ω x.1).indicator (fun u ↦ rfSeries x.1 (Ω x.1) p q (w x.1) u ^ (1 / (p - 1)) *
              w x.1 u ^ (-(δ * q / p)))) x.2 ^ γ) ^ (1 - p)) ^ (1 / ((q + 1) / 2)))) :=
    (hw.indicator hΩ).add (hout.indicator hΩ.compl)
  have heq : (fun x : ℝ × ℂ ↦ dyadicPowerExtCore x.1 (Ω x.1) p q (w x.1) x.2) =
      D.indicator (Function.uncurry w) +
      Dᶜ.indicator (fun x : ℝ × ℂ ↦
        (dyadicBekolleBonamiMaximal x.1 (ball (0 : ℂ) 1)
            ((Ω x.1).indicator (fun u ↦ rfSeries x.1 (Ω x.1) p q (w x.1) u *
              w x.1 u ^ (δ * q / p))) x.2 ^ γ *
          (dyadicBekolleBonamiMaximal x.1 (ball (0 : ℂ) 1)
            ((Ω x.1).indicator (fun u ↦ rfSeries x.1 (Ω x.1) p q (w x.1) u ^ (1 / (p - 1)) *
              w x.1 u ^ (-(δ * q / p)))) x.2 ^ γ) ^ (1 - p)) ^ (1 / ((q + 1) / 2))) := by
    ext ⟨α, z⟩
    simp only [Pi.add_apply]
    by_cases hz : z ∈ Ω α
    · rw [dyadicPowerExtCore_of_mem hz, Set.indicator_of_mem (show (α, z) ∈ D from hz),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show (α, z) ∈ D from hz)),
        add_zero]; rfl
    · rw [dyadicPowerExtCore_of_notMem hz, Set.indicator_of_notMem (show (α, z) ∉ D from hz),
        Set.indicator_of_mem (Set.mem_compl (show (α, z) ∉ D from hz)), zero_add]
  rwa [heq]

/-- Explicit `B_p` characteristic upper bound for `dyadicPowerExtCore` (`1 < p ≤ 2`). -/
noncomputable def dyadicPowerExtCoreCharBound (p q B L_w : ℝ) : ℝ :=
  let B_op := rfConstReal p q B
  let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
  let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
  (C_core / c_core) ^ p * (4 * q / (q - 1)) ^ (2 * p / (q + 1))

/-- Definitional unfolding of `dyadicPowerExtCoreCharBound`. -/
lemma dyadicPowerExtCoreCharBound_def (p q B L_w : ℝ) :
    dyadicPowerExtCoreCharBound p q B L_w =
      let B_op := rfConstReal p q B
      let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
      let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
      (C_core / c_core) ^ p * (4 * q / (q - 1)) ^ (2 * p / (q + 1)) := rfl

lemma dyadicPowerExtCoreCharBound_nonneg {p q : ℝ} (hq : 1 < q) (B L_w : ℝ) :
    0 ≤ dyadicPowerExtCoreCharBound p q B L_w := by
  dsimp [dyadicPowerExtCoreCharBound]
  have hBop : 1 ≤ rfConstReal p q B := one_le_rfConstReal p q B
  have hC : 1 ≤ max 1 ((2 * rfConstReal p q B * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) *
      Real.exp L_w) := le_max_left _ _
  have hc : 0 < (8 * rfConstReal p q B) ^ (-(4 / (3 * q + 1))) *
      Real.exp (-(2 / p) * L_w) := by positivity
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hC) hc.le) _) (by positivity)

/-- Explicit dyadic oscillation bound for `dyadicPowerExtCore` (`1 < p ≤ 2`). -/
noncomputable def dyadicPowerExtCoreOscBound (p q B L_w : ℝ) : ℝ :=
  let B_op := rfConstReal p q B
  let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
  let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
  2 * Real.log ((C_core / c_core) * (4 : ℝ) ^ (4 * p / (3 * q + 1)))

/-- Definitional unfolding of `dyadicPowerExtCoreOscBound`. -/
lemma dyadicPowerExtCoreOscBound_def (p q B L_w : ℝ) :
    dyadicPowerExtCoreOscBound p q B L_w =
      let B_op := rfConstReal p q B
      let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
      let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
      2 * Real.log ((C_core / c_core) * (4 : ℝ) ^ (4 * p / (3 * q + 1))) := rfl

/-- Explicit `z = 0` lower constant (multiplying `(∫_Ω w^q)^(1/q)`) for `dyadicPowerExtCore`. -/
noncomputable def dyadicPowerExtCoreZeroLower (p q B L_w A : ℝ) : ℝ :=
  let δ := (3 * q + 1) / (4 * q)
  let B_op := rfConstReal p q B
  let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
  let eA := (1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p * (4 / (3 * q + 1))
  C_core⁻¹ * ((2 : ℝ) ^ (-(4 / (3 * q + 1))) * B ^ (-(1 / q)) * A ^ eA)

/-- Definitional unfolding of `dyadicPowerExtCoreZeroLower`. -/
lemma dyadicPowerExtCoreZeroLower_def (p q B L_w A : ℝ) :
    dyadicPowerExtCoreZeroLower p q B L_w A =
      let δ := (3 * q + 1) / (4 * q)
      let B_op := rfConstReal p q B
      let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
      let eA := (1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p * (4 / (3 * q + 1))
      C_core⁻¹ * ((2 : ℝ) ^ (-(4 / (3 * q + 1))) * B ^ (-(1 / q)) * A ^ eA) := rfl

lemma dyadicPowerExtCoreZeroLower_pos {B A : ℝ} (p q : ℝ)
    (hB : 0 < B) (hA : 0 < A) (L_w : ℝ) :
    0 < dyadicPowerExtCoreZeroLower p q B L_w A := by
  dsimp [dyadicPowerExtCoreZeroLower]
  have hC : 1 ≤ max 1 ((2 * rfConstReal p q B * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) *
      Real.exp L_w) := le_max_left _ _
  positivity

/-- Explicit `z = 0` upper constant (multiplying `(∫_Ω w^q)^(1/q)`) for `dyadicPowerExtCore`. -/
noncomputable def dyadicPowerExtCoreZeroUpper (p q B L_w A : ℝ) : ℝ :=
  let δ := (3 * q + 1) / (4 * q)
  let B_op := rfConstReal p q B
  let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
  let eA := ((2 - p) - δ) * (4 / (3 * q + 1))
  c_core⁻¹ * ((2 : ℝ) ^ (4 / (3 * q + 1)) * A ^ eA)

/-- Definitional unfolding of `dyadicPowerExtCoreZeroUpper`. -/
lemma dyadicPowerExtCoreZeroUpper_def (p q B L_w A : ℝ) :
    dyadicPowerExtCoreZeroUpper p q B L_w A =
      let δ := (3 * q + 1) / (4 * q)
      let B_op := rfConstReal p q B
      let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
      let eA := ((2 - p) - δ) * (4 / (3 * q + 1))
      c_core⁻¹ * ((2 : ℝ) ^ (4 / (3 * q + 1)) * A ^ eA) := rfl

lemma dyadicPowerExtCoreZeroUpper_pos {A : ℝ} (p q : ℝ) (hA : 0 < A) (B L_w : ℝ) :
    0 < dyadicPowerExtCoreZeroUpper p q B L_w A := by
  dsimp [dyadicPowerExtCoreZeroUpper]
  have hBop : 1 ≤ rfConstReal p q B := one_le_rfConstReal p q B
  have hc : 0 < (8 * rfConstReal p q B) ^ (-(4 / (3 * q + 1))) *
      Real.exp (-(2 / p) * L_w) := by positivity
  positivity

private lemma dyadicPowerExtCore_integrals_pos_lt_top {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) (hΩ_pos : 0 < diskArea Ω)
    {p q L_w B : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_Bp : IsDyadicBekolleBonamiBp α Ω p (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiChar α Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let δ := (3 * q + 1) / (4 * q)
    let R := rfSeries α Ω p q w
    let f₁ := fun u ↦ R u * w u ^ (δ * q / p)
    let f₂ := fun u ↦ R u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
    let m1 := fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f₁) z
    let m2 := fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f₂) z
    let I_w := ∫⁻ u in Ω, w u ^ q ∂diskArea
    (∫⁻ u in Ω, f₁ u ∂diskArea ≤
        ENNReal.ofReal 2 * diskArea Ω ^ (1 - δ / p) * I_w ^ (δ / p)) ∧
      (∫⁻ u in Ω, f₂ u ∂diskArea ≤
        ENNReal.ofReal (2 ^ (1 / (p - 1)) * B ^ (δ / p)) *
          diskArea Ω ^ (1 / p + (1 - δ) * (p - 1) / p) * I_w ^ (-(δ / p))) ∧
      (diskArea Ω ^ (1 + δ * (p - 1) / p) * ENNReal.ofReal (B ^ (-(δ / p))) * I_w ^ (δ / p) ≤
        ∫⁻ u in Ω, f₁ u ∂diskArea) ∧
      (diskArea Ω ^ (1 + δ / p) * I_w ^ (-(δ / p)) ≤ ∫⁻ u in Ω, f₂ u ∂diskArea) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < m1 z ∧ m1 z < ∞) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < m2 z ∧ m2 z < ∞) := by
  intro δ R f₁ f₂ m1 m2 I_w
  let σ : ℂ → ℝ≥0∞ := fun u ↦ (w u ^ q) ^ (-1 / (p - 1))
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hΩ_ne_top : diskArea Ω ≠ ∞ := measure_ne_top diskArea Ω
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hB0 : 0 < B :=
    dyadicBekolleBonamiBp_B_pos hΩ_meas hΩ_sub hΩ_pos hw_Bp (hw_meas.pow_const q) hB
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨hR_pt, _, hR_int, _⟩ :=
    rfSeries_props hΩ hΩ_pos hp hp2 hq hw_meas hw_osc hw_Bp hB
  have hR_meas : Measurable R := measurable_rfSeries hΩ_meas p q hw_meas
  have hf₁_meas : Measurable f₁ := hR_meas.mul (hw_meas.pow_const _)
  have hf₂_meas : Measurable f₂ := (hR_meas.pow_const _).mul (hw_meas.pow_const _)
  have hI_w_fin : I_w < ∞ := (isDyadicBekolleBonamiBp_iff.mp hw_Bp).2.2.1
  have hw_ae_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞ :=
    (ae_restrict_mem hΩ_meas).mono fun u hu ↦
      (hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩
  have hI_w_pos : 0 < I_w :=
    setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos (hw_meas.pow_const q)
      (hw_ae_pos.mono fun _ h ↦ ENNReal.rpow_pos h.1 h.2.ne)
  let p' := p / (p - 1)
  have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
  have hconj_pp' : p'.HolderConjugate p := Real.holderConjugate_iff.mpr ⟨hp', by
    dsimp [p']; field_simp; ring⟩
  have hconj_δ : (1 / δ).HolderConjugate (1 / (1 - δ)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div hδ0).mpr (by linarith), by
      have : (0 : ℝ) < 1 - δ := sub_pos.mpr hδ1; field_simp; ring⟩
  have hpow_wq_δ : ∫⁻ u in Ω, w u ^ (δ * q) ∂diskArea ≤
      I_w ^ δ * diskArea Ω ^ (1 - δ) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj_δ
      ((hw_meas.pow_const q).pow_const δ).aemeasurable
      (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (diskArea.restrict Ω))
    simp only [Pi.mul_apply, mul_one, one_div_one_div, ENNReal.one_rpow, setLIntegral_one,
      ← ENNReal.rpow_mul] at h1
    have hrhs : (∫⁻ a in Ω, w a ^ (q * δ * (1 / δ)) ∂diskArea) = I_w :=
      setLIntegral_congr_fun hΩ_meas fun u _ ↦ by
        rw [mul_assoc, mul_one_div_cancel hδ0.ne', mul_one]
    rw [hrhs] at h1
    refine (setLIntegral_congr_fun hΩ_meas fun u _ ↦ ?_).trans_le h1
    rw [mul_comm δ q]
  have hm1_zero_hi : ∫⁻ u in Ω, f₁ u ∂diskArea ≤
      ENNReal.ofReal 2 * diskArea Ω ^ (1 - δ / p) * I_w ^ (δ / p) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj_pp'
      hR_meas.aemeasurable (hw_meas.pow_const (δ * q / p)).aemeasurable
    have hpow_wq : (∫⁻ u in Ω, (w u ^ (δ * q / p)) ^ p ∂diskArea) ^ (1 / p) ≤
        I_w ^ (δ / p) * diskArea Ω ^ ((1 - δ) / p) := by
      have heq : (fun u ↦ (w u ^ (δ * q / p)) ^ p) = fun u ↦ w u ^ (δ * q) := by
        ext u; rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne']
      rw [heq]
      calc (∫⁻ u in Ω, w u ^ (δ * q) ∂diskArea) ^ (1 / p)
          ≤ (I_w ^ δ * diskArea Ω ^ (1 - δ)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hpow_wq_δ (by positivity)
        _ = I_w ^ (δ / p) * diskArea Ω ^ ((1 - δ) / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, mul_one_div, mul_one_div]
    have hR_int' : (∫⁻ u in Ω, R u ^ p' ∂diskArea) ^ (1 / p') ≤
        ENNReal.ofReal 2 * diskArea Ω ^ ((p - 1) / p) := by
      simpa only [show 1 / p' = (p - 1) / p by dsimp [p']; field_simp] using hR_int
    have hexp_sum : (p - 1) / p + (1 - δ) / p = 1 - δ / p := by field_simp; ring
    calc ∫⁻ u in Ω, f₁ u ∂diskArea
        ≤ (∫⁻ u in Ω, R u ^ p' ∂diskArea) ^ (1 / p') *
            (∫⁻ u in Ω, (w u ^ (δ * q / p)) ^ p ∂diskArea) ^ (1 / p) := h1
      _ ≤ (ENNReal.ofReal 2 * diskArea Ω ^ ((p - 1) / p)) *
            (I_w ^ (δ / p) * diskArea Ω ^ ((1 - δ) / p)) := mul_le_mul' hR_int' hpow_wq
      _ = ENNReal.ofReal 2 * (diskArea Ω ^ ((p - 1) / p) * diskArea Ω ^ ((1 - δ) / p)) *
            I_w ^ (δ / p) := by ring
      _ = ENNReal.ofReal 2 * diskArea Ω ^ (1 - δ / p) * I_w ^ (δ / p) := by
          rw [← ENNReal.rpow_add _ _ hΩ_pos.ne' hΩ_ne_top, hexp_sum]
  have hσ_meas : Measurable σ := (hw_meas.pow_const q).pow_const _
  have hσ_dual : I_w * (∫⁻ u in Ω, σ u ∂diskArea) ^ (p - 1) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hB
    rw [dyadicBekolleBonamiChar_def]
    refine le_iSup₂_of_le 0 0 (le_iSup_of_le one_pos ?_)
    rw [dyadicSquare_zero_zero, Set.inter_eq_right.mpr hΩ_sub, diskArea_ball, inv_one,
      one_mul, one_mul]
  have hσ_int_le : (∫⁻ u in Ω, σ u ∂diskArea) ^ (p - 1) ≤ ENNReal.ofReal B * I_w⁻¹ := by
    rw [mul_comm] at hσ_dual
    exact ennreal_le_mul_inv_of_mul_le hI_w_pos.ne' hI_w_fin.ne hσ_dual
  have hσ_pos : 0 < ∫⁻ u in Ω, σ u ∂diskArea :=
    setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos hσ_meas
      (hw_ae_pos.mono fun _ h ↦ ENNReal.rpow_pos (ENNReal.rpow_pos h.1 h.2.ne)
        (ENNReal.rpow_lt_top_of_nonneg hq0.le h.2.ne).ne)
  have hσ_fin : ∫⁻ u in Ω, σ u ∂diskArea < ∞ :=
    (isDyadicBekolleBonamiBp_iff.mp
      (hw_Bp.dual_general hΩ_meas hΩ_sub hΩ_pos (hw_meas.pow_const q))).2.2.1
  have hm2_zero_hi : ∫⁻ u in Ω, f₂ u ∂diskArea ≤
      ENNReal.ofReal (2 ^ (1 / (p - 1)) * B ^ (δ / p)) *
        diskArea Ω ^ (1 / p + (1 - δ) * (p - 1) / p) * I_w ^ (-(δ / p)) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj_pp'.symm
      (hR_meas.pow_const (1 / (p - 1))).aemeasurable (hw_meas.pow_const (-(δ * q / p))).aemeasurable
    have hR_p : (∫⁻ u in Ω, (R u ^ (1 / (p - 1))) ^ p ∂diskArea) ^ (1 / p) ≤
        ENNReal.ofReal (2 ^ (1 / (p - 1))) * diskArea Ω ^ (1 / p) := by
      have heq : (fun u ↦ (R u ^ (1 / (p - 1))) ^ p) = fun u ↦ R u ^ p' := by
        ext u; rw [← ENNReal.rpow_mul, show (1 / (p - 1)) * p = p' by dsimp [p']; ring]
      rw [heq]
      have hr := ENNReal.rpow_le_rpow hR_int (by positivity : 0 ≤ 1 / (p - 1))
      rw [← ENNReal.rpow_mul, show ((p - 1) / p) * (1 / (p - 1)) = 1 / p by field_simp,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show ((p - 1) / p) * (1 / (p - 1)) = 1 / p by field_simp,
        ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hr
      exact hr
    have hpow_σ_δ : ∫⁻ u in Ω, (w u ^ (-(δ * q / p))) ^ p' ∂diskArea ≤
        (∫⁻ u in Ω, σ u ∂diskArea) ^ δ * diskArea Ω ^ (1 - δ) := by
      have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj_δ
        (hσ_meas.pow_const δ).aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : ℂ ↦ (1 : ℝ≥0∞)) (diskArea.restrict Ω))
      simp only [Pi.mul_apply, mul_one, one_div_one_div, ENNReal.one_rpow, setLIntegral_one,
        ← ENNReal.rpow_mul] at h2
      have hσ_eq : (∫⁻ a in Ω, σ a ^ (δ * (1 / δ)) ∂diskArea) = ∫⁻ u in Ω, σ u ∂diskArea :=
        setLIntegral_congr_fun hΩ_meas fun u _ ↦ by
          rw [mul_one_div_cancel hδ0.ne', ENNReal.rpow_one]
      rw [hσ_eq] at h2
      refine (setLIntegral_congr_fun hΩ_meas fun u _ ↦ ?_).trans_le h2
      dsimp [σ]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      dsimp [p']; field_simp
    have hw_p' : (∫⁻ u in Ω, (w u ^ (-(δ * q / p))) ^ p' ∂diskArea) ^ (1 / p') ≤
        ENNReal.ofReal (B ^ (δ / p)) * I_w ^ (-(δ / p)) *
          diskArea Ω ^ ((1 - δ) * (p - 1) / p) := by
      have hsub1 := ENNReal.rpow_le_rpow hpow_σ_δ (by positivity : 0 ≤ 1 / p')
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul, show δ * (1 / p') = (p - 1) * (δ / p) by dsimp [p']; field_simp,
        show (1 - δ) * (1 / p') = (1 - δ) * (p - 1) / p by dsimp [p']; field_simp] at hsub1
      have hsub2 := ENNReal.rpow_le_rpow hσ_int_le (by positivity : 0 ≤ δ / p)
      rw [← ENNReal.rpow_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos hB0, ← ENNReal.rpow_neg_one I_w,
        ← ENNReal.rpow_mul, neg_one_mul] at hsub2
      exact hsub1.trans (mul_le_mul_left hsub2 _)
    calc ∫⁻ u in Ω, f₂ u ∂diskArea
        ≤ (∫⁻ u in Ω, (R u ^ (1 / (p - 1))) ^ p ∂diskArea) ^ (1 / p) *
            (∫⁻ u in Ω, (w u ^ (-(δ * q / p))) ^ p' ∂diskArea) ^ (1 / p') := h1
      _ ≤ (ENNReal.ofReal (2 ^ (1 / (p - 1))) * diskArea Ω ^ (1 / p)) *
            (ENNReal.ofReal (B ^ (δ / p)) * I_w ^ (-(δ / p)) *
              diskArea Ω ^ ((1 - δ) * (p - 1) / p)) := mul_le_mul' hR_p hw_p'
      _ = (ENNReal.ofReal (2 ^ (1 / (p - 1))) * ENNReal.ofReal (B ^ (δ / p))) *
            (diskArea Ω ^ (1 / p) * diskArea Ω ^ ((1 - δ) * (p - 1) / p)) *
            I_w ^ (-(δ / p)) := by ring
      _ = ENNReal.ofReal (2 ^ (1 / (p - 1)) * B ^ (δ / p)) *
            diskArea Ω ^ (1 / p + (1 - δ) * (p - 1) / p) * I_w ^ (-(δ / p)) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.rpow_add _ _ hΩ_pos.ne' hΩ_ne_top]
  have hm1_zero_lo : diskArea Ω ^ (1 + δ * (p - 1) / p) *
      ENNReal.ofReal (B ^ (-(δ / p))) * I_w ^ (δ / p) ≤ ∫⁻ u in Ω, f₁ u ∂diskArea := by
    let θ₁ : ℝ := p / (δ * (p - 1) + p)
    have hθ₁_pos : 0 < θ₁ := by positivity
    have hθ₁_lt : θ₁ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith [mul_pos hδ0 hp1])
    have hconj₁ : (1 / θ₁).HolderConjugate (1 / (1 - θ₁)) :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hθ₁_pos).mpr hθ₁_lt, by
        have : (0 : ℝ) < 1 - θ₁ := sub_pos.mpr hθ₁_lt; field_simp; ring⟩
    have h1_int : diskArea Ω =
        ∫⁻ u in Ω, (w u ^ (δ * q / p)) ^ θ₁ * σ u ^ (1 - θ₁) ∂diskArea := by
      rw [← setLIntegral_one]
      refine lintegral_congr_ae (hw_ae_pos.mono fun u hu ↦ ?_)
      dsimp only [σ]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ hu.1.ne' hu.2.ne,
        show (δ * q / p) * θ₁ + q * (-1 / (p - 1) * (1 - θ₁)) = 0 by
          dsimp [θ₁]; field_simp; ring, ENNReal.rpow_zero]
    have hhold₁ : diskArea Ω ≤
        (∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea) ^ θ₁ *
          (∫⁻ u in Ω, σ u ∂diskArea) ^ (1 - θ₁) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj₁
        ((hw_meas.pow_const (δ * q / p)).pow_const θ₁).aemeasurable
        (hσ_meas.pow_const (1 - θ₁)).aemeasurable
      simp only [Pi.mul_apply, one_div_one_div, ← ENNReal.rpow_mul, mul_assoc,
        mul_one_div_cancel hθ₁_pos.ne', mul_one_div_cancel (sub_pos.mpr hθ₁_lt).ne',
        mul_one, ENNReal.rpow_one] at h
      have hlhs : (∫⁻ a in Ω, w a ^ (δ * q / p * θ₁) * σ a ^ (1 - θ₁) ∂diskArea) =
          ∫⁻ u in Ω, (w u ^ (δ * q / p)) ^ θ₁ * σ u ^ (1 - θ₁) ∂diskArea :=
        setLIntegral_congr_fun hΩ_meas fun u _ ↦ by rw [ENNReal.rpow_mul]
      rw [hlhs, ← h1_int] at h
      exact h
    have hr₁ := ENNReal.rpow_le_rpow hhold₁ (by positivity : 0 ≤ 1 / θ₁)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel hθ₁_pos.ne', ENNReal.rpow_one] at hr₁
    have hpow_re : diskArea Ω ^ (1 / θ₁) *
        (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁)) ≤
        ∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea := by
      have hmul := mul_le_mul_right hr₁ ((∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁)))
      calc diskArea Ω ^ (1 / θ₁) * (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁))
          = (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁)) * diskArea Ω ^ (1 / θ₁) := mul_comm _ _
        _ ≤ (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁)) *
              ((∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea) *
                (∫⁻ u in Ω, σ u ∂diskArea) ^ ((1 - θ₁) * (1 / θ₁))) := hmul
        _ = (∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea) *
              ((∫⁻ u in Ω, σ u ∂diskArea) ^ ((1 - θ₁) * (1 / θ₁)) *
                (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁))) := by ring
        _ = ∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea := by
            rw [← ENNReal.rpow_add _ _ hσ_pos.ne' hσ_fin.ne,
              show (1 - θ₁) * (1 / θ₁) + -((1 - θ₁) / θ₁) = 0 by field_simp; ring,
              ENNReal.rpow_zero, mul_one]
    have hσ_lo : ENNReal.ofReal (B ^ (-(δ / p))) * I_w ^ (δ / p) ≤
        (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁)) := by
      rw [show -((1 - θ₁) / θ₁) = (p - 1) * (-(δ / p)) by dsimp [θ₁]; field_simp; ring,
        ENNReal.rpow_mul]
      have hr_σ := ennreal_rpow_le_rpow_of_nonpos
        (show -(δ / p) ≤ 0 from neg_nonpos.mpr (by positivity)) hσ_int_le
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hI_w_pos.ne'),
        ENNReal.ofReal_rpow_of_pos hB0, ENNReal.rpow_neg, ENNReal.inv_rpow,
        ENNReal.rpow_neg, inv_inv] at hr_σ
      exact hr_σ.trans_eq (by rw [ENNReal.rpow_neg])
    have hw_le_f1 : ∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea ≤ ∫⁻ u in Ω, f₁ u ∂diskArea := by
      refine setLIntegral_mono_ae hf₁_meas.aemeasurable (.of_forall fun u huΩ ↦ ?_)
      exact le_mul_of_one_le_left zero_le (hR_pt u huΩ).1
    rw [show 1 / θ₁ = 1 + δ * (p - 1) / p by dsimp [θ₁]; field_simp; ring] at hpow_re
    calc diskArea Ω ^ (1 + δ * (p - 1) / p) * ENNReal.ofReal (B ^ (-(δ / p))) * I_w ^ (δ / p)
        = diskArea Ω ^ (1 + δ * (p - 1) / p) *
            (ENNReal.ofReal (B ^ (-(δ / p))) * I_w ^ (δ / p)) := by ring
      _ ≤ diskArea Ω ^ (1 + δ * (p - 1) / p) *
            (∫⁻ u in Ω, σ u ∂diskArea) ^ (-((1 - θ₁) / θ₁)) := by gcongr
      _ ≤ ∫⁻ u in Ω, w u ^ (δ * q / p) ∂diskArea := hpow_re
      _ ≤ ∫⁻ u in Ω, f₁ u ∂diskArea := hw_le_f1
  have hm2_zero_lo : diskArea Ω ^ (1 + δ / p) * I_w ^ (-(δ / p)) ≤
      ∫⁻ u in Ω, f₂ u ∂diskArea := by
    let θ₂ : ℝ := (δ / p) / (1 + δ / p)
    have hθ₂_pos : 0 < θ₂ := by positivity
    have hθ₂_lt : θ₂ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hconj₂ : (1 / θ₂).HolderConjugate (1 / (1 - θ₂)) :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hθ₂_pos).mpr hθ₂_lt, by
        have : (0 : ℝ) < 1 - θ₂ := sub_pos.mpr hθ₂_lt; field_simp; ring⟩
    have h2_int : diskArea Ω =
        ∫⁻ u in Ω, (w u ^ q) ^ θ₂ * (w u ^ (-(δ * q / p))) ^ (1 - θ₂) ∂diskArea := by
      rw [← setLIntegral_one]
      refine lintegral_congr_ae (hw_ae_pos.mono fun u hu ↦ ?_)
      dsimp only
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ hu.1.ne' hu.2.ne,
        show q * θ₂ + (-(δ * q / p)) * (1 - θ₂) = 0 by dsimp [θ₂]; field_simp; ring,
        ENNReal.rpow_zero]
    have hhold₂ : diskArea Ω ≤
        I_w ^ θ₂ * (∫⁻ u in Ω, w u ^ (-(δ * q / p)) ∂diskArea) ^ (1 - θ₂) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (diskArea.restrict Ω) hconj₂
        ((hw_meas.pow_const q).pow_const θ₂).aemeasurable
        ((hw_meas.pow_const (-(δ * q / p))).pow_const (1 - θ₂)).aemeasurable
      simp only [one_div_one_div, ← ENNReal.rpow_mul, mul_assoc,
        mul_one_div_cancel hθ₂_pos.ne', mul_one_div_cancel (sub_pos.mpr hθ₂_lt).ne',
        mul_one] at h
      have hlhs : (∫⁻ a in Ω, (w a ^ q) ^ θ₂ * (w a ^ (-(δ * q / p))) ^ (1 - θ₂) ∂diskArea) =
          ∫⁻ a in Ω, w a ^ (q * θ₂) * w a ^ (-(δ * q / p) * (1 - θ₂)) ∂diskArea :=
        setLIntegral_congr_fun hΩ_meas fun u _ ↦ by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [h2_int, hlhs]
      exact h
    have hr₂ := ENNReal.rpow_le_rpow hhold₂ (by positivity : 0 ≤ 1 / (1 - θ₂))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel (sub_pos.mpr hθ₂_lt).ne', ENNReal.rpow_one] at hr₂
    have hmul := mul_le_mul_right hr₂ (I_w ^ (-(θ₂ / (1 - θ₂))))
    have hpow_I : diskArea Ω ^ (1 / (1 - θ₂)) * I_w ^ (-(θ₂ / (1 - θ₂))) ≤
        ∫⁻ u in Ω, w u ^ (-(δ * q / p)) ∂diskArea := by
      calc diskArea Ω ^ (1 / (1 - θ₂)) * I_w ^ (-(θ₂ / (1 - θ₂)))
          = I_w ^ (-(θ₂ / (1 - θ₂))) * diskArea Ω ^ (1 / (1 - θ₂)) := mul_comm _ _
        _ ≤ I_w ^ (-(θ₂ / (1 - θ₂))) *
              (I_w ^ (θ₂ * (1 / (1 - θ₂))) * ∫⁻ u in Ω, w u ^ (-(δ * q / p)) ∂diskArea) := hmul
        _ = (I_w ^ (-(θ₂ / (1 - θ₂))) * I_w ^ (θ₂ * (1 / (1 - θ₂)))) *
              ∫⁻ u in Ω, w u ^ (-(δ * q / p)) ∂diskArea := by ring
        _ = ∫⁻ u in Ω, w u ^ (-(δ * q / p)) ∂diskArea := by
            rw [← ENNReal.rpow_add _ _ hI_w_pos.ne' hI_w_fin.ne,
              show -(θ₂ / (1 - θ₂)) + θ₂ * (1 / (1 - θ₂)) = 0 by ring,
              ENNReal.rpow_zero, one_mul]
    have hθ₂_e1 : 1 / (1 - θ₂) = 1 + δ / p := by
      have hsub : 1 - θ₂ = 1 / (1 + δ / p) := by dsimp [θ₂]; field_simp; ring
      rw [hsub, one_div_one_div]
    have hθ₂_e2 : -(θ₂ / (1 - θ₂)) = -(δ / p) := by
      have hsub : 1 - θ₂ = 1 / (1 + δ / p) := by dsimp [θ₂]; field_simp; ring
      rw [hsub]; dsimp [θ₂]; rw [div_div_div_cancel_right₀ (by positivity), div_one]
    rw [hθ₂_e1, hθ₂_e2] at hpow_I
    have hw_le_f2 : ∫⁻ u in Ω, w u ^ (-(δ * q / p)) ∂diskArea ≤ ∫⁻ u in Ω, f₂ u ∂diskArea := by
      refine setLIntegral_mono_ae hf₂_meas.aemeasurable (.of_forall fun u huΩ ↦ ?_)
      exact le_mul_of_one_le_left zero_le
        ((ENNReal.one_rpow (1 / (p - 1))).symm.trans_le
          (ENNReal.rpow_le_rpow (hR_pt u huΩ).1 (by positivity)))
    exact hpow_I.trans hw_le_f2
  have h1_sub_dp : 0 ≤ 1 - δ / p := sub_nonneg.mpr ((div_le_one hp0).mpr (hδ1.le.trans hp.le))
  have hf₁_int : ∫⁻ u in Ω, f₁ u ∂diskArea < ∞ :=
    hm1_zero_hi.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg h1_sub_dp hΩ_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hI_w_fin.ne))
  have hf₂_int : ∫⁻ u in Ω, f₂ u ∂diskArea < ∞ :=
    hm2_zero_hi.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ_ne_top))
      (ENNReal.rpow_ne_top_of_ne_zero hI_w_pos.ne' hI_w_fin.ne).lt_top)
  have hf₁_ae_pos : ∀ᵐ u ∂diskArea.restrict Ω, 0 < f₁ u := by
    filter_upwards [ae_restrict_mem hΩ_meas, hw_ae_pos] with u _ huw
    exact ENNReal.mul_pos (zero_lt_one.trans_le (one_le_rfSeries u)).ne'
      (ENNReal.rpow_pos huw.1 huw.2.ne).ne'
  have hf₂_ae_pos : ∀ᵐ u ∂diskArea.restrict Ω, 0 < f₂ u := by
    filter_upwards [ae_restrict_mem hΩ_meas, hw_ae_pos] with u huΩ huw
    exact ENNReal.mul_pos (ENNReal.rpow_pos (zero_lt_one.trans_le (one_le_rfSeries u))
      (hR_pt u huΩ).2.ne).ne' (ENNReal.rpow_pos huw.1 huw.2.ne).ne'
  exact ⟨hm1_zero_hi, hm2_zero_hi, hm1_zero_lo, hm2_zero_lo,
    fun z hz ↦ dyadicBekolleBonamiMaximal_ball_pos_and_lt_top hΩ_meas hΩ_sub hΩ_pos
      hf₁_meas hf₁_ae_pos hf₁_int hz,
    fun z hz ↦ dyadicBekolleBonamiMaximal_ball_pos_and_lt_top hΩ_meas hΩ_sub hΩ_pos
      hf₂_meas hf₂_ae_pos hf₂_int hz⟩

private lemma dyadicPowerExtCore_sandwich {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) (hΩ_pos : 0 < diskArea Ω)
    {p q L_w B : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_Bp : IsDyadicBekolleBonamiBp α Ω p (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiChar α Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let δ := (3 * q + 1) / (4 * q)
    let γ := 2 * (q + 1) / (3 * q + 1)
    let η := 1 / ((q + 1) / 2)
    let R := rfSeries α Ω p q w
    let f₁ := fun u ↦ R u * w u ^ (δ * q / p)
    let f₂ := fun u ↦ R u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
    let m1 := fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f₁) z
    let m2 := fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f₂) z
    let W₀ := fun z ↦ (m1 z ^ γ * (m2 z ^ γ) ^ (1 - p)) ^ η
    let B_op := rfConstReal p q B
    let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
    let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
    ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal c_core * dyadicPowerExtCore α Ω p q w z ≤ W₀ z ∧
        W₀ z ≤ ENNReal.ofReal C_core * dyadicPowerExtCore α Ω p q w z := by
  intro δ γ η R f₁ f₂ m1 m2 W₀ B_op c_core C_core z hz
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hL0 : 0 ≤ L_w := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).1
  have hδ0 : 0 < δ := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγη : γ * η = 4 / (3 * q + 1) := by dsimp [γ, η]; field_simp; ring
  have hB_op_ge : 1 ≤ B_op := one_le_rfConstReal p q B
  obtain ⟨hR_pt, hR_osc, _, hR_op⟩ :=
    rfSeries_props hΩ hΩ_pos hp hp2 hq hw_meas hw_osc hw_Bp hB
  have hc_core_le : c_core ≤ 1 := by
    have h8 : (8 * B_op) ^ (-(4 / (3 * q + 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by rw [neg_nonpos]; positivity)
    have hexp : Real.exp (-(2 / p) * L_w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by rw [neg_nonpos]; positivity) hL0)
    exact (mul_le_mul h8 hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hC_core_ge : 1 ≤ C_core := le_max_left _ _
  by_cases hzΩ : z ∈ Ω
  · rw [dyadicPowerExtCore_of_mem hzΩ]
    have hm1_eq : m1 z = dyadicBekolleBonamiMaximal α Ω f₁ z :=
      dyadicBekolleBonamiMaximal_ball_indicator_eq_of_mem hΩ_meas hΩ_sub f₁ hzΩ
    have hm2_eq : m2 z = dyadicBekolleBonamiMaximal α Ω f₂ z :=
      dyadicBekolleBonamiMaximal_ball_indicator_eq_of_mem hΩ_meas hΩ_sub f₂ hzΩ
    let L_R := (3 * q + 1) / (4 * p) * L_w
    have hL1_rat : ∀ z ∈ Ω, ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
        f₁ z ≤ ENNReal.ofReal (Real.exp ((3 * q + 1) / (2 * p) * L_w)) * f₁ u :=
      fun z hz u hu ↦ by
        have huΩ : u ∈ Ω := hΩ.dyadicTopHalf_subset_of_mem hz hu
        obtain ⟨hgu, hku⟩ :=
          eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (dyadicIdx_lt_two_pow α z) hu
        have hw_rat := mem_dyadicTopHalf_ratio_le
          (hasDyadicBddHypOscOnWith_rpow hw_osc (δ * q / p)) hz huΩ hgu hku
          (hΩ_sub hz) (hΩ_sub huΩ)
        rw [abs_of_nonneg (by positivity : 0 ≤ δ * q / p)] at hw_rat
        have hR_rat := hR_osc z hz u hu
        have heq : L_R + (δ * q / p) * L_w = (3 * q + 1) / (2 * p) * L_w := by
          dsimp [L_R, δ]; field_simp; ring
        calc f₁ z = R z * w z ^ (δ * q / p) := rfl
          _ ≤ (ENNReal.ofReal (Real.exp L_R) * R u) *
                (ENNReal.ofReal (Real.exp ((δ * q / p) * L_w)) * w u ^ (δ * q / p)) :=
              mul_le_mul' hR_rat hw_rat
          _ = ENNReal.ofReal (Real.exp ((3 * q + 1) / (2 * p) * L_w)) * f₁ u := by
              rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, heq]
    have hL2_rat : ∀ z ∈ Ω, ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
        f₂ z ≤ ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * (p - 1)) * L_w)) * f₂ u :=
      fun z hz u hu ↦ by
        have huΩ : u ∈ Ω := hΩ.dyadicTopHalf_subset_of_mem hz hu
        obtain ⟨hgu, hku⟩ :=
          eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (dyadicIdx_lt_two_pow α z) hu
        have hw_rat := mem_dyadicTopHalf_ratio_le
          (hasDyadicBddHypOscOnWith_rpow hw_osc (-(δ * q / p))) hz huΩ hgu hku
          (hΩ_sub hz) (hΩ_sub huΩ)
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ * q / p)] at hw_rat
        have hR_rat := ENNReal.rpow_le_rpow (hR_osc z hz u hu) (by positivity : 0 ≤ 1 / (p - 1))
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at hR_rat
        have heq : L_R * (1 / (p - 1)) + (δ * q / p) * L_w =
            (3 * q + 1) / (4 * (p - 1)) * L_w := by dsimp [L_R, δ]; field_simp; ring
        calc f₂ z = R z ^ (1 / (p - 1)) * w z ^ (-(δ * q / p)) := rfl
          _ ≤ (ENNReal.ofReal (Real.exp (L_R * (1 / (p - 1)))) * R u ^ (1 / (p - 1))) *
                (ENNReal.ofReal (Real.exp ((δ * q / p) * L_w)) * w u ^ (-(δ * q / p))) :=
              mul_le_mul' hR_rat hw_rat
          _ = ENNReal.ofReal (Real.exp ((3 * q + 1) / (4 * (p - 1)) * L_w)) * f₂ u := by
              rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, heq]
    have hm1_lo : ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-((3 * q + 1) / (2 * p) * L_w))) * f₁ z ≤
        m1 z := by
      rw [hm1_eq]
      exact dyadicTopHalf_avg_ge_of_topHalf_ratio hΩ hL1_rat hzΩ
    have hm2_lo : ENNReal.ofReal ((4 : ℝ)⁻¹ *
          Real.exp (-((3 * q + 1) / (4 * (p - 1)) * L_w))) * f₂ z ≤ m2 z := by
      rw [hm2_eq]
      exact dyadicTopHalf_avg_ge_of_topHalf_ratio hΩ hL2_rat hzΩ
    obtain ⟨hwz0, hwztop⟩ := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 z ⟨hzΩ, hz⟩
    obtain ⟨hRz1, hRztop⟩ := hR_pt z hzΩ
    have hRz0 : 0 < R z := zero_lt_one.trans_le hRz1
    have hop := hR_op z
    have hm1_hi : m1 z ≤ ENNReal.ofReal (2 * B_op) * f₁ z := by
      rw [hm1_eq]
      have hle1 : w z ^ (-(δ * q / p)) * dyadicBekolleBonamiMaximal α Ω f₁ z ≤
          ENNReal.ofReal (2 * B_op) * R z := le_self_add.trans hop
      have hmul := mul_le_mul_right hle1 (w z ^ (δ * q / p))
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ hwz0.ne' hwztop.ne, add_neg_cancel,
        ENNReal.rpow_zero, one_mul] at hmul
      exact hmul.trans_eq (by dsimp [f₁]; ring)
    have hm2_hi : m2 z ≤ ENNReal.ofReal ((2 * B_op) ^ (1 / (p - 1))) * f₂ z := by
      rw [hm2_eq]
      have hle2 : w z ^ (δ * q * (p - 1) / p) * dyadicBekolleBonamiMaximal α Ω f₂ z ^ (p - 1) ≤
          ENNReal.ofReal (2 * B_op) * R z := le_add_self.trans hop
      have hmul := mul_le_mul_right hle2 (w z ^ (-(δ * q * (p - 1) / p)))
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ hwz0.ne' hwztop.ne, neg_add_cancel,
        ENNReal.rpow_zero, one_mul] at hmul
      have hr := ENNReal.rpow_le_rpow hmul (by positivity : 0 ≤ 1 / (p - 1))
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp1.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, show -(δ * q * (p - 1) / p) * (1 / (p - 1)) = -(δ * q / p) by
          field_simp,
        ENNReal.ofReal_rpow_of_pos (by linarith)] at hr
      exact hr.trans_eq (by dsimp [f₂]; ring)
    have hW₀_eq : W₀ z = (m1 z * m2 z ^ (1 - p)) ^ (4 / (3 * q + 1)) := by
      dsimp [W₀]
      rw [← ENNReal.rpow_mul, mul_comm γ (1 - p), ENNReal.rpow_mul,
        ← ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, ← ENNReal.rpow_mul, hγη]
    have hf_eq : (f₁ z * f₂ z ^ (1 - p)) ^ (4 / (3 * q + 1)) = w z := by
      dsimp [f₁, f₂]
      have h1 : (R z ^ (1 / (p - 1)) * w z ^ (-(δ * q / p))) ^ (1 - p) =
          R z ^ (-1 : ℝ) * w z ^ (δ * q * (p - 1) / p) := by
        rw [ENNReal.mul_rpow_of_ne_top (ENNReal.rpow_ne_top_of_ne_zero hRz0.ne' hRztop.ne)
            (ENNReal.rpow_ne_top_of_ne_zero hwz0.ne' hwztop.ne),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 2 <;> [field_simp; field_simp] <;> ring
      have hR_inv : R z * R z ^ (-1 : ℝ) = 1 := by
        nth_rw 1 [← ENNReal.rpow_one (R z)]
        rw [← ENNReal.rpow_add _ _ hRz0.ne' hRztop.ne, add_neg_cancel, ENNReal.rpow_zero]
      rw [h1, show (R z * w z ^ (δ * q / p)) * (R z ^ (-1 : ℝ) * w z ^ (δ * q * (p - 1) / p)) =
          (R z * R z ^ (-1 : ℝ)) * (w z ^ (δ * q / p) * w z ^ (δ * q * (p - 1) / p)) by ring,
        hR_inv, one_mul, ← ENNReal.rpow_add _ _ hwz0.ne' hwztop.ne,
        show δ * q / p + δ * q * (p - 1) / p = δ * q by field_simp; ring,
        ← ENNReal.rpow_mul, show (δ * q) * (4 / (3 * q + 1)) = 1 by dsimp [δ]; field_simp,
        ENNReal.rpow_one]
    have hf2t : f₂ z ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero hRz0.ne' hRztop.ne)
        (ENNReal.rpow_ne_top_of_ne_zero hwz0.ne' hwztop.ne)
    have hm2_lo' : m2 z ^ (1 - p) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w)) * f₂ z ^ (1 - p) := by
      have hbase := ennreal_rpow_le_rpow_of_nonpos (sub_nonpos.mpr hp.le) hm2_lo
      have hcpos : (0 : ℝ) < (4 : ℝ)⁻¹ * Real.exp (-((3 * q + 1) / (4 * (p - 1)) * L_w)) := by
        positivity
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hf2t,
        ENNReal.ofReal_rpow_of_pos hcpos, Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
        ← Real.exp_mul,
        show (4 : ℝ)⁻¹ ^ (1 - p) = (4 : ℝ) ^ (p - 1) by
          rw [← Real.rpow_neg_one (4 : ℝ), ← Real.rpow_mul (by norm_num)]; congr 1; ring,
        show -((3 * q + 1) / (4 * (p - 1)) * L_w) * (1 - p) = (3 * q + 1) / 4 * L_w by
          field_simp; ring] at hbase
      exact hbase
    have hm2_hi' : ENNReal.ofReal ((2 * B_op)⁻¹) * f₂ z ^ (1 - p) ≤ m2 z ^ (1 - p) := by
      have hbase := ennreal_rpow_le_rpow_of_nonpos (sub_nonpos.mpr hp.le) hm2_hi
      have hcpos : (0 : ℝ) < (2 * B_op) ^ (1 / (p - 1)) := by positivity
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hf2t,
        ENNReal.ofReal_rpow_of_pos hcpos, ← Real.rpow_mul (by linarith),
        show (1 / (p - 1)) * (1 - p) = -1 by field_simp; ring, Real.rpow_neg_one] at hbase
      exact hbase
    have hc_lo_pow : (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-((3 * q + 1) / (2 * p) * L_w))) *
          ENNReal.ofReal ((2 * B_op)⁻¹)) ^ (4 / (3 * q + 1)) = ENNReal.ofReal c_core := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1; dsimp [c_core]
      rw [show (4 : ℝ)⁻¹ * Real.exp (-((3 * q + 1) / (2 * p) * L_w)) * (2 * B_op)⁻¹ =
          (8 * B_op)⁻¹ * Real.exp (-((3 * q + 1) / (2 * p) * L_w)) by ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_neg_one (8 * B_op),
        ← Real.rpow_mul (by linarith), ← Real.exp_mul,
        show (-1 : ℝ) * (4 / (3 * q + 1)) = -(4 / (3 * q + 1)) by ring,
        show -((3 * q + 1) / (2 * p) * L_w) * (4 / (3 * q + 1)) = -(2 / p) * L_w by
          field_simp; ring]
    have hC_hi_pow : (ENNReal.ofReal (2 * B_op) *
          ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w))) ^
          (4 / (3 * q + 1)) ≤ ENNReal.ofReal C_core := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; dsimp [C_core]
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [show (2 * B_op) * ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w)) =
          (2 * B_op * (4 : ℝ) ^ (p - 1)) * Real.exp ((3 * q + 1) / 4 * L_w) by ring,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show (3 * q + 1) / 4 * L_w * (4 / (3 * q + 1)) = L_w by field_simp]
    refine ⟨?_, ?_⟩
    · rw [hW₀_eq, ← hf_eq, ← hc_lo_pow, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      calc (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-((3 * q + 1) / (2 * p) * L_w))) *
              ENNReal.ofReal (2 * B_op)⁻¹) * (f₁ z * f₂ z ^ (1 - p))
          = (ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-((3 * q + 1) / (2 * p) * L_w))) * f₁ z) *
              (ENNReal.ofReal (2 * B_op)⁻¹ * f₂ z ^ (1 - p)) := by ring
        _ ≤ m1 z * m2 z ^ (1 - p) := mul_le_mul' hm1_lo hm2_hi'
    · rw [hW₀_eq, ← hf_eq]
      calc (m1 z * m2 z ^ (1 - p)) ^ (4 / (3 * q + 1))
          ≤ ((ENNReal.ofReal (2 * B_op) * f₁ z) *
                (ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w)) *
                  f₂ z ^ (1 - p))) ^ (4 / (3 * q + 1)) :=
              ENNReal.rpow_le_rpow (mul_le_mul' hm1_hi hm2_lo') (by positivity)
        _ = (ENNReal.ofReal (2 * B_op) *
                ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w))) ^
                  (4 / (3 * q + 1)) * (f₁ z * f₂ z ^ (1 - p)) ^ (4 / (3 * q + 1)) := by
              rw [show (ENNReal.ofReal (2 * B_op) * f₁ z) *
                    (ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w)) *
                      f₂ z ^ (1 - p)) =
                  (ENNReal.ofReal (2 * B_op) *
                    ENNReal.ofReal ((4 : ℝ) ^ (p - 1) * Real.exp ((3 * q + 1) / 4 * L_w))) *
                  (f₁ z * f₂ z ^ (1 - p)) by ring,
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        _ ≤ ENNReal.ofReal C_core * (f₁ z * f₂ z ^ (1 - p)) ^ (4 / (3 * q + 1)) := by gcongr
  · rw [dyadicPowerExtCore_of_notMem hzΩ]
    exact ⟨mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc_core_le),
      le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hC_core_ge)⟩

/-- Quantitative forward extension theorem for `dyadicPowerExtCore` when `1 < p ≤ 2`. -/
theorem dyadicPowerExtCore_extension {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) (hΩ_pos : 0 < diskArea Ω)
    {p q L_w B : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_Bp : IsDyadicBekolleBonamiBp α Ω p (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiChar α Ω p (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let W := dyadicPowerExtCore α Ω p q w
    let A := (diskArea Ω).toReal
    let I_w := ∫⁻ u in Ω, w u ^ q ∂diskArea
    (∀ z ∈ Ω, W z = w z) ∧
      IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p W ∧
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W ≤
        ENNReal.ofReal (dyadicPowerExtCoreCharBound p q B L_w) ∧
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (dyadicPowerExtCoreOscBound p q B L_w) W ∧
      (ENNReal.ofReal (dyadicPowerExtCoreZeroLower p q B L_w A) * I_w ^ (1 / q) ≤ W 0 ∧
        W 0 ≤ ENNReal.ofReal (dyadicPowerExtCoreZeroUpper p q B L_w A) * I_w ^ (1 / q)) := by
  intro W A I_w
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hΩ_ne_top : diskArea Ω ≠ ∞ := measure_ne_top diskArea Ω
  have hA_pos : 0 < A := ENNReal.toReal_pos hΩ_pos.ne' hΩ_ne_top
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hL0 : 0 ≤ L_w := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).1
  have hB0 : 0 < B :=
    dyadicBekolleBonamiBp_B_pos hΩ_meas hΩ_sub hΩ_pos hw_Bp (hw_meas.pow_const q) hB
  let δ := (3 * q + 1) / (4 * q)
  let γ := 2 * (q + 1) / (3 * q + 1)
  let η := 1 / ((q + 1) / 2)
  have hδ0 : 0 < δ := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (by positivity)]; linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by dsimp [η]; rw [div_lt_one (by positivity)]; linarith
  have hγη : γ * η = 4 / (3 * q + 1) := by dsimp [γ, η]; field_simp; ring
  let R := rfSeries α Ω p q w
  have hR_meas : Measurable R := measurable_rfSeries hΩ_meas p q hw_meas
  let f₁ : ℂ → ℝ≥0∞ := fun u ↦ R u * w u ^ (δ * q / p)
  let f₂ : ℂ → ℝ≥0∞ := fun u ↦ R u ^ (1 / (p - 1)) * w u ^ (-(δ * q / p))
  have hf₁_meas : Measurable f₁ := hR_meas.mul (hw_meas.pow_const _)
  have hf₂_meas : Measurable f₂ := (hR_meas.pow_const _).mul (hw_meas.pow_const _)
  let m1 : ℂ → ℝ≥0∞ := fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f₁) z
  let m2 : ℂ → ℝ≥0∞ := fun z ↦ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f₂) z
  let W₁ : ℂ → ℝ≥0∞ := fun z ↦ m1 z ^ γ
  let W₂ : ℂ → ℝ≥0∞ := fun z ↦ m2 z ^ γ
  let W₀ : ℂ → ℝ≥0∞ := fun z ↦ (W₁ z * W₂ z ^ (1 - p)) ^ η
  let B_op := rfConstReal p q B
  let c_core := (8 * B_op) ^ (-(4 / (3 * q + 1))) * Real.exp (-(2 / p) * L_w)
  let C_core := max 1 ((2 * B_op * (4 : ℝ) ^ (p - 1)) ^ (4 / (3 * q + 1)) * Real.exp L_w)
  have hB_op_ge : 1 ≤ B_op := one_le_rfConstReal p q B
  have hc_core_pos : 0 < c_core := by positivity
  have hc_core_le : c_core ≤ 1 := by
    have h8 : (8 * B_op) ^ (-(4 / (3 * q + 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by rw [neg_nonpos]; positivity)
    have hexp : Real.exp (-(2 / p) * L_w) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by rw [neg_nonpos]; positivity) hL0)
    exact (mul_le_mul h8 hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hC_core_ge : 1 ≤ C_core := le_max_left _ _
  obtain ⟨hm1_zero_hi, hm2_zero_hi, hm1_zero_lo, hm2_zero_lo, hm1_fin, hm2_fin⟩ :=
    dyadicPowerExtCore_integrals_pos_lt_top hΩ hΩ_pos hp hp2 hq hw_meas hw_osc hw_Bp hB
  have hsand := dyadicPowerExtCore_sandwich hΩ hΩ_pos hp hp2 hq hw_meas hw_osc hw_Bp hB
  have hW₀_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < W₀ z ∧ W₀ z < ∞ := fun z hz ↦ by
    obtain ⟨h10, h1t⟩ := hm1_fin z hz
    obtain ⟨h20, h2t⟩ := hm2_fin z hz
    have hW10 : 0 < W₁ z := ENNReal.rpow_pos h10 h1t.ne
    have hW1t : W₁ z < ∞ := ENNReal.rpow_lt_top_of_nonneg hγ0.le h1t.ne
    have hW20 : 0 < W₂ z := ENNReal.rpow_pos h20 h2t.ne
    have hW2t : W₂ z < ∞ := ENNReal.rpow_lt_top_of_nonneg hγ0.le h2t.ne
    have hU0 : 0 < W₁ z * W₂ z ^ (1 - p) :=
      ENNReal.mul_pos hW10.ne' (ENNReal.rpow_pos hW20 hW2t.ne).ne'
    have hUt : W₁ z * W₂ z ^ (1 - p) < ∞ :=
      ENNReal.mul_lt_top hW1t (ENNReal.rpow_ne_top_of_ne_zero hW20.ne' hW2t.ne).lt_top
    exact ⟨ENNReal.rpow_pos hU0 hUt.ne, ENNReal.rpow_lt_top_of_nonneg hη0.le hUt.ne⟩
  have hball_ae : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), z ∈ ball (0 : ℂ) 1 :=
    ae_restrict_mem isOpen_ball.measurableSet
  have hm1_ae : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < m1 z ∧ m1 z < ∞ :=
    hball_ae.mono fun z hz ↦ hm1_fin z hz
  have hm2_ae : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < m2 z ∧ m2 z < ∞ :=
    hball_ae.mono fun z hz ↦ hm2_fin z hz
  have hW₁_B1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W₁ :=
    isDyadicBekolleBonamiB1_dyadicBekolleBonamiMaximal_rpow isOpen_ball.measurableSet
      (hf₁_meas.indicator hΩ_meas) hγ0 hγ1 hm1_ae
  have hW₂_B1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W₂ :=
    isDyadicBekolleBonamiB1_dyadicBekolleBonamiMaximal_rpow isOpen_ball.measurableSet
      (hf₂_meas.indicator hΩ_meas) hγ0 hγ1 hm2_ae
  have hW₁_char : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W₁ ≤
      ENNReal.ofReal (4 * q / (q - 1)) := by
    refine (dyadicBekolleBonamiB1Char_dyadicBekolleBonamiMaximal_rpow_le
      isOpen_ball.measurableSet (hf₁_meas.indicator hΩ_meas) hγ0 hγ1 hm1_ae).trans_eq ?_
    congr 1; dsimp [γ]
    rw [show 2 - 2 * (q + 1) / (3 * q + 1) = (4 * q) / (3 * q + 1) by
        field_simp [show 3 * q + 1 ≠ 0 by linarith]; ring,
      show 1 - 2 * (q + 1) / (3 * q + 1) = (q - 1) / (3 * q + 1) by
        field_simp [show 3 * q + 1 ≠ 0 by linarith]; ring,
      div_div_div_cancel_right₀ (by linarith)]
  have hW₂_char : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W₂ ≤
      ENNReal.ofReal (4 * q / (q - 1)) := by
    refine (dyadicBekolleBonamiB1Char_dyadicBekolleBonamiMaximal_rpow_le
      isOpen_ball.measurableSet (hf₂_meas.indicator hΩ_meas) hγ0 hγ1 hm2_ae).trans_eq ?_
    congr 1; dsimp [γ]
    rw [show 2 - 2 * (q + 1) / (3 * q + 1) = (4 * q) / (3 * q + 1) by
        field_simp [show 3 * q + 1 ≠ 0 by linarith]; ring,
      show 1 - 2 * (q + 1) / (3 * q + 1) = (q - 1) / (3 * q + 1) by
        field_simp [show 3 * q + 1 ≠ 0 by linarith]; ring,
      div_div_div_cancel_right₀ (by linarith)]
  have hW₁_meas : Measurable W₁ :=
    (measurable_dyadicBekolleBonamiMaximal α isOpen_ball.measurableSet _).pow_const γ
  have hW₂_meas : Measurable W₂ :=
    (measurable_dyadicBekolleBonamiMaximal α isOpen_ball.measurableSet _).pow_const γ
  let U : ℂ → ℝ≥0∞ := fun z ↦ W₁ z * W₂ z ^ (1 - p)
  have hU_meas : Measurable U := hW₁_meas.mul (hW₂_meas.pow_const (1 - p))
  have hU_Bp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p U :=
    isDyadicBekolleBonamiBp_of_factorization isOpen_ball.measurableSet hp hW₁_B1 hW₂_B1
      hW₁_meas hW₂_meas (.of_forall fun _ ↦ rfl)
  have hU_char : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p U ≤
      ENNReal.ofReal ((4 * q / (q - 1)) ^ p) := by
    refine (dyadicBekolleBonamiChar_mul_rpow_one_sub_le isOpen_ball.measurableSet hp
      hW₁_B1 hW₂_B1 hW₁_meas hW₂_meas (.of_forall fun _ ↦ rfl)).trans ?_
    calc dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W₁ *
          dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W₂ ^ (p - 1)
        ≤ ENNReal.ofReal (4 * q / (q - 1)) * ENNReal.ofReal (4 * q / (q - 1)) ^ (p - 1) := by
          gcongr
      _ = ENNReal.ofReal ((4 * q / (q - 1)) ^ p) := by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 4 * q / (q - 1)),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          nth_rw 1 [← Real.rpow_one (4 * q / (q - 1))]
          rw [← Real.rpow_add (by positivity : 0 < 4 * q / (q - 1)), add_sub_cancel]
  obtain ⟨hW₀_Bp_small, hW₀_char_small⟩ :=
    isDyadicBekolleBonamiBp_rpow_of_lt_one isOpen_ball.measurableSet hU_Bp hU_meas hη0 hη1
  have hU_rpow_eq : (fun z ↦ U z ^ η) = W₀ := rfl
  rw [hU_rpow_eq] at hW₀_Bp_small hW₀_char_small
  have hp_eta : 1 < η * p + (1 - η) := (isDyadicBekolleBonamiBp_iff.mp hW₀_Bp_small).1
  have hp_eta_le : η * p + (1 - η) ≤ p := by nlinarith [hη1, hp]
  have hW₀_meas : Measurable W₀ := hU_meas.pow_const η
  obtain ⟨hW₀_Bp, hW₀_char_mono⟩ :=
    isDyadicBekolleBonamiBp_mono_p hp_eta hp_eta_le hW₀_Bp_small hW₀_meas
  have hW₀_char : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W₀ ≤
      ENNReal.ofReal ((4 * q / (q - 1)) ^ (2 * p / (q + 1))) := by
    refine hW₀_char_mono.trans (hW₀_char_small.trans ?_)
    calc dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p U ^ η
        ≤ ENNReal.ofReal ((4 * q / (q - 1)) ^ p) ^ η := ENNReal.rpow_le_rpow hU_char hη0.le
      _ = ENNReal.ofReal ((4 * q / (q - 1)) ^ (2 * p / (q + 1))) := by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; dsimp [η]; field_simp
  have hW_fin_pt : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1, 0 < W z ∧ W z < ∞ := fun z hz ↦ by
    obtain ⟨_, hhi⟩ := hsand z hz.1
    obtain ⟨hW₀0, hW₀t⟩ := hW₀_fin z hz.1
    constructor
    · by_contra! h0
      have h0' : dyadicPowerExtCore α Ω p q w z = 0 := nonpos_iff_eq_zero.mp h0
      rw [h0', mul_zero] at hhi
      exact hW₀0.not_ge hhi
    · have hle : W z ≤ ENNReal.ofReal c_core⁻¹ * W₀ z := by
        calc W z = ENNReal.ofReal c_core⁻¹ * (ENNReal.ofReal c_core * W z) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
                inv_mul_cancel₀ hc_core_pos.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal c_core⁻¹ * W₀ z := by gcongr
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW₀t)
  have hW_ae_fin : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < W z ∧ W z < ∞ :=
    hball_ae.mono fun z hz ↦ hW_fin_pt z ⟨hz, hz⟩
  have hW_int : ∫⁻ z in ball (0 : ℂ) 1, W z ∂diskArea < ∞ := by
    have hle : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
        W z ≤ ENNReal.ofReal c_core⁻¹ * W₀ z :=
      hball_ae.mono fun z hz ↦ by
        calc W z = ENNReal.ofReal c_core⁻¹ * (ENNReal.ofReal c_core * W z) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
                inv_mul_cancel₀ hc_core_pos.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal c_core⁻¹ * W₀ z := by gcongr; exact (hsand z hz).1
    calc ∫⁻ z in ball (0 : ℂ) 1, W z ∂diskArea
        ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal c_core⁻¹ * W₀ z ∂diskArea :=
          lintegral_mono_ae hle
      _ = ENNReal.ofReal c_core⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, W₀ z ∂diskArea :=
          lintegral_const_mul _ hW₀_meas
      _ < ∞ :=
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isDyadicBekolleBonamiBp_iff.mp hW₀_Bp).2.2.1
  have hW_char : dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p W ≤
      ENNReal.ofReal (dyadicPowerExtCoreCharBound p q B L_w) := by
    rw [dyadicBekolleBonamiChar_def]
    refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
    have hpt1 : ∀ z ∈ dyadicSquare α n k ∩ ball (0 : ℂ) 1,
        W z ≤ ENNReal.ofReal c_core⁻¹ * W₀ z := fun z hz ↦ by
      calc W z = ENNReal.ofReal c_core⁻¹ * (ENNReal.ofReal c_core * W z) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
              inv_mul_cancel₀ hc_core_pos.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal c_core⁻¹ * W₀ z := by gcongr; exact (hsand z hz.2).1
    have hpt2 : ∀ ζ ∈ dyadicSquare α n k ∩ ball (0 : ℂ) 1,
        W ζ ^ (-1 / (p - 1)) ≤ ENNReal.ofReal C_core ^ (1 / (p - 1)) * W₀ ζ ^ (-1 / (p - 1)) :=
      fun ζ hζ ↦ by
        have hr := ennreal_rpow_le_rpow_of_nonpos (r := -1 / (p - 1))
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp1.le) (hsand ζ hζ.2).2
        have hWt : W ζ ≠ ∞ := (hW_fin_pt ζ ⟨hζ.2, hζ.2⟩).2.ne
        rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hWt] at hr
        have hmul := mul_le_mul_right hr (ENNReal.ofReal C_core ^ (1 / (p - 1)))
        rwa [← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr
          (zero_lt_one.trans_le hC_core_ge)).ne' ENNReal.ofReal_ne_top,
          show 1 / (p - 1) + -1 / (p - 1) = 0 by ring, ENNReal.rpow_zero, one_mul] at hmul
    have hE_meas : MeasurableSet (dyadicSquare α n k ∩ ball (0 : ℂ) 1) :=
      measurableSet_dyadicSquare.inter isOpen_ball.measurableSet
    have hi1 : ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W z ∂diskArea ≤
        ENNReal.ofReal c_core⁻¹ * ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea := by
      calc ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W z ∂diskArea
          ≤ ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1,
              ENNReal.ofReal c_core⁻¹ * W₀ z ∂diskArea := setLIntegral_mono' hE_meas hpt1
        _ = ENNReal.ofReal c_core⁻¹ *
              ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea :=
            lintegral_const_mul _ hW₀_meas
    have hi2 : (∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1,
          W ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        ENNReal.ofReal C_core * (∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1,
          W₀ ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) := by
      have hsub : ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W ζ ^ (-1 / (p - 1)) ∂diskArea ≤
          ENNReal.ofReal C_core ^ (1 / (p - 1)) *
            ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ ζ ^ (-1 / (p - 1)) ∂diskArea := by
        calc ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W ζ ^ (-1 / (p - 1)) ∂diskArea
            ≤ ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1,
                ENNReal.ofReal C_core ^ (1 / (p - 1)) * W₀ ζ ^ (-1 / (p - 1)) ∂diskArea :=
              setLIntegral_mono' hE_meas hpt2
          _ = ENNReal.ofReal C_core ^ (1 / (p - 1)) *
                ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ ζ ^ (-1 / (p - 1)) ∂diskArea :=
              lintegral_const_mul _ (hW₀_meas.pow_const _)
      have hr := ENNReal.rpow_le_rpow hsub hp1.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp1.ne', ENNReal.rpow_one] at hr
      exact hr
    have hprod0 : ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea) *
        ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ ζ ^ (-1 / (p - 1)) ∂diskArea) ^
            (p - 1) ≤ ENNReal.ofReal ((4 * q / (q - 1)) ^ (2 * p / (q + 1))) := by
      refine le_trans ?_ hW₀_char
      rw [dyadicBekolleBonamiChar_def]
      exact le_iSup₂_of_le n k (le_iSup_of_le hk le_rfl)
    calc ((diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W z ∂diskArea) *
          ((diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W ζ ^ (-1 / (p - 1)) ∂diskArea) ^
              (p - 1)
        ≤ ((diskArea (dyadicSquare α n k))⁻¹ * (ENNReal.ofReal c_core⁻¹ *
              ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea)) *
            ((diskArea (dyadicSquare α n k))⁻¹ ^ (p - 1) * (ENNReal.ofReal C_core *
              (∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1,
                W₀ ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1))) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
            exact mul_le_mul' (mul_le_mul_right hi1 _) (mul_le_mul_right hi2 _)
      _ = (ENNReal.ofReal c_core⁻¹ * ENNReal.ofReal C_core) *
            (((diskArea (dyadicSquare α n k))⁻¹ *
              ∫⁻ z in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ z ∂diskArea) *
            ((diskArea (dyadicSquare α n k))⁻¹ *
              ∫⁻ ζ in dyadicSquare α n k ∩ ball (0 : ℂ) 1, W₀ ζ ^ (-1 / (p - 1)) ∂diskArea) ^
                (p - 1)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le]; ring
      _ ≤ (ENNReal.ofReal c_core⁻¹ * ENNReal.ofReal C_core) *
            ENNReal.ofReal ((4 * q / (q - 1)) ^ (2 * p / (q + 1))) := by gcongr
      _ ≤ ENNReal.ofReal (dyadicPowerExtCoreCharBound p q B L_w) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc_core_pos.le)
              (zero_le_one.trans hC_core_ge))]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [dyadicPowerExtCoreCharBound]
          rw [show c_core⁻¹ * C_core = C_core / c_core by ring]
          have hCc : 1 ≤ C_core / c_core :=
            (one_le_div hc_core_pos).mpr (hc_core_le.trans hC_core_ge)
          exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hCc hp.le) (by positivity)
  have hW_Bp : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p W :=
    ⟨hp, hW_ae_fin, hW_int, hW_char.trans_lt ENNReal.ofReal_lt_top⟩
  have hm1_const : IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) 4 m1 := by
    simpa only [ENNReal.rpow_one] using
      isPointwiseAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal one_pos le_rfl
        (fun z hz ↦ hm1_fin z hz.1)
  have hm2_const : IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) 4 m2 := by
    simpa only [ENNReal.rpow_one] using
      isPointwiseAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal one_pos le_rfl
        (fun z hz ↦ hm2_fin z hz.1)
  have hCconst_ge : 1 ≤ (C_core / c_core) * (4 : ℝ) ^ (4 * p / (3 * q + 1)) := by
    have h1 : 1 ≤ C_core / c_core := (one_le_div hc_core_pos).mpr (hc_core_le.trans hC_core_ge)
    have h2 : 1 ≤ (4 : ℝ) ^ (4 * p / (3 * q + 1)) := Real.one_le_rpow (by norm_num) (by positivity)
    exact (mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)).trans_eq' (one_mul 1)
  let C_nn : ℝ≥0 := ((C_core / c_core) * (4 : ℝ) ^ (4 * p / (3 * q + 1))).toNNReal
  have hW_const : IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C_nn W := by
    rw [isPointwiseAlmostConstOnTopHalvesWith_iff] at hm1_const hm2_const ⊢
    refine ⟨Real.one_le_toNNReal.mpr hCconst_ge, hW_fin_pt, fun n k hk z hz ζ hζ ↦ ?_⟩
    have hm1_4 : m1 z ≤ (4 : ℝ≥0∞) * m1 ζ := hm1_const.2.2 n k hk z hz ζ hζ
    have hm2_4 : m2 ζ ≤ (4 : ℝ≥0∞) * m2 z := hm2_const.2.2 n k hk ζ hζ z hz
    have hm2_inv : m2 z ^ (1 - p) ≤ (4 : ℝ≥0∞) ^ (p - 1) * m2 ζ ^ (1 - p) := by
      have hr := ennreal_rpow_le_rpow_of_nonpos (sub_nonpos.mpr hp.le) hm2_4
      rw [ENNReal.mul_rpow_of_ne_top (by norm_num) (hm2_fin z hz.2).2.ne,
        show (4 : ℝ≥0∞) ^ (1 - p) = ((4 : ℝ≥0∞) ^ (p - 1))⁻¹ by
          rw [show (1 - p : ℝ) = -(p - 1) by ring, ENNReal.rpow_neg]] at hr
      have hmul := mul_le_mul_right hr ((4 : ℝ≥0∞) ^ (p - 1))
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
        (ENNReal.rpow_lt_top_of_nonneg hp1.le (by norm_num)).ne, one_mul] at hmul
      exact hmul
    have hW₀_4 : W₀ z ≤ (4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) * W₀ ζ := by
      have heq_W₀ : ∀ x, W₀ x = (m1 x * m2 x ^ (1 - p)) ^ (4 / (3 * q + 1)) := fun x ↦ by
        dsimp [W₀, W₁, W₂]
        rw [← ENNReal.rpow_mul, mul_comm γ (1 - p), ENNReal.rpow_mul,
          ← ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, ← ENNReal.rpow_mul, hγη]
      rw [heq_W₀ z, heq_W₀ ζ]
      calc (m1 z * m2 z ^ (1 - p)) ^ (4 / (3 * q + 1))
          ≤ ((4 * m1 ζ) * ((4 : ℝ≥0∞) ^ (p - 1) * m2 ζ ^ (1 - p))) ^ (4 / (3 * q + 1)) :=
            ENNReal.rpow_le_rpow (mul_le_mul' hm1_4 hm2_inv) (by positivity)
        _ = ((4 : ℝ≥0∞) ^ p * (m1 ζ * m2 ζ ^ (1 - p))) ^ (4 / (3 * q + 1)) := by
            congr 1
            rw [show (4 * m1 ζ) * ((4 : ℝ≥0∞) ^ (p - 1) * m2 ζ ^ (1 - p)) =
                ((4 : ℝ≥0∞) * (4 : ℝ≥0∞) ^ (p - 1)) * (m1 ζ * m2 ζ ^ (1 - p)) by ring]
            nth_rw 1 [← ENNReal.rpow_one (4 : ℝ≥0∞)]
            rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
              show (1 : ℝ) + (p - 1) = p by ring]
        _ = (4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) * (m1 ζ * m2 ζ ^ (1 - p)) ^ (4 / (3 * q + 1)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              show p * (4 / (3 * q + 1)) = 4 * p / (3 * q + 1) by ring]
    have hCnn_eq : (C_nn : ℝ≥0∞) =
        ENNReal.ofReal c_core⁻¹ * (4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) * ENNReal.ofReal C_core := by
      rw [show (C_nn : ℝ≥0∞) = ENNReal.ofReal ((C_core / c_core) * (4 : ℝ) ^ (4 * p / (3 * q + 1)))
          from rfl,
        show (4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) = ENNReal.ofReal ((4 : ℝ) ^ (4 * p / (3 * q + 1)))
          by rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat],
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc_core_pos.le) (by positivity))]
      congr 1; ring
    rw [hCnn_eq]
    calc W z = ENNReal.ofReal c_core⁻¹ * (ENNReal.ofReal c_core * W z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
            inv_mul_cancel₀ hc_core_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c_core⁻¹ * W₀ z := by gcongr; exact (hsand z hz.2).1
      _ ≤ ENNReal.ofReal c_core⁻¹ * ((4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) * W₀ ζ) := by gcongr
      _ ≤ ENNReal.ofReal c_core⁻¹ *
            ((4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) * (ENNReal.ofReal C_core * W ζ)) := by
          gcongr; exact (hsand ζ hζ.2).2
      _ = ENNReal.ofReal c_core⁻¹ * (4 : ℝ≥0∞) ^ (4 * p / (3 * q + 1)) *
            ENNReal.ofReal C_core * W ζ := by ring
  have hW_osc :
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) (dyadicPowerExtCoreOscBound p q B L_w) W := by
    have hosc := hW_const.hasDyadicBddHypOscOnWith
    rwa [show (C_nn : ℝ) = (C_core / c_core) * (4 : ℝ) ^ (4 * p / (3 * q + 1)) from
      Real.coe_toNNReal _ (by positivity)] at hosc
  -- Bounds at `z = 0`
  have hm1_at0 : m1 0 = ∫⁻ u in Ω, f₁ u ∂diskArea :=
    dyadicBekolleBonamiMaximal_ball_indicator_at_zero hΩ_meas hΩ_sub f₁
  have hm2_at0 : m2 0 = ∫⁻ u in Ω, f₂ u ∂diskArea :=
    dyadicBekolleBonamiMaximal_ball_indicator_at_zero hΩ_meas hΩ_sub f₂
  have hI_w_fin : I_w < ∞ := (isDyadicBekolleBonamiBp_iff.mp hw_Bp).2.2.1
  have hw_ae_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞ :=
    (ae_restrict_mem hΩ_meas).mono fun u hu ↦
      (hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩
  have hI_w_pos : 0 < I_w :=
    setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos (hw_meas.pow_const q)
      (hw_ae_pos.mono fun _ h ↦ ENNReal.rpow_pos h.1 h.2.ne)
  have hW₀_at0_eq : W₀ 0 = (m1 0 * m2 0 ^ (1 - p)) ^ (4 / (3 * q + 1)) := by
    dsimp [W₀, W₁, W₂]
    rw [← ENNReal.rpow_mul, mul_comm γ (1 - p), ENNReal.rpow_mul,
      ← ENNReal.mul_rpow_of_nonneg _ _ hγ0.le, ← ENNReal.rpow_mul, hγη]
  have hW₀_zero_lo : ENNReal.ofReal ((2 : ℝ) ^ (-(4 / (3 * q + 1))) * B ^ (-(1 / q)) *
      A ^ ((1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p * (4 / (3 * q + 1)))) *
      I_w ^ (1 / q) ≤ W₀ 0 := by
    rw [← hm2_at0] at hm2_zero_hi
    rw [← hm1_at0] at hm1_zero_lo
    have hm2_inv0 := ennreal_rpow_le_rpow_of_nonpos (sub_nonpos.mpr hp.le) hm2_zero_hi
    rw [ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_ne_zero hΩ_pos.ne' hΩ_ne_top))
          (ENNReal.rpow_ne_top_of_ne_zero hI_w_pos.ne' hI_w_fin.ne),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_ne_zero hΩ_pos.ne' hΩ_ne_top),
      ENNReal.ofReal_rpow_of_pos (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num), show (1 / (p - 1)) * (1 - p) = -1 by field_simp; ring,
      ← Real.rpow_mul hB0.le, show (δ / p) * (1 - p) = -(δ * (p - 1) / p) by ring,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show -(δ / p) * (1 - p) = δ * (p - 1) / p by ring] at hm2_inv0
    have hcomb := ENNReal.rpow_le_rpow (mul_le_mul' hm1_zero_lo hm2_inv0)
      (by positivity : 0 ≤ 4 / (3 * q + 1))
    rw [← hW₀_at0_eq] at hcomb
    refine le_trans ?_ hcomb
    rw [← ENNReal.ofReal_toReal hΩ_ne_top, show (diskArea Ω).toReal = A from rfl]
    have hA_rpow : ∀ e : ℝ, ENNReal.ofReal A ^ e = ENNReal.ofReal (A ^ e) := fun e ↦
      ENNReal.ofReal_rpow_of_pos hA_pos
    simp_rw [hA_rpow]
    have hI_split :
        I_w ^ (1 / q) = (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p)) ^ (4 / (3 * q + 1)) := by
      rw [← ENNReal.rpow_add _ _ hI_w_pos.ne' hI_w_fin.ne, ← ENNReal.rpow_mul,
        show (δ / p + δ * (p - 1) / p) * (4 / (3 * q + 1)) = 1 / q by
          dsimp [δ]; field_simp; ring]
    have hrhs_eq : ENNReal.ofReal ((2 : ℝ) ^ (-(4 / (3 * q + 1))) * B ^ (-(1 / q)) *
          A ^ ((1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p * (4 / (3 * q + 1)))) *
        (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p)) ^ (4 / (3 * q + 1)) =
        (ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * B ^ (-δ) *
          A ^ ((1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p)) *
          (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p))) ^ (4 / (3 * q + 1)) := by
      conv_rhs =>
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hB0.le, ← Real.rpow_mul hA_pos.le,
          show (-1 : ℝ) * (4 / (3 * q + 1)) = -(4 / (3 * q + 1)) by ring,
          show (-δ) * (4 / (3 * q + 1)) = -(1 / q) by dsimp [δ]; field_simp]
    rw [hI_split, hrhs_eq]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hofR1 : ENNReal.ofReal (A ^ (1 + δ * (p - 1) / p)) * ENNReal.ofReal (B ^ (-(δ / p))) *
        I_w ^ (δ / p) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * B ^ (-(δ * (p - 1) / p))) *
          ENNReal.ofReal (A ^ ((1 / p + (1 - δ) * (p - 1) / p) * (1 - p))) *
          I_w ^ (δ * (p - 1) / p)) =
        ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * B ^ (-δ) *
          A ^ ((1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p)) *
        (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p)) := by
      rw [show ENNReal.ofReal (A ^ (1 + δ * (p - 1) / p)) * ENNReal.ofReal (B ^ (-(δ / p))) *
            I_w ^ (δ / p) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * B ^ (-(δ * (p - 1) / p))) *
              ENNReal.ofReal (A ^ ((1 / p + (1 - δ) * (p - 1) / p) * (1 - p))) *
              I_w ^ (δ * (p - 1) / p)) =
          (ENNReal.ofReal (A ^ (1 + δ * (p - 1) / p)) *
            ENNReal.ofReal (A ^ ((1 / p + (1 - δ) * (p - 1) / p) * (1 - p)))) *
          (ENNReal.ofReal (B ^ (-(δ / p))) *
            ENNReal.ofReal ((2 : ℝ) ^ (-1 : ℝ) * B ^ (-(δ * (p - 1) / p)))) *
          (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p)) by ring,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hA_pos,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      have hAe : (1 + δ * (p - 1) / p) + (1 / p + (1 - δ) * (p - 1) / p) * (1 - p) =
          (1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p := by field_simp; ring
      have hBe : B ^ (-(δ / p)) * ((2 : ℝ) ^ (-1 : ℝ) * B ^ (-(δ * (p - 1) / p))) =
          (2 : ℝ) ^ (-1 : ℝ) * B ^ (-δ) := by
        rw [mul_left_comm, ← Real.rpow_add hB0]
        congr 2; field_simp; ring
      rw [hAe, hBe, mul_comm (A ^ _)]
    exact hofR1.symm.le
  have hW₀_zero_hi : W₀ 0 ≤ ENNReal.ofReal ((2 : ℝ) ^ (4 / (3 * q + 1)) *
      A ^ (((2 - p) - δ) * (4 / (3 * q + 1)))) * I_w ^ (1 / q) := by
    rw [← hm1_at0] at hm1_zero_hi
    rw [← hm2_at0] at hm2_zero_lo
    have hm2_inv0 := ennreal_rpow_le_rpow_of_nonpos (sub_nonpos.mpr hp.le) hm2_zero_lo
    rw [ENNReal.mul_rpow_of_ne_top (ENNReal.rpow_ne_top_of_ne_zero hΩ_pos.ne' hΩ_ne_top)
          (ENNReal.rpow_ne_top_of_ne_zero hI_w_pos.ne' hI_w_fin.ne),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show -(δ / p) * (1 - p) = δ * (p - 1) / p by ring] at hm2_inv0
    have hcomb := ENNReal.rpow_le_rpow (mul_le_mul' hm1_zero_hi hm2_inv0)
      (by positivity : 0 ≤ 4 / (3 * q + 1))
    rw [← hW₀_at0_eq] at hcomb
    refine hcomb.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hΩ_ne_top, show (diskArea Ω).toReal = A from rfl]
    have hA_rpow : ∀ e : ℝ, ENNReal.ofReal A ^ e = ENNReal.ofReal (A ^ e) := fun e ↦
      ENNReal.ofReal_rpow_of_pos hA_pos
    simp_rw [hA_rpow]
    rw [show (ENNReal.ofReal 2 * ENNReal.ofReal (A ^ (1 - δ / p)) * I_w ^ (δ / p)) *
          (ENNReal.ofReal (A ^ ((1 + δ / p) * (1 - p))) * I_w ^ (δ * (p - 1) / p)) =
        ENNReal.ofReal (2 * A ^ ((2 - p) - δ)) *
          (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p)) by
      rw [show (ENNReal.ofReal 2 * ENNReal.ofReal (A ^ (1 - δ / p)) * I_w ^ (δ / p)) *
            (ENNReal.ofReal (A ^ ((1 + δ / p) * (1 - p))) * I_w ^ (δ * (p - 1) / p)) =
          (ENNReal.ofReal 2 * (ENNReal.ofReal (A ^ (1 - δ / p)) *
            ENNReal.ofReal (A ^ ((1 + δ / p) * (1 - p))))) *
          (I_w ^ (δ / p) * I_w ^ (δ * (p - 1) / p)) by ring,
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hA_pos,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 4; field_simp; ring]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul hA_pos.le, ← ENNReal.rpow_add _ _ hI_w_pos.ne' hI_w_fin.ne,
      ← ENNReal.rpow_mul,
      show (δ / p + δ * (p - 1) / p) * (4 / (3 * q + 1)) = 1 / q by dsimp [δ]; field_simp; ring]
  obtain ⟨h0_lo, h0_hi⟩ := hsand 0 (mem_ball_self one_pos)
  have hW_zero_lo : ENNReal.ofReal (dyadicPowerExtCoreZeroLower p q B L_w A) * I_w ^ (1 / q) ≤
      W 0 := by
    have hC0 : 0 < C_core := zero_lt_one.trans_le hC_core_ge
    calc ENNReal.ofReal (dyadicPowerExtCoreZeroLower p q B L_w A) * I_w ^ (1 / q)
        = ENNReal.ofReal C_core⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ (-(4 / (3 * q + 1))) *
            B ^ (-(1 / q)) * A ^ ((1 + δ * (p - 1) - (1 - δ) * (p - 1) ^ 2) / p *
              (4 / (3 * q + 1)))) * I_w ^ (1 / q)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC0.le)]; rfl
      _ ≤ ENNReal.ofReal C_core⁻¹ * W₀ 0 := by gcongr
      _ ≤ ENNReal.ofReal C_core⁻¹ * (ENNReal.ofReal C_core * W 0) := by gcongr
      _ = W 0 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC0.le),
            inv_mul_cancel₀ hC0.ne', ENNReal.ofReal_one, one_mul]
  have hW_zero_hi : W 0 ≤
      ENNReal.ofReal (dyadicPowerExtCoreZeroUpper p q B L_w A) * I_w ^ (1 / q) := by
    calc W 0 = ENNReal.ofReal c_core⁻¹ * (ENNReal.ofReal c_core * W 0) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le),
            inv_mul_cancel₀ hc_core_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c_core⁻¹ * W₀ 0 := by gcongr
      _ ≤ ENNReal.ofReal c_core⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ (4 / (3 * q + 1)) *
            A ^ (((2 - p) - δ) * (4 / (3 * q + 1)))) * I_w ^ (1 / q)) := by gcongr
      _ = ENNReal.ofReal (dyadicPowerExtCoreZeroUpper p q B L_w A) * I_w ^ (1 / q) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_core_pos.le)]; rfl
  exact ⟨fun z hz ↦ dyadicPowerExtCore_of_mem hz, hW_Bp, hW_char, hW_osc, hW_zero_lo, hW_zero_hi⟩

end Complex
