/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegrability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.MeasureTheory.Capacity.ChoquetSubadditivity

/-!
# Choquet $L^p$ Spaces, Choquet–Markov Inequalities, and Convergence in Capacity

This module develops Choquet $L^p$ norms, Choquet's Minkowski inequality for submodular normalized
capacities, Choquet–Markov tail inequalities (including general nondecreasing composition bounds),
and convergence theorems in capacity (implying convergence in distribution at continuity points of
the limiting distribution function and convergence of bounded uniformly continuous Choquet
expectations). All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MeasureTheory.choquetLpNormE`: extended Choquet $L^p$ norm `((C)∫_A (f ω)^p dμ)^{1/p}` for
  `f : Ω → ℝ≥0∞`.
* `MeasureTheory.choquetLpNorm`: real Choquet $L^p$ norm `((C)∫_A |f ω|^p dμ)^{1/p}` for
  `f : Ω → ℝ`.

## Main results

* `MeasureTheory.choquetLpNorm_nonneg`, `MeasureTheory.choquetLpNormE_const_mul`,
  `MeasureTheory.choquetLpNorm_const_mul`: nonnegativity and positive homogeneity for Choquet $L^p$
  norms.
* `MeasureTheory.choquetLpNormE_add_le`, `MeasureTheory.choquetLpNorm_add_le`: Choquet–Minkowski
  triangle inequalities for `1 ≤ p` under a submodular normalized capacity.
* `MeasureTheory.mul_measure_le_choquetIntegralE`,
  `MeasureTheory.mul_measure_le_choquetSetIntegral`,
  `MeasureTheory.mul_measure_ge_le_choquetSetIntegral`,
  `MeasureTheory.measure_le_choquetSetIntegral_comp_div`,
  `MeasureTheory.rpow_mul_measure_le_choquetSetIntegral`: Choquet–Markov tail inequalities in
  extended, strict-tail, closed-tail, general monotone-composition, and $L^p$ forms.
* `MeasureTheory.tendsto_measure_le_of_tendsto_in_capacity`: convergence in capacity implies
  convergence in distribution at continuity points of the limiting distribution function.
* `MeasureTheory.tendsto_choquetSetIntegral_of_tendsto_in_capacity`: convergence in capacity implies
  convergence of Choquet integrals for bounded uniformly continuous observables.

## References

* D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, Dordrecht, 1994,
  `doi:10.1007/978-94-017-2434-0`.
* Z. Wang and G. J. Klir, *Generalized Measure Theory*, Springer, New York, 2008,
  `doi:10.1007/978-0-387-76852-6`.

## Tags

Choquet integral, Choquet Lp norm, Choquet-Minkowski inequality, Choquet-Markov inequality,
convergence in capacity, submodular capacity
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

open ProbabilityTheory

section ChoquetLpMarkov

variable {Ω : Type*}

/-- Extended **Choquet $L^p$ norm** `‖f‖_{C,L^p(μ,A)} = ((C)∫_A (f ω)^p dμ)^{1/p}` for
`f : Ω → ℝ≥0∞` and exponent `p : ℝ`. -/
@[expose] noncomputable def choquetLpNormE (μ : Set Ω → ℝ) (A : Set Ω) (p : ℝ)
    (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  (choquetIntegralE μ A (fun ω ↦ (f ω) ^ p)) ^ (1 / p)

/-- Definitional unfolding of `MeasureTheory.choquetLpNormE`. -/
theorem choquetLpNormE_def (μ : Set Ω → ℝ) (A : Set Ω) (p : ℝ) (f : Ω → ℝ≥0∞) :
    choquetLpNormE μ A p f = (choquetIntegralE μ A (fun ω ↦ (f ω) ^ p)) ^ (1 / p) := rfl

/-- Real **Choquet $L^p$ norm** `‖f‖_{C,L^p(μ,A)} = ((C)∫_A |f ω|^p dμ)^{1/p}` for
`f : Ω → ℝ` and exponent `p : ℝ`. -/
@[expose] noncomputable def choquetLpNorm (μ : Set Ω → ℝ) (A : Set Ω) (p : ℝ) (f : Ω → ℝ) : ℝ :=
  (choquetSetIntegral μ A (fun ω ↦ |f ω| ^ p)) ^ (1 / p)

/-- Definitional unfolding of `MeasureTheory.choquetLpNorm`. -/
theorem choquetLpNorm_def (μ : Set Ω → ℝ) (A : Set Ω) (p : ℝ) (f : Ω → ℝ) :
    choquetLpNorm μ A p f = (choquetSetIntegral μ A (fun ω ↦ |f ω| ^ p)) ^ (1 / p) := rfl

variable [MeasurableSpace Ω]

private lemma measurableSet_gt_interL {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Measurable f) (t : ℝ) : MeasurableSet ({ω | t < f ω} ∩ A) :=
  (hf measurableSet_Ioi).inter hA

/-- Nonnegativity of `choquetLpNorm μ A p f`. -/
theorem choquetLpNorm_nonneg {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (p : ℝ) :
    0 ≤ choquetLpNorm μ A p f :=
  Real.rpow_nonneg
    (choquetSetIntegral_nonneg_of_isCapacity hμ hA ((continuous_abs.measurable.comp hf).pow_const p)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Positive homogeneity of `choquetLpNormE` for finite `c ≠ ⊤` and `p > 0`. -/
theorem choquetLpNormE_const_mul {μ : Set Ω → ℝ} (hμ : IsCapacity μ) (A : Set Ω)
    {p : ℝ} (hp : 0 < p) {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : Ω → ℝ≥0∞) :
    choquetLpNormE μ A p (fun ω ↦ c * f ω) = c * choquetLpNormE μ A p f := by
  have heq : (fun ω ↦ (c * f ω) ^ p) = fun ω ↦ c ^ p * (f ω) ^ p :=
    funext fun ω ↦ ENNReal.mul_rpow_of_nonneg c (f ω) hp.le
  rw [choquetLpNormE_def, choquetLpNormE_def, heq,
    choquetIntegralE_const_mul hμ A (ENNReal.rpow_ne_top_of_nonneg hp.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Positive homogeneity of `choquetLpNorm` for `p > 0` and `c : ℝ`. -/
theorem choquetLpNorm_const_mul {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (_hA : MeasurableSet A) {p : ℝ} (hp : 0 < p) (c : ℝ) {f : Ω → ℝ} (_hf : Measurable f) :
    choquetLpNorm μ A p (fun ω ↦ c * f ω) = |c| * choquetLpNorm μ A p f := by
  have heq : (fun ω ↦ |c * f ω| ^ p) = fun ω ↦ |c| ^ p * |f ω| ^ p := funext fun ω ↦ by
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f ω))]
  have hci : 0 ≤ choquetSetIntegral μ A (fun ω ↦ |f ω| ^ p) :=
    choquetSetIntegral_nonneg_of_isCapacity hμ _hA
      ((continuous_abs.measurable.comp _hf).pow_const p)
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [choquetLpNorm_def, choquetLpNorm_def, heq,
    choquetSetIntegral_const_mul hμ A (Real.rpow_nonneg (abs_nonneg c) p),
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hci,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma ennreal_rpow_convex {α β x y : ℝ≥0∞} {p : ℝ}
    (hαβ : α + β = 1) (hp : 1 ≤ p) :
    (α * x + β * y) ^ p ≤ α * x ^ p + β * y ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hxy : x = ⊤ ∨ y = ⊤
  · rcases hxy with rfl | rfl
    · by_cases hα : α = 0
      · have hβ : β = 1 := by simpa [hα] using hαβ
        simp [hα, hβ]
      · simp [ENNReal.mul_top hα, ENNReal.top_rpow_of_pos hp0]
    · by_cases hβ : β = 0
      · have hα : α = 1 := by simpa [hβ] using hαβ
        simp [hα, hβ]
      · simp [ENNReal.mul_top hβ, ENNReal.top_rpow_of_pos hp0]
  push Not at hxy
  rcases hxy with ⟨hx, hy⟩
  have hα_top : α ≠ ⊤ := fun h ↦ by simp [h] at hαβ
  have hβ_top : β ≠ ⊤ := fun h ↦ by simp [h] at hαβ
  have hαβ_real : α.toReal + β.toReal = 1 := by
    have h := congrArg ENNReal.toReal hαβ
    rwa [ENNReal.toReal_add hα_top hβ_top, ENNReal.toReal_one] at h
  have hreal := (convexOn_rpow hp).2 (x := x.toReal) (y := y.toReal)
    (Set.mem_Ici.mpr ENNReal.toReal_nonneg) (Set.mem_Ici.mpr ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hαβ_real
  have hcast_lhs : (α * x + β * y) ^ p =
      ENNReal.ofReal ((α.toReal * x.toReal + β.toReal * y.toReal) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hα_top, ENNReal.ofReal_toReal hβ_top,
      ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy]
  have hcast_rhs : α * x ^ p + β * y ^ p =
      ENNReal.ofReal (α.toReal * x.toReal ^ p + β.toReal * y.toReal ^ p) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
      ← ENNReal.ofReal_toReal hα_top, ← ENNReal.ofReal_toReal hβ_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hcast_lhs, hcast_rhs]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma ennreal_div_mul_div_cancel {x s y : ℝ≥0∞} (hx0 : x ≠ 0) (hx_top : x ≠ ⊤) :
    (x / s) * (y / x) = y / s := by
  calc (x / s) * (y / x) = (x * x⁻¹) * (y * s⁻¹) := by simp only [div_eq_mul_inv]; ac_rfl
    _ = y / s := by rw [ENNReal.mul_inv_cancel hx0 hx_top, one_mul, div_eq_mul_inv]

private lemma choquetIntegralE_div_rpow_le_one {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    (A : Set Ω) {p : ℝ} (hp : 0 < p) {f : Ω → ℝ≥0∞} {a' : ℝ≥0∞}
    (ha'0 : 0 < a') (ha'_top : a' ≠ ⊤) (hle : choquetLpNormE μ A p f ≤ a') :
    choquetIntegralE μ A (fun ω ↦ (f ω / a') ^ p) ≤ 1 := by
  have heq : (fun ω ↦ (f ω / a') ^ p) = fun ω ↦ (a'⁻¹) ^ p * (f ω) ^ p :=
    funext fun ω ↦ by rw [div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have ha'inv_top : (a'⁻¹) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.inv_ne_top.mpr ha'0.ne')
  have h_int : choquetIntegralE μ A (fun ω ↦ (f ω) ^ p) = (choquetLpNormE μ A p f) ^ p := by
    rw [choquetLpNormE_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [heq, choquetIntegralE_const_mul hμ A ha'inv_top, h_int,
    ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hmul1 : a'⁻¹ * choquetLpNormE μ A p f ≤ 1 :=
    (mul_le_mul' le_rfl hle).trans_eq (ENNReal.inv_mul_cancel ha'0.ne' ha'_top)
  exact (ENNReal.rpow_le_rpow hmul1 hp.le).trans_eq (ENNReal.one_rpow p)

/-- **Choquet–Minkowski inequality (extended nonnegative form)**: for a submodular normalized
capacity `μ`, `1 ≤ p`, and measurable `f, g : Ω → ℝ≥0∞`,
`choquetLpNormE μ A p (f + g) ≤ choquetLpNormE μ A p f + choquetLpNormE μ A p g`. -/
theorem choquetLpNormE_add_le {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {p : ℝ} (hp : 1 ≤ p) {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    choquetLpNormE μ A p (fun ω ↦ f ω + g ω) ≤
      choquetLpNormE μ A p f + choquetLpNormE μ A p g := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set a : ℝ≥0∞ := choquetLpNormE μ A p f
  set b : ℝ≥0∞ := choquetLpNormE μ A p g
  by_cases hab_top : a = ⊤ ∨ b = ⊤
  · rcases hab_top with ha | hb
    · rw [ha, top_add]; exact le_top
    · rw [hb, add_top]; exact le_top
  push Not at hab_top
  rcases hab_top with ⟨ha_top, hb_top⟩
  -- Step 1: Perturb finite norms `a, b` by `ε / 2` to form strictly positive denominators `a', b'`.
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast half_pos hε
  let δ : ℝ≥0∞ := ((ε / 2 : ℝ≥0) : ℝ≥0∞)
  let a' : ℝ≥0∞ := a + δ
  let b' : ℝ≥0∞ := b + δ
  let s : ℝ≥0∞ := a' + b'
  have ha'_pos : 0 < a' := lt_of_lt_of_le hε2 le_add_self
  have hb'_pos : 0 < b' := lt_of_lt_of_le hε2 le_add_self
  have hs_pos : 0 < s := lt_of_lt_of_le ha'_pos le_self_add
  have ha'_top : a' ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha_top, ENNReal.coe_ne_top⟩
  have hb'_top : b' ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hb_top, ENNReal.coe_ne_top⟩
  have hs_top : s ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha'_top, hb'_top⟩
  have hsum_ab : a' / s + b' / s = 1 := by
    rw [← ENNReal.add_div, ENNReal.div_self hs_pos.ne' hs_top]
  -- Step 2: Apply convexity of `t ↦ t ^ p` pointwise and integrate via Choquet subadditivity.
  have hpt : ∀ ω : Ω, ((f ω + g ω) / s) ^ p ≤
      (a' / s) * (f ω / a') ^ p + (b' / s) * (g ω / b') ^ p := fun ω ↦ by
    have hsplit : (f ω + g ω) / s = (a' / s) * (f ω / a') + (b' / s) * (g ω / b') := by
      rw [ennreal_div_mul_div_cancel ha'_pos.ne' ha'_top,
        ennreal_div_mul_div_cancel hb'_pos.ne' hb'_top, ← ENNReal.add_div]
    rw [hsplit]
    exact ennreal_rpow_convex hsum_ab hp
  have hmL : Measurable (fun ω ↦ ((f ω + g ω) / s) ^ p) :=
    ((hf.add hg).div_const s).pow_const p
  have hm1 : Measurable (fun ω ↦ (a' / s) * (f ω / a') ^ p) :=
    measurable_const.mul ((hf.div_const a').pow_const p)
  have hm2 : Measurable (fun ω ↦ (b' / s) * (g ω / b') ^ p) :=
    measurable_const.mul ((hg.div_const b').pow_const p)
  have h_fdiv :=
    choquetIntegralE_div_rpow_le_one hμ.toIsCapacity A hp_pos ha'_pos ha'_top le_self_add
  have h_gdiv :=
    choquetIntegralE_div_rpow_le_one hμ.toIsCapacity A hp_pos hb'_pos hb'_top le_self_add
  have hle1 : choquetIntegralE μ A (fun ω ↦ ((f ω + g ω) / s) ^ p) ≤ 1 :=
    calc choquetIntegralE μ A (fun ω ↦ ((f ω + g ω) / s) ^ p)
        ≤ choquetIntegralE μ A (fun ω ↦ (a' / s) * (f ω / a') ^ p) +
            choquetIntegralE μ A (fun ω ↦ (b' / s) * (g ω / b') ^ p) :=
          (choquetIntegralE_mono hμ.toIsCapacity hA hmL (hm1.add hm2) fun ω _ ↦ hpt ω).trans
            (choquetIntegralE_add_le hμ hA hm1 hm2)
      _ = (a' / s) * choquetIntegralE μ A (fun ω ↦ (f ω / a') ^ p) +
            (b' / s) * choquetIntegralE μ A (fun ω ↦ (g ω / b') ^ p) := by
          rw [choquetIntegralE_const_mul hμ.toIsCapacity A (ENNReal.div_ne_top ha'_top hs_pos.ne'),
            choquetIntegralE_const_mul hμ.toIsCapacity A (ENNReal.div_ne_top hb'_top hs_pos.ne')]
      _ ≤ (a' / s) * 1 + (b' / s) * 1 :=
          add_le_add (mul_le_mul' le_rfl h_fdiv) (mul_le_mul' le_rfl h_gdiv)
      _ = 1 := by simpa only [mul_one] using hsum_ab
  -- Step 3: Rescale back by `s = a + b + ε`.
  have hnorm : choquetLpNormE μ A p (fun ω ↦ f ω + g ω) ≤ s := by
    have heq : (fun ω ↦ f ω + g ω) = fun ω ↦ s * ((f ω + g ω) / s) := funext fun ω ↦ by
      rw [ENNReal.mul_div_cancel' (fun h ↦ absurd h hs_pos.ne') (fun h ↦ absurd h hs_top)]
    rw [heq, choquetLpNormE_const_mul hμ.toIsCapacity A hp_pos hs_top, choquetLpNormE_def]
    calc s * (choquetIntegralE μ A (fun ω ↦ ((f ω + g ω) / s) ^ p)) ^ (1 / p)
        ≤ s * 1 ^ (1 / p) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hle1 (one_div_nonneg.mpr hp_pos.le))
      _ = s := by simp
  have hs_eq : s = a + b + (ε : ℝ≥0∞) := by
    have hδδ : δ + δ = (ε : ℝ≥0∞) := by dsimp only [δ]; rw [← ENNReal.coe_add, add_halves ε]
    calc s = (a + δ) + (b + δ) := rfl
      _ = a + b + (δ + δ) := by ac_rfl
      _ = a + b + (ε : ℝ≥0∞) := by rw [hδδ]
  exact hnorm.trans_eq hs_eq

private lemma choquetLpNormE_ofReal_abs {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {p : ℝ} (hp : 0 < p) {h : Ω → ℝ}
    (hh_int : ChoquetIntegrable μ A (fun ω ↦ |h ω| ^ p)) :
    choquetLpNormE μ A p (fun ω ↦ ENNReal.ofReal |h ω|) =
      ENNReal.ofReal (choquetLpNorm μ A p h) := by
  have hpow : (fun ω ↦ (ENNReal.ofReal |h ω|) ^ p) = fun ω ↦ ENNReal.ofReal (|h ω| ^ p) :=
    funext fun ω ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (h ω)) hp.le
  have hnn : 0 ≤ choquetSetIntegral μ A (fun ω ↦ |h ω| ^ p) :=
    choquetSetIntegral_nonneg_of_isCapacity hμ hA hh_int.1
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [choquetLpNormE_def, hpow,
    choquetIntegralE_ofReal hμ hA hh_int fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _,
    choquetLpNorm_def, ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.mpr hp.le)]

/-- **Choquet–Minkowski inequality (real-valued form)**: for a submodular normalized capacity `μ`,
`1 ≤ p`, and measurable `f, g : Ω → ℝ` with `|f|^p` and `|g|^p` Choquet integrable on `A`,
`|f + g|^p` is Choquet integrable on `A` and
`choquetLpNorm μ A p (f + g) ≤ choquetLpNorm μ A p f + choquetLpNorm μ A p g`. -/
theorem choquetLpNorm_add_le {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {p : ℝ} (hp : 1 ≤ p) {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf_int : ChoquetIntegrable μ A (fun ω ↦ |f ω| ^ p))
    (hg_int : ChoquetIntegrable μ A (fun ω ↦ |g ω| ^ p)) :
    ChoquetIntegrable μ A (fun ω ↦ |f ω + g ω| ^ p) ∧
      choquetLpNorm μ A p (f + g) ≤ choquetLpNorm μ A p f + choquetLpNorm μ A p g := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |f ω|
  let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |g ω|
  have hF_m : Measurable F := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
  have hG_m : Measurable G := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg)
  have hF_norm := choquetLpNormE_ofReal_abs hμ.toIsCapacity hA hp_pos hf_int
  have hG_norm := choquetLpNormE_ofReal_abs hμ.toIsCapacity hA hp_pos hg_int
  -- Step 1: Apply the extended Choquet-Minkowski bound to `|f|` and `|g|` to deduce integrability.
  have hminkE := choquetLpNormE_add_le hμ hA hp hF_m hG_m
  have hFG_pow_lt : choquetIntegralE μ A (fun ω ↦ (F ω + G ω) ^ p) < ⊤ := by
    have hlt_norm : choquetLpNormE μ A p (fun ω ↦ F ω + G ω) < ⊤ := by
      refine lt_of_le_of_lt hminkE ?_
      rw [hF_norm, hG_norm]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    have hpow_eq : choquetIntegralE μ A (fun ω ↦ (F ω + G ω) ^ p) =
        (choquetLpNormE μ A p (fun ω ↦ F ω + G ω)) ^ p := by
      rw [choquetLpNormE_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [hpow_eq]
    exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le hlt_norm.ne
  have hpt_le : ∀ ω : Ω, (ENNReal.ofReal |f ω + g ω|) ^ p ≤ (F ω + G ω) ^ p := fun ω ↦ by
    rw [← ENNReal.ofReal_add (abs_nonneg (f ω)) (abs_nonneg (g ω))]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_add_le _ _)) hp_pos.le
  have hFG_int : choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (|f ω + g ω| ^ p)) ≤
      choquetIntegralE μ A (fun ω ↦ (F ω + G ω) ^ p) :=
    choquetIntegralE_mono hμ.toIsCapacity hA
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp (hf.add hg)).pow_const p))
      ((hF_m.add hG_m).pow_const p) fun ω _ ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        exact hpt_le ω
  have hci : ChoquetIntegrable μ A (fun ω ↦ |f ω + g ω| ^ p) :=
    (choquetIntegralE_ofReal_lt_top_iff hμ.toIsCapacity hA
      ((continuous_abs.measurable.comp (hf.add hg)).pow_const p)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp (lt_of_le_of_lt hFG_int hFG_pow_lt)
  refine ⟨hci, ?_⟩
  -- Step 2: Convert the extended norm inequality back to the real Choquet Lp norm.
  have hmonoE : choquetLpNormE μ A p (fun ω ↦ ENNReal.ofReal |f ω + g ω|) ≤
      choquetLpNormE μ A p (fun ω ↦ F ω + G ω) := by
    rw [choquetLpNormE_def, choquetLpNormE_def]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp_pos.le)
    exact choquetIntegralE_mono hμ.toIsCapacity hA
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf.add hg))).pow_const p)
      ((hF_m.add hG_m).pow_const p) fun ω _ ↦ hpt_le ω
  have hfg_E_le := hmonoE.trans hminkE
  have hnorm_fg : choquetLpNormE μ A p (fun ω ↦ ENNReal.ofReal |f ω + g ω|) =
      ENNReal.ofReal (choquetLpNorm μ A p (f + g)) :=
    choquetLpNormE_ofReal_abs hμ.toIsCapacity hA hp_pos hci
  rw [hnorm_fg, hF_norm, hG_norm, ← ENNReal.ofReal_add
    (choquetLpNorm_nonneg hμ.toIsCapacity hA hf p)
    (choquetLpNorm_nonneg hμ.toIsCapacity hA hg p)] at hfg_E_le
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (choquetLpNorm_nonneg hμ.toIsCapacity hA hf p)
    (choquetLpNorm_nonneg hμ.toIsCapacity hA hg p))).mp hfg_E_le

/-- **Choquet Markov inequality (extended form)**:
`ENNReal.ofReal t * ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A)) ≤ choquetIntegralE μ A f`.
-/
theorem mul_measure_le_choquetIntegralE {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    ENNReal.ofReal t * ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A)) ≤
      choquetIntegralE μ A f := by
  calc ENNReal.ofReal t * ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A))
      = ∫⁻ _ in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (μ ({ω | ENNReal.ofReal s < f ω} ∩ A)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal ?_
          exact hμ.mono ((hf measurableSet_Ioi).inter hA) ((hf measurableSet_Ioi).inter hA)
            fun ω ⟨h, ha⟩ ↦ ⟨(ENNReal.ofReal_le_ofReal hs.2).trans_lt h, ha⟩
    _ ≤ choquetIntegralE μ A f := by
          rw [choquetIntegralE_def]
          exact lintegral_mono_set Set.Ioc_subset_Ioi_self

/-- **Choquet Markov inequality (real strict-tail form)**: for a normalized capacity `μ`,
nonnegative `f`, and `t > 0`, `t * μ ({ω | t < f ω} ∩ A) ≤ choquetSetIntegral μ A f`. -/
theorem mul_measure_le_choquetSetIntegral {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω)
    {t : ℝ} (ht : 0 < t) :
    t * μ ({ω | t < f ω} ∩ A) ≤ choquetSetIntegral μ A f := by
  have hE := mul_measure_le_choquetIntegralE hμ hA (ENNReal.measurable_ofReal.comp hf.1) t
  have heq : {ω | ENNReal.ofReal t < ENNReal.ofReal (f ω)} ∩ A = {ω | t < f ω} ∩ A := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  change ENNReal.ofReal t * ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < ENNReal.ofReal (f ω)} ∩ A)) ≤
    choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω)) at hE
  rw [heq, choquetIntegralE_ofReal hμ hA hf hf0, ← ENNReal.ofReal_mul ht.le] at hE
  exact (ENNReal.ofReal_le_ofReal_iff
    (choquetSetIntegral_nonneg_of_isCapacity hμ hA hf.1 hf0)).mp hE

/-- **Choquet Markov inequality (real closed-tail form)**: for a normalized capacity `μ`,
nonnegative Choquet-integrable `f`, and `a ≥ 0`,
`a * μ ({ω | a ≤ f ω} ∩ A) ≤ choquetSetIntegral μ A f`. -/
theorem mul_measure_ge_le_choquetSetIntegral {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω)
    {a : ℝ} (ha : 0 ≤ a) :
    a * μ ({ω | a ≤ f ω} ∩ A) ≤ choquetSetIntegral μ A f := by
  have hm_ge : MeasurableSet ({ω | a ≤ f ω} ∩ A) := (hf.1 measurableSet_Ici).inter hA
  rcases eq_or_lt_of_le ha with rfl | _ha_pos
  · simp only [zero_mul]
    exact choquetSetIntegral_nonneg_of_isCapacity hμ hA hf.1 hf0
  · have hloc : IntegrableOn (fun _ : ℝ ↦ μ ({ω | a ≤ f ω} ∩ A)) (Set.Ioo 0 a) volume :=
      integrableOn_const (hs := (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne)
    have hmono : IntegrableOn (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioo 0 a) volume :=
      hf.2.1.mono_set Set.Ioo_subset_Ioi_self
    have hle1 : a * μ ({ω | a ≤ f ω} ∩ A) ≤ ∫ t in Set.Ioo 0 a, μ ({ω | t < f ω} ∩ A) := by
      have hconst : a * μ ({ω | a ≤ f ω} ∩ A) = ∫ _ in Set.Ioo 0 a, μ ({ω | a ≤ f ω} ∩ A) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le ha, sub_zero, smul_eq_mul]
      rw [hconst]
      refine setIntegral_mono_on hloc hmono measurableSet_Ioo fun t ht ↦ ?_
      exact hμ.mono hm_ge (measurableSet_gt_interL hA hf.1 t) fun ω ⟨hfa, hωA⟩ ↦
        ⟨lt_of_lt_of_le ht.2 hfa, hωA⟩
    have hle2 : ∫ t in Set.Ioo 0 a, μ ({ω | t < f ω} ∩ A) ≤ choquetSetIntegral μ A f := by
      rw [choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ hA hf.1 hf0]
      exact setIntegral_mono_set hf.2.1
        (Eventually.of_forall fun t ↦ hμ.nonneg (measurableSet_gt_interL hA hf.1 t))
        (Eventually.of_forall Set.Ioo_subset_Ioi_self)
    exact hle1.trans hle2

/-- **Generalized Choquet Markov inequality**: if `φ : [0, ∞) → [0, ∞)` is nondecreasing and
nonnegative on `[0, ∞)` with `φ a > 0` (`0 ≤ a`), then for measurable nonnegative `f` on `A` with
`φ ∘ f` Choquet integrable on `A`,
`μ ({ω | a ≤ f ω} ∩ A) ≤ choquetSetIntegral μ A (fun ω ↦ φ (f ω)) / φ a`. -/
theorem measure_le_choquetSetIntegral_comp_div {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω ∈ A, 0 ≤ f ω)
    {φ : ℝ → ℝ} (hφ_mono : MonotoneOn φ (Set.Ici 0)) (hφ0 : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ φ x)
    (hφ_int : ChoquetIntegrable μ A (fun ω ↦ φ (f ω))) {a : ℝ} (ha0 : 0 ≤ a) (hφa : 0 < φ a) :
    μ ({ω | a ≤ f ω} ∩ A) ≤ choquetSetIntegral μ A (fun ω ↦ φ (f ω)) / φ a := by
  have hm_ge : MeasurableSet ({ω | a ≤ f ω} ∩ A) := (hf measurableSet_Ici).inter hA
  have hsub : {ω | a ≤ f ω} ∩ A ⊆ {ω | φ a ≤ φ (f ω)} ∩ A := fun ω ⟨hfa, hωA⟩ ↦
    ⟨hφ_mono ha0 (hf0 ω hωA) hfa, hωA⟩
  have h1 : μ ({ω | a ≤ f ω} ∩ A) ≤ μ ({ω | φ a ≤ φ (f ω)} ∩ A) :=
    hμ.mono hm_ge ((hφ_int.1 measurableSet_Ici).inter hA) hsub
  have h2 := mul_measure_ge_le_choquetSetIntegral hμ hA hφ_int
    (fun ω hωA ↦ hφ0 (f ω) (hf0 ω hωA)) hφa.le
  rw [le_div_iff₀ hφa, mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 hφa.le).trans h2

/-- **Choquet $L^p$ Markov inequality**: for a normalized capacity `μ`, measurable `f`, `p ≥ 0`, and
`t > 0`, `t ^ p * μ ({ω | t < |f ω|} ∩ A) ≤ choquetSetIntegral μ A (fun ω ↦ |f ω| ^ p)`. -/
theorem rpow_mul_measure_le_choquetSetIntegral {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {p : ℝ} (hp : 0 ≤ p) {f : Ω → ℝ} (hf_m : Measurable f)
    (hf : ChoquetIntegrable μ A (fun ω ↦ |f ω| ^ p)) {t : ℝ} (ht : 0 < t) :
    t ^ p * μ ({ω | t < |f ω|} ∩ A) ≤ choquetSetIntegral μ A (fun ω ↦ |f ω| ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [Real.rpow_zero, one_mul, choquetSetIntegral_const_of_isCapacity hμ A 1]
    exact hμ.mono (((continuous_abs.measurable.comp hf_m) measurableSet_Ioi).inter hA) hA
      Set.inter_subset_right
  · have hmk := mul_measure_le_choquetSetIntegral hμ hA hf
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_pos_of_pos ht p)
    have hset : {ω | t ^ p < |f ω| ^ p} ∩ A = {ω | t < |f ω|} ∩ A := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_left fun _ ↦ Real.rpow_lt_rpow_iff ht.le (abs_nonneg _) hp_pos
    rwa [hset] at hmk

/-- **Convergence in capacity implies convergence in distribution**: if `μ` is a subadditive
normalized capacity and `f_n → g` in `μ`-capacity, then `μ {ω | f n ω ≤ x} → μ {ω | g ω ≤ x}`
at every continuity point `x` of `t ↦ μ {ω | g ω ≤ t}`. -/
theorem tendsto_measure_le_of_tendsto_in_capacity {μ : Set Ω → ℝ}
    (hμ : IsSubadditiveCapacity μ) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hconv : ∀ ε > (0 : ℝ), Tendsto (fun n ↦ μ {ω | ε ≤ |f n ω - g ω|}) atTop (𝓝 0))
    {x : ℝ} (hcont : ContinuousAt (fun t ↦ μ {ω | g ω ≤ t}) x) :
    Tendsto (fun n ↦ μ {ω | f n ω ≤ x}) atTop (𝓝 (μ {ω | g ω ≤ x})) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont (δ / 2) (half_pos hδ)
  let ε : ℝ := r / 2
  have hε : 0 < ε := half_pos hr
  have h_plus : |μ {ω | g ω ≤ x + ε} - μ {ω | g ω ≤ x}| < δ / 2 :=
    hball (by simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε] using half_lt_self hr)
  have h_minus : |μ {ω | g ω ≤ x - ε} - μ {ω | g ω ≤ x}| < δ / 2 :=
    hball (by
      simpa only [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε] using half_lt_self hr)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv ε hε) (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_small : μ {ω | ε ≤ |f n ω - g ω|} < δ / 2 := by
    have hnn : 0 ≤ μ {ω | ε ≤ |f n ω - g ω|} :=
      hμ.nonneg ((continuous_abs.measurable.comp ((hf n).sub hg)) measurableSet_Ici)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hN n hn
  have h_upper_sub : {ω | f n ω ≤ x} ⊆ {ω | g ω ≤ x + ε} ∪ {ω | ε ≤ |f n ω - g ω|} := by
    intro ω hω
    by_cases hdiff : ε ≤ |f n ω - g ω|
    · exact Or.inr hdiff
    · left
      have hlt := abs_lt.mp (not_le.mp hdiff)
      change g ω ≤ x + ε
      change f n ω ≤ x at hω
      linarith
  have h_lower_sub : {ω | g ω ≤ x - ε} ⊆ {ω | f n ω ≤ x} ∪ {ω | ε ≤ |f n ω - g ω|} := by
    intro ω hω
    by_cases hdiff : ε ≤ |f n ω - g ω|
    · exact Or.inr hdiff
    · left
      have hlt := abs_lt.mp (not_le.mp hdiff)
      change f n ω ≤ x
      change g ω ≤ x - ε at hω
      linarith
  have hm_fn : MeasurableSet {ω | f n ω ≤ x} := (hf n) measurableSet_Iic
  have hm_gp : MeasurableSet {ω | g ω ≤ x + ε} := hg measurableSet_Iic
  have hm_gm : MeasurableSet {ω | g ω ≤ x - ε} := hg measurableSet_Iic
  have hm_diff : MeasurableSet {ω | ε ≤ |f n ω - g ω|} :=
    (continuous_abs.measurable.comp ((hf n).sub hg)) measurableSet_Ici
  have h1 : μ {ω | f n ω ≤ x} ≤ μ {ω | g ω ≤ x + ε} + μ {ω | ε ≤ |f n ω - g ω|} :=
    (hμ.mono hm_fn (hm_gp.union hm_diff) h_upper_sub).trans (hμ.union_le hm_gp hm_diff)
  have h2 : μ {ω | g ω ≤ x - ε} ≤ μ {ω | f n ω ≤ x} + μ {ω | ε ≤ |f n ω - g ω|} :=
    (hμ.mono hm_gm (hm_fn.union hm_diff) h_lower_sub).trans (hμ.union_le hm_fn hm_diff)
  have h_plus' := abs_lt.mp h_plus
  have h_minus' := abs_lt.mp h_minus
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma choquetIntegrable_of_bounded {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ ω, |f ω| ≤ B) :
    ChoquetIntegrable μ A f :=
  (choquetIntegrable_add_const_iff hμ hA hf B).mp <|
    (choquetIntegrable_const hμ A (2 * B)).of_nonneg_le hμ hA (hf.add_const B)
      (fun ω _ ↦ by linarith [neg_abs_le (f ω), hB ω])
      (fun ω _ ↦ by linarith [le_abs_self (f ω), hB ω])

private lemma dist_le_of_ball_lt_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ)
    {δ η : ℝ} (hδ : 0 < δ) (hball : ∀ {u v : ℝ}, dist u v < δ → dist (φ u) (φ v) < η)
    {u v : ℝ} (huv : dist u v ≤ δ) : dist (φ u) (φ v) ≤ η := by
  have hclosed : IsClosed {x : ℝ | dist (φ x) (φ v) ≤ η} :=
    isClosed_le (hφ.dist continuous_const) continuous_const
  have hsub : Metric.ball v δ ⊆ {x : ℝ | dist (φ x) (φ v) ≤ η} :=
    fun _ hx ↦ (hball (Metric.mem_ball.mp hx)).le
  exact hclosed.closure_subset_iff.mpr hsub
    ((closure_ball v hδ.ne').symm ▸ Metric.mem_closedBall.mpr huv)

private lemma choquetSetIntegral_univ_indicator_one {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {E : Set Ω} (hE : MeasurableSet E) :
    choquetSetIntegral μ Set.univ (E.indicator (fun _ ↦ (1 : ℝ))) = μ E := by
  rw [choquetSetIntegral_eq_setIntegral_Ioi_of_nonneg hμ MeasurableSet.univ
    (measurable_const.indicator hE) (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  have heq : Set.EqOn (fun t ↦ μ ({ω | t < E.indicator (fun _ ↦ (1 : ℝ)) ω} ∩ Set.univ))
      ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ μ E)) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    by_cases ht1 : t < 1
    · have hs : {ω | t < E.indicator (fun _ ↦ (1 : ℝ)) ω} ∩ Set.univ = E := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true]
        by_cases hω : ω ∈ E <;> simp [hω, ht1, ht.not_gt]
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨Set.mem_Ioi.mp ht, ht1⟩
      rw [Set.indicator_of_mem ht_mem, hs]
    · have hs : {ω | t < E.indicator (fun _ ↦ (1 : ℝ)) ω} ∩ Set.univ = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false]
        by_cases hω : ω ∈ E <;> simp [hω, ht1, ht.not_gt]
      have hnot : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ ht1 h.2
      rw [Set.indicator_of_notMem hnot, hs, hμ.map_empty]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, ← integral_indicator measurableSet_Ioi,
    Set.indicator_indicator, Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self,
    integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]

/-- **Convergence in capacity for bounded uniformly continuous observables**: if `μ` is a
submodular normalized capacity, `X_n → X₀` in `μ`-capacity, and `φ : ℝ → ℝ` is bounded and
uniformly continuous, then
`choquetSetIntegral μ Set.univ (φ ∘ X_n) → choquetSetIntegral μ Set.univ (φ ∘ X₀)`. -/
theorem tendsto_choquetSetIntegral_of_tendsto_in_capacity {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hX₀ : Measurable X₀)
    (hconv : ∀ ε > (0 : ℝ), Tendsto (fun n ↦ μ {ω | ε < |X n ω - X₀ ω|}) atTop (𝓝 0))
    {φ : ℝ → ℝ} (hφ_uc : UniformContinuous φ) {B : ℝ} (hφ_bd : ∀ x, |φ x| ≤ B) :
    Tendsto (fun n ↦ choquetSetIntegral μ Set.univ (fun ω ↦ φ (X n ω)))
      atTop (𝓝 (choquetSetIntegral μ Set.univ (fun ω ↦ φ (X₀ ω)))) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hφ_bd 0)
  have hφ_m : Continuous φ := hφ_uc.continuous
  have hci₀ : ChoquetIntegrable μ Set.univ (fun ω ↦ φ (X₀ ω)) :=
    choquetIntegrable_of_bounded hμ.toIsCapacity MeasurableSet.univ (hφ_m.measurable.comp hX₀)
      B fun ω ↦ hφ_bd _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hφ_uc (ε / 2) (half_pos hε)
  have hB_pos : 0 < 2 * B + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv δ hδ) (ε / (2 * (2 * B + 1))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hci_n : ChoquetIntegrable μ Set.univ (fun ω ↦ φ (X n ω)) :=
    choquetIntegrable_of_bounded hμ.toIsCapacity MeasurableSet.univ (hφ_m.measurable.comp (hX n))
      B fun ω ↦ hφ_bd _
  let d : Ω → ℝ := fun ω ↦ |φ (X n ω) - φ (X₀ ω)|
  have hd_m : Measurable d :=
    continuous_abs.measurable.comp ((hφ_m.measurable.comp (hX n)).sub (hφ_m.measurable.comp hX₀))
  have hd_bd : ∀ ω, |d ω| ≤ 2 * B := fun ω ↦ by
    rw [abs_of_nonneg (abs_nonneg _)]
    calc |φ (X n ω) - φ (X₀ ω)| ≤ |φ (X n ω)| + |φ (X₀ ω)| := abs_sub _ _
      _ ≤ B + B := add_le_add (hφ_bd _) (hφ_bd _)
      _ = 2 * B := by ring
  have hd_ci : ChoquetIntegrable μ Set.univ d :=
    choquetIntegrable_of_bounded hμ.toIsCapacity MeasurableSet.univ hd_m (2 * B) hd_bd
  have hdiff : |choquetSetIntegral μ Set.univ (fun ω ↦ φ (X n ω)) -
      choquetSetIntegral μ Set.univ (fun ω ↦ φ (X₀ ω))| ≤ choquetSetIntegral μ Set.univ d :=
    abs_choquetSetIntegral_sub_le_of_integrable hμ MeasurableSet.univ hci_n hci₀ hd_ci
  let E : Set Ω := {ω | δ < |X n ω - X₀ ω|}
  have hE : MeasurableSet E := (continuous_abs.measurable.comp ((hX n).sub hX₀)) measurableSet_Ioi
  have hμE_lt : μ E < ε / (2 * (2 * B + 1)) := by
    have hnn : 0 ≤ μ E := hμ.nonneg hE
    have hN' := hN n hn
    change dist (μ E) 0 < ε / (2 * (2 * B + 1)) at hN'
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN'
  -- Step 1: Dominate `|φ(X n) - φ(X₀)|` by `2 * B * 1_E + ε / 2` using uniform continuity.
  have hpt : ∀ ω ∈ (Set.univ : Set Ω), d ω ≤
      (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω + ε / 2 := fun ω _ ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, mul_one]
      have h1 : d ω ≤ 2 * B := by
        have h := hd_bd ω; rwa [abs_of_nonneg (abs_nonneg _)] at h
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, zero_add]
      exact dist_le_of_ball_lt_of_continuous hφ_m hδ (fun {_ _} h ↦ hδ_uc h) (not_lt.mp hω)
  -- Step 2: Integrate the pointwise bound and conclude from `μ E < ε / (2 * (2 * B + 1))`.
  have hind_ci : ChoquetIntegrable μ Set.univ (E.indicator (fun _ ↦ (1 : ℝ))) :=
    choquetIntegrable_of_bounded hμ.toIsCapacity MeasurableSet.univ
      (measurable_const.indicator hE) 1 fun ω ↦ by
        by_cases hω : ω ∈ E <;> simp [hω]
  have hci_ind : ChoquetIntegrable μ Set.univ
      (fun ω ↦ (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω) :=
    hind_ci.const_mul hμ.toIsCapacity Set.univ (by linarith)
  have hint_ind : choquetSetIntegral μ Set.univ
      (fun ω ↦ (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω) = (2 * B) * μ E := by
    rw [choquetSetIntegral_const_mul hμ.toIsCapacity Set.univ (by linarith),
      choquetSetIntegral_univ_indicator_one hμ.toIsCapacity hE]
  have hci_rhs := (choquetIntegrable_add_const_iff hμ.toIsCapacity MeasurableSet.univ
    hci_ind.1 (ε / 2)).mpr hci_ind
  have hd_mono : choquetSetIntegral μ Set.univ d ≤
      choquetSetIntegral μ Set.univ
        (fun ω ↦ (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω + ε / 2) :=
    choquetSetIntegral_mono_of_integrable hμ.toIsCapacity MeasurableSet.univ hd_ci hci_rhs hpt
  have hd_add : choquetSetIntegral μ Set.univ
        (fun ω ↦ (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω + ε / 2) =
      choquetSetIntegral μ Set.univ (fun ω ↦ (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω) +
        (ε / 2) * μ Set.univ :=
    choquetSetIntegral_add_const_of_integrable hμ.toIsCapacity MeasurableSet.univ hci_ind (ε / 2)
  have hbound_ε : (2 * B) * μ E + (ε / 2) * μ Set.univ < ε := by
    rw [hμ.map_univ, mul_one]
    rcases eq_or_lt_of_le hB0 with rfl | _
    · simp only [mul_zero, zero_mul, zero_add]; linarith
    · have hmul : (2 * B) * μ E < (2 * B) * (ε / (2 * (2 * B + 1))) :=
        mul_lt_mul_of_pos_left hμE_lt (by linarith)
      have hfrac : (2 * B) * (ε / (2 * (2 * B + 1))) < ε / 2 := by
        have hlt1 : (2 * B) / (2 * B + 1) < 1 := (div_lt_one hB_pos).mpr (by linarith)
        have hlt2 := mul_lt_of_lt_one_left (half_pos hε) hlt1
        have heq : ((2 * B) / (2 * B + 1)) * (ε / 2) = (2 * B) * (ε / (2 * (2 * B + 1))) := by
          field_simp
        linarith
      linarith
  have hres : |choquetSetIntegral μ Set.univ (fun ω ↦ φ (X n ω)) -
      choquetSetIntegral μ Set.univ (fun ω ↦ φ (X₀ ω))| < ε :=
    calc |choquetSetIntegral μ Set.univ (fun ω ↦ φ (X n ω)) -
          choquetSetIntegral μ Set.univ (fun ω ↦ φ (X₀ ω))|
        ≤ choquetSetIntegral μ Set.univ d := hdiff
      _ ≤ choquetSetIntegral μ Set.univ
            (fun ω ↦ (2 * B) * E.indicator (fun _ ↦ (1 : ℝ)) ω + ε / 2) := hd_mono
      _ = (2 * B) * μ E + (ε / 2) * μ Set.univ := by rw [hd_add, hint_ind]
      _ < ε := hbound_ε
  simpa [Real.dist_eq] using hres

end ChoquetLpMarkov

end MeasureTheory

end
