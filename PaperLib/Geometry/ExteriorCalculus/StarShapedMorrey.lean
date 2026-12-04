/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.PolynomialInverse
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Sobolev Seminorms, Polynomial Embeddings, and Exponent Lowering on `Wkp`

Intermediate Sobolev seminorms (`wkpSeminorm`), canonical polynomial embeddings (`ofPolyScalar`),
Hölder exponent lowering (`exists_wkp_of_exponent_le`), and cross-exponent uniqueness of weak
derivatives (`wkpDerivL_ae_eq_of_value_ae_eq`) on `TauCeti.Wkp` over bounded open domains.

## Main declarations

* `ExteriorCalculus.wkpDerivL`, `wkpDerivL_zero`, `wkpDerivL_succ_self`,
  `wkpDerivL_succ_of_ne`, `wkpDerivL_eq_zero_of_le`, `norm_wkpDerivL_le`.
* `ExteriorCalculus.wkpSeminorm`, `wkpSeminorm_def`, `continuous_wkpSeminorm`,
  `wkpSeminorm_eq_zero_of_lt`, `wkpSeminorm_eq_lpNorm_of_contDiffOn`.
* `ExteriorCalculus.ofPolyScalar`, `value_ofPolyScalar_ae`,
  `wkpSeminorm_ofPolyScalar_eq_lpNorm`, `wkpSeminorm_ofPolyScalar_eq_zero_of_lt`,
  `wkpSeminorm_sub_ofPolyScalar_eq_of_lt`.
* `ExteriorCalculus.exists_wkp_of_exponent_le`, `wkpDerivL_ae_eq_of_value_ae_eq`.
-/

public section

noncomputable section

namespace ExteriorCalculus

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Intermediate `TauCeti.Wkp` seminorms, `ofPolyScalar`, and exponent lowering -/

universe u

section WkpSeminorms

variable {V : Type u} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V]

/-- Continuous linear extraction of the `(m + 1)`-st weak derivative of `u : Wkp volume U p s`
into `Lp (IteratedGradient V m) p (volume.restrict U)` (returning `0` when `s ≤ m`). -/
def wkpDerivL (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    ∀ s : ℕ, Wkp volume U p s →L[ℝ] Lp (IteratedGradient V m) p (volume.restrict (U : Set V))
  | 0 => 0
  | k + 1 =>
    if h : m = k then
      h ▸ Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := p) m
    else
      (wkpDerivL U p m k).comp (Wkp.lowerOrderL (mu := volume) (Omega := U) (p := p) k)

@[simp]
theorem wkpDerivL_zero (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    wkpDerivL U p m 0 = 0 := by
  simp [wkpDerivL]

@[simp]
theorem wkpDerivL_succ_self (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) :
    wkpDerivL U p m (m + 1) = Wkp.iteratedGradientL (mu := volume) (Omega := U) (p := p) m := by
  simp [wkpDerivL]

theorem wkpDerivL_succ_of_ne (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] {m k : ℕ} (h : m ≠ k) :
    wkpDerivL U p m (k + 1) =
      (wkpDerivL U p m k).comp (Wkp.lowerOrderL (mu := volume) (Omega := U) (p := p) k) := by
  simp [wkpDerivL, h]

theorem wkpDerivL_eq_zero_of_le (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] {m s : ℕ} (hs : s ≤ m) :
    wkpDerivL U p m s = 0 := by
  induction s with
  | zero => simp [wkpDerivL]
  | succ k ih =>
    have hne : m ≠ k := by omega
    rw [wkpDerivL_succ_of_ne U p hne, ih (by omega), ContinuousLinearMap.zero_comp]

theorem norm_wkpDerivL_le (U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m s : ℕ)
    (u : Wkp volume U p s) : ‖wkpDerivL U p m s u‖ ≤ ‖u‖ := by
  induction s with
  | zero => simp
  | succ k ih =>
    by_cases h : m = k
    · subst h
      rw [wkpDerivL_succ_self, Wkp.iteratedGradientL_apply]
      exact Wkp.norm_iteratedGradient_le m u
    · rw [wkpDerivL_succ_of_ne U p h, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
      exact (ih _).trans (Wkp.norm_lowerOrder_le k u)

/-- The homogeneous `$W^{j,p}(U)$` seminorm on `TauCeti.Wkp volume U p s`:
`‖value s u‖` for `j = 0`, `‖wkpDerivL U p m s u‖` for `j = m + 1 ≤ s`, and `0` for `j > s`. -/
def wkpSeminorm {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (u : Wkp volume U p s) : ℝ :=
  match j with
  | 0 => ‖Wkp.valueL (mu := volume) (Omega := U) (p := p) s u‖
  | m + 1 => ‖wkpDerivL U p m s u‖

theorem wkpSeminorm_def {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (u : Wkp volume U p s) :
    wkpSeminorm j u =
      match j with
      | 0 => ‖Wkp.valueL (mu := volume) (Omega := U) (p := p) s u‖
      | m + 1 => ‖wkpDerivL U p m s u‖ := by
  cases j <;> rfl

@[simp]
theorem wkpSeminorm_zero_order {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℕ}
    (u : Wkp volume U p s) :
    wkpSeminorm 0 u = ‖Wkp.value s u‖ := by
  simp [wkpSeminorm]

@[simp]
theorem wkpSeminorm_succ {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) {s : ℕ}
    (u : Wkp volume U p s) :
    wkpSeminorm (m + 1) u = ‖wkpDerivL U p m s u‖ := by
  simp [wkpSeminorm]

@[simp]
theorem wkpSeminorm_zero {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ} :
    wkpSeminorm j (0 : Wkp volume U p s) = 0 := by
  cases j with
  | zero => rw [wkpSeminorm_def]; dsimp only; rw [map_zero, norm_zero]
  | succ m => simp

theorem wkpSeminorm_nonneg {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (u : Wkp volume U p s) : 0 ≤ wkpSeminorm j u := by
  cases j <;> exact norm_nonneg _

@[simp]
theorem wkpSeminorm_smul {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (c : ℝ) (u : Wkp volume U p s) :
    wkpSeminorm j (c • u) = |c| * wkpSeminorm j u := by
  cases j <;> simp [Wkp.value_smul, norm_smul, Real.norm_eq_abs]

@[simp]
theorem wkpSeminorm_neg {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (u : Wkp volume U p s) :
    wkpSeminorm j (-u) = wkpSeminorm j u := by
  cases j with
  | zero => rw [wkpSeminorm_def, wkpSeminorm_def]; dsimp only; rw [map_neg, norm_neg]
  | succ m => simp

theorem wkpSeminorm_add_le {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (u v : Wkp volume U p s) :
    wkpSeminorm j (u + v) ≤ wkpSeminorm j u + wkpSeminorm j v := by
  cases j <;> simp only [wkpSeminorm, map_add] <;> exact norm_add_le _ _

theorem wkpSeminorm_le_norm {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) {s : ℕ}
    (u : Wkp volume U p s) :
    wkpSeminorm j u ≤ ‖u‖ := by
  cases j with
  | zero =>
    rw [wkpSeminorm_zero_order]
    exact Wkp.norm_value_le s u
  | succ m => exact norm_wkpDerivL_le U p m s u

theorem continuous_wkpSeminorm {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] (j s : ℕ) :
    Continuous (fun u : Wkp volume U p s ↦ wkpSeminorm j u) := by
  cases j with
  | zero => exact continuous_norm.comp (Wkp.valueL s).continuous
  | succ m => exact continuous_norm.comp (wkpDerivL U p m s).continuous

@[simp]
theorem wkpSeminorm_eq_zero_of_lt {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {j s : ℕ}
    (h : s < j) (u : Wkp volume U p s) :
    wkpSeminorm j u = 0 := by
  cases j with
  | zero => omega
  | succ m =>
    simp only [wkpSeminorm]
    rw [wkpDerivL_eq_zero_of_le U p (by omega), zero_apply, norm_zero]

/-- On any `C^s(U)` representative `f` of `u : Wkp volume U p s`, `wkpSeminorm j u` (`j ≤ s`) equals
the classical `$L^p(U)$` norm of `iteratedFDeriv ℝ j f`. -/
theorem wkpSeminorm_eq_lpNorm_of_contDiffOn {U : Opens V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {j s : ℕ} (hjs : j ≤ s) {u : Wkp volume U p s} {f : V → ℝ}
    (hf : ContDiffOn ℝ ((s : ℕ) : WithTop ℕ∞) f (U : Set V))
    (hae : (Wkp.value s u : V → ℝ) =ᵐ[volume.restrict (U : Set V)] f) :
    wkpSeminorm j u = lpNorm (iteratedFDeriv ℝ j f) p (volume.restrict (U : Set V)) := by
  cases j with
  | zero =>
    rw [wkpSeminorm_zero_order, Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      ((ContinuousOn.continuousOn_iteratedFDeriv (hf.of_le zero_le) U.isOpen
        (by simp)).aestronglyMeasurable U.isOpen.measurableSet) ?_
    filter_upwards [hae] with x hx
    rw [hx, norm_iteratedFDeriv_zero]
  | succ m =>
    induction s with
    | zero => omega
    | succ k ih =>
      by_cases hmk : m = k
      · subst hmk
        rw [wkpSeminorm_succ, wkpDerivL_succ_self, Wkp.iteratedGradientL_apply]
        exact Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn m u hf hae
      · have hle : m + 1 ≤ k := by omega
        rw [wkpSeminorm_succ, wkpDerivL_succ_of_ne U p hmk, ContinuousLinearMap.comp_apply,
          Wkp.lowerOrderL_apply]
        have hfk : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) f (U : Set V) :=
          hf.of_le (by exact_mod_cast Nat.le_succ k)
        exact ih hfk (by simpa only [Wkp.value_succ] using hae) hle

private theorem exists_wkp_of_polyScalar {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) {r : ℕ} (q : polyScalar V r) :
    ∃ u : Wkp volume U p s,
      (Wkp.value s u : V → ℝ) =ᵐ[volume.restrict (U : Set V)] q.1 :=
  Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact s isOpen_univ
    ((contDiff_of_mem_polyScalar q.2).contDiffOn.of_le (by simp))
    hb.isCompact_closure subset_closure (subset_univ _)

/-- Canonical linear embedding of `polyScalar V r` into `TauCeti.Wkp volume U p s` on any bounded
open set `U`. -/
def ofPolyScalar {U : Opens V} (hb : Bornology.IsBounded (U : Set V)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : ℕ) {r : ℕ} : polyScalar V r →ₗ[ℝ] Wkp volume U p s where
  toFun q := Classical.choose (exists_wkp_of_polyScalar hb p s q)
  map_add' q₁ q₂ := by
    apply Wkp.ext s
    have h1 := Classical.choose_spec (exists_wkp_of_polyScalar hb p s (q₁ + q₂))
    have hq1 := Classical.choose_spec (exists_wkp_of_polyScalar hb p s q₁)
    have hq2 := Classical.choose_spec (exists_wkp_of_polyScalar hb p s q₂)
    apply Lp.ext_iff.mpr
    simp only [Wkp.value_add]
    exact h1.trans ((hq1.add hq2).symm.trans (Lp.coeFn_add _ _).symm)
  map_smul' c q := by
    apply Wkp.ext s
    have h1 := Classical.choose_spec (exists_wkp_of_polyScalar hb p s (c • q))
    have hq := Classical.choose_spec (exists_wkp_of_polyScalar hb p s q)
    apply Lp.ext_iff.mpr
    simp only [RingHom.id_apply, Wkp.value_smul]
    exact h1.trans ((hq.const_smul c).symm.trans (Lp.coeFn_smul c _).symm)

theorem value_ofPolyScalar_ae {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) {r : ℕ} (q : polyScalar V r) :
    (Wkp.value s (ofPolyScalar hb p s q) : V → ℝ) =ᵐ[volume.restrict (U : Set V)] q.1 :=
  Classical.choose_spec (exists_wkp_of_polyScalar hb p s q)

theorem wkpSeminorm_ofPolyScalar_eq_lpNorm {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {j s r : ℕ} (hjs : j ≤ s) (q : polyScalar V r) :
    wkpSeminorm j (ofPolyScalar hb p s q) =
      lpNorm (iteratedFDeriv ℝ j q.1) p (volume.restrict (U : Set V)) :=
  wkpSeminorm_eq_lpNorm_of_contDiffOn hjs
    ((contDiff_of_mem_polyScalar q.2).contDiffOn.of_le (by simp))
    (value_ofPolyScalar_ae hb p s q)

@[simp]
theorem wkpDerivL_ofPolyScalar_eq_zero_of_le {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) {r m : ℕ} (hrm : r ≤ m) (q : polyScalar V r) :
    wkpDerivL U p m s (ofPolyScalar hb p s q) = 0 := by
  by_cases hms : m + 1 ≤ s
  · rw [← norm_eq_zero]
    change wkpSeminorm (m + 1) (ofPolyScalar hb p s q) = 0
    have hlt : r < m + 1 := Nat.lt_succ_of_le hrm
    rw [wkpSeminorm_ofPolyScalar_eq_lpNorm hb p hms q,
      iteratedFDeriv_eq_zero_of_mem_polyScalar q.2 hlt, lpNorm, eLpNorm_zero,
      ENNReal.toReal_zero]
  · rw [wkpDerivL_eq_zero_of_le U p (by omega), zero_apply]

@[simp]
theorem wkpSeminorm_ofPolyScalar_eq_zero_of_lt {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℕ) {r t : ℕ} (hrt : r < t) (q : polyScalar V r) :
    wkpSeminorm t (ofPolyScalar hb p s q) = 0 := by
  cases t with
  | zero => omega
  | succ m =>
    have hrm : r ≤ m := by omega
    simp only [wkpSeminorm, wkpDerivL_ofPolyScalar_eq_zero_of_le hb p s hrm q, norm_zero]

/-- Subtracting a polynomial of degree `≤ r` leaves every Sobolev seminorm of order `t > r`
unchanged. -/
theorem wkpSeminorm_sub_ofPolyScalar_eq_of_lt {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {s r t : ℕ} (hrt : r < t)
    (u : Wkp volume U p s) (q : polyScalar V r) :
    wkpSeminorm t (u - ofPolyScalar hb p s q) = wkpSeminorm t u := by
  cases t with
  | zero => omega
  | succ m =>
    have hrm : r ≤ m := by omega
    simp only [wkpSeminorm, map_sub,
      wkpDerivL_ofPolyScalar_eq_zero_of_le hb p s hrm q, sub_zero]

private theorem lpNorm_le_of_exponent_le {F : Type*} [NormedAddCommGroup F] {U : Opens V}
    (hb : Bornology.IsBounded (U : Set V)) {q p : ℝ≥0∞} [Fact (1 ≤ q)] (hqp : q ≤ p)
    {g : V → F} (hg : MemLp g p (volume.restrict (U : Set V))) :
    lpNorm g q (volume.restrict (U : Set V)) ≤
      (volume.real (U : Set V)) ^ ((q⁻¹).toReal - (p⁻¹).toReal) *
        lpNorm g p (volume.restrict (U : Set V)) := by
  have hUfin : volume (U : Set V) ≠ ∞ := hb.measure_lt_top.ne
  have hfin_inst : IsFiniteMeasure (volume.restrict (U : Set V)) :=
    isFiniteMeasure_restrict.mpr hUfin
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hg.aestronglyMeasurable
  have hexp : 1 / q.toReal - 1 / p.toReal = (q⁻¹).toReal - (p⁻¹).toReal := by
    simp only [one_div, ENNReal.toReal_inv]
  have hexp0 : 0 ≤ (q⁻¹).toReal - (p⁻¹).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono (ENNReal.inv_lt_top.mpr
      (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ q))).ne (ENNReal.inv_le_inv.mpr hqp))
  have hfin_r : eLpNorm g p (volume.restrict (U : Set V)) *
      (volume.restrict (U : Set V)) univ ^ (1 / q.toReal - 1 / p.toReal) ≠ ∞ := by
    refine ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne ?_
    rw [Measure.restrict_apply_univ, hexp]
    exact ENNReal.rpow_ne_top_of_nonneg hexp0 hUfin
  have hto := ENNReal.toReal_mono hfin_r he
  rw [← lpNorm, ENNReal.toReal_mul, ← lpNorm, Measure.restrict_apply_univ,
    ← ENNReal.toReal_rpow, hexp] at hto
  simpa only [Measure.real, mul_comm] using hto

/-- **Exponent lowering on bounded open sets**: if `1 ≤ q ≤ p ≤ ∞` and `U` is bounded, every
`u : Wkp volume U p s` restricts to `u_q : Wkp volume U q s` with the same a.e. value and Hölder
control of all `wkpSeminorm`s. -/
theorem exists_wkp_of_exponent_le {U : Opens V} (hb : Bornology.IsBounded (U : Set V))
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqp : q ≤ p) (s : ℕ)
    (u : Wkp volume U p s) :
    ∃ u_q : Wkp volume U q s,
      (Wkp.value s u_q : V → ℝ) =ᵐ[volume.restrict (U : Set V)] (Wkp.value s u : V → ℝ) ∧
      ∀ j ≤ s,
        wkpSeminorm j u_q ≤
          (volume.real (U : Set V)) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * wkpSeminorm j u := by
  have hUfin : volume (U : Set V) ≠ ∞ := hb.measure_lt_top.ne
  have hfin_inst : IsFiniteMeasure (volume.restrict (U : Set V)) :=
    isFiniteMeasure_restrict.mpr hUfin
  have hstrong : ∀ (k : ℕ) (v : Wkp volume U p (k + 1)),
      ∃ v_q : Wkp volume U q (k + 1),
        (Wkp.value (k + 1) v_q : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
          (Wkp.value (k + 1) v : V → ℝ) ∧
        (Wkp.iteratedGradient k v_q : V → IteratedGradient V k) =ᵐ[volume.restrict (U : Set V)]
          (Wkp.iteratedGradient k v : V → IteratedGradient V k) ∧
        ∀ j ≤ k + 1,
          wkpSeminorm j v_q ≤
            (volume.real (U : Set V)) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * wkpSeminorm j v := by
    intro k
    induction k with
    | zero =>
      intro v
      have hval_p : MemLp (Wkp.value 1 v : V → ℝ) p (volume.restrict (U : Set V)) := Lp.memLp _
      have hval_q : MemLp (Wkp.value 1 v : V → ℝ) q (volume.restrict (U : Set V)) :=
        hval_p.mono_exponent hqp
      have hgrad_p : MemLp (Wkp.iteratedGradient 0 v : V → V) p (volume.restrict (U : Set V)) :=
        Lp.memLp _
      have hgrad_q : MemLp (Wkp.iteratedGradient 0 v : V → V) q (volume.restrict (U : Set V)) :=
        hgrad_p.mono_exponent hqp
      have hw : HasWeakFDerivOn volume U (hval_q.toLp _)
          (fun x ↦ innerSL ℝ (hgrad_q.toLp _ x)) := by
        refine ((Wkp.hasWeakFDerivOn_value v).congr_ae hval_q.coeFn_toLp.symm).congr_ae_deriv ?_
        filter_upwards [hgrad_q.coeFn_toLp] with x hx
        rw [hx]
      let v_q : Wkp volume U q 1 := W1p.mk _ _ hw
      have hv_ae : (Wkp.value 1 v_q : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
          (Wkp.value 1 v : V → ℝ) := by
        have hmk : Wkp.value 1 v_q = hval_q.toLp _ :=
          (Wkp.value_one v_q).trans (W1p.value_mk _ _ hw)
        rw [hmk]
        exact hval_q.coeFn_toLp
      have hg_ae : (Wkp.iteratedGradient 0 v_q : V → V) =ᵐ[volume.restrict (U : Set V)]
          (Wkp.iteratedGradient 0 v : V → V) := by
        have hmk : Wkp.iteratedGradient 0 v_q = hgrad_q.toLp _ :=
          (Wkp.iteratedGradient_zero v_q).trans (W1p.gradient_mk _ _ hw)
        rw [hmk]
        exact hgrad_q.coeFn_toLp
      refine ⟨v_q, hv_ae, hg_ae, fun j hj ↦ ?_⟩
      rcases j with _ | _ | j
      · rw [wkpSeminorm_zero_order, wkpSeminorm_zero_order, Lp.norm_def, Lp.norm_def,
          eLpNorm_congr_ae hv_ae, ← lpNorm, ← lpNorm]
        exact lpNorm_le_of_exponent_le hb hqp hval_p
      · rw [wkpSeminorm_succ, wkpSeminorm_succ, wkpDerivL_succ_self, wkpDerivL_succ_self,
          Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply,
          Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg_ae, ← lpNorm, ← lpNorm]
        exact lpNorm_le_of_exponent_le hb hqp hgrad_p
      · omega
    | succ k ih =>
      intro v
      obtain ⟨w_q, hw_val, hw_grad, hw_sem⟩ := ih (Wkp.lowerOrder (k + 1) v)
      have hg_p : MemLp (Wkp.iteratedGradient (k + 1) v : V → IteratedGradient V (k + 1)) p
          (volume.restrict (U : Set V)) := Lp.memLp _
      have hg_q : MemLp (Wkp.iteratedGradient (k + 1) v : V → IteratedGradient V (k + 1)) q
          (volume.restrict (U : Set V)) := hg_p.mono_exponent hqp
      have hw : HasWeakFDerivOn volume U (Wkp.iteratedGradient k w_q) (hg_q.toLp _) :=
        ((Wkp.hasWeakFDerivOn_iteratedGradient k v).congr_ae hw_grad.symm).congr_ae_deriv
          hg_q.coeFn_toLp.symm
      let v_q : Wkp volume U q (k + 2) := Wkp.mk k w_q (hg_q.toLp _) hw
      have hv_val : (Wkp.value (k + 2) v_q : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
          (Wkp.value (k + 2) v : V → ℝ) := by
        rw [Wkp.value_mk k w_q (hg_q.toLp _) hw, Wkp.value_succ (k + 1) v]
        exact hw_val
      have hv_grad : (Wkp.iteratedGradient (k + 1) v_q : V → IteratedGradient V (k + 1)) =ᵐ[
          volume.restrict (U : Set V)]
          (Wkp.iteratedGradient (k + 1) v : V → IteratedGradient V (k + 1)) := by
        rw [Wkp.iteratedGradient_mk k w_q (hg_q.toLp _) hw]
        exact hg_q.coeFn_toLp
      refine ⟨v_q, hv_val, hv_grad, fun j hj ↦ ?_⟩
      cases j with
      | zero =>
        rw [wkpSeminorm_zero_order, wkpSeminorm_zero_order,
          Wkp.value_mk k w_q (hg_q.toLp _) hw, Wkp.value_succ (k + 1) v,
          ← wkpSeminorm_zero_order, ← wkpSeminorm_zero_order]
        exact hw_sem 0 (Nat.zero_le _)
      | succ m =>
        by_cases hmk : m = k + 1
        · subst hmk
          rw [wkpSeminorm_succ, wkpSeminorm_succ, wkpDerivL_succ_self, wkpDerivL_succ_self,
            Wkp.iteratedGradientL_apply, Wkp.iteratedGradientL_apply,
            Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hv_grad, ← lpNorm, ← lpNorm]
          exact lpNorm_le_of_exponent_le hb hqp hg_p
        · have hle : m + 1 ≤ k + 1 := by omega
          have hlow : Wkp.lowerOrder (k + 1) v_q = w_q := Wkp.lowerOrder_mk k _ _ _
          have h1 : wkpSeminorm (m + 1) v_q = wkpSeminorm (m + 1) w_q := by
            rw [wkpSeminorm_succ, wkpSeminorm_succ, wkpDerivL_succ_of_ne U q hmk,
              ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply, hlow]
          have h2 : wkpSeminorm (m + 1) v = wkpSeminorm (m + 1) (Wkp.lowerOrder (k + 1) v) := by
            rw [wkpSeminorm_succ, wkpSeminorm_succ, wkpDerivL_succ_of_ne U p hmk,
              ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
          rw [h1, h2]
          exact hw_sem (m + 1) hle
  cases s with
  | zero =>
    have hmem_p : MemLp (Wkp.value 0 u : V → ℝ) p (volume.restrict (U : Set V)) := Lp.memLp _
    have hmem_q : MemLp (Wkp.value 0 u : V → ℝ) q (volume.restrict (U : Set V)) :=
      hmem_p.mono_exponent hqp
    refine ⟨hmem_q.toLp _, ?_, fun j hj ↦ ?_⟩
    · rw [Wkp.value_zero]; exact hmem_q.coeFn_toLp
    · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      rw [wkpSeminorm_zero_order, wkpSeminorm_zero_order, Wkp.value_zero,
        Lp.norm_toLp, Lp.norm_def, ← lpNorm]
      exact lpNorm_le_of_exponent_le hb hqp hmem_p
  | succ k =>
    obtain ⟨u_q, hu_val, -, hu_sem⟩ := hstrong k u
    exact ⟨u_q, hu_val, hu_sem⟩

/-- Uniqueness of weak derivatives across exponents: if `u₁ : Wkp volume U p₁ s` and
`u₂ : Wkp volume U p₂ s` have a.e. equal values on `U`, then their `wkpDerivL` weak derivatives of
every order agree a.e. on `U`. -/
theorem wkpDerivL_ae_eq_of_value_ae_eq {U : Opens V} {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (m s : ℕ)
    {u₁ : Wkp volume U p₁ s} {u₂ : Wkp volume U p₂ s}
    (hae : (Wkp.value s u₁ : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
      (Wkp.value s u₂ : V → ℝ)) :
    (wkpDerivL U p₁ m s u₁ : V → IteratedGradient V m) =ᵐ[volume.restrict (U : Set V)]
      (wkpDerivL U p₂ m s u₂ : V → IteratedGradient V m) := by
  have htop : ∀ (k : ℕ) {v₁ : Wkp volume U p₁ (k + 1)} {v₂ : Wkp volume U p₂ (k + 1)},
      (Wkp.value (k + 1) v₁ : V → ℝ) =ᵐ[volume.restrict (U : Set V)]
        (Wkp.value (k + 1) v₂ : V → ℝ) →
      (Wkp.iteratedGradient k v₁ : V → IteratedGradient V k) =ᵐ[volume.restrict (U : Set V)]
        (Wkp.iteratedGradient k v₂ : V → IteratedGradient V k) := by
    intro k
    induction k with
    | zero =>
      intro v₁ v₂ hv
      have hd := ((Wkp.hasWeakFDerivOn_value v₁).congr_ae hv).ae_eq
        (Wkp.hasWeakFDerivOn_value v₂)
      filter_upwards [hd] with x hx
      exact ext_inner_right ℝ (DFunLike.congr_fun hx)
    | succ k ih =>
      intro v₁ v₂ hv
      have hlow : (Wkp.value (k + 1) (Wkp.lowerOrder (k + 1) v₁) : V → ℝ) =ᵐ[
          volume.restrict (U : Set V)]
          (Wkp.value (k + 1) (Wkp.lowerOrder (k + 1) v₂) : V → ℝ) := by
        simpa only [← Wkp.value_succ] using hv
      have hig := ih hlow
      have hd := ((Wkp.hasWeakFDerivOn_iteratedGradient k v₁).congr_ae hig).ae_eq
        (Wkp.hasWeakFDerivOn_iteratedGradient k v₂)
      filter_upwards [hd] with x hx
      exact hx
  induction s with
  | zero =>
    rw [wkpDerivL_zero, wkpDerivL_zero, zero_apply, zero_apply]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  | succ k ih =>
    by_cases hmk : m = k
    · subst hmk
      rw [wkpDerivL_succ_self, wkpDerivL_succ_self, Wkp.iteratedGradientL_apply,
        Wkp.iteratedGradientL_apply]
      exact htop m hae
    · rw [wkpDerivL_succ_of_ne U p₁ hmk, wkpDerivL_succ_of_ne U p₂ hmk,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
      exact ih (by simpa only [← Wkp.value_succ] using hae)

end WkpSeminorms

end ExteriorCalculus
