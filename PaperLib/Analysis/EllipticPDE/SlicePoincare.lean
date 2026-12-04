/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# One-Dimensional and Slice Poincaré Inequalities on Boxes and Bounded Domains

This module establishes, under standard Lean axioms, the one-dimensional `L^2` Cauchy–Schwarz
and Poincaré inequalities on compact intervals together with their multi-dimensional slice
reductions to open coordinate boxes and arbitrary bounded open subsets of `ℝ^{n+1}`:
1. One-dimensional Cauchy–Schwarz inequality (`EllipticPDE.intervalIntegral_mul_sq_le`) and
   one-dimensional `L^2` Poincaré inequality (`EllipticPDE.poincare_oneDim`) with constant
   `(b - a)^2 / 2`.
2. Open coordinate boxes (`EllipticPDE.euclBox`) and the box Poincaré inequality
   (`EllipticPDE.poincare_H01_euclBox`) with constant `L^2 / (2(n + 1))` on `W^{1,2}_0(Q)`.
3. The Poincaré inequality on arbitrary bounded open subsets of `ℝ^{n+1}`
   (`EllipticPDE.poincare_H01_of_bounded`) obtained by enclosing `Ω` in a coordinate box.

## Main declarations
* `EllipticPDE.intervalIntegral_mul_sq_le`: one-dimensional Cauchy–Schwarz inequality on `[a, b]`.
* `EllipticPDE.poincare_oneDim`: one-dimensional `L^2` Poincaré inequality for `C^1` functions
  vanishing at the left endpoint.
* `EllipticPDE.euclBox`, `EllipticPDE.euclBox_def`, `EllipticPDE.coe_euclBox`,
  `EllipticPDE.mem_euclBox`: open coordinate boxes in `ℝ^{n+1}`.
* `EllipticPDE.poincare_H01_euclBox`: `W^{1,2}_0` Poincaré inequality on an open coordinate box.
* `EllipticPDE.poincare_H01_of_bounded`: `W^{1,2}_0` Poincaré inequality on a bounded open set.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace EllipticPDE

/-! ### 1. One-Dimensional Cauchy–Schwarz and Poincaré Inequalities -/

section OneDimPoincare

/-- **One-dimensional Cauchy–Schwarz inequality**: for continuous functions `f, g` on `[a, b]`
with `a ≤ b`, `(∫_a^b f(t) g(t) dt)^2 ≤ (∫_a^b f(t)^2 dt)(∫_a^b g(t)^2 dt)`. -/
theorem intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  have hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set A : ℝ := ∫ t in a..b, f t ^ 2
  set B : ℝ := ∫ t in a..b, f t * g t
  set C : ℝ := ∫ t in a..b, g t ^ 2
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg (g t)
  have hquad : ∀ s : ℝ, 0 ≤ A + 2 * B * s + C * s ^ 2 := fun s ↦ by
    have hnn : 0 ≤ ∫ t in a..b, (f t + s * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hid : (fun t ↦ (f t + s * g t) ^ 2) =
        (fun t ↦ f t ^ 2 + (2 * s * (f t * g t) + s ^ 2 * g t ^ 2)) := by ext t; ring
    have hsum := (hfg.const_mul (2 * s)).add (hg2.const_mul (s ^ 2))
    rw [hid, intervalIntegral.integral_add hf2 hsum,
      intervalIntegral.integral_add (hfg.const_mul (2 * s)) (hg2.const_mul (s ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  rcases hC_nn.eq_or_lt with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have hs := hquad (-((A + 1) / (2 * B)))
      have hlin : A + 2 * B * (-((A + 1) / (2 * B))) = -1 := by field_simp; ring
      rw [← hC0, zero_mul, add_zero, hlin] at hs
      linarith
    rw [hB0, sq, zero_mul, ← hC0, mul_zero]
  · have hs := hquad (-B / C)
    have hcalc : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = (A * C - B ^ 2) / C := by
      field_simp; ring
    rw [hcalc, div_nonneg_iff] at hs
    rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- **One-dimensional Poincaré inequality**: if `a ≤ b`, `u` is `C^1` on `[a, b]`, and `u a = 0`,
then `∫_a^b u(t)^2 dt ≤ ((b - a)^2 / 2) ∫_a^b (deriv u t)^2 dt`. -/
theorem poincare_oneDim {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hua : u a = 0) :
    ∫ t in a..b, u t ^ 2 ≤ (b - a) ^ 2 / 2 * ∫ t in a..b, deriv u t ^ 2 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  let g : ℝ → ℝ := derivWithin u (Icc a b)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl
  have hg2_int : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc hab
  have hg_ae : ∀ t ∈ Ioo a b, deriv u t = g t := fun t ht ↦
    (derivWithin_of_mem_nhds
      (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, ht⟩)).symm
  have hderiv_sq_eq : ∫ t in a..b, deriv u t ^ 2 = ∫ t in a..b, g t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with t htb hIoc
    rw [hg_ae t ⟨hIoc.1, lt_of_le_of_ne hIoc.2 htb⟩]
  have hpoint : ∀ x ∈ Icc a b, u x ^ 2 ≤ (x - a) * ∫ t in a..b, g t ^ 2 := fun x hx ↦ by
    have hu_eq : u x = ∫ t in a..x, g t := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hu.continuousOn.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ by
          have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hx.2⟩
          simpa only [hg_ae t ht'] using
            (((hu t (Ioo_subset_Icc_self ht')).differentiableWithinAt one_ne_zero).differentiableAt
              (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, ht'⟩)).hasDerivAt)
        ((hg_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      linarith [hua]
    have hcs := intervalIntegral_mul_sq_le hx.1
      (continuousOn_const : ContinuousOn (fun _ ↦ (1 : ℝ)) (Icc a x))
      (hg_cont.mono (Icc_subset_Icc_right hx.2))
    simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hcs
    have hmono : ∫ t in a..x, g t ^ 2 ≤ ∫ t in a..b, g t ^ 2 := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set hg2_int.1 (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Ioc_subset_Ioc_right hx.2).eventuallySubset
    calc u x ^ 2 = (∫ t in a..x, g t) ^ 2 := by rw [hu_eq]
      _ ≤ (x - a) * ∫ t in a..x, g t ^ 2 := hcs
      _ ≤ (x - a) * ∫ t in a..b, g t ^ 2 := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hx.1)
  have hu2_int : IntervalIntegrable (fun x ↦ u x ^ 2) volume a b :=
    (hu.continuousOn.pow 2).intervalIntegrable_of_Icc hab
  have hrhs_int : IntervalIntegrable (fun x ↦ (x - a) * ∫ t in a..b, g t ^ 2) volume a b :=
    ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc hab
  have hint := intervalIntegral.integral_mono_on hab hu2_int hrhs_int hpoint
  have hlin : ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by simpa using (((hasDerivAt_id x).sub_const a).pow 2).div_const 2)
      ((continuous_id.sub continuous_const).intervalIntegrable a b)
    simpa [sub_self, zero_pow two_ne_zero] using heq
  rw [intervalIntegral.integral_mul_const, hlin] at hint
  rwa [hderiv_sq_eq]

end OneDimPoincare

/-! ### 2. Open Coordinate Boxes and Multi-Dimensional Slice Poincaré Reduction -/

section BoxPoincare

/-- Open coordinate box `∏ i, (a i, b i)` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclBox {n : ℕ} (a b : Fin (n + 1) → ℝ) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Ioo (a i) (b i), by
    rw [show (WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Ioo (a i) (b i) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        ⋂ i, (EuclideanSpace.proj i) ⁻¹' Ioo (a i) (b i) from by ext x; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous⟩

/-- Definitional formula for `euclBox`. -/
theorem euclBox_def {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    (euclBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      WithLp.ofLp ⁻¹' Set.pi Set.univ fun i ↦ Ioo (a i) (b i) := by rfl

/-- Carrier set of `euclBox a b`. -/
theorem coe_euclBox {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    (euclBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) = {x | ∀ i, x i ∈ Ioo (a i) (b i)} := by
  ext x; simp [euclBox_def]

/-- Membership characterization for `euclBox a b`. -/
theorem mem_euclBox {n : ℕ} (a b : Fin (n + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ euclBox a b ↔ ∀ i, x i ∈ Ioo (a i) (b i) := by
  change x ∈ (euclBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔ _
  rw [coe_euclBox, mem_ofPred_eq]

private def coordSlabSplit {n : ℕ} (i : Fin (n + 1)) :
    ℝ × (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

private theorem measurePreserving_coordSlabSplit {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (coordSlabSplit i) (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin (n + 1))).comp <| by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) i).symm

private theorem coordSlabSplit_eq_add_smul {n : ℕ} (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    coordSlabSplit i (t, y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) :=
    funext fun j ↦ by refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [coordSlabSplit, hpi]

private theorem gradient_eq_zero_of_notMem_tsupport {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport f) :
    ∇ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) 0 x).congr_of_eventuallyEq hev).fderiv]

private lemma integrable_testFunction_gradCoord_sq {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (φ : 𝓓(U, ℝ)) (i : Fin (n + 1)) :
    Integrable (fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x i) ^ 2) volume :=
  (((EuclideanSpace.proj i).continuous.comp
    (φ.contDiff.continuous_gradient (by simp))).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
      dsimp only [Pi.pow_apply, Function.comp_apply]
      rw [gradient_eq_zero_of_notMem_tsupport hx]; simp)

private theorem poincare_euclBox_testFunction_coord {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i ≤ b i) (φ : 𝓓(euclBox a b, ℝ)) (i : Fin (n + 1)) :
    ∫ x, (φ x) ^ 2 ≤
      ((⨆ j, b j - a j) ^ 2 / 2) * ∫ x, (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x i) ^ 2 := by
  let L := ⨆ j, (b j - a j)
  have hbi_le : b i - a i ≤ L := le_ciSup (Finite.bddAbove_range (fun j ↦ b j - a j)) i
  have hbi_nn : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  have hsq_le : (b i - a i) ^ 2 / 2 ≤ L ^ 2 / 2 := by
    have hsq := (sq_le_sq₀ hbi_nn (hbi_nn.trans hbi_le)).mpr hbi_le
    linarith
  have hphi_int : Integrable (fun x ↦ (φ x) ^ 2) volume :=
    (φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hmp := measurePreserving_coordSlabSplit i
  have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ (φ (coordSlabSplit i p)) ^ 2)
      (volume.prod volume) := hmp.integrable_comp_of_integrable hphi_int
  have h2 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i p) i) ^ 2)
      (volume.prod volume) :=
    hmp.integrable_comp_of_integrable (integrable_testFunction_gradCoord_sq φ i)
  have hslice : ∀ y : Fin n → ℝ, ∫ t : ℝ, (φ (coordSlabSplit i (t, y))) ^ 2 ≤ (L ^ 2 / 2) *
      ∫ t : ℝ, (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i (t, y)) i) ^ 2 := by
    intro y
    let u : ℝ → ℝ := fun t ↦ φ (coordSlabSplit i (t, y))
    have hu_eq : u = fun t ↦
        φ (WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ)) :=
      funext fun t ↦ by simp [u, coordSlabSplit_eq_add_smul]
    have hu_cd : ContDiff ℝ ∞ u := by
      rw [hu_eq]
      exact φ.contDiff.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hnot_mem : ∀ t ∉ Ioo (a i) (b i), coordSlabSplit i (t, y) ∉ tsupport (φ : _ → ℝ) :=
      fun t ht hmem ↦ ht (by
        simpa [coordSlabSplit] using (mem_euclBox a b _).mp (φ.tsupport_subset hmem) i)
    have hua : u (a i) = 0 := by
      dsimp only [u]; exact image_eq_zero_of_notMem_tsupport (hnot_mem _ (by simp))
    have hderiv : ∀ t : ℝ, deriv u t =
        ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i (t, y)) i := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ coordSlabSplit i (s, y))
          (EuclideanSpace.single i (1 : ℝ)) t := by
        simp_rw [coordSlabSplit_eq_add_smul]
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
          (WithLp.toLp 2 (i.insertNth (0 : ℝ) y))
      have hcomp := ((φ.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
      change deriv ((φ : _ → ℝ) ∘ fun s ↦ coordSlabSplit i (s, y)) t = _
      rw [hcomp.deriv, ← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
    have hval_eq : ∫ t : ℝ, u t ^ 2 = ∫ t in a i..b i, u t ^ 2 := by
      rw [intervalIntegral.integral_of_le (hab i),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          have hnm := hnot_mem t (fun h ↦ ht (Ioo_subset_Ioc_self h))
          simp [u, image_eq_zero_of_notMem_tsupport hnm]]
    have hpoinc := poincare_oneDim (hab i) (hu_cd.of_le (by simp)).contDiffOn hua
    have hint_le : ∫ t in a i..b i, deriv u t ^ 2 ≤
        ∫ t : ℝ, (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i (t, y)) i) ^ 2 := by
      rw [intervalIntegral.integral_of_le (hab i)]
      have hsupp : HasCompactSupport (fun t : ℝ ↦
          (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i (t, y)) i) ^ 2) :=
        HasCompactSupport.intro (isCompact_Icc (a := a i) (b := b i)) fun t ht ↦ by
          have hnm := hnot_mem t (fun h ↦ ht (Ioo_subset_Icc_self h))
          simp [gradient_eq_zero_of_notMem_tsupport hnm]
      have hcont_line : Continuous fun t : ℝ ↦ coordSlabSplit i (t, y) := by
        rw [show (fun t ↦ coordSlabSplit i (t, y)) = fun t ↦
            WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ)
          from funext (coordSlabSplit_eq_add_smul i y)]
        fun_prop
      have hint_grad : Integrable (fun t : ℝ ↦
          (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i (t, y)) i) ^ 2) volume :=
        (((EuclideanSpace.proj i).continuous.comp
          ((φ.contDiff.continuous_gradient (by simp)).comp hcont_line)).pow 2)
          |>.integrable_of_hasCompactSupport hsupp
      have hint_eq : ∫ t in Ioc (a i) (b i), deriv u t ^ 2 = ∫ t in Ioc (a i) (b i),
          (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (coordSlabSplit i (t, y)) i) ^ 2 :=
        setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun t _ ↦ by rw [hderiv t])
      rw [hint_eq]; exact setIntegral_le_integral hint_grad (ae_of_all _ fun t ↦ sq_nonneg _)
    have hint_nn : 0 ≤ ∫ t in a i..b i, deriv u t ^ 2 :=
      intervalIntegral.integral_nonneg (hab i) fun _ _ ↦ sq_nonneg _
    rw [hval_eq]
    calc ∫ t in a i..b i, u t ^ 2
        ≤ (b i - a i) ^ 2 / 2 * ∫ t in a i..b i, deriv u t ^ 2 := hpoinc
      _ ≤ (L ^ 2 / 2) * ∫ t in a i..b i, deriv u t ^ 2 := mul_le_mul_of_nonneg_right hsq_le hint_nn
      _ ≤ (L ^ 2 / 2) * ∫ t : ℝ, (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
            (coordSlabSplit i (t, y)) i) ^ 2 := mul_le_mul_of_nonneg_left hint_le (by positivity)
  rw [← hmp.integral_comp' (g := fun x ↦ (φ x) ^ 2), integral_prod_symm _ h1,
    ← hmp.integral_comp' (g := fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x i) ^ 2),
    integral_prod_symm _ h2, ← integral_const_mul]
  exact integral_mono h1.integral_prod_right (h2.integral_prod_right.const_mul _) hslice

private lemma norm_value_ofTestFunction_sq {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(U, ℝ)) : ‖W1p.value (W1p.ofTestFunctionₗ volume U 2 φ)‖ ^ 2 = ∫ x, (φ x) ^ 2 := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq, W1p.value_ofTestFunctionₗ]
  have hcomp : ∀ x ∉ (U : Set (EuclideanSpace ℝ (Fin d))), φ x ^ 2 = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), zero_pow two_ne_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
  refine integral_congr_ae ?_
  filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ] with x hx; rw [hx]

private lemma norm_gradient_ofTestFunction_sq {d : ℕ} {U : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(U, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ)‖ ^ 2 = ∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, W1p.gradient_ofTestFunctionₗ]
  have hcomp : ∀ x ∉ (U : Set (EuclideanSpace ℝ (Fin d))), ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 = 0 :=
    fun x hx ↦ by
      rw [← norm_gradient_eq_norm_fderiv,
        gradient_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h)), norm_zero,
        zero_pow two_ne_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ] with x hx
  rw [hx, norm_gradient_eq_norm_fderiv]

private lemma isClosed_poincare_bound {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d))) (C : ℝ) :
    IsClosed {v : W1p volume U 2 | ‖W1p.value v‖ ^ 2 ≤ C * ‖W1p.gradient v‖ ^ 2} := by
  have hclosedL : IsClosed {v : W1p volume U 2 | ‖W1p.valueL v‖ ^ 2 ≤ C * ‖W1p.gradientL v‖ ^ 2} :=
    isClosed_le ((W1p.valueL (mu := volume) (Omega := U) (p := 2)).continuous.norm.pow 2)
      (((W1p.gradientL (mu := volume) (Omega := U) (p := 2)).continuous.norm.pow 2).const_mul C)
  simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosedL

/-- **Poincaré inequality on an open coordinate box**: on `Q = ∏ i, (a i, b i) ⊆ ℝ^{n+1}` with
`a i ≤ b i` and side-length bound `L = ⨆ i, (b i - a i)`, every `u ∈ W^{1,2}_0(Q)` satisfies
`‖u‖_{L^2(Q)}^2 ≤ (L^2 / (2(n + 1))) ‖∇u‖_{L^2(Q)}^2`. -/
theorem poincare_H01_euclBox {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i ≤ b i)
    (u : W1p0 volume (euclBox a b) 2) :
    ‖W1p.value (u : W1p volume (euclBox a b) 2)‖ ^ 2 ≤
      (⨆ i, (b i - a i)) ^ 2 / (2 * (n + 1 : ℝ)) *
        ‖W1p.gradient (u : W1p volume (euclBox a b) 2)‖ ^ 2 := by
  let Q := euclBox a b
  let C : ℝ := (⨆ i, (b i - a i)) ^ 2 / (2 * (n + 1 : ℝ))
  refine w1p0Submodule_subset_of_isClosed (isClosed_poincare_bound Q C) (fun φ ↦ ?_) u.2
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (n + 1)) _ ↦
    poincare_euclBox_testFunction_coord hab φ i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  push_cast at hsum
  have hgrad_sum : (∑ i : Fin (n + 1), ∫ x, (∇ (φ : _ → ℝ) x i) ^ 2) =
      ∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ ↦ integrable_testFunction_gradCoord_sq φ i]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [← norm_gradient_eq_norm_fderiv, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hgrad_sum, ← norm_value_ofTestFunction_sq φ, ← norm_gradient_ofTestFunction_sq φ] at hsum
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  rw [mem_ofPred_eq]
  calc ‖W1p.value (W1p.ofTestFunctionₗ volume Q 2 φ)‖ ^ 2
      ≤ ((⨆ i, b i - a i) ^ 2 / 2 *
          ‖W1p.gradient (W1p.ofTestFunctionₗ volume Q 2 φ)‖ ^ 2) / (n + 1 : ℝ) := by
        rw [le_div_iff₀ hn_pos, mul_comm]; exact hsum
    _ = C * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Q 2 φ)‖ ^ 2 := by dsimp [C]; field_simp

private lemma poincare_H01_of_le_euclBox {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i ≤ b i) (hsub : Ω ≤ euclBox a b)
    (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
      (⨆ i, (b i - a i)) ^ 2 / (2 * (n + 1 : ℝ)) * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  let C : ℝ := (⨆ i, (b i - a i)) ^ 2 / (2 * (n + 1 : ℝ))
  refine w1p0Submodule_subset_of_isClosed (isClosed_poincare_bound Ω C) (fun φ ↦ ?_) u.2
  let ψ : 𝓓(euclBox a b, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hsub⟩
  have hbox := poincare_H01_euclBox hab
    ⟨W1p.ofTestFunctionₗ volume (euclBox a b) 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  rw [mem_ofPred_eq, norm_value_ofTestFunction_sq φ, norm_gradient_ofTestFunction_sq φ]
  dsimp only [C]
  simpa only [Submodule.coe_mk, norm_value_ofTestFunction_sq ψ,
    norm_gradient_ofTestFunction_sq ψ, show (ψ : _ → ℝ) = φ from rfl] using hbox

/-- **Poincaré inequality on bounded open subsets of `ℝ^{n+1}`**: enclosing `Ω` in an open
coordinate box yields `C ≥ 0` with `‖u‖_{L^2(Ω)}^2 ≤ C ‖∇u‖_{L^2(Ω)}^2` for all
`u ∈ W^{1,2}_0(Ω)`. -/
theorem poincare_H01_of_bounded {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p0 volume Ω 2,
      ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤ C * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  obtain ⟨R, _, hRball⟩ := hΩ.subset_ball_lt 0 0
  have hab : ∀ _ : Fin (n + 1), -R ≤ R := fun _ ↦ by linarith
  have hsub : Ω ≤ euclBox (fun _ ↦ -R) (fun _ ↦ R) := fun x hx ↦
    (mem_euclBox _ _ x).mpr fun i ↦ by
      have hlt := (PiLp.norm_apply_le x i).trans_lt (mem_ball_zero_iff.mp (hRball hx))
      rwa [Real.norm_eq_abs, abs_lt] at hlt
  have hC : (⨆ _ : Fin (n + 1), R - -R) ^ 2 / (2 * (n + 1 : ℝ)) =
      (2 * R) ^ 2 / (2 * (n + 1 : ℝ)) := by rw [ciSup_const, show R - -R = 2 * R by ring]
  refine ⟨(2 * R) ^ 2 / (2 * (n + 1 : ℝ)), by positivity, fun u ↦ ?_⟩
  have hbox := poincare_H01_of_le_euclBox hab hsub u
  rwa [hC] at hbox

end BoxPoincare

end EllipticPDE
