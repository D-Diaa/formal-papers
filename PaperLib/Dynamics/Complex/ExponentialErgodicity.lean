/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Haar.Differentiable

/-!
# Non-Singularity and Non-Ergodicity of Real and Complex Exponential Maps

This module develops the measurable dynamics of the real exponential map $x \mapsto e^x$ on
$\mathbb{R}$ and the complex exponential map $z \mapsto e^z$ on $\mathbb{C}$ with respect to
Lebesgue measure. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Real exponential measurable dynamics**: non-singularity (`Real.quasiMeasurePreserving_exp`)
   and explicit construction of the wandering measurable invariant set
   $\bigcup_{n \in \mathbb{N}} \exp^{[n]}((-2, -1])$, proving the existence of a strictly invariant
   measurable partition into two sets of positive Lebesgue measure
   (`Real.exists_invariant_measurable_partition_exp`) and refuting pre-ergodicity and
   quasi-ergodicity (`Real.not_preErgodic_exp`, `Real.not_quasiErgodic_exp`).
2. **Complex exponential non-singularity, base cases, and sharpness**: non-singularity of
   $z \mapsto e^z$ and $z \mapsto c e^z$ ($c \ne 0$) with respect to planar Lebesgue measure
   (`Complex.quasiMeasurePreserving_exp`, `Complex.quasiMeasurePreserving_exp_mul`), failure of
   planar measure preservation and measure-preserving ergodicity
   (`Complex.not_measurePreserving_exp`, `Complex.not_ergodic_exp`), unconditional
   non-pre-ergodicity of positive-degree complex monomials $z \mapsto z^n$ on $\mathbb{C}$
   (`Complex.not_preErgodic_pow`), compact-circle ergodicity of $z \mapsto z^n$ ($n \ge 2$) on
   $\mathbb{S}^1$ (`Complex.ergodic_pow_circle_of_one_lt`), and constant-map sharpness for
   `PreErgodic` without non-singularity (`Complex.preErgodic_const`,
   `Complex.not_quasiMeasurePreserving_const`).

## Main results

* `Real.quasiMeasurePreserving_exp`, `Real.exists_invariant_measurable_partition_exp`,
  `Real.not_preErgodic_exp`, `Real.not_quasiErgodic_exp`: non-singularity and explicit wandering
  measurable partition for $\exp : \mathbb{R} \to \mathbb{R}$.
* `Complex.quasiMeasurePreserving_exp`, `Complex.quasiMeasurePreserving_exp_mul`,
  `Complex.not_measurePreserving_exp`, `Complex.not_ergodic_exp`: non-singularity and failure of
  planar measure preservation for $\exp : \mathbb{C} \to \mathbb{C}$.
* `Complex.not_preErgodic_pow`, `Complex.ergodic_pow_circle_of_one_lt`,
  `Complex.preErgodic_const`, `Complex.not_quasiMeasurePreserving_const`: planar monomial base case,
  compact-circle power ergodicity, and constant-map sharpness.

## References

* M. Misiurewicz, *On iterates of $e^z$*, Ergodic Theory and Dynamical Systems **1** (1981),
  103–106, doi:10.1017/s014338570000119x.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, New York, 1982, doi:10.1007/978-1-4612-5775-2, ISBN 978-0-387-95152-2.
* M. Rees, *The exponential map is not recurrent*, Mathematische Zeitschrift **191** (1986),
  593–598, doi:10.1007/bf01162349.
* M. Yu. Lyubich, *Measurable dynamics of the exponential*, Siberian Mathematical Journal **28**
  (1987), 780–793, doi:10.1007/bf00969323.
* W. Bergweiler, *Iteration of meromorphic functions*, Bulletin of the American Mathematical
  Society **29** (1993), 151–188, doi:10.1090/s0273-0979-1993-00432-4.

## Tags

complex dynamics, exponential map, ergodic theory, quasi-measure-preserving, Lebesgue measure
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Real Exponential Non-Singularity and Wandering Partition -/

namespace Real

/-- The real exponential map $x \mapsto e^x$ is quasi-measure-preserving (non-singular) with respect
to Lebesgue measure on $\mathbb{R}$. -/
theorem quasiMeasurePreserving_exp :
    QuasiMeasurePreserving Real.exp volume volume where
  aemeasurable := Real.continuous_exp.measurable.aemeasurable
  absolutelyContinuous := by
    refine Measure.AbsolutelyContinuous.mk fun s hsm hs ↦ ?_
    rw [Measure.map_apply Real.continuous_exp.measurable hsm]
    have hs_pos : volume (s ∩ Ioi (0 : ℝ)) = 0 :=
      measure_mono_null inter_subset_left hs
    have hdiff : DifferentiableOn ℝ Real.log (s ∩ Ioi (0 : ℝ)) := fun y hy ↦
      (Real.differentiableAt_log hy.2.ne').differentiableWithinAt
    have himg : volume (Real.log '' (s ∩ Ioi (0 : ℝ))) = 0 :=
      hdiff.addHaar_image_eq_zero volume volume le_rfl hs_pos
    refine measure_mono_null (fun x hx ↦ ?_) himg
    exact ⟨Real.exp x, ⟨hx, Real.exp_pos x⟩, Real.log_exp x⟩

private noncomputable def expWanderingSet : Set ℝ :=
  ⋃ n : ℕ, (Real.exp^[n]) '' Ioc (-2 : ℝ) (-1)

private lemma image_iterate_exp_Ioc (n : ℕ) (a b : ℝ) :
    (Real.exp^[n]) '' Ioc a b = Ioc (Real.exp^[n] a) (Real.exp^[n] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', image_comp, ih,
      Continuous.image_Ioc_of_strictMono Real.continuous_exp Real.exp_strictMono]
    rfl

private lemma volume_ne_zero_of_Ioc_subset {a b : ℝ} {s : Set ℝ} (hab : a < b)
    (hsub : Ioc a b ⊆ s) : volume s ≠ 0 := by
  have hvol : volume (Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab) |>.ne'
  exact fun h0 ↦ hvol (measure_mono_null hsub h0)

/-- There exists a measurable subset $A \subseteq \mathbb{R}$ strictly invariant under $x \mapsto
e^x$ ($\exp^{-1}(A) = A$) such that both $A$ and $\mathbb{R} \setminus A$ have positive Lebesgue
measure. -/
theorem exists_invariant_measurable_partition_exp :
    ∃ A : Set ℝ, MeasurableSet A ∧ Real.exp ⁻¹' A = A ∧ volume A ≠ 0 ∧ volume Aᶜ ≠ 0 := by
  refine ⟨expWanderingSet, ?_, ?_, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun n ↦ ?_
    rw [image_iterate_exp_Ioc]
    exact measurableSet_Ioc
  · ext x
    simp only [expWanderingSet, mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨n, y, hy, hxy⟩
      cases n with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hxy
        have hexp : 0 < Real.exp x := Real.exp_pos x
        linarith [hy.2]
      | succ m =>
        rw [Function.iterate_succ_apply'] at hxy
        exact ⟨m, y, hy, Real.exp_injective hxy⟩
    · rintro ⟨n, y, hy, rfl⟩
      exact ⟨n + 1, y, hy, Function.iterate_succ_apply' Real.exp n y⟩
  · refine volume_ne_zero_of_Ioc_subset (a := -2) (b := -1) (by norm_num) ?_
    intro x hx
    exact mem_iUnion.mpr ⟨0, x, hx, rfl⟩
  · refine volume_ne_zero_of_Ioc_subset (a := -1) (b := 0) (by norm_num) ?_
    rintro x ⟨hx1, hx0⟩ hxA
    rcases mem_iUnion.mp hxA with ⟨n, y, hy, rfl⟩
    cases n with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hx1
      linarith [hy.2]
    | succ m =>
      rw [Function.iterate_succ_apply'] at hx0
      linarith [Real.exp_pos (Real.exp^[m] y)]

/-- The real exponential map $x \mapsto e^x$ is not pre-ergodic with respect to Lebesgue measure on
$\mathbb{R}$. -/
theorem not_preErgodic_exp : ¬ PreErgodic Real.exp (volume : Measure ℝ) := by
  intro hf
  obtain ⟨A, hAm, hAinv, hA0, hAc0⟩ := exists_invariant_measurable_partition_exp
  rcases hf.measure_self_or_compl_eq_zero hAm.nullMeasurableSet (by rw [hAinv]) with h | h
  · exact hA0 h
  · exact hAc0 h

/-- The real exponential map $x \mapsto e^x$ is not quasi-ergodic with respect to Lebesgue measure
on $\mathbb{R}$. -/
theorem not_quasiErgodic_exp : ¬ QuasiErgodic Real.exp (volume : Measure ℝ) :=
  fun h ↦ not_preErgodic_exp h.toPreErgodic

end Real

/-! ### 2. Complex Exponential Non-Singularity, Base Cases, and Sharpness -/

namespace Complex

private lemma volume_image_eq_zero_of_differentiable {f : ℂ → ℂ} {s : Set ℂ}
    (hf : Differentiable ℂ f) (hs : volume s = 0) : volume (f '' s) = 0 :=
  (hf.restrictScalars ℝ).differentiableOn.addHaar_image_eq_zero volume volume le_rfl hs

private lemma volume_ball_one_ne_zero (c : ℂ) : volume (Metric.ball c 1) ≠ 0 :=
  Metric.isOpen_ball.measure_ne_zero volume ⟨c, Metric.mem_ball_self zero_lt_one⟩

private lemma volume_preimage_exp_inter_principalStrip_eq_zero {s : Set ℂ} (hs : volume s = 0) :
    volume (Complex.exp ⁻¹' s ∩ {z : ℂ | -Real.pi < z.im ∧ z.im < Real.pi}) = 0 := by
  have hs' : volume (s ∩ Complex.slitPlane) = 0 :=
    measure_mono_null inter_subset_left hs
  have hdiff : DifferentiableOn ℝ Complex.log (s ∩ Complex.slitPlane) := fun w hw ↦
    ((Complex.differentiableAt_log hw.2).restrictScalars ℝ).differentiableWithinAt
  have himg : volume (Complex.log '' (s ∩ Complex.slitPlane)) = 0 :=
    hdiff.addHaar_image_eq_zero volume volume le_rfl hs'
  refine measure_mono_null (fun z hz ↦ ?_) himg
  exact ⟨Complex.exp z, ⟨hz.1, Complex.expOpenPartialHomeomorph.map_source hz.2⟩,
    Complex.log_exp hz.2.1 hz.2.2.le⟩

private lemma volume_preimage_exp_inter_shiftedStrip_eq_zero (k : ℤ) {s : Set ℂ}
    (hs : volume s = 0) :
    volume (Complex.exp ⁻¹' s ∩
      {z : ℂ | (k : ℝ) * Real.pi - Real.pi < z.im ∧ z.im < (k : ℝ) * Real.pi + Real.pi}) = 0 := by
  let c : ℂ := (k : ℝ) * Real.pi * Complex.I
  let u : ℂ := Complex.exp (-c)
  have hs_mul : volume ((u * ·) '' s) = 0 :=
    volume_image_eq_zero_of_differentiable ((differentiable_id (𝕜 := ℂ)).const_mul u) hs
  have h0 := volume_preimage_exp_inter_principalStrip_eq_zero hs_mul
  have hshift :
      volume ((· + c) '' (Complex.exp ⁻¹' ((u * ·) '' s) ∩
        {z : ℂ | -Real.pi < z.im ∧ z.im < Real.pi})) = 0 :=
    volume_image_eq_zero_of_differentiable ((differentiable_id (𝕜 := ℂ)).add_const c) h0
  refine measure_mono_null ?_ hshift
  intro z hz
  refine ⟨z - c, ⟨?_, ?_⟩, sub_add_cancel z c⟩
  · change Complex.exp (z - c) ∈ (u * ·) '' s
    refine ⟨Complex.exp z, hz.1, ?_⟩
    rw [sub_eq_neg_add, Complex.exp_add]
  · have him : (z - c).im = z.im - (k : ℝ) * Real.pi := by simp [c]
    simp only [mem_ofPred_eq, him]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩

/-- The complex exponential map $z \mapsto e^z$ is quasi-measure-preserving (non-singular) with
respect to planar Lebesgue measure on $\mathbb{C}$. -/
theorem quasiMeasurePreserving_exp :
    QuasiMeasurePreserving Complex.exp volume volume where
  aemeasurable := Complex.continuous_exp.measurable.aemeasurable
  absolutelyContinuous := by
    refine Measure.AbsolutelyContinuous.mk fun s hsm hs ↦ ?_
    rw [Measure.map_apply Complex.continuous_exp.measurable hsm]
    have hcov : Complex.exp ⁻¹' s ⊆
        ⋃ k : ℤ, (Complex.exp ⁻¹' s ∩
          {z : ℂ | (k : ℝ) * Real.pi - Real.pi < z.im ∧
            z.im < (k : ℝ) * Real.pi + Real.pi}) := by
      intro z hz
      refine mem_iUnion.mpr ⟨⌊z.im / Real.pi⌋, hz, ?_, ?_⟩
      · have hle : (⌊z.im / Real.pi⌋ : ℝ) * Real.pi ≤ z.im :=
          (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (z.im / Real.pi))
        linarith [Real.pi_pos]
      · have hlt : z.im < ((⌊z.im / Real.pi⌋ : ℝ) + 1) * Real.pi :=
          (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (z.im / Real.pi))
        linarith
    exact measure_mono_null hcov
      (measure_iUnion_null fun k ↦ volume_preimage_exp_inter_shiftedStrip_eq_zero k hs)

/-- For every nonzero complex parameter $c \in \mathbb{C} \setminus \{0\}$, the scaled exponential
map $z \mapsto c e^z$ is quasi-measure-preserving with respect to planar Lebesgue measure on
$\mathbb{C}$. -/
theorem quasiMeasurePreserving_exp_mul {c : ℂ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun z : ℂ ↦ c * Complex.exp z) volume volume := by
  have heq : (fun z : ℂ ↦ c * Complex.exp z) =
      Complex.exp ∘ fun z : ℂ ↦ Complex.log c + z := by
    ext z
    simp [Complex.exp_add, Complex.exp_log hc]
  rw [heq]
  exact quasiMeasurePreserving_exp.comp
    (measurePreserving_add_left volume (Complex.log c)).quasiMeasurePreserving

/-- The complex exponential map $z \mapsto e^z$ does not preserve planar Lebesgue measure on
$\mathbb{C}$. -/
theorem not_measurePreserving_exp :
    ¬ MeasurePreserving Complex.exp (volume : Measure ℂ) volume := by
  intro hmp
  let B : Set ℂ := Metric.ball 0 1
  have hB_fin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hpre_eq : volume (Complex.exp ⁻¹' B) = volume B :=
    hmp.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet
  let H : Set ℂ := {z : ℂ | z.re < -1}
  have hH_sub : H ⊆ Complex.exp ⁻¹' B := by
    intro z hz
    simp only [B, mem_preimage, Metric.mem_ball, dist_zero_right, Complex.norm_exp]
    calc Real.exp z.re < Real.exp (-1) := Real.exp_strictMono hz
      _ < Real.exp 0 := Real.exp_strictMono (by norm_num)
      _ = 1 := Real.exp_zero
  have hH_eq : H = measurableEquivRealProd ⁻¹' (Iio (-1 : ℝ) ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [H]
  have hH_inf : volume H = ⊤ := by
    rw [hH_eq, volume_preserving_equiv_real_prod.measure_preimage_equiv,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Iio, Real.volume_univ]
    simp
  have htop_le : (⊤ : ℝ≥0∞) ≤ volume B := by
    calc (⊤ : ℝ≥0∞) = volume H := hH_inf.symm
      _ ≤ volume (Complex.exp ⁻¹' B) := measure_mono hH_sub
      _ = volume B := hpre_eq
  exact hB_fin.not_ge htop_le

/-- The complex exponential map $z \mapsto e^z$ is not measure-preservingly ergodic with respect to
planar Lebesgue measure on $\mathbb{C}$. -/
theorem not_ergodic_exp : ¬ Ergodic Complex.exp (volume : Measure ℂ) :=
  fun h ↦ not_measurePreserving_exp h.toMeasurePreserving

/-- Every positive-degree complex monomial $z \mapsto z^n$ ($n \ge 1$) is not pre-ergodic with
respect to planar Lebesgue measure on $\mathbb{C}$, witnessed by strict invariance of the open unit
disk. -/
theorem not_preErgodic_pow {n : ℕ} (hn : 1 ≤ n) :
    ¬ PreErgodic (fun z : ℂ ↦ z ^ n) (volume : Measure ℂ) := by
  intro hf
  let D : Set ℂ := Metric.ball 0 1
  have hD_inv : (fun z : ℂ ↦ z ^ n) ⁻¹' D = D := by
    ext z
    simp only [D, mem_preimage, Metric.mem_ball, dist_zero_right, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg z) (by omega)
  have hD_ne : volume D ≠ 0 := volume_ball_one_ne_zero 0
  have hDc_ne : volume Dᶜ ≠ 0 := by
    have hsub : Metric.ball (3 : ℂ) 1 ⊆ Dᶜ := by
      intro z hz hzD
      simp only [D, Metric.mem_ball, dist_zero_right] at hzD
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have htri : ‖(3 : ℂ)‖ ≤ ‖z - 3‖ + ‖z‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (3 - z) z
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      linarith
    exact fun h0 ↦ volume_ball_one_ne_zero 3 (measure_mono_null hsub h0)
  rcases hf.measure_self_or_compl_eq_zero Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (by rw [hD_inv]) with h | h
  · exact hD_ne h
  · exact hDc_ne h

/-- On the compact unit circle $\mathbb{S}^1 \subseteq \mathbb{C}$ equipped with circular Lebesgue
measure (the pushforward of Haar/Lebesgue measure on $\mathbb{R} / T\mathbb{Z}$ for any period
$T > 0$ under $t \mapsto e^{2\pi i t / T}$), every power map $z \mapsto z^n$ of degree $n \ge 2$ is
ergodic (and hence quasi-ergodic and pre-ergodic). -/
theorem ergodic_pow_circle_of_one_lt {T : ℝ} [Fact (0 < T)] {n : ℕ} (hn : 1 < n) :
    Ergodic (fun z : Circle ↦ z ^ n) ((volume : Measure (AddCircle T)).map AddCircle.toCircle) := by
  have hmp : MeasurePreserving (AddCircle.toCircle (T := T)) volume
      (volume.map AddCircle.toCircle) :=
    ⟨AddCircle.continuous_toCircle.measurable, rfl⟩
  exact hmp.ergodic_of_ergodic_semiconj (AddCircle.ergodic_nsmul hn)
    (continuous_pow n).measurable (fun θ ↦ AddCircle.toCircle_nsmul θ n)

/-- Every constant map $z \mapsto c$ on $\mathbb{C}$ is vacuously pre-ergodic with respect to planar
Lebesgue measure (showing that `PreErgodic` without non-singularity holds for constant entire
functions). -/
theorem preErgodic_const (c : ℂ) : PreErgodic (fun _ : ℂ ↦ c) (volume : Measure ℂ) where
  aeconst_set s _ hfs := by
    rw [eventuallyEmptyOrUniv_iff']
    by_cases hc : c ∈ s
    · right
      simpa [preimage_const_of_mem hc] using hfs.symm
    · left
      simpa [preimage_const_of_notMem hc] using hfs.symm

/-- No constant map $z \mapsto c$ on $\mathbb{C}$ is quasi-measure-preserving with respect to planar
Lebesgue measure. -/
theorem not_quasiMeasurePreserving_const (c : ℂ) :
    ¬ QuasiMeasurePreserving (fun _ : ℂ ↦ c) (volume : Measure ℂ) volume := by
  intro hq
  have hnull : volume ((fun _ : ℂ ↦ c) ⁻¹' ({c} : Set ℂ)) = 0 :=
    hq.preimage_null (measure_singleton c)
  rw [preimage_const_of_mem (mem_singleton c)] at hnull
  exact volume_ball_one_ne_zero 0 (measure_mono_null (subset_univ _) hnull)

end Complex
