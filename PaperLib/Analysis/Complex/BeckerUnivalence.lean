/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Topology.Bornology.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Homotopy.Covering

/-!
# Closed Half-Plane Wedge Primitives and Becker's Half-Plane Univalence Criterion

This module develops closed-upper-half-plane path-independent primitives via `Complex.wedgeIntegral`
and proves Becker's classical half-plane univalence criterion via explicit $C^1$ quasiconformal
reflection across $\mathbb{R}$ and Hadamard's global inverse function theorem, formalized under
standard Lean axioms.

## Main definitions

* `PaperLib.Complex.wirtingerMap`: the $\mathbb{R}$-linear Wirtinger operator
  $h \mapsto a h + b \overline{h}$ on $\mathbb{C}$.
* `PaperLib.Complex.wirtingerEquiv`: the continuous $\mathbb{R}$-linear equivalence induced by
  `PaperLib.Complex.wirtingerMap` when $\|b\| < \|a\|$.
* `PaperLib.Complex.beckerReflection`: Becker's first-order reflection extension across
  $\mathbb{R}$, mapping $z$ with $\mathrm{Im}\,z < 0$ to
  $F(\overline{z}) + (z - \overline{z}) \exp(\Phi(\overline{z}))$.
* `PaperLib.Complex.beckerReflectionFDeriv`: the $\mathbb{R}$-Fréchet derivative field of
  `PaperLib.Complex.beckerReflection`.

## Main results

* `PaperLib.Complex.wedgeIntegral_sub_closedUHP`,
  `PaperLib.Complex.norm_wedgeIntegral_le_of_norm_le`,
  `PaperLib.Complex.hasDerivWithinAt_wedgeIntegral_closedUHP`,
  `PaperLib.Complex.hasDerivAt_wedgeIntegral_closedUHP`,
  `PaperLib.Complex.continuousOn_wedgeIntegral_closedUHP`: additivity, norm estimate, closed
  half-plane derivative, interior complex derivative, and continuity of `Complex.wedgeIntegral` for
  functions continuous on $\{z \in \mathbb{C} : 0 \le \mathrm{Im}\,z\}$ and holomorphic on
  $\{z \in \mathbb{C} : 0 < \mathrm{Im}\,z\}$.
* `PaperLib.Complex.continuous_wirtingerMap`: continuity of `(a, b) ↦ wirtingerMap a b`.
* `PaperLib.Complex.bijective_beckerReflection_of_cobounded`: global homeomorphic bijectivity of
  `PaperLib.Complex.beckerReflection` under Becker's half-plane condition and coercivity at
  infinity.
* `PaperLib.Complex.becker_univalent_closedUHP`: Becker's half-plane univalence criterion: if
  $\Phi$ is continuous on $\overline{\mathbb{H}}$ and holomorphic on $\mathbb{H}$ with continuous
  weighted derivative $(\mathrm{Im}\,z)\,\Phi'(z)$ on $\overline{\mathbb{H}}$ satisfying
  $2\,(\mathrm{Im}\,z)\,\|\Phi'(z)\| < 1$ on $\mathbb{H}$ and coercive reflection extension, then
  $F(z) = \int_b^z \exp(\Phi(w))\,dw$ is a univalent conformal map on $\mathbb{H}$ with
  $\exp(\Phi(z)) = F'(z)$ and $F(z) \to \infty$ as $z \to \infty$ in $\mathbb{H}$.

## References

* Jochen Becker, *Löwnersche Differentialgleichung und Schlichtheitskriterien*, Mathematische
  Annalen (1973), `doi:10.1007/bf01433462`.
* Olli Lehto, *Univalent Functions and Teichmüller Spaces*, Graduate Texts in Mathematics,
  Springer, New York (1987), `doi:10.1007/978-1-4613-8652-0`.
* G. Goluzin, *Geometric Theory of Functions of a Complex Variable*, Translations of Mathematical
  Monographs, American Mathematical Society (1969), `doi:10.1090/mmono/026`.
* Christian Pommerenke, *Boundary Behaviour of Conformal Maps*, Grundlehren der mathematischen
  Wissenschaften, Springer, Berlin (1992), `doi:10.1007/978-3-662-02770-7`.
* M. Obradović and S. Ponnusamy, *New criteria and distortion theorems for univalent functions*,
  Complex Variables, Theory and Application: An International Journal (2001),
  `doi:10.1080/17476930108815354`.
* S. L. Krushkal’, *Grunsky coefficient inequalities, Caratheodory metric and extremal
  quasiconformal mappings*, Commentarii Mathematici Helvetici (1989), `doi:10.1007/bf02564699`.
-/

public section
noncomputable section

open _root_.Complex Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval

namespace PaperLib.Complex

/-! ### Closed upper half-plane wedge primitives -/

/-- Additivity of `Complex.wedgeIntegral` on the closed upper half-plane
$\{z \in \mathbb{C} : 0 \le \mathrm{Im}\,z\}$ for a function continuous on the closed half-plane
and holomorphic on the open upper half-plane. -/
theorem wedgeIntegral_sub_closedUHP {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    {b z w : ℂ} (hb : 0 ≤ b.im) (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) :
    wedgeIntegral b w f - wedgeIntegral b z f = wedgeIntegral z w f := by
  have integrableHoriz (x₁ x₂ y : ℝ) (hy : 0 ≤ y) :
      IntervalIntegrable (fun x : ℝ ↦ f (x + y * I)) volume x₁ x₂ :=
    (hcont.comp (by fun_prop) (fun x _ ↦ by simp [hy])).intervalIntegrable
  have integrableVert (x y₁ y₂ : ℝ) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
      IntervalIntegrable (fun y : ℝ ↦ f (x + y * I)) volume y₁ y₂ :=
    (hcont.comp (by fun_prop) fun y hy ↦ by
      have hy0 : 0 ≤ y := by cases Set.mem_uIcc.mp hy <;> linarith
      simp [hy0]).intervalIntegrable
  set p : ℂ := z.re + b.im * I
  set q : ℂ := w.re + z.im * I
  have hrect_closed : [[p.re, q.re]] ×ℂ [[p.im, q.im]] ⊆ {u : ℂ | 0 ≤ u.im} := by
    intro u hu
    have hpim : p.im = b.im := by simp [p]
    have hqim : q.im = z.im := by simp [q]
    have huim : u.im ∈ [[b.im, z.im]] := by simpa [hpim, hqim] using hu.2
    change 0 ≤ u.im
    cases Set.mem_uIcc.mp huim <;> linarith
  have hrect_open :
      Ioo (min p.re q.re) (max p.re q.re) ×ℂ Ioo (min p.im q.im) (max p.im q.im) ⊆
        {u : ℂ | 0 < u.im} := by
    intro u hu
    have hpim : p.im = b.im := by simp [p]
    have hqim : q.im = z.im := by simp [q]
    have hlo : min b.im z.im < u.im := by simpa [hpim, hqim] using hu.2.1
    change 0 < u.im
    exact lt_of_le_of_lt (le_min hb hz) hlo
  have hrect_zero := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f p q
    (hcont.mono hrect_closed) (hdiff.mono hrect_open)
  have hpre : p.re = z.re := by simp [p]
  have hpim : p.im = b.im := by simp [p]
  have hqre : q.re = w.re := by simp [q]
  have hqim : q.im = z.im := by simp [q]
  rw [hpre, hpim, hqre, hqim] at hrect_zero
  have hI₁ : (∫ x in b.re..w.re, f (x + b.im * I)) =
      (∫ x in b.re..z.re, f (x + b.im * I)) + (∫ x in z.re..w.re, f (x + b.im * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (integrableHoriz b.re z.re b.im hb) (integrableHoriz z.re w.re b.im hb)).symm
  have hI₂ : I • (∫ y in b.im..w.im, f (w.re + y * I)) =
      I • (∫ y in b.im..z.im, f (w.re + y * I)) + I • (∫ y in z.im..w.im, f (w.re + y * I)) := by
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals
      (integrableVert w.re b.im z.im hb hz) (integrableVert w.re z.im w.im hz hw)]
  simp only [wedgeIntegral]
  rw [hI₁, hI₂]
  linear_combination hrect_zero

/-- Norm bound on `Complex.wedgeIntegral z w f` when `‖f u‖ ≤ M` along the horizontal-then-vertical
wedge path from `z` to `w`. -/
lemma norm_wedgeIntegral_le_of_norm_le {f : ℂ → ℂ} {z w : ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ x ∈ [[z.re, w.re]], ‖f (x + z.im * I)‖ ≤ M)
    (hv : ∀ y ∈ [[z.im, w.im]], ‖f (w.re + y * I)‖ ≤ M) :
    ‖wedgeIntegral z w f‖ ≤ 2 * M * ‖w - z‖ := by
  have h1 : ‖∫ x in z.re..w.re, f (x + z.im * I)‖ ≤ M * |w.re - z.re| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
      hh x (Set.uIoc_subset_uIcc hx)
  have h2 : ‖∫ y in z.im..w.im, f (w.re + y * I)‖ ≤ M * |w.im - z.im| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
      hv y (Set.uIoc_subset_uIcc hy)
  have hre : |w.re - z.re| ≤ ‖w - z‖ := by simpa using abs_re_le_norm (w - z)
  have him : |w.im - z.im| ≤ ‖w - z‖ := by simpa using abs_im_le_norm (w - z)
  calc
    ‖wedgeIntegral z w f‖
        ≤ ‖∫ x in z.re..w.re, f (x + z.im * I)‖ +
          ‖I • ∫ y in z.im..w.im, f (w.re + y * I)‖ := norm_add_le _ _
    _ = ‖∫ x in z.re..w.re, f (x + z.im * I)‖ +
          ‖∫ y in z.im..w.im, f (w.re + y * I)‖ := by
          rw [norm_smul, norm_I, one_mul]
    _ ≤ M * |w.re - z.re| + M * |w.im - z.im| := add_le_add h1 h2
    _ ≤ M * ‖w - z‖ + M * ‖w - z‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hre hM) (mul_le_mul_of_nonneg_left him hM)
    _ = 2 * M * ‖w - z‖ := by ring

private lemma abs_sub_le_abs_sub_of_mem_uIcc {a b t : ℝ} (ht : t ∈ [[a, b]]) :
    |t - a| ≤ |b - a| := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith

/-- Closed-half-plane complex derivative of `Complex.wedgeIntegral`: if `f` is continuous on
$\{z \in \mathbb{C} : 0 \le \mathrm{Im}\,z\}$ and holomorphic on
$\{z \in \mathbb{C} : 0 < \mathrm{Im}\,z\}$, then `w ↦ wedgeIntegral b w f` has complex derivative
`f z` within $\{w \in \mathbb{C} : 0 \le \mathrm{Im}\,w\}$ at every point `z` with `0 ≤ z.im`. -/
theorem hasDerivWithinAt_wedgeIntegral_closedUHP {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    {b z : ℂ} (hb : 0 ≤ b.im) (hz : 0 ≤ z.im) :
    HasDerivWithinAt (fun w ↦ wedgeIntegral b w f) (f z) {w : ℂ | 0 ≤ w.im} z := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcont_z : ContinuousWithinAt f {u : ℂ | 0 ≤ u.im} z := hcont z hz
  rw [Metric.continuousWithinAt_iff] at hcont_z
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_z (ε / 2) hε2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun w hw_dist hw_im ↦ ?_⟩
  have hw_im0 : 0 ≤ w.im := hw_im
  have hadd := wedgeIntegral_sub_closedUHP hcont hdiff hb hz hw_im0
  have hconst : wedgeIntegral z w (fun _ ↦ f z) = (w - z) * f z := by
    simp only [wedgeIntegral, intervalIntegral.integral_const, smul_eq_mul]
    have hre : (w.re - z.re : ℝ) • f z = ((w.re - z.re : ℝ) : ℂ) * f z := by
      rw [_root_.Complex.real_smul]
    have him : (w.im - z.im : ℝ) • f z = ((w.im - z.im : ℝ) : ℂ) * f z := by
      rw [_root_.Complex.real_smul]
    rw [hre, him]
    have hwz : ((w.re - z.re : ℝ) : ℂ) + I * ((w.im - z.im : ℝ) : ℂ) = w - z := by
      apply _root_.Complex.ext <;> simp
    calc
      ((w.re - z.re : ℝ) : ℂ) * f z + I * (((w.im - z.im : ℝ) : ℂ) * f z)
          = (((w.re - z.re : ℝ) : ℂ) + I * ((w.im - z.im : ℝ) : ℂ)) * f z := by ring
      _ = (w - z) * f z := by rw [hwz]
  have hsub_int : wedgeIntegral z w f - wedgeIntegral z w (fun _ ↦ f z) =
      wedgeIntegral z w (fun u ↦ f u - f z) := by
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) volume z.re w.re :=
      (hcont.comp (by fun_prop) (fun x _ ↦ by simp [hz])).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) volume z.im w.im :=
      (hcont.comp (by fun_prop) fun y hy ↦ by
        have hy0 : 0 ≤ y := by cases Set.mem_uIcc.mp hy <;> linarith
        simp [hy0]).intervalIntegrable
    simp only [wedgeIntegral, smul_eq_mul]
    have h1 := intervalIntegral.integral_sub hint1 (intervalIntegrable_const (c := f z))
    have h2 := intervalIntegral.integral_sub hint2 (intervalIntegrable_const (c := f z))
    rw [h1, h2]
    ring
  have hdiff_eq : wedgeIntegral b w f - wedgeIntegral b z f - (w - z) • f z =
      wedgeIntegral z w (fun u ↦ f u - f z) := by
    rw [hadd, smul_eq_mul, ← hconst, hsub_int]
  rw [hdiff_eq]
  have hh : ∀ x ∈ [[z.re, w.re]], ‖f (x + z.im * I) - f z‖ ≤ ε / 2 := by
    intro x hx
    have hmem : (x : ℂ) + z.im * I ∈ {u : ℂ | 0 ≤ u.im} := by simp [hz]
    have hdist : dist ((x : ℂ) + z.im * I) z < δ := by
      have habs : |x - z.re| ≤ |w.re - z.re| := abs_sub_le_abs_sub_of_mem_uIcc hx
      have hd1 : dist ((x : ℂ) + z.im * I) z = |x - z.re| := by
        rw [dist_eq_norm]
        have heq : (x : ℂ) + z.im * I - z = ((x - z.re : ℝ) : ℂ) := by
          apply _root_.Complex.ext <;> simp
        rw [heq, _root_.Complex.norm_real, Real.norm_eq_abs]
      have hd2 : |w.re - z.re| ≤ dist w z := by
        rw [dist_eq_norm]; simpa using abs_re_le_norm (w - z)
      exact (hd1.trans_le (habs.trans hd2)).trans_lt hw_dist
    have hd := (hδ hmem hdist).le
    rwa [dist_eq_norm] at hd
  have hv : ∀ y ∈ [[z.im, w.im]], ‖f (w.re + y * I) - f z‖ ≤ ε / 2 := by
    intro y hy
    have hy0 : 0 ≤ y := by cases Set.mem_uIcc.mp hy <;> linarith
    have hmem : (w.re : ℂ) + y * I ∈ {u : ℂ | 0 ≤ u.im} := by simp [hy0]
    have hdist : dist ((w.re : ℂ) + y * I) z < δ := by
      have habs : |y - z.im| ≤ |w.im - z.im| := abs_sub_le_abs_sub_of_mem_uIcc hy
      have hd_le : dist ((w.re : ℂ) + y * I) z ≤ dist w z := by
        rw [dist_eq_re_im, dist_eq_re_im]
        refine Real.sqrt_le_sqrt ?_
        have hre_eq : ((w.re : ℂ) + y * I).re = w.re := by simp
        have him_eq : ((w.re : ℂ) + y * I).im = y := by simp
        rw [hre_eq, him_eq]
        have hsq : (y - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith
      exact hd_le.trans_lt hw_dist
    have hd := (hδ hmem hdist).le
    rwa [dist_eq_norm] at hd
  calc
    ‖wedgeIntegral z w (fun u ↦ f u - f z)‖ ≤ 2 * (ε / 2) * ‖w - z‖ :=
      norm_wedgeIntegral_le_of_norm_le hε2.le hh hv
    _ = ε * ‖w - z‖ := by ring

/-- Interior complex derivative of `Complex.wedgeIntegral` on `{z : ℂ | 0 < z.im}` from a basepoint
`b` in the closed upper half-plane `{b : ℂ | 0 ≤ b.im}`. -/
theorem hasDerivAt_wedgeIntegral_closedUHP {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    {b z : ℂ} (hb : 0 ≤ b.im) (hz : 0 < z.im) :
    HasDerivAt (fun w ↦ wedgeIntegral b w f) (f z) z :=
  (hasDerivWithinAt_wedgeIntegral_closedUHP hcont hdiff hb hz.le).hasDerivAt
    (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
      fun _ hu ↦ le_of_lt hu)

/-- Continuity of `w ↦ wedgeIntegral b w f` on `{w : ℂ | 0 ≤ w.im}`. -/
theorem continuousOn_wedgeIntegral_closedUHP {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    {b : ℂ} (hb : 0 ≤ b.im) :
    ContinuousOn (fun w ↦ wedgeIntegral b w f) {w : ℂ | 0 ≤ w.im} :=
  fun _ hz ↦ (hasDerivWithinAt_wedgeIntegral_closedUHP hcont hdiff hb hz).continuousWithinAt

/-! ### Wirtinger linear equivalence -/

/-- The $\mathbb{R}$-linear Wirtinger operator $h \mapsto a h + b \overline{h}$ on $\mathbb{C}$. -/
@[expose]
def wirtingerMap (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a +
    (ContinuousLinearMap.mul ℝ ℂ b).comp conjCLE.toContinuousLinearMap

lemma wirtingerMap_def (a b : ℂ) :
    wirtingerMap a b = ContinuousLinearMap.mul ℝ ℂ a +
      (ContinuousLinearMap.mul ℝ ℂ b).comp conjCLE.toContinuousLinearMap := rfl

@[simp]
lemma wirtingerMap_apply (a b h : ℂ) : wirtingerMap a b h = a * h + b * conj h := by
  simp [wirtingerMap]

lemma continuous_wirtingerMap : Continuous (fun p : ℂ × ℂ ↦ wirtingerMap p.1 p.2) := by
  let L₁ : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.mul ℝ ℂ
  let R : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip conjCLE.toContinuousLinearMap
  have h1 : Continuous (fun p : ℂ × ℂ ↦ L₁ p.1 + R (L₁ p.2)) :=
    (L₁.continuous.comp continuous_fst).add (R.continuous.comp (L₁.continuous.comp continuous_snd))
  refine h1.congr fun p ↦ ?_
  ext h
  simp [L₁, R, wirtingerMap]

/-- When $\|b\| < \|a\|$, the Wirtinger operator $h \mapsto a h + b \overline{h}$ is a continuous
$\mathbb{R}$-linear equivalence of $\mathbb{C}$ with explicit inverse
$w \mapsto (\|a\|^2 - \|b\|^2)^{-1} (\overline{a} w - b \overline{w})$. -/
@[expose]
def wirtingerEquiv (a b : ℂ) (hab : ‖b‖ < ‖a‖) : ℂ ≃L[ℝ] ℂ := by
  let d : ℝ := ‖a‖ ^ 2 - ‖b‖ ^ 2
  have hd : d ≠ 0 := sub_ne_zero.mpr (by
    intro heq
    have : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
    exact hab.ne' this)
  let r : ℂ := ((d⁻¹ : ℝ) : ℂ)
  refine ContinuousLinearEquiv.equivOfInverse (wirtingerMap a b)
    (wirtingerMap (r * conj a) (-r * b)) (fun h ↦ ?_) (fun w ↦ ?_)
  · rw [wirtingerMap_apply, wirtingerMap_apply, map_add, map_mul, map_mul, conj_conj]
    have ha : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, _root_.Complex.mul_conj, _root_.Complex.normSq_eq_norm_sq]
    have hb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [_root_.Complex.mul_conj, _root_.Complex.normSq_eq_norm_sq]
    have key : r * (conj a * a - b * conj b) = 1 := by
      rw [ha, hb]; dsimp [r, d]; norm_cast; exact inv_mul_cancel₀ hd
    calc
      r * conj a * (a * h + b * conj h) + -r * b * (conj a * conj h + conj b * h)
          = (r * (conj a * a - b * conj b)) * h := by ring
      _ = h := by rw [key, one_mul]
  · have hconj_r : conj r = r := _root_.Complex.conj_ofReal _
    have hconj_neg : conj (-r * b * conj w) = -r * conj b * w := by
      rw [map_mul, map_mul, map_neg, hconj_r, conj_conj]
    rw [wirtingerMap_apply, wirtingerMap_apply, map_add, map_mul, map_mul, conj_conj,
      hconj_r, hconj_neg]
    have ha : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [_root_.Complex.mul_conj, _root_.Complex.normSq_eq_norm_sq]
    have hb : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [_root_.Complex.mul_conj, _root_.Complex.normSq_eq_norm_sq]
    have key : r * (a * conj a - b * conj b) = 1 := by
      rw [ha, hb]; dsimp [r, d]; norm_cast; exact inv_mul_cancel₀ hd
    calc
      a * (r * conj a * w + -r * b * conj w) + b * (r * a * conj w + -r * conj b * w)
          = (r * (a * conj a - b * conj b)) * w := by ring
      _ = w := by rw [key, one_mul]

@[simp]
lemma wirtingerEquiv_toContinuousLinearMap (a b : ℂ) (hab : ‖b‖ < ‖a‖) :
    (wirtingerEquiv a b hab : ℂ →L[ℝ] ℂ) = wirtingerMap a b := rfl

@[simp]
lemma wirtingerEquiv_apply (a b : ℂ) (hab : ‖b‖ < ‖a‖) (h : ℂ) :
    wirtingerEquiv a b hab h = a * h + b * conj h := by
  change (wirtingerEquiv a b hab : ℂ →L[ℝ] ℂ) h = _
  rw [wirtingerEquiv_toContinuousLinearMap, wirtingerMap_apply]

/-! ### Becker's reflection and half-plane univalence criterion -/

/-- Becker's first-order reflection extension of a map `F` on $\overline{\mathbb{H}}$ with
logarithmic derivative branch `Φ` across the real axis:
`beckerReflection F Φ z = F z` for `0 ≤ z.im`, and
`F (conj z) + (z - conj z) * exp (Φ (conj z))` for `z.im < 0`. -/
@[expose]
def beckerReflection (F Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then F z else F (conj z) + (z - conj z) * exp (Φ (conj z))

lemma beckerReflection_def (F Φ : ℂ → ℂ) (z : ℂ) :
    beckerReflection F Φ z =
      if 0 ≤ z.im then F z else F (conj z) + (z - conj z) * exp (Φ (conj z)) := rfl

@[simp]
lemma beckerReflection_of_im_nonneg {F Φ : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.im) :
    beckerReflection F Φ z = F z := by
  simp [beckerReflection, hz]

lemma beckerReflection_of_im_neg {F Φ : ℂ → ℂ} {z : ℂ} (hz : z.im < 0) :
    beckerReflection F Φ z = F (conj z) + (z - conj z) * exp (Φ (conj z)) := by
  simp [beckerReflection, not_le.mpr hz]

/-- The $\mathbb{R}$-Fréchet derivative field of `beckerReflection F Φ`:
on $\{0 \le \mathrm{Im}\,z\}$ it is complex multiplication by $\exp(\Phi(z))$, while on
$\{\mathrm{Im}\,z < 0\}$ it is the Wirtinger map
$h \mapsto \exp(\Phi(\overline{z}))
\bigl(h + (z - \overline{z}) \Phi'(\overline{z}) \overline{h}\bigr)$. -/
@[expose]
def beckerReflectionFDeriv (Φ Φ' : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  if 0 ≤ z.im then wirtingerMap (exp (Φ z)) 0
  else wirtingerMap (exp (Φ (conj z))) ((z - conj z) * exp (Φ (conj z)) * Φ' (conj z))

lemma beckerReflectionFDeriv_def (Φ Φ' : ℂ → ℂ) (z : ℂ) :
    beckerReflectionFDeriv Φ Φ' z =
      if 0 ≤ z.im then wirtingerMap (exp (Φ z)) 0
      else wirtingerMap (exp (Φ (conj z))) ((z - conj z) * exp (Φ (conj z)) * Φ' (conj z)) := rfl

private lemma beckerReflectionFDeriv_of_im_nonneg {Φ Φ' : ℂ → ℂ} {z : ℂ} (hz : 0 ≤ z.im) :
    beckerReflectionFDeriv Φ Φ' z = wirtingerMap (exp (Φ z)) 0 := by
  simp [beckerReflectionFDeriv, hz]

private lemma beckerReflectionFDeriv_of_im_neg {Φ Φ' : ℂ → ℂ} {z : ℂ} (hz : z.im < 0) :
    beckerReflectionFDeriv Φ Φ' z =
      wirtingerMap (exp (Φ (conj z))) ((z - conj z) * exp (Φ (conj z)) * Φ' (conj z)) := by
  simp [beckerReflectionFDeriv, not_le.mpr hz]

private lemma continuous_beckerReflectionFDeriv {Φ Φ' : ℂ → ℂ}
    (hΦ_cont : ContinuousOn Φ {z : ℂ | 0 ≤ z.im})
    (hΦ'_cont : ContinuousOn (fun z : ℂ ↦ (z.im : ℂ) * Φ' z) {z : ℂ | 0 ≤ z.im}) :
    Continuous (beckerReflectionFDeriv Φ Φ') := by
  have hcover : {z : ℂ | 0 ≤ z.im} ∪ {z : ℂ | z.im ≤ 0} = univ := by
    ext z; simp [le_total 0 z.im]
  let g₁ : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ wirtingerMap (exp (Φ z)) 0
  let g₂ : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    wirtingerMap (exp (Φ (conj z))) ((z - conj z) * exp (Φ (conj z)) * Φ' (conj z))
  have hg₁_cont : ContinuousOn g₁ {z : ℂ | 0 ≤ z.im} :=
    continuous_wirtingerMap.comp_continuousOn
      ((continuous_exp.comp_continuousOn hΦ_cont).prodMk (continuousOn_const (c := (0 : ℂ))))
  have hconj_maps : MapsTo conj {z : ℂ | z.im ≤ 0} {z : ℂ | 0 ≤ z.im} := fun z hz ↦ by
    change 0 ≤ (conj z).im
    simp only [conj_im]
    linarith [show z.im ≤ 0 from hz]
  have hb_eq : ∀ z : ℂ, (z - conj z) * exp (Φ (conj z)) * Φ' (conj z) =
      (-2 * I) * exp (Φ (conj z)) * (((conj z).im : ℂ) * Φ' (conj z)) := fun z ↦ by
    have hsub : z - conj z = (-2 * I) * ((conj z).im : ℂ) := by
      apply _root_.Complex.ext <;> simp; ring
    rw [hsub]; ring
  have hg₂_cont : ContinuousOn g₂ {z : ℂ | z.im ≤ 0} := by
    have hexp_c : ContinuousOn (fun z : ℂ ↦ exp (Φ (conj z))) {z : ℂ | z.im ≤ 0} :=
      continuous_exp.comp_continuousOn (hΦ_cont.comp continuous_conj.continuousOn hconj_maps)
    have him_c : ContinuousOn (fun z : ℂ ↦ ((conj z).im : ℂ) * Φ' (conj z))
        {z : ℂ | z.im ≤ 0} :=
      hΦ'_cont.comp continuous_conj.continuousOn hconj_maps
    have hb_c : ContinuousOn (fun z : ℂ ↦ (z - conj z) * exp (Φ (conj z)) * Φ' (conj z))
        {z : ℂ | z.im ≤ 0} := by
      refine ContinuousOn.congr ?_ (fun z _ ↦ hb_eq z)
      exact ((continuousOn_const (c := (-2 : ℂ) * I)).mul hexp_c).mul him_c
    exact continuous_wirtingerMap.comp_continuousOn (hexp_c.prodMk hb_c)
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  by_cases hz_pos : 0 < z.im
  · have hnhds : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 z :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz_pos)
        fun _ hu ↦ le_of_lt hu
    refine (hg₁_cont.continuousAt hnhds).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz_pos] with w hw
    exact (beckerReflectionFDeriv_of_im_nonneg (le_of_lt hw)).symm
  · by_cases hz_neg : z.im < 0
    · have hnhds : {w : ℂ | w.im ≤ 0} ∈ 𝓝 z :=
        Filter.mem_of_superset ((isOpen_lt continuous_im continuous_const).mem_nhds hz_neg)
          fun _ hu ↦ le_of_lt hu
      refine (hg₂_cont.continuousAt hnhds).congr ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hz_neg] with w hw
      exact (beckerReflectionFDeriv_of_im_neg hw).symm
    · have hzim : z.im = 0 := le_antisymm (not_lt.mp hz_pos) (not_lt.mp hz_neg)
      have hg_eq : ∀ w : ℂ, w.im = 0 → beckerReflectionFDeriv Φ Φ' w = g₂ w := fun w hw ↦ by
        rw [beckerReflectionFDeriv_of_im_nonneg hw.ge]
        have hconj_w : conj w = w := by apply _root_.Complex.ext <;> simp [hw]
        simp [g₂, hconj_w]
      have h1 : ContinuousWithinAt (beckerReflectionFDeriv Φ Φ') {w : ℂ | 0 ≤ w.im} z :=
        (hg₁_cont z hzim.ge).congr (fun w hw ↦ beckerReflectionFDeriv_of_im_nonneg hw)
          (beckerReflectionFDeriv_of_im_nonneg hzim.ge)
      have h2 : ContinuousWithinAt (beckerReflectionFDeriv Φ Φ') {w : ℂ | w.im ≤ 0} z := by
        refine (hg₂_cont z hzim.le).congr (fun w hw ↦ ?_) (hg_eq z hzim)
        by_cases hw0 : w.im = 0
        · exact hg_eq w hw0
        · exact beckerReflectionFDeriv_of_im_neg (lt_of_le_of_ne hw hw0)
      have hunion : ContinuousWithinAt (beckerReflectionFDeriv Φ Φ')
          ({w : ℂ | 0 ≤ w.im} ∪ {w : ℂ | w.im ≤ 0}) z :=
        continuousWithinAt_union.mpr ⟨h1, h2⟩
      rwa [hcover, continuousWithinAt_univ] at hunion

private lemma hasFDerivAt_mul_of_hasDerivAt {g : ℂ → ℂ} {c z : ℂ} (hg : HasDerivAt g c z) :
    HasFDerivAt g (ContinuousLinearMap.mul ℝ ℂ c) z := by
  have h1 : HasFDerivAt g
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) z :=
    hg.hasFDerivAt.restrictScalars ℝ
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ =
      ContinuousLinearMap.mul ℝ ℂ c := by
    ext h; simp [mul_comm]
  rwa [heq] at h1

private lemma hasFDerivWithinAt_mul_of_hasDerivWithinAt {g : ℂ → ℂ} {s : Set ℂ} {c z : ℂ}
    (hg : HasDerivWithinAt g c s z) :
    HasFDerivWithinAt g (ContinuousLinearMap.mul ℝ ℂ c) s z := by
  have h1 : HasFDerivWithinAt g
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) s z :=
    hg.hasFDerivWithinAt.restrictScalars ℝ
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ =
      ContinuousLinearMap.mul ℝ ℂ c := by
    ext h; simp [mul_comm]
  rwa [heq] at h1

private lemma hasFDerivAt_beckerReflection {F Φ Φ' : ℂ → ℂ}
    (hF_deriv : ∀ z : ℂ, 0 ≤ z.im →
      HasDerivWithinAt F (exp (Φ z)) {w : ℂ | 0 ≤ w.im} z)
    (hΦ_cont : ContinuousOn Φ {z : ℂ | 0 ≤ z.im})
    (hΦ_deriv : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (Φ' z) z) (z : ℂ) :
    HasFDerivAt (beckerReflection F Φ) (beckerReflectionFDeriv Φ Φ' z) z := by
  let g₂ : ℂ → ℂ := fun w ↦ F (conj w) + (w - conj w) * exp (Φ (conj w))
  have hg₂_fderiv_neg : ∀ w : ℂ, w.im < 0 →
      HasFDerivAt g₂ (wirtingerMap (exp (Φ (conj w)))
        ((w - conj w) * exp (Φ (conj w)) * Φ' (conj w))) w := by
    intro w hw
    have hcw_pos : 0 < (conj w).im := by simp; linarith
    have hF_at : HasDerivAt F (exp (Φ (conj w))) (conj w) :=
      (hF_deriv (conj w) hcw_pos.le).hasDerivAt
        (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hcw_pos)
          fun _ hu ↦ le_of_lt hu)
    have hconj_fd : HasFDerivAt conj conjCLE.toContinuousLinearMap w :=
      conjCLE.toContinuousLinearMap.hasFDerivAt
    have h1 : HasFDerivAt (fun u ↦ F (conj u))
        ((ContinuousLinearMap.mul ℝ ℂ (exp (Φ (conj w)))).comp
          conjCLE.toContinuousLinearMap) w :=
      (hasFDerivAt_mul_of_hasDerivAt hF_at).comp w hconj_fd
    have hsub_fd : HasFDerivAt (fun u : ℂ ↦ u - conj u)
        (ContinuousLinearMap.id ℝ ℂ - conjCLE.toContinuousLinearMap) w :=
      (hasFDerivAt_id w).sub hconj_fd
    have hexp_at : HasDerivAt (fun u ↦ exp (Φ u)) (exp (Φ (conj w)) * Φ' (conj w)) (conj w) := by
      simpa [mul_comm] using (hΦ_deriv (conj w) hcw_pos).cexp
    have hexp_fd : HasFDerivAt (fun u ↦ exp (Φ (conj u)))
        ((ContinuousLinearMap.mul ℝ ℂ (exp (Φ (conj w)) * Φ' (conj w))).comp
          conjCLE.toContinuousLinearMap) w :=
      (hasFDerivAt_mul_of_hasDerivAt hexp_at).comp w hconj_fd
    have hprod := hsub_fd.mul hexp_fd
    have hsum := h1.add hprod
    have heq_fd : (ContinuousLinearMap.mul ℝ ℂ (exp (Φ (conj w)))).comp
          conjCLE.toContinuousLinearMap +
        ((w - conj w) • (ContinuousLinearMap.mul ℝ ℂ (exp (Φ (conj w)) * Φ' (conj w))).comp
            conjCLE.toContinuousLinearMap +
          exp (Φ (conj w)) • (ContinuousLinearMap.id ℝ ℂ - conjCLE.toContinuousLinearMap)) =
        wirtingerMap (exp (Φ (conj w)))
          ((w - conj w) * exp (Φ (conj w)) * Φ' (conj w)) := by
      ext h
      change exp (Φ (conj w)) * conj h +
        ((w - conj w) * (exp (Φ (conj w)) * Φ' (conj w) * conj h) +
          exp (Φ (conj w)) * (h - conj h)) =
        exp (Φ (conj w)) * h +
          ((w - conj w) * exp (Φ (conj w)) * Φ' (conj w)) * conj h
      ring
    rwa [heq_fd] at hsum
  by_cases hz_pos : 0 < z.im
  · have hopen := (isOpen_lt continuous_const continuous_im).mem_nhds hz_pos
    have hF_at : HasDerivAt F (exp (Φ z)) z := (hF_deriv z hz_pos.le).hasDerivAt
      (Filter.mem_of_superset hopen fun _ hu ↦ le_of_lt hu)
    have hF_fd : HasFDerivAt F (wirtingerMap (exp (Φ z)) 0) z := by
      have h1 := hasFDerivAt_mul_of_hasDerivAt hF_at
      have heq : ContinuousLinearMap.mul ℝ ℂ (exp (Φ z)) = wirtingerMap (exp (Φ z)) 0 := by
        ext h; simp [wirtingerMap_apply]
      rwa [heq] at h1
    rw [beckerReflectionFDeriv_of_im_nonneg hz_pos.le]
    refine hF_fd.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with w hw
    exact beckerReflection_of_im_nonneg (le_of_lt hw)
  · by_cases hz_neg : z.im < 0
    · have hopen := (isOpen_lt continuous_im continuous_const).mem_nhds hz_neg
      rw [beckerReflectionFDeriv_of_im_neg hz_neg]
      refine (hg₂_fderiv_neg z hz_neg).congr_of_eventuallyEq ?_
      filter_upwards [hopen] with w hw
      exact beckerReflection_of_im_neg hw
    · have hzim : z.im = 0 := le_antisymm (not_lt.mp hz_pos) (not_lt.mp hz_neg)
      rw [beckerReflectionFDeriv_of_im_nonneg hzim.ge]
      have h_upper : HasFDerivWithinAt (beckerReflection F Φ) (wirtingerMap (exp (Φ z)) 0)
          {w : ℂ | 0 ≤ w.im} z := by
        have h1 : HasFDerivWithinAt F (wirtingerMap (exp (Φ z)) 0) {w : ℂ | 0 ≤ w.im} z := by
          have hw1 := hasFDerivWithinAt_mul_of_hasDerivWithinAt (hF_deriv z hzim.ge)
          have heq : ContinuousLinearMap.mul ℝ ℂ (exp (Φ z)) = wirtingerMap (exp (Φ z)) 0 := by
            ext h; simp [wirtingerMap_apply]
          rwa [heq] at hw1
        exact h1.congr (fun w hw ↦ beckerReflection_of_im_nonneg hw)
          (beckerReflection_of_im_nonneg hzim.ge)
      have h_lower : HasFDerivWithinAt (beckerReflection F Φ) (wirtingerMap (exp (Φ z)) 0)
          {w : ℂ | w.im ≤ 0} z := by
        have hconj_z : conj z = z := by apply _root_.Complex.ext <;> simp [hzim]
        have hconj_maps : MapsTo conj {w : ℂ | w.im ≤ 0} {w : ℂ | 0 ≤ w.im} := fun w hw ↦ by
          change 0 ≤ (conj w).im; simp only [conj_im]; linarith [show w.im ≤ 0 from hw]
        have hFc : HasFDerivWithinAt (fun w ↦ F (conj w))
            ((ContinuousLinearMap.mul ℝ ℂ (exp (Φ z))).comp
              conjCLE.toContinuousLinearMap) {w : ℂ | w.im ≤ 0} z := by
          have hFw : HasFDerivWithinAt F
              (ContinuousLinearMap.mul ℝ ℂ (exp (Φ z))) {w : ℂ | 0 ≤ w.im} (conj z) := by
            rw [hconj_z]
            exact hasFDerivWithinAt_mul_of_hasDerivWithinAt (hF_deriv z hzim.ge)
          exact hFw.comp z conjCLE.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt hconj_maps
        have hprod_w : HasFDerivWithinAt (fun w : ℂ ↦ (w - conj w) * exp (Φ (conj w)))
            (wirtingerMap (exp (Φ z)) (-exp (Φ z))) {w : ℂ | w.im ≤ 0} z := by
          rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
          intro ε hε
          have hε2 : 0 < ε / 2 := half_pos hε
          have hexp_c : ContinuousWithinAt (fun w : ℂ ↦ exp (Φ (conj w))) {w : ℂ | w.im ≤ 0} z :=
            continuous_exp.continuousAt.comp_continuousWithinAt
              ((hΦ_cont (conj z) (by simp [hconj_z, hzim])).comp
                continuous_conj.continuousWithinAt hconj_maps)
          rw [Metric.continuousWithinAt_iff] at hexp_c
          obtain ⟨δ, hδ_pos, hδ⟩ := hexp_c (ε / 2) hε2
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨δ, hδ_pos, fun w hw_dist hw_im ↦ ?_⟩
          have hsub_z : z - conj z = 0 := by rw [hconj_z, sub_self]
          have hlin : (w - conj w) * exp (Φ (conj w)) - (z - conj z) * exp (Φ (conj z)) -
              wirtingerMap (exp (Φ z)) (-exp (Φ z)) (w - z) =
              (w - conj w) * (exp (Φ (conj w)) - exp (Φ z)) := by
            rw [hsub_z, zero_mul, sub_zero, wirtingerMap_apply, map_sub, hconj_z]
            ring
          rw [hlin, norm_mul]
          have hw_sub : ‖w - conj w‖ ≤ 2 * ‖w - z‖ := by
            have heq : w - conj w = (w - z) - conj (w - z) := by
              rw [map_sub, hconj_z]; ring
            rw [heq]
            calc
              ‖(w - z) - conj (w - z)‖ ≤ ‖w - z‖ + ‖conj (w - z)‖ := norm_sub_le _ _
              _ = 2 * ‖w - z‖ := by rw [norm_conj]; ring
          have hexp_le : ‖exp (Φ (conj w)) - exp (Φ z)‖ ≤ ε / 2 := by
            have hd := (hδ hw_im hw_dist).le
            rwa [hconj_z, dist_eq_norm] at hd
          calc
            ‖w - conj w‖ * ‖exp (Φ (conj w)) - exp (Φ z)‖
                ≤ (2 * ‖w - z‖) * (ε / 2) :=
                  mul_le_mul hw_sub hexp_le (norm_nonneg _) (by positivity)
            _ = ε * ‖w - z‖ := by ring
        have hg₂_w : HasFDerivWithinAt g₂ (wirtingerMap (exp (Φ z)) 0)
            {w : ℂ | w.im ≤ 0} z := by
          have hsum := hFc.add hprod_w
          have heq_fd : (ContinuousLinearMap.mul ℝ ℂ (exp (Φ z))).comp
                conjCLE.toContinuousLinearMap +
              wirtingerMap (exp (Φ z)) (-exp (Φ z)) =
              wirtingerMap (exp (Φ z)) 0 := by
            ext h
            change exp (Φ z) * conj h + (exp (Φ z) * h + -exp (Φ z) * conj h) =
              exp (Φ z) * h + 0 * conj h
            ring
          rwa [heq_fd] at hsum
        refine hg₂_w.congr (fun w hw ↦ ?_) ?_
        · by_cases hw0 : w.im = 0
          · have hcw : conj w = w := by apply _root_.Complex.ext <;> simp [hw0]
            simp [beckerReflection_of_im_nonneg hw0.ge, g₂, hcw]
          · exact beckerReflection_of_im_neg (lt_of_le_of_ne hw hw0)
        · simp [beckerReflection_of_im_nonneg hzim.ge, g₂, hconj_z]
      have hunion := h_upper.union h_lower
      have hcover : {w : ℂ | 0 ≤ w.im} ∪ {w : ℂ | w.im ≤ 0} = univ := by
        ext w; simp [le_total 0 w.im]
      rwa [hcover, hasFDerivWithinAt_univ] at hunion

/-- **Becker's Global Reflection Theorem**: if `F` has closed-half-plane derivative `exp ∘ Φ` where
`Φ` is continuous on $\overline{\mathbb{H}}$ and holomorphic on $\mathbb{H}$ with derivative `Φ'`
such that `z ↦ (z.im : ℂ) * Φ' z` extends continuously to $\overline{\mathbb{H}}$ with
`2 * z.im * ‖Φ' z‖ < 1` for all `0 < z.im`, and if `beckerReflection F Φ` is coercive at infinity,
then `beckerReflection F Φ` is a global homeomorphic bijection of $\mathbb{C}$ onto $\mathbb{C}$. -/
theorem bijective_beckerReflection_of_cobounded {F Φ Φ' : ℂ → ℂ}
    (hF_deriv : ∀ z : ℂ, 0 ≤ z.im →
      HasDerivWithinAt F (exp (Φ z)) {w : ℂ | 0 ≤ w.im} z)
    (hΦ_cont : ContinuousOn Φ {z : ℂ | 0 ≤ z.im})
    (hΦ_deriv : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (Φ' z) z)
    (hΦ'_cont : ContinuousOn (fun z : ℂ ↦ (z.im : ℂ) * Φ' z) {z : ℂ | 0 ≤ z.im})
    (hbecker : ∀ z : ℂ, 0 < z.im → 2 * z.im * ‖Φ' z‖ < 1)
    (hcoercive : Tendsto (beckerReflection F Φ) (cobounded ℂ) (cobounded ℂ)) :
    Bijective (beckerReflection F Φ) := by
  let G := beckerReflection F Φ
  have hG_fderiv : ∀ z : ℂ, HasFDerivAt G (beckerReflectionFDeriv Φ Φ' z) z :=
    hasFDerivAt_beckerReflection hF_deriv hΦ_cont hΦ_deriv
  have hG'_cont : Continuous (beckerReflectionFDeriv Φ Φ') :=
    continuous_beckerReflectionFDeriv hΦ_cont hΦ'_cont
  have hG_strict : ∀ z : ℂ, HasStrictFDerivAt G (beckerReflectionFDeriv Φ Φ' z) z := fun z ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (Filter.Eventually.of_forall hG_fderiv) hG'_cont.continuousAt
  have hG_local : IsLocalHomeomorph G := by
    refine IsLocalHomeomorph.mk G fun z ↦ ?_
    have hexiv : ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = beckerReflectionFDeriv Φ Φ' z := by
      by_cases hz : 0 ≤ z.im
      · refine ⟨wirtingerEquiv (exp (Φ z)) 0 (by simp [norm_exp, Real.exp_pos]), ?_⟩
        rw [beckerReflectionFDeriv_of_im_nonneg hz, wirtingerEquiv_toContinuousLinearMap]
      · have hz_neg : z.im < 0 := not_le.mp hz
        have hcz_pos : 0 < (conj z).im := by simp; linarith
        have hlt : ‖(z - conj z) * exp (Φ (conj z)) * Φ' (conj z)‖ < ‖exp (Φ (conj z))‖ := by
          have hsub_norm : ‖z - conj z‖ = 2 * (conj z).im := by
            have heq : z - conj z = ((-2 * (conj z).im : ℝ) : ℂ) * I := by
              apply _root_.Complex.ext <;> simp; ring
            rw [heq, norm_mul, _root_.Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
              abs_of_neg (by linarith)]
            ring
          rw [norm_mul, norm_mul, hsub_norm]
          have hexp_pos : 0 < ‖exp (Φ (conj z))‖ := norm_pos_iff.mpr (exp_ne_zero _)
          calc
            2 * (conj z).im * ‖exp (Φ (conj z))‖ * ‖Φ' (conj z)‖
                = (2 * (conj z).im * ‖Φ' (conj z)‖) * ‖exp (Φ (conj z))‖ := by ring
            _ < 1 * ‖exp (Φ (conj z))‖ :=
                  mul_lt_mul_of_pos_right (hbecker (conj z) hcz_pos) hexp_pos
            _ = ‖exp (Φ (conj z))‖ := one_mul _
        refine ⟨wirtingerEquiv (exp (Φ (conj z)))
          ((z - conj z) * exp (Φ (conj z)) * Φ' (conj z)) hlt, ?_⟩
        rw [beckerReflectionFDeriv_of_im_neg hz_neg, wirtingerEquiv_toContinuousLinearMap]
    obtain ⟨e, he⟩ := hexiv
    have hs : HasStrictFDerivAt G (e : ℂ →L[ℝ] ℂ) z := he ▸ hG_strict z
    exact ⟨hs.toOpenPartialHomeomorph G, hs.mem_toOpenPartialHomeomorph_source,
      fun _ _ ↦ (congr_fun hs.toOpenPartialHomeomorph_coe _).symm⟩
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun z ↦ (hG_fderiv z).continuousAt
  have hG_proper : IsProperMap G := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hG_cont, ?_⟩
    simpa [Metric.cobounded_eq_cocompact] using hcoercive
  have hG_cov : IsCoveringMap G := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hG_proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ ↦ ?_) ?_
    · refine (hG_proper.isCompact_preimage isCompact_singleton).finite ?_
      refine hG_local.isLocalHomeomorphOn.isDiscrete_of_image ?_
      exact Set.Subsingleton.isDiscrete
        ((Set.subsingleton_singleton (a := y)).anti (image_preimage_subset G {y}))
    · simpa [preimage_univ, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using hG_local
  exact ⟨hG_cov.injective, hG_cov.surjective⟩

/-- **Becker's Half-Plane Univalence Criterion**: let `Φ` be continuous on
$\overline{\mathbb{H}} = \{z \in \mathbb{C} : 0 \le \mathrm{Im}\,z\}$ and holomorphic on
$\mathbb{H} = \{z \in \mathbb{C} : 0 < \mathrm{Im}\,z\}$ with derivative `Φ'` such that
`z ↦ (z.im : ℂ) * Φ' z` extends continuously to $\overline{\mathbb{H}}$ and satisfies
`2 * z.im * ‖Φ' z‖ < 1` on $\mathbb{H}$. Let `F z := wedgeIntegral b z (fun w ↦ exp (Φ w))` for a
basepoint `b` with `0 ≤ b.im`. If `beckerReflection F Φ` is coercive at infinity, then `F` is
holomorphic and injective on $\mathbb{H}$, satisfies `exp (Φ z) = deriv F z` on $\mathbb{H}$, and
tends to `∞` along `cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}`. -/
theorem becker_univalent_closedUHP {Φ Φ' : ℂ → ℂ} {b : ℂ} (hb : 0 ≤ b.im)
    (hΦ_cont : ContinuousOn Φ {z : ℂ | 0 ≤ z.im})
    (hΦ_diff : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im})
    (hΦ_deriv : ∀ z : ℂ, 0 < z.im → HasDerivAt Φ (Φ' z) z)
    (hΦ'_cont : ContinuousOn (fun z : ℂ ↦ (z.im : ℂ) * Φ' z) {z : ℂ | 0 ≤ z.im})
    (hbecker : ∀ z : ℂ, 0 < z.im → 2 * z.im * ‖Φ' z‖ < 1)
    (hcoercive : Tendsto
      (beckerReflection (fun z ↦ wedgeIntegral b z (fun w ↦ exp (Φ w))) Φ)
      (cobounded ℂ) (cobounded ℂ)) :
    let F := fun z ↦ wedgeIntegral b z (fun w ↦ exp (Φ w))
    DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
      InjOn F {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → exp (Φ z) = deriv F z) ∧
      Tendsto F (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) := by
  dsimp only
  set F := fun z ↦ wedgeIntegral b z (fun w ↦ exp (Φ w))
  have hexp_cont : ContinuousOn (fun w ↦ exp (Φ w)) {z : ℂ | 0 ≤ z.im} :=
    continuous_exp.comp_continuousOn hΦ_cont
  have hexp_diff : DifferentiableOn ℂ (fun w ↦ exp (Φ w)) {z : ℂ | 0 < z.im} :=
    hΦ_diff.cexp
  have hF_deriv_within : ∀ z : ℂ, 0 ≤ z.im →
      HasDerivWithinAt F (exp (Φ z)) {w : ℂ | 0 ≤ w.im} z :=
    fun z hz ↦ hasDerivWithinAt_wedgeIntegral_closedUHP hexp_cont hexp_diff hb hz
  have hF_deriv_uhp : ∀ z : ℂ, 0 < z.im → HasDerivAt F (exp (Φ z)) z :=
    fun z hz ↦ hasDerivAt_wedgeIntegral_closedUHP hexp_cont hexp_diff hb hz
  have hbij := bijective_beckerReflection_of_cobounded hF_deriv_within hΦ_cont hΦ_deriv
    hΦ'_cont hbecker hcoercive
  refine ⟨fun z hz ↦ (hF_deriv_uhp z hz).differentiableAt.differentiableWithinAt,
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun z hz ↦ (hF_deriv_uhp z hz).deriv.symm, ?_⟩
  · apply hbij.injective
    have h1 : beckerReflection F Φ z₁ = F z₁ := beckerReflection_of_im_nonneg (le_of_lt hz₁)
    have h2 : beckerReflection F Φ z₂ = F z₂ := beckerReflection_of_im_nonneg (le_of_lt hz₂)
    rw [h1, h2]
    exact heq
  · have h_tendsto_G : Tendsto (beckerReflection F Φ)
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.im}) (cobounded ℂ) :=
      hcoercive.mono_left inf_le_left
    refine h_tendsto_G.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self {z : ℂ | 0 < z.im})] with z hz
    exact beckerReflection_of_im_nonneg (le_of_lt hz)

end PaperLib.Complex
