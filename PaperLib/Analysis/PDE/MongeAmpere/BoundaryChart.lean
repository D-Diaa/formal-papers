/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.PDE.MongeAmpere.SavinDomain

/-!
# Smooth Strip Cutoffs, Determinant Regularity, and Local Boundary-Flattening Charts

This module develops three reusable analytic tools under standard Lean axioms:

* `PaperLib.Analysis.PDE.MongeAmpere.SmoothCutoff`: a smooth nonnegative unit-mass
  one-dimensional bump density supported strictly inside an open interval `(a, b)`, its monotone
  `C^∞` transition primitive `t ↦ ∫ x in a..t, density x`, an explicit canonical construction
  `SmoothCutoff.ofInterval`, and the 1D Hölder cancellation bound
  `SmoothCutoff.holder_cancellation` for rescaled differences
  `density (s / ε) / ε - density (s / r) / r`.
* `PaperLib.Analysis.PDE.MongeAmpere.contDiffOn_det_fderiv`: `C^m` regularity of the Jacobian
  determinant `y ↦ (fderiv 𝕜 f y).det` on open subsets of finite-dimensional normed spaces over
  complete nontrivially normed fields.
* `PaperLib.Analysis.PDE.MongeAmpere.BoundaryFlatteningChart` and
  `PaperLib.Analysis.PDE.MongeAmpere.exists_boundaryFlatteningChart`: local `C^k`
  boundary-flattening charts around boundary points `z₀ ∈ W` where `ρ z₀ = 0` and
  `∇ ρ z₀ ≠ 0`, together with Lipschitz, Jacobian determinant, gradient composition bounds, and
  non-tangential cone estimates along normal fibers for uniformly convex `C³` defining functions.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer-Verlag, 2001, `doi:10.1007/978-3-642-61798-0`.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics **12**, American Mathematical Society, 1996, `doi:10.1090/gsm/012`.
* O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
  J. Amer. Math. Soc. **26** (2013), no. 1, 63–99, `doi:10.1090/s0894-0347-2012-00747-4`.
* N. S. Trudinger and X.-J. Wang, *Boundary regularity for the Monge–Ampère and affine maximal
  surface equations*, Ann. of Math. (2) **167** (2008), no. 3, 993–1028,
  `doi:10.4007/annals.2008.167.993`.
-/

noncomputable section

namespace PaperLib.Analysis.PDE.MongeAmpere

open Filter InnerProductSpace MeasureTheory Measure Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section SmoothCutoff

public section

/-- A smooth nonnegative unit-mass 1D bump density supported strictly inside `(a, b)`. -/
@[ext]
structure SmoothCutoff (a b : ℝ) where
  /-- Smooth nonnegative unit-mass bump density supported strictly inside `(a, b)`. -/
  density : ℝ → ℝ
  /-- Strict ordering between interval endpoints. -/
  hab : a < b
  /-- Smoothness of `density`. -/
  contDiff_density : ContDiff ℝ ∞ density
  /-- Pointwise nonnegativity of `density`. -/
  nonneg_density : ∀ t, 0 ≤ density t
  /-- Topological support of `density` lies strictly inside `(a, b)`. -/
  tsupport_density_subset : tsupport density ⊆ Ioo a b
  /-- Unit total integral of `density`. -/
  integral_density : ∫ t, density t = 1

namespace SmoothCutoff

/-- Smooth monotone transition primitive `t ↦ ∫ x in a..t, c.density x` transitioning from `0`
on `(-∞, a]` to `1` on `[b, +∞)`. -/
def primitive {a b : ℝ} (c : SmoothCutoff a b) (t : ℝ) : ℝ :=
  ∫ x in a..t, c.density x

/-- The bump density of a `SmoothCutoff` is continuous. -/
theorem continuous_density {a b : ℝ} (c : SmoothCutoff a b) : Continuous c.density :=
  c.contDiff_density.continuous

/-- The bump density of a `SmoothCutoff` has compact support. -/
theorem hasCompactSupport_density {a b : ℝ} (c : SmoothCutoff a b) :
    HasCompactSupport c.density :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (c.tsupport_density_subset.trans Ioo_subset_Icc_self)

/-- The bump density of a `SmoothCutoff` is integrable on `ℝ`. -/
theorem integrable_density {a b : ℝ} (c : SmoothCutoff a b) : Integrable c.density :=
  c.continuous_density.integrable_of_hasCompactSupport c.hasCompactSupport_density

/-- The bump density vanishes outside `(a, b)`. -/
theorem density_eq_zero_of_notMem {a b : ℝ} (c : SmoothCutoff a b) {t : ℝ}
    (ht : t ∉ Ioo a b) : c.density t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ ht (c.tsupport_density_subset h)

/-- Fundamental theorem of calculus for `SmoothCutoff.primitive`: its derivative is `c.density`. -/
theorem hasDerivAt_primitive {a b : ℝ} (c : SmoothCutoff a b) (t : ℝ) :
    HasDerivAt c.primitive (c.density t) t :=
  intervalIntegral.integral_hasDerivAt_right (c.continuous_density.intervalIntegrable a t)
    (c.continuous_density.stronglyMeasurableAtFilter _ _) c.continuous_density.continuousAt

/-- Defining integral identity for `SmoothCutoff.primitive`. -/
theorem primitive_eq_integral {a b : ℝ} (c : SmoothCutoff a b) (t : ℝ) :
    c.primitive t = ∫ x in a..t, c.density x := by
  unfold primitive; rfl

/-- `SmoothCutoff.primitive` is `C^∞`. -/
theorem contDiff_primitive {a b : ℝ} (c : SmoothCutoff a b) : ContDiff ℝ ∞ c.primitive := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun t ↦ (c.hasDerivAt_primitive t).continuousAt
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (c.hasDerivAt_primitive t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hderiv : deriv c.primitive = c.density := funext fun t ↦ (c.hasDerivAt_primitive t).deriv
    rw [hderiv]
    exact c.contDiff_density.of_le (by simp)

/-- `SmoothCutoff.primitive` is monotone nondecreasing. -/
theorem monotone_primitive {a b : ℝ} (c : SmoothCutoff a b) : Monotone c.primitive := by
  intro t₁ t₂ ht
  dsimp only [primitive]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.continuous_density.intervalIntegrable a t₁)
    (c.continuous_density.intervalIntegrable t₁ t₂)]
  have hnn : 0 ≤ ∫ x in t₁..t₂, c.density x :=
    intervalIntegral.integral_nonneg ht fun x _ ↦ c.nonneg_density x
  linarith

/-- `SmoothCutoff.primitive` vanishes on `(-∞, a]`. -/
theorem primitive_eq_zero_of_le {a b : ℝ} (c : SmoothCutoff a b) {t : ℝ} (ht : t ≤ a) :
    c.primitive t = 0 := by
  dsimp only [primitive]
  have hzero : EqOn c.density (fun _ ↦ (0 : ℝ)) (Set.uIcc a t) := fun x hx ↦ by
    have hx_le : x ≤ a := by
      rcases Set.mem_uIcc.1 hx with h | h <;> linarith [h.2]
    exact c.density_eq_zero_of_notMem fun h ↦ by linarith [h.1]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- `SmoothCutoff.primitive` equals `1` on `[b, +∞)`. -/
theorem primitive_eq_one_of_ge {a b : ℝ} (c : SmoothCutoff a b) {t : ℝ} (ht : b ≤ t) :
    c.primitive t = 1 := by
  dsimp only [primitive]
  rw [intervalIntegral.integral_of_le (le_trans c.hab.le ht)]
  have hsub : Function.support c.density ⊆ Ioc a t := fun x hx ↦ by
    by_contra hnot
    exact hx (c.density_eq_zero_of_notMem fun h ↦ hnot ⟨h.1, h.2.le.trans ht⟩)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    by_contra hne
    exact hx (hsub hne)]
  exact c.integral_density

/-- `SmoothCutoff.primitive` is everywhere nonnegative. -/
theorem primitive_nonneg {a b : ℝ} (c : SmoothCutoff a b) (t : ℝ) : 0 ≤ c.primitive t := by
  by_cases ht : t ≤ a
  · rw [c.primitive_eq_zero_of_le ht]
  · push Not at ht
    simpa only [c.primitive_eq_zero_of_le le_rfl] using c.monotone_primitive ht.le

/-- `SmoothCutoff.primitive` is everywhere bounded above by `1`. -/
theorem primitive_le_one {a b : ℝ} (c : SmoothCutoff a b) (t : ℝ) : c.primitive t ≤ 1 := by
  by_cases ht : b ≤ t
  · rw [c.primitive_eq_one_of_ge ht]
  · push Not at ht
    exact (c.monotone_primitive ht.le).trans (by rw [c.primitive_eq_one_of_ge le_rfl])

/-- Canonical `SmoothCutoff` on any nonempty open interval `(a, b)`. -/
def ofInterval {a b : ℝ} (hab : a < b) : SmoothCutoff a b :=
  let mid : ℝ := (a + b) / 2
  let half : ℝ := (b - a) / 2
  let f : ContDiffBump mid := ⟨half / 4, half / 2, by positivity, by dsimp only [half]; linarith⟩
  { density := f.normed volume
    hab := hab
    contDiff_density := f.contDiff_normed
    nonneg_density := f.nonneg_normed
    tsupport_density_subset := by
      rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
      intro t ht
      dsimp only [f, mid, half] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    integral_density := f.integral_normed }

/-- One-dimensional Hölder cancellation bound for a rescaled `SmoothCutoff` difference:
if `0 ≤ a`, `0 < ε`, `0 < r`, `b * ε ≤ R`, `b * r ≤ R`, `0 < β`, `0 ≤ C_g`, and `g` is continuous
on `(0, R)` with `|g s - g₀| ≤ C_g s^β`, then
`|∫ s in (0, R), (c.density (s / ε) / ε - c.density (s / r) / r) * g s| ≤ 2 C_g R^β`. -/
theorem holder_cancellation {a b : ℝ} (c : SmoothCutoff a b) (ha : 0 ≤ a)
    {ε r R β C_g g₀ : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hbε : b * ε ≤ R) (hbr : b * r ≤ R)
    (hβ : 0 < β) (hCg : 0 ≤ C_g)
    (hg_cont : ContinuousOn g (Ioo 0 R))
    (hg_bd : ∀ s ∈ Ioo 0 R, |g s - g₀| ≤ C_g * s ^ β) :
    |∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * g s| ≤
      2 * C_g * R ^ β := by
  let K : Set ℝ := tsupport c.density
  have hK_cpt : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (c.tsupport_density_subset.trans Ioo_subset_Icc_self)
  have hkernel : ∀ q : ℝ, 0 < q → b * q ≤ R →
      (∀ s, s ∉ (fun t ↦ q * t) '' K → c.density (s / q) / q = 0) ∧
      ((fun t ↦ q * t) '' K ⊆ Ioo (0 : ℝ) R) ∧
      IntegrableOn (fun s ↦ c.density (s / q) / q) (Ioo (0 : ℝ) R) ∧
      (∫ s in Ioo (0 : ℝ) R, c.density (s / q) / q = 1) ∧
      IntegrableOn (fun s ↦ (c.density (s / q) / q) * g s) (Ioo (0 : ℝ) R) := by
    intro q hq hbq
    let Kq : Set ℝ := (fun t ↦ q * t) '' K
    have hKq_cpt : IsCompact Kq := hK_cpt.image (continuous_const.mul continuous_id)
    have hzero : ∀ s, s ∉ Kq → c.density (s / q) / q = 0 := fun s hs ↦ by
      have hnot : s / q ∉ K := fun h ↦ hs ⟨s / q, h, by field_simp [hq.ne']⟩
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_div]
    have hsub : Kq ⊆ Ioo (0 : ℝ) R := by
      rintro s ⟨t, ht, rfl⟩
      have ht_Ioo : t ∈ Ioo a b := c.tsupport_density_subset ht
      exact ⟨mul_pos hq (lt_of_le_of_lt ha ht_Ioo.1),
        ((mul_lt_mul_of_pos_left ht_Ioo.2 hq).trans_eq (mul_comm q b)).trans_le hbq⟩
    have hcont_k : Continuous (fun s : ℝ ↦ c.density (s / q) / q) :=
      (c.continuous_density.comp (continuous_id.div_const q)).div_const q
    have hint_k_all : Integrable (fun s : ℝ ↦ c.density (s / q) / q) := by
      refine (integrableOn_iff_integrable_of_support_subset (s := Kq) fun s hs ↦ ?_).1
        (hcont_k.continuousOn.integrableOn_compact hKq_cpt)
      by_contra hnot
      exact hs (hzero s hnot)
    have hint_k : IntegrableOn (fun s ↦ c.density (s / q) / q) (Ioo (0 : ℝ) R) :=
      hint_k_all.integrableOn
    have hint_eq1 : ∫ s in Ioo (0 : ℝ) R, c.density (s / q) / q = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦
        hzero s fun h ↦ hs (hsub h)]
      rw [integral_div, Measure.integral_comp_div c.density q, smul_eq_mul, abs_of_pos hq,
        c.integral_density, mul_one, div_self hq.ne']
    have hint_kg : IntegrableOn (fun s ↦ (c.density (s / q) / q) * g s) (Ioo (0 : ℝ) R) := by
      have hcont_K : ContinuousOn (fun s ↦ (c.density (s / q) / q) * g s) Kq :=
        hcont_k.continuousOn.mul (hg_cont.mono hsub)
      refine ((integrableOn_iff_integrable_of_support_subset (s := Kq) fun s hs ↦ ?_).1
        (hcont_K.integrableOn_compact hKq_cpt)).integrableOn
      by_contra hnot
      exact hs (by dsimp only; rw [hzero s hnot, zero_mul])
    exact ⟨hzero, hsub, hint_k, hint_eq1, hint_kg⟩
  obtain ⟨_, _, hint_ε, heq_ε, hint_εg⟩ := hkernel ε hε hbε
  obtain ⟨_, _, hint_r, heq_r, hint_rg⟩ := hkernel r hr hbr
  have hint_g : IntegrableOn (fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * g s)
      (Ioo (0 : ℝ) R) := by
    have hfn : (fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * g s) =
        fun s ↦ (c.density (s / ε) / ε) * g s - (c.density (s / r) / r) * g s := by
      ext s; ring
    rw [hfn]
    exact hint_εg.sub hint_rg
  have hint_g0 : IntegrableOn (fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * g₀)
      (Ioo (0 : ℝ) R) := (hint_ε.sub hint_r).mul_const g₀
  have hzero_g0 : ∫ s in Ioo (0 : ℝ) R,
      (c.density (s / ε) / ε - c.density (s / r) / r) * g₀ = 0 := by
    rw [integral_mul_const, integral_sub hint_ε hint_r, heq_ε, heq_r, sub_self, zero_mul]
  have hsub_eq : ∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * g s =
      ∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀) := by
    calc ∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * g s
        = (∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * g s) -
          ∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * g₀ := by
          rw [hzero_g0, sub_zero]
      _ = ∫ s in Ioo (0 : ℝ) R,
          ((c.density (s / ε) / ε - c.density (s / r) / r) * g s -
            (c.density (s / ε) / ε - c.density (s / r) / r) * g₀) :=
          (integral_sub hint_g hint_g0).symm
      _ = ∫ s in Ioo (0 : ℝ) R,
          (c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀) := by
          congr 1; ext s; ring
  have hint_maj : IntegrableOn (fun s ↦ (c.density (s / ε) / ε + c.density (s / r) / r) *
      (C_g * R ^ β)) (Ioo (0 : ℝ) R) := (hint_ε.add hint_r).mul_const _
  have hint_abs : IntegrableOn
      (fun s ↦ |(c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀)|)
      (Ioo (0 : ℝ) R) := by
    have hfn : (fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀)) =
        fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * g s -
          (c.density (s / ε) / ε - c.density (s / r) / r) * g₀ := by ext s; ring
    have hsub_int : IntegrableOn
        (fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀))
        (Ioo (0 : ℝ) R) := by rw [hfn]; exact hint_g.sub hint_g0
    change Integrable (fun s ↦ |(c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀)|)
      (volume.restrict (Ioo (0 : ℝ) R))
    simpa only [Real.norm_eq_abs] using hsub_int.norm
  have hpt : ∀ s ∈ Ioo (0 : ℝ) R,
      |(c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀)| ≤
        (c.density (s / ε) / ε + c.density (s / r) / r) * (C_g * R ^ β) := fun s hs ↦ by
    rw [abs_mul]
    have h1 : |c.density (s / ε) / ε - c.density (s / r) / r| ≤
        c.density (s / ε) / ε + c.density (s / r) / r := by
      have hnn1 : 0 ≤ c.density (s / ε) / ε := div_nonneg (c.nonneg_density _) hε.le
      have hnn2 : 0 ≤ c.density (s / r) / r := div_nonneg (c.nonneg_density _) hr.le
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2])
    have h2 : |g s - g₀| ≤ C_g * R ^ β :=
      (hg_bd s hs).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1.le hs.2.le hβ.le) hCg)
    exact mul_le_mul h1 h2 (abs_nonneg _)
      (add_nonneg (div_nonneg (c.nonneg_density _) hε.le)
        (div_nonneg (c.nonneg_density _) hr.le))
  rw [hsub_eq]
  calc |∫ s in Ioo (0 : ℝ) R, (c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀)|
      ≤ ∫ s in Ioo (0 : ℝ) R,
          |(c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (f := fun s ↦ (c.density (s / ε) / ε - c.density (s / r) / r) * (g s - g₀))
    _ ≤ ∫ s in Ioo (0 : ℝ) R,
          (c.density (s / ε) / ε + c.density (s / r) / r) * (C_g * R ^ β) :=
        setIntegral_mono_on hint_abs hint_maj measurableSet_Ioo hpt
    _ = 2 * C_g * R ^ β := by
        rw [integral_mul_const, integral_add hint_ε hint_r, heq_ε, heq_r]; ring

end SmoothCutoff

end

end SmoothCutoff

section DeterminantRegularity

public section

/-- The Jacobian determinant `y ↦ (fderiv 𝕜 f y).det` of a `C^n` map on an open subset of a
finite-dimensional normed space over a complete nontrivially normed field is `C^m` whenever
`m + 1 ≤ n`. -/
theorem contDiffOn_det_fderiv {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {m n : WithTop ℕ∞} {V : Set E} {f : E → E}
    (hV : IsOpen V) (hf : ContDiffOn 𝕜 n f V) (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (fun y ↦ ((fderiv 𝕜 f y : E →L[𝕜] E) : E →ₗ[𝕜] E).det) V := by
  let b := Module.finBasis 𝕜 E
  have hfd_cd : ContDiffOn 𝕜 m (fderiv 𝕜 f) V := hf.fderiv_of_isOpen hV hmn
  have hentry : ∀ i j : Fin (Module.finrank 𝕜 E),
      ContDiffOn 𝕜 m (fun y : E ↦
        LinearMap.toMatrix b b ((fderiv 𝕜 f y : E →L[𝕜] E) : E →ₗ[𝕜] E) i j) V := by
    intro i j
    let coordCLM : E →L[𝕜] 𝕜 :=
      ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
    have heq : (fun y : E ↦
        LinearMap.toMatrix b b ((fderiv 𝕜 f y : E →L[𝕜] E) : E →ₗ[𝕜] E) i j) =
        fun y : E ↦ coordCLM ((fderiv 𝕜 f y) (b j)) := by
      ext y
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [heq]
    have heval : ContDiffOn 𝕜 m (fun y : E ↦ (fderiv 𝕜 f y) (b j)) V :=
      (ContinuousLinearMap.apply 𝕜 E (b j)).contDiff.comp_contDiffOn hfd_cd
    exact coordCLM.contDiff.comp_contDiffOn heval
  have hdet_eq : (fun y : E ↦ ((fderiv 𝕜 f y : E →L[𝕜] E) : E →ₗ[𝕜] E).det) =
      fun y : E ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank 𝕜 E)),
        (Equiv.Perm.sign σ : 𝕜) *
          ∏ i : Fin (Module.finrank 𝕜 E),
            LinearMap.toMatrix b b ((fderiv 𝕜 f y : E →L[𝕜] E) : E →ₗ[𝕜] E) (σ i) i := by
    ext y
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul ?_
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin (Module.finrank 𝕜 E))) ?_ ?_
  · simpa using (contDiffOn_const (𝕜 := 𝕜) (c := (1 : 𝕜)))
  · intro a s ha ih
    simp_rw [Finset.prod_insert ha]
    exact (hentry (σ a) a).mul ih

end

end DeterminantRegularity

section BoundaryFlatteningChart

public section

/-- Local `C^k` boundary-flattening chart around a point `z₀ ∈ W` for a defining function
`ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ` of `Ω` on an open set `W`, sending `z₀` to `0` and
aligning coordinate `0` with `-‖∇ ρ z₀‖⁻¹ * ρ`. -/
structure BoundaryFlatteningChart {m : ℕ} (k : WithTop ℕ∞)
    (Ω W : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin (m + 1))) where
  /-- Forward boundary-flattening chart map sending `z₀` to `0`. -/
  Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Local inverse chart map on `V`. -/
  Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Open neighborhood of `0` in chart coordinates on which `Ψ` is `C^k`. -/
  V : Set (EuclideanSpace ℝ (Fin (m + 1)))
  /-- Spatial radius around `z₀` on which `Φ` is inverted by `Ψ`. -/
  domainRadius : ℝ
  /-- Ambient ball radius around `z₀` inside `W` containing `Ψ '' closedBall 0 chartRadius`. -/
  ambientRadius : ℝ
  /-- Inner chart-space radius containing `Φ '' closedBall z₀ domainRadius`. -/
  innerChartRadius : ℝ
  /-- Outer chart-space radius on which `Ψ` is controlled. -/
  chartRadius : ℝ
  domainRadius_pos : 0 < domainRadius
  ambientRadius_pos : 0 < ambientRadius
  innerChartRadius_pos : 0 < innerChartRadius
  innerChartRadius_lt_chartRadius : innerChartRadius < chartRadius
  isOpen_V : IsOpen V
  closedBall_chartRadius_subset_V :
    closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chartRadius ⊆ V
  ball_ambientRadius_subset : ball z₀ ambientRadius ⊆ W
  closedBall_domainRadius_subset : closedBall z₀ domainRadius ⊆ W
  mapsTo_Φ : MapsTo Φ (closedBall z₀ domainRadius) (ball 0 innerChartRadius)
  mapsTo_Ψ_ball : MapsTo Ψ (closedBall 0 chartRadius) (ball z₀ ambientRadius)
  mapsTo_Ψ : MapsTo Ψ V W
  contDiffOn_Φ : ContDiffOn ℝ k Φ W
  contDiffOn_Ψ : ContDiffOn ℝ k Ψ V
  Ψ_zero : Ψ 0 = z₀
  left_inv : ∀ x ∈ closedBall z₀ domainRadius, Ψ (Φ x) = x
  right_inv : ∀ y ∈ V, Φ (Ψ y) = y
  Φ_coord : ∀ x ∈ W, Φ x 0 = -(‖∇ ρ z₀‖⁻¹ * ρ x)
  mem_Ω_iff : ∀ y ∈ V, Ψ y ∈ Ω ↔ 0 < y 0

namespace BoundaryFlatteningChart

/-- `chartRadius` is positive. -/
theorem chartRadius_pos {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) : 0 < chart.chartRadius :=
  chart.innerChartRadius_pos.trans chart.innerChartRadius_lt_chartRadius

/-- `0` lies in the chart domain `V`. -/
theorem zero_mem_V {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ chart.V :=
  chart.closedBall_chartRadius_subset_V (mem_closedBall_self chart.chartRadius_pos.le)

/-- The forward chart map sends `z₀` to `0`. -/
theorem Φ_zero {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) : chart.Φ z₀ = 0 :=
  (congrArg chart.Φ chart.Ψ_zero.symm).trans (chart.right_inv 0 chart.zero_mem_V)

/-- `chart.Ψ` is injective on `chart.V`. -/
theorem injOn_Ψ {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) : InjOn chart.Ψ chart.V :=
  fun y₁ hy₁ y₂ hy₂ h ↦ by
    have h1 := congrArg chart.Φ h
    rwa [chart.right_inv y₁ hy₁, chart.right_inv y₂ hy₂] at h1

/-- `chart.Ψ` is continuous on `chart.V`. -/
theorem continuousOn_Ψ {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) : ContinuousOn chart.Ψ chart.V :=
  chart.contDiffOn_Ψ.continuousOn

/-- `chart.Ψ` is Fréchet differentiable at every point of `chart.V` when `1 ≤ k`. -/
theorem hasFDerivAt_Ψ {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) (hk : 1 ≤ k)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ chart.V) :
    HasFDerivAt chart.Ψ (fderiv ℝ chart.Ψ y) y :=
  (((chart.contDiffOn_Ψ.of_le hk).contDiffAt (chart.isOpen_V.mem_nhds hy)).differentiableAt
    one_ne_zero).hasFDerivAt

/-- First-coordinate flattening identity for the inverse chart map `chart.Ψ` on `chart.V`. -/
theorem Ψ_coord {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ chart.V) :
    -(‖∇ ρ z₀‖⁻¹ * ρ (chart.Ψ y)) = y 0 := by
  rw [← chart.Φ_coord (chart.Ψ y) (chart.mapsTo_Ψ hy), chart.right_inv y hy]

/-- Any point `y ∈ chart.V` with `y 0 = 0` maps under `chart.Ψ` to `frontier Ω` when `Ω` is
open. -/
theorem mem_frontier_of_zero {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) (hΩo : IsOpen Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ chart.V) (hy0 : y 0 = 0) :
    chart.Ψ y ∈ frontier Ω := by
  refine ⟨?_, ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    have hlim : Tendsto (fun τ : ℝ ↦ chart.Ψ (y + τ • e₀)) (𝓝[>] 0) (𝓝 (chart.Ψ y)) := by
      have hc0 : ContinuousAt chart.Ψ y :=
        chart.continuousOn_Ψ.continuousAt (chart.isOpen_V.mem_nhds hy)
      have hlin : Tendsto (fun τ : ℝ ↦ y + τ • e₀) (𝓝[>] 0) (𝓝 y) := by
        have hct : Continuous (fun τ : ℝ ↦ y + τ • e₀) := by fun_prop
        simpa using (hct.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hc0.tendsto.comp hlin
    refine mem_closure_of_tendsto hlim ?_
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), y + τ • e₀ ∈ chart.V := by
      have hct : Continuous (fun τ : ℝ ↦ y + τ • e₀) := by fun_prop
      exact (hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (chart.isOpen_V.mem_nhds (by simpa using hy))
    filter_upwards [hev, self_mem_nhdsWithin] with τ hτV hτ_pos
    have hcoord : 0 < (y + τ • e₀) 0 := by
      have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
      change 0 < y 0 + τ * e₀ 0
      rw [hy0, he₀0, zero_add, mul_one]
      exact hτ_pos
    exact (chart.mem_Ω_iff _ hτV).2 hcoord
  · rw [hΩo.interior_eq, chart.mem_Ω_iff y hy, hy0]
    exact lt_irrefl 0

/-- Existence of a positive Lipschitz constant for `chart.Ψ` on `closedBall 0 chart.chartRadius`
when `1 ≤ k`. -/
theorem exists_lipschitz_bound {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) (hk : 1 ≤ k) :
    ∃ kLip : ℝ, 0 < kLip ∧
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
          ‖chart.Ψ y - chart.Ψ z‖ ≤ kLip * ‖y - z‖ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hΨ_cd1 : ContDiffOn ℝ 1 chart.Ψ chart.V := chart.contDiffOn_Ψ.of_le hk
  have hfd_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ chart.Ψ y‖)
      (closedBall (0 : E) chart.chartRadius) :=
    ((hΨ_cd1.continuousOn_fderiv_of_isOpen chart.isOpen_V le_rfl).mono
      chart.closedBall_chartRadius_subset_V).norm
  obtain ⟨kLip0, hkLip0⟩ :=
    (isCompact_closedBall (0 : E) chart.chartRadius).exists_bound_of_continuousOn hfd_cont
  refine ⟨max kLip0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  have hudo : UniqueDiffOn ℝ (closedBall (0 : E) chart.chartRadius) :=
    uniqueDiffOn_convex (convex_closedBall 0 chart.chartRadius) (by
      rw [interior_closedBall 0 chart.chartRadius_pos.ne']
      exact ⟨0, mem_ball_self chart.chartRadius_pos⟩)
  have hdiff : DifferentiableOn ℝ chart.Ψ (closedBall (0 : E) chart.chartRadius) := fun y hy ↦
    (chart.hasFDerivAt_Ψ hk (chart.closedBall_chartRadius_subset_V hy)).differentiableAt
      |>.differentiableWithinAt
  have hbd : ∀ y ∈ closedBall (0 : E) chart.chartRadius,
      ‖fderivWithin ℝ chart.Ψ (closedBall (0 : E) chart.chartRadius) y‖ ≤ max kLip0 1 :=
    fun y hy ↦ by
      rw [(chart.hasFDerivAt_Ψ hk (chart.closedBall_chartRadius_subset_V hy))
        |>.hasFDerivWithinAt.fderivWithin (hudo y hy)]
      have h1 := hkLip0 y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
  intro y hy z hz
  exact (convex_closedBall (0 : E) chart.chartRadius).norm_image_sub_le_of_norm_fderivWithin_le
    hdiff hbd hz hy

/-- Continuity, uniform bound, and Lipschitz regularity of the Jacobian determinant
`y ↦ (fderiv ℝ chart.Ψ y).det` on `closedBall 0 chart.chartRadius` when `2 ≤ k`. -/
theorem exists_det_fderiv_bounds {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) (hk : 2 ≤ k) :
    ∃ kJac lJac : ℝ, 0 < kJac ∧ 0 < lJac ∧
      ContinuousOn (fun y ↦ (fderiv ℝ chart.Ψ y).det)
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        |(fderiv ℝ chart.Ψ y).det| ≤ kJac) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
          |(fderiv ℝ chart.Ψ y).det - (fderiv ℝ chart.Ψ z).det| ≤ lJac * ‖y - z‖) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hΨ_cd2 : ContDiffOn ℝ 2 chart.Ψ chart.V := chart.contDiffOn_Ψ.of_le hk
  have hdet_cd1 : ContDiffOn ℝ 1 (fun y : E ↦ (fderiv ℝ chart.Ψ y).det) chart.V :=
    contDiffOn_det_fderiv chart.isOpen_V hΨ_cd2 (by norm_num)
  obtain ⟨kJac0, hkJac0⟩ :=
    (isCompact_closedBall (0 : E) chart.chartRadius).exists_bound_of_continuousOn
      ((hdet_cd1.continuousOn.mono chart.closedBall_chartRadius_subset_V).abs)
  obtain ⟨lJac0, hlJac0⟩ :=
    (isCompact_closedBall (0 : E) chart.chartRadius).exists_bound_of_continuousOn
      ((hdet_cd1.continuousOn_fderiv_of_isOpen chart.isOpen_V le_rfl).mono
        chart.closedBall_chartRadius_subset_V).norm
  refine ⟨max kJac0 1, max lJac0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hdet_cd1.continuousOn.mono chart.closedBall_chartRadius_subset_V, ?_, ?_⟩
  · intro y hy
    have h1 := hkJac0 y hy
    rw [Real.norm_of_nonneg (abs_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · have hudo : UniqueDiffOn ℝ (closedBall (0 : E) chart.chartRadius) :=
      uniqueDiffOn_convex (convex_closedBall 0 chart.chartRadius) (by
        rw [interior_closedBall 0 chart.chartRadius_pos.ne']
        exact ⟨0, mem_ball_self chart.chartRadius_pos⟩)
    have hdiff : DifferentiableOn ℝ (fun y : E ↦ (fderiv ℝ chart.Ψ y).det)
        (closedBall (0 : E) chart.chartRadius) := fun y hy ↦
      ((hdet_cd1.contDiffAt (chart.isOpen_V.mem_nhds
        (chart.closedBall_chartRadius_subset_V hy))).differentiableAt
        one_ne_zero).differentiableWithinAt
    have hbd : ∀ y ∈ closedBall (0 : E) chart.chartRadius,
        ‖fderivWithin ℝ (fun y : E ↦ (fderiv ℝ chart.Ψ y).det)
          (closedBall (0 : E) chart.chartRadius) y‖ ≤ max lJac0 1 := fun y hy ↦ by
      have hfd := (hdet_cd1.contDiffAt (chart.isOpen_V.mem_nhds
        (chart.closedBall_chartRadius_subset_V hy))).differentiableAt one_ne_zero
      rw [hfd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hudo y hy)]
      have h1 := hlJac0 y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    intro y hy z hz
    simpa only [Real.norm_eq_abs] using
      (convex_closedBall (0 : E) chart.chartRadius).norm_image_sub_le_of_norm_fderivWithin_le
        hdiff hbd hz hy

/-- Continuity, uniform bound, and Lipschitz regularity of `y ↦ ∇ ρ (chart.Ψ y)` on
`closedBall 0 chart.chartRadius` when `1 ≤ k` and `ρ` is `C²` on `W`. -/
theorem exists_grad_comp_bounds {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀) (hk : 1 ≤ k)
    (hWo : IsOpen W) (hρ2 : ContDiffOn ℝ 2 ρ W) :
    ∃ mGradRho lGradRho : ℝ, 0 < mGradRho ∧ 0 < lGradRho ∧
      ContinuousOn (fun y ↦ ∇ ρ (chart.Ψ y))
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ‖∇ ρ (chart.Ψ y)‖ ≤ mGradRho) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
          ‖∇ ρ (chart.Ψ y) - ∇ ρ (chart.Ψ z)‖ ≤ lGradRho * ‖y - z‖) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hΨ_cd1 : ContDiffOn ℝ 1 chart.Ψ chart.V := chart.contDiffOn_Ψ.of_le hk
  have hgradρ_cd1 : ContDiffOn ℝ 1 (∇ ρ) W := by
    have hfd := hρ2.fderiv_of_isOpen hWo (m := 1) (by norm_num)
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hfd
  have hgradρΨ_cd1 : ContDiffOn ℝ 1 (fun y : E ↦ ∇ ρ (chart.Ψ y)) chart.V :=
    hgradρ_cd1.comp hΨ_cd1 chart.mapsTo_Ψ
  obtain ⟨mGrad0, hmGrad0⟩ :=
    (isCompact_closedBall (0 : E) chart.chartRadius).exists_bound_of_continuousOn
      ((hgradρΨ_cd1.continuousOn.mono chart.closedBall_chartRadius_subset_V).norm)
  obtain ⟨lGrad0, hlGrad0⟩ :=
    (isCompact_closedBall (0 : E) chart.chartRadius).exists_bound_of_continuousOn
      ((hgradρΨ_cd1.continuousOn_fderiv_of_isOpen chart.isOpen_V le_rfl).mono
        chart.closedBall_chartRadius_subset_V).norm
  refine ⟨max mGrad0 1, max lGrad0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    hgradρΨ_cd1.continuousOn.mono chart.closedBall_chartRadius_subset_V, ?_, ?_⟩
  · intro y hy
    have h1 := hmGrad0 y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · have hudo : UniqueDiffOn ℝ (closedBall (0 : E) chart.chartRadius) :=
      uniqueDiffOn_convex (convex_closedBall 0 chart.chartRadius) (by
        rw [interior_closedBall 0 chart.chartRadius_pos.ne']
        exact ⟨0, mem_ball_self chart.chartRadius_pos⟩)
    have hdiff : DifferentiableOn ℝ (fun y : E ↦ ∇ ρ (chart.Ψ y))
        (closedBall (0 : E) chart.chartRadius) := fun y hy ↦
      ((hgradρΨ_cd1.contDiffAt (chart.isOpen_V.mem_nhds
        (chart.closedBall_chartRadius_subset_V hy))).differentiableAt
        one_ne_zero).differentiableWithinAt
    have hbd : ∀ y ∈ closedBall (0 : E) chart.chartRadius,
        ‖fderivWithin ℝ (fun y : E ↦ ∇ ρ (chart.Ψ y))
          (closedBall (0 : E) chart.chartRadius) y‖ ≤ max lGrad0 1 := fun y hy ↦ by
      have hfd := (hgradρΨ_cd1.contDiffAt (chart.isOpen_V.mem_nhds
        (chart.closedBall_chartRadius_subset_V hy))).differentiableAt one_ne_zero
      rw [hfd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hudo y hy)]
      have h1 := hlGrad0 y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    intro y hy z hz
    exact (convex_closedBall (0 : E) chart.chartRadius).norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hbd hz hy

/-- Non-tangential cone property along normal fibers of a `BoundaryFlatteningChart` for a
uniformly convex `C³` defining function `ρ` with `0 < c_g ≤ ‖∇ ρ z‖ ≤ M_g` on `frontier Ω`. -/
theorem fiber_nontangential_cone {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (chart : BoundaryFlatteningChart k Ω W ρ z₀)
    {c c_g M_g kLip : ℝ}
    (hΩo : IsOpen Ω) (hWo : IsOpen W) (hρ3 : ContDiffOn ℝ 3 ρ W)
    (hc : 0 < c) (hcg_pos : 0 < c_g) (hMg_pos : 0 < M_g)
    (hhessρ : ∀ x ∈ W, ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ ρ) x v, v⟫_ℝ)
    (hcg_le : ∀ z ∈ frontier Ω, c_g ≤ ‖∇ ρ z‖)
    (hMg_le : ∀ z ∈ frontier Ω, ‖∇ ρ z‖ ≤ M_g)
    (hΨ_lip : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius,
        ‖chart.Ψ y - chart.Ψ z‖ ≤ kLip * ‖y - z‖)
    {y₀ y_s : EuclideanSpace ℝ (Fin (m + 1))}
    (hy₀ : y₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius)
    (hy_s : y_s ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) chart.chartRadius)
    (hy₀_0 : y₀ 0 = 0) (hy_s_0 : 0 < y_s 0)
    (hy_eq : ∀ j : Fin (m + 1), j ≠ 0 → y_s j = y₀ j) :
    let z := chart.Ψ y₀
    let x := chart.Ψ y_s
    let e₁ := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
    let x₁ := ⟪x - z, e₁⟫_ℝ
    let x' := (x - z) - x₁ • e₁
    z ∈ frontier Ω ∧ x ∈ Ω ∧
      (c_g / M_g) * y_s 0 ≤ x₁ ∧ x₁ ≤ kLip * y_s 0 ∧
      ‖x - z‖ ≤ kLip * y_s 0 ∧ ‖x'‖ ≤ (kLip * M_g / c_g) * x₁ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin (m + 1))
  set z : E := chart.Ψ y₀
  set x : E := chart.Ψ y_s
  have hy₀_V : y₀ ∈ chart.V := chart.closedBall_chartRadius_subset_V hy₀
  have hy_s_V : y_s ∈ chart.V := chart.closedBall_chartRadius_subset_V hy_s
  have hz_fr : z ∈ frontier Ω := chart.mem_frontier_of_zero hΩo hy₀_V hy₀_0
  have hxΩ : x ∈ Ω := (chart.mem_Ω_iff y_s hy_s_V).2 hy_s_0
  have hz₀_fr : z₀ ∈ frontier Ω := by
    rw [← chart.Ψ_zero]
    exact chart.mem_frontier_of_zero hΩo chart.zero_mem_V rfl
  have hg₀_lo : c_g ≤ ‖∇ ρ z₀‖ := hcg_le z₀ hz₀_fr
  have hg_pos : 0 < ‖∇ ρ z₀‖ := lt_of_lt_of_le hcg_pos hg₀_lo
  have hρz : ρ z = 0 := by
    have h1 := chart.Ψ_coord hy₀_V
    rw [hy₀_0, neg_eq_zero, mul_eq_zero] at h1
    exact h1.resolve_left (inv_ne_zero hg_pos.ne')
  have hρx : ρ x = -(‖∇ ρ z₀‖ * y_s 0) := by
    have h1 := chart.Ψ_coord hy_s_V
    have h2 : ‖∇ ρ z₀‖⁻¹ * ρ x = -y_s 0 := by linarith
    calc ρ x = ‖∇ ρ z₀‖ * (‖∇ ρ z₀‖⁻¹ * ρ x) := by field_simp [hg_pos.ne']
      _ = ‖∇ ρ z₀‖ * (-y_s 0) := by rw [h2]
      _ = -(‖∇ ρ z₀‖ * y_s 0) := by ring
  let e₀ : E := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0 from
      (EuclideanSpace.basisFun_apply (Fin (m + 1)) ℝ 0).symm]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 0
  have hnorm_y : ‖y_s - y₀‖ = y_s 0 := by
    have heq : y_s - y₀ = (y_s 0) • e₀ := by
      ext j
      by_cases hj : j = 0
      · subst hj
        have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
        change y_s 0 - y₀ 0 = y_s 0 * e₀ 0
        rw [hy₀_0, he₀0]; ring
      · have he₀j : e₀ j = 0 := by simp [e₀, EuclideanSpace.single, hj]
        change y_s j - y₀ j = y_s 0 * e₀ j
        rw [hy_eq j hj, he₀j]; ring
    rw [heq, norm_smul, Real.norm_of_nonneg hy_s_0.le, he₀_norm, mul_one]
  have hxz_le : ‖x - z‖ ≤ kLip * y_s 0 := by
    have h1 := hΨ_lip y_s hy_s y₀ hy₀
    rwa [hnorm_y] at h1
  have hkLip_nn : 0 ≤ kLip := by
    by_contra hneg
    push Not at hneg
    have hlt : kLip * y_s 0 < 0 := mul_neg_of_neg_of_pos hneg hy_s_0
    linarith [norm_nonneg (x - z), hxz_le]
  have hseg_W : ∀ τ ∈ Icc (0 : ℝ) 1, z + τ • (x - z) ∈ W := fun τ hτ ↦ by
    have hconv := (convex_ball z₀ chart.ambientRadius) (chart.mapsTo_Ψ_ball hy₀)
      (chart.mapsTo_Ψ_ball hy_s) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    have hid : (1 - τ) • z + τ • x = z + τ • (x - z) := by module
    rw [hid] at hconv
    exact chart.ball_ambientRadius_subset hconv
  obtain ⟨⟨ξ, hξ, hEq⟩, -⟩ :=
    TauCeti.PDE.MongeAmpere.taylor_segment_of_contDiffOn_three hWo hρ3 hseg_W
  have hhess_nn : 0 ≤ ⟪fderiv ℝ (∇ ρ) (z + ξ • (x - z)) (x - z), x - z⟫_ℝ :=
    le_trans (by positivity) (hhessρ _ (hseg_W ξ (Ioo_subset_Icc_self hξ)) (x - z))
  have hinner_ge : ‖∇ ρ z₀‖ * y_s 0 ≤ -⟪∇ ρ z, x - z⟫_ℝ := by
    rw [hρx, hρz] at hEq
    linarith
  have hgz_lo : c_g ≤ ‖∇ ρ z‖ := hcg_le z hz_fr
  have hgz_hi : ‖∇ ρ z‖ ≤ M_g := hMg_le z hz_fr
  have hgz_pos : 0 < ‖∇ ρ z‖ := lt_of_lt_of_le hcg_pos hgz_lo
  set e₁ : E := -(‖∇ ρ z‖⁻¹ • ∇ ρ z)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgz_pos.ne']
  set x₁ : ℝ := ⟪x - z, e₁⟫_ℝ
  have hx₁_eq : x₁ = ‖∇ ρ z‖⁻¹ * (-⟪∇ ρ z, x - z⟫_ℝ) := by
    dsimp only [x₁, e₁]
    rw [inner_neg_right, real_inner_smul_right, real_inner_comm (∇ ρ z) (x - z)]; ring
  have hx₁_lo : (c_g / M_g) * y_s 0 ≤ x₁ := by
    rw [hx₁_eq]
    calc (c_g / M_g) * y_s 0 = M_g⁻¹ * (c_g * y_s 0) := by ring
      _ ≤ ‖∇ ρ z‖⁻¹ * (‖∇ ρ z₀‖ * y_s 0) :=
          mul_le_mul ((inv_le_inv₀ hMg_pos hgz_pos).2 hgz_hi)
            (mul_le_mul_of_nonneg_right hg₀_lo hy_s_0.le) (by positivity) (by positivity)
      _ ≤ ‖∇ ρ z‖⁻¹ * (-⟪∇ ρ z, x - z⟫_ℝ) :=
          mul_le_mul_of_nonneg_left hinner_ge (by positivity)
  have hx₁_le : x₁ ≤ kLip * y_s 0 := by
    calc x₁ ≤ |x₁| := le_abs_self x₁
      _ ≤ ‖x - z‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
      _ = ‖x - z‖ := by rw [he₁_norm, mul_one]
      _ ≤ kLip * y_s 0 := hxz_le
  set x' : E := (x - z) - x₁ • e₁
  have hx'_le_xz : ‖x'‖ ≤ ‖x - z‖ := by
    have ho : ⟪x', e₁⟫_ℝ = 0 := by
      dsimp only [x', x₁]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hid : x - z = x₁ • e₁ + x' := by dsimp only [x']; abel
    have hpyth : ‖x - z‖ ^ 2 = x₁ ^ 2 + ‖x'‖ ^ 2 := by
      conv_lhs => rw [hid]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs,
        real_inner_smul_left, real_inner_comm x' e₁, ho, mul_zero, mul_zero, add_zero]
    have hsq : ‖x'‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by linarith only [hpyth, sq_nonneg x₁]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hx'_cone : ‖x'‖ ≤ (kLip * M_g / c_g) * x₁ := by
    calc ‖x'‖ ≤ ‖x - z‖ := hx'_le_xz
      _ ≤ kLip * y_s 0 := hxz_le
      _ = (kLip * M_g / c_g) * ((c_g / M_g) * y_s 0) := by field_simp [hcg_pos.ne', hMg_pos.ne']
      _ ≤ (kLip * M_g / c_g) * x₁ := mul_le_mul_of_nonneg_left hx₁_lo (by positivity)
  exact ⟨hz_fr, hxΩ, hx₁_lo, hx₁_le, hxz_le, hx'_cone⟩

end BoundaryFlatteningChart

/-- Construct a local `C^k` boundary-flattening chart around any boundary zero point
`z₀ ∈ W` of a `C^k` defining function `ρ` (`1 ≤ k`, `k ≠ ∞`) with nonvanishing gradient
`∇ ρ z₀ ≠ 0`. -/
theorem exists_boundaryFlatteningChart {m : ℕ} {k : WithTop ℕ∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hk1 : (1 : WithTop ℕ∞) ≤ k) (hk_ne : k ≠ (∞ : WithTop ℕ∞))
    (hWo : IsOpen W) (hρk : ContDiffOn ℝ k ρ W)
    (hsign : ∀ x ∈ W, x ∈ Ω ↔ ρ x < 0)
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hz₀W : z₀ ∈ W) (hρz₀ : ρ z₀ = 0) (hg₀_ne : ∇ ρ z₀ ≠ 0) :
    Nonempty (BoundaryFlatteningChart k Ω W ρ z₀) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let g : E := ∇ ρ z₀
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg₀_ne
  let e₀ : E := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  have hu_norm : ‖-(‖g‖⁻¹ • g)‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg_pos.ne']
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0 from
      (EuclideanSpace.basisFun_apply (Fin (m + 1)) ℝ 0).symm]
    exact (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).orthonormal.1 0
  obtain ⟨R, hR⟩ := TauCeti.PDE.MongeAmpere.exists_linearIsometryEquiv_map_unit hu_norm he₀_norm
  have hR_coord : ∀ v : E, R v 0 = -(‖g‖⁻¹ * ⟪g, v⟫_ℝ) := fun v ↦ by
    have hsymm : R.symm e₀ = -(‖g‖⁻¹ • g) :=
      R.injective (by rw [R.apply_symm_apply, hR])
    have h1 : ⟪R v, e₀⟫_ℝ = ⟪v, R.symm e₀⟫_ℝ := by
      simpa [R.apply_symm_apply] using R.inner_map_map v (R.symm e₀)
    have h2 : R v 0 = ⟪R v, e₀⟫_ℝ := by
      rw [real_inner_comm,
        show e₀ = EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0 from
          (EuclideanSpace.basisFun_apply (Fin (m + 1)) ℝ 0).symm,
        ← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
    rw [h2, h1, hsymm, inner_neg_right, real_inner_smul_right, real_inner_comm]
  let Φ : E → E := fun x ↦ R (x - z₀) + (-(‖g‖⁻¹ * ρ x) - (R (x - z₀)) 0) • e₀
  have hΦz₀ : Φ z₀ = 0 := by simp [Φ, hρz₀]
  have hΦ_coord_all : ∀ x : E, Φ x 0 = -(‖g‖⁻¹ * ρ x) := fun x ↦ by
    have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
    change (R (x - z₀)) 0 + (-(‖g‖⁻¹ * ρ x) - (R (x - z₀)) 0) * e₀ 0 = -(‖g‖⁻¹ * ρ x)
    rw [he₀0]; ring
  let p₀ : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))).comp
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap
  have hΦ_cdk : ContDiffOn ℝ k Φ W := by
    have hlin : ContDiff ℝ ⊤ (fun x : E ↦ R (x - z₀)) :=
      R.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
    have hsc : ContDiffOn ℝ k (fun x ↦ -(‖g‖⁻¹ * ρ x) - p₀ (R (x - z₀))) W :=
      ((contDiffOn_const.mul hρk).neg).sub ((p₀.contDiff.comp hlin).of_le le_top).contDiffOn
    exact (hlin.of_le le_top).contDiffOn.add (hsc.smul contDiffOn_const)
  have hΦ_at : ContDiffAt ℝ k Φ z₀ := hΦ_cdk.contDiffAt (hWo.mem_nhds hz₀W)
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : WithTop ℕ∞) < 1) hk1).ne'
  have hΦ_fderiv : HasFDerivAt Φ R.toContinuousLinearEquiv.toContinuousLinearMap z₀ := by
    have h1 : HasFDerivAt (fun x : E ↦ R (x - z₀)) R.toContinuousLinearMap z₀ :=
      (R.toContinuousLinearMap.hasFDerivAt.comp z₀
        ((hasFDerivAt_id z₀).sub_const z₀)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have h2 : HasFDerivAt (fun x : E ↦ -(‖g‖⁻¹ * ρ x))
        (-(‖g‖⁻¹ • (InnerProductSpace.toDual ℝ E g))) z₀ := by
      have hρd := ((hρk.of_le hk1).contDiffAt (hWo.mem_nhds hz₀W)).differentiableAt one_ne_zero
      exact ((hasGradientAt_iff_hasFDerivAt.mp hρd.hasGradientAt).const_mul ‖g‖⁻¹).neg
    have hdiff0 : -(‖g‖⁻¹ • (InnerProductSpace.toDual ℝ E g)) -
        p₀.comp R.toContinuousLinearMap = 0 := by
      ext v
      simp only [_root_.sub_apply, _root_.neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        zero_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      change -(‖g‖⁻¹ * ⟪g, v⟫_ℝ) - R v 0 = 0
      rw [hR_coord v, sub_self]
    refine (h1.add ((h2.sub (p₀.hasFDerivAt.comp z₀ h1)).smul_const e₀)).congr_fderiv ?_
    ext v; simp [hdiff0]
  let e := hΦ_at.toOpenPartialHomeomorph Φ hΦ_fderiv hk0
  have he_coe : (e : E → E) = Φ := hΦ_at.toOpenPartialHomeomorph_coe hΦ_fderiv hk0
  have hz₀_src : z₀ ∈ e.source := hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fderiv hk0
  have h0_tgt : (0 : E) ∈ e.target := by
    rw [← hΦz₀]; exact hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv hk0
  have hΨ0 : e.symm 0 = z₀ := by
    rw [← hΦz₀, ← he_coe]; exact e.left_inv hz₀_src
  have hΨ_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ k e.symm y := by
    have h := (hΦ_at.to_localInverse hΦ_fderiv hk0).eventually hk_ne
    rw [hΦz₀] at h
    exact h
  obtain ⟨r_W, hrW_pos, hBrW⟩ := Metric.isOpen_iff.mp hWo z₀ hz₀W
  have hΨ_cont0 : ContinuousAt e.symm 0 :=
    ((hΦ_at.to_localInverse hΦ_fderiv hk0).continuousAt).comp_of_eq continuousAt_id hΦz₀.symm
  have hpre_W : e.symm ⁻¹' ball z₀ r_W ∈ 𝓝 (0 : E) := by
    refine hΨ_cont0.preimage_mem_nhds ?_
    rw [hΨ0]; exact ball_mem_nhds z₀ hrW_pos
  obtain ⟨V₀, hV₀_sub, hV₀_open, h0_V₀⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (e.open_target.mem_nhds h0_tgt) hΨ_ev) hpre_W)
  have hΨ_cdk : ContDiffOn ℝ k e.symm V₀ := fun y hy ↦ (hV₀_sub hy).1.2.contDiffWithinAt
  have hV₀_tgt : V₀ ⊆ e.target := hV₀_sub.trans (inter_subset_left.trans inter_subset_left)
  have hV₀_rW : ∀ y ∈ V₀, e.symm y ∈ ball z₀ r_W := fun y hy ↦ (hV₀_sub hy).2
  obtain ⟨δ_raw, hδraw_pos, hBδraw⟩ := Metric.mem_nhds_iff.mp (hV₀_open.mem_nhds h0_V₀)
  set innerR : ℝ := δ_raw / 4
  set outerR : ℝ := δ_raw / 2
  have hinnerR_pos : 0 < innerR := by positivity
  have hinner_lt_outer : innerR < outerR := by dsimp only [innerR, outerR]; linarith
  have hcl_outer_V₀ : closedBall (0 : E) outerR ⊆ V₀ :=
    (closedBall_subset_ball (by dsimp only [outerR]; linarith)).trans hBδraw
  have hΦ_cont_z₀ : ContinuousAt Φ z₀ := hΦ_at.continuousAt
  have hpre_δ : Φ ⁻¹' ball (0 : E) innerR ∈ 𝓝 z₀ := by
    refine hΦ_cont_z₀.preimage_mem_nhds ?_
    rw [hΦz₀]; exact ball_mem_nhds 0 hinnerR_pos
  obtain ⟨ρ_raw, hρraw_pos, hBρraw⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hWo.inter e.open_source).mem_nhds ⟨hz₀W, hz₀_src⟩) hpre_δ)
  set domR : ℝ := ρ_raw / 2
  have hdomR_pos : 0 < domR := by positivity
  have hcl_dom_sub : closedBall z₀ domR ⊆ (W ∩ e.source) ∩ Φ ⁻¹' ball 0 innerR :=
    (closedBall_subset_ball (by dsimp only [domR]; linarith)).trans hBρraw
  have hΨ_right : ∀ y ∈ V₀, Φ (e.symm y) = y := fun y hy ↦ by
    rw [← he_coe]; exact e.right_inv (hV₀_tgt hy)
  have hmem_Ω_iff : ∀ y ∈ V₀, e.symm y ∈ Ω ↔ 0 < y 0 := fun y hy ↦ by
    have hW_mem : e.symm y ∈ W := hBrW (hV₀_rW y hy)
    have hcoord : -(‖g‖⁻¹ * ρ (e.symm y)) = y 0 := by
      rw [← hΦ_coord_all (e.symm y), hΨ_right y hy]
    rw [hsign (e.symm y) hW_mem, ← hcoord, neg_pos]
    exact ⟨fun h ↦ mul_neg_of_pos_of_neg (inv_pos.2 hg_pos) h,
      fun h ↦ neg_of_mul_neg_right h (inv_pos.2 hg_pos).le⟩
  refine ⟨⟨Φ, e.symm, V₀, domR, r_W, innerR, outerR,
    hdomR_pos, hrW_pos, hinnerR_pos, hinner_lt_outer,
    hV₀_open, hcl_outer_V₀, hBrW,
    fun x hx ↦ (hcl_dom_sub hx).1.1,
    fun x hx ↦ (hcl_dom_sub hx).2,
    fun y hy ↦ hV₀_rW y (hcl_outer_V₀ hy),
    fun y hy ↦ hBrW (hV₀_rW y hy),
    hΦ_cdk, hΨ_cdk, hΨ0,
    fun x hx ↦ by rw [← he_coe]; exact e.left_inv (hcl_dom_sub hx).1.2,
    hΨ_right,
    fun x _ ↦ hΦ_coord_all x,
    hmem_Ω_iff⟩⟩

end

end BoundaryFlatteningChart

end PaperLib.Analysis.PDE.MongeAmpere
