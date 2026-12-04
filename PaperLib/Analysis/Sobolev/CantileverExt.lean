module

public import PaperLib.Analysis.Sobolev.IntervalWeakDeriv
public import PaperLib.Analysis.Sobolev.OneEndpointWirtinger

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Clamped Second-Order Sobolev Subspaces and Cantilever Fourth-Order Operators on `(a, b)`

This module develops the one-dimensional Euler--Bernoulli cantilever Sobolev spaces and operators
on bounded open intervals `(a, b)` (`a < b`):

1. **Left-clamped subspace `H^2_cl(a, b)` and Volterra Banach isomorphism**:
   closedness and completeness of
   `Sobolev.clampedH2Submodule hab = {u ∈ H^2(a, b) : u(a) = u'(a) = 0}`,
   iterated one-endpoint Wirtinger coercivity (`Sobolev.norm_sq_le_clampedH2`), and the continuous
   linear isomorphism `Sobolev.clampedH2EquivLp hab : clampedH2Submodule hab ≃L[ℝ] L^2(a, b)`
   inverted by the double Volterra integral operator (`Sobolev.norm_clampedH2EquivLp_symm_le`).
2. **Cantilever fourth-order domain `H^4_cant(a, b)`, integration by parts, and core density**:
   closedness and completeness of
   `Sobolev.cantileverH4Submodule hab = {u ∈ H^4(a, b) : u(a) = u'(a) = u''(b) = u'''(b) = 0}`,
   injective embedding `Sobolev.cantileverToClampedH2L hab`, fourth-order integration by parts
   `⟨D⁴ u, v⟩_{L²} = ⟨D² u, D² v⟩_{L²}` (`Sobolev.inner_fourthDerivLp_eq`), symmetry and
   nonnegativity (`Sobolev.inner_fourthDerivLp_symm`, `Sobolev.inner_fourthDerivLp_self`), density
   of `H^4_cant(a, b)` in `H^2_cl(a, b)` (`Sobolev.denseRange_cantileverToClampedH2L`), and the
   uniform-load quartic cantilever deflection witness (`Sobolev.exists_cantilever_quartic`).

## Main declarations

* `Sobolev.clampedH2Submodule`, `Sobolev.mem_clampedH2Submodule_iff`,
  `Sobolev.isClosed_clampedH2Submodule`, `Sobolev.norm_sq_le_clampedH2`,
  `Sobolev.clampedSecondDerivL`, `Sobolev.clampedLpToH2L`, `Sobolev.clampedH2EquivLp`,
  `Sobolev.norm_clampedH2EquivLp_symm_le`.
* `Sobolev.cantileverH4Submodule`, `Sobolev.mem_cantileverH4Submodule_iff`,
  `Sobolev.isClosed_cantileverH4Submodule`, `Sobolev.cantileverToClampedH2L`,
  `Sobolev.cantileverToClampedH2L_injective`, `Sobolev.inner_fourthDerivLp_eq`,
  `Sobolev.integral_fourthDerivLp_mul_eq`, `Sobolev.inner_fourthDerivLp_symm`,
  `Sobolev.inner_fourthDerivLp_self`, `Sobolev.denseRange_cantileverToClampedH2L`,
  `Sobolev.exists_cantilever_quartic`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

namespace Sobolev

open TauCeti

local instance instIsFiniteMeasureRestrictIooCantilever (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-! ### Section 1: Clamped second-order subspace `H^2_cl(a, b)` and Volterra isomorphism -/

section ClampedH2

variable {a b : ℝ}

/-- Left-clamped Sobolev subspace `H^2_cl(a, b) = {u ∈ H^2(a, b) : u(a) = u'(a) = 0}`. -/
def clampedH2Submodule (hab : a < b) : Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :=
  (traceLeft0L hab).ker ⊓ (traceLeft1L hab).ker

/-- Membership characterization for `clampedH2Submodule hab`: `u ∈ H^2_cl(a, b)` iff both left
endpoint traces `traceLeft0L hab u` and `traceLeft1L hab u` vanish. -/
theorem mem_clampedH2Submodule_iff {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} :
    u ∈ clampedH2Submodule hab ↔ traceLeft0L hab u = 0 ∧ traceLeft1L hab u = 0 := by
  change u ∈ (traceLeft0L hab).ker ⊓ (traceLeft1L hab).ker ↔ _
  simp [Submodule.mem_inf, LinearMap.mem_ker]

/-- Left endpoint value trace vanishes for every element of `clampedH2Submodule hab`. -/
theorem clampedH2Submodule.traceLeft0_eq_zero {hab : a < b} (u : clampedH2Submodule hab) :
    traceLeft0L hab u.1 = 0 := by
  exact (Submodule.mem_inf.mp u.2).1

/-- Left endpoint first-derivative trace vanishes for every element of `clampedH2Submodule hab`. -/
theorem clampedH2Submodule.traceLeft1_eq_zero {hab : a < b} (u : clampedH2Submodule hab) :
    traceLeft1L hab u.1 = 0 := by
  exact (Submodule.mem_inf.mp u.2).2

/-- `H^2_cl(a, b)` is a closed linear subspace of `H^2(a, b)`, hence a complete Banach space. -/
theorem isClosed_clampedH2Submodule (hab : a < b) :
    IsClosed (clampedH2Submodule hab : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)) := by
  exact IsClosed.inter (traceLeft0L hab).isClosed_ker (traceLeft1L hab).isClosed_ker

/-- `CompleteSpace` instance on `clampedH2Submodule hab` induced by closedness in `H^2(a, b)`. -/
instance instCompleteSpace_clampedH2Submodule (hab : a < b) :
    CompleteSpace (clampedH2Submodule hab) :=
  (isClosed_clampedH2Submodule hab).completeSpace_coe

/-- First-order Wirtinger inequality on `H^2_cl(a, b)`:
`‖u'‖_{L²(a, b)}² ≤ (4 (b - a)² / π²) ‖D²_{L²} u‖_{L²(a, b)}²`. -/
theorem norm_gradient_sq_le_clampedH2 (hab : a < b) (u : clampedH2Submodule hab) :
    ‖W1p.gradient (Wkp.lowerOrder 1 u.1)‖ ^ 2 ≤
      4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖secondDerivLp a b 2 u.1‖ ^ 2 := by
  have ha1 : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 u.1)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← Wkp.derivIntervalRepresentativeL_def, ← traceLeft1L_apply]
    exact clampedH2Submodule.traceLeft1_eq_zero u
  have hw := norm_value_sq_le_wirtinger_of_left_eq_zero hab (Wkp.derivW1pL a b 2 u.1) ha1
  rwa [Wkp.value_derivW1pL, ← secondDerivLp_eq_gradient] at hw

/-- Zero-order iterated Wirtinger inequality on `H^2_cl(a, b)`:
`‖u‖_{L²(a, b)}² ≤ (16 (b - a)⁴ / π⁴) ‖D²_{L²} u‖_{L²(a, b)}²`. -/
theorem norm_value_sq_le_clampedH2 (hab : a < b) (u : clampedH2Submodule hab) :
    ‖Wkp.value 2 u.1‖ ^ 2 ≤ 16 * (b - a) ^ 4 / Real.pi ^ 4 * ‖secondDerivLp a b 2 u.1‖ ^ 2 := by
  have ha0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u.1)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← traceLeft0L_apply]; exact clampedH2Submodule.traceLeft0_eq_zero u
  have hw0 := norm_value_sq_le_wirtinger_of_left_eq_zero hab (Wkp.lowerOrder 1 u.1) ha0
  rw [Wkp.value_lowerOrder_one] at hw0
  have hw1 := norm_gradient_sq_le_clampedH2 hab u
  have hc : 0 ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 := by positivity
  calc ‖Wkp.value 2 u.1‖ ^ 2
      ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖W1p.gradient (Wkp.lowerOrder 1 u.1)‖ ^ 2 := hw0
    _ ≤ 4 * (b - a) ^ 2 / Real.pi ^ 2 *
          (4 * (b - a) ^ 2 / Real.pi ^ 2 * ‖secondDerivLp a b 2 u.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw1 hc
    _ = 16 * (b - a) ^ 4 / Real.pi ^ 4 * ‖secondDerivLp a b 2 u.1‖ ^ 2 := by ring

/-- **Iterated Wirtinger coercivity on `H^2_cl(a, b)`:**
`‖u‖_{H²(a, b)}² ≤ (1 + 4 (b - a)² / π² + 16 (b - a)⁴ / π⁴) ‖D²_{L²} u‖_{L²(a, b)}²`. -/
theorem norm_sq_le_clampedH2 (hab : a < b) (u : clampedH2Submodule hab) :
    ‖u.1‖ ^ 2 ≤
      (1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4) *
        ‖secondDerivLp a b 2 u.1‖ ^ 2 := by
  have hpyth := norm_sq_h2_eq_pythagorean a b u.1
  have h1 := norm_gradient_sq_le_clampedH2 hab u
  have h0 := norm_value_sq_le_clampedH2 hab u
  linarith

/-- Restricted scalar second-derivative operator `D^2_cl : H^2_cl(a, b) →L[ℝ] L^2(a, b)`. -/
def clampedSecondDerivL (hab : a < b) :
    clampedH2Submodule hab →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (secondDerivLpL a b 2).comp (clampedH2Submodule hab).subtypeL

/-- Evaluation formula for `clampedSecondDerivL`. -/
theorem clampedSecondDerivL_apply (hab : a < b) (u : clampedH2Submodule hab) :
    clampedSecondDerivL hab u = secondDerivLp a b 2 u.1 := by
  change secondDerivLpL a b 2 u.1 = _
  rw [secondDerivLpL_apply]

/-- Scalar second derivative `D^2_cl u ∈ L^2(a, b)` for `u ∈ H^2_cl(a, b)`. -/
def clampedSecondDeriv (hab : a < b) (u : clampedH2Submodule hab) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  clampedSecondDerivL hab u

/-- Definitional simplification for `clampedSecondDeriv`. -/
@[simp]
theorem clampedSecondDeriv_def (hab : a < b) (u : clampedH2Submodule hab) :
    clampedSecondDeriv hab u = secondDerivLp a b 2 u.1 := by
  exact clampedSecondDerivL_apply hab u

private lemma exists_doubleVolterraLift (hab : a < b) (g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∃ u : clampedH2Submodule hab, clampedSecondDerivL hab u = g := by
  have hprim : ∀ f : ℝ → ℝ, IntegrableOn f (Ioo a b) volume →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ∫ s in a..t, f s) f 1 ∧
      ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) ∧
      MemLp (fun t ↦ ∫ s in a..t, f s) 2 (volume.restrict (Ioo a b)) ∧
      IntegrableOn (fun t ↦ ∫ s in a..t, f s) (Ioo a b) volume := fun f hf ↦ by
    have hc : ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf
        (left_mem_Icc.2 hab.le)
    have hm : MemLp (fun t ↦ ∫ s in a..t, f s) 2 (volume.restrict (Ioo a b)) :=
      hc.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    exact ⟨hasWeakLineDerivOn_intervalIntegral_left hf, hc, hm, hm.integrable one_le_two⟩
  obtain ⟨hG₁_weak, hG₁_cont, hG₁_memLp, hG₁_int⟩ :=
    hprim (g : ℝ → ℝ) ((Lp.memLp g).integrable one_le_two)
  obtain ⟨hG₀_weak, hG₀_cont, hG₀_memLp, _⟩ := hprim _ hG₁_int
  obtain ⟨u, hu0, hu1, hu2⟩ :=
    Wkp.exists_two_of_hasWeakLineDerivOn hG₀_memLp hG₁_memLp (Lp.memLp g) hG₀_weak hG₁_weak
  have hrep0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) =
      ⟨fun t : Icc a b ↦ ∫ s in a..t.1, ∫ r in a..s, (g : ℝ → ℝ) r, hG₀_cont.domRestrict⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff hab (Wkp.lowerOrder 1 u) _).2 ?_
    rw [Wkp.value_lowerOrder_one]
    filter_upwards [hu0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
  have hrep1 : Wkp.derivIntervalRepresentativeL hab u =
      ⟨fun t : Icc a b ↦ ∫ s in a..t.1, (g : ℝ → ℝ) s, hG₁_cont.domRestrict⟩ := by
    rw [Wkp.derivIntervalRepresentativeL_def]
    refine (W1p.intervalRepresentativeL_eq_iff hab (Wkp.derivW1pL a b 2 u) _).2 ?_
    rw [Wkp.value_derivW1pL]
    filter_upwards [hu1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact ht
  have hmem : u ∈ clampedH2Submodule hab := by
    refine mem_clampedH2Submodule_iff.mpr ⟨?_, ?_⟩
    · rw [traceLeft0L_apply, hrep0]; exact intervalIntegral.integral_same
    · rw [traceLeft1L_apply, hrep1]; exact intervalIntegral.integral_same
  refine ⟨⟨u, hmem⟩, Lp.ext ?_⟩
  rw [clampedSecondDerivL_apply]
  filter_upwards [secondDerivLp_ae a b 2 u, hu2] with x hx1 hx2; rw [hx1, hx2]

private lemma bijective_clampedSecondDerivL (hab : a < b) :
    Function.Bijective (clampedSecondDerivL hab).toLinearMap :=
  ⟨fun u v huv ↦ by
    have hsub : clampedSecondDerivL hab (u - v) = 0 := by
      change (clampedSecondDerivL hab).toLinearMap (u - v) = 0
      rw [map_sub]; exact sub_eq_zero.mpr huv
    rw [clampedSecondDerivL_apply] at hsub
    have hnorm := norm_sq_le_clampedH2 hab (u - v)
    rw [hsub, norm_zero, sq] at hnorm
    have hu0 : ‖(u - v).1‖ = 0 := by nlinarith [norm_nonneg (u - v).1]
    exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hu0)), exists_doubleVolterraLift hab⟩

/-- Continuous linear double-Volterra inverse `L^2(a, b) →L[ℝ] H^2_cl(a, b)`. -/
def clampedLpToH2L (hab : a < b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] clampedH2Submodule hab :=
  let linEquiv := LinearEquiv.ofBijective (clampedSecondDerivL hab).toLinearMap
    (bijective_clampedSecondDerivL hab)
  let C : ℝ := 1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  linEquiv.symm.toLinearMap.mkContinuous (Real.sqrt C) fun g ↦ by
    have hsq := norm_sq_le_clampedH2 hab (linEquiv.symm g)
    have happ : secondDerivLp a b 2 (linEquiv.symm g).1 = g := by
      rw [← clampedSecondDerivL_apply hab]
      exact linEquiv.apply_symm_apply g
    have hCsq : C * ‖g‖ ^ 2 = (Real.sqrt C * ‖g‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
    rw [happ, hCsq] at hsq
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Submodule.norm_coe, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg g))] at hsqrt

/-- **Volterra second-derivative Banach isomorphism `H^2_cl(a, b) ≃L[ℝ] L^2(a, b)`:**
restricting `D^2_{L^2}` to `H^2_cl(a, b)` defines a continuous linear isomorphism onto `L^2(a, b)`
inverted by the double Volterra integral operator. -/
def clampedH2EquivLp (hab : a < b) :
    clampedH2Submodule hab ≃L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) where
  toLinearEquiv := LinearEquiv.ofBijective (clampedSecondDerivL hab).toLinearMap
    (bijective_clampedSecondDerivL hab)
  continuous_toFun := (clampedSecondDerivL hab).continuous
  continuous_invFun := (clampedLpToH2L hab).continuous

/-- Evaluation of `clampedH2EquivLp` equals `secondDerivLp a b 2 u.1`. -/
theorem clampedH2EquivLp_apply (hab : a < b) (u : clampedH2Submodule hab) :
    clampedH2EquivLp hab u = secondDerivLp a b 2 u.1 := by
  change clampedSecondDerivL hab u = _
  exact clampedSecondDerivL_apply hab u

/-- Explicit Volterra integral formula for the continuous first-derivative representative of
`(clampedH2EquivLp hab).symm g` on `[a, b]`. -/
theorem derivIntervalRepresentativeL_clampedH2EquivLp_symm (hab : a < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) (x : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab ((clampedH2EquivLp hab).symm g).1 x =
      ∫ s in a..x.1, (g : ℝ → ℝ) s := by
  let u : clampedH2Submodule hab := (clampedH2EquivLp hab).symm g
  have hu_sec : secondDerivLp a b 2 u.1 = g :=
    (clampedH2EquivLp_apply hab u).symm.trans ((clampedH2EquivLp hab).apply_symm_apply g)
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.derivW1pL a b 2 u.1)
    ⟨a, left_mem_Icc.2 hab.le⟩ x
  have ha1 : Wkp.derivIntervalRepresentativeL hab u.1 ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← traceLeft1L_apply]; exact clampedH2Submodule.traceLeft1_eq_zero u
  rw [Wkp.derivIntervalRepresentativeL_def] at ha1 ⊢; rw [ha1, sub_zero] at hftc; rw [← hftc]
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le x.2.1]
  have heq : (W1p.gradient (Wkp.derivW1pL a b 2 u.1) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (g : ℝ → ℝ) := by
    have hg : W1p.gradient (Wkp.derivW1pL a b 2 u.1) = g :=
      (secondDerivLp_eq_gradient a b 2 u.1).symm.trans hu_sec
    rw [hg]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 heq, volume.ae_ne b] with s hs hne hmem
  exact hs ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans x.2.2) hne⟩

/-- Explicit Volterra integral formula for the continuous representative of
`(clampedH2EquivLp hab).symm g` on `[a, b]`. -/
theorem intervalRepresentativeL_clampedH2EquivLp_symm (hab : a < b)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b))) (x : Icc a b) :
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 ((clampedH2EquivLp hab).symm g).1) x =
      ∫ t in a..x.1, ∫ s in a..t, (g : ℝ → ℝ) s := by
  let u : clampedH2Submodule hab := (clampedH2EquivLp hab).symm g
  have hftc0 := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 u.1)
    ⟨a, left_mem_Icc.2 hab.le⟩ x
  have ha0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u.1)
      ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [← traceLeft0L_apply]; exact clampedH2Submodule.traceLeft0_eq_zero u
  rw [ha0, sub_zero] at hftc0; rw [← hftc0]
  refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le x.2.1]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
    (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u.1),
    volume.ae_ne b] with t ht hne hmem
  have hmemIoo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans x.2.2) hne⟩
  rw [ht hmemIoo, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmemIoo),
    derivIntervalRepresentativeL_clampedH2EquivLp_symm hab g ⟨t, Ioo_subset_Icc_self hmemIoo⟩]

/-- Explicit operator-norm bound for the double Volterra inverse `(clampedH2EquivLp hab).symm`:
`‖(clampedH2EquivLp hab).symm‖ ≤ √(1 + 4 (b - a)² / π² + 16 (b - a)⁴ / π⁴)`. -/
theorem norm_clampedH2EquivLp_symm_le (hab : a < b) :
    ‖((clampedH2EquivLp hab).symm :
        Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] clampedH2Submodule hab)‖ ≤
      Real.sqrt (1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4) := by
  set C : ℝ := 1 + 4 * (b - a) ^ 2 / Real.pi ^ 2 + 16 * (b - a) ^ 4 / Real.pi ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun g ↦ ?_
  have hsq := norm_sq_le_clampedH2 hab ((clampedH2EquivLp hab).symm g)
  have hCsq : C * ‖g‖ ^ 2 = (Real.sqrt C * ‖g‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
  have happ : secondDerivLp a b 2 ((clampedH2EquivLp hab).symm g).1 = g :=
    (clampedH2EquivLp_apply hab _).symm.trans ((clampedH2EquivLp hab).apply_symm_apply g)
  rw [happ, hCsq] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Submodule.norm_coe, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg g))] at hsqrt

end ClampedH2

/-! ### Section 2: Cantilever fourth-order domain `H^4_cant(a, b)`, IBP, density, and witness -/

section CantileverH4

variable {a b : ℝ}

/-- **Cantilever fourth-order Sobolev subspace**
`H^4_cant(a, b) = {u ∈ H^4(a, b) : u(a) = u'(a) = u''(b) = u'''(b) = 0}`. -/
def cantileverH4Submodule (hab : a < b) : Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4) :=
  (trace4Left0L hab).ker ⊓ (trace4Left1L hab).ker ⊓
    (trace4Right2L hab).ker ⊓ (trace4Right3L hab).ker

/-- Membership characterization for `cantileverH4Submodule hab`: `u ∈ H^4_cant(a, b)` iff its
clamped left traces (`u(a) = u'(a) = 0`) and free right traces (`u''(b) = u'''(b) = 0`) vanish. -/
theorem mem_cantileverH4Submodule_iff {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4} :
    u ∈ cantileverH4Submodule hab ↔
      trace4Left0L hab u = 0 ∧ trace4Left1L hab u = 0 ∧
        trace4Right2L hab u = 0 ∧ trace4Right3L hab u = 0 := by
  change u ∈ (trace4Left0L hab).ker ⊓ (trace4Left1L hab).ker ⊓
      (trace4Right2L hab).ker ⊓ (trace4Right3L hab).ker ↔ _
  simp [Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-- Left endpoint value trace vanishes for every element of `cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Left0_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Left0L hab u.1 = 0 := by
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp u.2).1).1).1

/-- Left endpoint first-derivative trace vanishes for every element of
`cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Left1_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Left1L hab u.1 = 0 := by
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp u.2).1).1).2

/-- Right endpoint second-derivative trace vanishes for every element of
`cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Right2_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Right2L hab u.1 = 0 := by
  exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp u.2).1).2

/-- Right endpoint third-derivative trace vanishes for every element of
`cantileverH4Submodule hab`. -/
theorem cantileverH4Submodule.trace4Right3_eq_zero {hab : a < b}
    (u : cantileverH4Submodule hab) : trace4Right3L hab u.1 = 0 := by
  exact (Submodule.mem_inf.mp u.2).2

/-- `H^4_cant(a, b)` is a closed linear subspace of `H^4(a, b)`, hence a complete Banach space. -/
theorem isClosed_cantileverH4Submodule (hab : a < b) :
    IsClosed (cantileverH4Submodule hab : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)) := by
  exact (((trace4Left0L hab).isClosed_ker.inter (trace4Left1L hab).isClosed_ker).inter
    (trace4Right2L hab).isClosed_ker).inter (trace4Right3L hab).isClosed_ker

/-- `CompleteSpace` instance on `cantileverH4Submodule hab` induced by closedness in
`H^4(a, b)`. -/
instance instCompleteSpace_cantileverH4Submodule (hab : a < b) :
    CompleteSpace (cantileverH4Submodule hab) :=
  (isClosed_cantileverH4Submodule hab).completeSpace_coe

/-- Canonical injective continuous linear inclusion
`ι_cant : H^4_cant(a, b) →L[ℝ] H^2_cl(a, b)` induced by `Π_{4 → 2}`. -/
def cantileverToClampedH2L (hab : a < b) :
    cantileverH4Submodule hab →L[ℝ] clampedH2Submodule hab :=
  ContinuousLinearMap.codRestrict
    ((lowerOrder4To2L a b 2).comp (cantileverH4Submodule hab).subtypeL)
    (clampedH2Submodule hab) fun u ↦ mem_clampedH2Submodule_iff.mpr
      ⟨by change traceLeft0L hab (lowerOrder4To2L a b 2 u.1) = 0
          rw [← trace4Left0L_eq hab u.1]; exact cantileverH4Submodule.trace4Left0_eq_zero u,
       by change traceLeft1L hab (lowerOrder4To2L a b 2 u.1) = 0
          rw [← trace4Left1L_eq hab u.1]; exact cantileverH4Submodule.trace4Left1_eq_zero u⟩

/-- Underlying `H^2(a, b)` value of `cantileverToClampedH2L hab u` equals
`lowerOrder4To2L a b 2 u.1`. -/
theorem cantileverToClampedH2L_apply (hab : a < b) (u : cantileverH4Submodule hab) :
    (cantileverToClampedH2L hab u).1 = lowerOrder4To2L a b 2 u.1 := by
  rfl

private lemma value_cantileverToClampedH2L {hab : a < b} (u : cantileverH4Submodule hab) :
    Wkp.value 2 (cantileverToClampedH2L hab u).1 = Wkp.value 4 u.1 := by
  rw [cantileverToClampedH2L_apply, lowerOrder4To2L_apply, ← Wkp.value_succ, ← Wkp.value_succ]

/-- `cantileverToClampedH2L hab` is injective. -/
theorem cantileverToClampedH2L_injective (hab : a < b) :
    Function.Injective (cantileverToClampedH2L hab) := by
  intro u v huv; apply Subtype.ext; apply Wkp.ext 4
  rw [← value_cantileverToClampedH2L u, ← value_cantileverToClampedH2L v]
  exact congrArg (Wkp.value 2) (congrArg Subtype.val huv)

/-- **Fourth-order Sobolev integration by parts for cantilever beams:**
for every `u ∈ H^4_cant(a, b)` and every `v ∈ H^2_cl(a, b)`,
`⟨D^4_{L^2} u, v⟩_{L^2(a, b)} = ⟨D^2_{L^2}(ι_cant u), D^2_{L^2} v⟩_{L^2(a, b)}`. -/
theorem inner_fourthDerivLp_eq (hab : a < b) (u : cantileverH4Submodule hab)
    (v : clampedH2Submodule hab) :
    inner ℝ (fourthDerivLp a b 2 u.1) (Wkp.value 2 v.1) =
      inner ℝ (secondDerivLp a b 2 (cantileverToClampedH2L hab u).1)
        (secondDerivLp a b 2 v.1) := by
  let m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := secondDerivH2 a b 2 u.1
  let dm : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 m
  let dv : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 v.1
  have hibp1 :=
    W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab (Wkp.lowerOrder 1 v.1) dm
  have hvb_a : (W1p.intervalTraceL hab (Wkp.lowerOrder 1 v.1)).1 = 0 := by
    have ht := congrArg Prod.fst (W1p.intervalTraceL_apply hab (Wkp.lowerOrder 1 v.1))
    rw [← traceLeft0L_apply] at ht; exact ht.trans (clampedH2Submodule.traceLeft0_eq_zero v)
  have hdmb : (W1p.intervalTraceL hab dm).2 = 0 := by
    have ht := congrArg Prod.snd (W1p.intervalTraceL_apply hab dm)
    rw [← Wkp.derivIntervalRepresentativeL_def, ← trace4Right3L_apply] at ht
    exact ht.trans (cantileverH4Submodule.trace4Right3_eq_zero u)
  rw [hvb_a, hdmb, mul_zero, zero_mul, sub_self, zero_sub] at hibp1
  have hibp2 :=
    W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab (Wkp.lowerOrder 1 m) dv
  have hmb : (W1p.intervalTraceL hab (Wkp.lowerOrder 1 m)).2 = 0 := by
    have ht := congrArg Prod.snd (W1p.intervalTraceL_apply hab (Wkp.lowerOrder 1 m))
    rw [← trace4Right2L_apply] at ht; exact ht.trans (cantileverH4Submodule.trace4Right2_eq_zero u)
  have hdva : (W1p.intervalTraceL hab dv).1 = 0 := by
    have ht := congrArg Prod.fst (W1p.intervalTraceL_apply hab dv)
    rw [← Wkp.derivIntervalRepresentativeL_def, ← traceLeft1L_apply] at ht
    exact ht.trans (clampedH2Submodule.traceLeft1_eq_zero v)
  rw [hmb, hdva, zero_mul, mul_zero, sub_self, zero_sub] at hibp2
  have hmid : ∫ t in a..b, W1p.gradient (Wkp.lowerOrder 1 v.1) t *
        W1p.intervalRepresentativeL hab dm (projIcc a b hab.le t) =
      ∫ t in a..b, W1p.gradient (Wkp.lowerOrder 1 m) t *
        W1p.intervalRepresentativeL hab dv (projIcc a b hab.le t) := by
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le hab.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
      (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab v.1),
      (ae_restrict_iff' measurableSet_Ioo).1
      (Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab m),
      volume.ae_ne b] with t ht1 ht2 hne hmem
    have hmemIoo : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    have h1 := ht1 hmemIoo; have h2 := ht2 hmemIoo
    rw [Wkp.derivIntervalRepresentativeL_def] at h1 h2; rw [h1, h2]; ring
  have h_inner_rep : ∀ (p q : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2),
      inner ℝ (W1p.gradient (Wkp.derivW1pL a b 2 p)) (Wkp.value 2 q) =
        ∫ t in a..b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 q)
          (projIcc a b hab.le t) * W1p.gradient (Wkp.derivW1pL a b 2 p) t := fun p q ↦ by
    rw [L2.inner_def, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 q))
    filter_upwards [hae] with t ht hmem
    rw [Wkp.value_lowerOrder_one] at ht
    rw [ht hmem, RCLike.inner_apply, conj_trivial, mul_comm]
  have hlhs : inner ℝ (fourthDerivLp a b 2 u.1) (Wkp.value 2 v.1) =
      ∫ t in a..b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v.1)
        (projIcc a b hab.le t) * W1p.gradient dm t := by
    have h4eq : fourthDerivLp a b 2 u.1 = W1p.gradient dm := by
      rw [fourthDerivLp_eq_secondDerivLp]; exact secondDerivLp_eq_gradient a b 2 m
    rw [h4eq]; exact h_inner_rep m v
  have hrhs : inner ℝ (secondDerivLp a b 2 (cantileverToClampedH2L hab u).1)
      (secondDerivLp a b 2 v.1) =
      ∫ t in a..b, W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m)
        (projIcc a b hab.le t) * W1p.gradient dv t := by
    have hval_m : Wkp.value 2 m = secondDerivLp a b 2 (cantileverToClampedH2L hab u).1 := by
      rw [cantileverToClampedH2L_apply]; exact value_secondDerivH2 a b 2 u.1
    have h2eq : secondDerivLp a b 2 v.1 = W1p.gradient dv := secondDerivLp_eq_gradient a b 2 v.1
    rw [real_inner_comm, ← hval_m, h2eq]; exact h_inner_rep v m
  rw [hlhs, hrhs, hibp1, hibp2, hmid]

/-- Integral form of fourth-order Sobolev integration by parts on `(a, b)`:
`∫_{(a, b)} (D^4_{L^2} u)(x) v(x) dx = ∫_{(a, b)} (D^2_{L^2}(ι_cant u))(x) (D^2_{L^2} v)(x) dx`. -/
theorem integral_fourthDerivLp_mul_eq (hab : a < b) (u : cantileverH4Submodule hab)
    (v : clampedH2Submodule hab) :
    ∫ x in Ioo a b, (fourthDerivLp a b 2 u.1 x) * (Wkp.value 2 v.1 x) =
      ∫ x in Ioo a b, (secondDerivLp a b 2 (cantileverToClampedH2L hab u).1 x) *
        (secondDerivLp a b 2 v.1 x) := by
  have h := inner_fourthDerivLp_eq hab u v
  rw [L2.inner_def, L2.inner_def] at h
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- Symmetry of the fourth-order cantilever operator in `L^2(a, b)`:
`⟨D^4_{L^2} u, w⟩_{L^2(a, b)} = ⟨u, D^4_{L^2} w⟩_{L^2(a, b)}` for all `u, w ∈ H^4_cant(a, b)`. -/
theorem inner_fourthDerivLp_symm (hab : a < b) (u w : cantileverH4Submodule hab) :
    inner ℝ (fourthDerivLp a b 2 u.1) (Wkp.value 4 w.1) =
      inner ℝ (Wkp.value 4 u.1) (fourthDerivLp a b 2 w.1) := by
  rw [← value_cantileverToClampedH2L w, ← value_cantileverToClampedH2L u,
    inner_fourthDerivLp_eq hab u (cantileverToClampedH2L hab w),
    real_inner_comm, ← inner_fourthDerivLp_eq hab w (cantileverToClampedH2L hab u), real_inner_comm]

/-- Nonnegativity and flexural energy identity for the fourth-order cantilever operator:
`⟨D^4_{L^2} u, u⟩_{L^2(a, b)} = ‖D^2_{L^2}(ι_cant u)‖_{L^2(a, b)}^2 ≥ 0`. -/
theorem inner_fourthDerivLp_self (hab : a < b) (u : cantileverH4Submodule hab) :
    inner ℝ (fourthDerivLp a b 2 u.1) (Wkp.value 4 u.1) =
      ‖secondDerivLp a b 2 (cantileverToClampedH2L hab u).1‖ ^ 2 ∧
      0 ≤ inner ℝ (fourthDerivLp a b 2 u.1) (Wkp.value 4 u.1) := by
  rw [← value_cantileverToClampedH2L u, inner_fourthDerivLp_eq hab u (cantileverToClampedH2L hab u),
    real_inner_self_eq_norm_sq]
  exact ⟨rfl, sq_nonneg _⟩

private noncomputable def smoothPrimitive1 (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun t ↦ ∫ s in a..t, f s

private lemma hasDerivAt_smoothPrimitive1 {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (smoothPrimitive1 a f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt

private lemma contDiff_succ_smoothPrimitive1 {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (a : ℝ) :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (smoothPrimitive1 a f) := by
  rw [show (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl,
    contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothPrimitive1 hf.continuous a t).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (smoothPrimitive1 a f) = f :=
    funext fun t ↦ (hasDerivAt_smoothPrimitive1 hf.continuous a t).deriv
  rwa [hderiv]

private lemma value_ae_eq_of_traceLeft_eq_zero {hab : a < b}
    (m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (hm0 : traceLeft0L hab m = 0) (hm1 : traceLeft1L hab m = 0) {ψ : ℝ → ℝ}
    (hsec : (secondDerivLp a b 2 m : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] ψ) :
    (Wkp.value 2 m : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      smoothPrimitive1 a (smoothPrimitive1 a ψ) := by
  let G₁ : ℝ → ℝ := smoothPrimitive1 a ψ
  have hrep1_Ioo : ∀ t (ht : t ∈ Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 m)
        ⟨t, Ioo_subset_Icc_self ht⟩ = G₁ t := by
    intro t ht
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.derivW1pL a b 2 m)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have ha1 : W1p.intervalRepresentativeL hab (Wkp.derivW1pL a b 2 m)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
      rw [← Wkp.derivIntervalRepresentativeL_def, ← traceLeft1L_apply]; exact hm1
    have hint : ∫ s in a..t, (W1p.gradient (Wkp.derivW1pL a b 2 m) : ℝ → ℝ) s = G₁ t := by
      dsimp [G₁, smoothPrimitive1]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hsec] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI; rw [secondDerivLp_eq_gradient] at hs
      exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    linarith
  have hg1_ae : (W1p.gradient (Wkp.lowerOrder 1 m) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] G₁ := by
    have hae := (ae_restrict_iff' measurableSet_Ioo).1
      (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.derivW1pL a b 2 m))
    have hvg := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (Wkp.value_derivW1pL m)
    rw [hvg] at hae; change ∀ᵐ t ∂volume.restrict (Ioo a b), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht hmem
    rw [ht hmem, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact hrep1_Ioo t hmem
  have hrep0_Ioo : ∀ t (ht : t ∈ Ioo a b),
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) ⟨t, Ioo_subset_Icc_self ht⟩ =
        smoothPrimitive1 a G₁ t := by
    intro t ht
    have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab (Wkp.lowerOrder 1 m)
      ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, Ioo_subset_Icc_self ht⟩
    have ha0 : W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m)
        ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by rw [← traceLeft0L_apply]; exact hm0
    have hint : ∫ s in a..t, (W1p.gradient (Wkp.lowerOrder 1 m) : ℝ → ℝ) s =
        smoothPrimitive1 a G₁ t := by
      dsimp [smoothPrimitive1]; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hg1_ae] with s hs hsI
      rw [uIoc_of_le ht.1.le] at hsI; exact hs ⟨hsI.1, hsI.2.trans_lt ht.2⟩
    linarith
  have hae0 := (ae_restrict_iff' measurableSet_Ioo).1
    (W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.lowerOrder 1 m))
  have hv0 := congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
    (Wkp.value_lowerOrder_one m)
  rw [hv0] at hae0; change ∀ᵐ t ∂volume.restrict (Ioo a b), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae0] with t ht hmem
  rw [ht hmem, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]; exact hrep0_Ioo t hmem

private lemma exists_cantilever_lift_test {hab : a < b} (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, ℝ)) :
    ∃ u : cantileverH4Submodule hab, clampedH2EquivLp hab (cantileverToClampedH2L hab u) =
        testFunctionLp (mu := volume) 2 φ := by
  let U₁ : ℝ → ℝ := smoothPrimitive1 a (φ : ℝ → ℝ)
  let U₀ : ℝ → ℝ := smoothPrimitive1 a U₁
  have hφ_cd2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_cd1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hU₁_cd : ContDiff ℝ 3 U₁ := by simpa using contDiff_succ_smoothPrimitive1 hφ_cd2 a
  have hU₀_cd : ContDiff ℝ 4 U₀ := by simpa using contDiff_succ_smoothPrimitive1 hU₁_cd a
  have hd1 : deriv U₀ = U₁ :=
    funext fun x ↦ (hasDerivAt_smoothPrimitive1 hU₁_cd.continuous a x).deriv
  have hd2 : iteratedDeriv 2 U₀ = (φ : ℝ → ℝ) := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (hasDerivAt_smoothPrimitive1 hφ_cd1.continuous a x).deriv
  have hd3 : iteratedDeriv 3 U₀ = deriv (φ : ℝ → ℝ) := by ext x; rw [iteratedDeriv_succ, hd2]
  have hd4 : iteratedDeriv 4 U₀ = iteratedDeriv 2 (φ : ℝ → ℝ) := by
    ext x; rw [iteratedDeriv_succ, hd3, iteratedDeriv_succ, iteratedDeriv_one]
  have ha_not_supp : a ∉ tsupport (φ : ℝ → ℝ) := fun ha ↦ by
    have hmem := φ.tsupport_subset ha; simp at hmem
  have hb_not_supp : b ∉ tsupport (φ : ℝ → ℝ) := fun hb ↦ by
    have hmem := φ.tsupport_subset hb; simp at hmem
  have hφ_ev_a : (φ : ℝ → ℝ) =ᶠ[𝓝 a] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds ha_not_supp] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hφ_ev_b : (φ : ℝ → ℝ) =ᶠ[𝓝 b] 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hb_not_supp] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  obtain ⟨u, h0a, _, h1a, _, h2a, h2b, h3a, h3b, h4⟩ := exists_four_of_contDiff (p := 2) hab hU₀_cd
  have hmem : u ∈ cantileverH4Submodule hab := by
    refine mem_cantileverH4Submodule_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · exact h0a.trans (by simp [U₀, smoothPrimitive1])
    · exact h1a.trans (by rw [hd1]; simp [U₁, smoothPrimitive1])
    · exact h2b.trans (by rw [hd2]; exact hφ_ev_b.eq_of_nhds)
    · exact h3b.trans (by rw [hd3, hφ_ev_b.deriv_eq]; simp)
  let uc : cantileverH4Submodule hab := ⟨u, hmem⟩
  refine ⟨uc, Lp.ext ?_⟩
  let m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := secondDerivH2 a b 2 u
  have hm0 : traceLeft0L hab m = 0 := by
    rw [← trace4Left2L_eq hab u]
    exact h2a.trans (by rw [hd2]; exact hφ_ev_a.eq_of_nhds)
  have hm1 : traceLeft1L hab m = 0 := by
    rw [← trace4Left3L_eq hab u]
    exact h3a.trans (by rw [hd3, hφ_ev_a.deriv_eq]; simp)
  have hφ2_cont : Continuous (iteratedDeriv 2 (φ : ℝ → ℝ)) :=
    hφ_cd2.continuous_iteratedDeriv (m := 2) le_rfl
  have hm_sec : (secondDerivLp a b 2 m : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      iteratedDeriv 2 (φ : ℝ → ℝ) := by
    rw [← fourthDerivLp_eq_secondDerivLp]; rwa [← hd4]
  have hm_val := value_ae_eq_of_traceLeft_eq_zero m hm0 hm1 hm_sec
  have hprim_eq : ∀ t : ℝ,
      smoothPrimitive1 a (smoothPrimitive1 a (iteratedDeriv 2 (φ : ℝ → ℝ))) t = (φ : ℝ → ℝ) t :=
    fun t ↦ by
      have hinner : ∀ s : ℝ, smoothPrimitive1 a (iteratedDeriv 2 (φ : ℝ → ℝ)) s =
          deriv (φ : ℝ → ℝ) s := fun s ↦ by
        dsimp [smoothPrimitive1]
        have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ ↦ HasDerivAt.congr_deriv
            ((hφ_cd2.differentiable_iteratedDeriv (m := 1)
              (by exact_mod_cast (by omega : 1 < 2)) r).hasDerivAt)
            (congrFun (iteratedDeriv_succ (n := 1)).symm r)) (hφ2_cont.intervalIntegrable a s)
        rw [show (2 : ℕ) = 1 + 1 from rfl, hsub, iteratedDeriv_one, hφ_ev_a.deriv_eq,
          show deriv (0 : ℝ → ℝ) a = 0 from deriv_const a 0, sub_zero]
      have hinner_fn : smoothPrimitive1 a (iteratedDeriv 2 (φ : ℝ → ℝ)) = deriv (φ : ℝ → ℝ) :=
        funext hinner
      rw [hinner_fn]; dsimp [smoothPrimitive1]
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hφ_cd1.differentiable (by simp) s).hasDerivAt)
        ((hφ_cd1.continuous_deriv le_rfl).intervalIntegrable a t)
      rw [hsub, hφ_ev_a.eq_of_nhds]; exact sub_zero _
  have hval_m_eq : (Wkp.value 2 m : ℝ → ℝ) =
      (secondDerivLp a b 2 (cantileverToClampedH2L hab uc).1 : ℝ → ℝ) := by
    rw [cantileverToClampedH2L_apply]
    exact congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (value_secondDerivH2 a b 2 u)
  rw [clampedH2EquivLp_apply]
  filter_upwards [hm_val, testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
  rw [← hval_m_eq, hx1, hprim_eq, hx2]

/-- **Density of `H^4_cant(a, b)` in `H^2_cl(a, b)`:**
the canonical inclusion `ι_cant : H^4_cant(a, b) →L[ℝ] H^2_cl(a, b)` has dense range. -/
theorem denseRange_cantileverToClampedH2L (hab : a < b) :
    DenseRange (cantileverToClampedH2L hab) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
    Submodule.span ℝ (Set.range (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ))
  have hdense_lp : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) := by
    have hsub_dense : Dense (S : Set (Lp ℝ 2 (volume.restrict (Ioo a b)))) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top,
        Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro f hf; apply Lp.ext
      change ∀ᵐ x ∂volume.restrict (Ioo a b), (f : ℝ → ℝ) x = (0 : Lp ℝ 2 _) x
      rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
      have h0 := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
        (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
      · filter_upwards [h0, (ae_restrict_iff' isOpen_Ioo.measurableSet).1
          (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b)))] with x hx1 hx2 hmem
        rw [hx1 hmem, hx2 hmem]; rfl
      · let phi : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
        have hinner : inner ℝ (testFunctionLp (mu := volume) 2 phi) f = 0 :=
          hf _ (Submodule.subset_span ⟨phi, rfl⟩)
        rw [L2.inner_def] at hinner
        have hint_eq : ∫ x, g x • f x ∂volume = ∫ x in Ioo a b, g x • f x ∂volume := by
          rw [← MeasureTheory.integral_indicator isOpen_Ioo.measurableSet]
          congr 1; symm; apply Set.indicator_eq_self.2
          exact (Function.support_smul_subset_left g fun x ↦ f x).trans
            ((Function.support_subset_iff'.2 fun x hx ↦
              image_eq_zero_of_notMem_tsupport (fun hc ↦ hx (hgs hc))).trans (subset_refl _))
        rw [hint_eq]
        have hcongr : ∫ x in Ioo a b, (testFunctionLp (mu := volume) 2 phi x) * f x =
            ∫ x in Ioo a b, g x • f x := by
          refine setIntegral_congr_ae isOpen_Ioo.measurableSet ?_
          filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).1
            (testFunctionLp_apply_ae (mu := volume) 2 phi)] with x hx hmem
          rw [hx hmem, smul_eq_mul]; rfl
        change ∫ x in Ioo a b, (f : ℝ → ℝ) x * (testFunctionLp (mu := volume) 2 phi) x = 0 at hinner
        rw [← hcongr]; simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hinner
    have hrange_eq : (S : Set (Lp ℝ 2 (volume.restrict (Ioo a b)))) =
        Set.range (fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) := by
      refine subset_antisymm ?_ Submodule.subset_span
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ h => exact h
      | zero =>
          refine ⟨0, Lp.ext ?_⟩
          filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Ω, ℝ)),
            Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with t ht h0
          rw [ht, h0]; simp
      | add _ _ _ _ h1 h2 =>
          rcases h1 with ⟨φ₁, rfl⟩; rcases h2 with ⟨φ₂, rfl⟩
          exact ⟨φ₁ + φ₂, testFunctionLp_add 2 φ₁ φ₂⟩
      | smul c _ _ h1 =>
          rcases h1 with ⟨φ₁, rfl⟩; exact ⟨c • φ₁, testFunctionLp_smul 2 c φ₁⟩
    rw [denseRange_iff_closure_range, ← hrange_eq, ← Submodule.topologicalClosure_coe,
      Submodule.dense_iff_topologicalClosure_eq_top.mp hsub_dense]
    simp
  have hcomp_dense : DenseRange ((clampedH2EquivLp hab).symm ∘
      fun φ : 𝓓(Ω, ℝ) ↦ testFunctionLp (mu := volume) 2 φ) :=
    (clampedH2EquivLp hab).symm.surjective.denseRange.comp hdense_lp
      (clampedH2EquivLp hab).symm.continuous
  refine hcomp_dense.mono ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨uc, huc⟩ := exists_cantilever_lift_test (hab := hab) φ
  exact ⟨uc, by rw [Function.comp_apply, ← huc, ContinuousLinearEquiv.symm_apply_apply]⟩

/-- **Uniform-load quartic cantilever deflection witness:** for `a < b` and `L = b - a > 0`,
`p(x) = 6 L² (x - a)² - 4 L (x - a)³ + (x - a)⁴` lifts to a nonzero element
`w ∈ H^4_cant(a, b)` with tip deflection `w(b) = 3 (b - a)⁴ > 0` and constant fourth derivative
`D^4_{L^2} w = 24` almost everywhere on `(a, b)`. -/
theorem exists_cantilever_quartic (hab : a < b) :
    ∃ w : cantileverH4Submodule hab, w ≠ 0 ∧
      trace4Right0L hab w.1 = 3 * (b - a) ^ 4 ∧
      (fourthDerivLp a b 2 w.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ 24 := by
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let p : ℝ → ℝ := fun x ↦ 6 * L ^ 2 * (x - a) ^ 2 - 4 * L * (x - a) ^ 3 + (x - a) ^ 4
  let p₁ : ℝ → ℝ := fun x ↦ 12 * L ^ 2 * (x - a) - 12 * L * (x - a) ^ 2 + 4 * (x - a) ^ 3
  let p₂ : ℝ → ℝ := fun x ↦ 12 * L ^ 2 - 24 * L * (x - a) + 12 * (x - a) ^ 2
  let p₃ : ℝ → ℝ := fun x ↦ -24 * L + 24 * (x - a)
  have hp_cd : ContDiff ℝ 4 p := by
    have hxa : ContDiff ℝ 4 (fun x : ℝ ↦ x - a) := contDiff_id.sub contDiff_const
    exact ((contDiff_const.mul (hxa.pow 2)).sub (contDiff_const.mul (hxa.pow 3))).add (hxa.pow 4)
  have hd1 : deriv p = p₁ := by
    ext x; have hxa : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    exact ((((hxa.pow 2).const_mul (6 * L ^ 2)).sub ((hxa.pow 3).const_mul (4 * L))).add
      (hxa.pow 4)).deriv.trans (by dsimp [p₁]; ring)
  have hd2 : iteratedDeriv 2 p = p₂ := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hxa : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    exact (((hxa.const_mul (12 * L ^ 2)).sub ((hxa.pow 2).const_mul (12 * L))).add
      ((hxa.pow 3).const_mul (4 : ℝ))).deriv.trans (by dsimp [p₂]; ring)
  have hd3 : iteratedDeriv 3 p = p₃ := by
    ext x; rw [iteratedDeriv_succ, hd2]
    exact (((hasDerivAt_const x (12 * L ^ 2)).sub (((hasDerivAt_id x).sub_const a).const_mul
      (24 * L))).add ((((hasDerivAt_id x).sub_const a).pow 2).const_mul (12 : ℝ))).deriv.trans
      (by dsimp [p₃]; ring)
  have hd4 : iteratedDeriv 4 p = fun _ ↦ 24 := by
    ext x; rw [iteratedDeriv_succ, hd3]
    have hxa := ((hasDerivAt_id x).sub_const a).const_mul (24 : ℝ)
    exact ((hasDerivAt_const x (-24 * L)).add hxa).deriv.trans (by ring)
  obtain ⟨u, h0a, h0b, h1a, _, _, h2b, _, h3b, h4⟩ := exists_four_of_contDiff (p := 2) hab hp_cd
  have hmem : u ∈ cantileverH4Submodule hab :=
    mem_cantileverH4Submodule_iff.mpr ⟨h0a.trans (by simp [p]),
      h1a.trans (by rw [hd1]; simp [p₁]),
      h2b.trans (by rw [hd2]; dsimp [p₂, L]; ring),
      h3b.trans (by rw [hd3]; dsimp [p₃, L]; ring)⟩
  have htip : trace4Right0L hab (⟨u, hmem⟩ : cantileverH4Submodule hab).1 = 3 * (b - a) ^ 4 := by
    change trace4Right0L hab u = 3 * (b - a) ^ 4; rw [h0b]; dsimp [p, L]; ring
  rw [hd4] at h4
  refine ⟨⟨u, hmem⟩, fun hw0 ↦ ?_, htip, h4⟩
  have h0 : trace4Right0L hab (⟨u, hmem⟩ : cantileverH4Submodule hab).1 = 0 := by rw [hw0]; simp
  linarith [htip.symm.trans h0, show 0 < 3 * (b - a) ^ 4 by positivity]

end CantileverH4

end Sobolev
