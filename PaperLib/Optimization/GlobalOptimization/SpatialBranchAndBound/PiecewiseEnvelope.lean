module

public import PaperLib.Optimization.GlobalOptimization.SpatialBranchAndBound.Envelope

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Piecewise-Linear Envelopes and Big-$M$ Disjunctive Segment Activation

Curvature-aware piecewise-linear envelopes over breakpoint partitions and Big-$M$ disjunctive
segment-activation encodings on `ℝ`
(`PaperLib.Optimization.GlobalOptimization.SpatialBranchAndBound.PiecewiseEnvelope`):

1. **Piecewise-linear envelopes**: `PaperLib.Optimization.segPWLLower`,
   `PaperLib.Optimization.segPWLUpper`, `PaperLib.Optimization.pwlLower`,
   `PaperLib.Optimization.pwlUpper`, segment continuity, endpoint agreement at interior
   breakpoints, continuity on `[P.left, P.right]`, envelope validity, monotone box-tightness,
   and uniform $O(\Delta(P))$ gap estimates.
2. **Big-$M$ disjunctive segment activation**: `PaperLib.Optimization.segMaxAffine`,
   `PaperLib.Optimization.segMinAffine`, `PaperLib.Optimization.IsSegmentActivationFeasible`,
   unconditional soundness, and sufficient/uniform Big-$M$ completeness.

## Main declarations

- `PaperLib.Optimization.segPWLLower`, `PaperLib.Optimization.segPWLUpper`,
  `PaperLib.Optimization.pwlLower`, `PaperLib.Optimization.pwlUpper`,
  `PaperLib.Optimization.pwlLower_eq_segPWLLower_of_mem_segIcc`,
  `PaperLib.Optimization.pwlUpper_eq_segPWLUpper_of_mem_segIcc`,
  `PaperLib.Optimization.continuousOn_pwlLower`, `PaperLib.Optimization.continuousOn_pwlUpper`,
  `PaperLib.Optimization.pwlLower_le`, `PaperLib.Optimization.le_pwlUpper`,
  `PaperLib.Optimization.pwl_boxTightness`, `PaperLib.Optimization.pwlUpper_sub_pwlLower_le`,
  `PaperLib.Optimization.sSup_pwlUpper_sub_pwlLower_le`.
- `PaperLib.Optimization.segMaxAffine`, `PaperLib.Optimization.segMinAffine`,
  `PaperLib.Optimization.continuous_segMaxAffine`, `PaperLib.Optimization.continuous_segMinAffine`,
  `PaperLib.Optimization.IsSegmentActivationFeasible`,
  `PaperLib.Optimization.IsSegmentActivationFeasible.existsUnique_active`,
  `PaperLib.Optimization.isSegmentActivationFeasible_of_sufficient_bigM`,
  `PaperLib.Optimization.isSegmentActivationFeasible_of_uniform_bigM`.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014
  (DOI: 10.1007/978-3-319-11008-0).
- R. Horst, P. M. Pardalos, and N. V. Thoai, *Introduction to Global Optimization*, 2nd ed.,
  Springer, 2000 (DOI: 10.1007/978-1-4615-0015-5).
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I ---
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147--175
  (DOI: 10.1007/bf01580665).
- E. M. B. Smith and C. C. Pantelides, *A symbolic reformulation/spatial branch-and-bound
  algorithm for the global optimisation of nonconvex MINLPs*, Computers & Chemical Engineering 23
  (1999), 457--478 (DOI: 10.1016/s0098-1354(98)00286-5).
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002 (DOI: 10.1007/978-1-4757-3532-1).
- J. P. Vielma, S. Ahmed, and G. Nemhauser, *Mixed-Integer Models for Nonseparable
  Piecewise-Linear Optimization: Unifying Framework and Extensions*, Operations Research 58
  (2010, online 2009), 303--315 (DOI: 10.1287/opre.1090.0721).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.Optimization

/-! ### Piecewise-Linear Envelopes Across Curvature Regimes -/

section PiecewiseLinearEnvelopes

/-- Segmentwise lower PWL envelope on `P.segIcc k`: `twoTangentLower` when `isConvex k = true`,
and `intervalSecant` when `isConvex k = false`. -/
noncomputable def segPWLLower (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (k : Fin P.numSegs) (x : ℝ) : ℝ :=
  if isConvex k then
    twoTangentLower f (df (P.segLeft k)) (df (P.segRight k)) (P.segLeft k) (P.segRight k) x
  else intervalSecant f (P.segLeft k) (P.segRight k) x

theorem segPWLLower_def (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (k : Fin P.numSegs) (x : ℝ) :
    segPWLLower P f df isConvex k x =
      if isConvex k then
        twoTangentLower f (df (P.segLeft k)) (df (P.segRight k)) (P.segLeft k) (P.segRight k) x
      else intervalSecant f (P.segLeft k) (P.segRight k) x := by
  unfold segPWLLower; rfl

/-- Segmentwise upper PWL envelope on `P.segIcc k`: `intervalSecant` when `isConvex k = true`,
and `twoTangentUpper` when `isConvex k = false`. -/
noncomputable def segPWLUpper (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (k : Fin P.numSegs) (x : ℝ) : ℝ :=
  if isConvex k then intervalSecant f (P.segLeft k) (P.segRight k) x
  else twoTangentUpper f (df (P.segLeft k)) (df (P.segRight k)) (P.segLeft k) (P.segRight k) x

theorem segPWLUpper_def (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (k : Fin P.numSegs) (x : ℝ) :
    segPWLUpper P f df isConvex k x =
      if isConvex k then intervalSecant f (P.segLeft k) (P.segRight k) x
      else twoTangentUpper f (df (P.segLeft k)) (df (P.segRight k))
        (P.segLeft k) (P.segRight k) x := by
  unfold segPWLUpper; rfl

/-- Continuity of `segPWLLower P f df isConvex k` on `ℝ`. -/
theorem continuous_segPWLLower (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (k : Fin P.numSegs) :
    Continuous (segPWLLower P f df isConvex k) := by
  have heq : segPWLLower P f df isConvex k = fun x ↦
      if isConvex k then
        twoTangentLower f (df (P.segLeft k)) (df (P.segRight k)) (P.segLeft k) (P.segRight k) x
      else intervalSecant f (P.segLeft k) (P.segRight k) x :=
    funext fun x ↦ segPWLLower_def P f df isConvex k x
  rw [heq]; cases isConvex k
  · exact continuous_intervalSecant f (P.segLeft k) (P.segRight k)
  · exact continuous_twoTangentLower f (df (P.segLeft k)) (df (P.segRight k))
      (P.segLeft k) (P.segRight k)

/-- Continuity of `segPWLUpper P f df isConvex k` on `ℝ`. -/
theorem continuous_segPWLUpper (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (k : Fin P.numSegs) :
    Continuous (segPWLUpper P f df isConvex k) := by
  have heq : segPWLUpper P f df isConvex k = fun x ↦
      if isConvex k then intervalSecant f (P.segLeft k) (P.segRight k) x
      else twoTangentUpper f (df (P.segLeft k)) (df (P.segRight k))
        (P.segLeft k) (P.segRight k) x :=
    funext fun x ↦ segPWLUpper_def P f df isConvex k x
  rw [heq]; cases isConvex k
  · exact continuous_twoTangentUpper f (df (P.segLeft k)) (df (P.segRight k))
      (P.segLeft k) (P.segRight k)
  · exact continuous_intervalSecant f (P.segLeft k) (P.segRight k)

/-- Global piecewise-linear lower envelope over `P`. -/
noncomputable def pwlLower (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (x : ℝ) : ℝ :=
  segPWLLower P f df isConvex (P.segIndex x) x

theorem pwlLower_def (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (x : ℝ) :
    pwlLower P f df isConvex x = segPWLLower P f df isConvex (P.segIndex x) x := by
  unfold pwlLower; rfl

/-- Global piecewise-linear upper envelope over `P`. -/
noncomputable def pwlUpper (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (x : ℝ) : ℝ :=
  segPWLUpper P f df isConvex (P.segIndex x) x

theorem pwlUpper_def (P : BreakpointPartition) (f df : ℝ → ℝ)
    (isConvex : Fin P.numSegs → Bool) (x : ℝ) :
    pwlUpper P f df isConvex x = segPWLUpper P f df isConvex (P.segIndex x) x := by
  unfold pwlUpper; rfl

private lemma segPWLLower_endpoints {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    (k : Fin P.numSegs) :
    segPWLLower P f df isConvex k (P.segLeft k) = f (P.segLeft k) ∧
      segPWLLower P f df isConvex k (P.segRight k) = f (P.segRight k) := by
  have hk := hcurv k; rw [segPWLLower_def, segPWLLower_def]
  have hdL : HasDerivAt f (df (P.segLeft k)) (P.segLeft k) := by
    rw [P.segLeft_def]; exact hd k.castSucc
  have hdR : HasDerivAt f (df (P.segRight k)) (P.segRight k) := by
    rw [P.segRight_def]; exact hd k.succ
  cases hcv : isConvex k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨intervalSecant_left f (P.segLeft k) (P.segRight k),
      intervalSecant_right f (P.segLeft_lt_segRight k).ne⟩
  · simp only [↓reduceIte]
    simp only [hcv, ↓reduceIte, P.segIcc_def] at hk
    exact ⟨twoTangentLower_left_of_convexOn (P.segLeft_lt_segRight k).le hk hdR,
      twoTangentLower_right_of_convexOn (P.segLeft_lt_segRight k).le hk hdL⟩

private lemma segPWLUpper_endpoints {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    (k : Fin P.numSegs) :
    segPWLUpper P f df isConvex k (P.segLeft k) = f (P.segLeft k) ∧
      segPWLUpper P f df isConvex k (P.segRight k) = f (P.segRight k) := by
  have hk := hcurv k; rw [segPWLUpper_def, segPWLUpper_def]
  have hdL : HasDerivAt f (df (P.segLeft k)) (P.segLeft k) := by
    rw [P.segLeft_def]; exact hd k.castSucc
  have hdR : HasDerivAt f (df (P.segRight k)) (P.segRight k) := by
    rw [P.segRight_def]; exact hd k.succ
  cases hcv : isConvex k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [hcv, Bool.false_eq_true, ↓reduceIte, P.segIcc_def] at hk
    exact ⟨twoTangentUpper_left_of_concaveOn (P.segLeft_lt_segRight k).le hk hdR,
      twoTangentUpper_right_of_concaveOn (P.segLeft_lt_segRight k).le hk hdL⟩
  · simp only [↓reduceIte]
    exact ⟨intervalSecant_left f (P.segLeft k) (P.segRight k),
      intervalSecant_right f (P.segLeft_lt_segRight k).ne⟩

/-- On every segment `P.segIcc k`, `pwlLower` agrees with `segPWLLower` (including at all
overlapping interior breakpoints). -/
theorem pwlLower_eq_segPWLLower_of_mem_segIcc {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ j, if isConvex j then ConvexOn ℝ (P.segIcc j) f else ConcaveOn ℝ (P.segIcc j) f)
    {k : Fin P.numSegs} {x : ℝ} (hx : x ∈ P.segIcc k) :
    pwlLower P f df isConvex x = segPWLLower P f df isConvex k x := by
  rw [P.mem_segIcc_iff] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [pwlLower_def, (segPWLLower_endpoints hd hcurv k).2]
    set m := P.segIndex (P.segRight k)
    have hmem : P.points k.succ ∈ P.segIcc m := by
      rw [← BreakpointPartition.segRight_def]
      exact P.mem_segIcc_segIndex
        (by rw [BreakpointPartition.segRight_def]; exact P.points_mem_Icc k.succ)
    rcases P.eq_endpoints_of_points_mem_segIcc hmem with hL | hR
    · have hxeq : P.segRight k = P.segLeft m := (BreakpointPartition.segRight_def P k).trans hL
      rw [hxeq, (segPWLLower_endpoints hd hcurv m).1]
    · have hxeq : P.segRight k = P.segRight m := (BreakpointPartition.segRight_def P k).trans hR
      rw [hxeq, (segPWLLower_endpoints hd hcurv m).2]
  · rw [pwlLower_def, P.segIndex_eq_of_mem_Ico hx.1 hlt]

/-- On every segment `P.segIcc k`, `pwlUpper` agrees with `segPWLUpper` (including at all
overlapping interior breakpoints). -/
theorem pwlUpper_eq_segPWLUpper_of_mem_segIcc {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ j, if isConvex j then ConvexOn ℝ (P.segIcc j) f else ConcaveOn ℝ (P.segIcc j) f)
    {k : Fin P.numSegs} {x : ℝ} (hx : x ∈ P.segIcc k) :
    pwlUpper P f df isConvex x = segPWLUpper P f df isConvex k x := by
  rw [P.mem_segIcc_iff] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [pwlUpper_def, (segPWLUpper_endpoints hd hcurv k).2]
    set m := P.segIndex (P.segRight k)
    have hmem : P.points k.succ ∈ P.segIcc m := by
      rw [← BreakpointPartition.segRight_def]
      exact P.mem_segIcc_segIndex
        (by rw [BreakpointPartition.segRight_def]; exact P.points_mem_Icc k.succ)
    rcases P.eq_endpoints_of_points_mem_segIcc hmem with hL | hR
    · have hxeq : P.segRight k = P.segLeft m := (BreakpointPartition.segRight_def P k).trans hL
      rw [hxeq, (segPWLUpper_endpoints hd hcurv m).1]
    · have hxeq : P.segRight k = P.segRight m := (BreakpointPartition.segRight_def P k).trans hR
      rw [hxeq, (segPWLUpper_endpoints hd hcurv m).2]
  · rw [pwlUpper_def, P.segIndex_eq_of_mem_Ico hx.1 hlt]

/-- Continuity of `pwlLower P f df isConvex` on `[P.left, P.right]`. -/
theorem continuousOn_pwlLower {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f) :
    ContinuousOn (pwlLower P f df isConvex) (Set.Icc P.left P.right) := by
  rw [← P.iUnion_segIcc_eq]
  refine (locallyFinite_of_finite P.segIcc).continuousOn_iUnion
    (fun k ↦ by rw [P.segIcc_def]; exact isClosed_Icc)
    fun k ↦ ((continuous_segPWLLower P f df isConvex k).continuousOn).congr
      fun _ hx ↦ pwlLower_eq_segPWLLower_of_mem_segIcc hd hcurv hx

/-- Continuity of `pwlUpper P f df isConvex` on `[P.left, P.right]`. -/
theorem continuousOn_pwlUpper {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f) :
    ContinuousOn (pwlUpper P f df isConvex) (Set.Icc P.left P.right) := by
  rw [← P.iUnion_segIcc_eq]
  refine (locallyFinite_of_finite P.segIcc).continuousOn_iUnion
    (fun k ↦ by rw [P.segIcc_def]; exact isClosed_Icc)
    fun k ↦ ((continuous_segPWLUpper P f df isConvex k).continuousOn).congr
      fun _ hx ↦ pwlUpper_eq_segPWLUpper_of_mem_segIcc hd hcurv hx

/-- Validity of `pwlLower`: `pwlLower P f df isConvex x ≤ f x` for all `x ∈ [P.left, P.right]`. -/
theorem pwlLower_le {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    {x : ℝ} (hx : x ∈ Set.Icc P.left P.right) :
    pwlLower P f df isConvex x ≤ f x := by
  let k := P.segIndex x
  have hxk : x ∈ Set.Icc (P.segLeft k) (P.segRight k) := by
    rw [← P.segIcc_def]; exact P.mem_segIcc_segIndex hx
  have hk := hcurv k
  have hdL : HasDerivAt f (df (P.segLeft k)) (P.segLeft k) := by
    rw [P.segLeft_def]; exact hd k.castSucc
  have hdR : HasDerivAt f (df (P.segRight k)) (P.segRight k) := by
    rw [P.segRight_def]; exact hd k.succ
  rw [pwlLower_def, segPWLLower_def]
  cases hcv : isConvex k
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte, P.segIcc_def] at hk ⊢
    exact intervalSecant_le_of_concaveOn (P.segLeft_lt_segRight k) hk hxk
  · simp only [hcv, ↓reduceIte, P.segIcc_def] at hk ⊢
    exact twoTangentLower_le_of_convexOn hk hdL hdR hxk

/-- Validity of `pwlUpper`: `f x ≤ pwlUpper P f df isConvex x` for all `x ∈ [P.left, P.right]`. -/
theorem le_pwlUpper {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    {x : ℝ} (hx : x ∈ Set.Icc P.left P.right) :
    f x ≤ pwlUpper P f df isConvex x := by
  let k := P.segIndex x
  have hxk : x ∈ Set.Icc (P.segLeft k) (P.segRight k) := by
    rw [← P.segIcc_def]; exact P.mem_segIcc_segIndex hx
  have hk := hcurv k
  have hdL : HasDerivAt f (df (P.segLeft k)) (P.segLeft k) := by
    rw [P.segLeft_def]; exact hd k.castSucc
  have hdR : HasDerivAt f (df (P.segRight k)) (P.segRight k) := by
    rw [P.segRight_def]; exact hd k.succ
  rw [pwlUpper_def, segPWLUpper_def]
  cases hcv : isConvex k
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte, P.segIcc_def] at hk ⊢
    exact le_twoTangentUpper_of_concaveOn hk hdL hdR hxk
  · simp only [hcv, ↓reduceIte, P.segIcc_def] at hk ⊢
    exact le_intervalSecant_of_convexOn (P.segLeft_lt_segRight k) hk hxk

/-- Monotone box-tightness for piecewise-linear envelopes: if `df (P.points i) ≤ 0` at every
breakpoint, then `f P.right ≤ pwlLower ... x ≤ f x ≤ pwlUpper ... x ≤ f P.left`. -/
theorem pwl_boxTightness {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    (hdf_nonpos : ∀ i, df (P.points i) ≤ 0) {x : ℝ} (hx : x ∈ Set.Icc P.left P.right) :
    f P.right ≤ pwlLower P f df isConvex x ∧
      pwlLower P f df isConvex x ≤ f x ∧
      f x ≤ pwlUpper P f df isConvex x ∧
      pwlUpper P f df isConvex x ≤ f P.left := by
  have hseg_tight : ∀ k : Fin P.numSegs, ∀ y ∈ P.segIcc k,
      f (P.segRight k) ≤ segPWLLower P f df isConvex k y ∧
        segPWLLower P f df isConvex k y ≤ f y ∧
        f y ≤ segPWLUpper P f df isConvex k y ∧
        segPWLUpper P f df isConvex k y ≤ f (P.segLeft k) := by
    intro k y hy
    have hk := hcurv k
    rw [P.segIcc_def] at hy
    have hdL : HasDerivAt f (df (P.segLeft k)) (P.segLeft k) := by
      rw [P.segLeft_def]; exact hd k.castSucc
    have hdR : HasDerivAt f (df (P.segRight k)) (P.segRight k) := by
      rw [P.segRight_def]; exact hd k.succ
    have hnonposL : df (P.segLeft k) ≤ 0 := by rw [P.segLeft_def]; exact hdf_nonpos k.castSucc
    have hnonposR : df (P.segRight k) ≤ 0 := by rw [P.segRight_def]; exact hdf_nonpos k.succ
    rw [segPWLLower_def, segPWLUpper_def]
    cases hcv : isConvex k
    · simp only [hcv, Bool.false_eq_true, ↓reduceIte, P.segIcc_def] at hk ⊢
      exact boxTightness_of_concaveOn (P.segLeft_lt_segRight k) hk hdL hdR hnonposL hy
    · simp only [hcv, ↓reduceIte, P.segIcc_def] at hk ⊢
      exact boxTightness_of_convexOn (P.segLeft_lt_segRight k) hk hdL hdR hnonposR hy
  have hstep : ∀ k : Fin P.numSegs, f (P.points k.succ) ≤ f (P.points k.castSucc) := fun k ↦ by
    have ht := hseg_tight k (P.segLeft k)
      (by rw [P.segIcc_def]; exact Set.left_mem_Icc.mpr (P.segLeft_lt_segRight k).le)
    rw [← P.segRight_def k, ← P.segLeft_def k]
    linarith
  have hanti : ∀ i j : Fin (P.numSegs + 1), i ≤ j → f (P.points j) ≤ f (P.points i) := by
    intro i j hij
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    change i ≤ j at hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | @succ j _ ih =>
      exact (hstep ⟨j, by omega⟩).trans (ih (by omega))
  let k := P.segIndex x
  have hxk : x ∈ P.segIcc k := P.mem_segIcc_segIndex hx
  have hk_tight := hseg_tight k x hxk
  have hR : f P.right ≤ f (P.segRight k) := by
    rw [P.right_def, P.segRight_def]
    exact hanti k.succ (Fin.last P.numSegs) (Fin.le_last _)
  have hL : f (P.segLeft k) ≤ f P.left := by
    rw [P.segLeft_def, P.left_def]
    exact hanti 0 k.castSucc (Fin.zero_le _)
  rw [pwlLower_def, pwlUpper_def]
  exact ⟨hR.trans hk_tight.1, hk_tight.2.1, hk_tight.2.2.1, hk_tight.2.2.2.trans hL⟩

/-- Pointwise uniform $O(\Delta(P))$ gap estimate between `pwlUpper` and `pwlLower`. -/
theorem pwlUpper_sub_pwlLower_le {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool} {M : ℝ}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    (hdfM : ∀ i, |df (P.points i)| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc P.left P.right) :
    0 ≤ pwlUpper P f df isConvex x - pwlLower P f df isConvex x ∧
      pwlUpper P f df isConvex x - pwlLower P f df isConvex x ≤ M / 2 * P.meshSize ∧
      M / 2 * P.meshSize ≤ M * P.meshSize := by
  let k := P.segIndex x
  have hxk : x ∈ Set.Icc (P.segLeft k) (P.segRight k) := by
    rw [← P.segIcc_def]; exact P.mem_segIcc_segIndex hx
  have hk := hcurv k
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdfM 0)
  have hdL : HasDerivAt f (df (P.segLeft k)) (P.segLeft k) := by
    rw [P.segLeft_def]; exact hd k.castSucc
  have hdR : HasDerivAt f (df (P.segRight k)) (P.segRight k) := by
    rw [P.segRight_def]; exact hd k.succ
  have hdfML : |df (P.segLeft k)| ≤ M := by rw [P.segLeft_def]; exact hdfM k.castSucc
  have hdfMR : |df (P.segRight k)| ≤ M := by rw [P.segRight_def]; exact hdfM k.succ
  have hgap :
      0 ≤ segPWLUpper P f df isConvex k x - segPWLLower P f df isConvex k x ∧
      segPWLUpper P f df isConvex k x - segPWLLower P f df isConvex k x ≤
        M / 2 * P.segLength k := by
    rw [segPWLUpper_def, segPWLLower_def, BreakpointPartition.segLength_def]
    cases hcv : isConvex k
    · simp only [hcv, Bool.false_eq_true, ↓reduceIte, P.segIcc_def] at hk ⊢
      have h := twoTangentUpper_sub_intervalSecant_le (P.segLeft_lt_segRight k) hk
        hdL hdR hdfML hdfMR hxk
      exact ⟨h.1, h.2.1.trans h.2.2.1⟩
    · simp only [hcv, ↓reduceIte, P.segIcc_def] at hk ⊢
      have h := intervalSecant_sub_twoTangentLower_le (P.segLeft_lt_segRight k) hk
        hdL hdR hdfML hdfMR hxk
      exact ⟨h.1, h.2.1.trans h.2.2.1⟩
  have hmesh : P.segLength k ≤ P.meshSize := P.segLength_le_meshSize k
  have h1 : M / 2 * P.segLength k ≤ M / 2 * P.meshSize :=
    mul_le_mul_of_nonneg_left hmesh (by linarith)
  have h2 : M / 2 * P.meshSize ≤ M * P.meshSize := by
    nlinarith [P.meshSize_pos]
  rw [pwlUpper_def, pwlLower_def]
  exact ⟨hgap.1, hgap.2.trans h1, h2⟩

/-- Uniform supremum gap bound over `[P.left, P.right]`:
`0 ≤ sSup ((fun x ↦ pwlUpper ... x - pwlLower ... x) '' Set.Icc P.left P.right) ≤ (M/2)*Δ(P)`. -/
theorem sSup_pwlUpper_sub_pwlLower_le {P : BreakpointPartition} {f df : ℝ → ℝ}
    {isConvex : Fin P.numSegs → Bool} {M : ℝ}
    (hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i))
    (hcurv : ∀ k, if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f)
    (hdfM : ∀ i, |df (P.points i)| ≤ M) :
    0 ≤ sSup ((fun x ↦ pwlUpper P f df isConvex x - pwlLower P f df isConvex x) ''
        Set.Icc P.left P.right) ∧
      sSup ((fun x ↦ pwlUpper P f df isConvex x - pwlLower P f df isConvex x) ''
        Set.Icc P.left P.right) ≤ M / 2 * P.meshSize ∧
      M / 2 * P.meshSize ≤ M * P.meshSize := by
  have hne : ((fun x ↦ pwlUpper P f df isConvex x - pwlLower P f df isConvex x) ''
      Set.Icc P.left P.right).Nonempty :=
    ⟨_, P.left, Set.left_mem_Icc.mpr P.left_lt_right.le, rfl⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hdfM 0)
  have h0_mem : 0 ≤ pwlUpper P f df isConvex P.left - pwlLower P f df isConvex P.left :=
    (pwlUpper_sub_pwlLower_le hd hcurv hdfM (Set.left_mem_Icc.mpr P.left_lt_right.le)).1
  have hbdd : BddAbove ((fun x ↦ pwlUpper P f df isConvex x - pwlLower P f df isConvex x) ''
      Set.Icc P.left P.right) :=
    ⟨M / 2 * P.meshSize, by rintro _ ⟨x, hx, rfl⟩; exact
      (pwlUpper_sub_pwlLower_le hd hcurv hdfM hx).2.1⟩
  refine ⟨h0_mem.trans (le_csSup hbdd ⟨P.left, Set.left_mem_Icc.mpr P.left_lt_right.le, rfl⟩),
    csSup_le hne ?_, by nlinarith [P.meshSize_pos]⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (pwlUpper_sub_pwlLower_le hd hcurv hdfM hx).2.1

end PiecewiseLinearEnvelopes

/-! ### Big-$M$ Disjunctive Segment Activation -/

section SegmentActivation

/-- Maximum of affine lower pieces `max_{j ∈ s} (a j * x + b j)` over a nonempty finite set `s`. -/
def segMaxAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ) (x : ℝ) : ℝ :=
  s.sup' hs fun j ↦ a j * x + b j

theorem segMaxAffine_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ) (x : ℝ) :
    segMaxAffine s hs a b x = s.sup' hs fun j ↦ a j * x + b j := by
  unfold segMaxAffine; rfl

/-- Minimum of affine upper pieces `min_{j ∈ s} (a j * x + b j)` over a nonempty finite set `s`. -/
def segMinAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ) (x : ℝ) : ℝ :=
  s.inf' hs fun j ↦ a j * x + b j

theorem segMinAffine_def {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ) (x : ℝ) :
    segMinAffine s hs a b x = s.inf' hs fun j ↦ a j * x + b j := by
  unfold segMinAffine; rfl

@[grind =]
theorem segMaxAffine_le_iff {ι : Type*} {s : Finset ι} {hs : s.Nonempty} {a b : ι → ℝ}
    {x y : ℝ} : segMaxAffine s hs a b x ≤ y ↔ ∀ j ∈ s, a j * x + b j ≤ y := by
  rw [segMaxAffine_def]
  exact Finset.sup'_le_iff hs _

@[grind =]
theorem le_segMinAffine_iff {ι : Type*} {s : Finset ι} {hs : s.Nonempty} {a b : ι → ℝ}
    {x y : ℝ} : y ≤ segMinAffine s hs a b x ↔ ∀ j ∈ s, y ≤ a j * x + b j := by
  rw [segMinAffine_def]
  exact Finset.le_inf'_iff hs _

/-- Continuity of `segMaxAffine s hs a b` on `ℝ`. -/
theorem continuous_segMaxAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ) :
    Continuous (segMaxAffine s hs a b) := by
  classical
  have h : ∀ (t : Finset ι) (ht : t.Nonempty),
      Continuous fun x ↦ t.sup' ht fun j ↦ a j * x + b j := by
    intro t
    induction t using Finset.induction with
    | empty => intro ht; simp at ht
    | @insert a₁ s' _ ih =>
      intro ht
      by_cases hne : s'.Nonempty
      · have hfn : (fun x ↦ Finset.sup' (insert a₁ s') ht fun j ↦ a j * x + b j) =
            fun x ↦ max (a a₁ * x + b a₁) (Finset.sup' s' hne fun j ↦ a j * x + b j) := by
          ext x; exact Finset.sup'_insert ..
        rw [hfn]; exact (by fun_prop : Continuous fun x ↦ a a₁ * x + b a₁).max (ih hne)
      · have hs_empty : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hs_empty; simpa using (by fun_prop : Continuous fun x ↦ a a₁ * x + b a₁)
  exact (funext fun x ↦ segMaxAffine_def s hs a b x) ▸ h s hs

/-- Continuity of `segMinAffine s hs a b` on `ℝ`. -/
theorem continuous_segMinAffine {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a b : ι → ℝ) :
    Continuous (segMinAffine s hs a b) := by
  classical
  have h : ∀ (t : Finset ι) (ht : t.Nonempty),
      Continuous fun x ↦ t.inf' ht fun j ↦ a j * x + b j := by
    intro t
    induction t using Finset.induction with
    | empty => intro ht; simp at ht
    | @insert a₁ s' _ ih =>
      intro ht
      by_cases hne : s'.Nonempty
      · have hfn : (fun x ↦ Finset.inf' (insert a₁ s') ht fun j ↦ a j * x + b j) =
            fun x ↦ min (a a₁ * x + b a₁) (Finset.inf' s' hne fun j ↦ a j * x + b j) := by
          ext x; exact Finset.inf'_insert ..
        rw [hfn]; exact (by fun_prop : Continuous fun x ↦ a a₁ * x + b a₁).min (ih hne)
      · have hs_empty : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        subst hs_empty; simpa using (by fun_prop : Continuous fun x ↦ a a₁ * x + b a₁)
  exact (funext fun x ↦ segMinAffine_def s hs a b x) ▸ h s hs

/-- Disjunctive Big-$M$ segment-activation system on a breakpoint partition `P`. -/
def IsSegmentActivationFeasible {ι : Type*} (P : BreakpointPartition)
    (sL sU : Fin P.numSegs → Finset ι) (aL bL aU bU : Fin P.numSegs → ι → ℝ)
    (Mx My x y : ℝ) (z : Fin P.numSegs → ℝ) : Prop :=
  (∀ k, z k = 0 ∨ z k = 1) ∧
  (∑ k, z k = 1) ∧
  (∀ k, P.segLeft k - Mx * (1 - z k) ≤ x ∧ x ≤ P.segRight k + Mx * (1 - z k)) ∧
  (∀ k, ∀ j ∈ sL k, aL k j * x + bL k j - My * (1 - z k) ≤ y) ∧
  (∀ k, ∀ j ∈ sU k, y ≤ aU k j * x + bU k j + My * (1 - z k))

theorem isSegmentActivationFeasible_def {ι : Type*} (P : BreakpointPartition)
    (sL sU : Fin P.numSegs → Finset ι) (aL bL aU bU : Fin P.numSegs → ι → ℝ)
    (Mx My x y : ℝ) (z : Fin P.numSegs → ℝ) :
    IsSegmentActivationFeasible P sL sU aL bL aU bU Mx My x y z ↔
      (∀ k, z k = 0 ∨ z k = 1) ∧
      (∑ k, z k = 1) ∧
      (∀ k, P.segLeft k - Mx * (1 - z k) ≤ x ∧ x ≤ P.segRight k + Mx * (1 - z k)) ∧
      (∀ k, ∀ j ∈ sL k, aL k j * x + bL k j - My * (1 - z k) ≤ y) ∧
      (∀ k, ∀ j ∈ sU k, y ≤ aU k j * x + bU k j + My * (1 - z k)) := by
  unfold IsSegmentActivationFeasible; rfl

@[grind =]
theorem isSegmentActivationFeasible_iff {ι : Type*} (P : BreakpointPartition)
    (sL sU : Fin P.numSegs → Finset ι) (aL bL aU bU : Fin P.numSegs → ι → ℝ)
    (Mx My x y : ℝ) (z : Fin P.numSegs → ℝ) :
    IsSegmentActivationFeasible P sL sU aL bL aU bU Mx My x y z ↔
      (∀ k, z k = 0 ∨ z k = 1) ∧
      (∑ k, z k = 1) ∧
      (∀ k, P.segLeft k - Mx * (1 - z k) ≤ x ∧ x ≤ P.segRight k + Mx * (1 - z k)) ∧
      (∀ k, ∀ j ∈ sL k, aL k j * x + bL k j - My * (1 - z k) ≤ y) ∧
      (∀ k, ∀ j ∈ sU k, y ≤ aU k j * x + bU k j + My * (1 - z k)) := by
  unfold IsSegmentActivationFeasible; rfl

/-- Unconditional soundness of Big-$M$ disjunctive segment activation: for arbitrary
`Mx, My : ℝ`, any feasible `(x, y, z)` activates a unique segment `kStar` with `x ∈ P.segIcc kStar`
and `segMaxAffine ... x ≤ y ≤ segMinAffine ... x`. -/
theorem IsSegmentActivationFeasible.existsUnique_active {ι : Type*} {P : BreakpointPartition}
    {sL sU : Fin P.numSegs → Finset ι} (hsL : ∀ k, (sL k).Nonempty) (hsU : ∀ k, (sU k).Nonempty)
    {aL bL aU bU : Fin P.numSegs → ι → ℝ} {Mx My x y : ℝ} {z : Fin P.numSegs → ℝ}
    (h : IsSegmentActivationFeasible P sL sU aL bL aU bU Mx My x y z) :
    ∃! kStar : Fin P.numSegs,
      z kStar = 1 ∧ (∀ k ≠ kStar, z k = 0) ∧
      x ∈ P.segIcc kStar ∧
      segMaxAffine (sL kStar) (hsL kStar) (aL kStar) (bL kStar) x ≤ y ∧
      y ≤ segMinAffine (sU kStar) (hsU kStar) (aU kStar) (bU kStar) x := by
  obtain ⟨hbin, hsum, hdom, hlb, hub⟩ := h
  have h_ex : ∃ kStar, z kStar = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ k, z k = 0 := fun k ↦ (hbin k).resolve_right (hnone k)
    simp [h0] at hsum
  obtain ⟨kStar, hkStar⟩ := h_ex
  have hothers : ∀ k ≠ kStar, z k = 0 := by
    intro k hne
    rcases hbin k with hk0 | hk1
    · exact hk0
    · exfalso
      have hsub : ({kStar, k} : Finset (Fin P.numSegs)) ⊆ Finset.univ := Finset.subset_univ _
      have hge : (2 : ℝ) ≤ ∑ j ∈ ({kStar, k} : Finset (Fin P.numSegs)), z j := by
        rw [Finset.sum_pair hne.symm, hkStar, hk1]; norm_num
      have hsum_ge : ∑ j ∈ ({kStar, k} : Finset (Fin P.numSegs)), z j ≤ ∑ j, z j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
          rcases hbin j with hj | hj <;> linarith
      linarith
  have hx_mem : x ∈ P.segIcc kStar := by
    obtain ⟨hl, hr⟩ := hdom kStar
    rw [hkStar, sub_self, mul_zero, sub_zero] at hl
    rw [hkStar, sub_self, mul_zero, add_zero] at hr
    rw [P.mem_segIcc_iff]
    exact ⟨hl, hr⟩
  have hylb : segMaxAffine (sL kStar) (hsL kStar) (aL kStar) (bL kStar) x ≤ y := by
    rw [segMaxAffine_le_iff]
    intro j hj
    have h1 := hlb kStar j hj
    rwa [hkStar, sub_self, mul_zero, sub_zero] at h1
  have hyub : y ≤ segMinAffine (sU kStar) (hsU kStar) (aU kStar) (bU kStar) x := by
    rw [le_segMinAffine_iff]
    intro j hj
    have h1 := hub kStar j hj
    rwa [hkStar, sub_self, mul_zero, add_zero] at h1
  refine ⟨kStar, ⟨hkStar, hothers, hx_mem, hylb, hyub⟩, ?_⟩
  intro k hk
  by_contra hne
  linarith [hk.1, hothers k hne]

/-- Sufficient-Big-$M$ completeness of `IsSegmentActivationFeasible`. -/
theorem isSegmentActivationFeasible_of_sufficient_bigM {ι : Type*} {P : BreakpointPartition}
    {sL sU : Fin P.numSegs → Finset ι} (hsL : ∀ k, (sL k).Nonempty) (hsU : ∀ k, (sU k).Nonempty)
    {aL bL aU bU : Fin P.numSegs → ι → ℝ} {Mx My x y : ℝ} {kStar : Fin P.numSegs}
    (hx : x ∈ P.segIcc kStar)
    (hylb : segMaxAffine (sL kStar) (hsL kStar) (aL kStar) (bL kStar) x ≤ y)
    (hyub : y ≤ segMinAffine (sU kStar) (hsU kStar) (aU kStar) (bU kStar) x)
    (hMx : P.right - P.left ≤ Mx)
    (hMyL : ∀ k, segMaxAffine (sL k) (hsL k) (aL k) (bL k) x - y ≤ My)
    (hMyU : ∀ k, y - segMinAffine (sU k) (hsU k) (aU k) (bU k) x ≤ My) :
    let z : Fin P.numSegs → ℝ := fun k ↦ if k = kStar then 1 else 0
    IsSegmentActivationFeasible P sL sU aL bL aU bU Mx My x y z := by
  classical
  intro z
  have hx_box : x ∈ Set.Icc P.left P.right := P.segIcc_subset_Icc kStar hx
  have hx' : P.segLeft kStar ≤ x ∧ x ≤ P.segRight kStar := (P.mem_segIcc_iff kStar x).mp hx
  refine ⟨fun k ↦ by dsimp [z]; split_ifs <;> simp, ?_, fun k ↦ ?_, fun k j hj ↦ ?_,
      fun k j hj ↦ ?_⟩
  · simp [z]
  · by_cases hk : k = kStar
    · subst hk; simp [z, hx'.1, hx'.2]
    · have hsub := P.segIcc_subset_Icc k
      rw [P.segIcc_def] at hsub
      have hkL : P.left ≤ P.segLeft k :=
        (hsub (Set.left_mem_Icc.mpr (P.segLeft_lt_segRight k).le)).1
      have hkR : P.segRight k ≤ P.right :=
        (hsub (Set.right_mem_Icc.mpr (P.segLeft_lt_segRight k).le)).2
      have hseg : P.segLeft k ≤ P.segRight k := (P.segLeft_lt_segRight k).le
      simp only [z, hk, ↓reduceIte, sub_zero, mul_one]
      exact ⟨by linarith [hx_box.1], by linarith [hx_box.2]⟩
  · by_cases hk : k = kStar
    · subst hk; simp only [z, ↓reduceIte, sub_self, mul_zero, sub_zero]
      exact (segMaxAffine_le_iff.mp hylb) j hj
    · simp only [z, hk, ↓reduceIte, sub_zero, mul_one]
      have h1 : aL k j * x + bL k j ≤ segMaxAffine (sL k) (hsL k) (aL k) (bL k) x := by
        rw [segMaxAffine_def]
        exact Finset.le_sup' (fun j' ↦ aL k j' * x + bL k j') hj
      linarith [hMyL k]
  · by_cases hk : k = kStar
    · subst hk; simp only [z, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact (le_segMinAffine_iff.mp hyub) j hj
    · simp only [z, hk, ↓reduceIte, sub_zero, mul_one]
      have h1 : segMinAffine (sU k) (hsU k) (aU k) (bU k) x ≤ aU k j * x + bU k j := by
        rw [segMinAffine_def]
        exact Finset.inf'_le (fun j' ↦ aU k j' * x + bU k j') hj
      linarith [hMyU k]

/-- Uniform-Big-$M$ completeness over `x ∈ [P.left, P.right]` and `y ∈ [yMin, yMax]`. -/
theorem isSegmentActivationFeasible_of_uniform_bigM {ι : Type*} {P : BreakpointPartition}
    {sL sU : Fin P.numSegs → Finset ι} (hsL : ∀ k, (sL k).Nonempty) (hsU : ∀ k, (sU k).Nonempty)
    {aL bL aU bU : Fin P.numSegs → ι → ℝ} {Mx My yMin yMax x y : ℝ} {kStar : Fin P.numSegs}
    (hx : x ∈ P.segIcc kStar) (hy : y ∈ Set.Icc yMin yMax)
    (hylb : segMaxAffine (sL kStar) (hsL kStar) (aL kStar) (bL kStar) x ≤ y)
    (hyub : y ≤ segMinAffine (sU kStar) (hsU kStar) (aU kStar) (bU kStar) x)
    (hMx : P.right - P.left ≤ Mx)
    (hMyL : ∀ k, ∀ ξ ∈ Set.Icc P.left P.right,
      segMaxAffine (sL k) (hsL k) (aL k) (bL k) ξ - yMin ≤ My)
    (hMyU : ∀ k, ∀ ξ ∈ Set.Icc P.left P.right,
      yMax - segMinAffine (sU k) (hsU k) (aU k) (bU k) ξ ≤ My) :
    let z : Fin P.numSegs → ℝ := fun k ↦ if k = kStar then 1 else 0
    IsSegmentActivationFeasible P sL sU aL bL aU bU Mx My x y z :=
  isSegmentActivationFeasible_of_sufficient_bigM hsL hsU hx hylb hyub hMx
    (fun k ↦ by linarith [hy.1, hMyL k x (P.segIcc_subset_Icc kStar hx)])
    (fun k ↦ by linarith [hy.2, hMyU k x (P.segIcc_subset_Icc kStar hx)])

end SegmentActivation

/-! ### Concrete S-Shaped Exponential Witness -/

section Witnesses

private lemma convexOn_s_shape_tail {s : Set ℝ} (hs : Convex ℝ s) (hsub : ∀ x ∈ s, 1 ≤ x) :
    ConvexOn ℝ s (fun x : ℝ ↦ (1 + x) * Real.exp (-x)) := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.exp (-x)
  let df : ℝ → ℝ := fun x ↦ -x * Real.exp (-x)
  let d2f : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp (-x)
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := df) (f'' := d2f) hs
    (by fun_prop : Continuous f).continuousOn
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · exact (((hasDerivAt_id x).const_add 1).mul (hasDerivAt_id x).neg.exp).congr_deriv
      (by simp [df]; ring) |>.hasDerivWithinAt
  · exact ((hasDerivAt_id x).neg.mul (hasDerivAt_id x).neg.exp).congr_deriv
      (by simp [d2f]; ring) |>.hasDerivWithinAt
  · exact mul_nonneg (sub_nonneg.mpr (hsub x (interior_subset hx))) (Real.exp_pos _).le

private lemma concaveOn_s_shape_head :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ (1 + x) * Real.exp (-x)) := by
  let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.exp (-x)
  let df : ℝ → ℝ := fun x ↦ -x * Real.exp (-x)
  let d2f : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp (-x)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := df) (f'' := d2f)
    (convex_Icc 0 1) (by fun_prop : Continuous f).continuousOn
    (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun x hx ↦ ?_)
  · exact (((hasDerivAt_id x).const_add 1).mul (hasDerivAt_id x).neg.exp).congr_deriv
      (by simp [df]; ring) |>.hasDerivWithinAt
  · exact ((hasDerivAt_id x).neg.mul (hasDerivAt_id x).neg.exp).congr_deriv
      (by simp [d2f]; ring) |>.hasDerivWithinAt
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx).2) (Real.exp_pos _).le

/-- Concrete S-shaped exponential witness `f x = (1 + x) * exp (-x)` on `[0, 3]` with uniform
2-segment partition refined at the inflection point `x = 1`, verifying curvature-aware PWL validity,
monotone box-tightness, uniform gap bound, and Big-$M$ segment activation. -/
private theorem envelope_exp_witness :
    let f : ℝ → ℝ := fun x ↦ (1 + x) * Real.exp (-x)
    let df : ℝ → ℝ := fun x ↦ -x * Real.exp (-x)
    let P₀ := BreakpointPartition.uniform 0 3 (by norm_num) 2 (by norm_num)
    let P := P₀.insert 1
      ⟨by rw [BreakpointPartition.uniform_left]; norm_num,
       by rw [BreakpointPartition.uniform_right]; norm_num⟩
    let isConvex : Fin P.numSegs → Bool := fun k ↦ decide (1 ≤ P.segLeft k)
    P.left = 0 ∧ P.right = 3 ∧ P.meshSize ≤ 3 / 2 ∧ (1 : ℝ) ∈ Set.range P.points ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 3,
      f 3 ≤ pwlLower P f df isConvex x ∧ pwlLower P f df isConvex x ≤ f x ∧
      f x ≤ pwlUpper P f df isConvex x ∧ pwlUpper P f df isConvex x ≤ f 0 ∧
      pwlUpper P f df isConvex x - pwlLower P f df isConvex x ≤ (1 / 2 : ℝ) * P.meshSize) ∧
    ∃ (kStar : Fin P.numSegs) (z : Fin P.numSegs → ℝ),
      IsSegmentActivationFeasible P (fun _ ↦ {0}) (fun _ ↦ {0})
        (fun k _ ↦ (f (P.segRight k) - f (P.segLeft k)) / P.segLength k)
        (fun k _ ↦ f (P.segLeft k) -
          ((f (P.segRight k) - f (P.segLeft k)) / P.segLength k) * P.segLeft k)
        (fun _ _ ↦ 0) (fun _ _ ↦ f 0) 3 10 (1 / 2) (f (1 / 2)) z ∧
      z kStar = 1 := by
  intro f df P₀ P isConvex
  have hP₀_left : P₀.left = 0 := BreakpointPartition.uniform_left ..
  have hP₀_right : P₀.right = 3 := BreakpointPartition.uniform_right ..
  have hP_left : P.left = 0 := (BreakpointPartition.insert_left P₀ 1 _).trans hP₀_left
  have hP_right : P.right = 3 := (BreakpointPartition.insert_right P₀ 1 _).trans hP₀_right
  have hP_mesh : P.meshSize ≤ 3 / 2 := by
    have hm := P₀.insert_meshSize_le 1
      ⟨by rw [BreakpointPartition.uniform_left]; norm_num,
       by rw [BreakpointPartition.uniform_right]; norm_num⟩
    have hu : P₀.meshSize = 3 / 2 := by rw [BreakpointPartition.uniform_meshSize]; norm_num
    linarith
  have h1_mem : (1 : ℝ) ∈ Set.range P.points := P₀.mem_points_insert 1 _
  have hd : ∀ i, HasDerivAt f (df (P.points i)) (P.points i) := fun i ↦
    (((hasDerivAt_id (P.points i)).const_add 1).mul
      (hasDerivAt_id (P.points i)).neg.exp).congr_deriv (by simp [df]; ring)
  have hcurv : ∀ k,
      if isConvex k then ConvexOn ℝ (P.segIcc k) f else ConcaveOn ℝ (P.segIcc k) f := by
    intro k
    have hsplit := P₀.insert_segIcc_subset_Icc 1
      ⟨by rw [BreakpointPartition.uniform_left]; norm_num,
       by rw [BreakpointPartition.uniform_right]; norm_num⟩ k
    by_cases hcv : isConvex k = true
    · simp only [hcv, ↓reduceIte, P.segIcc_def]
      have h1_le : 1 ≤ P.segLeft k := by simpa [isConvex] using hcv
      exact convexOn_s_shape_tail (convex_Icc _ _) fun x hx ↦ h1_le.trans hx.1
    · simp only [hcv, Bool.false_eq_true, ↓reduceIte, P.segIcc_def]
      have hlt : P.segLeft k < 1 := by simpa [isConvex] using hcv
      rw [P.segIcc_def] at hsplit
      rcases hsplit with hsub | hsub
      · exact concaveOn_s_shape_head.subset
          (fun y hy ↦ ⟨hP₀_left ▸ (hsub hy).1, (hsub hy).2⟩) (convex_Icc _ _)
      · exfalso; have := hsub (Set.left_mem_Icc.mpr (P.segLeft_lt_segRight k).le)
        linarith [this.1]
  have hdf_nonpos : ∀ i, df (P.points i) ≤ 0 := fun i ↦ by
    have h0 : 0 ≤ P.points i := hP_left ▸ (P.points_mem_Icc i).1
    dsimp [df]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hdfM : ∀ i, |df (P.points i)| ≤ 1 := fun i ↦ by
    rw [abs_of_nonpos (hdf_nonpos i)]
    have heq : -df (P.points i) = P.points i * Real.exp (-P.points i) := by dsimp [df]; ring
    rw [heq]
    calc
      P.points i * Real.exp (-P.points i) ≤ Real.exp (P.points i) * Real.exp (-P.points i) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (P.points i)])
          (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hbounds : ∀ x ∈ Set.Icc (0 : ℝ) 3,
      f 3 ≤ pwlLower P f df isConvex x ∧ pwlLower P f df isConvex x ≤ f x ∧
      f x ≤ pwlUpper P f df isConvex x ∧ pwlUpper P f df isConvex x ≤ f 0 ∧
      pwlUpper P f df isConvex x - pwlLower P f df isConvex x ≤ (1 / 2 : ℝ) * P.meshSize := by
    intro x hx
    have hxP : x ∈ Set.Icc P.left P.right := by rwa [hP_left, hP_right]
    obtain ⟨ht1, ht2, ht3, ht4⟩ := pwl_boxTightness hd hcurv hdf_nonpos hxP
    obtain ⟨-, hg, -⟩ := pwlUpper_sub_pwlLower_le hd hcurv hdfM hxP
    rw [hP_right] at ht1
    rw [hP_left] at ht4
    exact ⟨ht1, ht2, ht3, ht4, by linarith⟩
  let x₀ : ℝ := 1 / 2
  have hx₀P : x₀ ∈ Set.Icc P.left P.right := by
    rw [hP_left, hP_right]; constructor <;> norm_num [x₀]
  let kStar := P.segIndex x₀
  have hx₀_seg : x₀ ∈ P.segIcc kStar := P.mem_segIcc_segIndex hx₀P
  have hkStar_sub := P₀.insert_segIcc_subset_Icc 1
    ⟨by rw [BreakpointPartition.uniform_left]; norm_num,
     by rw [BreakpointPartition.uniform_right]; norm_num⟩ kStar
  have hkStar_head : Set.Icc (P.segLeft kStar) (P.segRight kStar) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [← P.segIcc_def]
    rcases hkStar_sub with h1 | h2
    · exact fun y hy ↦ ⟨hP₀_left ▸ (h1 hy).1, (h1 hy).2⟩
    · exfalso; have := (h2 hx₀_seg).1; norm_num [x₀] at this
  have hconc_k : ConcaveOn ℝ (Set.Icc (P.segLeft kStar) (P.segRight kStar)) f :=
    concaveOn_s_shape_head.subset hkStar_head (convex_Icc _ _)
  let h0ne : ({0} : Finset ℕ).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hsec_eq : segMaxAffine ({0} : Finset ℕ) h0ne
      (fun _ ↦ (f (P.segRight kStar) - f (P.segLeft kStar)) / P.segLength kStar)
      (fun _ ↦ f (P.segLeft kStar) - ((f (P.segRight kStar) - f (P.segLeft kStar)) /
        P.segLength kStar) * P.segLeft kStar) x₀ =
      intervalSecant f (P.segLeft kStar) (P.segRight kStar) x₀ := by
    rw [segMaxAffine_def, Finset.sup'_singleton, intervalSecant_def,
      BreakpointPartition.segLength_def]
    ring
  have hsec_le : intervalSecant f (P.segLeft kStar) (P.segRight kStar) x₀ ≤ f x₀ :=
    intervalSecant_le_of_concaveOn (P.segLeft_lt_segRight kStar) hconc_k
      (by rwa [← P.segIcc_def])
  have hf_le_f0 : ∀ x ∈ Set.Icc (0 : ℝ) 3, f x ≤ f 0 := fun x hx ↦
    (hbounds x hx).2.2.1.trans (hbounds x hx).2.2.2.1
  have h0_le_f : ∀ x ∈ Set.Icc (0 : ℝ) 3, 0 ≤ f x := fun x hx ↦
    mul_nonneg (by linarith [hx.1]) (Real.exp_pos _).le
  have hf0_lt : f 0 = 1 := by simp [f]
  have hfeas := isSegmentActivationFeasible_of_sufficient_bigM
    (P := P) (sL := fun _ ↦ {0}) (sU := fun _ ↦ {0})
    (fun _ ↦ h0ne) (fun _ ↦ h0ne)
    (aL := fun k _ ↦ (f (P.segRight k) - f (P.segLeft k)) / P.segLength k)
    (bL := fun k _ ↦ f (P.segLeft k) - ((f (P.segRight k) - f (P.segLeft k)) /
      P.segLength k) * P.segLeft k)
    (aU := fun _ _ ↦ 0) (bU := fun _ _ ↦ f 0) (Mx := 3) (My := 10)
    (x := x₀) (y := f x₀) hx₀_seg (hsec_eq ▸ hsec_le)
    (by
      rw [segMinAffine_def, Finset.inf'_singleton, zero_mul, zero_add]
      exact hf_le_f0 x₀ ⟨by norm_num [x₀], by norm_num [x₀]⟩)
    (by rw [hP_left, hP_right]; norm_num)
    (fun k ↦ by
      rw [segMaxAffine_def, Finset.sup'_singleton]
      have hk_sub := P.segIcc_subset_Icc k
      rw [P.segIcc_def, hP_left, hP_right] at hk_sub
      have hLk : P.segLeft k ∈ Set.Icc (0 : ℝ) 3 :=
        hk_sub (Set.left_mem_Icc.mpr (P.segLeft_lt_segRight k).le)
      have hRk : P.segRight k ∈ Set.Icc (0 : ℝ) 3 :=
        hk_sub (Set.right_mem_Icc.mpr (P.segLeft_lt_segRight k).le)
      have hfL0 : 0 ≤ f (P.segLeft k) ∧ f (P.segLeft k) ≤ 1 :=
        ⟨h0_le_f _ hLk, hf0_lt ▸ hf_le_f0 _ hLk⟩
      have hfx0 : 0 ≤ f x₀ := h0_le_f x₀ ⟨by norm_num [x₀], by norm_num [x₀]⟩
      have h_mv : |f (P.segRight k) - f (P.segLeft k)| ≤ 1 * |P.segRight k - P.segLeft k| := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := f) (f' := df) (C := 1) (s := Set.Icc (0 : ℝ) 3) ?_ ?_ (convex_Icc 0 3) hLk hRk
        · intro x _
          exact (((hasDerivAt_id x).const_add 1).mul
            (hasDerivAt_id x).neg.exp).congr_deriv (by simp [df]; ring) |>.hasDerivWithinAt
        · intro x hx
          rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1])
            (Real.exp_pos _).le)]
          have hneg : -df x = x * Real.exp (-x) := by dsimp [df]; ring
          rw [hneg]
          calc
            x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlen_pos : 0 < P.segLength k := P.segLength_pos k
      have hslope_abs : |(f (P.segRight k) - f (P.segLeft k)) / P.segLength k| ≤ 1 := by
        rw [abs_div, abs_of_pos hlen_pos, div_le_one hlen_pos]
        rw [one_mul, abs_of_pos (sub_pos.mpr (P.segLeft_lt_segRight k)),
          ← BreakpointPartition.segLength_def] at h_mv
        exact h_mv
      have hx_le : |x₀ - P.segLeft k| ≤ 3 := abs_le.mpr
        ⟨by linarith [hLk.2, show (0 : ℝ) ≤ x₀ by norm_num [x₀]],
         by linarith [hLk.1, show x₀ ≤ 3 by norm_num [x₀]]⟩
      have hprod : |((f (P.segRight k) - f (P.segLeft k)) / P.segLength k) *
          (x₀ - P.segLeft k)| ≤ 3 := by
        rw [abs_mul]
        exact (mul_le_mul hslope_abs hx_le (abs_nonneg _) zero_le_one).trans_eq (one_mul 3)
      have hprod_le := (le_abs_self _).trans hprod
      linarith [hfL0.2, hfx0])
    (fun _ ↦ by
      rw [segMinAffine_def, Finset.inf'_singleton, zero_mul, zero_add]
      have hfx0 : f x₀ ≤ f 0 := hf_le_f0 x₀ ⟨by norm_num [x₀], by norm_num [x₀]⟩
      linarith [hfx0, hf0_lt])
  exact ⟨hP_left, hP_right, hP_mesh, h1_mem, hbounds, kStar, _, hfeas, by simp⟩

end Witnesses

end PaperLib.Optimization

end
