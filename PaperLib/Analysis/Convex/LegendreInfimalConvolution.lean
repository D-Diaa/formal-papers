module

public import PaperLib.Dynamics.AubryMather.Legendre
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finite-Family Convex Duality, Perspective Scaling, and Infimal Convolution

This module extends the single-fiber `C²` Legendre–Fenchel duality theory of
`PaperLib.Dynamics.AubryMather.Legendre` to positive scaling, finite positive linear
combinations, real-valued binary and finite-family infimal convolutions, and exact primal-dual
gradient and minimizer identities on finite-dimensional real inner product spaces.

Specifically, on a real normed or inner product space `E`:

- **Stability under positive scaling and finite positive sums**:
  `Dynamics.IsLocallyUniformlyConvex` and `Dynamics.IsSuperlinear` are preserved by positive
  scalar multiplication (`const_mul`), binary addition (`add`), and nonempty finite positive
  linear combinations (`isLocallyUniformlyConvex_sum`, `isSuperlinear_sum`). Consequently, the
  Fenchel conjugate of a nonempty finite positive linear combination of locally uniformly convex
  superlinear functions is `C²`, locally uniformly convex, superlinear, and satisfies exact
  biconjugacy.
- **Perspective scaling and gradient calculus**:
  For `c > 0`, `fenchelDual (fun x ↦ c * g x) y = c * fenchelDual g (c⁻¹ • y)`, the Legendre
  inverse scales as `legendreInv (fun x ↦ c * g x) y = legendreInv g (c⁻¹ • y)`, and the
  perspective map `z ↦ c * h (c⁻¹ • z)` has gradient `gradient h (c⁻¹ • y)`. We also record the
  bridge between `Dynamics.fenchelDual` and `TauCeti.fenchelConjugate`.
- **Real-valued binary and finite-family infimal convolutions**:
  We define `Dynamics.realInfConv` and `Dynamics.finsetInfConv` with full unfolding,
  commutativity, singleton, and pair-reduction APIs, and prove exact duality
  `(∑ j ∈ s, w j * f j ·)^* = finsetInfConv s (fun j q ↦ w j * (f j)^* ((w j)⁻¹ • q))`
  (and the unweighted binary and finite-family special cases), together with exact attainment,
  strict uniqueness of the minimizing decomposition `q_* j = w j • gradient (f j) v_*`, and the
  gradient equality `∇ (h₁ ⊞ ⋯ ⊞ hₖ)(y) = ∇ hⱼ(q_* j)` for every `j ∈ s`.
- **Witnesses and sharpness counterexample**:
  We provide nontrivial positive witnesses on every nontrivial finite-dimensional inner product
  space and prove that `x ↦ x ^ 4 / 4` on `ℝ` is `C^∞`, strictly convex, and superlinear, yet
  not locally uniformly convex and has Fenchel dual failing `ContDiff ℝ 2` at `0`.

## Main declarations

- `Dynamics.IsLocallyUniformlyConvex.const_mul`, `Dynamics.IsSuperlinear.const_mul`,
  `Dynamics.IsLocallyUniformlyConvex.add`, `Dynamics.IsSuperlinear.add`,
  `Dynamics.isLocallyUniformlyConvex_sum`, `Dynamics.isSuperlinear_sum`,
  `Dynamics.isLocallyUniformlyConvex_finset_sum`, `Dynamics.isSuperlinear_finset_sum`:
  closure under positive scaling and nonempty finite sums.
- `Dynamics.fenchelDual_const_mul`, `Dynamics.legendreInv_const_mul`,
  `Dynamics.gradient_perspective`, `Dynamics.coe_fenchelDual_eq_fenchelConjugate`:
  perspective scaling and conjugate bridge.
- `Dynamics.realInfConv`, `Dynamics.finsetInfConv`: real-valued binary and finite-family infimal
  convolutions with `@[simp, grind =]` APIs.
- `Dynamics.fenchelDual_sum_eq_finsetInfConv`, `Dynamics.finsetInfConv_weighted_eq_iff`,
  `Dynamics.gradient_fenchelDual_sum_eq_gradient_dual`,
  `Dynamics.fenchelDual_finset_sum_eq_finsetInfConv`,
  `Dynamics.finsetInfConv_exact_and_unique`, `Dynamics.fenchelDual_add_eq_realInfConv`,
  `Dynamics.realInfConv_exact_and_unique`: finite-family and binary convex duality, unique
  minimizer characterization, and gradient equality.
- `Dynamics.exists_finsetInfConv_nondegenerate_witness`,
  `Dynamics.not_contDiff_two_fenchelDual_quartic`: non-vacuity and sharpness witnesses under
  standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Dynamics

open ContinuousLinearMap InnerProductSpace Topology
open scoped Pointwise RealInnerProductSpace

/-! ### Positive scaling and finite sums of locally uniformly convex superlinear functions -/

section ScalingAndSums

section LocallyUniformlyConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scalar multiplication preserves local uniform convexity. -/
theorem IsLocallyUniformlyConvex.const_mul {f : E → ℝ} (hf : IsLocallyUniformlyConvex f)
    {c : ℝ} (hc : 0 < c) : IsLocallyUniformlyConvex (fun x ↦ c * f x) := by
  refine ⟨contDiff_const.mul hf.contDiff, fun R hR ↦ ?_⟩
  obtain ⟨α, hα, hbound⟩ := hf.exists_hessian_bound hR
  refine ⟨c * α, mul_pos hc hα, fun p h hp ↦ ?_⟩
  have hf_at : ContDiffAt ℝ (2 : ℕ) f p := (hf.contDiff.of_le (by norm_num)).contDiffAt
  have hsmul : iteratedFDeriv ℝ 2 (fun x ↦ c * f x) p = c • iteratedFDeriv ℝ 2 f p := by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := c) hf_at
  rw [hsmul, smul_apply, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound p h hp) hc.le

/-- The sum of two locally uniformly convex functions is locally uniformly convex. -/
theorem IsLocallyUniformlyConvex.add {f g : E → ℝ} (hf : IsLocallyUniformlyConvex f)
    (hg : IsLocallyUniformlyConvex g) : IsLocallyUniformlyConvex (fun x ↦ f x + g x) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun R hR ↦ ?_⟩
  obtain ⟨α₁, hα₁, hb₁⟩ := hf.exists_hessian_bound hR
  obtain ⟨α₂, hα₂, hb₂⟩ := hg.exists_hessian_bound hR
  refine ⟨α₁ + α₂, add_pos hα₁ hα₂, fun p h hp ↦ ?_⟩
  have hf2 : ContDiff ℝ (2 : ℕ) f := hf.contDiff.of_le (by norm_num)
  have hg2 : ContDiff ℝ (2 : ℕ) g := hg.contDiff.of_le (by norm_num)
  have hadd : iteratedFDeriv ℝ 2 (fun x ↦ f x + g x) p =
      iteratedFDeriv ℝ 2 f p + iteratedFDeriv ℝ 2 g p :=
    congrFun (iteratedFDeriv_add hf2 hg2) p
  rw [hadd, add_apply, add_mul]
  exact add_le_add (hb₁ p h hp) (hb₂ p h hp)

/-- Any nonempty finite positive linear combination of locally uniformly convex functions is
locally uniformly convex. -/
theorem isLocallyUniformlyConvex_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} {f : ι → E → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hf : ∀ j ∈ s, IsLocallyUniformlyConvex (f j)) :
    IsLocallyUniformlyConvex (fun x ↦ ∑ j ∈ s, w j * f j x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sum_singleton]
    exact (hf a (Finset.mem_singleton_self a)).const_mul (hw a (Finset.mem_singleton_self a))
  | cons a t hat ht ih =>
    have hcons := fun x ↦ Finset.sum_cons (f := fun j ↦ w j * f j x) hat
    simp_rw [hcons]
    have ha := (hf a (Finset.mem_cons_self a t)).const_mul (hw a (Finset.mem_cons_self a t))
    have ht' := ih (fun j hj ↦ hw j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
    exact ha.add ht'

/-- Any nonempty finite sum of locally uniformly convex functions is locally uniformly convex. -/
theorem isLocallyUniformlyConvex_finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ j ∈ s, IsLocallyUniformlyConvex (f j)) :
    IsLocallyUniformlyConvex (fun x ↦ ∑ j ∈ s, f j x) := by
  simpa only [one_mul] using
    isLocallyUniformlyConvex_sum hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) hf

end LocallyUniformlyConvex

section Superlinear

variable {E : Type*} [NormedAddCommGroup E]

/-- Positive scalar multiplication preserves superlinearity. -/
theorem IsSuperlinear.const_mul {f : E → ℝ} (hf : IsSuperlinear f) {c : ℝ} (hc : 0 < c) :
    IsSuperlinear (fun x ↦ c * f x) := fun M ↦ by
  obtain ⟨R, hR, htail⟩ := hf (M / c)
  refine ⟨R, hR, fun p hp ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (htail p hp) hc.le
  have hmul : c * (M / c * ‖p‖) = M * ‖p‖ := by field_simp [hc.ne']
  linarith

/-- The sum of two superlinear functions is superlinear. -/
theorem IsSuperlinear.add {f g : E → ℝ} (hf : IsSuperlinear f) (hg : IsSuperlinear g) :
    IsSuperlinear (fun x ↦ f x + g x) := fun M ↦ by
  obtain ⟨R₁, hR₁, ht₁⟩ := hf (M / 2)
  obtain ⟨R₂, hR₂, ht₂⟩ := hg (M / 2)
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁ (le_max_left _ _), fun p hp ↦ ?_⟩
  have h₁ := ht₁ p (le_trans (le_max_left _ _) hp)
  have h₂ := ht₂ p (le_trans (le_max_right _ _) hp)
  linarith

/-- Any nonempty finite positive linear combination of superlinear functions is superlinear. -/
theorem isSuperlinear_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} {f : ι → E → ℝ} (hw : ∀ j ∈ s, 0 < w j) (hf : ∀ j ∈ s, IsSuperlinear (f j)) :
    IsSuperlinear (fun x ↦ ∑ j ∈ s, w j * f j x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sum_singleton]
    exact (hf a (Finset.mem_singleton_self a)).const_mul (hw a (Finset.mem_singleton_self a))
  | cons a t hat ht ih =>
    have hcons := fun x ↦ Finset.sum_cons (f := fun j ↦ w j * f j x) hat
    simp_rw [hcons]
    have ha := (hf a (Finset.mem_cons_self a t)).const_mul (hw a (Finset.mem_cons_self a t))
    have ht' := ih (fun j hj ↦ hw j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
    exact ha.add ht'

/-- Any nonempty finite sum of superlinear functions is superlinear. -/
theorem isSuperlinear_finset_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → E → ℝ} (hf : ∀ j ∈ s, IsSuperlinear (f j)) :
    IsSuperlinear (fun x ↦ ∑ j ∈ s, f j x) := by
  simpa only [one_mul] using
    isSuperlinear_sum hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos) hf

end Superlinear

section WeightedDualRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Fenchel conjugate of a nonempty finite positive linear combination of locally uniformly
convex superlinear functions is `C²`. -/
theorem contDiff_fenchelDual_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} {f : ι → E → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j))
    (hf_sup : ∀ j ∈ s, IsSuperlinear (f j)) :
    ContDiff ℝ 2 (fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x)) :=
  contDiff_fenchelDual (isLocallyUniformlyConvex_sum hs hw hf_conv)
    (isSuperlinear_sum hs hw hf_sup)

/-- The Fenchel conjugate of a nonempty finite positive linear combination of locally uniformly
convex superlinear functions is locally uniformly convex. -/
theorem isLocallyUniformlyConvex_fenchelDual_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} {f : ι → E → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j))
    (hf_sup : ∀ j ∈ s, IsSuperlinear (f j)) :
    IsLocallyUniformlyConvex (fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x)) :=
  isLocallyUniformlyConvex_fenchelDual (isLocallyUniformlyConvex_sum hs hw hf_conv)
    (isSuperlinear_sum hs hw hf_sup)

/-- The Fenchel conjugate of a nonempty finite positive linear combination of locally uniformly
convex superlinear functions is superlinear. -/
theorem isSuperlinear_fenchelDual_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} {f : ι → E → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j))
    (hf_sup : ∀ j ∈ s, IsSuperlinear (f j)) :
    IsSuperlinear (fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x)) :=
  isSuperlinear_fenchelDual (isLocallyUniformlyConvex_sum hs hw hf_conv)
    (isSuperlinear_sum hs hw hf_sup)

/-- Exact biconjugacy for a nonempty finite positive linear combination of locally uniformly convex
superlinear functions. -/
theorem fenchelDual_fenchelDual_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {w : ι → ℝ} {f : ι → E → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    (hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j))
    (hf_sup : ∀ j ∈ s, IsSuperlinear (f j)) :
    fenchelDual (fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x)) = fun x ↦ ∑ j ∈ s, w j * f j x :=
  fenchelDual_fenchelDual (isLocallyUniformlyConvex_sum hs hw hf_conv)
    (isSuperlinear_sum hs hw hf_sup)

end WeightedDualRegularity

end ScalingAndSums

/-! ### Perspective scaling, gradient calculus, and conjugate bridge -/

section PerspectiveAndCalculus

section GradientCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of a constant scalar multiple. -/
theorem gradient_const_mul {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (c : ℝ) :
    gradient (fun z ↦ c * f z) x = c • gradient f x := by
  have hfd : HasFDerivAt (fun z ↦ c * f z) (toDual ℝ E (c • gradient f x)) x := by
    simpa only [map_smul] using hf.hasGradientAt.hasFDerivAt.const_mul c
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Gradient of the sum of two differentiable functions. -/
theorem gradient_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ f z + g z) x = gradient f x + gradient g x := by
  have hfd : HasFDerivAt (fun z ↦ f z + g z) (toDual ℝ E (gradient f x + gradient g x)) x := by
    simpa only [map_add] using hf.hasGradientAt.hasFDerivAt.fun_add hg.hasGradientAt.hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Gradient of a finite sum of differentiable functions. -/
theorem gradient_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    gradient (fun z ↦ ∑ j ∈ s, f j z) x = ∑ j ∈ s, gradient (f j) x := by
  have hfd : HasFDerivAt (fun z ↦ ∑ j ∈ s, f j z) (toDual ℝ E (∑ j ∈ s, gradient (f j) x)) x := by
    simpa only [map_sum] using HasFDerivAt.fun_sum fun j hj ↦ (hf j hj).hasGradientAt.hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

/-- Gradient of the perspective function `z ↦ c * h (c⁻¹ • z)` for `c > 0`:
`gradient (fun z ↦ c * h (c⁻¹ • z)) y = gradient h (c⁻¹ • y)`. -/
theorem gradient_perspective {h : E → ℝ} {c : ℝ} (hc : 0 < c) {y : E}
    (hh : DifferentiableAt ℝ h (c⁻¹ • y)) :
    gradient (fun z ↦ c * h (c⁻¹ • z)) y = gradient h (c⁻¹ • y) := by
  have hlin : HasFDerivAt (fun z : E ↦ c⁻¹ • z) (c⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_smul c⁻¹
  have hcomp : HasFDerivAt (fun z ↦ h (c⁻¹ • z))
      (c⁻¹ • toDual ℝ E (gradient h (c⁻¹ • y))) y := by
    refine (hh.hasGradientAt.hasFDerivAt.comp y hlin).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have hmul : HasFDerivAt (fun z ↦ c * h (c⁻¹ • z)) (toDual ℝ E (gradient h (c⁻¹ • y))) y := by
    simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using hcomp.const_mul c
  exact (hasGradientAt_iff_hasFDerivAt.mpr hmul).gradient

end GradientCalculus

section PerspectiveDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Perspective scaling of the Fenchel conjugate:** for `c > 0`,
`fenchelDual (fun x ↦ c * g x) y = c * fenchelDual g (c⁻¹ • y)`. -/
theorem fenchelDual_const_mul (g : E → ℝ) {c : ℝ} (hc : 0 < c) (y : E) :
    fenchelDual (fun x ↦ c * g x) y = c * fenchelDual g (c⁻¹ • y) := by
  rw [fenchelDual_apply, fenchelDual_apply]
  have hset : (Set.range fun p : E ↦ ⟪p, y⟫_ℝ - c * g p) =
      c • Set.range fun p : E ↦ ⟪p, c⁻¹ • y⟫_ℝ - g p := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟪p, c⁻¹ • y⟫_ℝ - g p, ⟨p, rfl⟩, ?_⟩
      rw [real_inner_smul_right, mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨p, ?_⟩
      rw [real_inner_smul_right, mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hset, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

/-- **Bridge between `Dynamics.fenchelDual` and `TauCeti.fenchelConjugate`** when the Fenchel
range is bounded above. -/
theorem coe_fenchelDual_eq_fenchelConjugate_of_bddAbove {f : E → ℝ} {v : E}
    (hbdd : BddAbove (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p)) :
    (fenchelDual f v : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (f p : EReal)) v := by
  rw [fenchelDual_apply]
  refine le_antisymm ?_ (TauCeti.fenchelConjugate_le (innerₗ E) fun p ↦ ?_)
  · refine (EReal.le_of_forall_lt_iff_le
        (x := TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (f p : EReal)) v)
        (y := ((sSup (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p) : ℝ) : EReal))).1 fun r hr ↦ ?_
    rw [EReal.coe_le_coe_iff]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun x ↦ (f x : EReal)) p v
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
    exact EReal.coe_le_coe_iff.1 (hsub.trans hr.le)
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact le_csSup hbdd ⟨p, rfl⟩

/-- **Bridge between `Dynamics.fenchelDual` and `TauCeti.fenchelConjugate`** for a continuous
superlinear function on a finite-dimensional real inner product space. -/
theorem coe_fenchelDual_eq_fenchelConjugate [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf_cont : Continuous f) (hf_sup : IsSuperlinear f) (v : E) :
    (fenchelDual f v : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (f p : EReal)) v :=
  coe_fenchelDual_eq_fenchelConjugate_of_bddAbove (bddAbove_fenchelDual_range hf_cont hf_sup v)

end PerspectiveDual

section PerspectiveFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Scaling law for the Legendre inverse: for `c > 0`,
`legendreInv (fun x ↦ c * f x) y = legendreInv f (c⁻¹ • y)`. -/
theorem legendreInv_const_mul {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) {c : ℝ} (hc : 0 < c) (y : E) :
    legendreInv (fun x ↦ c * f x) y = legendreInv f (c⁻¹ • y) := by
  rw [legendreInv_eq_iff (hf_conv.const_mul hc) (hf_sup.const_mul hc)]
  have hdiff : DifferentiableAt ℝ f (legendreInv f (c⁻¹ • y)) :=
    (hf_conv.contDiff.differentiable (by norm_num)) _
  rw [gradient_const_mul hdiff c, gradient_legendreInv hf_conv hf_sup (c⁻¹ • y),
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end PerspectiveFiniteDim

end PerspectiveAndCalculus

/-! ### Real-valued binary and finite-family infimal convolutions -/

section RealInfConvDefs

/-- Real-valued **binary infimal convolution** `(f ⊞ g)(x) = inf_{z ∈ E} (f z + g (x - z))`. -/
noncomputable def realInfConv {E : Type*} [Sub E] (f g : E → ℝ) (x : E) : ℝ :=
  sInf (Set.range fun z : E ↦ f z + g (x - z))

/-- Definitional function equality for `Dynamics.realInfConv`. -/
theorem realInfConv_def {E : Type*} [Sub E] (f g : E → ℝ) :
    realInfConv f g = fun x ↦ sInf (Set.range fun z : E ↦ f z + g (x - z)) := by rfl

/-- Pointwise evaluation of `Dynamics.realInfConv`. -/
@[simp, grind =]
theorem realInfConv_apply {E : Type*} [Sub E] (f g : E → ℝ) (x : E) :
    realInfConv f g x = sInf (Set.range fun z : E ↦ f z + g (x - z)) := by rfl

/-- Real-valued **finite-family infimal convolution** over a finset `s`:
`finsetInfConv s f x = inf { ∑ j ∈ s, f j (q j) | ∑ j ∈ s, q j = x }`. -/
noncomputable def finsetInfConv {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (f : ι → E → ℝ) (x : E) : ℝ :=
  sInf {r : ℝ | ∃ q : ι → E, (∑ j ∈ s, q j) = x ∧ r = ∑ j ∈ s, f j (q j)}

/-- Definitional function equality for `Dynamics.finsetInfConv`. -/
theorem finsetInfConv_def {ι E : Type*} [AddCommMonoid E] (s : Finset ι) (f : ι → E → ℝ) :
    finsetInfConv s f =
      fun x ↦ sInf {r : ℝ | ∃ q : ι → E, (∑ j ∈ s, q j) = x ∧ r = ∑ j ∈ s, f j (q j)} := by rfl

/-- Pointwise evaluation of `Dynamics.finsetInfConv`. -/
@[simp, grind =]
theorem finsetInfConv_apply {ι E : Type*} [AddCommMonoid E] (s : Finset ι)
    (f : ι → E → ℝ) (x : E) :
    finsetInfConv s f x =
      sInf {r : ℝ | ∃ q : ι → E, (∑ j ∈ s, q j) = x ∧ r = ∑ j ∈ s, f j (q j)} := by rfl

/-- Upper bound for `realInfConv` when the infimal convolution range is bounded below. -/
theorem realInfConv_le {E : Type*} [Sub E] {f g : E → ℝ} {x : E}
    (hbdd : BddBelow (Set.range fun z : E ↦ f z + g (x - z))) (z : E) :
    realInfConv f g x ≤ f z + g (x - z) :=
  csInf_le hbdd ⟨z, rfl⟩

/-- Lower bound criterion for `realInfConv` on a nonempty carrier. -/
theorem le_realInfConv {E : Type*} [Sub E] [Nonempty E] {f g : E → ℝ} {x : E} {c : ℝ}
    (h : ∀ z : E, c ≤ f z + g (x - z)) : c ≤ realInfConv f g x :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact h z)

/-- Lower bound characterization for `realInfConv` under a `BddBelow` guard. -/
theorem le_realInfConv_iff {E : Type*} [Sub E] [Nonempty E] {f g : E → ℝ} {x : E} {c : ℝ}
    (hbdd : BddBelow (Set.range fun z : E ↦ f z + g (x - z))) :
    c ≤ realInfConv f g x ↔ ∀ z : E, c ≤ f z + g (x - z) :=
  ⟨fun hc z ↦ hc.trans (realInfConv_le hbdd z), le_realInfConv⟩

/-- Pointwise commutativity of `realInfConv`. -/
theorem realInfConv_comm_apply {E : Type*} [AddCommGroup E] (f g : E → ℝ) (x : E) :
    realInfConv f g x = realInfConv g f x := by
  rw [realInfConv_apply, realInfConv_apply]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨x - z, by rw [sub_sub_cancel, add_comm]⟩
  · rintro ⟨w, rfl⟩; exact ⟨x - w, by rw [sub_sub_cancel, add_comm]⟩

/-- Commutativity of `realInfConv`. -/
theorem realInfConv_comm {E : Type*} [AddCommGroup E] (f g : E → ℝ) :
    realInfConv f g = realInfConv g f :=
  funext (realInfConv_comm_apply f g)

/-- Upper bound for `finsetInfConv` when the feasible value set is bounded below. -/
theorem finsetInfConv_le {ι E : Type*} [AddCommMonoid E] {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hbdd : BddBelow {r : ℝ | ∃ q : ι → E, (∑ j ∈ s, q j) = x ∧ r = ∑ j ∈ s, f j (q j)})
    {q : ι → E} (hq : (∑ j ∈ s, q j) = x) :
    finsetInfConv s f x ≤ ∑ j ∈ s, f j (q j) :=
  csInf_le hbdd ⟨q, hq, rfl⟩

/-- Lower bound criterion for `finsetInfConv` given a feasible decomposition `∑ j ∈ s, q j = x`. -/
theorem le_finsetInfConv {ι E : Type*} [AddCommMonoid E] {s : Finset ι} {f : ι → E → ℝ} {x : E}
    {c : ℝ} (hne : ∃ q : ι → E, (∑ j ∈ s, q j) = x)
    (h : ∀ q : ι → E, (∑ j ∈ s, q j) = x → c ≤ ∑ j ∈ s, f j (q j)) :
    c ≤ finsetInfConv s f x := by
  obtain ⟨q₀, hq₀⟩ := hne
  refine le_csInf ⟨∑ j ∈ s, f j (q₀ j), q₀, hq₀, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- Singleton evaluation of `finsetInfConv`. -/
theorem finsetInfConv_singleton {ι E : Type*} [AddCommMonoid E] (a : ι)
    (f : ι → E → ℝ) (x : E) : finsetInfConv {a} f x = f a x := by
  rw [finsetInfConv_apply]
  have hset : {r : ℝ | ∃ q : ι → E, (∑ j ∈ ({a} : Finset ι), q j) = x ∧
      r = ∑ j ∈ ({a} : Finset ι), f j (q j)} = {f a x} := by
    ext r
    simp only [Finset.sum_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩; rw [hq]
    · intro hr; exact ⟨fun _ ↦ x, rfl, hr⟩
  rw [hset, csInf_singleton]

/-- On any pair `{a, b}` with `a ≠ b`, `finsetInfConv {a, b} f x` equals
`realInfConv (f a) (f b) x`. -/
theorem finsetInfConv_pair {ι E : Type*} [DecidableEq ι] [AddCommGroup E] {a b : ι}
    (hab : a ≠ b) (f : ι → E → ℝ) (x : E) :
    finsetInfConv {a, b} f x = realInfConv (f a) (f b) x := by
  rw [finsetInfConv_apply, realInfConv_apply]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_range, Finset.sum_pair hab]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q a, ?_⟩
    rw [show q b = x - q a from eq_sub_of_add_eq' hq]
  · rintro ⟨z, rfl⟩
    refine ⟨fun j ↦ if j = a then z else if j = b then x - z else 0, ?_, ?_⟩
    · simp [hab.symm]
    · simp [hab.symm]

end RealInfConvDefs

/-! ### Finite-family convex duality, attainment, uniqueness, and gradient equality -/

section FiniteFamilyDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Weighted

variable {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
  {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
  {f : ι → E → ℝ} (hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j))
  (hf_sup : ∀ j ∈ s, IsSuperlinear (f j))

include hs hw hf_conv hf_sup in
/-- The optimal decomposition `q_* j = w j • gradient (f j) (legendreInv F y)` sums to `y`. -/
theorem sum_weighted_gradient_legendreInv_eq (y : E) :
    ∑ j ∈ s, w j • gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, w k * f k x) y) = y := by
  let F : E → ℝ := fun x ↦ ∑ k ∈ s, w k * f k x
  have hF_conv := isLocallyUniformlyConvex_sum hs hw hf_conv
  have hF_sup := isSuperlinear_sum hs hw hf_sup
  have hdiff : ∀ j ∈ s, DifferentiableAt ℝ (fun x ↦ w j * f j x) (legendreInv F y) := fun j hj ↦
    ((hf_conv j hj).contDiff.differentiable (by norm_num) _).const_mul (w j)
  have hgrad_sum : gradient F (legendreInv F y) =
      ∑ j ∈ s, w j • gradient (f j) (legendreInv F y) := by
    rw [show F = fun x ↦ ∑ j ∈ s, (fun z ↦ w j * f j z) x from rfl, gradient_sum hdiff]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact gradient_const_mul ((hf_conv j hj).contDiff.differentiable (by norm_num) _) (w j)
  rw [← hgrad_sum]
  exact gradient_legendreInv hF_conv hF_sup y

include hs hw hf_conv hf_sup in
/-- Weak duality lower bound for any decomposition `∑ j ∈ s, q j = y`. -/
theorem fenchelDual_sum_le_weighted_sum (y : E) {q : ι → E} (hq : ∑ j ∈ s, q j = y) :
    fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x) y ≤
      ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j) := by
  let F : E → ℝ := fun x ↦ ∑ j ∈ s, w j * f j x
  have hF_conv := isLocallyUniformlyConvex_sum hs hw hf_conv
  have hF_sup := isSuperlinear_sum hs hw hf_sup
  set v : E := legendreInv F y
  rw [fenchelDual_eq_inner_sub hF_conv hF_sup y]
  change ⟪v, y⟫_ℝ - ∑ j ∈ s, w j * f j v ≤ ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j)
  rw [← hq, inner_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hfy := inner_le_add_fenchelDual (hf_conv j hj) (hf_sup j hj) v ((w j)⁻¹ • q j)
  have hmul := mul_le_mul_of_nonneg_left hfy (hw j hj).le
  rw [real_inner_smul_right, mul_add, ← mul_assoc, mul_inv_cancel₀ (hw j hj).ne', one_mul] at hmul
  linarith

include hs hw hf_conv hf_sup in
/-- Exact attainment at the canonical decomposition
`q_* j = w j • gradient (f j) (legendreInv F y)`. -/
theorem fenchelDual_sum_eq_weighted_sum (y : E) :
    fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x) y =
      ∑ j ∈ s, w j * fenchelDual (f j)
        ((w j)⁻¹ • (w j • gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, w k * f k x) y))) := by
  let F : E → ℝ := fun x ↦ ∑ k ∈ s, w k * f k x
  have hF_conv := isLocallyUniformlyConvex_sum hs hw hf_conv
  have hF_sup := isSuperlinear_sum hs hw hf_sup
  set v : E := legendreInv F y
  rw [fenchelDual_eq_inner_sub hF_conv hF_sup y]
  have hsum_q := sum_weighted_gradient_legendreInv_eq hs hw hf_conv hf_sup y
  change ⟪v, y⟫_ℝ - ∑ j ∈ s, w j * f j v =
    ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • (w j • gradient (f j) v))
  conv_lhs => rw [← hsum_q, inner_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hwj : w j ≠ 0 := (hw j hj).ne'
  rw [smul_smul, inv_mul_cancel₀ hwj, one_smul,
    fenchelDual_eq_of_gradient_eq (hf_conv j hj) rfl, mul_sub, real_inner_smul_right]

include hs hw hf_conv hf_sup in
/-- Strict suboptimality of any feasible decomposition `q` differing from `q_*` on `s`. -/
theorem fenchelDual_sum_lt_weighted_sum_of_ne (y : E) {q : ι → E} (hq : ∑ j ∈ s, q j = y)
    (hne : ∃ j ∈ s,
      q j ≠ w j • gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, w k * f k x) y)) :
    fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x) y <
      ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j) := by
  let F : E → ℝ := fun x ↦ ∑ k ∈ s, w k * f k x
  have hF_conv := isLocallyUniformlyConvex_sum hs hw hf_conv
  have hF_sup := isSuperlinear_sum hs hw hf_sup
  set v : E := legendreInv F y
  rw [fenchelDual_eq_inner_sub hF_conv hF_sup y]
  change ⟪v, y⟫_ℝ - ∑ j ∈ s, w j * f j v < ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j)
  rw [← hq, inner_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum (fun j hj ↦ ?_) ?_
  · have hfy := inner_le_add_fenchelDual (hf_conv j hj) (hf_sup j hj) v ((w j)⁻¹ • q j)
    have hmul := mul_le_mul_of_nonneg_left hfy (hw j hj).le
    rw [real_inner_smul_right, mul_add, ← mul_assoc, mul_inv_cancel₀ (hw j hj).ne', one_mul] at hmul
    linarith
  · obtain ⟨j₀, hj₀, hq₀⟩ := hne
    refine ⟨j₀, hj₀, ?_⟩
    have hwj₀ : w j₀ ≠ 0 := (hw j₀ hj₀).ne'
    have hgrad_ne : gradient (f j₀) v ≠ (w j₀)⁻¹ • q j₀ := fun heq ↦
      hq₀ (by rw [heq, smul_smul, mul_inv_cancel₀ hwj₀, one_smul])
    have hlt : ⟪v, (w j₀)⁻¹ • q j₀⟫_ℝ < f j₀ v + fenchelDual (f j₀) ((w j₀)⁻¹ • q j₀) := by
      refine lt_of_le_of_ne (inner_le_add_fenchelDual (hf_conv j₀ hj₀) (hf_sup j₀ hj₀) v _) ?_
      intro heq
      exact hgrad_ne ((inner_eq_add_fenchelDual_iff (hf_conv j₀ hj₀) (hf_sup j₀ hj₀) v _).1 heq)
    have hmul := mul_lt_mul_of_pos_left hlt (hw j₀ hj₀)
    rw [real_inner_smul_right, mul_add, ← mul_assoc, mul_inv_cancel₀ hwj₀, one_mul] at hmul
    linarith

include hs hw hf_conv hf_sup in
/-- **Weighted finite-family Fenchel–infimal convolution duality:**
`fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x) y =
  finsetInfConv s (fun j q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q)) y`. -/
theorem fenchelDual_sum_eq_finsetInfConv (y : E) :
    fenchelDual (fun x ↦ ∑ j ∈ s, w j * f j x) y =
      finsetInfConv s (fun j q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q)) y := by
  let F : E → ℝ := fun x ↦ ∑ k ∈ s, w k * f k x
  let qstar : ι → E := fun j ↦ w j • gradient (f j) (legendreInv F y)
  have hsum : ∑ j ∈ s, qstar j = y := sum_weighted_gradient_legendreInv_eq hs hw hf_conv hf_sup y
  have hbdd : BddBelow {r : ℝ | ∃ q : ι → E, (∑ j ∈ s, q j) = y ∧
      r = ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j)} :=
    ⟨fenchelDual F y, by
      rintro _ ⟨q, hq, rfl⟩
      exact fenchelDual_sum_le_weighted_sum hs hw hf_conv hf_sup y hq⟩
  refine le_antisymm ?_ ?_
  · exact le_finsetInfConv ⟨qstar, hsum⟩ fun q hq ↦
      fenchelDual_sum_le_weighted_sum hs hw hf_conv hf_sup y hq
  · exact (finsetInfConv_le hbdd hsum).trans_eq
      (fenchelDual_sum_eq_weighted_sum hs hw hf_conv hf_sup y).symm

include hs hw hf_conv hf_sup in
/-- **Unique minimizer characterization** for the weighted finite-family infimal convolution. -/
theorem finsetInfConv_weighted_eq_iff (y : E) {q : ι → E} (hq : ∑ j ∈ s, q j = y) :
    ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j) =
      finsetInfConv s (fun j u ↦ w j * fenchelDual (f j) ((w j)⁻¹ • u)) y ↔
      ∀ j ∈ s, q j = w j • gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, w k * f k x) y) := by
  rw [← fenchelDual_sum_eq_finsetInfConv hs hw hf_conv hf_sup y]
  constructor
  · intro heq j hj
    by_contra hne
    have hlt := fenchelDual_sum_lt_weighted_sum_of_ne hs hw hf_conv hf_sup y hq ⟨j, hj, hne⟩
    linarith
  · intro hall
    calc ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ • q j)
        = ∑ j ∈ s, w j * fenchelDual (f j) ((w j)⁻¹ •
            (w j • gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, w k * f k x) y))) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hall j hj]
      _ = fenchelDual (fun x ↦ ∑ k ∈ s, w k * f k x) y :=
          (fenchelDual_sum_eq_weighted_sum hs hw hf_conv hf_sup y).symm

include hs hw hf_conv hf_sup in
/-- **Gradient equality at the optimal decomposition:** for `v_* = legendreInv F y` and
`q_* j = w j • gradient (f j) v_*`, every `j ∈ s` satisfies
`gradient (fenchelDual F) y = v_* = gradient (fenchelDual (f j)) ((w j)⁻¹ • q_* j) =
  gradient (fun q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q)) (q_* j) =
  gradient (finsetInfConv s (fun k q ↦ w k * fenchelDual (f k) ((w k)⁻¹ • q))) y`. -/
theorem gradient_fenchelDual_sum_eq_gradient_dual (y : E) {j : ι} (hj : j ∈ s) :
    let F : E → ℝ := fun x ↦ ∑ k ∈ s, w k * f k x
    let vstar : E := legendreInv F y
    let qstar : E := w j • gradient (f j) vstar
    gradient (fenchelDual F) y = vstar ∧
      gradient (fenchelDual (f j)) ((w j)⁻¹ • qstar) = vstar ∧
      gradient (fun q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q)) qstar = vstar ∧
      gradient (finsetInfConv s (fun k q ↦ w k * fenchelDual (f k) ((w k)⁻¹ • q))) y = vstar := by
  intro F vstar qstar
  have hF_conv := isLocallyUniformlyConvex_sum hs hw hf_conv
  have hF_sup := isSuperlinear_sum hs hw hf_sup
  have h1 : gradient (fenchelDual F) y = vstar :=
    gradient_fenchelDual_apply hF_conv hF_sup y
  have hscaled : (w j)⁻¹ • qstar = gradient (f j) vstar := by
    dsimp only [qstar]
    rw [smul_smul, inv_mul_cancel₀ (hw j hj).ne', one_smul]
  have h2 : gradient (fenchelDual (f j)) ((w j)⁻¹ • qstar) = vstar := by
    rw [hscaled, gradient_fenchelDual_apply (hf_conv j hj) (hf_sup j hj),
      legendreInv_gradient (hf_conv j hj) vstar]
  have h3 : gradient (fun q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q)) qstar = vstar := by
    have hdiff : DifferentiableAt ℝ (fenchelDual (f j)) ((w j)⁻¹ • qstar) :=
      ((contDiff_fenchelDual (hf_conv j hj) (hf_sup j hj)).differentiable (by norm_num)) _
    rw [gradient_perspective (hw j hj) hdiff, h2]
  have hfun : finsetInfConv s (fun k q ↦ w k * fenchelDual (f k) ((w k)⁻¹ • q)) =
      fenchelDual F :=
    funext fun z ↦ (fenchelDual_sum_eq_finsetInfConv hs hw hf_conv hf_sup z).symm
  have h4 : gradient (finsetInfConv s (fun k q ↦ w k * fenchelDual (f k) ((w k)⁻¹ • q))) y =
      vstar := by
    rw [hfun, h1]
  exact ⟨h1, h2, h3, h4⟩

end Weighted

section Unweighted

variable {ι : Type*} {s : Finset ι} (hs : s.Nonempty)

include hs in
/-- **Unweighted finite-family Fenchel–infimal convolution duality:**
`fenchelDual (fun x ↦ ∑ j ∈ s, f j x) y = finsetInfConv s (fun j ↦ fenchelDual (f j)) y`. -/
theorem fenchelDual_finset_sum_eq_finsetInfConv {f : ι → E → ℝ}
    (hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j))
    (hf_sup : ∀ j ∈ s, IsSuperlinear (f j)) (y : E) :
    fenchelDual (fun x ↦ ∑ j ∈ s, f j x) y = finsetInfConv s (fun j ↦ fenchelDual (f j)) y := by
  simpa only [one_mul, inv_one, one_smul] using
    fenchelDual_sum_eq_finsetInfConv hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos)
      hf_conv hf_sup y

include hs in
/-- **Dual representation of finite-family infimal convolution:** when each `h j` (`j ∈ s`) is
locally uniformly convex and superlinear,
`finsetInfConv s h = fenchelDual (fun x ↦ ∑ j ∈ s, fenchelDual (h j) x)`. -/
theorem finsetInfConv_eq_fenchelDual_sum_fenchelDual {h : ι → E → ℝ}
    (hh_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (h j))
    (hh_sup : ∀ j ∈ s, IsSuperlinear (h j)) :
    finsetInfConv s h = fenchelDual (fun x ↦ ∑ j ∈ s, fenchelDual (h j) x) := by
  ext y
  have hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (fenchelDual (h j)) := fun j hj ↦
    isLocallyUniformlyConvex_fenchelDual (hh_conv j hj) (hh_sup j hj)
  have hf_sup : ∀ j ∈ s, IsSuperlinear (fenchelDual (h j)) := fun j hj ↦
    isSuperlinear_fenchelDual (hh_conv j hj) (hh_sup j hj)
  rw [fenchelDual_finset_sum_eq_finsetInfConv hs hf_conv hf_sup y, finsetInfConv_apply,
    finsetInfConv_apply]
  congr 2
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, hq, Finset.sum_congr rfl fun j hj ↦ ?_⟩
    exact (fenchelDual_fenchelDual_apply (hh_conv j hj) (hh_sup j hj) (q j)).symm
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, hq, Finset.sum_congr rfl fun j hj ↦ ?_⟩
    exact fenchelDual_fenchelDual_apply (hh_conv j hj) (hh_sup j hj) (q j)

include hs in
/-- The finite-family infimal convolution of locally uniformly convex superlinear functions is
`C²`. -/
theorem contDiff_finsetInfConv {h : ι → E → ℝ}
    (hh_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (h j))
    (hh_sup : ∀ j ∈ s, IsSuperlinear (h j)) :
    ContDiff ℝ 2 (finsetInfConv s h) := by
  rw [finsetInfConv_eq_fenchelDual_sum_fenchelDual hs hh_conv hh_sup]
  exact contDiff_fenchelDual
    (isLocallyUniformlyConvex_finset_sum hs fun j hj ↦
      isLocallyUniformlyConvex_fenchelDual (hh_conv j hj) (hh_sup j hj))
    (isSuperlinear_finset_sum hs fun j hj ↦
      isSuperlinear_fenchelDual (hh_conv j hj) (hh_sup j hj))

include hs in
/-- The finite-family infimal convolution of locally uniformly convex superlinear functions is
locally uniformly convex. -/
theorem isLocallyUniformlyConvex_finsetInfConv {h : ι → E → ℝ}
    (hh_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (h j))
    (hh_sup : ∀ j ∈ s, IsSuperlinear (h j)) :
    IsLocallyUniformlyConvex (finsetInfConv s h) := by
  rw [finsetInfConv_eq_fenchelDual_sum_fenchelDual hs hh_conv hh_sup]
  exact isLocallyUniformlyConvex_fenchelDual
    (isLocallyUniformlyConvex_finset_sum hs fun j hj ↦
      isLocallyUniformlyConvex_fenchelDual (hh_conv j hj) (hh_sup j hj))
    (isSuperlinear_finset_sum hs fun j hj ↦
      isSuperlinear_fenchelDual (hh_conv j hj) (hh_sup j hj))

include hs in
/-- The finite-family infimal convolution of locally uniformly convex superlinear functions is
superlinear. -/
theorem isSuperlinear_finsetInfConv {h : ι → E → ℝ}
    (hh_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (h j))
    (hh_sup : ∀ j ∈ s, IsSuperlinear (h j)) :
    IsSuperlinear (finsetInfConv s h) := by
  rw [finsetInfConv_eq_fenchelDual_sum_fenchelDual hs hh_conv hh_sup]
  exact isSuperlinear_fenchelDual
    (isLocallyUniformlyConvex_finset_sum hs fun j hj ↦
      isLocallyUniformlyConvex_fenchelDual (hh_conv j hj) (hh_sup j hj))
    (isSuperlinear_finset_sum hs fun j hj ↦
      isSuperlinear_fenchelDual (hh_conv j hj) (hh_sup j hj))

include hs in
/-- The Fenchel conjugate of a finite-family infimal convolution equals the sum of conjugates:
`fenchelDual (finsetInfConv s h) = fun x ↦ ∑ j ∈ s, fenchelDual (h j) x`. -/
theorem fenchelDual_finsetInfConv {h : ι → E → ℝ}
    (hh_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (h j))
    (hh_sup : ∀ j ∈ s, IsSuperlinear (h j)) :
    fenchelDual (finsetInfConv s h) = fun x ↦ ∑ j ∈ s, fenchelDual (h j) x := by
  rw [finsetInfConv_eq_fenchelDual_sum_fenchelDual hs hh_conv hh_sup]
  exact fenchelDual_fenchelDual
    (isLocallyUniformlyConvex_finset_sum hs fun j hj ↦
      isLocallyUniformlyConvex_fenchelDual (hh_conv j hj) (hh_sup j hj))
    (isSuperlinear_finset_sum hs fun j hj ↦
      isSuperlinear_fenchelDual (hh_conv j hj) (hh_sup j hj))

include hs in
/-- **Exact attainment, uniqueness of minimizer, and gradient equality** for the unweighted
finite-family infimal convolution `finsetInfConv s h`:
for `v_* = gradient (finsetInfConv s h) y` and `q_* j = legendreInv (h j) v_*`, we have
`∑ j ∈ s, q_* j = y`, `finsetInfConv s h y = ∑ j ∈ s, h j (q_* j)`, strict minimality over all
other decompositions summing to `y`, and `gradient (finsetInfConv s h) y = gradient (h j) (q_* j)`
for every `j ∈ s`. -/
theorem finsetInfConv_exact_and_unique {h : ι → E → ℝ}
    (hh_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (h j))
    (hh_sup : ∀ j ∈ s, IsSuperlinear (h j)) (y : E) :
    let vstar : E := gradient (finsetInfConv s h) y
    let qstar : ι → E := fun j ↦ legendreInv (h j) vstar
    (∑ j ∈ s, qstar j = y) ∧
      finsetInfConv s h y = ∑ j ∈ s, h j (qstar j) ∧
      (∀ q : ι → E, ∑ j ∈ s, q j = y → (∃ j ∈ s, q j ≠ qstar j) →
        finsetInfConv s h y < ∑ j ∈ s, h j (q j)) ∧
      (∀ j ∈ s, gradient (finsetInfConv s h) y = gradient (h j) (qstar j)) := by
  intro vstar qstar
  let f : ι → E → ℝ := fun j ↦ fenchelDual (h j)
  have hf_conv : ∀ j ∈ s, IsLocallyUniformlyConvex (f j) := fun j hj ↦
    isLocallyUniformlyConvex_fenchelDual (hh_conv j hj) (hh_sup j hj)
  have hf_sup : ∀ j ∈ s, IsSuperlinear (f j) := fun j hj ↦
    isSuperlinear_fenchelDual (hh_conv j hj) (hh_sup j hj)
  have hsum_conv := isLocallyUniformlyConvex_finset_sum hs hf_conv
  have hsum_sup := isSuperlinear_finset_sum hs hf_sup
  have hinf_eq : finsetInfConv s h = fenchelDual (fun x ↦ ∑ j ∈ s, f j x) :=
    finsetInfConv_eq_fenchelDual_sum_fenchelDual hs hh_conv hh_sup
  have hv_eq : vstar = legendreInv (fun x ↦ ∑ j ∈ s, f j x) y := by
    dsimp only [vstar]
    rw [hinf_eq, gradient_fenchelDual_apply hsum_conv hsum_sup y]
  have hq_eq : ∀ j ∈ s, qstar j = gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, f k x) y) := by
    intro j hj
    dsimp only [qstar, f]
    rw [hv_eq, gradient_fenchelDual_apply (hh_conv j hj) (hh_sup j hj)]
  have h1 : ∑ j ∈ s, qstar j = y := by
    calc ∑ j ∈ s, qstar j
        = ∑ j ∈ s, (1 : ℝ) • gradient (f j) (legendreInv (fun x ↦ ∑ k ∈ s, (1 : ℝ) * f k x) y) :=
          Finset.sum_congr rfl fun j hj ↦ by simp only [one_smul, one_mul, hq_eq j hj]
      _ = y := sum_weighted_gradient_legendreInv_eq hs (fun _ _ ↦ one_pos) hf_conv hf_sup y
  have hdual_eq : ∀ j ∈ s, fenchelDual (f j) = h j := fun j hj ↦
    fenchelDual_fenchelDual (hh_conv j hj) (hh_sup j hj)
  have h2 : finsetInfConv s h y = ∑ j ∈ s, h j (qstar j) := by
    rw [hinf_eq]
    have heq := fenchelDual_sum_eq_weighted_sum hs (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ one_pos)
      hf_conv hf_sup y
    simp only [one_mul, inv_one, one_smul] at heq
    rw [heq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← hq_eq j hj, hdual_eq j hj]
  have h3 : ∀ q : ι → E, ∑ j ∈ s, q j = y → (∃ j ∈ s, q j ≠ qstar j) →
      finsetInfConv s h y < ∑ j ∈ s, h j (q j) := by
    intro q hq ⟨j₀, hj₀, hne⟩
    rw [hinf_eq]
    have hlt := fenchelDual_sum_lt_weighted_sum_of_ne hs (w := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ one_pos) hf_conv hf_sup y hq
      ⟨j₀, hj₀, by simpa only [one_smul, one_mul, hq_eq j₀ hj₀] using hne⟩
    simp only [one_mul, inv_one, one_smul] at hlt
    refine hlt.trans_eq ?_
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hdual_eq j hj]
  have h4 : ∀ j ∈ s, gradient (finsetInfConv s h) y = gradient (h j) (qstar j) := by
    intro j hj
    dsimp only [qstar]
    rw [gradient_legendreInv (hh_conv j hj) (hh_sup j hj)]
  exact ⟨h1, h2, h3, h4⟩

end Unweighted

section Binary

/-- **Binary Fenchel–infimal convolution duality:**
`fenchelDual (fun x ↦ f x + g x) y = realInfConv (fenchelDual f) (fenchelDual g) y`. -/
theorem fenchelDual_add_eq_realInfConv {f g : E → ℝ}
    (hf_conv : IsLocallyUniformlyConvex f) (hf_sup : IsSuperlinear f)
    (hg_conv : IsLocallyUniformlyConvex g) (hg_sup : IsSuperlinear g) (y : E) :
    fenchelDual (fun x ↦ f x + g x) y = realInfConv (fenchelDual f) (fenchelDual g) y := by
  let F : Bool → E → ℝ := fun b ↦ if b then f else g
  have hF_conv : ∀ b ∈ (Finset.univ : Finset Bool), IsLocallyUniformlyConvex (F b) := by
    intro b _; cases b <;> simpa [F]
  have hF_sup : ∀ b ∈ (Finset.univ : Finset Bool), IsSuperlinear (F b) := by
    intro b _; cases b <;> simpa [F]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hsum : (fun x ↦ ∑ b ∈ (Finset.univ : Finset Bool), F b x) = fun x ↦ f x + g x := by
    ext x; simp [F]
  have hdual := fenchelDual_finset_sum_eq_finsetInfConv (Finset.univ_nonempty :
    (Finset.univ : Finset Bool).Nonempty) hF_conv hF_sup y
  rw [hsum, huniv, finsetInfConv_pair (by decide : true ≠ false)] at hdual
  simpa [F] using hdual

/-- **Weighted binary Fenchel–infimal convolution duality:** for `c₁ > 0` and `c₂ > 0`,
`fenchelDual (fun x ↦ c₁ * f x + c₂ * g x) y =
  realInfConv (fun q ↦ c₁ * fenchelDual f (c₁⁻¹ • q))
    (fun q ↦ c₂ * fenchelDual g (c₂⁻¹ • q)) y`. -/
theorem fenchelDual_weighted_add_eq_realInfConv {f g : E → ℝ}
    (hf_conv : IsLocallyUniformlyConvex f) (hf_sup : IsSuperlinear f)
    (hg_conv : IsLocallyUniformlyConvex g) (hg_sup : IsSuperlinear g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (y : E) :
    fenchelDual (fun x ↦ c₁ * f x + c₂ * g x) y =
      realInfConv (fun q ↦ c₁ * fenchelDual f (c₁⁻¹ • q))
        (fun q ↦ c₂ * fenchelDual g (c₂⁻¹ • q)) y := by
  have h := fenchelDual_add_eq_realInfConv (hf_conv.const_mul hc₁) (hf_sup.const_mul hc₁)
    (hg_conv.const_mul hc₂) (hg_sup.const_mul hc₂) y
  have h1 : fenchelDual (fun x ↦ c₁ * f x) = fun q ↦ c₁ * fenchelDual f (c₁⁻¹ • q) :=
    funext (fenchelDual_const_mul f hc₁)
  have h2 : fenchelDual (fun x ↦ c₂ * g x) = fun q ↦ c₂ * fenchelDual g (c₂⁻¹ • q) :=
    funext (fenchelDual_const_mul g hc₂)
  rwa [h1, h2] at h

/-- **Dual representation of binary infimal convolution:**
`realInfConv h₁ h₂ = fenchelDual (fun x ↦ fenchelDual h₁ x + fenchelDual h₂ x)`. -/
theorem realInfConv_eq_fenchelDual_add_fenchelDual {h₁ h₂ : E → ℝ}
    (hh₁_conv : IsLocallyUniformlyConvex h₁) (hh₁_sup : IsSuperlinear h₁)
    (hh₂_conv : IsLocallyUniformlyConvex h₂) (hh₂_sup : IsSuperlinear h₂) :
    realInfConv h₁ h₂ = fenchelDual (fun x ↦ fenchelDual h₁ x + fenchelDual h₂ x) := by
  ext y
  rw [fenchelDual_add_eq_realInfConv
      (isLocallyUniformlyConvex_fenchelDual hh₁_conv hh₁_sup)
      (isSuperlinear_fenchelDual hh₁_conv hh₁_sup)
      (isLocallyUniformlyConvex_fenchelDual hh₂_conv hh₂_sup)
      (isSuperlinear_fenchelDual hh₂_conv hh₂_sup) y,
    fenchelDual_fenchelDual hh₁_conv hh₁_sup, fenchelDual_fenchelDual hh₂_conv hh₂_sup]

/-- The binary infimal convolution of two locally uniformly convex superlinear functions is `C²`. -/
theorem contDiff_realInfConv {h₁ h₂ : E → ℝ}
    (hh₁_conv : IsLocallyUniformlyConvex h₁) (hh₁_sup : IsSuperlinear h₁)
    (hh₂_conv : IsLocallyUniformlyConvex h₂) (hh₂_sup : IsSuperlinear h₂) :
    ContDiff ℝ 2 (realInfConv h₁ h₂) := by
  rw [realInfConv_eq_fenchelDual_add_fenchelDual hh₁_conv hh₁_sup hh₂_conv hh₂_sup]
  exact contDiff_fenchelDual
    ((isLocallyUniformlyConvex_fenchelDual hh₁_conv hh₁_sup).add
      (isLocallyUniformlyConvex_fenchelDual hh₂_conv hh₂_sup))
    ((isSuperlinear_fenchelDual hh₁_conv hh₁_sup).add
      (isSuperlinear_fenchelDual hh₂_conv hh₂_sup))

/-- The binary infimal convolution of two locally uniformly convex superlinear functions is
locally uniformly convex. -/
theorem isLocallyUniformlyConvex_realInfConv {h₁ h₂ : E → ℝ}
    (hh₁_conv : IsLocallyUniformlyConvex h₁) (hh₁_sup : IsSuperlinear h₁)
    (hh₂_conv : IsLocallyUniformlyConvex h₂) (hh₂_sup : IsSuperlinear h₂) :
    IsLocallyUniformlyConvex (realInfConv h₁ h₂) := by
  rw [realInfConv_eq_fenchelDual_add_fenchelDual hh₁_conv hh₁_sup hh₂_conv hh₂_sup]
  exact isLocallyUniformlyConvex_fenchelDual
    ((isLocallyUniformlyConvex_fenchelDual hh₁_conv hh₁_sup).add
      (isLocallyUniformlyConvex_fenchelDual hh₂_conv hh₂_sup))
    ((isSuperlinear_fenchelDual hh₁_conv hh₁_sup).add
      (isSuperlinear_fenchelDual hh₂_conv hh₂_sup))

/-- The binary infimal convolution of two locally uniformly convex superlinear functions is
superlinear. -/
theorem isSuperlinear_realInfConv {h₁ h₂ : E → ℝ}
    (hh₁_conv : IsLocallyUniformlyConvex h₁) (hh₁_sup : IsSuperlinear h₁)
    (hh₂_conv : IsLocallyUniformlyConvex h₂) (hh₂_sup : IsSuperlinear h₂) :
    IsSuperlinear (realInfConv h₁ h₂) := by
  rw [realInfConv_eq_fenchelDual_add_fenchelDual hh₁_conv hh₁_sup hh₂_conv hh₂_sup]
  exact isSuperlinear_fenchelDual
    ((isLocallyUniformlyConvex_fenchelDual hh₁_conv hh₁_sup).add
      (isLocallyUniformlyConvex_fenchelDual hh₂_conv hh₂_sup))
    ((isSuperlinear_fenchelDual hh₁_conv hh₁_sup).add
      (isSuperlinear_fenchelDual hh₂_conv hh₂_sup))

/-- **Fenchel conjugate of a binary infimal convolution:**
`fenchelDual (realInfConv h₁ h₂) = fun x ↦ fenchelDual h₁ x + fenchelDual h₂ x`. -/
theorem fenchelDual_realInfConv {h₁ h₂ : E → ℝ}
    (hh₁_conv : IsLocallyUniformlyConvex h₁) (hh₁_sup : IsSuperlinear h₁)
    (hh₂_conv : IsLocallyUniformlyConvex h₂) (hh₂_sup : IsSuperlinear h₂) :
    fenchelDual (realInfConv h₁ h₂) = fun x ↦ fenchelDual h₁ x + fenchelDual h₂ x := by
  rw [realInfConv_eq_fenchelDual_add_fenchelDual hh₁_conv hh₁_sup hh₂_conv hh₂_sup]
  exact fenchelDual_fenchelDual
    ((isLocallyUniformlyConvex_fenchelDual hh₁_conv hh₁_sup).add
      (isLocallyUniformlyConvex_fenchelDual hh₂_conv hh₂_sup))
    ((isSuperlinear_fenchelDual hh₁_conv hh₁_sup).add
      (isSuperlinear_fenchelDual hh₂_conv hh₂_sup))

/-- **Exact attainment, uniqueness of minimizer, and gradient equality** for `realInfConv h₁ h₂`:
at `v_* = gradient (realInfConv h₁ h₂) y`, the unique optimal split is
`z_* = legendreInv h₁ v_*`, `y - z_* = legendreInv h₂ v_*`, and
`gradient (realInfConv h₁ h₂) y = gradient h₁ z_* = gradient h₂ (y - z_*)`. -/
theorem realInfConv_exact_and_unique {h₁ h₂ : E → ℝ}
    (hh₁_conv : IsLocallyUniformlyConvex h₁) (hh₁_sup : IsSuperlinear h₁)
    (hh₂_conv : IsLocallyUniformlyConvex h₂) (hh₂_sup : IsSuperlinear h₂) (y : E) :
    let vstar : E := gradient (realInfConv h₁ h₂) y
    let zstar : E := legendreInv h₁ vstar
    realInfConv h₁ h₂ y = h₁ zstar + h₂ (y - zstar) ∧
      (∀ z : E, z ≠ zstar → realInfConv h₁ h₂ y < h₁ z + h₂ (y - z)) ∧
      gradient (realInfConv h₁ h₂) y = gradient h₁ zstar ∧
      gradient (realInfConv h₁ h₂) y = gradient h₂ (y - zstar) := by
  intro vstar zstar
  let F : Bool → E → ℝ := fun b ↦ if b then h₁ else h₂
  have hF_conv : ∀ b ∈ (Finset.univ : Finset Bool), IsLocallyUniformlyConvex (F b) := by
    intro b _; cases b <;> simpa [F]
  have hF_sup : ∀ b ∈ (Finset.univ : Finset Bool), IsSuperlinear (F b) := by
    intro b _; cases b <;> simpa [F]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  have hinf : finsetInfConv (Finset.univ : Finset Bool) F = realInfConv h₁ h₂ := by
    ext x
    rw [huniv, finsetInfConv_pair (by decide : true ≠ false)]
    simp [F]
  have hmain := finsetInfConv_exact_and_unique (Finset.univ_nonempty :
    (Finset.univ : Finset Bool).Nonempty) hF_conv hF_sup y
  simp only [hinf] at hmain
  obtain ⟨hsum, hexact, huniq, hgrad⟩ := hmain
  have hsum' : zstar + legendreInv h₂ vstar = y := by
    simpa [F, vstar, zstar] using hsum
  have hy_sub : y - zstar = legendreInv h₂ vstar := (eq_sub_of_add_eq' hsum').symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexact' : realInfConv h₁ h₂ y = h₁ zstar + h₂ (legendreInv h₂ vstar) := by
      simpa [F, vstar, zstar] using hexact
    rwa [← hy_sub] at hexact'
  · intro z hne
    let q : Bool → E := fun b ↦ if b then z else y - z
    have hq : ∑ b ∈ (Finset.univ : Finset Bool), q b = y := by simp [q]
    have hneq : ∃ b ∈ (Finset.univ : Finset Bool), q b ≠ legendreInv (F b) vstar :=
      ⟨true, Finset.mem_univ true, by simpa [q, F, vstar, zstar] using hne⟩
    have hlt := huniq q hq hneq
    simpa [q, F] using hlt
  · simpa [F, vstar, zstar] using hgrad true (Finset.mem_univ true)
  · rw [hy_sub]
    simpa [F, vstar] using hgrad false (Finset.mem_univ false)

end Binary

end FiniteFamilyDuality

/-! ### Non-vacuity witnesses and quartic sharpness counterexample -/

section Witnesses

section NondegenerateWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper computation: Fenchel dual of `x ↦ (c / 2) ‖x‖²` for `c > 0` is
`y ↦ ‖y‖² / (2 * c)`. -/
private lemma fenchelDual_smul_half_norm_sq {c : ℝ} (hc : 0 < c) (y : E) :
    fenchelDual (fun x : E ↦ c * ((1 / 2 : ℝ) * ‖x‖ ^ 2)) y = ‖y‖ ^ 2 / (2 * c) := by
  rw [fenchelDual_const_mul (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) hc y]
  have hgrad : gradient (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (c⁻¹ • y) = c⁻¹ • y := by
    have hfd : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ (c⁻¹ • y))
        (c⁻¹ • y) := by
      have h := (hasStrictFDerivAt_norm_sq (c⁻¹ • y)).hasFDerivAt.const_mul (1 / 2 : ℝ)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  rw [fenchelDual_eq_of_gradient_eq isLocallyUniformlyConvex_half_norm_sq hgrad,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  field_simp [hc.ne']
  ring

/-- **Non-degenerate positive witness** on any nontrivial finite-dimensional real inner product
space `E`: for `f₁(x) = f₂(x) = (1 / 2) ‖x‖²` with weights `w₁ = 1`, `w₂ = 2`, and any `y ≠ 0`,
all regularity, duality, unique-minimizer, and gradient-equality conclusions hold with nonzero
optimal arguments `v_* = (1 / 3) • y`, `q_* 0 = (1 / 3) • y`, and `q_* 1 = (2 / 3) • y`. -/
theorem exists_finsetInfConv_nondegenerate_witness [Nontrivial E] :
    ∃ (w : Fin 2 → ℝ) (f : Fin 2 → E → ℝ) (y vstar : E),
      y ≠ 0 ∧ vstar ≠ 0 ∧ (∀ j, 0 < w j) ∧
        (∀ j, IsLocallyUniformlyConvex (f j) ∧ IsSuperlinear (f j)) ∧
        fenchelDual (fun x ↦ ∑ j : Fin 2, w j * f j x) y =
          finsetInfConv Finset.univ (fun j q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q)) y ∧
        fenchelDual (fun x ↦ ∑ j : Fin 2, w j * f j x) y = ‖y‖ ^ 2 / 6 ∧
        gradient (fenchelDual (fun x ↦ ∑ j : Fin 2, w j * f j x)) y = vstar ∧
        (∀ j : Fin 2,
          gradient (fun q ↦ w j * fenchelDual (f j) ((w j)⁻¹ • q))
            (w j • gradient (f j) vstar) = vstar) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  let w : Fin 2 → ℝ := ![1, 2]
  let f : Fin 2 → E → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let F : E → ℝ := fun x ↦ ∑ j : Fin 2, w j * f j x
  have hw : ∀ j ∈ (Finset.univ : Finset (Fin 2)), 0 < w j := fun j _ ↦ by
    fin_cases j <;> norm_num [w]
  have hf_conv : ∀ j ∈ (Finset.univ : Finset (Fin 2)), IsLocallyUniformlyConvex (f j) :=
    fun _ _ ↦ isLocallyUniformlyConvex_half_norm_sq
  have hf_sup : ∀ j ∈ (Finset.univ : Finset (Fin 2)), IsSuperlinear (f j) := fun _ _ ↦
    isSuperlinear_half_norm_sq
  have hF_eq : F = fun x ↦ (3 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x
    simp only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, w, f]
    ring
  have hdual_val : fenchelDual F y = ‖y‖ ^ 2 / 6 := by
    rw [hF_eq, fenchelDual_smul_half_norm_sq (by norm_num : (0 : ℝ) < 3) y]
    ring
  set vstar : E := legendreInv F y
  have hv_ne : vstar ≠ 0 := by
    intro hv0
    have hgrad := gradient_legendreInv
      (isLocallyUniformlyConvex_sum Finset.univ_nonempty hw hf_conv)
      (isSuperlinear_sum Finset.univ_nonempty hw hf_sup) y
    have hzero : gradient F 0 = 0 := by
      have hfd : HasFDerivAt F (0 : E →L[ℝ] ℝ) 0 := by
        rw [hF_eq]
        have h := (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.const_mul
          ((3 : ℝ) * (1 / 2 : ℝ))
        have h' : HasFDerivAt (fun x : E ↦ (3 : ℝ) * ((1 / 2 : ℝ) * ‖x‖ ^ 2))
            ((3 * (1 / 2 : ℝ)) • (2 • innerSL ℝ (0 : E))) 0 := by
          simpa only [mul_assoc] using h
        exact h'.congr_fderiv (ContinuousLinearMap.ext fun u ↦ by simp)
      exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa only [map_zero] using hfd)).gradient
    change gradient F vstar = y at hgrad
    rw [hv0, hzero] at hgrad
    exact hy hgrad.symm
  refine ⟨w, f, y, vstar, hy, hv_ne, fun j ↦ hw j (Finset.mem_univ j),
    fun j ↦ ⟨hf_conv j (Finset.mem_univ j), hf_sup j (Finset.mem_univ j)⟩,
    fenchelDual_sum_eq_finsetInfConv Finset.univ_nonempty hw hf_conv hf_sup y,
    hdual_val, ?_, ?_⟩
  · exact (gradient_fenchelDual_sum_eq_gradient_dual Finset.univ_nonempty hw hf_conv hf_sup y
      (Finset.mem_univ 0)).1
  · intro j
    exact (gradient_fenchelDual_sum_eq_gradient_dual Finset.univ_nonempty hw hf_conv hf_sup y
      (Finset.mem_univ j)).2.2.1

end NondegenerateWitness

section QuarticSharpness

/-- The quartic function `x ↦ x ^ 4 / 4` on `ℝ` is smooth (`C^∞`). -/
theorem contDiff_quartic : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x ^ 4 / 4) :=
  (contDiff_id.pow 4).div_const 4

/-- The quartic function `x ↦ x ^ 4 / 4` on `ℝ` is globally strictly convex. -/
theorem strictConvexOn_quartic : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4 / 4) := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (contDiff_quartic.continuous.continuousOn) ?_
  have hderiv : deriv (fun x : ℝ ↦ x ^ 4 / 4) = fun x ↦ x ^ 3 := by
    ext x
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (x ^ 3) x := by
      simpa using ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)
    exact hd.deriv
  rw [hderiv, interior_univ]
  exact (Odd.strictMono_pow (by decide : Odd 3)).strictMonoOn _

/-- The quartic function `x ↦ x ^ 4 / 4` on `ℝ` is superlinear. -/
theorem isSuperlinear_quartic : IsSuperlinear (fun x : ℝ ↦ x ^ 4 / 4) := fun M ↦ by
  refine ⟨max 1 (4 * |M|), lt_of_lt_of_le one_pos (le_max_left _ _), fun p hp ↦ ?_⟩
  rw [Real.norm_eq_abs] at hp ⊢
  have h1 : 1 ≤ |p| := le_trans (le_max_left _ _) hp
  have h2 : 4 * |M| ≤ |p| := le_trans (le_max_right _ _) hp
  have hpow : |p| ≤ |p| ^ 3 := by
    have hsq : 1 ≤ |p| ^ 2 := by nlinarith
    nlinarith [abs_nonneg p]
  have hmul : 4 * |M| * |p| ≤ |p| ^ 4 := by
    calc 4 * |M| * |p| ≤ |p| * |p| := by nlinarith [abs_nonneg p]
      _ ≤ |p| * |p| ^ 3 := by nlinarith [abs_nonneg p]
      _ = |p| ^ 4 := by ring
  have hdiv : |M| * |p| ≤ p ^ 4 / 4 := by
    have h4 : |p| ^ 4 = p ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    linarith
  have hM : M * |p| ≤ |M| * |p| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg p)
  exact hM.trans hdiv

/-- Sharpness witness: `x ↦ x ^ 4 / 4` is not locally uniformly convex because its second
derivative vanishes at `0`. -/
theorem not_isLocallyUniformlyConvex_quartic :
    ¬ IsLocallyUniformlyConvex (fun x : ℝ ↦ x ^ 4 / 4) := by
  intro hconv
  obtain ⟨α, hα, hbound⟩ := hconv.exists_hessian_bound one_pos
  have h0 := hbound 0 1 (by simp)
  have hd : iteratedFDeriv ℝ 2 (fun x : ℝ ↦ x ^ 4 / 4) 0 ![1, 1] = 0 := by
    have heq : iteratedFDeriv ℝ 2 (fun x : ℝ ↦ x ^ 4 / 4) 0 ![1, 1] =
        iteratedDeriv 2 (fun x : ℝ ↦ x ^ 4 / 4) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [heq, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv1 : deriv (fun x : ℝ ↦ x ^ 4 / 4) = fun x ↦ x ^ 3 := by
      ext x
      exact (((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)).deriv
    rw [hderiv1]
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    rw [hd2.deriv]
  rw [hd, norm_one, one_pow, mul_one] at h0
  linarith

/-- Exact formula for the Fenchel conjugate of `x ↦ x ^ 4 / 4` at `t ^ 3`:
`fenchelDual (fun x ↦ x ^ 4 / 4) (t ^ 3) = 3 / 4 * t ^ 4`. -/
theorem fenchelDual_quartic_cube (t : ℝ) :
    fenchelDual (fun x : ℝ ↦ x ^ 4 / 4) (t ^ 3) = 3 / 4 * t ^ 4 := by
  rw [fenchelDual_apply]
  have hupper : ∀ x : ℝ, ⟪x, t ^ 3⟫_ℝ - x ^ 4 / 4 ≤ 3 / 4 * t ^ 4 := fun x ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm (t ^ 3) x]
    have hsq : 0 ≤ (1 / 4 : ℝ) * (x - t) ^ 2 * ((x + t) ^ 2 + 2 * t ^ 2) := by positivity
    linarith
  refine le_antisymm (csSup_le ⟨_, ⟨t, rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact hupper x)) ?_
  refine le_csSup ⟨3 / 4 * t ^ 4, by rintro _ ⟨x, rfl⟩; exact hupper x⟩ ⟨t, ?_⟩
  dsimp only
  rw [RCLike.inner_apply, conj_trivial]
  ring

/-- **Sharpness counterexample for `contDiff_fenchelDual`:** on `ℝ`, the function
`g(x) = x ^ 4 / 4` is `C^∞`, strictly convex, and superlinear, yet its Fenchel conjugate `g^*` is
not `C²` because `(g^*)'(t^3) = t` fails to be differentiable at `0`. -/
theorem not_contDiff_two_fenchelDual_quartic :
    ¬ ContDiff ℝ 2 (fenchelDual (fun x : ℝ ↦ x ^ 4 / 4)) := by
  intro hcd
  let gstar : ℝ → ℝ := fenchelDual (fun x : ℝ ↦ x ^ 4 / 4)
  have hdiff1 : Differentiable ℝ gstar := hcd.differentiable (by norm_num)
  have hdiff2 : DifferentiableAt ℝ (deriv gstar) 0 := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) gstar := hcd.of_le (by norm_num)
    simpa only [iteratedDeriv_one] using h2.differentiable_iteratedDeriv' 1 0
  have hg0 : gstar 0 = 0 := by
    simpa [gstar] using fenchelDual_quartic_cube 0
  have hnonneg : ∀ y : ℝ, gstar 0 ≤ gstar y := fun y ↦ by
    rw [hg0]
    have hbdd := bddAbove_fenchelDual_range contDiff_quartic.continuous isSuperlinear_quartic y
    have hle := le_csSup hbdd ⟨(0 : ℝ), rfl⟩
    simpa [gstar] using hle
  have hmin : IsMinOn gstar Set.univ 0 := fun y _ ↦ hnonneg y
  have hd0 : deriv gstar 0 = 0 := (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
  have hdt : ∀ t : ℝ, 0 < t → deriv gstar (t ^ 3) = t := by
    intro t ht
    have hpow3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun s : ℝ ↦ gstar (s ^ 3)) (deriv gstar (t ^ 3) * (3 * t ^ 2)) t :=
      HasDerivAt.comp (h₂ := gstar) (h := fun s : ℝ ↦ s ^ 3) t (hdiff1 (t ^ 3)).hasDerivAt hpow3
    have heq : (fun s : ℝ ↦ gstar (s ^ 3)) = fun s : ℝ ↦ 3 / 4 * s ^ 4 :=
      funext fenchelDual_quartic_cube
    have hpoly : HasDerivAt (fun s : ℝ ↦ 3 / 4 * s ^ 4) (3 * t ^ 3) t := by
      simpa using ((hasDerivAt_pow 4 t).const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    rw [heq] at hcomp
    have hd_eq := hcomp.unique hpoly
    have h3t2 : 3 * t ^ 2 ≠ 0 := by positivity
    exact eq_of_sub_eq_zero (mul_right_cancel₀ h3t2 (by linarith))
  have htend := (hasDerivAt_iff_tendsto_slope.mp hdiff2.hasDerivAt)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hball⟩ := htend 1 one_pos
  set L : ℝ := deriv (deriv gstar) 0
  set t : ℝ := min (min (1 / 2) (δ / 2)) (1 / (|L| + 2))
  have ht_pos : 0 < t := by positivity
  have ht_half : t ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht_delta : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht_L : t ≤ 1 / (|L| + 2) := min_le_right _ _
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have ht3_lt : dist (t ^ 3) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht3_pos]
    have ht1 : t ≤ 1 := by linarith
    have ht2_le : t ^ 2 ≤ t := by nlinarith [ht_pos.le]
    have ht3_le : t ^ 3 ≤ t := by nlinarith [ht_pos.le]
    linarith
  have hslope := hball ht3_pos.ne' ht3_lt
  rw [Real.dist_eq, slope_def_field, sub_zero, hd0, sub_zero, hdt t ht_pos] at hslope
  have hdiv_eq : t / t ^ 3 = 1 / t ^ 2 := by field_simp [ht_pos.ne']
  rw [hdiv_eq] at hslope
  have hbound_L : 1 / t ^ 2 < |L| + 1 := by
    linarith [(abs_lt.mp hslope).2, le_abs_self L]
  have ht2_le : t ^ 2 ≤ 1 / (|L| + 2) := by
    have ht1 : t ≤ 1 := by linarith
    have hle1 : t ^ 2 ≤ t := by nlinarith [ht_pos.le]
    exact hle1.trans ht_L
  have hinv_ge : |L| + 2 ≤ 1 / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
    have hL2 : 0 < |L| + 2 := by positivity
    calc (|L| + 2) * t ^ 2 ≤ (|L| + 2) * (1 / (|L| + 2)) :=
          mul_le_mul_of_nonneg_left ht2_le hL2.le
      _ = 1 := mul_one_div_cancel hL2.ne'
  linarith

end QuarticSharpness

end Witnesses

end Dynamics
