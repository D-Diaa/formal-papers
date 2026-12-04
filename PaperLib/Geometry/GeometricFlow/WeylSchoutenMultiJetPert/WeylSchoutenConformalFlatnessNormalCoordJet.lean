/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Decomposition
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ConformallyFlat.WeylSchouten
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Support

/-!
# Orthogonal Weyl-Schouten Curvature Splitting, Conformal Invariance, and Multi-Jet Surjectivity

This module develops four connected foundational pillars for algebraic curvature tensors,
conformal Riemannian geometry, and linearized Weyl perturbations:

1. **Orthogonal Curvature Splitting & Weyl Dimension**
   (`Geometry.SpinWeylBourguignonGaud.riemannCurvature_scalarRicciWeyl_orthogSplit`):
   On any finite-dimensional real inner product space `V` of dimension `m`, we define the
   algebraic Schouten operator `algebraicSchouten` and the `O(V)`-invariant subspaces
   `scalarCurvSubmodule V`, `tracelessRicciSubmodule V`, and `weylSubmodule V`. We establish the
   exact Kulkarni-Nomizu decomposition `r = scalarPart r + tracelessRicciPart r + weyl r`,
   the Schouten relation `r = weyl r + kulkarniNomizu (algebraicSchouten r) (innerₗ V)` for
   `m ≥ 3`, trace-pairing orthogonality on bivectors, `O(V)`-equivariance, and the dimension formula
   `Module.finrank ℝ (weylSubmodule V) = m * (m + 1) * (m + 2) * (m - 3) / 12` for `3 ≤ m` via
   rank-nullity on the Ricci contraction.

2. **Conformal Rescaling Invariance & Weyl-Schouten**
   (`Geometry.SpinWeylBourguignonGaud.weylSchouten_conformalRescaling_invariance`):
   For smooth Riemannian metrics `g` on manifolds, we define the `(1,3)`-Weyl operator
   `weylOperator g x` and bundle the conformal transformation laws: `W_{f g} = f · W_g`
   (`dim ≠ 2`), strict conformal invariance of `weylOperator` and of the Weyl vanishing locus,
   conformal invariance of the Cotton 3-tensor in dimension `3`, and the Weyl-Schouten local
   conformal flatness characterizations (`dim ≥ 4` via Weyl, `dim = 3` via Cotton).

3. **Linearized Weyl Symbol & Multi-Point Cutoff Surjectivity**
   (`Geometry.SpinWeylBourguignonGaud.linearizedWeyl_normalCoordCutoff_multiJetSurj`):
   For symmetric `(0,2)`-tensor fields `h : E → E →L[ℝ] E →L[ℝ] ℝ` on a finite-dimensional real
   inner product space `E`, we define the second-order linearized Riemann and Weyl operators
   `linearizedRiemannAt p h` and `linearizedWeylAt p h`, construct the normal-coordinate quadratic
   jet `quadraticMetricJet p R₀`, prove exact symbol inversion
   `linearizedRiemannAt p (quadraticMetricJet p R₀) = R₀`, and glue disjointly supported
   `ContDiffBump` cutoffs to prove simultaneous surjectivity of the multi-point evaluation map onto
   `Fin N → weylSubmodule E`.

4. **Four-Dimensional Ten-Dimensional Witness**
   (`Geometry.SpinWeylBourguignonGaud.fourDimWeylSpace_tenDimSurjection_witness`):
   In `EuclideanSpace ℝ (Fin 4)`, we prove `Module.finrank ℝ (weylSubmodule E₄) = 10`, construct an
   explicit nonzero Weyl tensor witness `fourDimWeylWitness`, and establish simultaneous multi-point
   surjectivity onto `10 * N`-dimensional Weyl jet spaces (and onto `N * m*(m+1)*(m+2)*(m-3)/12`
   dimensions for all `m ≥ 4`).

All results are proved under standard Lean axioms.

## References

* A. L. Besse, *Einstein Manifolds*, Springer (1987), Chapter 1.
* J.-P. Bourguignon and P. Gauduchon, *Spineurs, opérateurs de Dirac et variations de métriques*,
  Comm. Math. Phys. 144 (1992), 581–599.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 7–8.
-/

public section

open Bundle Filter TauCeti TauCeti.FourTensor
open LinearMap (BilinForm)
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Geometry.SpinWeylBourguignonGaud

/-! ### Section 1: Orthogonal Curvature Splitting, Schouten Tensor, and Weyl Dimension -/

section AlgebraicSplitting

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable (V) in
/-- The Schouten operator on bilinear forms:
`P(h) = (m - 2)⁻¹ • (h - (tr h / (2 * (m - 1))) • innerₗ V)`, right inverse to
`kulkarniNomizu · (innerₗ V)` under the Ricci contraction for `m ≥ 3`. -/
def schoutenOfBilin : BilinForm ℝ V →ₗ[ℝ] BilinForm ℝ V where
  toFun h :=
    ((Module.finrank ℝ V : ℝ) - 2)⁻¹ •
      (h - (bilinFormTrace h / (2 * ((Module.finrank ℝ V : ℝ) - 1))) • innerₗ V)
  map_add' h₁ h₂ := by
    ext u v
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, map_add,
      innerₗ_apply_apply, smul_eq_mul]
    ring
  map_smul' c h := by
    ext u v
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, innerₗ_apply_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- Unapplied definitional equation for `schoutenOfBilin`. -/
theorem schoutenOfBilin_def (h : BilinForm ℝ V) :
    schoutenOfBilin V h =
      ((Module.finrank ℝ V : ℝ) - 2)⁻¹ •
        (h - (bilinFormTrace h / (2 * ((Module.finrank ℝ V : ℝ) - 1))) • innerₗ V) := by
  rfl

/-- Pointwise evaluation formula for `schoutenOfBilin`. -/
@[simp]
theorem schoutenOfBilin_apply (h : BilinForm ℝ V) (u v : V) :
    schoutenOfBilin V h u v =
      ((Module.finrank ℝ V : ℝ) - 2)⁻¹ *
        (h u v - bilinFormTrace h / (2 * ((Module.finrank ℝ V : ℝ) - 1)) * ⟪u, v⟫) := by
  simp only [schoutenOfBilin_def, LinearMap.smul_apply, LinearMap.sub_apply,
    innerₗ_apply_apply, smul_eq_mul]

/-- `schoutenOfBilin` preserves symmetry of bilinear forms. -/
theorem isSymm_schoutenOfBilin {h : BilinForm ℝ V} (hh : h.IsSymm) :
    (schoutenOfBilin V h).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [schoutenOfBilin_apply, hh.eq u v, real_inner_comm u v]

/-- Metric trace of `schoutenOfBilin h` away from dimensions `1` and `2`. -/
theorem bilinFormTrace_schoutenOfBilin (h1 : Module.finrank ℝ V ≠ 1)
    (h2 : Module.finrank ℝ V ≠ 2) (h : BilinForm ℝ V) :
    bilinFormTrace (schoutenOfBilin V h) =
      bilinFormTrace h / (2 * ((Module.finrank ℝ V : ℝ) - 1)) := by
  have hm1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
  have hm2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
  rw [schoutenOfBilin_def, map_smul, map_sub, map_smul, bilinFormTrace_inner, smul_eq_mul,
    smul_eq_mul]
  field_simp
  ring

/-- For `m ≠ 1, 2` (in particular `3 ≤ m`), `h ↦ kulkarniNomizu (schoutenOfBilin V h) (innerₗ V)`
is a right inverse to `ricci`. -/
theorem ricci_kulkarniNomizu_schoutenOfBilin (h1 : Module.finrank ℝ V ≠ 1)
    (h2 : Module.finrank ℝ V ≠ 2) (h : BilinForm ℝ V) :
    ricci (kulkarniNomizu (schoutenOfBilin V h) (innerₗ V)) = h := by
  have hm1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h1)
  have hm2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h2)
  rw [ricci_kulkarniNomizu_innerₗ, bilinFormTrace_schoutenOfBilin h1 h2]
  ext u v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, schoutenOfBilin_apply,
    innerₗ_apply_apply, smul_eq_mul]
  field_simp
  ring

variable (V) in
/-- The algebraic Schouten tensor of a four-tensor:
`P(r) = (m - 2)⁻¹ • (ricci r - (scalar r / (2 * (m - 1))) • innerₗ V)`. -/
def algebraicSchouten : FourTensor V →ₗ[ℝ] BilinForm ℝ V :=
  (schoutenOfBilin V).comp ricci

/-- Unapplied definitional equation for `algebraicSchouten`. -/
theorem algebraicSchouten_def :
    algebraicSchouten V = (schoutenOfBilin V).comp ricci := by
  rfl

/-- Pointwise evaluation formula for `algebraicSchouten`. -/
@[simp]
theorem algebraicSchouten_apply (r : FourTensor V) (u v : V) :
    algebraicSchouten V r u v =
      ((Module.finrank ℝ V : ℝ) - 2)⁻¹ *
        (ricci r u v - scalar r / (2 * ((Module.finrank ℝ V : ℝ) - 1)) * ⟪u, v⟫) := by
  simp [algebraicSchouten, scalar_apply]

/-- `algebraicSchouten` is equivariant under linear isometric equivalences (`O(V)`-equivariance). -/
theorem algebraicSchouten_compContinuousLinearMap (e : W ≃ₗᵢ[ℝ] V) (r : FourTensor V)
    (u v : W) :
    algebraicSchouten W (r.compContinuousLinearMap fun _ ↦ e.toLinearIsometry.toContinuousLinearMap)
        u v =
      algebraicSchouten V r (e u) (e v) := by
  simp only [algebraicSchouten_apply, e.toLinearEquiv.finrank_eq,
    ricci_compContinuousLinearMap_linearIsometryEquiv,
    scalar_compContinuousLinearMap_linearIsometryEquiv, e.inner_map_map]

/-- For `3 ≤ finrank ℝ V`, `kulkarniNomizu (algebraicSchouten V r) (innerₗ V)` recovers the sum
`scalarPart r + tracelessRicciPart r`. -/
theorem kulkarniNomizu_algebraicSchouten_innerₗ (hm : 3 ≤ Module.finrank ℝ V)
    (r : FourTensor V) :
    kulkarniNomizu (algebraicSchouten V r) (innerₗ V) =
      scalarPart r + tracelessRicciPart r := by
  have hm0 : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Module.finrank ℝ V ≠ 1))
  have hm2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Module.finrank ℝ V ≠ 2))
  refine toLinearMap₄_injective ?_
  ext u v z w
  simp only [toLinearMap₄_apply, add_apply, kulkarniNomizu_apply, algebraicSchouten_apply,
    innerₗ_apply_apply, scalarPart_apply, smul_apply, constantCurvature_apply,
    tracelessRicciPart_apply, tracelessRicci_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  field_simp
  ring

/-- For `3 ≤ finrank ℝ V`, every four-tensor splits as `W + P ⊙ g`. -/
theorem eq_weyl_add_kulkarniNomizu_algebraicSchouten (hm : 3 ≤ Module.finrank ℝ V)
    (r : FourTensor V) :
    r = weyl r + kulkarniNomizu (algebraicSchouten V r) (innerₗ V) := by
  rw [kulkarniNomizu_algebraicSchouten_innerₗ hm r]
  conv_lhs => rw [← weyl_add_tracelessRicciPart_add_scalarPart r]
  abel

variable (V) in
/-- The `O(V)`-invariant submodule of scalar-curvature tensors inside `FourTensor V`. -/
def scalarCurvSubmodule : Submodule ℝ (FourTensor V) :=
  LinearMap.range (scalarPart.comp (algebraicCurvatureSubmodule V).subtype)

/-- Unapplied definitional equation for `scalarCurvSubmodule`. -/
theorem scalarCurvSubmodule_def :
    scalarCurvSubmodule V =
      LinearMap.range (scalarPart.comp (algebraicCurvatureSubmodule V).subtype) := by
  rfl

/-- `scalarCurvSubmodule V ≤ algebraicCurvatureSubmodule V`. -/
theorem scalarCurvSubmodule_le_algebraicCurvature :
    scalarCurvSubmodule V ≤ algebraicCurvatureSubmodule V := by
  rintro r ⟨q, rfl⟩
  exact mem_algebraicCurvatureSubmodule.mpr (isAlgebraicCurvature_scalarPart q.1)

/-- Membership in `scalarCurvSubmodule V`. -/
@[simp]
theorem mem_scalarCurvSubmodule {r : FourTensor V} :
    r ∈ scalarCurvSubmodule V ↔ IsAlgebraicCurvature r ∧ scalarPart r = r := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨isAlgebraicCurvature_scalarPart q.1, scalarPart_scalarPart q.1⟩
  · rintro ⟨hr, hsp⟩
    exact ⟨⟨r, mem_algebraicCurvatureSubmodule.mpr hr⟩, hsp⟩

variable (V) in
/-- The `O(V)`-invariant submodule of traceless-Ricci curvature tensors inside `FourTensor V`. -/
def tracelessRicciSubmodule : Submodule ℝ (FourTensor V) :=
  LinearMap.range (tracelessRicciPart.comp (algebraicCurvatureSubmodule V).subtype)

/-- Unapplied definitional equation for `tracelessRicciSubmodule`. -/
theorem tracelessRicciSubmodule_def :
    tracelessRicciSubmodule V =
      LinearMap.range (tracelessRicciPart.comp (algebraicCurvatureSubmodule V).subtype) := by
  rfl

/-- `tracelessRicciSubmodule V ≤ algebraicCurvatureSubmodule V`. -/
theorem tracelessRicciSubmodule_le_algebraicCurvature :
    tracelessRicciSubmodule V ≤ algebraicCurvatureSubmodule V := by
  rintro r ⟨q, rfl⟩
  exact mem_algebraicCurvatureSubmodule.mpr
    (mem_algebraicCurvatureSubmodule.mp q.2).tracelessRicciPart

/-- Membership in `tracelessRicciSubmodule V`. -/
@[simp]
theorem mem_tracelessRicciSubmodule {r : FourTensor V} :
    r ∈ tracelessRicciSubmodule V ↔ IsAlgebraicCurvature r ∧ tracelessRicciPart r = r := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨(mem_algebraicCurvatureSubmodule.mp q.2).tracelessRicciPart,
      tracelessRicciPart_tracelessRicciPart q.1⟩
  · rintro ⟨hr, htr⟩
    exact ⟨⟨r, mem_algebraicCurvatureSubmodule.mpr hr⟩, htr⟩

variable (V) in
/-- The `O(V)`-invariant submodule of algebraic Weyl curvature tensors inside `FourTensor V`. -/
def weylSubmodule : Submodule ℝ (FourTensor V) :=
  algebraicCurvatureSubmodule V ⊓ LinearMap.ker (ricci (V := V))

/-- Unapplied definitional equation for `weylSubmodule`. -/
theorem weylSubmodule_def :
    weylSubmodule V = algebraicCurvatureSubmodule V ⊓ LinearMap.ker (ricci (V := V)) := by
  rfl

/-- `weylSubmodule V ≤ algebraicCurvatureSubmodule V`. -/
theorem weylSubmodule_le_algebraicCurvature :
    weylSubmodule V ≤ algebraicCurvatureSubmodule V := inf_le_left

/-- Membership in `weylSubmodule V` as vanishing Ricci contraction on an algebraic curvature
tensor. -/
@[simp]
theorem mem_weylSubmodule {r : FourTensor V} :
    r ∈ weylSubmodule V ↔ IsAlgebraicCurvature r ∧ ricci r = 0 := by
  simp [weylSubmodule]

/-- Characterization of `weylSubmodule V` as fixed points of `FourTensor.weyl` in
`algebraicCurvatureSubmodule V`. -/
theorem mem_weylSubmodule_iff_weyl_eq {r : FourTensor V} :
    r ∈ weylSubmodule V ↔ IsAlgebraicCurvature r ∧ weyl r = r := by
  rw [mem_weylSubmodule]
  constructor
  · rintro ⟨hr, hric⟩
    refine ⟨hr, ?_⟩
    have hsc : scalar r = 0 := by rw [scalar_apply, hric, map_zero]
    have htr : tracelessRicci r = 0 := by
      rw [tracelessRicci_apply, hric, hsc]
      simp
    rw [weyl_apply, scalarPart_apply, tracelessRicciPart_apply, hsc, htr]
    simp
  · rintro ⟨hr, hw⟩
    refine ⟨hr, ?_⟩
    rw [← hw]
    exact hr.ricci_weyl

/-- `weylSubmodule V` coincides with the range of `weyl` on `algebraicCurvatureSubmodule V`. -/
theorem weylSubmodule_eq_range_weyl :
    weylSubmodule V = LinearMap.range (weyl.comp (algebraicCurvatureSubmodule V).subtype) := by
  ext r
  rw [mem_weylSubmodule_iff_weyl_eq]
  constructor
  · rintro ⟨hr, hw⟩
    exact ⟨⟨r, mem_algebraicCurvatureSubmodule.mpr hr⟩, hw⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(mem_algebraicCurvatureSubmodule.mp q.2).weyl, weyl_weyl q.1⟩

variable (V) in
/-- The Weyl submodule viewed directly inside `algebraicCurvatureSubmodule V` as the kernel of
the restricted Ricci contraction. -/
def weylCurvSubmodule : Submodule ℝ (algebraicCurvatureSubmodule V) :=
  LinearMap.ker (ricci.comp (algebraicCurvatureSubmodule V).subtype)

/-- Unapplied definitional equation for `weylCurvSubmodule`. -/
theorem weylCurvSubmodule_def :
    weylCurvSubmodule V = LinearMap.ker (ricci.comp (algebraicCurvatureSubmodule V).subtype) := by
  rfl

/-- Membership in `weylCurvSubmodule V`. -/
@[simp]
theorem mem_weylCurvSubmodule {r : algebraicCurvatureSubmodule V} :
    r ∈ weylCurvSubmodule V ↔ ricci r.1 = 0 := by
  rfl

/-- Membership in `weylCurvSubmodule V` in terms of `FourTensor.weyl`. -/
theorem mem_weylCurvSubmodule_iff_weyl_eq {r : algebraicCurvatureSubmodule V} :
    r ∈ weylCurvSubmodule V ↔ weyl r.1 = r.1 := by
  rw [mem_weylCurvSubmodule]
  have h := mem_weylSubmodule_iff_weyl_eq (r := r.1)
  rw [mem_weylSubmodule] at h
  have hr : IsAlgebraicCurvature r.1 := mem_algebraicCurvatureSubmodule.mp r.2
  exact ⟨fun hric ↦ (h.mp ⟨hr, hric⟩).2, fun hw ↦ (h.mpr ⟨hr, hw⟩).2⟩

variable (V) in
/-- Canonical linear equivalence identifying `weylSubmodule V` with `weylCurvSubmodule V`. -/
def weylSubmoduleEquivWeylCurv : weylSubmodule V ≃ₗ[ℝ] weylCurvSubmodule V where
  toFun w := ⟨⟨w.1, mem_algebraicCurvatureSubmodule.mpr (mem_weylSubmodule.mp w.2).1⟩,
    (mem_weylSubmodule.mp w.2).2⟩
  invFun w := ⟨w.1.1, mem_weylSubmodule.mpr
    ⟨mem_algebraicCurvatureSubmodule.mp w.1.2, mem_weylCurvSubmodule.mp w.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `weylSubmoduleEquivWeylCurv`. -/
@[simp]
theorem weylSubmoduleEquivWeylCurv_apply (w : weylSubmodule V) :
    (weylSubmoduleEquivWeylCurv V w).1.1 = w.1 := by
  rfl

/-- Inverse application of `weylSubmoduleEquivWeylCurv`. -/
@[simp]
theorem weylSubmoduleEquivWeylCurv_symm_apply (w : weylCurvSubmodule V) :
    ((weylSubmoduleEquivWeylCurv V).symm w).1 = w.1.1 := by
  rfl

variable (V) in
private def ricciCurvToSymm :
    algebraicCurvatureSubmodule V →ₗ[ℝ] BilinForm.symmSubmodule ℝ V where
  toFun r := ⟨ricci r.1, BilinForm.mem_symmSubmodule.mpr
    (mem_algebraicCurvatureSubmodule.mp r.2).isSymm_ricci⟩
  map_add' _ _ := Subtype.ext (map_add ricci _ _)
  map_smul' _ _ := Subtype.ext (map_smul ricci _ _)

private theorem ker_ricciCurvToSymm :
    LinearMap.ker (ricciCurvToSymm V) = weylCurvSubmodule V := by
  ext ⟨r, hr⟩
  simp [ricciCurvToSymm, weylCurvSubmodule, Subtype.ext_iff]

private theorem range_ricciCurvToSymm_eq_top (hm : 3 ≤ Module.finrank ℝ V) :
    LinearMap.range (ricciCurvToSymm V) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro h
  have hs : (schoutenOfBilin V h.1).IsSymm :=
    isSymm_schoutenOfBilin (BilinForm.mem_symmSubmodule.mp h.2)
  have hg : BilinForm.IsSymm (innerₗ V) := (BilinForm.isSymm_iff (B := innerₗ V)).mpr isSymm_inner
  refine ⟨⟨kulkarniNomizu (schoutenOfBilin V h.1) (innerₗ V),
    mem_algebraicCurvatureSubmodule.mpr (isAlgebraicCurvature_kulkarniNomizu hs hg)⟩, ?_⟩
  ext u v
  have hric := ricci_kulkarniNomizu_schoutenOfBilin (by omega) (by omega) h.1
  exact congrArg (fun B : BilinForm ℝ V ↦ B u v) hric

private theorem weyl_dim_arith (m d : ℕ) (hm : 3 ≤ m)
    (hrk : m * (m + 1) / 2 + d = m ^ 2 * (m ^ 2 - 1) / 12) :
    d = m * (m + 1) * (m + 2) * (m - 3) / 12 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsub_eq : (k + 3) ^ 2 - 1 = (k + 2) * (k + 4) :=
    Nat.sub_eq_of_eq_add (by ring)
  have hdiv2 : 2 ∣ (k + 3) * (k + 3 + 1) :=
    (Nat.even_mul_succ_self (k + 3)).two_dvd
  have hdiv12_curv : 12 ∣ (k + 3) ^ 2 * ((k + 3) ^ 2 - 1) := by
    rw [hsub_eq]
    have h4 : 4 ∣ (k + 3) ^ 2 * ((k + 2) * (k + 4)) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨(2 * t + 3) ^ 2 * ((t + 1) * (t + 2)), ?_⟩
        ring
      · refine ⟨(t + 2) ^ 2 * ((2 * t + 3) * (2 * t + 5)), ?_⟩
        ring
    have h3 : 3 ∣ (k + 3) ^ 2 * ((k + 2) * (k + 4)) := by
      have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q := ⟨k / 3, by omega⟩
        rw [hq]
        refine ⟨(q + 1) * (3 * q + 3) * ((3 * q + 2) * (3 * q + 4)), ?_⟩
        ring
      · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + 1 := ⟨k / 3, by omega⟩
        rw [hq]
        refine ⟨(3 * q + 4) ^ 2 * ((q + 1) * (3 * q + 5)), ?_⟩
        ring
      · obtain ⟨q, hq⟩ : ∃ q, k = 3 * q + 2 := ⟨k / 3, by omega⟩
        rw [hq]
        refine ⟨(3 * q + 5) ^ 2 * ((3 * q + 4) * (q + 2)), ?_⟩
        ring
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3) h4 h3
  have hmul12 : 12 * ((k + 3) * (k + 3 + 1) / 2 + d) =
      12 * ((k + 3) ^ 2 * ((k + 3) ^ 2 - 1) / 12) := congrArg (12 * ·) hrk
  rw [Nat.mul_div_cancel' hdiv12_curv, Nat.mul_add,
    show 12 * ((k + 3) * (k + 3 + 1) / 2) = 6 * (2 * ((k + 3) * (k + 3 + 1) / 2)) from by ring,
    Nat.mul_div_cancel' hdiv2, hsub_eq] at hmul12
  have h12d : 12 * d = (k + 3) * (k + 3 + 1) * (k + 3 + 2) * k := by
    have hpoly : 6 * ((k + 3) * (k + 3 + 1)) +
        (k + 3) * (k + 3 + 1) * (k + 3 + 2) * k =
        (k + 3) ^ 2 * ((k + 2) * (k + 4)) := by ring
    omega
  rw [show k + 3 - 3 = k from by omega, ← h12d, Nat.mul_div_right _ (by decide)]

/-- Exact dimension formula for `weylCurvSubmodule V`:
`m * (m + 1) * (m + 2) * (m - 3) / 12` for `3 ≤ m`. -/
theorem finrank_weylCurvSubmodule (hm : 3 ≤ Module.finrank ℝ V) :
    Module.finrank ℝ (weylCurvSubmodule V) =
      Module.finrank ℝ V * (Module.finrank ℝ V + 1) * (Module.finrank ℝ V + 2) *
        (Module.finrank ℝ V - 3) / 12 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    (V := algebraicCurvatureSubmodule V) (V₂ := BilinForm.symmSubmodule ℝ V)
    (ricciCurvToSymm V)
  rw [range_ricciCurvToSymm_eq_top hm, finrank_top, ker_ricciCurvToSymm,
    BilinForm.finrank_symmSubmodule, finrank_algebraicCurvatureSubmodule] at hrk
  exact weyl_dim_arith (Module.finrank ℝ V) (Module.finrank ℝ (weylCurvSubmodule V)) hm hrk

/-- Exact dimension formula for `weylSubmodule V`:
`m * (m + 1) * (m + 2) * (m - 3) / 12` for `3 ≤ m`. -/
theorem finrank_weylSubmodule (hm : 3 ≤ Module.finrank ℝ V) :
    Module.finrank ℝ (weylSubmodule V) =
      Module.finrank ℝ V * (Module.finrank ℝ V + 1) * (Module.finrank ℝ V + 2) *
        (Module.finrank ℝ V - 3) / 12 :=
  (weylSubmoduleEquivWeylCurv V).finrank_eq.trans (finrank_weylCurvSubmodule hm)

/-- The three `O(V)`-invariant subspaces span `algebraicCurvatureSubmodule V`. -/
theorem algebraicCurvatureSubmodule_eq_sup :
    algebraicCurvatureSubmodule V =
      scalarCurvSubmodule V ⊔ tracelessRicciSubmodule V ⊔ weylSubmodule V := by
  refine le_antisymm ?_ ?_
  · intro r hr
    have hr' : IsAlgebraicCurvature r := mem_algebraicCurvatureSubmodule.mp hr
    have hsplit : r = scalarPart r + tracelessRicciPart r + weyl r := by
      conv_lhs => rw [← weyl_add_tracelessRicciPart_add_scalarPart r]
      abel
    rw [hsplit]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (mem_scalarCurvSubmodule.mpr ⟨isAlgebraicCurvature_scalarPart r, scalarPart_scalarPart r⟩))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (mem_tracelessRicciSubmodule.mpr
          ⟨hr'.tracelessRicciPart, tracelessRicciPart_tracelessRicciPart r⟩))
    · exact Submodule.mem_sup_right (mem_weylSubmodule_iff_weyl_eq.mpr ⟨hr'.weyl, weyl_weyl r⟩)
  · refine sup_le (sup_le scalarCurvSubmodule_le_algebraicCurvature
      tracelessRicciSubmodule_le_algebraicCurvature) weylSubmodule_le_algebraicCurvature

/-- Uniqueness of the scalar/traceless-Ricci/Weyl splitting on `FourTensor V`. -/
theorem curvSubmodules_split_unique {s t w : FourTensor V}
    (hs : s ∈ scalarCurvSubmodule V) (ht : t ∈ tracelessRicciSubmodule V)
    (hw : w ∈ weylSubmodule V) (hsum : s + t + w = 0) :
    s = 0 ∧ t = 0 ∧ w = 0 := by
  rw [mem_scalarCurvSubmodule] at hs
  rw [mem_tracelessRicciSubmodule] at ht
  rw [mem_weylSubmodule_iff_weyl_eq] at hw
  have hs0 : scalarPart (s + t + w) = 0 := by rw [hsum, map_zero]
  have ht0 : tracelessRicciPart (s + t + w) = 0 := by rw [hsum, map_zero]
  have hw0 : weyl (s + t + w) = 0 := by rw [hsum, map_zero]
  have hst : scalarPart t = 0 := by rw [← ht.2, scalarPart_tracelessRicciPart]
  have hsw : scalarPart w = 0 := by rw [← hw.2, scalarPart_weyl]
  have hts : tracelessRicciPart s = 0 := by rw [← hs.2, tracelessRicciPart_scalarPart]
  have htw : tracelessRicciPart w = 0 := by rw [← hw.2, tracelessRicciPart_weyl]
  have hws : weyl s = 0 := by rw [← hs.2, weyl_scalarPart]
  have hwt : weyl t = 0 := by rw [← ht.2, weyl_tracelessRicciPart]
  simp only [map_add, hs.2, ht.2, hw.2, hst, hsw, hts, htw, hws, hwt,
    add_zero, zero_add] at hs0 ht0 hw0
  exact ⟨hs0, ht0, hw0⟩

/-- **Orthogonal Curvature Splitting and Weyl Dimension Theorem**:
For any algebraic curvature tensor `r ∈ algebraicCurvatureSubmodule V` on a finite-dimensional real
inner product space `V` of dimension `m`:
1. `r` splits as `scalarPart r + tracelessRicciPart r + weyl r` into the `O(V)`-invariant
   subspaces `scalarCurvSubmodule V`, `tracelessRicciSubmodule V`, and `weylSubmodule V`,
   given explicitly via Kulkarni-Nomizu products;
2. When `3 ≤ m`, `r = weyl r + kulkarniNomizu (algebraicSchouten V r) (innerₗ V)`;
3. The three summands are pairwise orthogonal in the curvature-endomorphism trace inner product
   (which equals the Hilbert-Schmidt inner product by self-adjointness);
4. `scalarPart`, `tracelessRicciPart`, and `weyl` are `O(V)`-equivariant under every
   `LinearIsometryEquiv`;
5. When `3 ≤ m`, `Module.finrank ℝ (weylSubmodule V) = m * (m + 1) * (m + 2) * (m - 3) / 12`. -/
theorem riemannCurvature_scalarRicciWeyl_orthogSplit (r : algebraicCurvatureSubmodule V) :
    (r.1 = scalarPart r.1 + tracelessRicciPart r.1 + weyl r.1 ∧
      scalarPart r.1 ∈ scalarCurvSubmodule V ∧
      tracelessRicciPart r.1 ∈ tracelessRicciSubmodule V ∧
      weyl r.1 ∈ weylSubmodule V) ∧
    (scalarPart r.1 =
        (scalar r.1 / (2 * (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1))) •
          kulkarniNomizu (innerₗ V) (innerₗ V) ∧
      tracelessRicciPart r.1 =
        ((Module.finrank ℝ V : ℝ) - 2)⁻¹ •
          kulkarniNomizu (tracelessRicci r.1) (innerₗ V)) ∧
    (3 ≤ Module.finrank ℝ V →
      r.1 = weyl r.1 + kulkarniNomizu (algebraicSchouten V r.1) (innerₗ V)) ∧
    (LinearMap.trace ℝ (⋀[ℝ]^2 V)
        (curvatureEndomorphism (tracelessRicciPart r.1) ∘ₗ
          curvatureEndomorphism (scalarPart r.1)) = 0 ∧
      LinearMap.trace ℝ (⋀[ℝ]^2 V)
        (curvatureEndomorphism (weyl r.1) ∘ₗ curvatureEndomorphism (scalarPart r.1)) = 0 ∧
      LinearMap.trace ℝ (⋀[ℝ]^2 V)
        (curvatureEndomorphism (weyl r.1) ∘ₗ
          curvatureEndomorphism (tracelessRicciPart r.1)) = 0) ∧
    (∀ (e : W ≃ₗᵢ[ℝ] V),
      scalarPart (r.1.compContinuousLinearMap fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) =
        (scalarPart r.1).compContinuousLinearMap
          (fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) ∧
      tracelessRicciPart
          (r.1.compContinuousLinearMap fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) =
        (tracelessRicciPart r.1).compContinuousLinearMap
          (fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) ∧
      weyl (r.1.compContinuousLinearMap fun _ ↦ e.toLinearIsometry.toContinuousLinearMap) =
        (weyl r.1).compContinuousLinearMap
          (fun _ ↦ e.toLinearIsometry.toContinuousLinearMap)) ∧
    (3 ≤ Module.finrank ℝ V →
      Module.finrank ℝ (weylSubmodule V) =
        Module.finrank ℝ V * (Module.finrank ℝ V + 1) * (Module.finrank ℝ V + 2) *
          (Module.finrank ℝ V - 3) / 12) := by
  have hr : IsAlgebraicCurvature r.1 := mem_algebraicCurvatureSubmodule.mp r.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · conv_lhs => rw [← weyl_add_tracelessRicciPart_add_scalarPart r.1]
    abel
  · exact mem_scalarCurvSubmodule.mpr ⟨isAlgebraicCurvature_scalarPart r.1,
    scalarPart_scalarPart r.1⟩
  · exact mem_tracelessRicciSubmodule.mpr
      ⟨hr.tracelessRicciPart, tracelessRicciPart_tracelessRicciPart r.1⟩
  · exact mem_weylSubmodule_iff_weyl_eq.mpr ⟨hr.weyl, weyl_weyl r.1⟩
  · refine toLinearMap₄_injective ?_
    ext u v z w
    simp only [toLinearMap₄_apply, scalarPart_apply, smul_apply, constantCurvature_apply,
      kulkarniNomizu_apply, innerₗ_apply_apply, smul_eq_mul]
    by_cases hm0 : Module.finrank ℝ V = 0
    · simp [hm0]
    · by_cases hm1 : Module.finrank ℝ V = 1
      · simp [hm1]
      · have hm0' : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        have hm1' : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm1)
        field_simp
        ring
  · exact tracelessRicciPart_apply r.1
  · intro hm
    exact eq_weyl_add_kulkarniNomizu_algebraicSchouten hm r.1
  · exact trace_curvatureEndomorphism_tracelessRicciPart_comp_scalarPart r.1 r.1
  · exact hr.trace_curvatureEndomorphism_weyl_comp_scalarPart r.1
  · exact hr.trace_curvatureEndomorphism_weyl_comp_tracelessRicciPart r.1
  · intro e
    exact ⟨e.scalarPart_compContinuousLinearMap r.1,
      e.tracelessRicciPart_compContinuousLinearMap r.1,
      e.weyl_compContinuousLinearMap r.1⟩
  · intro hm
    exact finrank_weylSubmodule hm

end AlgebraicSplitting

/-! ### Section 2: Conformal Rescaling Invariance and Weyl-Schouten -/

section ConformalInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The `(1,3)`-Weyl curvature operator `W^g_x(u, v) w` of a smooth Riemannian metric `g`,
characterized by `g.inner x (weylOperator g x u v w) z = W^g_x(u, v, w, z)`. -/
def weylOperator (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  LinearMap.mk₂ ℝ
    (fun u v ↦ bilinFormToEnd ((CovariantDerivative.leviCivitaConnection I M).weylTensor x u v))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

/-- Unapplied definitional equation for `weylOperator`. -/
theorem weylOperator_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    weylOperator g x =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      LinearMap.mk₂ ℝ
        (fun u v ↦ bilinFormToEnd ((CovariantDerivative.leviCivitaConnection I M).weylTensor x u v))
        (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
        (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
        (fun _ _ _ ↦ by simp only [map_add])
        (fun _ _ _ ↦ by simp only [map_smul])) := by
  rfl

/-- Pairing `weylOperator g x u v w` with `z` under `g` recovers the `(0,4)`-Weyl tensor. -/
@[simp]
theorem inner_weylOperator_left
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v w z : TangentSpace I x) :
    g.inner x (weylOperator g x u v w) z =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).weylTensor x u v w z) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  simpa [weylOperator, ContMDiffRiemannianMetric.inner_eq] using
    BilinForm.inner_bilinFormToEnd_left
      ((CovariantDerivative.leviCivitaConnection I M).weylTensor x u v) w z

/-- The `(1,3)`-Weyl operator vanishes at `x` iff the `(0,4)`-Weyl tensor vanishes at `x`. -/
theorem weylOperator_eq_zero_iff_weylTensor_eq_zero
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    weylOperator g x = 0 ↔
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).weylTensor x = 0) := by
  constructor
  · intro h
    ext u v w z
    rw [← inner_weylOperator_left g x u v w z, h]
    simp
  · intro h
    ext u v w
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    have hnorm : ‖weylOperator g x u v w‖ ^ 2 = 0 := by
      rw [ContMDiffRiemannianMetric.norm_sq g x, inner_weylOperator_left g x]
      exact congrArg (fun T ↦ T u v w (weylOperator g x u v w)) h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- **Strict conformal invariance of the `(1,3)`-Weyl operator** (`dim ≠ 2`). -/
theorem weylOperator_rescale
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    weylOperator (g.rescale f hf hf_pos) x = weylOperator g x := by
  ext u v w
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩
  set a := weylOperator (g.rescale f hf hf_pos) x u v w
  set b := weylOperator g x u v w
  have ha : (g.rescale f hf hf_pos).inner x a (a - b) =
      f x * g.inner x b (a - b) := by
    rw [inner_weylOperator_left (g.rescale f hf hf_pos) x,
      g.weylTensor_leviCivitaConnection_rescale hf hf_pos hn x u v w (a - b),
      ← inner_weylOperator_left g x]
  have hb : (g.rescale f hf hf_pos).inner x b (a - b) = f x * g.inner x b (a - b) := by
    rw [ContMDiffRiemannianMetric.rescale_inner]
  have hnorm : ‖a - b‖ ^ 2 = 0 := by
    rw [ContMDiffRiemannianMetric.norm_sq (g.rescale f hf hf_pos) x,
      ← ContMDiffRiemannianMetric.inner_eq (g.rescale f hf hf_pos) x,
      inner_sub_left,
      ContMDiffRiemannianMetric.inner_eq (g.rescale f hf hf_pos) x,
      ContMDiffRiemannianMetric.inner_eq (g.rescale f hf hf_pos) x,
      ha, hb, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- **Conformal Rescaling Invariance and Weyl-Schouten Equivalence**:
For any smooth Riemannian metric `g` on a manifold `M`:
1. Away from dimension `2`, rescaling by `f > 0` scales the `(0,4)`-Weyl tensor by `f`, leaves
   the `(1,3)`-Weyl operator strictly invariant, and preserves the Weyl vanishing locus;
2. In dimension `3`, the Cotton 3-tensor is strictly conformally invariant;
3. On a boundaryless manifold, local conformal flatness is equivalent to vanishing of the Weyl
   tensor (`dim ≥ 4`) and to vanishing of the Cotton tensor (`dim = 3`). -/
theorem weylSchouten_conformalRescaling_invariance
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    (∀ {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      Module.finrank ℝ E ≠ 2 →
      (∀ x u v w z,
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).weylTensor x u v w z) =
        f x * (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨g.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).weylTensor x u v w z)) ∧
      (∀ x, weylOperator (g.rescale f hf hf_pos) x = weylOperator g x) ∧
      (∀ x,
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).weylTensor x) = 0 ↔
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨g.toRiemannianMetric⟩;
          (CovariantDerivative.leviCivitaConnection I M).weylTensor x) = 0)) ∧
    (∀ {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x),
      Module.finrank ℝ E = 3 → ∀ x,
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(g.rescale f hf hf_pos).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).cottonTensor x) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨g.toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).cottonTensor x)) ∧
    (∀ [BoundarylessManifold I M],
      (4 ≤ Module.finrank ℝ E →
        (g.IsLocallyConformallyFlat ↔
          ∀ x, (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
              ⟨g.toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I M).weylTensor x) = 0)) ∧
      (Module.finrank ℝ E = 3 →
        (g.IsLocallyConformallyFlat ↔
          ∀ x, (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
              ⟨g.toRiemannianMetric⟩;
            (CovariantDerivative.leviCivitaConnection I M).cottonTensor x) = 0))) := by
  refine ⟨fun hf hf_pos hn ↦ ⟨?_, ?_, ?_⟩, fun hf hf_pos hn x ↦ ?_, fun {_} ↦ ⟨?_, ?_⟩⟩
  · exact fun x u v w z ↦ g.weylTensor_leviCivitaConnection_rescale hf hf_pos hn x u v w z
  · exact fun x ↦ weylOperator_rescale g hf hf_pos hn x
  · exact fun x ↦ g.weylTensor_leviCivitaConnection_rescale_eq_zero_iff hf hf_pos hn x
  · exact g.cottonTensor_leviCivitaConnection_rescale_of_finrank_eq_three hf hf_pos hn x
  · exact fun h4 ↦ g.isLocallyConformallyFlat_iff_weylTensor_eq_zero h4
  · exact fun h3 ↦ g.isLocallyConformallyFlat_iff_cottonTensor_eq_zero h3

end ConformalInvariance

/-! ### Section 3: Linearized Weyl Symbol and Normal-Coordinate Multi-Jet Surjectivity -/

section LinearizedJetDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def linearizedRiemannLinearMap (p : E) (h : E → E →L[ℝ] E →L[ℝ] ℝ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ E) ℝ :=
  let H := fderiv ℝ (fderiv ℝ h) p
  MultilinearMap.mk'
    (fun m ↦ (1 / 2 : ℝ) *
      (H (m 0) (m 2) (m 1) (m 3) + H (m 1) (m 3) (m 0) (m 2) -
       H (m 0) (m 3) (m 1) (m 2) - H (m 1) (m 2) (m 0) (m 3)))
    (fun m i x y ↦ by
      fin_cases i <;> simp <;> ring)
    (fun m i c x ↦ by
      fin_cases i <;> simp [smul_eq_mul] <;> ring)

private def evalBilinCLM (c d : E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ d |>.comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c)

private theorem sndFDeriv_eval_eq {h : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}
    (hh : ContDiffAt ℝ 2 h p) (a b c d : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ h x c d) y a) p b =
      fderiv ℝ (fderiv ℝ h) p a b c d := by
  have hev : (fun y ↦ fderiv ℝ (fun x ↦ h x c d) y a) =ᶠ[𝓝 p]
      (fun y ↦ (fderiv ℝ h y a) c d) := by
    filter_upwards [(hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun y hy ↦
      hy.differentiableAt (by simp)] with y hy
    change fderiv ℝ (evalBilinCLM c d ∘ h) y a = _
    rw [(evalBilinCLM c d).fderiv_comp_left hy]
    rfl
  rw [hev.fderiv_eq]
  have hder : DifferentiableAt ℝ (fderiv ℝ h) p :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  let ev1 : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (evalBilinCLM c d).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) a)
  change fderiv ℝ (ev1 ∘ fderiv ℝ h) p b = _
  rw [ev1.fderiv_comp_left hder]
  change (fderiv ℝ (fderiv ℝ h) p b a) c d = fderiv ℝ (fderiv ℝ h) p a b c d
  have hsymm : IsSymmSndFDerivAt ℝ h p := hh.isSymmSndFDerivAt (by simp)
  rw [hsymm.eq b a]

private theorem sndFDeriv_symm_last {p : E} {h : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : ∀ x u v, h x u v = h x v u) (hh : ContDiffAt ℝ 2 h p) (a b c d : E) :
    fderiv ℝ (fderiv ℝ h) p a b c d = fderiv ℝ (fderiv ℝ h) p a b d c := by
  rw [← sndFDeriv_eval_eq hh a b c d, ← sndFDeriv_eval_eq hh a b d c]
  have hfn : (fun x ↦ h x c d) = (fun x ↦ h x d c) := funext fun x ↦ hsymm x c d
  rw [hfn]

private def jetInnerBilin (r : FourTensor E) (a b : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v ↦ (1 / 3 : ℝ) * r ![a, u, b, v])
      (fun _ _ _ ↦ by rw [apply_add_second]; ring)
      (fun _ _ _ ↦ by rw [apply_smul_second]; ring)
      (fun _ _ _ ↦ by rw [apply_add_fourth]; ring)
      (fun _ _ _ ↦ by rw [apply_smul_fourth]; ring))
    ((1 / 3 : ℝ) * ‖r‖ * ‖a‖ * ‖b‖)
    (fun u v ↦ by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs, abs_mul]
      have h1 : |r ![a, u, b, v]| ≤ ‖r‖ * (‖a‖ * ‖u‖ * ‖b‖ * ‖v‖) := by
        simpa [Fin.prod_univ_four, mul_assoc] using r.le_opNorm ![a, u, b, v]
      have h3 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
      rw [h3]
      nlinarith [norm_nonneg a, norm_nonneg u, norm_nonneg b, norm_nonneg v, norm_nonneg r])

private def jetOuterBilin (r : FourTensor E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (jetInnerBilin r)
      (fun _ _ _ ↦ by ext _ _; simp [jetInnerBilin, apply_add_first]; ring)
      (fun _ _ _ ↦ by ext _ _; simp [jetInnerBilin, apply_smul_first]; ring)
      (fun _ _ _ ↦ by ext _ _; simp [jetInnerBilin, apply_add_third]; ring)
      (fun _ _ _ ↦ by ext _ _; simp [jetInnerBilin, apply_smul_third]; ring))
    ((1 / 3 : ℝ) * ‖r‖)
    (fun a b ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [LinearMap.mk₂_apply, jetInnerBilin, LinearMap.mkContinuous₂_apply,
        Real.norm_eq_abs, abs_mul]
      have h1 : |r ![a, u, b, v]| ≤ ‖r‖ * (‖a‖ * ‖u‖ * ‖b‖ * ‖v‖) := by
        simpa [Fin.prod_univ_four, mul_assoc] using r.le_opNorm ![a, u, b, v]
      have h3 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
      rw [h3]
      calc (1 / 3 : ℝ) * |r ![a, u, b, v]|
          ≤ (1 / 3 : ℝ) * (‖r‖ * (‖a‖ * ‖u‖ * ‖b‖ * ‖v‖)) := by gcongr
        _ = (1 / 3 : ℝ) * ‖r‖ * ‖a‖ * ‖b‖ * ‖u‖ * ‖v‖ := by ring)

private theorem jetOuterBilin_apply (r : FourTensor E) (a b u v : E) :
    jetOuterBilin r a b u v = (1 / 3 : ℝ) * r ![a, u, b, v] := by
  simp [jetOuterBilin, jetInnerBilin]

/-- The normal-coordinate quadratic metric jet at `p` associated with `r : FourTensor E`:
`quadraticMetricJet p r x u v = (1 / 3) * r ![x - p, u, x - p, v]`. -/
def quadraticMetricJet (p : E) (r : FourTensor E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  jetOuterBilin r (x - p) (x - p)

/-- Evaluation of `quadraticMetricJet`. -/
@[simp]
theorem quadraticMetricJet_apply (p : E) (r : FourTensor E) (x u v : E) :
    quadraticMetricJet p r x u v = (1 / 3 : ℝ) * r ![x - p, u, x - p, v] :=
  jetOuterBilin_apply r (x - p) (x - p) u v

/-- `quadraticMetricJet p r` vanishes at `p`. -/
@[simp]
theorem quadraticMetricJet_self (p : E) (r : FourTensor E) :
    quadraticMetricJet p r p = 0 := by
  ext u v
  simp only [quadraticMetricJet_apply, sub_self, zero_apply]
  have h0 : r ![0, u, 0, v] = 0 := by
    simpa using r.apply_smul_first u 0 v 0 (0 : ℝ)
  rw [h0, mul_zero]

/-- For an algebraic curvature tensor `r`, `quadraticMetricJet p r` is symmetric in `(u, v)`. -/
theorem quadraticMetricJet_symm {p : E} {r : FourTensor E} (hr : IsAlgebraicCurvature r)
    (x u v : E) :
    quadraticMetricJet p r x u v = quadraticMetricJet p r x v u := by
  simp only [quadraticMetricJet_apply]
  rw [hr.swap_pairs (x - p) u (x - p) v]

/-- `quadraticMetricJet p r` is `C^∞` smooth on `E`. -/
theorem contDiff_quadraticMetricJet (p : E) (r : FourTensor E) :
    ContDiff ℝ ∞ (quadraticMetricJet p r) :=
  (jetOuterBilin r).isBoundedBilinearMap.contDiff.comp
    ((contDiff_id.sub contDiff_const).prodMk (contDiff_id.sub contDiff_const))

private theorem fderiv_quadraticMetricJet_eq (p : E) (r : FourTensor E) (x : E) :
    fderiv ℝ (quadraticMetricJet p r) x =
      (jetOuterBilin r + (jetOuterBilin r).flip) (x - p) := by
  have hdiff : HasFDerivAt (fun y ↦ y - p) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const p
  have hf := (jetOuterBilin r).hasFDerivAt_of_bilinear hdiff hdiff
  change fderiv ℝ (fun y ↦ jetOuterBilin r (y - p) (y - p)) x = _
  rw [hf.fderiv]
  ext a u v
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]

/-- The first derivative of `quadraticMetricJet p r` vanishes at `p`. -/
@[simp]
theorem fderiv_quadraticMetricJet_self (p : E) (r : FourTensor E) :
    fderiv ℝ (quadraticMetricJet p r) p = 0 := by
  rw [fderiv_quadraticMetricJet_eq, sub_self, map_zero]

variable (E) in
/-- The submodule of smooth, compactly supported, pointwise symmetric `(0,2)`-tensor fields on
`E`. -/
def compactSymmTensorSubmodule : Submodule ℝ (E → E →L[ℝ] E →L[ℝ] ℝ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x u v, h x u v = h x v u)}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, fun _ _ _ ↦ rfl⟩
  add_mem' h1 h2 := ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun x u v ↦ by
    simp only [Pi.add_apply, add_apply, h1.2.2 x u v, h2.2.2 x u v]⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.1.smul_left, fun x u v ↦ by
    simp only [Pi.smul_apply, smul_apply, h.2.2 x u v]⟩

/-- Membership in `compactSymmTensorSubmodule E`. -/
@[simp]
theorem mem_compactSymmTensorSubmodule {h : E → E →L[ℝ] E →L[ℝ] ℝ} :
    h ∈ compactSymmTensorSubmodule E ↔
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x u v, h x u v = h x v u) := Iff.rfl

end LinearizedJetDefs

section LinearizedMultiJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The second-order linearized Riemann curvature tensor of a metric perturbation `h` at `p`:
`(D R_p(h))(u, v, z, w) = (1/2) * (H_p(u,z,v,w) + H_p(v,w,u,z) - H_p(u,w,v,z) - H_p(v,z,u,w))`
where `H_p = fderiv ℝ (fderiv ℝ h) p`. -/
def linearizedRiemannAt (p : E) (h : E → E →L[ℝ] E →L[ℝ] ℝ) : FourTensor E :=
  { linearizedRiemannLinearMap p h with
    cont := (linearizedRiemannLinearMap p h).continuous_of_finiteDimensional }

/-- Evaluation formula for `linearizedRiemannAt`. -/
@[simp]
theorem linearizedRiemannAt_apply (p : E) (h : E → E →L[ℝ] E →L[ℝ] ℝ) (u v z w : E) :
    linearizedRiemannAt p h ![u, v, z, w] =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fderiv ℝ h) p u z v w + fderiv ℝ (fderiv ℝ h) p v w u z -
         fderiv ℝ (fderiv ℝ h) p u w v z - fderiv ℝ (fderiv ℝ h) p v z u w) := by
  rfl

/-- Evaluation of `linearizedRiemannAt` in terms of componentwise second Fréchet derivatives
`H_p(a, b, c, d) = fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ h x c d) y a) p b`. -/
theorem linearizedRiemannAt_apply_eq_eval_hessian {p : E} {h : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hh : ContDiffAt ℝ 2 h p) (u v z w : E) :
    linearizedRiemannAt p h ![u, v, z, w] =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ h x v w) y u) p z +
         fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ h x u z) y v) p w -
         fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ h x v z) y u) p w -
         fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ h x u w) y v) p z) := by
  simp only [linearizedRiemannAt_apply, sndFDeriv_eval_eq hh]

/-- For a `C²` symmetric `(0,2)`-tensor perturbation `h`, `linearizedRiemannAt p h` is an
algebraic curvature tensor. -/
theorem isAlgebraicCurvature_linearizedRiemannAt {p : E} {h : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hh : ContDiffAt ℝ 2 h p) (hsymm : ∀ x u v, h x u v = h x v u) :
    IsAlgebraicCurvature (linearizedRiemannAt p h) := by
  have hs1 : IsSymmSndFDerivAt ℝ h p := hh.isSymmSndFDerivAt (by simp)
  have hs2 := sndFDeriv_symm_last hsymm hh
  refine ⟨fun u v z w ↦ ?_, fun u v z w ↦ ?_, fun u v z w ↦ ?_, fun u v z w ↦ ?_⟩
  · simp only [linearizedRiemannAt_apply]; ring
  · simp only [linearizedRiemannAt_apply]; ring
  · simp only [linearizedRiemannAt_apply]
    rw [hs1.eq z u, hs1.eq w v, hs1.eq z v, hs1.eq w u,
      hs2 u z w v, hs2 v w z u, hs2 v z w u, hs2 u w z v]
    ring
  · simp only [linearizedRiemannAt_apply]
    rw [hs1.eq v u, hs1.eq z u, hs1.eq z v,
      hs2 v w z u, hs2 u w z v, hs2 z w u v]
    ring

/-- Locality of `linearizedRiemannAt` under eventual equality near `p`. -/
theorem linearizedRiemannAt_congr_nhds {p : E} {h₁ h₂ : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : h₁ =ᶠ[𝓝 p] h₂) :
    linearizedRiemannAt p h₁ = linearizedRiemannAt p h₂ := by
  have hf : fderiv ℝ h₁ =ᶠ[𝓝 p] fderiv ℝ h₂ :=
    h.eventually_nhds.mono fun _ hy ↦ Filter.EventuallyEq.fderiv_eq hy
  have hff : fderiv ℝ (fderiv ℝ h₁) p = fderiv ℝ (fderiv ℝ h₂) p := hf.fderiv_eq
  ext m
  rw [← FinVec.etaExpand_eq m]
  change linearizedRiemannAt p h₁ ![m 0, m 1, m 2, m 3] =
    linearizedRiemannAt p h₂ ![m 0, m 1, m 2, m 3]
  simp only [linearizedRiemannAt_apply, hff]

/-- **Exact symbol inversion for the linearized Riemann tensor**:
for every algebraic curvature tensor `r`, `linearizedRiemannAt p (quadraticMetricJet p r) = r`. -/
theorem linearizedRiemannAt_quadraticMetricJet (p : E) {r : FourTensor E}
    (hr : IsAlgebraicCurvature r) :
    linearizedRiemannAt p (quadraticMetricJet p r) = r := by
  have hf2 : fderiv ℝ (fderiv ℝ (quadraticMetricJet p r)) p =
      jetOuterBilin r + (jetOuterBilin r).flip := by
    have heq : fderiv ℝ (quadraticMetricJet p r) =
        fun x ↦ (jetOuterBilin r + (jetOuterBilin r).flip) (x - p) :=
      funext (fderiv_quadraticMetricJet_eq p r)
    rw [heq]
    have hcomp := (jetOuterBilin r + (jetOuterBilin r).flip).comp_hasFDerivAt
      ((hasFDerivAt_id p).sub_const p)
    change fderiv ℝ ((jetOuterBilin r + (jetOuterBilin r).flip) ∘ fun x ↦ x - p) p = _
    simpa [ContinuousLinearMap.comp_id] using hcomp.fderiv
  ext m
  rw [← FinVec.etaExpand_eq m]
  change linearizedRiemannAt p (quadraticMetricJet p r) ![m 0, m 1, m 2, m 3] =
    r ![m 0, m 1, m 2, m 3]
  simp only [linearizedRiemannAt_apply, hf2, add_apply, ContinuousLinearMap.flip_apply,
    jetOuterBilin_apply]
  set u := m 0; set v := m 1; set z := m 2; set w := m 3
  have h1 : r ![v, u, w, z] = r ![u, v, z, w] := by
    rw [hr.antisymm_first v u w z, hr.antisymm_last u v w z]; ring
  have h2 : r ![u, v, w, z] = -r ![u, v, z, w] := hr.antisymm_last u v w z
  have h3 : r ![v, u, z, w] = -r ![u, v, z, w] := hr.antisymm_first v u z w
  have h4 : r ![z, v, u, w] = -r ![v, z, u, w] := hr.antisymm_first z v u w
  have h5 : r ![w, u, v, z] = -r ![v, z, u, w] := by
    rw [hr.swap_pairs w u v z, hr.antisymm_last v z w u]
  have h6 : r ![w, v, u, z] = r ![z, u, v, w] := by
    rw [hr.swap_pairs w v u z, hr.antisymm_last u z w v, hr.antisymm_first u z v w]; ring
  have hcyc := hr.cyclic_eq_zero u v z w
  linear_combination (1 / 6 : ℝ) * (h1 - h2 - h3 + h4 + h5 - h6 - 2 * hcyc)

/-- The linearized Weyl tensor `linearizedWeylAt p h := FourTensor.weyl (linearizedRiemannAt p h)`
at a point `p`. -/
def linearizedWeylAt (p : E) (h : E → E →L[ℝ] E →L[ℝ] ℝ) : FourTensor E :=
  weyl (linearizedRiemannAt p h)

/-- Unapplied definitional equation for `linearizedWeylAt`. -/
theorem linearizedWeylAt_def (p : E) (h : E → E →L[ℝ] E →L[ℝ] ℝ) :
    linearizedWeylAt p h = weyl (linearizedRiemannAt p h) := by
  rfl

/-- Evaluation of `linearizedWeylAt`. -/
@[simp]
theorem linearizedWeylAt_apply (p : E) (h : E → E →L[ℝ] E →L[ℝ] ℝ) :
    linearizedWeylAt p h = weyl (linearizedRiemannAt p h) := by
  rfl

/-- For a `C²` symmetric perturbation `h`, `linearizedWeylAt p h` belongs to `weylSubmodule E`. -/
theorem linearizedWeylAt_mem_weylSubmodule {p : E} {h : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hh : ContDiffAt ℝ 2 h p) (hsymm : ∀ x u v, h x u v = h x v u) :
    linearizedWeylAt p h ∈ weylSubmodule E :=
  mem_weylSubmodule_iff_weyl_eq.mpr
    ⟨(isAlgebraicCurvature_linearizedRiemannAt hh hsymm).weyl, weyl_weyl _⟩

/-- Locality of `linearizedWeylAt` under eventual equality near `p`. -/
theorem linearizedWeylAt_congr_nhds {p : E} {h₁ h₂ : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h : h₁ =ᶠ[𝓝 p] h₂) :
    linearizedWeylAt p h₁ = linearizedWeylAt p h₂ := by
  simp only [linearizedWeylAt_apply, linearizedRiemannAt_congr_nhds h]

/-- **Exact symbol inversion for the linearized Weyl tensor**:
for every `w ∈ weylSubmodule E`, `linearizedWeylAt p (quadraticMetricJet p w) = w`. -/
theorem linearizedWeylAt_quadraticMetricJet (p : E) {w : FourTensor E}
    (hw : w ∈ weylSubmodule E) :
    linearizedWeylAt p (quadraticMetricJet p w) = w := by
  have hw' := mem_weylSubmodule_iff_weyl_eq.mp hw
  rw [linearizedWeylAt_apply, linearizedRiemannAt_quadraticMetricJet p hw'.1, hw'.2]

private theorem linearizedRiemannAt_add {p : E} {h₁ h₂ : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂) :
    linearizedRiemannAt p (h₁ + h₂) = linearizedRiemannAt p h₁ + linearizedRiemannAt p h₂ := by
  have hd1 : Differentiable ℝ h₁ := hh₁.differentiable (by simp)
  have hd2 : Differentiable ℝ h₂ := hh₂.differentiable (by simp)
  have hf1 : DifferentiableAt ℝ (fderiv ℝ h₁) p :=
    (hh₁.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) p
  have hf2 : DifferentiableAt ℝ (fderiv ℝ h₂) p :=
    (hh₂.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) p
  have heq : fderiv ℝ (h₁ + h₂) = fderiv ℝ h₁ + fderiv ℝ h₂ := by
    ext x v
    simp [fderiv_add (hd1 x) (hd2 x)]
  have hff : fderiv ℝ (fderiv ℝ (h₁ + h₂)) p =
      fderiv ℝ (fderiv ℝ h₁) p + fderiv ℝ (fderiv ℝ h₂) p := by
    rw [heq, fderiv_add hf1 hf2]
  ext m
  rw [← FinVec.etaExpand_eq m]
  change linearizedRiemannAt p (h₁ + h₂) ![m 0, m 1, m 2, m 3] =
    (linearizedRiemannAt p h₁ + linearizedRiemannAt p h₂) ![m 0, m 1, m 2, m 3]
  simp only [linearizedRiemannAt_apply, add_apply, hff]
  ring

private theorem linearizedRiemannAt_smul {p : E} (c : ℝ) {h : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hh : ContDiff ℝ ∞ h) :
    linearizedRiemannAt p (c • h) = c • linearizedRiemannAt p h := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ h) p :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) p
  have heq : fderiv ℝ (c • h) = c • fderiv ℝ h := by
    ext x v
    simp [fderiv_const_smul (hd x)]
  have hff : fderiv ℝ (fderiv ℝ (c • h)) p = c • fderiv ℝ (fderiv ℝ h) p := by
    rw [heq, fderiv_const_smul hf]
  ext m
  rw [← FinVec.etaExpand_eq m]
  change linearizedRiemannAt p (c • h) ![m 0, m 1, m 2, m 3] =
    (c • linearizedRiemannAt p h) ![m 0, m 1, m 2, m 3]
  simp only [linearizedRiemannAt_apply, smul_apply, hff, smul_eq_mul]
  ring

/-- The multi-point linearized Weyl evaluation linear map from `compactSymmTensorSubmodule E`
to `Fin N → weylSubmodule E`. -/
def multiPointLinearizedWeylMap {N : ℕ} (p : Fin N → E) :
    compactSymmTensorSubmodule E →ₗ[ℝ] (Fin N → weylSubmodule E) where
  toFun h a := ⟨linearizedWeylAt (p a) h.1,
    linearizedWeylAt_mem_weylSubmodule (h.2.1.contDiffAt.of_le (by simp)) h.2.2.2⟩
  map_add' h₁ h₂ := by
    ext a m
    change linearizedWeylAt (p a) (h₁.1 + h₂.1) m =
      (linearizedWeylAt (p a) h₁.1 + linearizedWeylAt (p a) h₂.1) m
    simp only [linearizedWeylAt_apply, linearizedRiemannAt_add h₁.2.1 h₂.2.1, map_add]
  map_smul' c h := by
    ext a m
    change linearizedWeylAt (p a) (c • h.1) m = (c • linearizedWeylAt (p a) h.1) m
    simp only [linearizedWeylAt_apply, linearizedRiemannAt_smul c h.2.1, map_smul]

/-- Evaluation of `multiPointLinearizedWeylMap`. -/
@[simp]
theorem multiPointLinearizedWeylMap_apply {N : ℕ} (p : Fin N → E)
    (h : compactSymmTensorSubmodule E) (a : Fin N) :
    (multiPointLinearizedWeylMap p h a).1 = linearizedWeylAt (p a) h.1 := by
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem exists_disjoint_bump_radius {N : ℕ} (p : Fin N → E)
    (hp : Function.Injective p) :
    ∃ r > (0 : ℝ), ∀ a b : Fin N, a ≠ b → 2 * r < dist (p a) (p b) := by
  by_cases hN : N ≤ 1
  · refine ⟨1, one_pos, fun a b hab ↦ ?_⟩
    exact absurd (Fin.ext (by omega)) hab
  · let S := (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter fun q ↦ q.1 ≠ q.2
    have hS : S.Nonempty := by
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h01⟩⟩
    let D := S.image fun q ↦ dist (p q.1) (p q.2)
    have hD : D.Nonempty := hS.image _
    let δ := D.min' hD
    have hδ_pos : 0 < D.min' hD := by
      have hmem := Finset.min'_mem D hD
      rw [Finset.mem_image] at hmem
      obtain ⟨q, hq, hqeq⟩ := hmem
      rw [← hqeq]
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      exact dist_pos.mpr fun hpeq ↦ hne (hp hpeq)
    refine ⟨δ / 3, by positivity, fun a b hab ↦ ?_⟩
    have hmem : dist (p a) (p b) ∈ D := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab⟩, rfl⟩
    have hle : δ ≤ dist (p a) (p b) := Finset.min'_le D _ hmem
    linarith

/-- **Normal-Coordinate Cutoff Multi-Jet Surjectivity Theorem**:
For any `N : ℕ`, any injective collection of basepoints `p : Fin N → E`, and any target tuple
`W : Fin N → weylSubmodule E`, there exists a smooth compactly supported symmetric `(0,2)`-tensor
perturbation `h ∈ compactSymmTensorSubmodule E` vanishing to first order at every `p a`
(`h (p a) = 0` and `fderiv ℝ h (p a) = 0`) such that `linearizedWeylAt (p a) h = (W a).1` for all
`a : Fin N`. In particular, `multiPointLinearizedWeylMap p` is surjective onto
`Fin N → weylSubmodule E`. -/
theorem linearizedWeyl_normalCoordCutoff_multiJetSurj (N : ℕ) (p : Fin N → E)
    (hp : Function.Injective p) (W : Fin N → weylSubmodule E) :
    (∃ h : E → E →L[ℝ] E →L[ℝ] ℝ,
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x u v, h x u v = h x v u) ∧
      (∀ a, h (p a) = 0) ∧ (∀ a, fderiv ℝ h (p a) = 0) ∧
      (∀ a, linearizedWeylAt (p a) h = (W a).1)) ∧
    Function.Surjective (multiPointLinearizedWeylMap p) := by
  have hex : ∀ (W' : Fin N → weylSubmodule E),
      ∃ h : E → E →L[ℝ] E →L[ℝ] ℝ,
        ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x u v, h x u v = h x v u) ∧
        (∀ a, h (p a) = 0) ∧ (∀ a, fderiv ℝ h (p a) = 0) ∧
        (∀ a, linearizedWeylAt (p a) h = (W' a).1) := by
    intro W'
    obtain ⟨r, hr_pos, hr_sep⟩ := exists_disjoint_bump_radius p hp
    let χ : ∀ a : Fin N, ContDiffBump (p a) := fun _ ↦ ⟨r / 2, r, by positivity, by linarith⟩
    let h : E → E →L[ℝ] E →L[ℝ] ℝ :=
      fun x ↦ ∑ a : Fin N, (χ a x) • quadraticMetricJet (p a) (W' a).1 x
    have hcont : ContDiff ℝ ∞ h := by
      refine ContDiff.sum fun a _ ↦ ?_
      exact (χ a).contDiff.smul (contDiff_quadraticMetricJet (p a) (W' a).1)
    have hsupp : HasCompactSupport h := by
      have hsum : h = ∑ a : Fin N, fun x ↦ (χ a x) • quadraticMetricJet (p a) (W' a).1 x := by
        ext x u v
        simp [h]
      rw [hsum]
      refine HasCompactSupport.finset_sum fun a _ ↦ ?_
      exact (χ a).hasCompactSupport.smul_right
    have hsymm : ∀ x u v, h x u v = h x v u := by
      intro x u v
      simp only [h, sum_apply, smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [quadraticMetricJet_symm (mem_weylSubmodule.mp (W' a).2).1 x u v]
    have hlocal : ∀ a₀ : Fin N, h =ᶠ[𝓝 (p a₀)] quadraticMetricJet (p a₀) (W' a₀).1 := by
      intro a₀
      have hball : Metric.ball (p a₀) (r / 2) ∈ 𝓝 (p a₀) :=
        Metric.ball_mem_nhds (p a₀) (by positivity)
      filter_upwards [hball] with x hx
      have hmem : x ∈ Metric.closedBall (p a₀) (χ a₀).rIn := le_of_lt (Metric.mem_ball.mp hx)
      have hone : χ a₀ x = 1 := (χ a₀).one_of_mem_closedBall hmem
      have hzero : ∀ b : Fin N, b ≠ a₀ → χ b x = 0 := by
        intro b hb
        refine (χ b).zero_of_le_dist ?_
        have hsep := hr_sep a₀ b hb.symm
        have hxdist : dist x (p a₀) < r / 2 := Metric.mem_ball.mp hx
        have htri : dist (p a₀) (p b) ≤ dist (p a₀) x + dist x (p b) := dist_triangle _ _ _
        rw [dist_comm (p a₀) x] at htri
        change r ≤ dist x (p b)
        linarith
      simp only [h]
      rw [Finset.sum_eq_single a₀]
      · rw [hone, one_smul]
      · intro b _ hb
        rw [hzero b hb, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ a₀) hnot
    refine ⟨h, hcont, hsupp, hsymm, ?_, ?_, ?_⟩
    · intro a
      rw [(hlocal a).eq_of_nhds, quadraticMetricJet_self]
    · intro a
      rw [(hlocal a).fderiv_eq, fderiv_quadraticMetricJet_self]
    · intro a
      rw [linearizedWeylAt_congr_nhds (hlocal a),
        linearizedWeylAt_quadraticMetricJet (p a) (W' a).2]
  refine ⟨hex W, fun W' ↦ ?_⟩
  obtain ⟨h, hcont, hsupp, hsymm, _, _, hweyl⟩ := hex W'
  refine ⟨⟨h, hcont, hsupp, hsymm⟩, ?_⟩
  funext a
  exact Subtype.ext (hweyl a)

end LinearizedMultiJet

/-! ### Section 4: Dimension-4 Ten-Dimensional Weyl Witness and Unbounded Codimension -/

section DimensionFourWitness

/-- Symmetric rank-2 projection bilinear form onto the first two coordinate axes of
`EuclideanSpace ℝ (Fin 4)`. -/
def fourDimProjBilin : BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  LinearMap.mk₂ ℝ
    (fun u v ↦ ⟪b 0, u⟫ * ⟪b 0, v⟫ + ⟪b 1, u⟫ * ⟪b 1, v⟫)
    (fun _ _ _ ↦ by simp only [inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [real_inner_smul_right]; ring)
    (fun _ _ _ ↦ by simp only [inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [real_inner_smul_right]; ring)

/-- Symmetry of `fourDimProjBilin`. -/
theorem fourDimProjBilin_isSymm : fourDimProjBilin.IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [fourDimProjBilin, LinearMap.mk₂_apply]
  ring

/-- Pointwise evaluation formula for `fourDimProjBilin`. -/
theorem fourDimProjBilin_apply (u v : EuclideanSpace ℝ (Fin 4)) :
    fourDimProjBilin u v =
      ⟪EuclideanSpace.basisFun (Fin 4) ℝ 0, u⟫ * ⟪EuclideanSpace.basisFun (Fin 4) ℝ 0, v⟫ +
      ⟪EuclideanSpace.basisFun (Fin 4) ℝ 1, u⟫ * ⟪EuclideanSpace.basisFun (Fin 4) ℝ 1, v⟫ := by
  rfl

/-- Basis matrix of `fourDimProjBilin` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 4)`. -/
theorem fourDimProjBilin_apply_basis (i j : Fin 4) :
    fourDimProjBilin (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j) =
      (if i = 0 ∧ j = 0 then 1 else 0) + (if i = 1 ∧ j = 1 then 1 else 0) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : ∀ u v : Fin 4, ⟪b u, b v⟫ = if u = v then 1 else 0 :=
    fun u v ↦ orthonormal_iff_ite.mp b.orthonormal u v
  change ⟪b 0, b i⟫ * ⟪b 0, b j⟫ + ⟪b 1, b i⟫ * ⟪b 1, b j⟫ = _
  simp only [hb]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit nonzero Weyl curvature tensor in `EuclideanSpace ℝ (Fin 4)`. -/
def fourDimWeylWitness : FourTensor (EuclideanSpace ℝ (Fin 4)) :=
  weyl (kulkarniNomizu fourDimProjBilin fourDimProjBilin)

/-- Unapplied definitional equation for `fourDimWeylWitness`. -/
theorem fourDimWeylWitness_def :
    fourDimWeylWitness = weyl (kulkarniNomizu fourDimProjBilin fourDimProjBilin) := by
  rfl

/-- `fourDimWeylWitness` belongs to `weylSubmodule (EuclideanSpace ℝ (Fin 4))`. -/
theorem fourDimWeylWitness_mem_weylSubmodule :
    fourDimWeylWitness ∈ weylSubmodule (EuclideanSpace ℝ (Fin 4)) := by
  have hr : IsAlgebraicCurvature (kulkarniNomizu fourDimProjBilin fourDimProjBilin) :=
    isAlgebraicCurvature_kulkarniNomizu fourDimProjBilin_isSymm fourDimProjBilin_isSymm
  exact mem_weylSubmodule_iff_weyl_eq.mpr ⟨hr.weyl, weyl_weyl _⟩

/-- `fourDimWeylWitness` is nonzero
(specifically, `fourDimWeylWitness ![e₂, e₃, e₂, e₃] = 2 / 3`). -/
theorem fourDimWeylWitness_ne_zero : fourDimWeylWitness ≠ 0 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let r₀ := kulkarniNomizu fourDimProjBilin fourDimProjBilin
  have hr₀_apply (i j k l : Fin 4) :
      r₀ ![b i, b j, b k, b l] =
        fourDimProjBilin (b i) (b k) * fourDimProjBilin (b j) (b l) +
        fourDimProjBilin (b j) (b l) * fourDimProjBilin (b i) (b k) -
        fourDimProjBilin (b i) (b l) * fourDimProjBilin (b j) (b k) -
        fourDimProjBilin (b j) (b k) * fourDimProjBilin (b i) (b l) :=
    kulkarniNomizu_apply fourDimProjBilin fourDimProjBilin (b i) (b j) (b k) (b l)
  have hb_inner : ∀ u v : Fin 4, ⟪b u, b v⟫ = if u = v then 1 else 0 :=
    fun u v ↦ orthonormal_iff_ite.mp b.orthonormal u v
  have h23 : r₀ ![b 2, b 3, b 2, b 3] = 0 := by
    rw [hr₀_apply]
    simp only [b, fourDimProjBilin_apply_basis]
    norm_num
  have hric (i j : Fin 4) :
      ricci r₀ (b i) (b j) = ∑ k : Fin 4, r₀ ![b k, b i, b k, b j] :=
    ricci_apply_orthonormalBasis b r₀ (b i) (b j)
  have hric22 : ricci r₀ (b 2) (b 2) = 0 := by
    rw [hric, Fin.sum_univ_four]
    simp only [hr₀_apply]
    simp only [b, fourDimProjBilin_apply_basis]
    norm_num
  have hric33 : ricci r₀ (b 3) (b 3) = 0 := by
    rw [hric, Fin.sum_univ_four]
    simp only [hr₀_apply]
    simp only [b, fourDimProjBilin_apply_basis]
    norm_num
  have hric23 : ricci r₀ (b 2) (b 3) = 0 := by
    rw [hric, Fin.sum_univ_four]
    simp only [hr₀_apply]
    simp only [b, fourDimProjBilin_apply_basis]
    norm_num
  have hric32 : ricci r₀ (b 3) (b 2) = 0 := by
    rw [hric, Fin.sum_univ_four]
    simp only [hr₀_apply]
    simp only [b, fourDimProjBilin_apply_basis]
    norm_num
  have hscal : scalar r₀ = 4 := by
    rw [scalar_apply_orthonormalBasis b r₀, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hr₀_apply]
    simp only [b, fourDimProjBilin_apply_basis]
    norm_num
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by
    simp
  have hval : fourDimWeylWitness ![b 2, b 3, b 2, b 3] = (2 / 3 : ℝ) := by
    rw [fourDimWeylWitness_def, weyl_apply, sub_apply, sub_apply, scalarPart_apply,
      tracelessRicciPart_apply, smul_apply, smul_apply, constantCurvature_apply,
      tracelessRicci_apply, hdim, hscal, h23]
    dsimp only [r₀] at hric22 hric33 hric23 hric32
    simp only [kulkarniNomizu_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      innerₗ_apply_apply, smul_eq_mul, hric22, hric33, hric23, hric32, hb_inner]
    norm_num
  intro h0
  have hz : fourDimWeylWitness ![b 2, b 3, b 2, b 3] = 0 := by rw [h0]; rfl
  rw [hval] at hz
  norm_num at hz

/-- In dimension `4`, `weylSubmodule (EuclideanSpace ℝ (Fin 4))` has dimension `10`. -/
theorem finrank_weylSubmodule_fin_four :
    Module.finrank ℝ (weylSubmodule (EuclideanSpace ℝ (Fin 4))) = 10 := by
  have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have h := finrank_weylSubmodule (V := EuclideanSpace ℝ (Fin 4)) (by omega)
  rw [h4] at h
  norm_num at h
  exact h

/-- `weylSubmodule (EuclideanSpace ℝ (Fin 4))` is nontrivial, witnessed by
`fourDimWeylWitness`. -/
theorem nontrivial_weylSubmodule_fin_four :
    Nontrivial (weylSubmodule (EuclideanSpace ℝ (Fin 4))) :=
  ⟨⟨⟨fourDimWeylWitness, fourDimWeylWitness_mem_weylSubmodule⟩, 0,
    fun h ↦ fourDimWeylWitness_ne_zero (congrArg Subtype.val h)⟩⟩

/-- **Four-Dimensional Ten-Dimensional Weyl Surjection Witness**:
1. In `E₄ = EuclideanSpace ℝ (Fin 4)`, `weylSubmodule E₄` has dimension `10` and
   `Fin N → weylSubmodule E₄` has dimension `10 * N`;
2. `Nontrivial (weylSubmodule E₄)` is explicitly witnessed by
   `fourDimWeylWitness ∈ weylSubmodule E₄` with `fourDimWeylWitness ≠ 0`;
3. For every `N : ℕ` and every injective `p : Fin N → E₄`, the multi-point linearized Weyl map
   `multiPointLinearizedWeylMap p` surjects onto the `(10 * N)`-dimensional space
   `Fin N → weylSubmodule E₄`;
4. More generally, on any finite-dimensional real inner product space `E` with
   `m = Module.finrank ℝ E ≥ 4` and any injective `p : Fin N → E`, `multiPointLinearizedWeylMap p`
   surjects onto `Fin N → weylSubmodule E` of dimension
   `N * (m * (m + 1) * (m + 2) * (m - 3) / 12)`. -/
theorem fourDimWeylSpace_tenDimSurjection_witness (N : ℕ) :
    Module.finrank ℝ (weylSubmodule (EuclideanSpace ℝ (Fin 4))) = 10 ∧
    Module.finrank ℝ (Fin N → weylSubmodule (EuclideanSpace ℝ (Fin 4))) = 10 * N ∧
    Nontrivial (weylSubmodule (EuclideanSpace ℝ (Fin 4))) ∧
    (∀ (p : Fin N → EuclideanSpace ℝ (Fin 4)), Function.Injective p →
      Function.Surjective (multiPointLinearizedWeylMap p)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      4 ≤ Module.finrank ℝ E →
      Module.finrank ℝ (Fin N → weylSubmodule E) =
        N * (Module.finrank ℝ E * (Module.finrank ℝ E + 1) * (Module.finrank ℝ E + 2) *
          (Module.finrank ℝ E - 3) / 12) ∧
      ∀ (p : Fin N → E), Function.Injective p →
        Function.Surjective (multiPointLinearizedWeylMap p)) := by
  refine ⟨finrank_weylSubmodule_fin_four, ?_, nontrivial_weylSubmodule_fin_four, ?_, ?_⟩
  · rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      finrank_weylSubmodule_fin_four]
    ring
  · intro p hp
    exact (linearizedWeyl_normalCoordCutoff_multiJetSurj N p hp (fun _ ↦ 0)).2
  · intro E _ _ _ hm
    refine ⟨?_, fun p hp ↦ (linearizedWeyl_normalCoordCutoff_multiJetSurj N p hp (fun _ ↦ 0)).2⟩
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      finrank_weylSubmodule (by omega)]

end DimensionFourWitness

end Geometry.SpinWeylBourguignonGaud

end
