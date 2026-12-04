module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryGeometry
public import PaperLib.Analysis.MicrolocalRadialPropagation.FourierBessel
public import PaperLib.Analysis.MicrolocalRadialPropagation.HilbertBoundary
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Manifold Boundary Geometry Witnesses and Pillar Sharpness Counterexamples

Unmarked (under standard Lean axioms) base-case witnesses and hypothesis-sharpness counterexamples
supporting Melrose's
manifold $\mathrm{b}$-calculus and Vasy's semiclassical boundary $\mathrm{b}$-calculus:

1. **Smooth manifold boundary geometry on $\mathbb{R}_+^n$ and $[0, 1]$**: model half-space
   defining function `halfSpaceCoordZero`; compact interval coordinate `unitIntervalCoord`,
   defining function $\rho(x) = x(1 - x)$ (`unitIntervalBdf`), and quadratic non-degeneracy
   counterexample `unitIntervalSqBdf`; interior bump `unitIntervalBump` witnessing
   `Nontrivial (vanishingToInfiniteOrder unitIntervalBdf)`; global tangent field
   `unitIntervalTangentField`, derivation `unitIntervalDeriv`, and $\mathrm{b}$-vector field
   `unitIntervalBVectorField` with boundary-tangency counterexample.
2. **Base-case witnesses and sharpness counterexamples for Pillars 1 & 2**: compact two-mode
   Hilbert $\mathrm{b}$-calculus and semiclassical witnesses; $\ell^2(\mathbb{N}; \mathbb{C})$
   compactness, Fredholmness, non-compact Rellich, and indicial-root sharpness; semiclassical
   $O(h)$-scaling, degenerate $h \cdot \mathrm{Id}$, and high-frequency decay counterexamples.

## Main declarations

- `Microlocal.halfSpaceCoordZero`, `Microlocal.isSmoothBoundaryDefFun_halfSpaceCoordZero`.
- `Microlocal.unitIntervalCoord`, `Microlocal.unitIntervalBdf`,
  `Microlocal.isSmoothBoundaryDefFun_unitIntervalBdf`, `Microlocal.unitIntervalSqBdf`,
  `Microlocal.unitIntervalSqBdf_nonneg`, `Microlocal.unitIntervalSqBdf_eq_zero_iff`,
  `Microlocal.not_isSmoothBoundaryDefFun_unitIntervalSqBdf`.
- `Microlocal.unitIntervalBump`, `Microlocal.nontrivial_vanishingToInfiniteOrder_unitInterval`,
  `Microlocal.unitIntervalTangentField`, `Microlocal.unitIntervalDeriv`,
  `Microlocal.unitIntervalBVectorField`, `Microlocal.isBVectorField_unitIntervalBVectorField`,
  `Microlocal.unitIntervalBVectorField_ne_zero`, `Microlocal.not_isBVectorField_unitIntervalDeriv`,
  `Microlocal.unitInterval_bCalculus_geometry_witness`.
- `Microlocal.hilbertTwoMode_bCalculus_baseCase_witness`,
  `Microlocal.not_isCompactOperator_id_lp_two`, `Microlocal.not_isFredholm_zero_lp_two`,
  `Microlocal.noncompact_fourierLattice_rellich_sharpness`,
  `Microlocal.splitPole_indicial_root_sharpness`.
- `Microlocal.hilbertTwoMode_semiclassical_baseCase_witness`,
  `Microlocal.semiclassicalFourier_bCalculus_baseCase_witness`,
  `Microlocal.not_uniform_small_h_bound_degenerate_family`,
  `Microlocal.semiclassical_fourier_elliptic_sharpness`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Bundle
open scoped Manifold ContDiff

namespace Microlocal

/-! ### Section 1: standard Lean axioms Manifold Boundary Geometry Base-Case Witnesses &
Sharpness -/

section HalfSpaceWitness

/-- Standard smooth boundary defining function $x \mapsto x_0$ on `EuclideanHalfSpace n`. -/
def halfSpaceCoordZero (n : ℕ) [NeZero n] : C^∞⟮𝓡∂ n, EuclideanHalfSpace n; ℝ⟯ :=
  ⟨fun x ↦ x.val 0,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contMDiff.comp (𝓡∂ n).contMDiff⟩

/-- Pointwise evaluation of `halfSpaceCoordZero n` at `x` returns the boundary coordinate
`x.val 0`. -/
@[simp] lemma halfSpaceCoordZero_apply (n : ℕ) [NeZero n] (x : EuclideanHalfSpace n) :
    halfSpaceCoordZero n x = x.val 0 := rfl

/-- `halfSpaceCoordZero n` is a smooth boundary defining function on `EuclideanHalfSpace n`. -/
theorem isSmoothBoundaryDefFun_halfSpaceCoordZero (n : ℕ) [NeZero n] :
    IsSmoothBoundaryDefFun (halfSpaceCoordZero n) := by
  refine ⟨fun x ↦ x.2, fun x ↦ ?_, fun x _ hzero ↦ ?_⟩
  · rw [halfSpaceCoordZero_apply, ModelWithCorners.isBoundaryPoint_iff,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    simp [extChartAt, chartAt_self_eq, eq_comm]
  · have heq : (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, ℝ) x (⇑(halfSpaceCoordZero n))) =ᶠ[
        𝓝[range (𝓡∂ n)] (extChartAt (𝓡∂ n) x x)] (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : 0 ≤ y 0 := by simpa [range_modelWithCornersEuclideanHalfSpace] using hy
      simp [writtenInExtChartAt, extChartAt, chartAt_self_eq,
        modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy0, EuclideanSpace.proj]
    have hfd : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ℝ) (⇑(halfSpaceCoordZero n)) x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) :=
      ⟨(halfSpaceCoordZero n).contMDiff.continuous.continuousAt,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivWithinAt.congr_of_eventuallyEq
          heq (heq.self_of_nhdsWithin (mem_range_self _))⟩
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single (0 : Fin n) (1 : ℝ)))
      (hfd.mfderiv.symm.trans hzero)
    change (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 0 at hval
    simp [EuclideanSpace.single] at hval

end HalfSpaceWitness

section UnitIntervalWitness

private lemma unitIntervalCoord_writtenInExtChartAt_lt {x : Set.Icc (0 : ℝ) 1} (hx : x.val < 1) :
    (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) x (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) =ᶠ[
      𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) x x)] (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hchart := Icc_chartedSpaceChartAt_of_le_top hx
  have hzt : z ∈ ((IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1)).target := by
    simpa [extChartAt, hchart] using hz
  have hz0 : 0 ≤ z 0 := by
    simpa [range_modelWithCornersEuclideanHalfSpace] using
      (IccLeftChart (0 : ℝ) 1).extend_target_subset_range hzt
  have hzlt : z 0 < 1 := by
    rw [OpenPartialHomeomorph.extend_target] at hzt
    simpa [IccLeftChart, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0] using hzt.1
  have hsymm : (((IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1)).symm z).val = z 0 := by
    rw [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0,
      IccLeftChart_symm_apply_of_le (by linarith : z 0 ≤ 1 - 0)]; simp
  simp only [writtenInExtChartAt, extChartAt, hchart, Function.comp_apply,
    OpenPartialHomeomorph.extend_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    modelWithCornersSelf_coe, id_eq, hsymm, EuclideanSpace.proj, PiLp.proj_apply]

private lemma unitIntervalCoord_writtenInExtChartAt_ge {x : Set.Icc (0 : ℝ) 1} (hx : 1 ≤ x.val) :
    (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) x (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) =ᶠ[
      𝓝[range (𝓡∂ 1)] (extChartAt (𝓡∂ 1) x x)]
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) z) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hchart := Icc_chartedSpaceChartAt_of_top_le hx
  have hzt : z ∈ ((IccRightChart (0 : ℝ) 1).extend (𝓡∂ 1)).target := by
    simpa [extChartAt, hchart] using hz
  have hz0 : 0 ≤ z 0 := by
    simpa [range_modelWithCornersEuclideanHalfSpace] using
      (IccRightChart (0 : ℝ) 1).extend_target_subset_range hzt
  have hzlt : z 0 < 1 := by
    rw [OpenPartialHomeomorph.extend_target] at hzt
    simpa [IccRightChart, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0] using hzt.1
  have hsymm : (((IccRightChart (0 : ℝ) 1).extend (𝓡∂ 1)).symm z).val = 1 - z 0 := by
    rw [OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz0,
      IccRightChart_symm_apply_of_le (by linarith : z 0 ≤ 1 - 0)]
  simp only [writtenInExtChartAt, extChartAt, hchart, Function.comp_apply,
    OpenPartialHomeomorph.extend_coe, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    modelWithCornersSelf_coe, id_eq, hsymm, EuclideanSpace.proj, PiLp.proj_apply]

/-- Smooth inclusion coordinate $x \mapsto x$ on the compact interval `Set.Icc (0 : ℝ) 1`. -/
def unitIntervalCoord : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; ℝ⟯ :=
  ⟨Subtype.val, fun x ↦ by
    rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    by_cases hx : x.val < 1
    · have heq := unitIntervalCoord_writtenInExtChartAt_lt hx
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞)).contDiffWithinAt
        |>.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))
    · push Not at hx; have heq := unitIntervalCoord_writtenInExtChartAt_ge hx
      exact (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞))
        |>.contDiffWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))⟩

/-- Pointwise evaluation of `unitIntervalCoord` at `x` returns the underlying real coordinate
`x.val`. -/
@[simp] lemma unitIntervalCoord_apply (x : Set.Icc (0 : ℝ) 1) : unitIntervalCoord x = x.val := rfl

private lemma mvfderiv_unitIntervalCoord_of_lt {x : Set.Icc (0 : ℝ) 1} (hx : x.val < 1)
    (v : TangentSpace (𝓡∂ 1) x) :
    mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x v = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v := by
  have heq := unitIntervalCoord_writtenInExtChartAt_lt hx
  have hfd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (⇑unitIntervalCoord) x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    ⟨unitIntervalCoord.contMDiff.continuous.continuousAt,
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivWithinAt.congr_of_eventuallyEq
        heq (heq.self_of_nhdsWithin (mem_range_self _))⟩
  rw [mvfderiv_apply_eq_mfderiv_apply, hfd.mfderiv]; rfl

private lemma mvfderiv_unitIntervalCoord_of_ge {x : Set.Icc (0 : ℝ) 1} (hx : 1 ≤ x.val)
    (v : TangentSpace (𝓡∂ 1) x) :
    mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x v = -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v) := by
  have heq := unitIntervalCoord_writtenInExtChartAt_ge hx
  have hd : HasFDerivWithinAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) z)
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) x x) := by
    have h1 := (hasFDerivWithinAt_const (1 : ℝ) (extChartAt (𝓡∂ 1) x x) (range (𝓡∂ 1))).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivWithinAt
    rwa [zero_sub] at h1
  have hfd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (⇑unitIntervalCoord) x
      (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    ⟨unitIntervalCoord.contMDiff.continuous.continuousAt,
      hd.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))⟩
  rw [mvfderiv_apply_eq_mfderiv_apply, hfd.mfderiv]; rfl

/-- Canonical smooth boundary defining function $\rho(x) = x (1 - x)$ on `Set.Icc (0 : ℝ) 1`. -/
def unitIntervalBdf : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; ℝ⟯ :=
  unitIntervalCoord * (1 - unitIntervalCoord)

/-- Pointwise evaluation of `unitIntervalBdf` at `x` returns $x (1 - x)$. -/
@[simp] lemma unitIntervalBdf_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalBdf x = x.val * (1 - x.val) := rfl

private lemma mvfderiv_unitIntervalBdf_apply (x : Set.Icc (0 : ℝ) 1)
    (v : TangentSpace (𝓡∂ 1) x) :
    mvfderiv (𝓡∂ 1) (⇑unitIntervalBdf) x v =
      (1 - 2 * x.val) * mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x v := by
  have hdc := (unitIntervalCoord.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  have hd1 := ((1 - unitIntervalCoord).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (x := x)
  have hsub : mvfderiv (𝓡∂ 1) (⇑(1 - unitIntervalCoord)) x =
      -mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x := by
    have hfn : ⇑(1 - unitIntervalCoord) =
        (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ)) - ⇑unitIntervalCoord := rfl
    rw [hfn, mvfderiv_sub (mdifferentiableAt_const (I := 𝓡∂ 1) (c := (1 : ℝ))) hdc,
      mvfderiv_const, zero_sub]
  rw [show mvfderiv (𝓡∂ 1) (⇑unitIntervalBdf) x =
      unitIntervalCoord x • mvfderiv (𝓡∂ 1) (⇑(1 - unitIntervalCoord)) x +
        (1 - unitIntervalCoord) x • mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x from
      mvfderiv_mul hdc hd1, hsub]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
  change x.val * -mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x v +
      (1 - x.val) * mvfderiv (𝓡∂ 1) (⇑unitIntervalCoord) x v = _
  ring

/-- $\rho(x) = x(1 - x)$ is a smooth boundary defining function on `Set.Icc (0 : ℝ) 1`. -/
theorem isSmoothBoundaryDefFun_unitIntervalBdf : IsSmoothBoundaryDefFun unitIntervalBdf := by
  refine ⟨fun x ↦ mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2), fun x ↦ ?_, fun x hx hzero ↦ ?_⟩
  · have hb : (𝓡∂ 1).IsBoundaryPoint x ↔ x = ⊥ ∨ x = ⊤ := by
      change x ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) ↔ _; rw [boundary_Icc]; simp
    rw [unitIntervalBdf_apply, mul_eq_zero, sub_eq_zero, hb]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (Subtype.ext h0))
        (fun h1 ↦ Or.inr (Subtype.ext h1.symm)),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (by rw [h0]; rfl)) (fun h1 ↦ Or.inr (by rw [h1]; rfl))⟩
  · have hb : x = ⊥ ∨ x = ⊤ := by
      have hx' : x ∈ (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) := hx; rw [boundary_Icc] at hx'
      simpa using hx'
    let e₀ : TangentSpace (𝓡∂ 1) x := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have hval0 : mvfderiv (𝓡∂ 1) (⇑unitIntervalBdf) x e₀ = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, hzero]; rfl
    have he : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) e₀ = 1 := by
      change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1; simp [EuclideanSpace.single]
    have hval1 : mvfderiv (𝓡∂ 1) (⇑unitIntervalBdf) x e₀ = 1 := by
      rw [mvfderiv_unitIntervalBdf_apply]
      rcases hb with rfl | rfl
      · rw [mvfderiv_unitIntervalCoord_of_lt (by norm_num : ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) < 1), he]
        change (1 - 2 * (0 : ℝ)) * 1 = 1; norm_num
      · rw [mvfderiv_unitIntervalCoord_of_ge (by norm_num : (1 : ℝ) ≤ (⊤ : Set.Icc (0 : ℝ) 1)), he]
        change (1 - 2 * (1 : ℝ)) * -1 = 1; norm_num
    linarith

/-- Squared boundary-vanishing smooth function $\rho^2(x) = x^2 (1 - x)^2$ on
`Set.Icc (0 : ℝ) 1`. -/
def unitIntervalSqBdf : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; ℝ⟯ :=
  unitIntervalBdf * unitIntervalBdf

/-- Pointwise evaluation of `unitIntervalSqBdf` at `x` returns $x (1 - x) \cdot (x (1 - x))$. -/
@[simp] lemma unitIntervalSqBdf_apply (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalSqBdf x = x.val * (1 - x.val) * (x.val * (1 - x.val)) := rfl

/-- Nonnegativity of `unitIntervalSqBdf` everywhere on `Set.Icc (0 : ℝ) 1`. -/
theorem unitIntervalSqBdf_nonneg (x : Set.Icc (0 : ℝ) 1) : 0 ≤ unitIntervalSqBdf x :=
  mul_self_nonneg _

/-- Exact boundary zero-locus characterization for `unitIntervalSqBdf`. -/
theorem unitIntervalSqBdf_eq_zero_iff (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalSqBdf x = 0 ↔ (𝓡∂ 1).IsBoundaryPoint x := by
  change unitIntervalBdf x * unitIntervalBdf x = 0 ↔ (𝓡∂ 1).IsBoundaryPoint x
  rw [mul_self_eq_zero, isSmoothBoundaryDefFun_unitIntervalBdf.eq_zero_iff x]

/-- **Sharpness Counterexample 1 (dropping $d\rho|_{\partial X} \ne 0$).**
$\rho^2(x) = x^2 (1 - x)^2$ is nonnegative and vanishes precisely on $\partial [0, 1] = \{0, 1\}$,
yet fails `IsSmoothBoundaryDefFun` because its differential vanishes at $0$. -/
theorem not_isSmoothBoundaryDefFun_unitIntervalSqBdf :
    ¬ IsSmoothBoundaryDefFun unitIntervalSqBdf := by
  intro hsq
  have hd := (unitIntervalBdf.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
    (x := (⊥ : Set.Icc (0 : ℝ) 1))
  have hmul : mvfderiv (𝓡∂ 1) (⇑unitIntervalSqBdf) (⊥ : Set.Icc (0 : ℝ) 1) =
      unitIntervalBdf ⊥ • mvfderiv (𝓡∂ 1) (⇑unitIntervalBdf) ⊥ +
        unitIntervalBdf ⊥ • mvfderiv (𝓡∂ 1) (⇑unitIntervalBdf) ⊥ := mvfderiv_mul hd hd
  have h0 : unitIntervalBdf (⊥ : Set.Icc (0 : ℝ) 1) = 0 := by rw [unitIntervalBdf_apply]; norm_num
  rw [h0, zero_smul, add_zero] at hmul
  exact hsq.mfderiv_ne_zero Icc_isBoundaryPoint_bot hmul

/-- Smooth bump data on $\mathbb{R}$ centered at $1 / 2$ with radii $1 / 8 < 1 / 4$. -/
def unitIntervalBumpFn : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Real-valued smooth interior bump function on `Set.Icc (0 : ℝ) 1` around $1 / 2$. -/
def unitIntervalBumpReal : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; ℝ⟯ :=
  ⟨fun x ↦ unitIntervalBumpFn x.val,
    unitIntervalBumpFn.contDiff.contMDiff.comp unitIntervalCoord.contMDiff⟩

/-- Smooth complex-valued bump function supported strictly inside the interior of
`Set.Icc (0 : ℝ) 1` around $x = 1 / 2$, equal to $1$ on $[3/8, 5/8]$. -/
def unitIntervalBump : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.ofReal unitIntervalBumpReal

private lemma unitIntervalBump_mem_vanishingToInfiniteOrder :
    unitIntervalBump ∈ vanishingToInfiniteOrder unitIntervalBdf := by
  rw [mem_vanishingToInfiniteOrder_iff]; intro k
  let g : ℝ → ℝ := fun t ↦ unitIntervalBumpFn t * ((t * (1 - t)) ^ k)⁻¹
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases ht : t ∈ Metric.ball (1 / 2 : ℝ) (3 / 8)
    · have hdist : |t - 1 / 2| < 3 / 8 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have hne : (t * (1 - t)) ^ k ≠ 0 := pow_ne_zero k
        (mul_ne_zero (by linarith [(abs_lt.mp hdist).1]) (by linarith [(abs_lt.mp hdist).2]))
      exact unitIntervalBumpFn.contDiffAt.mul
        (((contDiffAt_id.mul (contDiffAt_const.sub contDiffAt_id)).pow k).inv hne)
    · have hnot : t ∉ Metric.closedBall (1 / 2 : ℝ) (1 / 4) := fun hmem ↦
        ht (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hmem) (by norm_num)))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with s hs
      have hgt : 1 / 4 < dist s (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, not_le] using hs
      have hle : unitIntervalBumpFn.rOut ≤ dist s (1 / 2 : ℝ) := hgt.le
      simp [g, unitIntervalBumpFn.zero_of_le_dist hle]
  let vReal : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; ℝ⟯ :=
    ⟨fun x ↦ g (unitIntervalCoord x), hg_smooth.contMDiff.comp unitIntervalCoord.contMDiff⟩
  refine ⟨ContMDiffMap.ofReal vReal, ?_⟩
  ext x
  simp only [unitIntervalBump, ContMDiffMap.coe_mul, ContMDiffMap.coe_pow, Pi.mul_apply,
    Pi.pow_apply, ContMDiffMap.ofReal_apply, unitIntervalBdf_apply]
  have hb : unitIntervalBumpReal x = unitIntervalBumpFn x.val := rfl
  have hv : vReal x = g x.val := rfl
  rw [hb, hv]; norm_cast
  by_cases hdist : unitIntervalBumpFn.rOut ≤ dist x.val (1 / 2 : ℝ)
  · simp [g, unitIntervalBumpFn.zero_of_le_dist hdist]
  · push Not at hdist
    have hlt : |x.val - 1 / 2| < 1 / 4 := by simpa [unitIntervalBumpFn, Real.dist_eq] using hdist
    have hne : (x.val * (1 - x.val)) ^ k ≠ 0 := pow_ne_zero k
      (mul_ne_zero (by linarith [(abs_lt.mp hlt).1]) (by linarith [(abs_lt.mp hlt).2]))
    dsimp only [g]; rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]

/-- Non-vacuity of $\dot{C}^\infty([0, 1]; \mathbb{C})$: `unitIntervalBump` witnesses that
`vanishingToInfiniteOrder unitIntervalBdf` is nontrivial. -/
theorem nontrivial_vanishingToInfiniteOrder_unitInterval :
    Nontrivial (vanishingToInfiniteOrder unitIntervalBdf) := by
  refine ⟨⟨unitIntervalBump, unitIntervalBump_mem_vanishingToInfiniteOrder⟩, 0, fun hzero ↦ ?_⟩
  have hval := congrArg (fun u : vanishingToInfiniteOrder unitIntervalBdf ↦
    u.1 ⟨1 / 2, by norm_num, by norm_num⟩) hzero
  have h1 : unitIntervalBumpReal ⟨1 / 2, by norm_num, by norm_num⟩ = 1 :=
    unitIntervalBumpFn.one_of_mem_closedBall
      (Metric.mem_closedBall_self unitIntervalBumpFn.rIn_pos.le)
  simp only [unitIntervalBump, Submodule.coe_zero, ContMDiffMap.coe_zero, Pi.zero_apply,
    ContMDiffMap.ofReal_apply, h1, Complex.ofReal_one] at hval
  exact one_ne_zero hval

private lemma fderivWithin_transition_left_to_right {x : Set.Icc (0 : ℝ) 1}
    (hx0 : 0 < x.val) (hx1 : x.val < 1) :
    fderivWithin ℝ
      (((chartAt (EuclideanHalfSpace 1) (⊤ : Set.Icc (0 : ℝ) 1)).extend (𝓡∂ 1)) ∘
        ((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)).symm)
      (range (𝓡∂ 1)) (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x) =
      -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  have hcl := Icc_chartedSpaceChartAt_of_le_top hx1
  have hcr := Icc_chartedSpaceChartAt_of_top_le (le_refl (1 : ℝ)) (z := (⊤ : Set.Icc (0 : ℝ) 1))
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1} :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hx_mem : ((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x ∈
      {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1} := by
    simpa [hcl, IccLeftChart] using ⟨hx0, hx1⟩
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let M : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ c - z
  have hev : (((chartAt (EuclideanHalfSpace 1) (⊤ : Set.Icc (0 : ℝ) 1)).extend (𝓡∂ 1)) ∘
      ((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)).symm) =ᶠ[
      𝓝[range (𝓡∂ 1)] (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x)] M := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hx_mem)] with z hz
    rw [Function.comp_apply, hcl, hcr, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply_of_le hz.1.le,
      IccLeftChart_symm_apply_of_le (by linarith [hz.2] : z 0 ≤ 1 - 0)]
    ext i; rw [Subsingleton.elim i 0]; simp [IccRightChart_apply, M, c]
  have hM : HasFDerivWithinAt M (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))))
      (range (𝓡∂ 1)) (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x) := by
    have h1 := (hasFDerivWithinAt_const c
      (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x) (range (𝓡∂ 1))).sub
      (hasFDerivWithinAt_id (𝕜 := ℝ)
        (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x) (range (𝓡∂ 1)))
    rwa [zero_sub] at h1
  rw [Filter.EventuallyEq.fderivWithin_eq hev (hev.self_of_nhdsWithin (mem_range_self _)),
    hM.fderivWithin ((𝓡∂ 1).uniqueDiffOn _ (mem_range_self _))]

private lemma fderivWithin_self_chart (x : Set.Icc (0 : ℝ) 1) :
    fderivWithin ℝ
      (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) ∘
        ((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)).symm)
      (range (𝓡∂ 1)) (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hev : (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) ∘
      ((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)).symm) =ᶠ[
      𝓝[range (𝓡∂ 1)] (((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)) x)] _root_.id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) x] with z hz
    exact ((chartAt (EuclideanHalfSpace 1) x).extend (𝓡∂ 1)).right_inv hz
  rw [Filter.EventuallyEq.fderivWithin_eq hev (hev.self_of_nhdsWithin (mem_range_self _))]
  exact fderivWithin_id ((𝓡∂ 1).uniqueDiffOn _ (mem_range_self _))

/-- Global smooth unit tangent vector field $\partial_x$ on `Set.Icc (0 : ℝ) 1`, taking value
$+e_0$ in the left chart (`x < 1`) and $-e_0$ in the right chart (`x = 1`). -/
def unitIntervalTangentField :
    Cₛ^∞⟮𝓡∂ 1; EuclideanSpace ℝ (Fin 1), (TangentSpace (𝓡∂ 1) : Set.Icc (0 : ℝ) 1 → Type _)⟯ where
  toFun x :=
    if x.val < 1 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    else -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  contMDiff_toFun x₀ := by
    rw [contMDiffAt_section_iff]
    by_cases hx₀ : x₀.val < 1
    · refine (contMDiffAt_const (c := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
          |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hx₀]
        with x (hx : x.val < 1)
      have hch : chartAt (EuclideanHalfSpace 1) x₀ = chartAt (EuclideanHalfSpace 1) x := by
        rw [Icc_chartedSpaceChartAt_of_le_top hx₀, Icc_chartedSpaceChartAt_of_le_top hx]
      simp only [hx, ↓reduceIte, TangentBundle.trivializationAt_apply]
      rw [hch, fderivWithin_self_chart x]; rfl
    · push Not at hx₀
      have htop : x₀ = ⊤ := Subtype.ext (le_antisymm x₀.2.2 hx₀)
      subst htop
      refine (contMDiffAt_const (c := -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))
          |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds
        (by norm_num : (0 : ℝ) < (⊤ : Set.Icc (0 : ℝ) 1))] with x (hx0 : 0 < x.val)
      by_cases hx1 : x.val < 1
      · simp only [hx1, ↓reduceIte, TangentBundle.trivializationAt_apply]
        rw [fderivWithin_transition_left_to_right hx0 hx1]; simp
      · push Not at hx1
        have hxt : x = ⊤ := Subtype.ext (le_antisymm x.2.2 hx1); subst hxt
        have hnot : ¬ ((⊤ : Set.Icc (0 : ℝ) 1) : ℝ) < 1 := by norm_num
        simp only [hnot, ↓reduceIte, TangentBundle.trivializationAt_apply]
        rw [fderivWithin_self_chart (⊤ : Set.Icc (0 : ℝ) 1)]; rfl

private lemma unitIntervalTangentField_of_lt {x : Set.Icc (0 : ℝ) 1} (hx : x.val < 1) :
    unitIntervalTangentField x = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  change (if x.val < 1 then EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    else -(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Complex coordinate derivation $\partial_x$ on $C^\infty([0, 1]; \mathbb{C})$ induced by
`unitIntervalTangentField`. -/
def unitIntervalDeriv :
    Derivation ℂ C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  Derivation.complexify (TauCeti.vectorFieldDerivation unitIntervalTangentField)

/-- Smooth $\mathrm{b}$-vector field $\rho \partial_x = x(1 - x)\partial_x$ on
`Set.Icc (0 : ℝ) 1`. -/
def unitIntervalBVectorField :
    Derivation ℂ C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ContMDiffMap.ofReal unitIntervalBdf • unitIntervalDeriv

/-- `unitIntervalBVectorField` is a smooth $\mathrm{b}$-vector field tangent to
$\partial [0, 1]$. -/
theorem isBVectorField_unitIntervalBVectorField :
    IsBVectorField unitIntervalBdf unitIntervalBVectorField :=
  ⟨unitIntervalDeriv (ContMDiffMap.ofReal unitIntervalBdf), rfl⟩

/-- `unitIntervalBVectorField` is a nonzero complex derivation on $C^\infty([0, 1]; \mathbb{C})$. -/
theorem unitIntervalBVectorField_ne_zero : unitIntervalBVectorField ≠ 0 := by
  intro hzero
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hval := congrArg
    (fun D : Derivation ℂ C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯
        C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯ ↦
      D (ContMDiffMap.ofReal unitIntervalCoord) mid) hzero
  have hlt : mid.val < 1 := by norm_num [mid]
  have hderiv : unitIntervalDeriv (ContMDiffMap.ofReal unitIntervalCoord) mid = (1 : ℂ) := by
    simp only [unitIntervalDeriv, Derivation.complexify_apply_ofReal, ContMDiffMap.ofReal_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
    rw [mvfderiv_unitIntervalCoord_of_lt hlt, unitIntervalTangentField_of_lt hlt]
    change ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 : ℂ) = 1
    simp [EuclideanSpace.single]
  simp only [unitIntervalBVectorField, smul_apply, zero_apply, ContMDiffMap.coe_zero,
    Pi.zero_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply,
    hderiv, mul_one, unitIntervalBdf_apply] at hval
  norm_num [mid] at hval

/-- **Sharpness Counterexample 2 (dropping boundary tangency).**
The coordinate derivation $\partial_x$ (`unitIntervalDeriv`) is not a $\mathrm{b}$-vector field on
`Set.Icc (0 : ℝ) 1`, because $\partial_x(\rho)(0) = 1 \ne 0$. -/
theorem not_isBVectorField_unitIntervalDeriv :
    ¬ IsBVectorField unitIntervalBdf unitIntervalDeriv := by
  rintro ⟨g, hg⟩
  have hval := congrArg (fun f : C^∞⟮𝓡∂ 1, Set.Icc (0 : ℝ) 1; 𝓘(ℝ, ℂ), ℂ⟯ ↦
    f (⊥ : Set.Icc (0 : ℝ) 1)) hg
  have hlhs : unitIntervalDeriv (ContMDiffMap.ofReal unitIntervalBdf) (⊥ : Set.Icc (0 : ℝ) 1) =
      (1 : ℂ) := by
    simp only [unitIntervalDeriv, Derivation.complexify_apply_ofReal, ContMDiffMap.ofReal_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply]
    have hlt : ((⊥ : Set.Icc (0 : ℝ) 1) : ℝ) < 1 := by norm_num
    rw [mvfderiv_unitIntervalBdf_apply, mvfderiv_unitIntervalCoord_of_lt hlt,
      unitIntervalTangentField_of_lt hlt]
    change (((1 - 2 * (0 : ℝ)) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 : ℝ) : ℂ) = 1
    simp [EuclideanSpace.single]
  have hrhs : (ContMDiffMap.ofReal unitIntervalBdf * g) (⊥ : Set.Icc (0 : ℝ) 1) = 0 := by
    simp [unitIntervalBdf_apply]
  rw [hlhs, hrhs] at hval; exact one_ne_zero hval

/-- Combined compact manifold-with-boundary geometry base-case witness on `Set.Icc (0 : ℝ) 1`. -/
theorem unitInterval_bCalculus_geometry_witness :
    IsSmoothBoundaryDefFun unitIntervalBdf ∧
      Nontrivial (vanishingToInfiniteOrder unitIntervalBdf) ∧
      IsBVectorField unitIntervalBdf unitIntervalBVectorField ∧
      unitIntervalBVectorField ≠ 0 :=
  ⟨isSmoothBoundaryDefFun_unitIntervalBdf, nontrivial_vanishingToInfiniteOrder_unitInterval,
    isBVectorField_unitIntervalBVectorField, unitIntervalBVectorField_ne_zero⟩

end UnitIntervalWitness

/-! ### Section 2: Base-Case (under standard Lean axioms) Witnesses & Sharpness Counterexamples for
Pillars 1 & 2 -/

private lemma not_finiteDimensional_lp_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  @not_finite ℕ _
    (lp.linearIndependent_single_one (𝕜 := ℂ) (ι := ℕ) (p := 2)).finite_of_isNoetherian

/-- Holomorphic split-pole Fredholm operator family $L_\sigma(u, z) = (u, \sigma z)$ on
$E \times \mathbb{C}$. -/
def splitPoleOp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (σ : ℂ) :
    (E × ℂ) →L[ℂ] (E × ℂ) :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod (σ • ContinuousLinearMap.snd ℂ E ℂ)

private lemma splitPoleOp_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ℂ) (p : E × ℂ) : splitPoleOp E σ p = (p.1, σ * p.2) := rfl

private lemma bijective_splitPoleOp_iff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : ℂ) : Function.Bijective (splitPoleOp E σ) ↔ σ ≠ 0 := by
  refine ⟨fun hbij h0 ↦ ?_, fun hne ↦ ?_⟩
  · subst h0
    have hinj := hbij.1 (show splitPoleOp E 0 (0, 1) = splitPoleOp E 0 (0, 0) by
      simp [splitPoleOp_apply])
    exact (one_ne_zero (α := ℂ)) (congrArg Prod.snd hinj)
  · refine ⟨fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h ↦ ?_, fun ⟨u, z⟩ ↦ ⟨(u, σ⁻¹ * z), ?_⟩⟩
    · simp only [splitPoleOp_apply, Prod.mk.injEq] at h
      exact Prod.ext h.1 (mul_left_cancel₀ hne h.2)
    · simp [splitPoleOp_apply, mul_inv_cancel_left₀ hne]

section PillarWitnessesAndSharpness

/-- **Pillar 1 base-case witness:** `hilbertTwoModeBCalculus` satisfies microlocal elliptic
regularity, weighted Rellich precompactness, quantitative elliptic regularity, nontriviality, and
Fredholmness of the identity operator. -/
theorem hilbertTwoMode_bCalculus_baseCase_witness :
    MelroseMicrolocalEllipticRegularity hilbertTwoModeBCalculus ∧
      MelroseRellichCompactness hilbertTwoModeBCalculus ∧
      QuantitativeMelroseEllipticRegularity hilbertTwoModeBCalculus ∧
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))).IsFredholm :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, ContinuousLinearMap.IsFredholm.id⟩

/-- **Pillar 1 sharpness (dropping strict order-weight drop / compactness):**
the identity operator on infinite-dimensional $\ell^2(\mathbb{N}; \mathbb{C})$ is not compact. -/
theorem not_isCompactOperator_id_lp_two :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) := fun hcomp ↦
  not_finiteDimensional_lp_two (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hcomp)

/-- **Pillar 1 sharpness (dropping ellipticity):**
the zero operator on $\ell^2(\mathbb{N}; \mathbb{C})$ fails to be Fredholm since its kernel is
all of $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem not_isFredholm_zero_lp_two :
    ¬ (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).IsFredholm := by
  intro hFred
  have hker : (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).ker = ⊤ := by ext x; simp
  have hfin : FiniteDimensional ℂ (⊤ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    hker ▸ hFred.finite_ker
  exact not_finiteDimensional_lp_two (Submodule.topEquiv.finiteDimensional (K := ℂ))

/-- **Pillar 1 sharpness (dropping compactness of phase space):**
`fourierLatticeBCalculus` satisfies microlocal elliptic regularity yet fails weighted
$\mathrm{b}$-Sobolev Rellich precompactness with an explicit no-finite-net obstruction. -/
theorem noncompact_fourierLattice_rellich_sharpness :
    MelroseMicrolocalEllipticRegularity fourierLatticeBCalculus ∧
      ¬ MelroseRellichCompactness fourierLatticeBCalculus ∧
      (∃ s s' : ℤ → ℝ, (∀ k : ℤ, s' k < s k) ∧
        ¬ ∃ F : Finset (ℤ →₀ ℂ),
          ∀ u : ℤ →₀ ℂ, fourierLatticeBCalculus.bSobolevNorm s 0 u ≤ 1 →
            ∃ v ∈ F, fourierLatticeBCalculus.bSobolevNorm s' (-1) (u - v) < 1 / 8) :=
  ⟨inferInstance, not_melroseRellichCompactness_fourierLattice,
    exists_orders_no_finite_rellich_net_fourierLattice⟩

/-- **Pillar 1 sharpness (indicial-root obstruction):**
on $\ell^2(\mathbb{N}; \mathbb{C}) \times \mathbb{C}$, `splitPoleOp` fails bijectivity at the
indicial root $\sigma = 0$ while being bijective at $\sigma = 1$. -/
theorem splitPole_indicial_root_sharpness :
    ¬ Function.Bijective (splitPoleOp (lp (fun _ : ℕ ↦ ℂ) 2) 0) ∧
      Function.Bijective (splitPoleOp (lp (fun _ : ℕ ↦ ℂ) 2) 1) :=
  ⟨(bijective_splitPoleOp_iff (lp (fun _ : ℕ ↦ ℂ) 2) 0).not.mpr (not_not.mpr rfl),
    (bijective_splitPoleOp_iff (lp (fun _ : ℕ ↦ ℂ) 2) 1).mpr one_ne_zero⟩

/-- **Pillar 2 base-case witness (compact Hilbert semiclassical $\mathrm{b}$-calculus):**
`hilbertTwoModeSemiclassicalBCalculus` satisfies arbitrary-order $O(h^K)$ semiclassical elliptic
regularity with explicit uniform small-$h$ bounds across $(0, 1)$. -/
theorem hilbertTwoMode_semiclassical_baseCase_witness :
    SemiclassicalEllipticRegularity hilbertTwoModeSemiclassicalBCalculus ∧
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∀ (A G : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
        A ∈ hilbertTwoModeSemiclassicalBCalculus.psiBhOp 0 →
        G ∈ hilbertTwoModeSemiclassicalBCalculus.psiBhOp 0 →
        hilbertTwoModeSemiclassicalBCalculus.operatorMicrosupport A ⊆
          hilbertTwoModeSemiclassicalBCalculus.ellipticSet 0 G →
        ∀ (s : Fin 2 → ℝ) (K : ℕ) (N : ℝ),
          ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ u : EuclideanSpace ℂ (Fin 2),
            hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm h s (A h u) ≤
              C * hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm h s (G h u) +
              C * h ^ K * hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm h (fun _ ↦ -N) u :=
  ⟨inferInstance, inferInstance, fun _ _ hA hG hsub s K N ↦
    instSemiclassicalEllipticRegularityHilbertTwoMode.elliptic_regularity hA hG hsub s K N⟩

/-- **Pillar 2 base-case witness (infinite-dimensional semiclassical $O(h)$-scaling):**
on `semiclassicalFourierBCalculus`, $h D_\theta \in \Psi_{\mathrm{b}, h}^1 \setminus
\Psi_{\mathrm{b}, h}^0$ while unscaled $D_\theta \notin \Psi_{\mathrm{b}, h}^1$. -/
theorem semiclassicalFourier_bCalculus_baseCase_witness :
    semiclassicalDerivFamily ∈ semiclassicalFourierBCalculus.psiBhOp 1 ∧
      semiclassicalDerivFamily ∉ semiclassicalFourierBCalculus.psiBhOp 0 ∧
      unscaledDerivFamily ∉ semiclassicalFourierBCalculus.psiBhOp 1 :=
  ⟨semiclassicalDerivFamily_mem_psiBhOp_one, semiclassicalDerivFamily_notMem_psiBhOp_zero,
    unscaledDerivFamily_notMem_psiBhOp_one⟩

/-- **Pillar 2 sharpness (dropping uniform semiclassical ellipticity at $h \to 0$):**
on every nontrivial complex normed space `E`, the degenerate family $G_h = h \cdot \mathrm{Id}_E$
fails any uniform small-$h$ lower bound $\lVert u \rVert \le C \lVert h u \rVert$ on $(0, h_1)$. -/
theorem not_uniform_small_h_bound_degenerate_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] :
    ¬ ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) h₁, ∀ u : E, ‖u‖ ≤ C * ‖(h : ℂ) • u‖ := by
  rintro ⟨h₁, hh₁, C, hC, hbound⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let h : ℝ := min (h₁ / 2) (2 * (C + 1))⁻¹
  have hh_pos : 0 < h := lt_min (by linarith) (inv_pos.mpr (by linarith))
  have hh_lt : h < h₁ := (min_le_left _ _).trans_lt (by linarith)
  have hCh : C * h ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans <| by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have htest := hbound h ⟨hh_pos, hh_lt⟩ u
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le, ← mul_assoc] at htest
  linarith [mul_le_mul_of_nonneg_right hCh hu_pos.le]

/-- **Pillar 2 sharpness (non-uniform high-frequency ellipticity failure):**
`invQuadDecayFamily` lies in $\Psi_{\mathrm{b}, h}^0$ and is pointwise nonvanishing across `ℤ`,
yet fails the global $O(h)$ elliptic bound and refutes `SemiclassicalEllipticRegularity`. -/
theorem semiclassical_fourier_elliptic_sharpness :
    invQuadDecayFamily ∈ semiclassicalFourierBCalculus.psiBhOp 0 ∧
      semiclassicalFourierBCalculus.ellipticSet 0 invQuadDecayFamily = Set.univ ∧
      (¬ ∃ C : ℝ, 0 ≤ C ∧
        ∀ h ∈ Set.Ioo (0 : ℝ) semiclassicalFourierBCalculus.hMax, ∀ u : ℤ →₀ ℂ,
          semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ 0) u ≤
            C * semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ 0)
                (invQuadDecayFamily h u) +
            C * h ^ 1 * semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ -(0 : ℝ)) u) ∧
      ¬ SemiclassicalEllipticRegularity semiclassicalFourierBCalculus :=
  ⟨invQuadDecayFamily_mem_psiBhOp_zero, ellipticSet_invQuadDecayFamily,
    not_exists_global_elliptic_bound_invQuadDecayFamily,
    not_semiclassicalEllipticRegularity_fourier⟩

end PillarWitnessesAndSharpness

end Microlocal
