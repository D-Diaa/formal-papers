module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# General Center-Stable Null Set Theorem on $C^1$ Manifolds

This module proves the general (non-symmetric) Center-Stable Null Set and Unstable Fixed-Point
Avoidance Theorem on $C^1$ manifolds (Shub 1987; Lee et al. 2019), together with the
basis-independent determinant characterization of $C^1$ local diffeomorphisms, verified under
standard Lean axioms.

Given a linear endomorphism $A$ with a complex eigenvalue $|\lambda| > 1$, we split the
complexified characteristic polynomial into $|\zeta| \le 1$ and $|\zeta| > 1$ factors, lift to
coprime real polynomials $P_{cs} P_u = \chi_A$, and obtain an $A$-invariant splitting
$E = E_{cs} \oplus E_u$ ($E_u \ne 0$). Finite-sum Lyapunov norms built from the generalized
eigenspace decomposition over $\mathbb{C}$ make the unstable cone forward invariant and
exponentially expanding. Fubini's theorem, Haar uniqueness, chart lifting, and countable covering
on second-countable manifolds establish nullity and vanishing Riemannian volume of orbits
converging to unstable fixed points.

## Main declarations

- `Dynamics.unstableFixedPoints`, `Dynamics.unstableFixedPoints_def`,
  `Dynamics.mem_unstableFixedPoints_iff`: unstable fixed-point locus.
- `Dynamics.mem_unstableFixedPoints_of_hasEigenvalue_real`,
  `Dynamics.mem_unstableFixedPoints_iff_exists_matrix_eigenvalue`,
  `Dynamics.mem_unstableFixedPoints_iff_exists_charpoly_root`: spectral characterizations.
- `Dynamics.isLocalDiffeomorphAt_iff_det_ne_zero`,
  `Dynamics.isLocalDiffeomorph_iff_forall_det_ne_zero`: determinant criterion for $C^1$ local
  diffeomorphisms.
- `Dynamics.isNullSet_preimage_of_isLocalDiffeomorph`,
  `Dynamics.riemannianVolume_preimage_eq_zero_of_isLocalDiffeomorph`: preimage nullity on
  Lindelöf $C^1$ manifolds (possibly with boundary or corners).
- `Dynamics.exists_open_localTrappedSet_measure_eq_zero_of_unstable`,
  `Dynamics.exists_open_localTrappedSet_isNullSet_of_unstable`: local center-stable null-set
  theorems without symmetry or invertibility.
- `Dynamics.isNullSet_convergentTo_unstableFixedPoints_of_isLocalDiffeomorph`,
  `Dynamics.riemannianVolume_convergentTo_unstableFixedPoints_eq_zero`,
  `Dynamics.riemannianVolume_convergentTo_unstableFixedPoints_of_det_ne_zero`: global exclusion
  on second-countable $C^1$ manifolds.
- `Dynamics.exists_open_localTrappedSet_measure_eq_zero_nonsymmetric_unstable`,
  `Dynamics.pos_localTrappedSet_measure_rotation_witness`: spiral and sharpness witnesses.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Polynomial Set
open scoped Manifold Topology ContDiff TensorProduct ComplexConjugate

namespace Dynamics

section UnstableFixedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The set of unstable fixed points of `g : M → M`: fixed points `p` at which the
complexified manifold differential `(mfderiv I I g p).toLinearMap.baseChange ℂ` admits an
eigenvalue `μ : ℂ` with `1 < ‖μ‖`. -/
@[expose] def unstableFixedPoints (g : M → M) : Set M :=
  {p : M | g p = p ∧
    ∃ μ : ℂ, Module.End.HasEigenvalue ((mfderiv I I g p).toLinearMap.baseChange ℂ) μ ∧ 1 < ‖μ‖}

variable {I}

/-- Unfolding identity for `Dynamics.unstableFixedPoints`. -/
theorem unstableFixedPoints_def (g : M → M) :
    unstableFixedPoints I g = {p : M | g p = p ∧
      ∃ μ : ℂ,
        Module.End.HasEigenvalue ((mfderiv I I g p).toLinearMap.baseChange ℂ) μ ∧ 1 < ‖μ‖} :=
  rfl

/-- Membership characterization for `Dynamics.unstableFixedPoints`. -/
@[simp]
theorem mem_unstableFixedPoints_iff {g : M → M} {p : M} :
    p ∈ unstableFixedPoints I g ↔ g p = p ∧
      ∃ μ : ℂ,
        Module.End.HasEigenvalue ((mfderiv I I g p).toLinearMap.baseChange ℂ) μ ∧ 1 < ‖μ‖ :=
  Iff.rfl

private lemma one_tmul_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : V} (hv : v ≠ 0) : (1 : ℂ) ⊗ₜ[ℝ] v ≠ 0 := by
  let reMap := (TensorProduct.lid ℝ V).toLinearMap.comp (LinearMap.rTensor V Complex.reLm)
  intro hzero
  have h1 := congr_arg reMap hzero
  simp only [reMap, LinearMap.comp_apply, LinearMap.rTensor_tmul, Complex.reLm_coe,
    Complex.one_re, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul,
    map_zero] at h1
  exact hv h1

private lemma hasEigenvalue_baseChange_complex_of_real
    {V : Type*} [AddCommGroup V] [Module ℝ V] {A : V →ₗ[ℝ] V} {lam : ℝ}
    (heig : Module.End.HasEigenvalue A lam) :
    Module.End.HasEigenvalue (A.baseChange ℂ) (lam : ℂ) := by
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, one_tmul_ne_zero hv_ne⟩
  rw [LinearMap.baseChange_tmul, Module.End.mem_eigenspace_iff.mp hv_mem,
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, Complex.coe_algebraMap,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A fixed point `p` of `g` whose manifold differential `mfderiv I I g p` admits a real
eigenvalue `lam` with `1 < |lam|` belongs to `Dynamics.unstableFixedPoints I g`. -/
theorem mem_unstableFixedPoints_of_hasEigenvalue_real {g : M → M} {p : M}
    (hgp : g p = p) {lam : ℝ} (hlam : 1 < |lam|)
    (heig : Module.End.HasEigenvalue (mfderiv I I g p).toLinearMap lam) :
    p ∈ unstableFixedPoints I g :=
  ⟨hgp, (lam : ℂ), hasEigenvalue_baseChange_complex_of_real heig,
    by simpa [Complex.norm_real] using hlam⟩

/-- Matrix eigenvalue characterization of `Dynamics.unstableFixedPoints`: for any finite basis
`b` of `TangentSpace I p`, `p` lies in `unstableFixedPoints I g` if and only if `g p = p` and
the complexified matrix of `mfderiv I I g p` in `b` has an eigenvalue `μ` with `1 < ‖μ‖`. -/
theorem mem_unstableFixedPoints_iff_exists_matrix_eigenvalue
    [FiniteDimensional ℝ E] {g : M → M} {p : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I p)) :
    p ∈ unstableFixedPoints I g ↔ g p = p ∧
      ∃ μ : ℂ,
        Module.End.HasEigenvalue
          (((LinearMap.toMatrix b b (mfderiv I I g p).toLinearMap).map
            Complex.ofRealHom).mulVecLin) μ ∧ 1 < ‖μ‖ := by
  let A : Module.End ℝ (TangentSpace I p) := (mfderiv I I g p).toLinearMap
  let B : Module.End ℂ (ι → ℂ) :=
    ((LinearMap.toMatrix b b A).map Complex.ofRealHom).mulVecLin
  have hpoly : B.charpoly = (A.baseChange ℂ).charpoly := by
    dsimp only [B]
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map, LinearMap.charpoly_toMatrix A b,
      LinearMap.charpoly_baseChange]
    rfl
  simp only [mem_unstableFixedPoints_iff]
  refine and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_left fun _ ↦ ?_
  change Module.End.HasEigenvalue (A.baseChange ℂ) μ ↔ Module.End.HasEigenvalue B μ
  simp only [Module.End.hasEigenvalue_iff_isRoot_charpoly, hpoly]

/-- Characteristic-polynomial characterization of `Dynamics.unstableFixedPoints`: `p` lies in
`unstableFixedPoints I g` if and only if `g p = p` and the characteristic polynomial of
`mfderiv I I g p` over `ℝ` has a complex root `μ` with `1 < ‖μ‖`. -/
theorem mem_unstableFixedPoints_iff_exists_charpoly_root
    [FiniteDimensional ℝ E] {g : M → M} {p : M} :
    p ∈ unstableFixedPoints I g ↔ g p = p ∧
      ∃ μ : ℂ,
        ((mfderiv I I g p).toLinearMap.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ 1 < ‖μ‖ := by
  let A : Module.End ℝ (TangentSpace I p) := (mfderiv I I g p).toLinearMap
  simp only [mem_unstableFixedPoints_iff]
  refine and_congr_right fun _ ↦ exists_congr fun μ ↦ and_congr_left fun _ ↦ ?_
  change Module.End.HasEigenvalue (A.baseChange ℂ) μ ↔
    (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange]

end UnstableFixedPoints

section LocalDiffeomorphCharacterization

/-- **Basis-independent determinant characterization of local diffeomorphisms at a point**:
if `g : M → N` is $C^1$ at an interior point `x`, then `g` is a $C^1$ local diffeomorphism at `x`
if and only if the matrix of `mfderiv I J g x` with respect to any finite bases `b₁` of
`TangentSpace I x` and `b₂` of `TangentSpace J (g x)` has nonzero determinant. -/
theorem isLocalDiffeomorphAt_iff_det_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    {g : M → N} {x : M} (hg : ContMDiffAt I J 1 g x) (hIx : I.IsInteriorPoint x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₁ : Module.Basis ι ℝ (TangentSpace I x))
    (b₂ : Module.Basis ι ℝ (TangentSpace J (g x))) :
    (LinearMap.toMatrix b₁ b₂ (mfderiv I J g x).toLinearMap).det ≠ 0 ↔
      IsLocalDiffeomorphAt I J 1 g x := by
  have _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have _ : FiniteDimensional ℝ (TangentSpace J (g x)) :=
    inferInstanceAs (FiniteDimensional ℝ E')
  constructor
  · intro hdet
    obtain ⟨u, hu_nhds, hu_cd⟩ := (contMDiffWithinAt_iff_contMDiffOn_nhds (by simp)).mp hg
    let e : TangentSpace I x ≃L[ℝ] TangentSpace J (g x) :=
      (LinearEquiv.ofIsUnitDet hdet.isUnit).toContinuousLinearEquiv
    have he : (e : TangentSpace I x →L[ℝ] TangentSpace J (g x)) = mfderiv I J g x := by
      ext v; rfl
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (hu_cd.mono interior_subset) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (by simpa using hu_nhds)) hIx le_rfl he
  · intro hloc
    let e := hloc.mfderivToContinuousLinearEquiv one_ne_zero
    have he : (e.toLinearEquiv : TangentSpace I x →ₗ[ℝ] TangentSpace J (g x)) =
        (mfderiv I J g x).toLinearMap := by ext v; rfl
    rw [← he]
    exact (LinearEquiv.isUnit_det e.toLinearEquiv b₁ b₂).ne_zero

/-- **Global determinant characterization of $C^1$ local diffeomorphisms**: on a boundaryless
finite-dimensional $C^1$ manifold, a $C^1$ self-map `g : M → M` is a $C^1$ local diffeomorphism
if and only if `LinearMap.det (mfderiv I I g x).toLinearMap ≠ 0` at every `x : M`. -/
theorem isLocalDiffeomorph_iff_forall_det_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {g : M → M} (hg : ContMDiff I I 1 g) :
    (∀ x : M, LinearMap.det (mfderiv I I g x).toLinearMap ≠ 0) ↔
      IsLocalDiffeomorph I I 1 g := by
  refine forall_congr' fun x ↦ ?_
  have _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [← LinearMap.det_toMatrix b (mfderiv I I g x).toLinearMap]
  exact isLocalDiffeomorphAt_iff_det_ne_zero (hg x) BoundarylessManifold.isInteriorPoint b b

end LocalDiffeomorphCharacterization

section PreimageNull

private lemma isNullSet_of_subset_extChartAt_null
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {x₀ : M} {A : Set M} (hA : A ⊆ (extChartAt I x₀).source)
    (hnull : ∀ (μ : Measure E) [μ.IsAddHaarMeasure], μ (extChartAt I x₀ '' A) = 0) :
    TauCeti.IsNullSet I A := by
  rw [TauCeti.isNullSet_iff]
  intro α μ _
  let τ : E → E := extChartAt I α ∘ (extChartAt I x₀).symm
  let U : Set E := (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (extChartAt I α).source
  have hτ_diff : DifferentiableOn ℝ τ U :=
    (contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_extChartAt (I := I) (x := α)).comp
      ((contMDiffOn_extChartAt_symm (I := I) x₀).mono inter_subset_left)
      fun _ hy ↦ by simpa [extChartAt_source] using hy.2)).differentiableOn one_ne_zero
  let T : Set E := extChartAt I x₀ '' (A ∩ (extChartAt I α).source)
  have hTU : T ⊆ U := by
    rintro y ⟨z, ⟨hzA, hzα⟩, rfl⟩
    exact ⟨(extChartAt I x₀).map_source (hA hzA),
      by simpa only [mem_preimage, (extChartAt I x₀).left_inv (hA hzA)] using hzα⟩
  have himg_eq : extChartAt I α '' (A ∩ (extChartAt I α).source) = τ '' T := by
    rw [image_image]
    exact image_congr fun z hz ↦
      by simp only [τ, Function.comp_apply, (extChartAt I x₀).left_inv (hA hz.1)]
  rw [himg_eq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (hτ_diff.mono hTU)
    (measure_mono_null (image_mono inter_subset_left) (hnull μ))

/-- **Preimage-null theorem for $C^1$ local diffeomorphisms**: if `g : M → M` is a $C^1$ local
diffeomorphism on a Lindelöf finite-dimensional $C^1$ manifold (possibly with boundary or
corners), then preimages under `g` preserve `TauCeti.IsNullSet I`. -/
theorem isNullSet_preimage_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [LindelofSpace M] {g : M → M} (hg : IsLocalDiffeomorph I I 1 g)
    {s : Set M} (hs : TauCeti.IsNullSet I s) :
    TauCeti.IsNullSet I (g ⁻¹' s) := by
  have hloc_null : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
      TauCeti.IsNullSet I (g ⁻¹' s ∩ W) := by
    intro x₀
    let Ψ := (hg x₀).localInverse
    let W : Set M := Ψ.target ∩ (extChartAt I x₀).source ∩
      g ⁻¹' (Ψ.source ∩ (extChartAt I (g x₀)).source)
    have hW_open : IsOpen W :=
      (Ψ.open_target.inter (isOpen_extChartAt_source x₀)).inter
        ((Ψ.open_source.inter (isOpen_extChartAt_source (g x₀))).preimage hg.contMDiff.continuous)
    refine ⟨W, hW_open, ⟨⟨(hg x₀).localInverse_mem_target, mem_extChartAt_source x₀⟩,
      ⟨(hg x₀).localInverse_mem_source, mem_extChartAt_source (g x₀)⟩⟩,
      isNullSet_of_subset_extChartAt_null (fun z hz ↦ hz.2.1.2) fun μ _ ↦ ?_⟩
    let F : E → E := extChartAt I x₀ ∘ Ψ ∘ (extChartAt I (g x₀)).symm
    let U : Set E := (extChartAt I (g x₀)).target ∩
      (extChartAt I (g x₀)).symm ⁻¹' (Ψ.source ∩ Ψ ⁻¹' W)
    have hF_diff : DifferentiableOn ℝ F U := by
      have hΨ : ContMDiffOn I I 1 Ψ Ψ.source := (hg x₀).contMDiffOn_localInverse
      have h1 : ContMDiffOn I 𝓘(ℝ, E) 1 (extChartAt I x₀ ∘ Ψ) (Ψ.source ∩ Ψ ⁻¹' W) :=
        (contMDiffOn_extChartAt (I := I) (x := x₀)).comp (hΨ.mono inter_subset_left)
          fun z hz ↦ by simpa [extChartAt_source] using hz.2.1.2
      have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 F U :=
        h1.comp ((contMDiffOn_extChartAt_symm (g x₀)).mono (inter_subset_left : U ⊆ _))
          fun _ hy ↦ hy.2
      exact (contMDiffOn_iff_contDiffOn.mp h2).differentiableOn one_ne_zero
    let S₁ : Set E := U ∩ (extChartAt I (g x₀) '' (s ∩ (extChartAt I (g x₀)).source))
    have himg_sub : extChartAt I x₀ '' (g ⁻¹' s ∩ W) ⊆ F '' S₁ := by
      rintro y ⟨z, ⟨hzs, ⟨hzΨt, hzx₀⟩, hzgΨs, hzgx₀⟩, rfl⟩
      have hsymm : Ψ (g z) = z := (hg x₀).localInverse_left_inv hzΨt
      refine ⟨extChartAt I (g x₀) (g z), ⟨⟨(extChartAt I (g x₀)).map_source hzgx₀, ?_⟩,
        ⟨g z, ⟨hzs, hzgx₀⟩, rfl⟩⟩, ?_⟩
      · rw [mem_preimage, (extChartAt I (g x₀)).left_inv hzgx₀]
        exact ⟨hzgΨs, by simpa [hsymm] using ⟨⟨hzΨt, hzx₀⟩, ⟨hzgΨs, hzgx₀⟩⟩⟩
      · simp only [F, Function.comp_apply, (extChartAt I (g x₀)).left_inv hzgx₀, hsymm]
    exact measure_mono_null himg_sub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (hF_diff.mono inter_subset_left)
      (measure_mono_null inter_subset_right (hs.chartwise (g x₀) μ)))
  choose W hW_open hxW hW_null using hloc_null
  obtain ⟨t, ht_count, ht_cover⟩ :=
    LindelofSpace.elim_nhds_subcover W (fun x ↦ (hW_open x).mem_nhds (hxW x))
  refine (TauCeti.IsNullSet.biUnion ht_count fun x _ ↦ hW_null x).mono fun y hy ↦ ?_
  obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.mp (ht_cover ▸ mem_univ y)
  exact mem_iUnion₂.mpr ⟨x, hxt, hy, hyW⟩

/-- **Riemannian preimage-null theorem for $C^1$ local diffeomorphisms**: on a Lindelöf
finite-dimensional $C^1$ manifold equipped with a continuous Riemannian metric, preimages of
Riemannian-null sets under a $C^1$ local diffeomorphism `g : M → M` have Riemannian volume
zero. -/
theorem riemannianVolume_preimage_eq_zero_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → M} (hg : IsLocalDiffeomorph I I 1 g) {s : Set M}
    (hs : TauCeti.riemannianVolume I M s = 0) :
    TauCeti.riemannianVolume I M (g ⁻¹' s) = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  rw [← TauCeti.isNullSet_iff_riemannianVolume_eq_zero] at hs ⊢
  exact isNullSet_preimage_of_isLocalDiffeomorph hg hs

end PreimageNull

section SpectralSplitting

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private def rePoly : ℂ[X] →+ ℝ[X] where
  toFun f := ∑ i ∈ f.support, Polynomial.monomial i (f.coeff i).re
  map_zero' := by simp
  map_add' f g := by
    ext n
    have hsum : ∀ (h : ℂ[X]),
        (∑ i ∈ h.support, if i = n then (h.coeff i).re else 0) = (h.coeff n).re := fun h ↦ by
      rw [Finset.sum_ite_eq']
      split_ifs with hn <;> simp [Polynomial.notMem_support_iff.mp, *]
    rw [Polynomial.coeff_add, coeff_finset_sum, coeff_finset_sum, coeff_finset_sum]
    simp only [Polynomial.coeff_monomial_apply]
    rw [hsum f, hsum g, hsum (f + g), Polynomial.coeff_add, Complex.add_re]

private lemma rePoly_coeff (f : ℂ[X]) (n : ℕ) : (rePoly f).coeff n = (f.coeff n).re := by
  dsimp [rePoly]; rw [coeff_finset_sum]; simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']; split_ifs with hn <;> simp [Polynomial.notMem_support_iff.mp, *]

private lemma rePoly_one : rePoly (1 : ℂ[X]) = 1 := by
  ext n; rw [rePoly_coeff, Polynomial.coeff_one, Polynomial.coeff_one]; split_ifs <;> simp

private lemma rePoly_mul_map (f : ℂ[X]) (g : ℝ[X]) :
    rePoly (f * g.map (algebraMap ℝ ℂ)) = rePoly f * g := by
  ext n; rw [rePoly_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul]
  change Complex.reLm (∑ x ∈ Finset.antidiagonal n,
    f.coeff x.1 * (g.map (algebraMap ℝ ℂ)).coeff x.2) = _
  rw [map_sum Complex.reLm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Polynomial.coeff_map, rePoly_coeff, Complex.reLm_coe, Complex.coe_algebraMap,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma map_rePoly_of_conj_eq {f : ℂ[X]} (hf : f.map (starRingEnd ℂ) = f) :
    (rePoly f).map (algebraMap ℝ ℂ) = f := by
  ext n; rw [Polynomial.coeff_map, rePoly_coeff, Complex.coe_algebraMap]
  have hconj : starRingEnd ℂ (f.coeff n) = f.coeff n := by
    simpa [Polynomial.coeff_map] using congr_arg (fun p : ℂ[X] ↦ p.coeff n) hf
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj).symm

private lemma isCoprime_multiset_prod_left {α R : Type*} [CommRing R]
    {m : Multiset α} {f : α → R} {y : R} (h : ∀ a ∈ m, IsCoprime (f a) y) :
    IsCoprime (m.map f).prod y := by
  induction m using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a s)).mul_left
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma aeval_apply_of_eigenvector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} {μ : K} {v : V} (hv : f v = μ • v) (P : K[X]) :
    Polynomial.aeval f P v = P.eval μ • v := by
  have hpow : ∀ n : ℕ, (f ^ n) v = μ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, mul_comm, ← pow_succ']
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq, add_smul]
  | monomial n a => simp [Polynomial.aeval_monomial, hpow n, smul_smul, mul_comm]

private lemma eval_multiset_prod_X_sub_C_eq_zero {R : Multiset ℂ} {μ : ℂ}
    (h : (R.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod.eval μ = 0) : μ ∈ R := by
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
  obtain ⟨q, hq, hq0⟩ := h; obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hq
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
  exact hq0 ▸ hz

private lemma map_conj_multiset_prod_X_sub_C {R : Multiset ℂ}
    (hR : R.map (starRingEnd ℂ) = R) :
    (R.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod.map (starRingEnd ℂ) =
      (R.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  have heq : ((Polynomial.map (starRingEnd ℂ)) ∘ fun z : ℂ ↦ Polynomial.X - Polynomial.C z) =
      (fun z : ℂ ↦ Polynomial.X - Polynomial.C z) ∘ (starRingEnd ℂ) := by ext1 z; simp
  rw [heq, ← Multiset.map_map, hR]

private lemma ker_aeval_invariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (P : ℝ[X]) :
    ∀ x ∈ LinearMap.ker (Polynomial.aeval A P), A x ∈ LinearMap.ker (Polynomial.aeval A P) := by
  intro x hx
  have hcomm : Polynomial.aeval A P * A = A * Polynomial.aeval A P := by
    simpa [map_mul, Polynomial.aeval_X] using
      congr_arg (Polynomial.aeval A) (mul_comm P Polynomial.X)
  change (Polynomial.aeval A P) (A x) = 0
  calc (Polynomial.aeval A P) (A x) = (Polynomial.aeval A P * A) x := rfl
    _ = A ((Polynomial.aeval A P) x) := by rw [hcomm]; rfl
    _ = 0 := by rw [LinearMap.mem_ker.mp hx, map_zero]

private lemma aeval_restrict_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (P : ℝ[X]) {S : Submodule ℝ E}
    (hS : ∀ x ∈ S, A x ∈ S) (hker : S ≤ LinearMap.ker (Polynomial.aeval A P)) :
    Polynomial.aeval (A.restrict hS) P = 0 := by
  ext x
  have hsub : ∀ (Q : ℝ[X]) (y : S),
      ((Polynomial.aeval (A.restrict hS) Q y : S) : E) = Polynomial.aeval A Q (y : E) := by
    intro Q y
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      have hpow : ∀ (k : ℕ) (z : S), (((A.restrict hS) ^ k) z : E) = (A ^ k) (z : E) := fun k z ↦ by
        induction k with
        | zero => simp
        | succ k ih => simpa [pow_succ', mul_apply_eq_comp] using congr_arg A ih
      simp [Polynomial.aeval_monomial, hpow n y]
  simpa [Submodule.ext_iff] using (hsub P x).trans (LinearMap.mem_ker.mp (hker x.2))

private lemma aeval_baseChange_map_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : Module.End ℝ V} {P : ℝ[X]} (hL : Polynomial.aeval L P = 0) :
    Polynomial.aeval (L.baseChange ℂ) (P.map (algebraMap ℝ ℂ)) = 0 := by
  change Polynomial.aeval (Module.End.baseChangeHom ℝ ℂ V L) (P.map (algebraMap ℝ ℂ)) = 0
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, hL, map_zero]

private lemma spectral_splitting_of_unstable
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (A : Module.End ℝ E) {μ₀ : ℂ}
    (hμ₀_eig : Module.End.HasEigenvalue (A.baseChange ℂ) μ₀) (hμ₀_norm : 1 < ‖μ₀‖) :
    ∃ (Ecs Eu : Submodule ℝ E)
      (hEcs : ∀ x ∈ Ecs, A x ∈ Ecs) (hEu : ∀ x ∈ Eu, A x ∈ Eu)
      (Au_inv : Module.End ℝ Eu) (lamU : ℝ),
      IsCompl Ecs Eu ∧ 1 < lamU ∧ Eu ≠ ⊥ ∧
      Au_inv.comp (A.restrict hEu) = 1 ∧ (A.restrict hEu).comp Au_inv = 1 ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue ((A.restrict hEcs).baseChange ℂ) μ → ‖μ‖ ≤ 1) ∧
      (∀ ν : ℂ, Module.End.HasEigenvalue (Au_inv.baseChange ℂ) ν → ‖ν‖ ≤ lamU⁻¹) := by
  classical
  let Q : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hQ_monic : Q.Monic := A.charpoly_monic.map (algebraMap ℝ ℂ)
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  have hroots_conj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
    have hQ_conj : Q.map (starRingEnd ℂ) = Q := by
      dsimp [Q]; rw [Polynomial.map_map]; congr 1; ext r; simp
    rw [← hQ_splits.roots_map (starRingEnd ℂ), hQ_conj]
  let Rcs := Q.roots.filter (fun z : ℂ ↦ ‖z‖ ≤ 1)
  let Ru := Q.roots.filter (fun z : ℂ ↦ 1 < ‖z‖)
  have hR_add : Rcs + Ru = Q.roots := by
    have hnot : (fun z : ℂ ↦ ¬(‖z‖ ≤ 1)) = (fun z : ℂ ↦ 1 < ‖z‖) := by ext z; exact not_le
    simpa [Rcs, Ru, hnot] using Multiset.filter_add_not (fun z : ℂ ↦ ‖z‖ ≤ 1) Q.roots
  have hfilter_conj : ∀ (p : ℂ → Prop) [DecidablePred p], (∀ z, p (starRingEnd ℂ z) ↔ p z) →
      (Q.roots.filter p).map (starRingEnd ℂ) = Q.roots.filter p := fun p _ hp ↦ by
    have hf : starRingEnd ℂ ∘ starRingEnd ℂ = id := funext Complex.conj_conj
    conv_lhs =>
      rw [← hroots_conj, Multiset.filter_map,
        show Q.roots.filter (p ∘ starRingEnd ℂ) = Q.roots.filter p from
          Multiset.filter_congr fun z _ ↦ hp z, Multiset.map_map, hf, Multiset.map_id]
  let Qcs := (Rcs.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod
  let Qu := (Ru.map (fun z : ℂ ↦ Polynomial.X - Polynomial.C z)).prod
  have hQcs_Qu : Qcs * Qu = Q := by
    dsimp [Qcs, Qu]
    rw [← Multiset.prod_add, ← Multiset.map_add, hR_add,
      ← hQ_splits.eq_prod_roots_of_monic hQ_monic]
  let Pcs := rePoly Qcs
  let Pu := rePoly Qu
  have hPcs_map : Pcs.map (algebraMap ℝ ℂ) = Qcs := map_rePoly_of_conj_eq
    (map_conj_multiset_prod_X_sub_C (hfilter_conj _ fun z ↦ by simp))
  have hPu_map : Pu.map (algebraMap ℝ ℂ) = Qu := map_rePoly_of_conj_eq
    (map_conj_multiset_prod_X_sub_C (hfilter_conj _ fun z ↦ by simp))
  have hPcs_Pu : Pcs * Pu = A.charpoly := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [Polynomial.map_mul, hPcs_map, hPu_map, hQcs_Qu]
  have hP_coprime : IsCoprime Pcs Pu := by
    have hQ_coprime : IsCoprime Qcs Qu :=
      isCoprime_multiset_prod_left fun a ha ↦ (isCoprime_multiset_prod_left fun b hb ↦
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub <| (sub_ne_zero.mpr fun hab ↦ by
          linarith [hab ▸ (Multiset.mem_filter.mp ha).2,
            (Multiset.mem_filter.mp hb).2]).isUnit).symm).symm
    obtain ⟨U, V, hUV⟩ := hQ_coprime
    refine ⟨rePoly U, rePoly V, ?_⟩
    have h1 := congr_arg rePoly hUV
    rwa [rePoly.map_add, ← hPcs_map, ← hPu_map, rePoly_mul_map, rePoly_mul_map, rePoly_one] at h1
  let Ecs := LinearMap.ker (Polynomial.aeval A Pcs)
  let Eu := LinearMap.ker (Polynomial.aeval A Pu)
  have hcompl : IsCompl Ecs Eu := by
    obtain ⟨U, V, hUV⟩ := hP_coprime
    have hbez : Polynomial.aeval A U * Polynomial.aeval A Pcs +
        Polynomial.aeval A V * Polynomial.aeval A Pu = 1 := by
      simpa only [map_add, map_mul, map_one] using congr_arg (Polynomial.aeval A) hUV
    have hker_prod : ∀ (P₁ P₂ W : ℝ[X]) (_ : P₁ * (W * P₂) = W * A.charpoly) (x : E),
        (Polynomial.aeval A W * Polynomial.aeval A P₂) x ∈
          LinearMap.ker (Polynomial.aeval A P₁) := fun P₁ P₂ W hW x ↦ by
      change (Polynomial.aeval A P₁) ((Polynomial.aeval A W * Polynomial.aeval A P₂) x) = 0
      have h0 : Polynomial.aeval A (P₁ * (W * P₂)) = 0 := by
        rw [hW, map_mul, LinearMap.aeval_self_charpoly, mul_zero]
      simpa [map_mul, mul_apply_eq_comp] using congr_arg (fun f : Module.End ℝ E ↦ f x) h0
    refine ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxcs, hxu⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    · have hx1 : (1 : Module.End ℝ E) x = x := rfl
      rw [← hx1, ← hbez, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        LinearMap.mem_ker.mp hxcs, LinearMap.mem_ker.mp hxu, map_zero, map_zero, add_zero]
    · have hx_eq : (Polynomial.aeval A V * Polynomial.aeval A Pu) x +
          (Polynomial.aeval A U * Polynomial.aeval A Pcs) x = x := by
        simpa [add_comm] using congr_arg (fun f : Module.End ℝ E ↦ f x) hbez
      rw [← hx_eq]
      exact Submodule.add_mem_sup (hker_prod Pcs Pu V (by rw [← hPcs_Pu]; ring) x)
        (hker_prod Pu Pcs U (by rw [← hPcs_Pu]; ring) x)
  have hEcs := ker_aeval_invariant A Pcs
  have hEu := ker_aeval_invariant A Pu
  let Acs := A.restrict hEcs
  let Au := A.restrict hEu
  have hAcs_aeval : Polynomial.aeval Acs Pcs = 0 := aeval_restrict_eq_zero A Pcs hEcs le_rfl
  have hAu_aeval : Polynomial.aeval Au Pu = 0 := aeval_restrict_eq_zero A Pu hEu le_rfl
  have hEu_ne_bot : Eu ≠ ⊥ := by
    intro hbot
    have hPcs_zero : Polynomial.aeval A Pcs = 0 := by
      have hEcs_top : LinearMap.ker (Polynomial.aeval A Pcs) = ⊤ := by
        change Ecs = ⊤; simpa [hbot] using hcompl.sup_eq_top
      ext x; exact LinearMap.mem_ker.mp (hEcs_top ▸ Submodule.mem_top)
    have hQcs_zero := hPcs_map ▸ aeval_baseChange_map_eq_zero hPcs_zero
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ₀_eig.exists_hasEigenvector
    have heval : Qcs.eval μ₀ • v = 0 := by
      rw [← aeval_apply_of_eigenvector (Module.End.mem_eigenspace_iff.mp hv_mem) Qcs,
        hQcs_zero, LinearMap.zero_apply]
    exact hv_ne ((smul_eq_zero.mp heval).resolve_left fun h ↦ by
      linarith [(Multiset.mem_filter.mp (eval_multiset_prod_X_sub_C_eq_zero h)).2])
  have hRu_ne : Ru ≠ 0 := by
    have hQ_root : Q.IsRoot μ₀ := by
      dsimp [Q]; rw [← LinearMap.charpoly_baseChange]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hμ₀_eig
    have hmem : μ₀ ∈ Ru :=
      Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hQ_monic.ne_zero).mpr hQ_root, hμ₀_norm⟩
    exact fun h0 ↦ by simp [h0] at hmem
  let lamU : ℝ := Ru.toFinset.inf' (Multiset.toFinset_nonempty.mpr hRu_ne) norm
  have hlamU_gt : 1 < lamU := (Finset.lt_inf'_iff _).mpr fun z hz ↦
    (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  have hPu_coeff_ne : Pu.coeff 0 ≠ 0 := by
    intro h0
    have hQu0 : Qu.eval 0 = 0 := by
      rw [← hPu_map, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, h0, map_zero]
    have hz1 := (Multiset.mem_filter.mp (eval_multiset_prod_X_sub_C_eq_zero hQu0)).2
    norm_num at hz1
  let Au_inv : Module.End ℝ Eu := -((Pu.coeff 0)⁻¹) • Polynomial.aeval Au Pu.divX
  have hdiv : Au * Polynomial.aeval Au Pu.divX =
      -algebraMap ℝ (Module.End ℝ Eu) (Pu.coeff 0) := by
    have h := congr_arg (Polynomial.aeval Au) (Polynomial.X_mul_divX_add Pu)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hAu_aeval] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcomm : Polynomial.aeval Au Pu.divX * Au = Au * Polynomial.aeval Au Pu.divX := by
    simpa [map_mul, Polynomial.aeval_X] using
      congr_arg (Polynomial.aeval Au) (mul_comm Pu.divX Polynomial.X)
  have hAu_inv_right : Au.comp Au_inv = 1 := by
    change Au * (-((Pu.coeff 0)⁻¹) • Polynomial.aeval Au Pu.divX) = 1
    rw [mul_smul_comm, hdiv, neg_smul, smul_neg, neg_neg, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ hPu_coeff_ne, one_smul]
  have hAu_inv_left : Au_inv.comp Au = 1 := by
    change (-((Pu.coeff 0)⁻¹) • Polynomial.aeval Au Pu.divX) * Au = 1
    rw [smul_mul_assoc, hcomm, hdiv, neg_smul, smul_neg, neg_neg,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hPu_coeff_ne, one_smul]
  have hAcs_eigs : ∀ μ : ℂ, Module.End.HasEigenvalue (Acs.baseChange ℂ) μ → ‖μ‖ ≤ 1 := by
    intro μ hμ; obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
    have hQcs_zero := hPcs_map ▸ aeval_baseChange_map_eq_zero hAcs_aeval
    have heval : Qcs.eval μ • w = 0 := by
      rw [← aeval_apply_of_eigenvector (Module.End.mem_eigenspace_iff.mp hw_mem) Qcs,
        hQcs_zero, LinearMap.zero_apply]
    exact (Multiset.mem_filter.mp
      (eval_multiset_prod_X_sub_C_eq_zero ((smul_eq_zero.mp heval).resolve_right hw_ne))).2
  have hAu_inv_eigs : ∀ ν : ℂ, Module.End.HasEigenvalue (Au_inv.baseChange ℂ) ν → ‖ν‖ ≤ lamU⁻¹ := by
    intro ν hν; obtain ⟨w, hw_mem, hw_ne⟩ := hν.exists_hasEigenvector
    have hcomp_id : (Au.baseChange ℂ).comp (Au_inv.baseChange ℂ) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hAu_inv_right]; exact LinearMap.baseChange_id
    have hw_eq : ν • (Au.baseChange ℂ) w = w := by
      rw [← map_smul, ← Module.End.mem_eigenspace_iff.mp hw_mem]
      exact congr_arg (fun f : Module.End ℂ _ ↦ f w) hcomp_id
    have hν_ne : ν ≠ 0 := by rintro rfl; simp only [zero_smul] at hw_eq; exact hw_ne hw_eq.symm
    have hw_eig : (Au.baseChange ℂ) w = ν⁻¹ • w := by
      rw [← one_smul ℂ ((Au.baseChange ℂ) w), ← inv_mul_cancel₀ hν_ne, mul_smul, hw_eq]
    have hQu_zero := hPu_map ▸ aeval_baseChange_map_eq_zero hAu_aeval
    have heval : Qu.eval ν⁻¹ • w = 0 := by
      rw [← aeval_apply_of_eigenvector hw_eig Qu, hQu_zero, LinearMap.zero_apply]
    have hmem := eval_multiset_prod_X_sub_C_eq_zero ((smul_eq_zero.mp heval).resolve_right hw_ne)
    have hle : lamU ≤ ‖ν‖⁻¹ := by
      simpa [norm_inv] using Finset.inf'_le norm (Multiset.mem_toFinset.mpr hmem)
    calc ‖ν‖ = (‖ν‖⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ lamU⁻¹ := inv_anti₀ (by linarith) hle
  exact ⟨Ecs, Eu, hEcs, hEu, Au_inv, lamU, hcompl, hlamU_gt, hEu_ne_bot, hAu_inv_left,
    hAu_inv_right, hAcs_eigs, hAu_inv_eigs⟩

end SpectralSplitting

section LyapunovNorm

private lemma finsupp_sum_apply {α ι R : Type*} [Semiring R] (s : Finset α)
    (f : α → ι →₀ R) (i : ι) : (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha => simp [Finset.sum_insert ha]

private lemma tendsto_finset_sum_zero {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa only [zero_add] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_pow_apply_coord_of_eigs_lt_one
    {W : Type*} [AddCommGroup W] [Module ℝ W] (L : Module.End ℝ W)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (L.baseChange ℂ) μ → ‖μ‖ < 1)
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℝ W) :
    ∀ (i₀ i : ι), Tendsto (fun n : ℕ ↦ b.repr ((L ^ n) (b i₀)) i) atTop (𝓝 0) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let L_ℂ := L.baseChange ℂ
  let b_ℂ := Algebra.TensorProduct.basis ℂ b
  have _ : FiniteDimensional ℂ (ℂ ⊗[ℝ] W) := Module.Finite.of_basis b_ℂ
  let S : Submodule ℂ (ℂ ⊗[ℝ] W) :=
    { carrier := {z | ∀ i : ι, Tendsto (fun n : ℕ ↦ b_ℂ.repr ((L_ℂ ^ n) z) i) atTop (𝓝 0)}
      zero_mem' := fun i ↦ by simp
      add_mem' := fun hx hy i ↦ by simpa [map_add] using (hx i).add (hy i)
      smul_mem' := fun c _ hx i ↦ by simpa [map_smul] using (hx i).const_smul c }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top L_ℂ]
    refine iSup_le fun μ z hz ↦ ?_
    by_cases hz0 : z = 0
    · rw [hz0]; exact S.zero_mem
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace L_ℂ μ z).mp hz
    have hμ_lt : ‖μ‖ < 1 := heig μ <| Module.End.hasEigenvalue_of_hasGenEigenvalue (k := m) <| by
      rw [Module.End.hasGenEigenvalue_iff, Submodule.ne_bot_iff]
      exact ⟨z, by rw [Module.End.genEigenspace_nat]; exact LinearMap.mem_ker.mpr hm, hz0⟩
    intro i
    let N_op : Module.End ℂ (ℂ ⊗[ℝ] W) := L_ℂ - μ • 1
    have hcomm : Commute N_op (μ • (1 : Module.End ℂ (ℂ ⊗[ℝ] W))) :=
      (Commute.one_right N_op).smul_right μ
    have hpow_z : ∀ n ≥ m, (L_ℂ ^ n) z =
        ∑ j ∈ Finset.range m, ((n.choose j : ℂ) * μ ^ (n - j)) • ((N_op ^ j) z) := by
      intro n hn
      have hterm_apply : ∀ j : ℕ,
          (N_op ^ j * (μ • (1 : Module.End ℂ (ℂ ⊗[ℝ] W))) ^ (n - j) *
            (n.choose j : Module.End ℂ (ℂ ⊗[ℝ] W))) z =
            ((n.choose j : ℂ) * μ ^ (n - j)) • ((N_op ^ j) z) := fun j ↦ by
        have hnat : (n.choose j : Module.End ℂ (ℂ ⊗[ℝ] W)) z = (n.choose j : ℂ) • z := by
          rw [← nsmul_one, LinearMap.smul_apply, one_apply_eq_self, Nat.cast_smul_eq_nsmul]
        simp only [mul_apply_eq_comp, hnat, smul_pow, one_pow, LinearMap.smul_apply,
          one_apply_eq_self, map_smul, smul_smul, mul_comm]
      rw [show L_ℂ = N_op + μ • 1 by simp [N_op], hcomm.add_pow n]
      simp only [LinearMap.sum_apply, hterm_apply]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m ≤ n + 1))]
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm, pow_add, mul_apply_eq_comp, hm, map_zero, smul_zero]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hterm : ∀ j : ℕ, Tendsto (fun n : ℕ ↦
        ‖((n.choose j : ℂ) * μ ^ (n - j)) • b_ℂ.repr ((N_op ^ j) z) i‖) atTop (𝓝 0) := by
      intro j
      let Cj : ℝ := ‖b_ℂ.repr ((N_op ^ j) z) i‖
      by_cases hμ0 : μ = 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (j + 1)] with n hn
        simp [hμ0, zero_pow (by omega : n - j ≠ 0)]
      · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
        have hlim : Tendsto (fun n : ℕ ↦
            (‖μ‖⁻¹ ^ j * Cj) * ((n : ℝ) ^ j * ‖μ‖ ^ n)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg μ)
            hμ_lt).const_mul (‖μ‖⁻¹ ^ j * Cj)
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
        filter_upwards [eventually_ge_atTop j] with n hjn
        rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow,
          show ‖μ‖ ^ (n - j) = ‖μ‖⁻¹ ^ j * ‖μ‖ ^ n by rw [inv_pow, ← div_eq_inv_mul,
            eq_div_iff (pow_ne_zero j hμ_pos.ne'), ← pow_add, Nat.sub_add_cancel hjn]]
        have hchoose : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        nlinarith [mul_le_mul_of_nonneg_right hchoose
          (by positivity : 0 ≤ ‖μ‖⁻¹ ^ j * ‖μ‖ ^ n * Cj)]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_finset_sum_zero (Finset.range m) fun j _ ↦ hterm j)
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hpow_z n hn, map_sum, finsupp_sum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply]
    exact norm_sum_le (Finset.range m)
      fun j ↦ ((n.choose j : ℂ) * μ ^ (n - j)) • b_ℂ.repr ((N_op ^ j) z) i
  intro i₀ i
  have htend := (hS_top ▸ Submodule.mem_top : (1 : ℂ) ⊗ₜ[ℝ] b i₀ ∈ S) i
  have hcast : ∀ n : ℕ,
      b_ℂ.repr ((L_ℂ ^ n) ((1 : ℂ) ⊗ₜ[ℝ] b i₀)) i = (b.repr ((L ^ n) (b i₀)) i : ℂ) := fun n ↦ by
    rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul]
    simp [b_ℂ, Algebra.TensorProduct.basis_repr_tmul]
  simp_rw [hcast] at htend
  exact (Complex.continuous_re.tendsto 0).comp htend

private lemma exists_pow_norm_le_of_complex_eigs_lt_one
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L : Module.End ℝ W)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (L.baseChange ℂ) μ → ‖μ‖ < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ w : W, ‖(L ^ N) w‖ ≤ ‖w‖ := by
  let k := Module.finrank ℝ W
  by_cases hk0 : k = 0
  · have _ : Subsingleton W := Module.finrank_zero_iff.mp hk0
    exact ⟨1, zero_lt_one, fun w ↦ by simp [Subsingleton.elim w 0]⟩
  let b := Module.finBasis ℝ W
  let C₁ : ℝ := ‖b.equivFunL.symm.toContinuousLinearMap‖ + 1
  let C₂ : ℝ := ‖b.equivFunL.toContinuousLinearMap‖ + 1
  let M : ℝ := C₁ * (k : ℝ) * C₂ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨N, hN_ge, hN_bound⟩ := ((eventually_ge_atTop 1).and (Filter.eventually_all.mpr fun i₀ ↦
    Filter.eventually_all.mpr fun i ↦ ((by simpa using
      (tendsto_pow_apply_coord_of_eigs_lt_one L heig b i₀ i).abs :
      Tendsto (fun n : ℕ ↦ |b.repr ((L ^ n) (b i₀)) i|) atTop (𝓝 0)).eventually
      (gt_mem_nhds (inv_pos.mpr hM_pos))).mono fun _ hn ↦ hn.le)).exists
  refine ⟨N, hN_ge, fun w ↦ ?_⟩
  have hcoord_w : ∀ i : Fin k, |b.repr w i| ≤ C₂ * ‖w‖ := fun i ↦ by
    have hpi : |b.repr w i| ≤ ‖b.equivFunL w‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (b.equivFunL w) i
    exact hpi.trans ((b.equivFunL.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₂]; linarith) (norm_nonneg w)))
  have hpi_norm : ‖(b.repr ((L ^ N) w) : Fin k → ℝ)‖ ≤ (k : ℝ) * (M⁻¹ * (C₂ * ‖w‖)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hLw : (L ^ N) w = ∑ i₀ : Fin k, b.repr w i₀ • (L ^ N) (b i₀) := by
      conv_lhs => rw [← b.sum_repr w, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
    rw [Real.norm_eq_abs, hLw, map_sum, finsupp_sum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    calc |∑ i₀ : Fin k, b.repr w i₀ * b.repr ((L ^ N) (b i₀)) i|
        ≤ ∑ i₀ : Fin k, |b.repr w i₀| * |b.repr ((L ^ N) (b i₀)) i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ _i₀ : Fin k, C₂ * ‖w‖ * M⁻¹ := Finset.sum_le_sum fun i₀ _ ↦
          mul_le_mul (hcoord_w i₀) (hN_bound i₀ i) (abs_nonneg _) (by positivity)
      _ = (k : ℝ) * (M⁻¹ * (C₂ * ‖w‖)) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [← b.equivFunL_symm_apply_repr ((L ^ N) w)]
  calc ‖b.equivFunL.symm (b.repr ((L ^ N) w))‖
      ≤ ‖b.equivFunL.symm.toContinuousLinearMap‖ * ‖(b.repr ((L ^ N) w) : Fin k → ℝ)‖ :=
        b.equivFunL.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ C₁ * ((k : ℝ) * (M⁻¹ * (C₂ * ‖w‖))) :=
        mul_le_mul (by dsimp [C₁]; linarith) hpi_norm (norm_nonneg _) (by positivity)
    _ = (C₁ * (k : ℝ) * C₂ / M) * ‖w‖ := by ring
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right
        ((div_le_one hM_pos).mpr (by dsimp [M]; linarith)) (norm_nonneg w)
    _ = ‖w‖ := one_mul _

private lemma exists_lyapunov_norm_of_complex_eigs_lt_one
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (L : Module.End ℝ W)
    (heig : ∀ μ : ℂ, Module.End.HasEigenvalue (L.baseChange ℂ) μ → ‖μ‖ < 1) :
    ∃ (N : ℕ) (Φ : W →L[ℝ] PiLp 2 (fun _ : Fin N ↦ W)),
      0 < N ∧ (∀ w : W, ‖w‖ ≤ ‖Φ w‖) ∧ (∀ w : W, ‖Φ (L w)‖ ≤ ‖Φ w‖) := by
  obtain ⟨N, hN_pos, hN_pow⟩ := exists_pow_norm_le_of_complex_eigs_lt_one L heig
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  let ΦL : W →ₗ[ℝ] PiLp 2 (fun _ : Fin (M + 1) ↦ W) :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun j : Fin (M + 1) ↦ (L ^ j.1) w)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
  let Φ := ΦL.toContinuousLinearMap
  refine ⟨M + 1, Φ, hN_pos, fun w ↦ ?_, fun w ↦ ?_⟩
  · simpa [Φ, ΦL] using PiLp.norm_apply_le (Φ w) (0 : Fin (M + 1))
  · have hsq : ‖Φ (L w)‖ ^ 2 ≤ ‖Φ w‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hL_term : ∀ j : Fin (M + 1), ‖Φ (L w) j‖ ^ 2 = ‖(L ^ (j.1 + 1)) w‖ ^ 2 := fun j ↦ by
        change ‖(L ^ j.1) (L w)‖ ^ 2 = ‖(L ^ (j.1 + 1)) w‖ ^ 2; rw [← mul_apply_eq_comp, ← pow_succ]
      have hPhi_term : ∀ j : Fin (M + 1), ‖Φ w j‖ ^ 2 = ‖(L ^ j.1) w‖ ^ 2 := fun _ ↦ rfl
      simp_rw [hL_term, hPhi_term]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero, one_apply_eq_self,
        Fin.val_succ]
      nlinarith [hN_pow w, norm_nonneg ((L ^ (M + 1)) w), norm_nonneg w]
    nlinarith [norm_nonneg (Φ (L w)), norm_nonneg (Φ w)]

end LyapunovNorm

section LocalCenterStableGeneral

private lemma measurableSet_localTrappedSet_of_continuousOn_measurable
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} {U₀ : Set X} (hU₀ : MeasurableSet U₀) (hf : ContinuousOn f U₀) :
    MeasurableSet {x ∈ U₀ | ∀ n : ℕ, f^[n] x ∈ U₀} := by
  let U : ℕ → Set X := Nat.rec U₀ (fun _ s ↦ U₀ ∩ f ⁻¹' s)
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦ by
    induction n with
    | zero => exact hU₀
    | succ n ih =>
      rw [show U (n + 1) = U₀ ∩ f ⁻¹' U n from rfl,
        ← show Subtype.val '' ((U₀.domRestrict f) ⁻¹' U n) = U₀ ∩ f ⁻¹' U n by
          ext x; simp [Set.domRestrict_apply, and_comm]]
      exact (MeasurableEmbedding.subtype_coe hU₀).measurableSet_image.mpr
        ((continuousOn_iff_continuous_domRestrict.mp hf).measurable ih)
  have hU_mem : ∀ n x, x ∈ U n ↔ ∀ k ≤ n, f^[k] x ∈ U₀ := fun n ↦ by
    induction n with
    | zero => intro x; simp [U]
    | succ n ih =>
      intro x; change x ∈ U₀ ∧ f x ∈ U n ↔ ∀ k ≤ n + 1, f^[k] x ∈ U₀; rw [ih (f x)]
      exact ⟨fun ⟨hx, hfx⟩ k hk ↦ by cases k with
        | zero => exact hx
        | succ k => rw [Function.iterate_succ_apply]; exact hfx k (Nat.le_of_succ_le_succ hk),
        fun h ↦ ⟨h 0 (Nat.zero_le _), fun k hk ↦ by
          rw [← Function.iterate_succ_apply]; exact h (k + 1) (Nat.succ_le_succ hk)⟩⟩
  rw [show {x ∈ U₀ | ∀ n : ℕ, f^[n] x ∈ U₀} = ⋂ n : ℕ, U n by
    ext x; simp only [mem_ofPred_eq, mem_iInter, hU_mem]
    exact ⟨fun h _ k _ ↦ h.2 k, fun h ↦ ⟨h 0 0 le_rfl, fun n ↦ h n n le_rfl⟩⟩]
  exact MeasurableSet.iInter hU_meas

private lemma addHaar_eq_zero_of_subsingleton_fibers
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] [Nonempty ι₂]
    (e : E ≃ₗ[ℝ] (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂))
    {S : Set E} (hS : MeasurableSet S)
    (hfib : ∀ z₁ ∈ S, ∀ z₂ ∈ S, (e z₁).1 = (e z₂).1 → z₁ = z₂) :
    μ S = 0 := by
  have _ : Fintype ι₁ := Fintype.ofFinite ι₁
  have _ : Fintype ι₂ := Fintype.ofFinite ι₂
  let ec := e.toContinuousLinearEquiv
  let S' := e '' S
  have hS'_meas : MeasurableSet S' :=
    ec.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  have _ : Nontrivial (EuclideanSpace ℝ ι₂) := by
    obtain ⟨j₀⟩ := ‹Nonempty ι₂›
    exact ⟨0, WithLp.toLp 2 (fun _ : ι₂ ↦ (1 : ℝ)), fun h ↦ by
      simpa using congr_arg (fun u : EuclideanSpace ℝ ι₂ ↦ u j₀) h⟩
  let v₁ : Measure (EuclideanSpace ℝ ι₁) := volume
  let v₂ : Measure (EuclideanSpace ℝ ι₂) := volume
  have hvol_S' : (v₁.prod v₂) S' = 0 := by
    rw [Measure.prod_apply hS'_meas]
    have hslice : ∀ x : EuclideanSpace ℝ ι₁, v₂ (Prod.mk x ⁻¹' S') = 0 := fun x ↦
      Set.Subsingleton.measure_zero (fun y₁ hy₁ y₂ hy₂ ↦ by
        rcases hy₁ with ⟨z₁, hz₁, hez₁⟩; rcases hy₂ with ⟨z₂, hz₂, hez₂⟩
        have hz := hfib z₁ hz₁ z₂ hz₂
          ((congr_arg Prod.fst hez₁).trans (congr_arg Prod.fst hez₂).symm)
        subst hz
        exact (congr_arg Prod.snd hez₁).symm.trans (congr_arg Prod.snd hez₂)) v₂
    simp [hslice]
  have _ : Measure.IsAddHaarMeasure (μ.map e) := Measure.MapLinearEquiv.isAddHaarMeasure μ e
  have hmap_zero : (μ.map ec) S' = 0 := by
    change (μ.map e) S' = 0
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) (v₁.prod v₂), smul_apply, hvol_S', smul_zero]
  have hpre : ec ⁻¹' S' = S := Set.preimage_image_eq S e.injective
  rw [← hpre, ← Measure.map_apply ec.continuous.measurable hS'_meas]
  exact hmap_zero

private lemma hasEigenvalue_of_smul_baseChange
    {W : Type*} [AddCommGroup W] [Module ℝ W] (L : Module.End ℝ W)
    {c : ℝ} (hc : c ≠ 0) {μ : ℂ} (h : Module.End.HasEigenvalue ((c • L).baseChange ℂ) μ) :
    Module.End.HasEigenvalue (L.baseChange ℂ) ((c⁻¹ : ℂ) * μ) := by
  have hmap : (c • L).baseChange ℂ = (c : ℂ) • L.baseChange ℂ := by
    rw [LinearMap.baseChange_smul]
    exact LinearMap.ext fun z ↦ by
      change c • (L.baseChange ℂ z) = (c : ℂ) • (L.baseChange ℂ z)
      rw [← Complex.coe_algebraMap, algebraMap_smul]
  obtain ⟨w, hw_mem, hw_ne⟩ := h.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw_ne⟩
  have hw : ((c : ℂ) • L.baseChange ℂ) w = μ • w := hmap ▸ Module.End.mem_eigenspace_iff.mp hw_mem
  calc (L.baseChange ℂ) w
      = (c : ℂ)⁻¹ • ((c : ℂ) • (L.baseChange ℂ) w) := by
        rw [← mul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc), one_smul]
    _ = ((c⁻¹ : ℂ) * μ) • w := by rw [← LinearMap.smul_apply, hw, smul_smul]

private lemma localTrappedSet_addHaar_eq_zero_of_contDiffWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S_dom : Set E} (hS_conv : Convex ℝ S_dom) (hS_closed : IsClosed S_dom)
    (hS_ud : UniqueDiffOn ℝ S_dom)
    {F : E → E} {y₀ : E} (hy₀ : y₀ ∈ S_dom)
    (hF : ContDiffWithinAt ℝ 1 F S_dom y₀)
    {lam : ℂ} (hlam : 1 < ‖lam‖)
    (heig : Module.End.HasEigenvalue
      ((fderivWithin ℝ F S_dom y₀).toLinearMap.baseChange ℂ) lam) :
    ∃ B₀ : Set E, IsOpen B₀ ∧ y₀ ∈ B₀ ∧
      ∀ (μ : Measure E) [μ.IsAddHaarMeasure],
        μ {y ∈ B₀ ∩ S_dom | ∀ n : ℕ, F^[n] y ∈ B₀ ∩ S_dom} = 0 := by
  classical
  let A : E →L[ℝ] E := fderivWithin ℝ F S_dom y₀
  obtain ⟨Ecs, Eu, hEcs, hEu, Au_inv, lamU, hcompl, hlamU_gt, hEu_ne, hAu_inv_l, _,
    hAcs_eigs, hAu_inv_eigs⟩ := spectral_splitting_of_unstable A.toLinearMap heig hlam
  let γ₁ : ℝ := (1 + lamU) / 2
  let δ : ℝ := (γ₁ - 1) / 8
  let r_cs : ℝ := 1 + δ
  have hγ₁_gt : 1 < γ₁ := by dsimp [γ₁]; linarith
  have hγ₁_lt : γ₁ < lamU := by dsimp [γ₁]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hrcs_pos : 0 < r_cs := by dsimp [r_cs]; linarith
  have hrcs_gt : 1 < r_cs := by dsimp [r_cs]; linarith
  let Acs := A.toLinearMap.restrict hEcs
  let Au := A.toLinearMap.restrict hEu
  let S_op := r_cs⁻¹ • Acs
  have hS_eigs : ∀ μ : ℂ, Module.End.HasEigenvalue (S_op.baseChange ℂ) μ → ‖μ‖ < 1 := by
    intro μ hμ
    have hle := hAcs_eigs _ (by
      simpa [inv_inv] using hasEigenvalue_of_smul_baseChange Acs (inv_ne_zero hrcs_pos.ne') hμ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrcs_pos.le] at hle
    calc ‖μ‖ = r_cs⁻¹ * (r_cs * ‖μ‖) := by field_simp [hrcs_pos.ne']
      _ ≤ r_cs⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hrcs_pos.le)
      _ = r_cs⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hrcs_gt
  let T_op := γ₁ • Au_inv
  have hT_eigs : ∀ ν : ℂ, Module.End.HasEigenvalue (T_op.baseChange ℂ) ν → ‖ν‖ < 1 := by
    intro ν hν
    have hle := hAu_inv_eigs _ (hasEigenvalue_of_smul_baseChange Au_inv (by linarith) hν)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
    have hlt : ‖ν‖ ≤ γ₁ / lamU := calc
      ‖ν‖ = γ₁ * (γ₁⁻¹ * ‖ν‖) := by field_simp [(by linarith : γ₁ ≠ 0)]
      _ ≤ γ₁ * lamU⁻¹ := mul_le_mul_of_nonneg_left hle (by linarith)
      _ = γ₁ / lamU := (div_eq_mul_inv _ _).symm
    exact hlt.trans_lt ((div_lt_one (by linarith)).mpr hγ₁_lt)
  obtain ⟨N_cs, Φ_cs, _, hΦ_cs_lb, hΦ_cs_step⟩ :=
    exists_lyapunov_norm_of_complex_eigs_lt_one S_op hS_eigs
  obtain ⟨N_u, Φ_u, _, hΦ_u_lb, hΦ_u_step⟩ :=
    exists_lyapunov_norm_of_complex_eigs_lt_one T_op hT_eigs
  let π_cs := (Ecs.projectionOnto Eu hcompl).toContinuousLinearMap
  let π_u := (Eu.projectionOnto Ecs hcompl.symm).toContinuousLinearMap
  let Pcs := Φ_cs.comp π_cs
  let Pu := Φ_u.comp π_u
  have hπ_sum : ∀ w : E, (π_cs w : E) + (π_u w : E) = w := fun w ↦ by
    change (Ecs.projectionOnto Eu hcompl w : E) + (Eu.projectionOnto Ecs hcompl.symm w : E) = w
    rw [Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply,
      Submodule.projection_add_projection_eq_self hcompl w]
  have hnorm_le_add : ∀ w : E, ‖w‖ ≤ ‖Pcs w‖ + ‖Pu w‖ := fun w ↦
    calc ‖w‖ = ‖(π_cs w : E) + (π_u w : E)‖ := by rw [hπ_sum w]
      _ ≤ ‖(π_cs w : E)‖ + ‖(π_u w : E)‖ := norm_add_le _ _
      _ ≤ ‖Pcs w‖ + ‖Pu w‖ := add_le_add (hΦ_cs_lb (π_cs w)) (hΦ_u_lb (π_u w))
  have hπ_cs_A : ∀ w : E, π_cs (A w) = Acs (π_cs w) := fun w ↦ by
    conv_lhs => rw [← hπ_sum w]
    rw [map_add, map_add, show π_cs (A (π_cs w : E)) = Acs (π_cs w) from
      Submodule.projectionOnto_apply_left hcompl (Acs (π_cs w)),
      show π_cs (A (π_u w : E)) = 0 from
      Submodule.projectionOnto_apply_of_mem_right hcompl (hEu _ (π_u w).2), add_zero]
  have hπ_u_A : ∀ w : E, π_u (A w) = Au (π_u w) := fun w ↦ by
    conv_lhs => rw [← hπ_sum w]
    rw [map_add, map_add, show π_u (A (π_cs w : E)) = 0 from
      Submodule.projectionOnto_apply_of_mem_right hcompl.symm (hEcs _ (π_cs w).2),
      show π_u (A (π_u w : E)) = Au (π_u w) from
      Submodule.projectionOnto_apply_left hcompl.symm (Au (π_u w)), zero_add]
  have hA_cs : ∀ w : E, ‖Pcs (A w)‖ ≤ (1 + δ) * ‖Pcs w‖ := fun w ↦ by
    have h1 : Pcs (A w) = Φ_cs (r_cs • S_op (π_cs w)) := by
      change Φ_cs (π_cs (A w)) = _; rw [hπ_cs_A]; congr 1
      change Acs (π_cs w) = r_cs • (r_cs⁻¹ • Acs) (π_cs w)
      rw [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hrcs_pos.ne', one_smul]
    rw [h1, map_smul, norm_smul, Real.norm_of_nonneg hrcs_pos.le]
    exact mul_le_mul_of_nonneg_left (hΦ_cs_step (π_cs w)) hrcs_pos.le
  have hA_u : ∀ w : E, γ₁ * ‖Pu w‖ ≤ ‖Pu (A w)‖ := fun w ↦ by
    have h1 : Φ_u (γ₁ • π_u w) = Φ_u (T_op (Au (π_u w))) := by
      congr 1; change γ₁ • π_u w = γ₁ • Au_inv (Au (π_u w))
      have hid := congr_arg (fun f : Module.End ℝ Eu ↦ f (π_u w)) hAu_inv_l
      simp only [LinearMap.comp_apply, one_apply_eq_self] at hid; rw [hid]
    calc γ₁ * ‖Pu w‖ = ‖Φ_u (γ₁ • π_u w)‖ := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith)]; rfl
      _ ≤ ‖Φ_u (Au (π_u w))‖ := h1 ▸ hΦ_u_step (Au (π_u w))
      _ = ‖Pu (A w)‖ := by change ‖Φ_u (Au (π_u w))‖ = ‖Φ_u (π_u (A w))‖; rw [hπ_u_A]
  let C_P : ℝ := max ‖Pcs‖ ‖Pu‖ + 1
  have hC_P_pos : 0 < C_P := by positivity
  have hPcs_op : ∀ w : E, ‖Pcs w‖ ≤ C_P * ‖w‖ := fun w ↦
    (Pcs.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (by linarith)) (norm_nonneg w))
  have hPu_op : ∀ w : E, ‖Pu w‖ ≤ C_P * ‖w‖ := fun w ↦
    (Pu.le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (by linarith)) (norm_nonneg w))
  let ε' : ℝ := δ / C_P
  have hε'_pos : 0 < ε' := div_pos hδ_pos hC_P_pos
  let γ : ℝ := 1 + 6 * δ
  have hγ_gt : 1 < γ := by dsimp [γ]; linarith
  have hγ_eq : γ₁ - 2 * δ = γ := by dsimp [γ, δ]; ring
  obtain ⟨u, hu_open, hy₀u, hF_u⟩ := hF.contDiffOn' le_rfl (by simp)
  have hF_su : ContDiffOn ℝ 1 F (S_dom ∩ u) := by simpa [insert_eq_of_mem hy₀] using hF_u
  have hcont_df : ContinuousWithinAt (fderivWithin ℝ F S_dom) (S_dom ∩ u) y₀ :=
    ((hF_su y₀ ⟨hy₀, hy₀u⟩).continuousWithinAt_fderivWithin
      (hS_ud.inter hu_open) one_ne_zero ⟨hy₀, hy₀u⟩).congr
      (fun _ hy ↦ (fderivWithin_inter (hu_open.mem_nhds hy.2)).symm)
      (fderivWithin_inter (hu_open.mem_nhds hy₀u)).symm
  have hnhds_norm : ∀ᶠ y in 𝓝[S_dom ∩ u] y₀, ‖fderivWithin ℝ F S_dom y - A‖ < ε' :=
    hcont_df.eventually ((isOpen_lt (continuous_norm.comp
      (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by simpa [A] using hε'_pos))
  rw [inter_comm S_dom u,
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hu_open.mem_nhds hy₀u))] at hnhds_norm
  obtain ⟨V, hV_nhds, hV_bound⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds_norm
  obtain ⟨rho, hrho_pos, hrho⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hu_open.mem_nhds hy₀u) hV_nhds)
  let r : ℝ := rho / 2
  have hr_pos : 0 < r := half_pos hrho_pos
  let B₀ : Set E := {y : E | ‖Pcs (y - y₀)‖ < r ∧ ‖Pu (y - y₀)‖ < r}
  have hB₀_open : IsOpen B₀ :=
    (isOpen_lt (continuous_norm.comp (Pcs.continuous.comp (continuous_id.sub continuous_const)))
      continuous_const).inter (isOpen_lt (continuous_norm.comp
        (Pu.continuous.comp (continuous_id.sub continuous_const))) continuous_const)
  have hB₀_sub : B₀ ⊆ Metric.ball y₀ rho := fun y hy ↦ by
    have hr2 : r + r = rho := by dsimp [r]; ring
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hnorm_le_add (y - y₀)).trans_lt (by linarith [hy.1, hy.2])
  have hconv_box : ∀ {N : ℕ} {S : Submodule ℝ E}
      (P : E →L[ℝ] PiLp 2 (fun _ : Fin N ↦ S)), Convex ℝ {y : E | ‖P (y - y₀)‖ < r} := by
    intro N S P x hx y hy a b ha hb hab
    rw [mem_ofPred_eq, show a • x + b • y - y₀ = a • (x - y₀) + b • (y - y₀) from
      (by rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul] :
        a • (x - y₀) + b • (y - y₀) = a • x + b • y - y₀).symm,
      map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simpa using hy
    · by_cases hb0 : b = 0
      · subst hb0; rw [add_zero] at hab; subst hab; simpa using hx
      · have hax := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha0))
        have hby := mul_lt_mul_of_pos_left hy (lt_of_le_of_ne hb (Ne.symm hb0))
        linarith [show a * r + b * r = r by rw [← add_mul, hab, one_mul]]
  let U₀ : Set E := B₀ ∩ S_dom
  have hF_diff_U₀ : ∀ y ∈ U₀, HasFDerivWithinAt F (fderivWithin ℝ F S_dom y) U₀ y :=
    fun y ⟨hyB, hyS⟩ ↦ by
      have hyuV := hrho (hB₀_sub hyB)
      have hhas : HasFDerivWithinAt F (fderivWithin ℝ F S_dom y) (S_dom ∩ u) y := by
        rw [← fderivWithin_inter (hu_open.mem_nhds hyuV.1)]
        exact ((hF_su y ⟨hyS, hyuV.1⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
      exact hhas.mono fun z ⟨hzB, hzS⟩ ↦ ⟨hzS, (hrho (hB₀_sub hzB)).1⟩
  have hG_lip : ∀ y₁ ∈ U₀, ∀ y₂ ∈ U₀,
      ‖(F y₁ - A y₁) - (F y₂ - A y₂)‖ ≤ ε' * (‖Pcs (y₁ - y₂)‖ + ‖Pu (y₁ - y₂)‖) := by
    intro y₁ hy₁ y₂ hy₂
    have hU₀_conv : Convex ℝ U₀ := ((hconv_box Pcs).inter (hconv_box Pu)).inter hS_conv
    have hmv := hU₀_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y hy ↦ (hF_diff_U₀ y hy).sub A.hasFDerivWithinAt)
      (fun y ⟨hyB, hyS⟩ ↦ (hV_bound ⟨(hrho (hB₀_sub hyB)).2, hyS⟩).le) hy₂ hy₁
    exact hmv.trans (mul_le_mul_of_nonneg_left (hnorm_le_add (y₁ - y₂)) hε'_pos.le)
  let d_cs := Module.finrank ℝ Ecs
  let d_u := Module.finrank ℝ Eu
  have _ : Nonempty (Fin d_u) := Fin.pos_iff_nonempty.mp <| by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEu_ne
    have _ : Nontrivial Eu := ⟨⟨⟨v, hv⟩, 0, by simpa [Subtype.ext_iff] using hv0⟩⟩
    exact Module.finrank_pos
  let e_cs := (Module.finBasis ℝ Ecs).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d_cs → ℝ)).symm
  let e_u := (Module.finBasis ℝ Eu).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d_u → ℝ)).symm
  let e₀ : E ≃ₗ[ℝ] (Ecs × Eu) :=
    { toFun := fun w ↦ (π_cs w, π_u w)
      invFun := fun p ↦ (p.1 : E) + (p.2 : E)
      left_inv := hπ_sum
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext
        (by dsimp only; rw [map_add,
              show π_cs (x : E) = x from Submodule.projectionOnto_apply_left hcompl x,
              show π_cs (y : E) = 0 from Submodule.projectionOnto_apply_of_mem_right hcompl y.2,
              add_zero])
        (by dsimp only; rw [map_add,
              show π_u (x : E) = 0 from Submodule.projectionOnto_apply_of_mem_right hcompl.symm x.2,
              show π_u (y : E) = y from Submodule.projectionOnto_apply_left hcompl.symm y,
              zero_add])
      map_add' := fun x y ↦ Prod.ext (map_add _ x y) (map_add _ x y)
      map_smul' := fun c x ↦ Prod.ext (map_smul _ c x) (map_smul _ c x) }
  let e : E ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin d_cs) × EuclideanSpace ℝ (Fin d_u)) :=
    e₀.trans (e_cs.prodCongr e_u)
  refine ⟨B₀, hB₀_open, by simp [B₀, hr_pos], fun μ _ ↦ ?_⟩
  let S_trap := {y ∈ U₀ | ∀ n : ℕ, F^[n] y ∈ U₀}
  have hS_meas := measurableSet_localTrappedSet_of_continuousOn_measurable
    (hB₀_open.measurableSet.inter hS_closed.measurableSet) fun y hy ↦
      (hF_diff_U₀ y hy).continuousWithinAt
  refine addHaar_eq_zero_of_subsingleton_fibers μ e hS_meas fun z₁ hz₁ z₂ hz₂ hproj ↦ ?_
  have hπcs_eq : π_cs z₁ = π_cs z₂ := e_cs.injective hproj
  let dx : ℕ → PiLp 2 (fun _ : Fin N_cs ↦ Ecs) := fun n ↦ Pcs (F^[n] z₁ - F^[n] z₂)
  let dy : ℕ → PiLp 2 (fun _ : Fin N_u ↦ Eu) := fun n ↦ Pu (F^[n] z₁ - F^[n] z₂)
  have hdx0 : dx 0 = 0 := by simp [dx, Pcs, hπcs_eq]
  have hw_step : ∀ n, F^[n + 1] z₁ - F^[n + 1] z₂ = A (F^[n] z₁ - F^[n] z₂) +
      ((F (F^[n] z₁) - A (F^[n] z₁)) - (F (F^[n] z₂) - A (F^[n] z₂))) := fun n ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_sub]; abel
  let dg : ℕ → E := fun n ↦ (F (F^[n] z₁) - A (F^[n] z₁)) - (F (F^[n] z₂) - A (F^[n] z₂))
  have hcone : ∀ n : ℕ, ‖dx n‖ ≤ ‖dy n‖ ∧ γ ^ n * ‖dy 0‖ ≤ ‖dy n‖ := fun n ↦ by
    induction n with
    | zero => simp [hdx0]
    | succ n ih =>
      have hdg : ‖dg n‖ ≤ 2 * ε' * ‖dy n‖ := by
        have h1 := hG_lip (F^[n] z₁) (hz₁.2 n) (F^[n] z₂) (hz₂.2 n)
        nlinarith [ih.1, hε'_pos]
      have heq_mul : C_P * (2 * ε' * ‖dy n‖) = 2 * δ * ‖dy n‖ := by
        dsimp [ε']; field_simp [hC_P_pos.ne']
      have hPcs_dg : ‖Pcs (dg n)‖ ≤ 2 * δ * ‖dy n‖ :=
        ((hPcs_op _).trans (mul_le_mul_of_nonneg_left hdg hC_P_pos.le)).trans_eq heq_mul
      have hPu_dg : ‖Pu (dg n)‖ ≤ 2 * δ * ‖dy n‖ :=
        ((hPu_op _).trans (mul_le_mul_of_nonneg_left hdg hC_P_pos.le)).trans_eq heq_mul
      have hdx_succ : ‖dx (n + 1)‖ ≤ (1 + 3 * δ) * ‖dy n‖ := by
        have h1 : dx (n + 1) = Pcs (A (F^[n] z₁ - F^[n] z₂)) + Pcs (dg n) := by
          dsimp only [dx, dg]; rw [hw_step n, map_add]
        have htri := (h1 ▸ norm_add_le _ _).trans (add_le_add (hA_cs (F^[n] z₁ - F^[n] z₂)) hPcs_dg)
        nlinarith [ih.1, hδ_pos]
      have hdy_succ : γ * ‖dy n‖ ≤ ‖dy (n + 1)‖ := by
        have h1 : Pu (A (F^[n] z₁ - F^[n] z₂)) = dy (n + 1) - Pu (dg n) := by
          dsimp only [dy, dg]; rw [hw_step n, map_add, add_sub_cancel_right]
        have h2 := h1 ▸ norm_sub_le (dy (n + 1)) (Pu (dg n))
        have hmul : γ * ‖dy n‖ = γ₁ * ‖dy n‖ - 2 * δ * ‖dy n‖ := by rw [← hγ_eq]; ring
        linarith [hA_u (F^[n] z₁ - F^[n] z₂), h2, hPu_dg, hmul]
      refine ⟨hdx_succ.trans ((mul_le_mul_of_nonneg_right
        (by dsimp [γ]; linarith) (norm_nonneg _)).trans hdy_succ), ?_⟩
      calc γ ^ (n + 1) * ‖dy 0‖ = γ * (γ ^ n * ‖dy 0‖) := by rw [pow_succ']; ring
        _ ≤ γ * ‖dy n‖ := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ ≤ ‖dy (n + 1)‖ := hdy_succ
  have hdy0_zero : ‖dy 0‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖dy 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt).atTop_mul_const hpos) (2 * r + 1)).exists
    have hdy_bdd : ‖dy n‖ ≤ 2 * r := by
      have heq : Pu (F^[n] z₁ - F^[n] z₂) = Pu (F^[n] z₁ - y₀) - Pu (F^[n] z₂ - y₀) := by
        rw [← map_sub, sub_sub_sub_cancel_right]
      have h3 := (show dy n = _ from heq) ▸ norm_sub_le (Pu (F^[n] z₁ - y₀)) (Pu (F^[n] z₂ - y₀))
      linarith [(hz₁.2 n).1.2, (hz₂.2 n).1.2]
    linarith [(hcone n).2.trans hdy_bdd]
  have hπu_eq : π_u z₁ = π_u z₂ := sub_eq_zero.mp (by
    simpa [map_sub] using norm_eq_zero.mp (le_antisymm
      ((hΦ_u_lb _).trans_eq (by simpa [dy, Pu] using hdy0_zero)) (norm_nonneg _)))
  exact e.injective (Prod.ext hproj (congr_arg e_u hπu_eq))

/-- **General Local Center-Stable Measure-Zero Theorem (Normed Space)**: if `f : E → E` is $C^1$
at a point `p` in a finite-dimensional real normed space `E` and the complexified Fr\'echet
derivative `(fderiv ℝ f p).toLinearMap.baseChange ℂ` admits an eigenvalue `lam : ℂ` with
`1 < ‖lam‖` (without requiring symmetry, invertibility of `fderiv ℝ f p`, or `f p = p`), then `p`
has an open neighborhood `B` whose locally trapped set `{x ∈ B | ∀ n : ℕ, f^[n] x ∈ B}` has
additive Haar measure zero. -/
theorem exists_open_localTrappedSet_measure_eq_zero_of_unstable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} {p : E} (hf : ContDiffAt ℝ 1 f p)
    {lam : ℂ} (hlam : 1 < ‖lam‖)
    (heig : Module.End.HasEigenvalue ((fderiv ℝ f p).toLinearMap.baseChange ℂ) lam) :
    ∃ B : Set E, IsOpen B ∧ p ∈ B ∧ μ {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B} = 0 := by
  have heig' : Module.End.HasEigenvalue
      ((fderivWithin ℝ f univ p).toLinearMap.baseChange ℂ) lam := by
    simpa [fderivWithin_univ] using heig
  obtain ⟨B, hB_open, hpB, hB_null⟩ := localTrappedSet_addHaar_eq_zero_of_contDiffWithinAt
    convex_univ isClosed_univ uniqueDiffOn_univ (mem_univ p) hf.contDiffWithinAt hlam heig'
  exact ⟨B, hB_open, hpB, by simpa using hB_null μ⟩

/-- **Local Center-Stable Null-Set Theorem on $C^1$ Manifolds**: if `g : M → M` is $C^1$ at an
unstable fixed point `p ∈ Dynamics.unstableFixedPoints I g`, then `p` admits an open neighborhood
`B` whose locally trapped set `{x ∈ B | ∀ n : ℕ, g^[n] x ∈ B}` is chartwise null
(`TauCeti.IsNullSet`). Neither invertibility nor symmetry of `mfderiv I I g p` is assumed, and `M`
may have boundary or corners. -/
theorem exists_open_localTrappedSet_isNullSet_of_unstable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {g : M → M} {p : M} (hg : ContMDiffAt I I 1 g p) (hp : p ∈ unstableFixedPoints I g) :
    ∃ B : Set M, IsOpen B ∧ p ∈ B ∧
      TauCeti.IsNullSet I {x ∈ B | ∀ n : ℕ, g^[n] x ∈ B} := by
  obtain ⟨hgp, lam, hlam_eig, hlam_norm⟩ := hp
  let φ := extChartAt I p
  let F : E → E := φ ∘ g ∘ φ.symm
  let y₀ : E := φ p
  have hF_cd : ContDiffWithinAt ℝ 1 F (range I) y₀ := by
    simpa [F, y₀, φ, hgp] using (contMDiffAt_iff.mp hg).2
  have hfd_eq : fderivWithin ℝ F (range I) y₀ =
      (tangentSpaceCastModel I p).toContinuousLinearMap ∘L (mfderiv I I g p) ∘L
        (tangentSpaceCastModel I p).symm.toContinuousLinearMap := by
    have hmf := (hg.mdifferentiableAt one_ne_zero).mfderiv
    have hcast :
        ((tangentSpaceCastModel I (g p)).toContinuousLinearMap ∘L (mfderiv I I g p) ∘L
          (tangentSpaceCastModel I p).symm.toContinuousLinearMap) =
        fderivWithin ℝ (writtenInExtChartAt I I p g) (range I) (extChartAt I p p) := by
      rw [hmf]; ext v; rfl
    have hwritten : writtenInExtChartAt I I p g = F := by
      dsimp [writtenInExtChartAt, F, φ]; rw [hgp]
    have hcast2 :
        ((tangentSpaceCastModel I p).toContinuousLinearMap ∘L (mfderiv I I g p) ∘L
          (tangentSpaceCastModel I p).symm.toContinuousLinearMap) =
        ((tangentSpaceCastModel I (g p)).toContinuousLinearMap ∘L (mfderiv I I g p) ∘L
          (tangentSpaceCastModel I p).symm.toContinuousLinearMap) := by
      ext v; rfl
    rw [hcast2, hcast, hwritten]
  have hF_eig :
      Module.End.HasEigenvalue ((fderivWithin ℝ F (range I) y₀).toLinearMap.baseChange ℂ) lam := by
    rw [hfd_eq]
    obtain ⟨w, hw_mem, hw_ne⟩ := hlam_eig.exists_hasEigenvector
    let M_p : Module.End ℝ (TangentSpace I p) := (mfderiv I I g p).toLinearMap
    let eC := (tangentSpaceCastModel I p).toLinearEquiv.baseChange ℝ ℂ _ _
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, (map_ne_zero_iff eC eC.injective).mpr hw_ne⟩
    have hcomp_lin :
        (((tangentSpaceCastModel I p).toContinuousLinearMap ∘L (mfderiv I I g p) ∘L
          (tangentSpaceCastModel I p).symm.toContinuousLinearMap).toLinearMap.baseChange ℂ).comp
          eC.toLinearMap = eC.toLinearMap.comp (M_p.baseChange ℂ) :=
      LinearMap.restrictScalars_injective ℝ (TensorProduct.ext' fun _ _ ↦ rfl)
    have hcomp := LinearMap.congr_fun hcomp_lin w
    have hw_eig : (M_p.baseChange ℂ) w = lam • w := Module.End.mem_eigenspace_iff.mp hw_mem
    exact hcomp.trans ((congr_arg eC hw_eig).trans (map_smul eC lam w))
  obtain ⟨B₀, hB₀_open, hy₀_B₀, hB₀_null⟩ := localTrappedSet_addHaar_eq_zero_of_contDiffWithinAt
    I.convex_range I.isClosed_range I.uniqueDiffOn (mem_range_self _) hF_cd hlam_norm hF_eig
  let B : Set M := φ.source ∩ φ ⁻¹' B₀
  refine ⟨B, (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    hB₀_open, ⟨mem_extChartAt_source p, hy₀_B₀⟩,
    isNullSet_of_subset_extChartAt_null (fun z hz ↦ hz.1.1) fun μ _ ↦ ?_⟩
  have himg_sub : φ '' {x ∈ B | ∀ n : ℕ, g^[n] x ∈ B} ⊆
      {y ∈ B₀ ∩ range I | ∀ n : ℕ, F^[n] y ∈ B₀ ∩ range I} := by
    rintro y ⟨x, ⟨hxB, hx_all⟩, rfl⟩
    have hiter : ∀ n : ℕ, F^[n] (φ x) = φ (g^[n] x) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        simp only [F, Function.comp_apply, φ.left_inv (hx_all n).1]
    exact ⟨⟨hxB.2, ⟨chartAt H p x, rfl⟩⟩, fun n ↦
      by rw [hiter n]; exact ⟨(hx_all n).2, ⟨chartAt H p (g^[n] x), rfl⟩⟩⟩
  exact measure_mono_null himg_sub (hB₀_null μ)

end LocalCenterStableGeneral

section GlobalAvoidance

private lemma isNullSet_iterate_preimage_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [LindelofSpace M] {g : M → M} (hg : IsLocalDiffeomorph I I 1 g)
    (m : ℕ) {s : Set M} (hs : TauCeti.IsNullSet I s) :
    TauCeti.IsNullSet I (g^[m] ⁻¹' s) := by
  induction m with
  | zero => simpa using hs
  | succ m ih =>
    rw [show g^[m + 1] ⁻¹' s = g ⁻¹' (g^[m] ⁻¹' s) by ext x; simp]
    exact isNullSet_preimage_of_isLocalDiffeomorph hg ih

/-- **Global Unstable Fixed-Point Avoidance Theorem (Shub–Lee)**: if `g : M → M` is a $C^1$
local diffeomorphism on a second-countable finite-dimensional $C^1$ manifold (possibly with
boundary or corners), then the set of initial points whose forward iterates converge to an
unstable fixed point of `g` is chartwise null (`TauCeti.IsNullSet I`). Compactness of
`Dynamics.unstableFixedPoints I g` is not assumed. -/
theorem isNullSet_convergentTo_unstableFixedPoints_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [SecondCountableTopology M] {g : M → M} (hg : IsLocalDiffeomorph I I 1 g) :
    TauCeti.IsNullSet I
      {x : M | ∃ p ∈ unstableFixedPoints I g, Tendsto (fun n ↦ g^[n] x) atTop (𝓝 p)} := by
  choose B hB_open hpB hB_null using fun p : unstableFixedPoints I g ↦
    exists_open_localTrappedSet_isNullSet_of_unstable (hg.contMDiff.contMDiffAt) p.2
  obtain ⟨T, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun p : unstableFixedPoints I g ↦ B p) hB_open
  have hcover : unstableFixedPoints I g ⊆ ⋃ p ∈ T, B p := by
    rw [hT_eq]; intro p hp; exact mem_iUnion.mpr ⟨⟨p, hp⟩, hpB ⟨p, hp⟩⟩
  refine (TauCeti.IsNullSet.biUnion hT_count fun q _ ↦ TauCeti.IsNullSet.iUnion fun m ↦
    isNullSet_iterate_preimage_of_isLocalDiffeomorph hg m (hB_null q)).mono ?_
  intro x ⟨p, hpU, htend⟩
  obtain ⟨q, hqT, hpBq⟩ := mem_iUnion₂.mp (hcover hpU)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (htend.eventually ((hB_open q).mem_nhds hpBq))
  exact mem_biUnion hqT (mem_iUnion.mpr ⟨m, hm m le_rfl, fun n ↦ by
    rw [← Function.iterate_add_apply]; exact hm (n + m) (Nat.le_add_left m n)⟩)

/-- **Riemannian Volume Exclusion for Local Diffeomorphisms**: on a second-countable
finite-dimensional $C^1$ manifold equipped with a continuous Riemannian metric, the set of
initial points converging under a $C^1$ local diffeomorphism `g : M → M` to an unstable fixed
point has Riemannian volume zero. -/
theorem riemannianVolume_convergentTo_unstableFixedPoints_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → M} (hg : IsLocalDiffeomorph I I 1 g) :
    TauCeti.riemannianVolume I M
      {x : M | ∃ p ∈ unstableFixedPoints I g, Tendsto (fun n ↦ g^[n] x) atTop (𝓝 p)} = 0 := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact TauCeti.IsNullSet.riemannianVolume_eq_zero
    (isNullSet_convergentTo_unstableFixedPoints_of_isLocalDiffeomorph hg)

/-- **Determinant-Form Riemannian Volume Exclusion Theorem**: on a boundaryless second-countable
finite-dimensional $C^1$ manifold equipped with a continuous Riemannian metric, if `g : M → M` is
$C^1$ and `LinearMap.det (mfderiv I I g x).toLinearMap ≠ 0` at every `x : M`, then the set of
initial points whose forward iterates converge to an unstable fixed point of `g` has Riemannian
volume zero. -/
theorem riemannianVolume_convergentTo_unstableFixedPoints_of_det_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → M} (hg : ContMDiff I I 1 g)
    (hdet : ∀ x : M, LinearMap.det (mfderiv I I g x).toLinearMap ≠ 0) :
    TauCeti.riemannianVolume I M
      {x : M | ∃ p ∈ unstableFixedPoints I g, Tendsto (fun n ↦ g^[n] x) atTop (𝓝 p)} = 0 :=
  riemannianVolume_convergentTo_unstableFixedPoints_eq_zero
    ((isLocalDiffeomorph_iff_forall_det_ne_zero hg).mp hdet)

end GlobalAvoidance

section ConcreteWitnesses

/-- Concrete non-symmetric witness on `EuclideanSpace ℝ (Fin 2)`: the expanding $\pi/2$-rotation
`(x₀, x₁) ↦ (-2 * x₁, 2 * x₀)` has non-symmetric derivative with no real eigenvalues (its complex
eigenvalues are `±2 * I` of modulus `2 > 1`), yet admits an open neighborhood of `0` whose
locally trapped set has Lebesgue measure zero. -/
theorem exists_open_localTrappedSet_measure_eq_zero_nonsymmetric_unstable :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -2 * y 1 else 2 * y 0)
    ¬ (fderiv ℝ f 0).toLinearMap.IsSymmetric ∧
    (∀ lam : ℝ, ¬ Module.End.HasEigenvalue (fderiv ℝ f 0).toLinearMap lam) ∧
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), IsOpen B ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ B ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x ∈ B | ∀ n : ℕ, f^[n] x ∈ B} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -2 * y 1 else 2 * y 0)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let fCLM := L.toContinuousLinearMap
  change ¬ (fderiv ℝ (fCLM : _ → _) 0).toLinearMap.IsSymmetric ∧
    (∀ lam : ℝ, ¬ Module.End.HasEigenvalue (fderiv ℝ (fCLM : _ → _) 0).toLinearMap lam) ∧
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)), IsOpen B ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ B ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) {x ∈ B | ∀ n : ℕ, fCLM^[n] x ∈ B} = 0
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have hnot_sym : ¬ (fderiv ℝ (fCLM : _ → _) 0).toLinearMap.IsSymmetric := fun hsym ↦ by
    have hL : inner ℝ (L e₀) e₁ = inner ℝ e₀ (L e₁) := by
      change inner ℝ (fCLM e₀) e₁ = inner ℝ e₀ (fCLM e₁); simpa [fCLM.fderiv] using hsym e₀ e₁
    simp only [PiLp.inner_apply, Fin.sum_univ_two, L, e₀, e₁, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.single, ↓reduceIte, h10, RCLike.inner_apply, conj_trivial] at hL
    norm_num at hL
  have hno_real : ∀ lam : ℝ,
      ¬ Module.End.HasEigenvalue (fderiv ℝ (fCLM : _ → _) 0).toLinearMap lam := by
    intro lam heig
    obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
    rw [fCLM.fderiv] at hv_mem
    have hv_eq : L v = lam • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hv_eq
    have h1 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hv_eq
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, PiLp.smul_apply,
      smul_eq_mul] at h0 h1
    simp only [h10, ↓reduceIte] at h1
    have hpos : lam ^ 2 + 4 ≠ 0 := by positivity
    have hv0 : v 0 = 0 := (mul_eq_zero.mp
      (by linear_combination -lam * h0 + 2 * h1 : (lam ^ 2 + 4) * v 0 = 0)).resolve_left hpos
    have hv1 : v 1 = 0 := (mul_eq_zero.mp
      (by linear_combination -2 * h0 - lam * h1 : (lam ^ 2 + 4) * v 1 = 0)).resolve_left hpos
    apply hv_ne; ext i; fin_cases i <;> simp [hv0, hv1]
  have heig_C :
      Module.End.HasEigenvalue ((fderiv ℝ (fCLM : _ → _) 0).toLinearMap.baseChange ℂ)
        (2 * Complex.I) := by
    rw [fCLM.fderiv]
    let w : ℂ ⊗[ℝ] EuclideanSpace ℝ (Fin 2) := (1 : ℂ) ⊗ₜ[ℝ] e₀ - Complex.I ⊗ₜ[ℝ] e₁
    have hw_ne : w ≠ 0 := fun hz ↦ by
      let reMap := (TensorProduct.lid ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap.comp
        (LinearMap.rTensor _ Complex.reLm)
      have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (congr_arg reMap hz)
      simp [w, reMap, Complex.reLm_coe, e₀, e₁, EuclideanSpace.single] at h0
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw_ne⟩
    have hLe₀ : L e₀ = (2 : ℝ) • e₁ := by
      ext i; fin_cases i <;> simp [L, e₀, e₁, EuclideanSpace.single]
    have hLe₁ : L e₁ = (-2 : ℝ) • e₀ := by
      ext i; fin_cases i <;> simp [L, e₀, e₁, EuclideanSpace.single]
    have hsc : ∀ (a : ℂ) (r : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
        a ⊗ₜ[ℝ] (r • v) = (a * (r : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] v) := fun a r v ↦ by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, Complex.coe_algebraMap,
        mul_comm (r : ℂ) a, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hI2 : (2 * Complex.I) • (Complex.I ⊗ₜ[ℝ] e₁) = (-2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] e₁) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
      congr 1; linear_combination 2 * Complex.I_mul_I
    change (L.baseChange ℂ) w = (2 * Complex.I) • w; dsimp only [w]
    rw [map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hLe₀, hLe₁, hsc, hsc,
      smul_sub, hI2]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_neg, one_mul,
      show Complex.I * (-2 : ℂ) = -(2 * Complex.I) by ring, neg_smul, sub_neg_eq_add]; abel
  have hnorm_C : 1 < ‖(2 : ℂ) * Complex.I‖ := by rw [norm_mul, Complex.norm_I, mul_one]; norm_num
  exact ⟨hnot_sym, hno_real, exists_open_localTrappedSet_measure_eq_zero_of_unstable
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) fCLM.contDiff.contDiffAt hnorm_C heig_C⟩

/-- Sharpness witness for non-symmetric maps showing that `1 < ‖μ‖` cannot be relaxed: for the
contracting $\pi/2$-rotation `(x₀, x₁) ↦ (-x₁ / 2, x₀ / 2)` on `EuclideanSpace ℝ (Fin 2)` (whose
complex eigenvalues are `±I / 2` of modulus `1 / 2 ≤ 1`), every open neighborhood `B` of `0` has a
locally trapped set of strictly positive Lebesgue measure. -/
theorem pos_localTrappedSet_measure_rotation_witness
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsOpen B) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x ∈ B | ∀ n : ℕ,
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(y 1 / 2) else y 0 / 2))^[n] x ∈ B} := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(y 1 / 2) else y 0 / 2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB 0 h0
  have hstep_norm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖f y‖ = ‖y‖ / 2 := fun y ↦ by
    have hsq : ‖f y‖ ^ 2 = (‖y‖ / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, div_pow, PiLp.norm_sq_eq_of_L2]
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [f, Fin.sum_univ_two, ↓reduceIte, h10, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (f y), norm_nonneg y]
  have hiter_norm : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
      ‖f^[n] x‖ = (1 / 2 : ℝ) ^ n * ‖x‖ := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hstep_norm, ih, pow_succ']; ring
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hr) (measure_mono fun x hx ↦ ?_)
  refine ⟨hball hx, fun n ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [hiter_norm n x]
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [norm_nonneg x]

end ConcreteWitnesses

end Dynamics
