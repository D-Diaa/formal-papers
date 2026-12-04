module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Conormal.Basic
public import TauCeti.LinearAlgebra.Dual.Annihilator

import Mathlib.Algebra.Exact.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ImmersionDiff
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Complex.Orientation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Orientation
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.LinearAlgebra.Orientation.Exact.Basic
import TauCeti.LinearAlgebra.Orientation.ShortExact
import TauCeti.Topology.VectorBundle.Orientation.PositiveSection
import TauCeti.Topology.VectorBundle.Section

/-!
# Vanishing-Ideal Cotangent Spaces, Conormal Duality, and Orientation Transport

This module establishes the interoperability bridge between four geometric structures on smoothly
embedded submanifolds:

1. **Submanifold vanishing ideals and algebraic conormal duality**:
   For `f : TauCeti.SmoothEmbedding I J ∞ N M`, we define `submanifoldVanishingIdeal f` and
   `conormalCotangentKernel f x`, prove `smoothCotangentEquiv_pullback_dual_simp`, construct the
   canonical equivalence `conormalSubspace_vanishingIdeal_equiv` identifying the strong dual of
   the intrinsic normal space with `LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap
   rfl)`, and relate it to `TauCeti.CotangentBundle.conormalSpace`, `LinearMap.kerDualMapEquiv`,
   codimension formulas, and `TauCeti.smoothCotangentBasis`.

2. **Manifold orientations and 2-out-of-3 exact-sequence transport**:
   Along `0 → TangentSpace I x → TangentSpace J (f x) → f.NormalSpace x hn → 0`, we construct
   pointwise and global 2-out-of-3 orientation transport (`ambientOrientationOfNormalExact`,
   `tangentOrientationOfNormalExact`, `normalOrientationOfExact`,
   `normalBundleOrientationOfManifold`, `tangentOrientationOfAmbientAndNormal`) and establish
   involutive negation (`TauCeti.Manifold.Orientation.mk`, `.lift`, `.neg`) and complete
   2-out-of-3 sign laws in `orientation_neg_involutive_twoOfThree`.

3. **Codimension-1 oriented normal line bundles and concrete witness**:
   `codimOneOriented_trivialNormalLine` constructs a continuous nowhere-vanishing positive normal
   section and a global fiberwise `ℝ`-linear trivialization homeomorphism for codimension-1
   oriented embeddings over a normal paracompact base.
   `unitCircleInPlane_conormalOrientation_witness` instantiates all components on
   `Metric.sphere (0 : ℂ) 1 ↪ ℂ`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open Set Function Filter Topology Bundle Module
open scoped Manifold ContDiff

namespace Geometry.EmbedSliceCotangentInterop

/-! ## Section 1: Vanishing Ideals, Cotangent Pullback, and Conormal Duality -/

section VanishingIdealBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

/-- The ideal of smooth real-valued functions on `M` vanishing identically along `f : N ↪ M`. -/
def submanifoldVanishingIdeal (f : TauCeti.SmoothEmbedding I J ∞ N M) :
    Ideal C^∞⟮J, M; ℝ⟯ :=
  RingHom.ker (ContMDiffMap.compRightAlgHom ℝ ℝ f.toContMDiffMap).toRingHom

/-- Unfolded characterization of `submanifoldVanishingIdeal` as a pullback kernel. -/
theorem submanifoldVanishingIdeal_def (f : TauCeti.SmoothEmbedding I J ∞ N M) :
    submanifoldVanishingIdeal f =
      RingHom.ker (ContMDiffMap.compRightAlgHom ℝ ℝ f.toContMDiffMap).toRingHom := by
  rfl

/-- Membership in `submanifoldVanishingIdeal f` is pointwise vanishing on the image of `f`. -/
@[simp]
theorem mem_submanifoldVanishingIdeal_iff {f : TauCeti.SmoothEmbedding I J ∞ N M}
    {g : C^∞⟮J, M; ℝ⟯} :
    g ∈ submanifoldVanishingIdeal f ↔ ∀ x : N, g (f x) = 0 := by
  change (ContMDiffMap.compRightAlgHom ℝ ℝ f.toContMDiffMap g) = 0 ↔ ∀ x : N, g (f x) = 0
  constructor
  · intro hg x
    simpa [ContMDiffMap.compRightAlgHom_apply, f.coe_toContMDiffMap] using DFunLike.congr_fun hg x
  · intro hg
    ext x
    simpa [ContMDiffMap.compRightAlgHom_apply, f.coe_toContMDiffMap] using hg x

/-- Every function vanishing along `f` belongs to the pointwise vanishing ideal at `f x`. -/
theorem submanifoldVanishingIdeal_le_smoothVanishingIdeal
    (f : TauCeti.SmoothEmbedding I J ∞ N M) (x : N) :
    submanifoldVanishingIdeal f ≤ TauCeti.smoothVanishingIdeal J (f x) := fun _ hg ↦
  TauCeti.mem_smoothVanishingIdeal_iff.mpr ((mem_submanifoldVanishingIdeal_iff.mp hg) x)

/-- The submanifold vanishing ideal is the infimum of the pointwise vanishing ideals along `f`. -/
theorem submanifoldVanishingIdeal_eq_iInf (f : TauCeti.SmoothEmbedding I J ∞ N M) :
    submanifoldVanishingIdeal f = ⨅ x : N, TauCeti.smoothVanishingIdeal J (f x) := by
  ext g
  simp [TauCeti.mem_smoothVanishingIdeal_iff]

/-- The algebraic conormal kernel at `x`: `ker(df_x* : I_{f x}/I_{f x}² → I_x/I_x²)`. -/
@[expose]
def conormalCotangentKernel (f : TauCeti.SmoothEmbedding I J ∞ N M) (x : N) :
    Submodule ℝ (TauCeti.smoothVanishingIdeal J (f x)).Cotangent :=
  LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl)

/-- Unfolded characterization of `conormalCotangentKernel`. -/
theorem conormalCotangentKernel_def (f : TauCeti.SmoothEmbedding I J ∞ N M) (x : N) :
    conormalCotangentKernel f x =
      LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl) :=
  rfl

/-- Membership in `conormalCotangentKernel f x` is vanishing under `smoothCotangentMap`. -/
@[simp]
theorem mem_conormalCotangentKernel_iff {f : TauCeti.SmoothEmbedding I J ∞ N M} {x : N}
    {u : (TauCeti.smoothVanishingIdeal J (f x)).Cotangent} :
    u ∈ conormalCotangentKernel f x ↔
      TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl u = 0 :=
  Iff.rfl

/-- Every smooth function vanishing on `f` yields a class in `conormalCotangentKernel f x`. -/
theorem toCotangent_mem_conormalCotangentKernel_of_mem_submanifoldVanishingIdeal
    (f : TauCeti.SmoothEmbedding I J ∞ N M) (x : N) {g : C^∞⟮J, M; ℝ⟯}
    (hg : g ∈ submanifoldVanishingIdeal f) :
    (TauCeti.smoothVanishingIdeal J (f x)).toCotangent
        ⟨g, submanifoldVanishingIdeal_le_smoothVanishingIdeal f x hg⟩ ∈
      conormalCotangentKernel f x := by
  rw [mem_conormalCotangentKernel_iff]
  have hmap := TauCeti.smoothCotangentMap_toCotangent f.toContMDiffMap (y := x)
    (x := f x) rfl ⟨g, submanifoldVanishingIdeal_le_smoothVanishingIdeal f x hg⟩
  rw [hmap]
  have hzero : (⟨g.comp f.toContMDiffMap,
      TauCeti.comp_mem_smoothVanishingIdeal f.toContMDiffMap rfl
        (submanifoldVanishingIdeal_le_smoothVanishingIdeal f x hg)⟩ :
      TauCeti.smoothVanishingIdeal I x) = 0 := by
    apply Subtype.ext
    ext y
    simpa [f.coe_toContMDiffMap] using mem_submanifoldVanishingIdeal_iff.mp hg y
  rw [hzero, map_zero]

end VanishingIdealBasic

section VanishingIdealConormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

/-- **Naturality simp rule for vanishing-ideal cotangent pullback.** Under `smoothCotangentEquiv`,
pullback along `φ` is precomposition by `mfderiv I J φ x`. -/
@[simp]
theorem smoothCotangentEquiv_pullback_dual_simp
    (φ : C^∞⟮I, N; J, M⟯) {x : N} {y : M} (h : φ x = y)
    (hx : I.IsInteriorPoint x) (hy : J.IsInteriorPoint y)
    (u : (TauCeti.smoothVanishingIdeal J y).Cotangent) :
    TauCeti.smoothCotangentEquiv hx (TauCeti.smoothCotangentMap φ h u) =
      (TauCeti.smoothCotangentEquiv hy u).comp (mfderiv I J φ x) :=
  TauCeti.smoothCotangentEquiv_smoothCotangentMap φ h hy hx u

/-- Linear-map form of `smoothCotangentEquiv_pullback_dual_simp` via `LinearMap.dualMap`. -/
theorem toLinearMap_smoothCotangentEquiv_pullback
    (φ : C^∞⟮I, N; J, M⟯) {x : N} {y : M} (h : φ x = y)
    (hx : I.IsInteriorPoint x) (hy : J.IsInteriorPoint y)
    (u : (TauCeti.smoothVanishingIdeal J y).Cotangent) :
    (TauCeti.smoothCotangentEquiv hx (TauCeti.smoothCotangentMap φ h u)).toLinearMap =
      (mfderiv I J φ x).toLinearMap.dualMap (TauCeti.smoothCotangentEquiv hy u).toLinearMap := by
  ext v
  rw [smoothCotangentEquiv_pullback_dual_simp φ h hx hy u]
  rfl

/-- For a smooth embedding `f`, cotangent pullback is surjective at interior points. -/
theorem smoothCotangentMap_surjective
    (f : TauCeti.SmoothEmbedding I J ∞ N M) (x : N)
    (hx : I.IsInteriorPoint x) (hfx : J.IsInteriorPoint (f x)) :
    Function.Surjective (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl) := by
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp (f.isImmersion.isDiffImmersionAt (by simp) x)
  intro v
  refine ⟨(TauCeti.smoothCotangentEquiv hfx).symm ((TauCeti.smoothCotangentEquiv hx v).comp L), ?_⟩
  apply (TauCeti.smoothCotangentEquiv hx).injective
  rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx,
    LinearEquiv.apply_symm_apply]
  ext w
  change (TauCeti.smoothCotangentEquiv hx v) (L (mfderiv I J (f : N → M) x w)) = _
  rw [hL w]

variable (f : TauCeti.SmoothEmbedding I J ∞ N M) (x : N)
  (hx : I.IsInteriorPoint x) (hfx : J.IsInteriorPoint (f x))

/-- Canonical `ℝ`-linear equivalence between the strong dual of the normal space and
`LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap rfl)`. -/
@[nolint defsWithUnderscore]
def conormalSubspace_vanishingIdeal_equiv :
    StrongDual ℝ (f.NormalSpace x (by simp)) ≃ₗ[ℝ]
      LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl) where
  toFun α :=
    ⟨(TauCeti.smoothCotangentEquiv hfx).symm (α.comp (f.normalClassL x (by simp))), by
      rw [LinearMap.mem_ker]
      apply (TauCeti.smoothCotangentEquiv hx).injective
      rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx,
        LinearEquiv.apply_symm_apply, map_zero]
      ext v
      simp [f.coe_toContMDiffMap, f.normalClassL_apply, f.normalClass_mfderiv]⟩
  map_add' α β := Subtype.ext (by
    change (TauCeti.smoothCotangentEquiv hfx).symm
        ((α + β).comp (f.normalClassL x (by simp))) = _
    rw [ContinuousLinearMap.add_comp, map_add]; rfl)
  map_smul' r α := Subtype.ext (by
    change (TauCeti.smoothCotangentEquiv hfx).symm
        ((r • α).comp (f.normalClassL x (by simp))) = _
    rw [ContinuousLinearMap.smul_comp, map_smul]; rfl)
  invFun u :=
    f.normalLiftL x (by simp) (TauCeti.smoothCotangentEquiv hfx u.1) (by
      intro w hw
      obtain ⟨v, rfl⟩ := (f.mem_tangentRange_iff x (by simp) w).mp hw
      have h0 : TauCeti.smoothCotangentEquiv hx
          (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl u.1) = 0 := by
        rw [LinearMap.mem_ker.mp u.2, map_zero]
      rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx] at h0
      simpa [f.coe_toContMDiffMap] using DFunLike.congr_fun h0 v)
  left_inv α := (f.normalLiftL_unique x (by simp) _ _ α
    (by rw [LinearEquiv.apply_symm_apply])).symm
  right_inv u := Subtype.ext (by
    change (TauCeti.smoothCotangentEquiv hfx).symm
      ((f.normalLiftL x (by simp) (TauCeti.smoothCotangentEquiv hfx u.1) _).comp
        (f.normalClassL x (by simp))) = u.1
    rw [f.normalLiftL_comp_normalClassL, LinearEquiv.symm_apply_apply])

/-- Applying `smoothCotangentEquiv` to the image of a normal covector `α`. -/
@[simp]
theorem smoothCotangentEquiv_conormalSubspace_vanishingIdeal_equiv_apply
    (α : StrongDual ℝ (f.NormalSpace x (by simp))) :
    TauCeti.smoothCotangentEquiv hfx
        (conormalSubspace_vanishingIdeal_equiv f x hx hfx α).1 =
      α.comp (f.normalClassL x (by simp)) := by
  change TauCeti.smoothCotangentEquiv hfx
    ((TauCeti.smoothCotangentEquiv hfx).symm (α.comp (f.normalClassL x (by simp)))) = _
  exact LinearEquiv.apply_symm_apply _ _

/-- Evaluating the inverse conormal functional on a normal class recovers the cotangent functional
on any ambient representative. -/
@[simp]
theorem conormalSubspace_vanishingIdeal_equiv_symm_normalClass
    (u : LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl))
    (v : TangentSpace J (f x)) :
    (conormalSubspace_vanishingIdeal_equiv f x hx hfx).symm u
        (f.normalClass x (by simp) v) =
      TauCeti.smoothCotangentEquiv hfx u.1 v :=
  f.normalLiftL_normalClass x (by simp) (TauCeti.smoothCotangentEquiv hfx u.1) _ v

/-- For `g ∈ submanifoldVanishingIdeal f`, the normal covector induced by `toCotangent g` evaluates
on a normal class as `mvfderiv J g (f x)`. -/
theorem conormalSubspace_vanishingIdeal_equiv_symm_toCotangent
    {g : C^∞⟮J, M; ℝ⟯} (hg : g ∈ submanifoldVanishingIdeal f) (v : TangentSpace J (f x)) :
    (conormalSubspace_vanishingIdeal_equiv f x hx hfx).symm
        ⟨(TauCeti.smoothVanishingIdeal J (f x)).toCotangent
          ⟨g, submanifoldVanishingIdeal_le_smoothVanishingIdeal f x hg⟩,
          toCotangent_mem_conormalCotangentKernel_of_mem_submanifoldVanishingIdeal f x hg⟩
        (f.normalClass x (by simp) v) =
      mvfderiv J g (f x) v := by
  rw [conormalSubspace_vanishingIdeal_equiv_symm_normalClass,
    TauCeti.smoothCotangentEquiv_toCotangent]

/-- Canonical `ℝ`-linear equivalence between `conormalCotangentKernel f x` and the geometric
conormal space `TauCeti.CotangentBundle.conormalSpace I J f x`. -/
def conormalCotangentKernelEquivConormalSpace :
    conormalCotangentKernel f x ≃ₗ[ℝ]
      TauCeti.CotangentBundle.conormalSpace I J (f : N → M) x where
  toFun u :=
    ⟨TauCeti.smoothCotangentEquiv hfx u.1, by
      rw [TauCeti.CotangentBundle.mem_conormalSpace_iff]
      have h0 : TauCeti.smoothCotangentEquiv hx
          (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl u.1) = 0 := by
        rw [mem_conormalCotangentKernel_iff.mp u.2, map_zero]
      rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx] at h0
      simpa [f.coe_toContMDiffMap] using h0⟩
  map_add' u v := Subtype.ext (map_add (TauCeti.smoothCotangentEquiv hfx) u.1 v.1)
  map_smul' r u := Subtype.ext (map_smul (TauCeti.smoothCotangentEquiv hfx) r u.1)
  invFun p :=
    ⟨(TauCeti.smoothCotangentEquiv hfx).symm p.1, by
      rw [mem_conormalCotangentKernel_iff]
      apply (TauCeti.smoothCotangentEquiv hx).injective
      rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx,
        LinearEquiv.apply_symm_apply, map_zero]
      simpa [f.coe_toContMDiffMap] using
        TauCeti.CotangentBundle.mem_conormalSpace_iff.mp p.2⟩
  left_inv u := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv p := Subtype.ext (LinearEquiv.apply_symm_apply _ _)

@[simp]
theorem conormalCotangentKernelEquivConormalSpace_apply (u : conormalCotangentKernel f x) :
    (conormalCotangentKernelEquivConormalSpace f x hx hfx u :
      TangentSpace J (f x) →L[ℝ] ℝ) = TauCeti.smoothCotangentEquiv hfx u.1 := by
  rfl

/-- Canonical `ℝ`-linear equivalence from `StrongDual ℝ (f.NormalSpace x (by simp))` to
`TauCeti.CotangentBundle.conormalSpace I J f x`. -/
def normalStrongDualEquivConormalSpace :
    StrongDual ℝ (f.NormalSpace x (by simp)) ≃ₗ[ℝ]
      TauCeti.CotangentBundle.conormalSpace I J (f : N → M) x :=
  (conormalSubspace_vanishingIdeal_equiv f x hx hfx).trans
    (conormalCotangentKernelEquivConormalSpace f x hx hfx)

@[simp]
theorem normalStrongDualEquivConormalSpace_apply
    (α : StrongDual ℝ (f.NormalSpace x (by simp))) :
    (normalStrongDualEquivConormalSpace f x hx hfx α : TangentSpace J (f x) →L[ℝ] ℝ) =
      α.comp (f.normalClassL x (by simp)) := by
  change TauCeti.smoothCotangentEquiv hfx
      (conormalSubspace_vanishingIdeal_equiv f x hx hfx α).1 = _
  exact smoothCotangentEquiv_conormalSubspace_vanishingIdeal_equiv_apply f x hx hfx α

/-- Compatibility triangle connecting algebraic and geometric conormal equivalences. -/
theorem conormalCotangentKernelEquivConormalSpace_comp_equiv
    (α : StrongDual ℝ (f.NormalSpace x (by simp))) :
    conormalCotangentKernelEquivConormalSpace f x hx hfx
        (conormalSubspace_vanishingIdeal_equiv f x hx hfx α) =
      normalStrongDualEquivConormalSpace f x hx hfx α := by
  rfl

/-- Compatibility of `conormalSubspace_vanishingIdeal_equiv.symm` with `LinearMap.kerDualMapEquiv`.
-/
theorem conormalSubspace_vanishingIdeal_equiv_symm_toLinearMap_eq_kerDualMapEquiv
    (u : LinearMap.ker (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl)) :
    ((conormalSubspace_vanishingIdeal_equiv f x hx hfx).symm u).toLinearMap =
      (mfderiv I J (f : N → M) x).toLinearMap.kerDualMapEquiv
        ⟨(TauCeti.smoothCotangentEquiv hfx u.1).toLinearMap, by
          rw [LinearMap.mem_ker]
          ext v
          have h0 : TauCeti.smoothCotangentEquiv hx
              (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl u.1) = 0 := by
            rw [LinearMap.mem_ker.mp u.2, map_zero]
          rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx] at h0
          simpa [f.coe_toContMDiffMap, LinearMap.dualMap_apply] using
            DFunLike.congr_fun h0 v⟩ := by
  ext q
  obtain ⟨v, rfl⟩ := f.normalClass_surjective x (by simp) q
  rw [ContinuousLinearMap.coe_coe, conormalSubspace_vanishingIdeal_equiv_symm_normalClass,
    f.normalClass_def]
  exact ((mfderiv I J (f : N → M) x).toLinearMap.kerDualMapEquiv_apply_mk
    ⟨(TauCeti.smoothCotangentEquiv hfx u.1).toLinearMap, _⟩ v).symm

/-- The algebraic conormal kernel has the same dimension as the intrinsic normal space. -/
theorem finrank_conormalCotangentKernel (hx : I.IsInteriorPoint x)
    (hfx : J.IsInteriorPoint (f x)) :
    Module.finrank ℝ (conormalCotangentKernel f x) =
      Module.finrank ℝ (f.NormalSpace x (by simp)) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 := (conormalSubspace_vanishingIdeal_equiv f x hx hfx).finrank_eq
  have h2 : Module.finrank ℝ (StrongDual ℝ (f.NormalSpace x hn)) =
      Module.finrank ℝ (Module.Dual ℝ (f.NormalSpace x hn)) :=
    (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ (f.NormalSpace x hn) ≃ₗ[ℝ]
        StrongDual ℝ (f.NormalSpace x hn)).symm.finrank_eq
  exact h1.symm.trans (h2.trans Subspace.dual_finrank_eq)

/-- Codimension formula: `finrank (conormalCotangentKernel f x) + finrank E = finrank F`. -/
theorem finrank_conormalCotangentKernel_add_finrank (hx : I.IsInteriorPoint x)
    (hfx : J.IsInteriorPoint (f x)) :
    Module.finrank ℝ (conormalCotangentKernel f x) + Module.finrank ℝ E =
      Module.finrank ℝ F := by
  rw [finrank_conormalCotangentKernel f x hx hfx]
  simpa using f.finrank_normalSpace_add_finrank x (by simp)

/-- Characterization of when a coordinate cotangent basis vector lies in the conormal kernel. -/
theorem smoothCotangentBasis_mem_conormalCotangentKernel_iff (hx : I.IsInteriorPoint x)
    {ι : Type*} (b : Module.Basis ι ℝ F) (i : ι) :
    TauCeti.smoothCotangentBasis hfx b i ∈ conormalCotangentKernel f x ↔
      ∀ v : TangentSpace I x, b.coord i (mfderiv I J (f : N → M) x v) = 0 := by
  rw [mem_conormalCotangentKernel_iff]
  constructor
  · intro h v
    have h0 : TauCeti.smoothCotangentEquiv hx
        (TauCeti.smoothCotangentMap f.toContMDiffMap (x := f x) (y := x) rfl
          (TauCeti.smoothCotangentBasis hfx b i)) = 0 := by
      rw [h, map_zero]
    rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx,
      TauCeti.smoothCotangentEquiv_smoothCotangentBasis] at h0
    exact DFunLike.congr_fun h0 v
  · intro hv
    apply (TauCeti.smoothCotangentEquiv hx).injective
    rw [smoothCotangentEquiv_pullback_dual_simp f.toContMDiffMap rfl hx hfx,
      TauCeti.smoothCotangentEquiv_smoothCotangentBasis, map_zero]
    ext v
    exact hv v

end VanishingIdealConormal

/-! ## Section 2: Manifold Orientations (`mk`/`lift`/`neg`) and 2-out-of-3 Transport -/

section ManifoldOrientationNeg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι]

/-- `Orientation.neg` acts on represented orientations by negating the representative lift. -/
@[simp]
theorem manifoldOrientation_neg_mk (l : TauCeti.Manifold.OrientationLift I M ι) :
    TauCeti.Manifold.Orientation.neg (TauCeti.Manifold.Orientation.mk l) =
      TauCeti.Manifold.Orientation.mk (-l) :=
  TauCeti.Manifold.Orientation.neg_mk l

/-- Explicit lift presentation of `TauCeti.Manifold.Orientation.neg` via `Orientation.lift` and
`Orientation.mk`. -/
theorem manifoldOrientation_neg_eq_lift (o : TauCeti.Manifold.Orientation I M ι) :
    TauCeti.Manifold.Orientation.neg o =
      TauCeti.Manifold.Orientation.lift
        (fun l ↦ TauCeti.Manifold.Orientation.mk (-l))
        (fun l ↦ (TauCeti.Manifold.Orientation.mk_eq_mk_iff _ _).mpr (.inr l.flip_neg.symm)) o := by
  induction o using TauCeti.Manifold.Orientation.inductionOn with
  | h l => rw [manifoldOrientation_neg_mk, TauCeti.Manifold.Orientation.lift_mk]

/-- Evaluating a flip-invariant lifted function on a negated represented orientation. -/
theorem manifoldOrientation_lift_neg_mk {α : Sort*}
    (g : TauCeti.Manifold.OrientationLift I M ι → α)
    (hflip : ∀ l, g l.flip = g l) (l : TauCeti.Manifold.OrientationLift I M ι) :
    TauCeti.Manifold.Orientation.lift g hflip
        (TauCeti.Manifold.Orientation.neg (TauCeti.Manifold.Orientation.mk l)) =
      g (-l) := by
  rw [manifoldOrientation_neg_mk, TauCeti.Manifold.Orientation.lift_mk]

/-- `TauCeti.Manifold.Orientation.neg` is involutive on all manifold orientations. -/
theorem manifoldOrientation_neg_involutive (o : TauCeti.Manifold.Orientation I M ι) :
    TauCeti.Manifold.Orientation.neg (TauCeti.Manifold.Orientation.neg o) = o :=
  neg_neg o

/-- Pointwise tangent orientation of `TauCeti.Manifold.Orientation.neg o`. -/
theorem manifoldOrientation_orientationAt_neg_eq [IsManifold I 1 M]
    (o : TauCeti.Manifold.Orientation I M ι) (x : M) :
    (TauCeti.Manifold.Orientation.neg o).orientationAt x = -o.orientationAt x :=
  TauCeti.Manifold.Orientation.orientationAt_neg o x

/-- Two manifold orientations are opposites iff they induce opposite orientations at every point. -/
theorem manifoldOrientation_eq_neg_iff_orientationAt [IsManifold I 1 M]
    (o o' : TauCeti.Manifold.Orientation I M ι) :
    o' = TauCeti.Manifold.Orientation.neg o ↔
      ∀ x : M, o'.orientationAt x = -o.orientationAt x := by
  constructor
  · intro h x; rw [h, manifoldOrientation_orientationAt_neg_eq]
  · intro h; apply TauCeti.Manifold.Orientation.ext; intro x
    rw [manifoldOrientation_orientationAt_neg_eq]; exact h x

end ManifoldOrientationNeg

section PointwiseTwoOfThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  {n : ℕ∞ω} {m k : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem mfderiv_toLinearMap_injective (f : TauCeti.SmoothEmbedding I J n N M)
    (x : N) (hn : n ≠ 0) :
    Function.Injective (mfderiv I J (f : N → M) x).toLinearMap :=
  (isDiffImmersionAt_iff.mp (f.isImmersion.isDiffImmersionAt hn x)).injective

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem mfderiv_exact_normalClass (f : TauCeti.SmoothEmbedding I J n N M)
    (x : N) (hn : n ≠ 0) :
    Function.Exact (mfderiv I J (f : N → M) x).toLinearMap (f.normalClass x hn) :=
  LinearMap.exact_iff.mpr (f.normalClass_ker x hn)

omit [FiniteDimensional ℝ E] in
private theorem finrank_tangentSpace_eq_of_eq (x : N) (hm : Module.finrank ℝ E = m) :
    Module.finrank ℝ (TangentSpace I x) = m :=
  hm

omit [FiniteDimensional ℝ E] in
private theorem finrank_normalSpace_eq_of_add (f : TauCeti.SmoothEmbedding I J n N M)
    (x : N) (hn : n ≠ 0) (hm : Module.finrank ℝ E = m) (hk : Module.finrank ℝ F = m + k) :
    Module.finrank ℝ (f.NormalSpace x hn) = k := by
  have h := f.finrank_normalSpace_add_finrank x hn
  have hE : Module.finrank ℝ (TangentSpace I x) = m := hm
  have hF : Module.finrank ℝ (TangentSpace J (f x)) = m + k := hk
  omega

variable (f : TauCeti.SmoothEmbedding I J n N M) (x : N) (hn : n ≠ 0)
  (hm : Module.finrank ℝ E = m) (hk : Module.finrank ℝ F = m + k)

/-- Pointwise ambient tangent orientation induced by tangent and normal orientations. -/
def ambientOrientationOfNormalExact
    (oN : _root_.Orientation ℝ (TangentSpace I x) (Fin m))
    (oν : _root_.Orientation ℝ (f.NormalSpace x hn) (Fin k)) :
    _root_.Orientation ℝ (TangentSpace J (f x)) (Fin (m + k)) :=
  _root_.Orientation.shortExact
    (mfderiv_toLinearMap_injective f x hn) (mfderiv_exact_normalClass f x hn)
    (f.normalClass_surjective x hn) oN oν
    (finrank_tangentSpace_eq_of_eq (I := I) x hm) (finrank_normalSpace_eq_of_add f x hn hm hk)

/-- Pointwise submanifold tangent orientation induced by ambient and normal orientations. -/
def tangentOrientationOfNormalExact
    (oM : _root_.Orientation ℝ (TangentSpace J (f x)) (Fin (m + k)))
    (oν : _root_.Orientation ℝ (f.NormalSpace x hn) (Fin k)) :
    _root_.Orientation ℝ (TangentSpace I x) (Fin m) :=
  _root_.Orientation.shortExactLeft
    (mfderiv_toLinearMap_injective f x hn) (mfderiv_exact_normalClass f x hn)
    (f.normalClass_surjective x hn)
    (finrank_tangentSpace_eq_of_eq (I := I) x hm) (finrank_normalSpace_eq_of_add f x hn hm hk) oM oν

/-- Pointwise normal orientation induced by submanifold and ambient tangent orientations. -/
def normalOrientationOfExact
    (oN : _root_.Orientation ℝ (TangentSpace I x) (Fin m))
    (oM : _root_.Orientation ℝ (TangentSpace J (f x)) (Fin (m + k))) :
    _root_.Orientation ℝ (f.NormalSpace x hn) (Fin k) :=
  _root_.Orientation.cokerOfExact
    (mfderiv_toLinearMap_injective f x hn) (mfderiv_exact_normalClass f x hn)
    (f.normalClass_surjective x hn) oN oM
    (finrank_tangentSpace_eq_of_eq (I := I) x hm) (finrank_normalSpace_eq_of_add f x hn hm hk)

variable (oN : _root_.Orientation ℝ (TangentSpace I x) (Fin m))
  (oM : _root_.Orientation ℝ (TangentSpace J (f x)) (Fin (m + k)))
  (oν : _root_.Orientation ℝ (f.NormalSpace x hn) (Fin k))

@[simp]
theorem ambientOrientationOfNormalExact_tangent :
    ambientOrientationOfNormalExact f x hn hm hk
        (tangentOrientationOfNormalExact f x hn hm hk oM oν) oν = oM :=
  _root_.Orientation.shortExact_shortExactLeft _ _ _ _ _ oM oν

@[simp]
theorem tangentOrientationOfNormalExact_ambient :
    tangentOrientationOfNormalExact f x hn hm hk
        (ambientOrientationOfNormalExact f x hn hm hk oN oν) oν = oN :=
  _root_.Orientation.shortExactLeft_shortExact _ _ _ _ _ oN oν

@[simp]
theorem ambientOrientationOfNormalExact_normal :
    ambientOrientationOfNormalExact f x hn hm hk oN
        (normalOrientationOfExact f x hn hm hk oN oM) = oM := by
  unfold ambientOrientationOfNormalExact normalOrientationOfExact
  rw [_root_.Orientation.shortExact_eq_ofExact]
  exact _root_.Orientation.ofExact_cokerOfExact _ _ _ oN oM _ _

@[simp]
theorem normalOrientationOfExact_ambient :
    normalOrientationOfExact f x hn hm hk oN
        (ambientOrientationOfNormalExact f x hn hm hk oN oν) = oν := by
  unfold ambientOrientationOfNormalExact normalOrientationOfExact
  rw [_root_.Orientation.shortExact_eq_ofExact]
  exact _root_.Orientation.cokerOfExact_ofExact _ _ _ oN oν _ _

/-- Pointwise 2-out-of-3 equivalence between `tangentOrientationOfNormalExact` and
`ambientOrientationOfNormalExact`. -/
theorem tangentOrientationOfNormalExact_eq_iff :
    tangentOrientationOfNormalExact f x hn hm hk oM oν = oN ↔
      ambientOrientationOfNormalExact f x hn hm hk oN oν = oM :=
  _root_.Orientation.shortExactLeft_eq_iff _ _ _ _ _ oM oν oN

/-- Pointwise 2-out-of-3 equivalence between `normalOrientationOfExact` and
`ambientOrientationOfNormalExact`. -/
theorem normalOrientationOfExact_eq_iff :
    normalOrientationOfExact f x hn hm hk oN oM = oν ↔
      ambientOrientationOfNormalExact f x hn hm hk oN oν = oM := by
  unfold ambientOrientationOfNormalExact normalOrientationOfExact
  rw [_root_.Orientation.shortExact_eq_ofExact]
  exact _root_.Orientation.cokerOfExact_eq_iff _ _ _ oN oM oν _ _

@[simp]
theorem ambientOrientationOfNormalExact_neg_left :
    ambientOrientationOfNormalExact f x hn hm hk (-oN) oν =
      -ambientOrientationOfNormalExact f x hn hm hk oN oν :=
  _root_.Orientation.shortExact_neg_left _ _ _ _ _ oN oν

@[simp]
theorem ambientOrientationOfNormalExact_neg_right :
    ambientOrientationOfNormalExact f x hn hm hk oN (-oν) =
      -ambientOrientationOfNormalExact f x hn hm hk oN oν :=
  _root_.Orientation.shortExact_neg_right _ _ _ _ _ oN oν

@[simp]
theorem tangentOrientationOfNormalExact_neg_left :
    tangentOrientationOfNormalExact f x hn hm hk (-oM) oν =
      -tangentOrientationOfNormalExact f x hn hm hk oM oν :=
  _root_.Orientation.shortExactLeft_neg_left _ _ _ _ _ oM oν

@[simp]
theorem tangentOrientationOfNormalExact_neg_right :
    tangentOrientationOfNormalExact f x hn hm hk oM (-oν) =
      -tangentOrientationOfNormalExact f x hn hm hk oM oν :=
  _root_.Orientation.shortExactLeft_neg_right _ _ _ _ _ oM oν

@[simp]
theorem normalOrientationOfExact_neg_left :
    normalOrientationOfExact f x hn hm hk (-oN) oM =
      -normalOrientationOfExact f x hn hm hk oN oM :=
  _root_.Orientation.cokerOfExact_neg_left _ _ _ oN oM _ _

@[simp]
theorem normalOrientationOfExact_neg_right :
    normalOrientationOfExact f x hn hm hk oN (-oM) =
      -normalOrientationOfExact f x hn hm hk oN oM :=
  _root_.Orientation.cokerOfExact_neg_right _ _ _ oN oM _ _

end PointwiseTwoOfThree

section GlobalTwoOfThree

private theorem orientation_sign_pair_iff {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {a b : ℕ} (ha : Module.finrank ℝ V = a) (hb : Module.finrank ℝ W = b)
    (eV : _root_.Orientation ℝ V (Fin a)) (eW : _root_.Orientation ℝ W (Fin b))
    (ωV : _root_.Orientation ℝ V (Fin a)) (ωW : _root_.Orientation ℝ W (Fin b))
    (op : _root_.Orientation ℝ V (Fin a) → _root_.Orientation ℝ W (Fin b))
    (hop_neg : ∀ u, op (-u) = -op u) (hop_e : op eV = eW) :
    op ωV = ωW ↔ ((ωV = eV ∧ ωW = eW) ∨ (ωV = -eV ∧ ωW = -eW)) := by
  have hcardV : Fintype.card (Fin a) = Module.finrank ℝ V := by simp [ha]
  have hcardW : Fintype.card (Fin b) = Module.finrank ℝ W := by simp [hb]
  have hneV : eV ≠ -eV := Module.Ray.ne_neg_self eV
  have hneW : eW ≠ -eW := Module.Ray.ne_neg_self eW
  rcases _root_.Orientation.eq_or_eq_neg_of_card_eq_finrank ωV eV hcardV with hV | hV <;>
  rcases _root_.Orientation.eq_or_eq_neg_of_card_eq_finrank ωW eW hcardW with hW | hW <;>
  rw [hV, hW]
  · simp [hop_e]
  · simp [hop_e, hneV, hneW, hneW.symm]
  · simp [hop_neg, hop_e, hneV.symm, hneW, hneW.symm]
  · simp [hop_neg, hop_e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n : ℕ∞ω} {m k : ℕ}

/-- Local constancy of the subspace-first model orientation induced by the preferred tangent and
normal trivializations near any point `x₀ : N`. -/
private theorem eventually_mapOrientation_ambient_frame_eq
    (f : TauCeti.SmoothEmbedding I J n N M) (hn : n ≠ 0)
    (hm : Module.finrank ℝ E = m) (hk : Module.finrank ℝ F = m + k)
    (hP : Module.finrank ℝ P = k) (x₀ : N) :
    let hdim : Module.finrank ℝ P = Module.finrank ℝ F - Module.finrank ℝ E := by omega
    let eN := trivializationAt E (TangentSpace I) x₀
    let eM := trivializationAt F (TangentSpace J) (f x₀)
    let eν := f.normalSpaceTrivialization (P := P) hn hdim x₀
    let bE : Module.Basis (Fin m) ℝ E := Module.finBasisOfFinrankEq ℝ E hm
    let bP : Module.Basis (Fin k) ℝ P := Module.finBasisOfFinrankEq ℝ P hP
    ∀ᶠ x in 𝓝 x₀, ∀ (hxN : x ∈ eN.baseSet) (hxM : f x ∈ eM.baseSet) (hxν : x ∈ eν.baseSet),
      eM.mapOrientation (Fin (m + k)) hxM
        (ambientOrientationOfNormalExact f x hn hm hk
          ((eN.mapOrientation (Fin m) hxN).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hxν).symm bP.orientation)) =
      eM.mapOrientation (Fin (m + k))
        (by rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source G (f x₀))
        (ambientOrientationOfNormalExact f x₀ hn hm hk
          ((eN.mapOrientation (Fin m)
            (by rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x₀)).symm
              bE.orientation)
          ((eν.mapOrientation (Fin k) (f.mem_normalSpaceTrivialization_baseSet hn hdim x₀)).symm
            bP.orientation)) := by
  intro hdim eN eM eν bE bP
  obtain ⟨B, _, hBsymm⟩ := f.exists_normalSpaceTrivialization_symm_apply (P := P) hn hdim x₀
  have hmkBasis : ∀ (x : N) (hxN : x ∈ eN.baseSet) (hxM : f x ∈ eM.baseSet)
      (hxν : x ∈ eν.baseSet),
      ∃ Fb : Module.Basis (Fin (m + k)) ℝ F,
        (∀ i : Fin m, Fb (Fin.castAdd k i) =
          inTangentCoordinates I J _root_.id (f : N → M) (mfderiv I J (f : N → M)) x₀ x (bE i)) ∧
        (∀ j : Fin k, Fb (Fin.natAdd m j) = B (bP j)) ∧
        Fb.orientation =
          eM.mapOrientation (Fin (m + k)) hxM
            (ambientOrientationOfNormalExact f x hn hm hk
              ((eN.mapOrientation (Fin m) hxN).symm bE.orientation)
              ((eν.mapOrientation (Fin k) hxν).symm bP.orientation)) := by
    intro x hxN hxM hxν
    let a : Module.Basis (Fin m) ℝ (TangentSpace I x) := bE.map (eN.linearEquivAt ℝ x hxN).symm
    let c : Module.Basis (Fin k) ℝ (f.NormalSpace x hn) := bP.map (eν.linearEquivAt ℝ x hxν).symm
    let t : Fin k → TangentSpace J (f x) :=
      fun j ↦ (eM.linearEquivAt ℝ (f x) hxM).symm (B (bP j))
    have ht : ∀ j : Fin k, f.normalClass x hn (t j) = c j := fun j ↦ (hBsymm x hxν (bP j)).symm
    let Bx : Module.Basis (Fin (m + k)) ℝ (TangentSpace J (f x)) :=
      (Module.Basis.ofExactLift (mfderiv_toLinearMap_injective f x hn)
        (mfderiv_exact_normalClass f x hn) a c t ht).reindex finSumFinEquiv
    have hBx1 : ∀ i : Fin m, Bx (Fin.castAdd k i) = mfderiv I J (f : N → M) x (a i) := fun i ↦ by
      simp [Bx]
    have hBx2 : ∀ j : Fin k, f.normalClass x hn (Bx (Fin.natAdd m j)) = c j := fun j ↦ by
      simp [Bx, ht]
    have hBxOrient : ambientOrientationOfNormalExact f x hn hm hk a.orientation c.orientation =
        Bx.orientation :=
      _root_.Orientation.shortExact_basis_orientation _ _ _ _ _ a c Bx hBx1 hBx2
    have haOrient : a.orientation = (eN.mapOrientation (Fin m) hxN).symm bE.orientation := by
      apply (eN.mapOrientation (Fin m) hxN).injective
      rw [Equiv.apply_symm_apply, Bundle.Trivialization.mapOrientation_apply,
        ← Module.Basis.orientation_map]
      congr 1; ext i; exact (eN.linearEquivAt ℝ x hxN).apply_symm_apply (bE i)
    have hcOrient : c.orientation = (eν.mapOrientation (Fin k) hxν).symm bP.orientation := by
      apply (eν.mapOrientation (Fin k) hxν).injective
      rw [Equiv.apply_symm_apply, Bundle.Trivialization.mapOrientation_apply,
        ← Module.Basis.orientation_map]
      congr 1; ext j; exact (eν.linearEquivAt ℝ x hxν).apply_symm_apply (bP j)
    let Fb : Module.Basis (Fin (m + k)) ℝ F := Bx.map (eM.linearEquivAt ℝ (f x) hxM)
    refine ⟨Fb, ?_, ?_, ?_⟩
    · intro i
      simp only [Fb, Module.Basis.map_apply, hBx1]
      have hxN' : x ∈ (chartAt H x₀).source := by
        rwa [← TangentBundle.trivializationAt_baseSet (I := I)]
      have hxM' : f x ∈ (chartAt G (f x₀)).source := by
        rwa [← TangentBundle.trivializationAt_baseSet (I := J)]
      rw [inTangentCoordinates_eq _ _ _ hxN' hxM']
      have hM_clm := VectorBundleCore.trivializationAt_continuousLinearMapAt
        (tangentBundleCore J M) hxM
      have hN_symm := VectorBundleCore.trivializationAt_symmL (tangentBundleCore I N) hxN
      have ha_eq : a i = eN.symmL ℝ x (bE i) := by
        rw [eN.symmL_apply hxN]
        exact eN.linearEquivAt_symm_apply (R := ℝ) x hxN (bE i)
      have hM_eq : ∀ w : TangentSpace J (f x),
          eM.linearEquivAt ℝ (f x) hxM w = eM.continuousLinearMapAt ℝ (f x) w := by
        intro w
        rw [eM.linearEquivAt_apply, eM.continuousLinearMapAt_apply ℝ, eM.coe_linearMapAt_of_mem hxM]
      rw [ha_eq, hM_eq]
      have hM_val := DFunLike.congr_fun hM_clm (mfderiv I J (f : N → M) x (eN.symmL ℝ x (bE i)))
      have hN_val := DFunLike.congr_fun hN_symm (bE i)
      exact hM_val.trans (congrArg _ (congrArg (mfderiv I J (f : N → M) x) hN_val))
    · intro j
      have hBxj : Bx (Fin.natAdd m j) = t j := by simp [Bx]
      simp only [Fb, Module.Basis.map_apply, hBxj, t, LinearEquiv.apply_symm_apply]
    · rw [← haOrient, ← hcOrient, hBxOrient, Bundle.Trivialization.mapOrientation_apply,
        ← Module.Basis.orientation_map]
  have hx₀N : x₀ ∈ eN.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x₀
  have hx₀M : f x₀ ∈ eM.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source G (f x₀)
  have hx₀ν : x₀ ∈ eν.baseSet := f.mem_normalSpaceTrivialization_baseSet hn hdim x₀
  obtain ⟨F₀, hF₀1, hF₀2, hF₀orient⟩ := hmkBasis x₀ hx₀N hx₀M hx₀ν
  let v : N → Fin (m + k) → F := fun x r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i =>
        inTangentCoordinates I J _root_.id (f : N → M) (mfderiv I J (f : N → M)) x₀ x (bE i)
    | Sum.inr j => B (bP j)
  have hv_cont : ContinuousAt v x₀ := by
    rw [continuousAt_pi]
    intro r
    have hA : ContinuousAt
        (fun x ↦ inTangentCoordinates I J _root_.id (f : N → M) (mfderiv I J (f : N → M)) x₀ x)
        x₀ :=
      (f.contMDiff.contMDiffAt.mfderiv_const
        (m := 0) (by simpa using ENat.one_le_iff_ne_zero_withTop.mpr hn) (x₀ := x₀)).continuousAt
    cases hr : finSumFinEquiv.symm r with
    | inl i =>
      exact ((ContinuousLinearMap.apply ℝ F (bE i)).continuous.continuousAt.comp hA).congr
        (Filter.Eventually.of_forall fun y ↦ by simp [v, hr])
    | inr j =>
      exact (continuousAt_const (y := B (bP j))).congr
        (Filter.Eventually.of_forall fun y ↦ by simp [v, hr])
  have hv_x₀ : v x₀ = F₀ := by
    funext r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    cases s with | inl i => simp [v, hF₀1] | inr j => simp [v, hF₀2]
  have hdet_cont : ContinuousAt (fun x ↦ F₀.det (v x)) x₀ :=
    (F₀.det.toMultilinearMap.continuous_of_finiteDimensional).continuousAt.comp hv_cont
  have hdet_pos : 0 < F₀.det (v x₀) := by rw [hv_x₀, F₀.det_self]; exact zero_lt_one
  have hdet_ev : ∀ᶠ x in 𝓝 x₀, 0 < F₀.det (v x) :=
    hdet_cont.eventually (isOpen_Ioi.mem_nhds hdet_pos)
  filter_upwards [hdet_ev] with x hpos hxN hxM hxν
  obtain ⟨Fb, hFb1, hFb2, hFborient⟩ := hmkBasis x hxN hxM hxν
  have hvx : v x = Fb := by
    funext r; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective r
    cases s with | inl i => simp [v, hFb1] | inr j => simp [v, hFb2]
  rw [← hFborient, ← hF₀orient]
  rw [hvx] at hpos
  exact ((F₀.orientation_eq_iff_det_pos Fb).mpr hpos).symm

variable (f : TauCeti.SmoothEmbedding I J n N M) (hn : n ≠ 0)
  (hm : Module.finrank ℝ E = m) (hk : Module.finrank ℝ F = m + k)
  (hP : Module.finrank ℝ P = k)

/-- Global orientation of the intrinsic normal bundle induced by orientations of `N` and `M`. -/
def normalBundleOrientationOfManifold
    (oN : TauCeti.Manifold.Orientation I N (Fin m))
    (oM : TauCeti.Manifold.Orientation J M (Fin (m + k))) :
    let := f.normalSpaceFiberBundle (P := P) hn (by omega)
    let := f.normalSpaceVectorBundle (P := P) hn (by omega)
    TauCeti.VectorBundleOrientation P (fun x ↦ f.NormalSpace x hn) (Fin k) := by
  let hdim : Module.finrank ℝ P = Module.finrank ℝ F - Module.finrank ℝ E := by omega
  let := f.normalSpaceFiberBundle (P := P) hn hdim
  let := f.normalSpaceVectorBundle (P := P) hn hdim
  refine TauCeti.VectorBundleOrientation.ofEventually (by simp [hP])
    (fun x ↦ normalOrientationOfExact f x hn hm hk (oN.orientationAt x) (oM.orientationAt (f x)))
    (fun x ↦ trivializationAt P (fun y ↦ f.NormalSpace y hn) x)
    (fun x ↦ FiberBundle.mem_baseSet_trivializationAt' x) ?_
  intro x₀
  let eN := trivializationAt E (TangentSpace I) x₀
  let eM := trivializationAt F (TangentSpace J) (f x₀)
  let eν := trivializationAt P (fun y ↦ f.NormalSpace y hn) x₀
  have heν_eq : eν = f.normalSpaceTrivialization (P := P) hn hdim x₀ :=
    f.normalSpaceFiberBundle_trivializationAt hn hdim x₀
  let bE : Module.Basis (Fin m) ℝ E := Module.finBasisOfFinrankEq ℝ E hm
  let bP : Module.Basis (Fin k) ℝ P := Module.finBasisOfFinrankEq ℝ P hP
  have hx₀N : x₀ ∈ eN.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x₀
  have hx₀M : f x₀ ∈ eM.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source G (f x₀)
  have hx₀ν : x₀ ∈ eν.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨_, hUsub', -⟩ := f.exists_normalSpaceTrivialization_symm_apply (P := P) hn hdim x₀
  have hUsub : eν.baseSet ⊆ (chartAt H x₀).source ∩ f ⁻¹' (chartAt G (f x₀)).source := by
    simpa only [heν_eq] using hUsub'
  have hevN : ∀ᶠ x in 𝓝 x₀, ∀ hx : x ∈ eN.baseSet,
      eN.mapOrientation (Fin m) hx (oN.orientationAt x) =
        eN.mapOrientation (Fin m) hx₀N (oN.orientationAt x₀) := by
    simpa only [TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply] using
      oN.toVectorBundleOrientation.eventually_mapOrientation_eq (by simp [hm]) eN hx₀N
  have hevM : ∀ᶠ x in 𝓝 x₀, ∀ hx : f x ∈ eM.baseSet,
      eM.mapOrientation (Fin (m + k)) hx (oM.orientationAt (f x)) =
        eM.mapOrientation (Fin (m + k)) hx₀M (oM.orientationAt (f x₀)) := by
    simpa only [TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply] using
      (f.contMDiff.continuous.continuousAt).eventually
        (oM.toVectorBundleOrientation.eventually_mapOrientation_eq (by simp [hk]) eM hx₀M)
  have hevF : ∀ᶠ x in 𝓝 x₀,
    ∀ (hxN : x ∈ eN.baseSet) (hxM : f x ∈ eM.baseSet) (hxν : x ∈ eν.baseSet),
      eM.mapOrientation (Fin (m + k)) hxM
        (ambientOrientationOfNormalExact f x hn hm hk
          ((eN.mapOrientation (Fin m) hxN).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hxν).symm bP.orientation)) =
      eM.mapOrientation (Fin (m + k)) hx₀M
        (ambientOrientationOfNormalExact f x₀ hn hm hk
          ((eN.mapOrientation (Fin m) hx₀N).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hx₀ν).symm bP.orientation)) := by
    simpa only [← heν_eq] using eventually_mapOrientation_ambient_frame_eq (P := P) f hn hm hk hP x₀
  filter_upwards [eν.open_baseSet.mem_nhds hx₀ν, hevN, hevM, hevF] with x hxν hN hM hF _
  have hxN : x ∈ eN.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact (hUsub hxν).1
  have hxM : f x ∈ eM.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact (hUsub hxν).2
  let ωN0 := eN.mapOrientation (Fin m) hx₀N (oN.orientationAt x₀)
  let ωM0 := eM.mapOrientation (Fin (m + k)) hx₀M (oM.orientationAt (f x₀))
  let ωF0 := eM.mapOrientation (Fin (m + k)) hx₀M
    (ambientOrientationOfNormalExact f x₀ hn hm hk
      ((eN.mapOrientation (Fin m) hx₀N).symm bE.orientation)
      ((eν.mapOrientation (Fin k) hx₀ν).symm bP.orientation))
  have hrel (y : N) (hyN : y ∈ eN.baseSet) (hyM : f y ∈ eM.baseSet) (hyν : y ∈ eν.baseSet)
      (hNy : eN.mapOrientation (Fin m) hyN (oN.orientationAt y) = ωN0)
      (hMy : eM.mapOrientation (Fin (m + k)) hyM (oM.orientationAt (f y)) = ωM0)
      (hFy : eM.mapOrientation (Fin (m + k)) hyM
        (ambientOrientationOfNormalExact f y hn hm hk
          ((eN.mapOrientation (Fin m) hyN).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hyν).symm bP.orientation)) = ωF0) :
      eν.mapOrientation (Fin k) hyν
          (normalOrientationOfExact f y hn hm hk (oN.orientationAt y) (oM.orientationAt (f y))) =
        bP.orientation ↔
          ((ωN0 = bE.orientation ∧ ωM0 = ωF0) ∨ (ωN0 = -bE.orientation ∧ ωM0 = -ωF0)) := by
    rw [← Equiv.eq_symm_apply, normalOrientationOfExact_eq_iff,
      (Equiv.eq_symm_apply _).mpr hNy, (Equiv.eq_symm_apply _).mpr hMy, Equiv.eq_symm_apply]
    refine orientation_sign_pair_iff hm hk bE.orientation ωF0 ωN0 ωM0
      (fun u ↦ eM.mapOrientation (Fin (m + k)) hyM
        (ambientOrientationOfNormalExact f y hn hm hk ((eN.mapOrientation (Fin m) hyN).symm u)
          ((eν.mapOrientation (Fin k) hyν).symm bP.orientation))) ?_ hFy
    intro u
    have hsymm : (eN.mapOrientation (Fin m) hyN).symm (-u) =
        -(eN.mapOrientation (Fin m) hyN).symm u :=
      (eN.mapOrientation (Fin m) hyN).injective (by
        rw [Equiv.apply_symm_apply, Bundle.Trivialization.mapOrientation_neg,
          Equiv.apply_symm_apply])
    rw [hsymm, ambientOrientationOfNormalExact_neg_left, Bundle.Trivialization.mapOrientation_neg]
  exact (bP.eq_iff_eq_orientation_iff _ _).mpr
    ((hrel x hxN hxM hxν (hN hxN) (hM hxM) (hF hxN hxM hxν)).trans
      (hrel x₀ hx₀N hx₀M hx₀ν rfl rfl rfl).symm)

@[simp]
theorem normalBundleOrientationOfManifold_apply
    (oN : TauCeti.Manifold.Orientation I N (Fin m))
    (oM : TauCeti.Manifold.Orientation J M (Fin (m + k))) (x : N) :
    let := f.normalSpaceFiberBundle (P := P) hn (by omega)
    let := f.normalSpaceVectorBundle (P := P) hn (by omega)
    normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM x =
      normalOrientationOfExact f x hn hm hk (oN.orientationAt x) (oM.orientationAt (f x)) := by
  let := f.normalSpaceFiberBundle (P := P) hn (by omega)
  let := f.normalSpaceVectorBundle (P := P) hn (by omega)
  rw [normalBundleOrientationOfManifold, TauCeti.VectorBundleOrientation.coe_ofEventually]

@[simp]
theorem normalBundleOrientationOfManifold_neg_left
    (oN : TauCeti.Manifold.Orientation I N (Fin m))
    (oM : TauCeti.Manifold.Orientation J M (Fin (m + k))) :
    let := f.normalSpaceFiberBundle (P := P) hn (by omega)
    let := f.normalSpaceVectorBundle (P := P) hn (by omega)
    normalBundleOrientationOfManifold (P := P) f hn hm hk hP (-oN) oM =
      -normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM := by
  let := f.normalSpaceFiberBundle (P := P) hn (by omega)
  let := f.normalSpaceVectorBundle (P := P) hn (by omega)
  apply TauCeti.VectorBundleOrientation.ext
  intro x; simp [TauCeti.Manifold.Orientation.orientationAt_neg]

@[simp]
theorem normalBundleOrientationOfManifold_neg_right
    (oN : TauCeti.Manifold.Orientation I N (Fin m))
    (oM : TauCeti.Manifold.Orientation J M (Fin (m + k))) :
    let := f.normalSpaceFiberBundle (P := P) hn (by omega)
    let := f.normalSpaceVectorBundle (P := P) hn (by omega)
    normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN (-oM) =
      -normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM := by
  let := f.normalSpaceFiberBundle (P := P) hn (by omega)
  let := f.normalSpaceVectorBundle (P := P) hn (by omega)
  apply TauCeti.VectorBundleOrientation.ext
  intro x; simp [TauCeti.Manifold.Orientation.orientationAt_neg]

/-- Global orientation of `N` induced by orientations of `M` and the intrinsic normal bundle. -/
def tangentOrientationOfAmbientAndNormal
    (oM : TauCeti.Manifold.Orientation J M (Fin (m + k)))
    (oν : let := f.normalSpaceFiberBundle (P := P) hn (by omega)
      let := f.normalSpaceVectorBundle (P := P) hn (by omega)
      TauCeti.VectorBundleOrientation P (fun x ↦ f.NormalSpace x hn) (Fin k)) :
    TauCeti.Manifold.Orientation I N (Fin m) := by
  let hdim : Module.finrank ℝ P = Module.finrank ℝ F - Module.finrank ℝ E := by omega
  let := f.normalSpaceFiberBundle (P := P) hn hdim
  let := f.normalSpaceVectorBundle (P := P) hn hdim
  let bE : Module.Basis (Fin m) ℝ E := Module.finBasisOfFinrankEq ℝ E hm
  let bP : Module.Basis (Fin k) ℝ P := Module.finBasisOfFinrankEq ℝ P hP
  refine TauCeti.Manifold.Orientation.ofVectorBundleOrientation bE.orientation (by simp [hm])
    (TauCeti.VectorBundleOrientation.ofEventually (by simp [hm])
      (fun x ↦ tangentOrientationOfNormalExact f x hn hm hk (oM.orientationAt (f x)) (oν x))
      (fun x ↦ trivializationAt E (TangentSpace I) x)
      (fun x ↦ by rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x) ?_)
  intro x₀
  let eN := trivializationAt E (TangentSpace I) x₀
  let eM := trivializationAt F (TangentSpace J) (f x₀)
  let eν := trivializationAt P (fun y ↦ f.NormalSpace y hn) x₀
  have heν_eq : eν = f.normalSpaceTrivialization (P := P) hn hdim x₀ :=
    f.normalSpaceFiberBundle_trivializationAt hn hdim x₀
  have hx₀N : x₀ ∈ eN.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x₀
  have hx₀M : f x₀ ∈ eM.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source G (f x₀)
  have hx₀ν : x₀ ∈ eν.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨_, hUsub', -⟩ := f.exists_normalSpaceTrivialization_symm_apply (P := P) hn hdim x₀
  have hUsub : eν.baseSet ⊆ (chartAt H x₀).source ∩ f ⁻¹' (chartAt G (f x₀)).source := by
    simpa only [heν_eq] using hUsub'
  have hevM : ∀ᶠ x in 𝓝 x₀, ∀ hx : f x ∈ eM.baseSet,
      eM.mapOrientation (Fin (m + k)) hx (oM.orientationAt (f x)) =
        eM.mapOrientation (Fin (m + k)) hx₀M (oM.orientationAt (f x₀)) := by
    simpa only [TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply] using
      (f.contMDiff.continuous.continuousAt).eventually
        (oM.toVectorBundleOrientation.eventually_mapOrientation_eq (by simp [hk]) eM hx₀M)
  have hevν := oν.eventually_mapOrientation_eq (by simp [hP]) eν hx₀ν
  have hevF : ∀ᶠ x in 𝓝 x₀,
    ∀ (hxN : x ∈ eN.baseSet) (hxM : f x ∈ eM.baseSet) (hxν : x ∈ eν.baseSet),
      eM.mapOrientation (Fin (m + k)) hxM
        (ambientOrientationOfNormalExact f x hn hm hk
          ((eN.mapOrientation (Fin m) hxN).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hxν).symm bP.orientation)) =
      eM.mapOrientation (Fin (m + k)) hx₀M
        (ambientOrientationOfNormalExact f x₀ hn hm hk
          ((eN.mapOrientation (Fin m) hx₀N).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hx₀ν).symm bP.orientation)) := by
    simpa only [← heν_eq] using eventually_mapOrientation_ambient_frame_eq (P := P) f hn hm hk hP x₀
  filter_upwards [eν.open_baseSet.mem_nhds hx₀ν, hevM, hevν, hevF] with x hxν hM hν hF hxN
  have hxM : f x ∈ eM.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact (hUsub hxν).2
  let ων0 := eν.mapOrientation (Fin k) hx₀ν (oν x₀)
  let ωM0 := eM.mapOrientation (Fin (m + k)) hx₀M (oM.orientationAt (f x₀))
  let ωF0 := eM.mapOrientation (Fin (m + k)) hx₀M
    (ambientOrientationOfNormalExact f x₀ hn hm hk
      ((eN.mapOrientation (Fin m) hx₀N).symm bE.orientation)
      ((eν.mapOrientation (Fin k) hx₀ν).symm bP.orientation))
  have hrel (y : N) (hyN : y ∈ eN.baseSet) (hyM : f y ∈ eM.baseSet) (hyν : y ∈ eν.baseSet)
      (hνy : eν.mapOrientation (Fin k) hyν (oν y) = ων0)
      (hMy : eM.mapOrientation (Fin (m + k)) hyM (oM.orientationAt (f y)) = ωM0)
      (hFy : eM.mapOrientation (Fin (m + k)) hyM
        (ambientOrientationOfNormalExact f y hn hm hk
          ((eN.mapOrientation (Fin m) hyN).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hyν).symm bP.orientation)) = ωF0) :
      eN.mapOrientation (Fin m) hyN
          (tangentOrientationOfNormalExact f y hn hm hk (oM.orientationAt (f y)) (oν y)) =
        bE.orientation ↔
          ((ων0 = bP.orientation ∧ ωM0 = ωF0) ∨ (ων0 = -bP.orientation ∧ ωM0 = -ωF0)) := by
    rw [← Equiv.eq_symm_apply, tangentOrientationOfNormalExact_eq_iff,
      (Equiv.eq_symm_apply _).mpr hνy, (Equiv.eq_symm_apply _).mpr hMy, Equiv.eq_symm_apply]
    refine orientation_sign_pair_iff hP hk bP.orientation ωF0 ων0 ωM0
      (fun u ↦ eM.mapOrientation (Fin (m + k)) hyM
        (ambientOrientationOfNormalExact f y hn hm hk
          ((eN.mapOrientation (Fin m) hyN).symm bE.orientation)
          ((eν.mapOrientation (Fin k) hyν).symm u))) ?_ hFy
    intro u
    have hsymm : (eν.mapOrientation (Fin k) hyν).symm (-u) =
        -(eν.mapOrientation (Fin k) hyν).symm u :=
      (eν.mapOrientation (Fin k) hyν).injective (by
        rw [Equiv.apply_symm_apply, Bundle.Trivialization.mapOrientation_neg,
          Equiv.apply_symm_apply])
    rw [hsymm, ambientOrientationOfNormalExact_neg_right, Bundle.Trivialization.mapOrientation_neg]
  exact (bE.eq_iff_eq_orientation_iff _ _).mpr
    ((hrel x hxN hxM hxν (hν hxν) (hM hxM) (hF hxN hxM hxν)).trans
      (hrel x₀ hx₀N hx₀M hx₀ν rfl rfl rfl).symm)

variable (oN : TauCeti.Manifold.Orientation I N (Fin m))
  (oM : TauCeti.Manifold.Orientation J M (Fin (m + k)))
  (oν : let hdim : Module.finrank ℝ P = Module.finrank ℝ F - Module.finrank ℝ E := by omega
    let := f.normalSpaceFiberBundle (P := P) hn hdim
    let := f.normalSpaceVectorBundle (P := P) hn hdim
    TauCeti.VectorBundleOrientation P (fun x ↦ f.NormalSpace x hn) (Fin k))

@[simp]
theorem orientationAt_tangentOrientationOfAmbientAndNormal (x : N) :
    (tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM oν).orientationAt x =
      tangentOrientationOfNormalExact f x hn hm hk (oM.orientationAt (f x)) (oν x) := by
  simp [tangentOrientationOfAmbientAndNormal]

@[simp]
theorem tangentOrientationOfAmbientAndNormal_neg_left :
    tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP (-oM) oν =
      -tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM oν := by
  apply TauCeti.Manifold.Orientation.ext; intro x
  simp [TauCeti.Manifold.Orientation.orientationAt_neg]

@[simp]
theorem tangentOrientationOfAmbientAndNormal_neg_right :
    tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM (-oν) =
      -tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM oν := by
  let := f.normalSpaceFiberBundle (P := P) hn (by omega)
  let := f.normalSpaceVectorBundle (P := P) hn (by omega)
  apply TauCeti.Manifold.Orientation.ext; intro x
  simp [TauCeti.Manifold.Orientation.orientationAt_neg]

@[simp]
theorem tangentOrientationOfAmbientAndNormal_normalBundleOrientationOfManifold :
    tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM
        (normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM) = oN := by
  apply TauCeti.Manifold.Orientation.ext; intro x
  rw [orientationAt_tangentOrientationOfAmbientAndNormal,
    normalBundleOrientationOfManifold_apply, tangentOrientationOfNormalExact_eq_iff,
    ambientOrientationOfNormalExact_normal]

@[simp]
theorem normalBundleOrientationOfManifold_tangentOrientationOfAmbientAndNormal :
    let := f.normalSpaceFiberBundle (P := P) hn (by omega)
    let := f.normalSpaceVectorBundle (P := P) hn (by omega)
    normalBundleOrientationOfManifold (P := P) f hn hm hk hP
        (tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM oν) oM = oν := by
  let := f.normalSpaceFiberBundle (P := P) hn (by omega)
  let := f.normalSpaceVectorBundle (P := P) hn (by omega)
  apply TauCeti.VectorBundleOrientation.ext; intro x
  rw [normalBundleOrientationOfManifold_apply,
    orientationAt_tangentOrientationOfAmbientAndNormal, normalOrientationOfExact_eq_iff,
    ambientOrientationOfNormalExact_tangent]

/-- **Involutive negation and complete 2-out-of-3 laws for manifold and normal-bundle
orientations.** Establishes `- -o = o` on `TauCeti.Manifold.Orientation` (via `Orientation.neg`)
and `TauCeti.VectorBundleOrientation`, simultaneous sign-reversal invariance, and the global
2-out-of-3 compatibility equivalence between `oN`, `oM`, and `oν`. -/
theorem orientation_neg_involutive_twoOfThree :
    let := f.normalSpaceFiberBundle (P := P) hn (by omega)
    let := f.normalSpaceVectorBundle (P := P) hn (by omega)
    (TauCeti.Manifold.Orientation.neg (TauCeti.Manifold.Orientation.neg oN) = oN ∧
      TauCeti.Manifold.Orientation.neg (TauCeti.Manifold.Orientation.neg oM) = oM ∧
      - -oν = oν) ∧
    (normalBundleOrientationOfManifold (P := P) f hn hm hk hP (-oN) (-oM) =
      normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM ∧
      tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP (-oM) (-oν) =
        tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM oν) ∧
    ((normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM = oν ↔
        tangentOrientationOfAmbientAndNormal (P := P) f hn hm hk hP oM oν = oN) ∧
      (normalBundleOrientationOfManifold (P := P) f hn hm hk hP oN oM = oν ↔
        ∀ x : N, ambientOrientationOfNormalExact f x hn hm hk (oN.orientationAt x) (oν x) =
          oM.orientationAt (f x))) := by
  let := f.normalSpaceFiberBundle (P := P) hn (by omega)
  let := f.normalSpaceVectorBundle (P := P) hn (by omega)
  refine ⟨⟨neg_neg oN, neg_neg oM, neg_neg oν⟩, ?_, ?_⟩
  · constructor
    · rw [normalBundleOrientationOfManifold_neg_left,
        normalBundleOrientationOfManifold_neg_right, neg_neg]
    · rw [tangentOrientationOfAmbientAndNormal_neg_left,
        tangentOrientationOfAmbientAndNormal_neg_right, neg_neg]
  · constructor
    · constructor
      · rintro rfl
        exact tangentOrientationOfAmbientAndNormal_normalBundleOrientationOfManifold
          (P := P) f hn hm hk hP oN oM
      · rintro rfl
        exact normalBundleOrientationOfManifold_tangentOrientationOfAmbientAndNormal
          (P := P) f hn hm hk hP oM oν
    · constructor
      · intro h x
        have hx := congrArg (fun θ ↦ θ x) h
        rw [normalBundleOrientationOfManifold_apply, normalOrientationOfExact_eq_iff] at hx
        exact hx
      · intro h
        apply TauCeti.VectorBundleOrientation.ext; intro x
        rw [normalBundleOrientationOfManifold_apply, normalOrientationOfExact_eq_iff]
        exact h x

end GlobalTwoOfThree

/-! ## Section 3: Codimension-1 Oriented Trivial Normal Line Bundle and Witness -/

section CodimOneTrivialLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]
  {n : ℕ∞ω} {m : ℕ}

/-- **Triviality of the oriented codimension-1 normal line bundle.**
For a codimension-1 smooth embedding `f : N ↪ M` between oriented manifolds with `N` normal and
paracompact, the intrinsic normal line bundle admits a continuous nowhere-vanishing positive
section `ν` and a global fiberwise `ℝ`-linear trivialization homeomorphism `Φ` carrying `⟨x, ν x⟩`
to `(x, 1)` and inverting via `(x, t) ↦ ⟨x, t • ν x⟩`. -/
theorem codimOneOriented_trivialNormalLine [NormalSpace N] [ParacompactSpace N]
    (f : TauCeti.SmoothEmbedding I J n N M) (hn : n ≠ 0)
    (hm : Module.finrank ℝ E = m) (hcodim : Module.finrank ℝ F = m + 1)
    (oN : TauCeti.Manifold.Orientation I N (Fin m))
    (oM : TauCeti.Manifold.Orientation J M (Fin (m + 1))) :
    let := f.normalSpaceFiberBundle (P := ℝ) hn (by rw [Module.finrank_self]; omega)
    ∃ (ν : ∀ x : N, f.NormalSpace x hn)
      (Φ : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn) ≃ₜ N × ℝ),
      Continuous (fun x ↦ Bundle.TotalSpace.mk' ℝ x (ν x)) ∧
      (∀ x : N, ν x ≠ 0) ∧
      (∀ x : N, ∃ β : Module.Basis (Fin 1) ℝ (f.NormalSpace x hn),
        β 0 = ν x ∧
        β.orientation = normalOrientationOfExact f x hn hm hcodim
          (oN.orientationAt x) (oM.orientationAt (f x))) ∧
      (∀ p : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn), (Φ p).1 = p.1) ∧
      (∀ x : N, Φ ⟨x, ν x⟩ = (x, 1)) ∧
      (∀ (x : N) (t : ℝ), Φ.symm (x, t) = ⟨x, t • ν x⟩) ∧
      (∀ (x : N) (a b : f.NormalSpace x hn),
        (Φ ⟨x, a + b⟩).2 = (Φ ⟨x, a⟩).2 + (Φ ⟨x, b⟩).2) ∧
      (∀ (x : N) (r : ℝ) (a : f.NormalSpace x hn),
        (Φ ⟨x, r • a⟩).2 = r * (Φ ⟨x, a⟩).2) := by
  have hP : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  let hdim : Module.finrank ℝ ℝ = Module.finrank ℝ F - Module.finrank ℝ E := by
    rw [Module.finrank_self]; omega
  let := f.normalSpaceFiberBundle (P := ℝ) hn hdim
  let := f.normalSpaceVectorBundle (P := ℝ) hn hdim
  let oν := normalBundleOrientationOfManifold (P := ℝ) f hn hm hcodim hP oN oM
  obtain ⟨ν, hν_cont, hν_pos⟩ :=
    oν.exists_continuous_section_basis_orientation_eq (by simp)
  have hν_ne : ∀ x : N, ν x ≠ 0 := fun x ↦ by
    obtain ⟨β, hβ, -⟩ := hν_pos x; exact hβ ▸ β.ne_zero default
  have hcoord_ne : ∀ (x : N) (e : Trivialization ℝ (π ℝ (fun y ↦ f.NormalSpace y hn)))
      [e.IsLinear ℝ] (hx : x ∈ e.baseSet), (e ⟨x, ν x⟩).2 ≠ 0 := by
    intro x e _ hx hzero
    apply hν_ne x; apply (e.linearEquivAt ℝ x hx).injective
    change (e ⟨x, ν x⟩).2 = (e ⟨x, 0⟩).2; rw [hzero, (e.linear ℝ hx).map_zero]
  let coord : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn) → ℝ := fun p ↦
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) p.1
    (e p).2 / (e ⟨p.1, ν p.1⟩).2
  have hcoord_smul : ∀ (p : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn)),
      coord p • ν p.1 = p.2 := by
    rintro ⟨x, w⟩
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    apply (e.linearEquivAt ℝ x hx).injective
    change (e ⟨x, coord ⟨x, w⟩ • ν x⟩).2 = (e ⟨x, w⟩).2
    rw [(e.linear ℝ hx).map_smul, smul_eq_mul]
    exact div_mul_cancel₀ _ (hcoord_ne x e hx)
  have hcoord_eq_in_triv :
      ∀ (e : Trivialization ℝ (π ℝ (fun y ↦ f.NormalSpace y hn))) [e.IsLinear ℝ]
        (p : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn)),
        p.1 ∈ e.baseSet → coord p = (e p).2 / (e ⟨p.1, ν p.1⟩).2 := by
    intro e _ p hp
    have hpt : (⟨p.1, coord p • ν p.1⟩ : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn)) = p :=
      Bundle.TotalSpace.ext rfl (heq_of_eq (hcoord_smul p))
    have hsmul : (e ⟨p.1, coord p • ν p.1⟩).2 = (e p).2 := congrArg (fun q ↦ (e q).2) hpt
    rw [(e.linear ℝ hp).map_smul, smul_eq_mul] at hsmul
    exact (eq_div_iff (hcoord_ne p.1 e hp)).mpr hsmul
  have hcoord_smul_ν : ∀ (x : N) (t : ℝ), coord ⟨x, t • ν x⟩ = t := by
    intro x t
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    change (e ⟨x, t • ν x⟩).2 / (e ⟨x, ν x⟩).2 = t
    rw [(e.linear ℝ hx).map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (hcoord_ne x e hx)]
  have hcoord_cont : Continuous coord := by
    rw [continuous_iff_continuousAt]; intro p₀
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) p₀.1
    have hp₀ : p₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀.1
    have hp₀_src : p₀ ∈ e.source := e.mem_source.mpr hp₀
    have hev : coord =ᶠ[𝓝 p₀] fun p ↦ (e p).2 / (e ⟨p.1, ν p.1⟩).2 := by
      filter_upwards [e.open_source.mem_nhds hp₀_src] with p hp
      exact hcoord_eq_in_triv e p (e.mem_source.mp hp)
    refine ContinuousAt.congr ?_ hev.symm
    exact (continuous_snd.continuousAt.comp (e.continuousAt hp₀_src)).div
      (((e.continuousAt_section_iff hp₀).mp hν_cont.continuousAt).comp
        (FiberBundle.continuous_proj ℝ (fun x ↦ f.NormalSpace x hn)).continuousAt)
      (hcoord_ne p₀.1 e hp₀)
  have hinv_cont : Continuous (fun q : N × ℝ ↦
      (⟨q.1, q.2 • ν q.1⟩ : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn))) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hcont_c : ContinuousAt (fun x ↦ (e ⟨x, ν x⟩).2) x₀ :=
      (e.continuousAt_section_iff hx₀).mp hν_cont.continuousAt
    have hcont_pair : ContinuousAt (fun q : N × ℝ ↦ (q.1, q.2 * (e ⟨q.1, ν q.1⟩).2)) (x₀, t₀) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul
        (ContinuousAt.comp (g := fun x ↦ (e ⟨x, ν x⟩).2) (f := Prod.fst) hcont_c continuousAt_fst))
    have hcomp : ContinuousAt
        (fun q : N × ℝ ↦ e.toPartialHomeomorph.symm (q.1, q.2 * (e ⟨q.1, ν q.1⟩).2)) (x₀, t₀) :=
      (e.toPartialHomeomorph.continuousOn_symm.continuousAt
        (e.open_target.mem_nhds (e.mem_target.mpr hx₀))).comp hcont_pair
    refine hcomp.congr ?_
    filter_upwards [prod_mem_nhds (e.open_baseSet.mem_nhds hx₀) Filter.univ_mem] with q hq
    have hval : e.toPartialHomeomorph ⟨q.1, q.2 • ν q.1⟩ = (q.1, q.2 * (e ⟨q.1, ν q.1⟩).2) := by
      apply Prod.ext
      · exact e.coe_fst (e.mem_source.mpr hq.1)
      · change (e ⟨q.1, q.2 • ν q.1⟩).2 = _
        rw [(e.linear ℝ hq.1).map_smul, smul_eq_mul]
    rw [← hval, e.toPartialHomeomorph.left_inv (e.mem_source.mpr hq.1)]
  let Φ : Bundle.TotalSpace ℝ (fun x ↦ f.NormalSpace x hn) ≃ₜ N × ℝ :=
    { toFun := fun p ↦ (p.1, coord p)
      invFun := fun q ↦ ⟨q.1, q.2 • ν q.1⟩
      left_inv := fun p ↦ Bundle.TotalSpace.ext rfl (heq_of_eq (hcoord_smul p))
      right_inv := fun q ↦ Prod.ext rfl (hcoord_smul_ν q.1 q.2)
      continuous_toFun :=
        (FiberBundle.continuous_proj ℝ (fun x ↦ f.NormalSpace x hn)).prodMk hcoord_cont
      continuous_invFun := hinv_cont }
  refine ⟨ν, Φ, hν_cont, hν_ne, ?_, fun _ ↦ rfl, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro x; obtain ⟨β, hβ, hor⟩ := hν_pos x
    exact ⟨β, hβ, hor.trans
      (normalBundleOrientationOfManifold_apply (P := ℝ) f hn hm hcodim hP oN oM x)⟩
  · intro x; exact Prod.ext rfl (by simpa [Φ] using hcoord_smul_ν x 1)
  · intro x a b
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    change (e ⟨x, a + b⟩).2 / (e ⟨x, ν x⟩).2 =
      (e ⟨x, a⟩).2 / (e ⟨x, ν x⟩).2 + (e ⟨x, b⟩).2 / (e ⟨x, ν x⟩).2
    rw [(e.linear ℝ hx).map_add, add_div]
  · intro x r a
    let e := trivializationAt ℝ (fun y ↦ f.NormalSpace y hn) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    change (e ⟨x, r • a⟩).2 / (e ⟨x, ν x⟩).2 = r * ((e ⟨x, a⟩).2 / (e ⟨x, ν x⟩).2)
    rw [(e.linear ℝ hx).map_smul, smul_eq_mul, mul_div_assoc]

end CodimOneTrivialLine

/-! ## Section 4: Concrete Non-Degenerate Witness on the Unit Circle in `ℂ` -/

section ConcreteWitness

private theorem isSmoothEmbedding_coe_unitCircle :
    let := finrank_real_complex_fact'
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) := by
  let := finrank_real_complex_fact'
  have hsmooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) :=
    contMDiff_coe_sphere
  have hinj : ∀ z : Metric.sphere (0 : ℂ) 1,
      Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z) := by
    intro z
    have hpos := (Complex.orientation_eq_orientationAt_sphereOrientation_iff
      (TauCeti.circleTangentBasis z)).mp (TauCeti.orientation_circleTangentBasis z)
    have hne : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z
        (TauCeti.circleTangentBasis z 0) ≠ 0 := by
      intro h0
      have h0' : mvfderiv (𝓡 1) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z
          (TauCeti.circleTangentBasis z 0) = 0 := h0
      rw [h0'] at hpos; simp at hpos
    intro u v huv
    have hsub : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ) z (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    have hrep : u - v = (TauCeti.circleTangentBasis z).repr (u - v) 0 •
        TauCeti.circleTangentBasis z 0 := by
      simpa using ((TauCeti.circleTangentBasis z).sum_repr (u - v)).symm
    rw [hrep, map_smul, smul_eq_zero] at hsub
    rcases hsub with hc | h0
    · rw [hc, zero_smul] at hrep; exact sub_eq_zero.mp hrep
    · exact absurd h0 hne
  exact ⟨hsmooth.isImmersion_of_injective_mfderiv (by simp) hinj, Topology.IsEmbedding.subtypeVal⟩

/-- **Concrete non-degenerate witness on the unit circle `S¹ ↪ ℂ`.**
Instantiates `submanifoldVanishingIdeal` with `z ↦ z.re ^ 2 + z.im ^ 2 - 1` (producing a nonzero
conormal cotangent class at `1 ∈ S¹`), checks the codimension formula and nontriviality of
orientations, and extracts a continuous nowhere-vanishing positive normal section and global
trivialization of the normal line bundle. -/
theorem unitCircleInPlane_conormalOrientation_witness :
    let := finrank_real_complex_fact'
    ∃ (f : TauCeti.SmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Metric.sphere (0 : ℂ) 1) ℂ)
      (g : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
      (hg : g ∈ submanifoldVanishingIdeal f)
      (z₀ : Metric.sphere (0 : ℂ) 1)
      (oS : TauCeti.Manifold.Orientation (𝓡 1) (Metric.sphere (0 : ℂ) 1) (Fin 1))
      (oC : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2)),
      (∀ z : Metric.sphere (0 : ℂ) 1, f z = (z : ℂ)) ∧
      (TauCeti.smoothVanishingIdeal 𝓘(ℝ, ℂ) (f z₀)).toCotangent
          ⟨g, submanifoldVanishingIdeal_le_smoothVanishingIdeal f z₀ hg⟩ ≠ 0 ∧
      Module.finrank ℝ (conormalCotangentKernel f z₀) = 1 ∧
      (-oS ≠ oS ∧ -oC ≠ oC) ∧
      (let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
        let := f.normalSpaceFiberBundle (P := ℝ) hn
          (by rw [Module.finrank_self, finrank_euclideanSpace_fin, finrank_real_complex_fact'.out])
        ∃ (ν : ∀ z : Metric.sphere (0 : ℂ) 1, f.NormalSpace z hn)
          (Φ : Bundle.TotalSpace ℝ (fun z ↦ f.NormalSpace z hn) ≃ₜ
            Metric.sphere (0 : ℂ) 1 × ℝ),
          Continuous (fun z ↦ Bundle.TotalSpace.mk' ℝ z (ν z)) ∧
          (∀ z, ν z ≠ 0) ∧
          (∀ z, Φ ⟨z, ν z⟩ = (z, 1))) := by
  let := finrank_real_complex_fact'
  let f : TauCeti.SmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Metric.sphere (0 : ℂ) 1) ℂ :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding _ isSmoothEmbedding_coe_unitCircle
  have hf_apply : ∀ z : Metric.sphere (0 : ℂ) 1, f z = (z : ℂ) :=
    fun z ↦ TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply _ isSmoothEmbedding_coe_unitCircle z
  have hg_smooth : ContDiff ℝ ∞ (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 - 1) :=
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
  let g : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ := ⟨fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 - 1, hg_smooth.contMDiff⟩
  have hg_mem : g ∈ submanifoldVanishingIdeal f := by
    rw [mem_submanifoldVanishingIdeal_iff]; intro z; rw [hf_apply z]
    change (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 - 1 = 0
    have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq, hnorm]; norm_num
  let z₀ : Metric.sphere (0 : ℂ) 1 := ⟨(1 : ℂ), by simp⟩
  let oS : TauCeti.Manifold.Orientation (𝓡 1) (Metric.sphere (0 : ℂ) 1) (Fin 1) :=
    Complex.orientation.sphereOrientation
  let oC : TauCeti.Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
    TauCeti.Manifold.Orientation.model Complex.orientation (by
      rw [Fintype.card_fin, finrank_real_complex_fact'.out])
  have hu_ne : (TauCeti.smoothVanishingIdeal 𝓘(ℝ, ℂ) (f z₀)).toCotangent
      ⟨g, submanifoldVanishingIdeal_le_smoothVanishingIdeal f z₀ hg_mem⟩ ≠ 0 := by
    intro h0
    have hfx : 𝓘(ℝ, ℂ).IsInteriorPoint (f z₀) := BoundarylessManifold.isInteriorPoint
    have hderiv0 : mvfderiv 𝓘(ℝ, ℂ) g (f z₀) = 0 := by
      have heq := congrArg (TauCeti.smoothCotangentEquiv hfx) h0
      rw [TauCeti.smoothCotangentEquiv_toCotangent, map_zero] at heq; exact heq
    have hfd : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 - 1)
        (((2 * (1 : ℂ).re) • Complex.reCLM) + ((2 * (1 : ℂ).im) • Complex.imCLM)) (1 : ℂ) := by
      have hre : HasFDerivAt (fun z : ℂ ↦ z.re ^ 2) ((2 * (1 : ℂ).re) • Complex.reCLM) (1 : ℂ) := by
        simpa [pow_one, Nat.cast_ofNat] using (Complex.reCLM.hasFDerivAt (x := (1 : ℂ))).pow 2
      have him : HasFDerivAt (fun z : ℂ ↦ z.im ^ 2) ((2 * (1 : ℂ).im) • Complex.imCLM) (1 : ℂ) := by
        simpa [pow_one, Nat.cast_ofNat] using (Complex.imCLM.hasFDerivAt (x := (1 : ℂ))).pow 2
      exact (hre.add him).sub_const 1
    let v₁ : TangentSpace 𝓘(ℝ, ℂ) (f z₀) := (NormedSpace.fromTangentSpace (f z₀)).symm (1 : ℂ)
    have h01 : mvfderiv 𝓘(ℝ, ℂ) g (f z₀) v₁ = 0 := by rw [hderiv0]; rfl
    have hval : mvfderiv 𝓘(ℝ, ℂ) g (f z₀) v₁ = 2 := by
      have hfz₀ : f z₀ = (1 : ℂ) := by simp [hf_apply, z₀]
      rw [mvfderiv_eq_fderiv]
      simp only [ContinuousLinearMap.comp_apply, v₁]
      rw [hfz₀]
      change fderiv ℝ (fun z : ℂ ↦ z.re ^ 2 + z.im ^ 2 - 1) (1 : ℂ) (1 : ℂ) = 2
      rw [hfd.fderiv]; norm_num
    linarith
  have hfin : Module.finrank ℝ (conormalCotangentKernel f z₀) = 1 := by
    have hadd := finrank_conormalCotangentKernel_add_finrank f z₀
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    have h2 : Module.finrank ℝ ℂ = 1 + 1 := finrank_real_complex_fact'.out
    omega
  have hnegS : -oS ≠ oS :=
    @TauCeti.Manifold.Orientation.neg_ne_self _ _ _ _ _ _ _ _ _ _ _ _ ⟨z₀⟩ oS
  have hnegC : -oC ≠ oC :=
    @TauCeti.Manifold.Orientation.neg_ne_self _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : ℂ)⟩ oC
  obtain ⟨ν, Φ, hν_cont, hν_ne, -, -, hΦ1, -, -, -⟩ :=
    codimOneOriented_trivialNormalLine f (by simp)
      (by simp) finrank_real_complex_fact'.out oS oC
  exact ⟨f, g, hg_mem, z₀, oS, oC, hf_apply, hu_ne, hfin, ⟨hnegS, hnegC⟩,
    ⟨ν, Φ, hν_cont, hν_ne, hΦ1⟩⟩

end ConcreteWitness

end Geometry.EmbedSliceCotangentInterop
