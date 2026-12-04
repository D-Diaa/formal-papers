module

public import PaperLib.Geometry.Diffeomorphism.Orientation
public import TauCeti.Geometry.Diffeomorphism.Disc
public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Instances.Icc

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.AddCircle
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp

/-!
# Boundary Restriction and the Exact Sequence of a Manifold with Boundary

Intrinsic restriction of $C^k$ ($k \ne 0$) diffeomorphisms between manifolds with boundary modelled
on the Euclidean half-space $\mathcal{R}\partial(d + 1)$ to their boundaryless intrinsic boundaries
modelled on $\mathbb{R}^d$, the boundary restriction group homomorphism
$\mathrm{res}_{\partial M} \colon \mathrm{Diff}^k(M) \to \mathrm{Diff}^k(\partial M)$ and exact
identification of its kernel with the pointwise boundary-fixing subgroup
$\mathrm{Fix}_{\mathrm{Diff}^k(M)}(\partial M)$ (specializing on the closed unit ball to
`TauCeti.DiscDiff`), compactness of the boundary and continuity in the weak Whitney $C^k$ topology,
equivariance of outward-pointing tangent vectors and induced outward-first boundary orientations,
and explicit separation witnesses on $[0, 1]$, proved under standard Lean axioms.

## Main declarations

* `Diffeomorph.restrictBoundary`, `Diffeomorph.restrictBoundaryHom`: intrinsic $C^k$ ($k \ne 0$)
  boundary restriction $\partial f \in \mathrm{Diff}^k(\partial M, \partial N)$ and the boundary
  restriction homomorphism $\mathrm{res}_{\partial M} \colon \mathrm{Diff}^k(M) \to
  \mathrm{Diff}^k(\partial M)$, with `Diffeomorph.ker_restrictBoundaryHom` and
  `Diffeomorphism.discDiffEquivKerRestrictBoundaryHom`.
* `ModelWithCorners.isCompact_boundary`, `ModelWithCorners.compactSpace_boundary`,
  `Diffeomorph.continuous_restrictBoundary`, `Diffeomorph.continuous_restrictBoundaryHom`:
  compactness of $\partial M$ for compact $M$ and weak Whitney $C^k$ continuity of boundary
  restriction.
* `Diffeomorph.isOutwardPointing_mfderiv_iff`,
  `Diffeomorph.isOrientationPreservingAt_restrictBoundary_iff`,
  `Diffeomorph.IsOrientationPreserving.restrictBoundary`,
  `Diffeomorph.IsOrientationReversing.restrictBoundary`,
  `Diffeomorph.map_orientationPreservingSubgroup_restrictBoundaryHom_le`: outward-vector invariance
  and equivariance of `TauCeti.boundaryOrientation`.
* `Diffeomorph.unitIntervalFlip`, `Diffeomorph.unitIntervalSinPerturb`,
  `Diffeomorph.nontrivial_ker_restrictBoundaryHom_unitInterval`,
  `Diffeomorph.ker_restrictBoundaryHom_unitInterval_ne_bot`,
  `Diffeomorph.ker_restrictBoundaryHom_unitInterval_ne_top`: reflection $t \mapsto 1 - t$ and
  interior perturbation $t \mapsto t + \frac{1}{16\pi}\sin(2\pi t)$ on $[0, 1]$ witnessing
  $\{1\} \subsetneq \ker(\mathrm{res}_{\partial[0, 1]}) \subsetneq \mathrm{Diff}^\infty([0, 1])$.
-/

public section

open Set Filter Topology Metric TauCeti.Manifold
open scoped Manifold ContDiff

/-! ### Compactness of the intrinsic boundary -/

namespace ModelWithCorners

section CompactBoundary

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  {k : ℕ∞ω} [IsManifold I k M]

/-- On any compact $C^k$ ($k \ne 0$) manifold with boundary or corners, the intrinsic boundary
`I.boundary M` is a closed subset of `M` (as the complement of the open intrinsic interior) and
therefore compact, without requiring `T2Space M`. -/
theorem isCompact_boundary (hk : k ≠ 0) : IsCompact (I.boundary M) :=
  (I.isClosed_boundary (n := k) hk).isCompact

/-- Compact-space structure on the intrinsic boundary `I.boundary M` of a compact $C^k$ ($k \ne 0$)
manifold `M`. -/
theorem compactSpace_boundary (hk : k ≠ 0) : CompactSpace (I.boundary M) :=
  isCompact_iff_compactSpace.mp (isCompact_boundary I M hk)

end CompactBoundary

end ModelWithCorners

namespace Diffeomorph

/-! ### Bundled boundary restriction and exact kernel identification -/

section BoundaryRestriction

variable {d : ℕ} {k : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) k M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
  [IsManifold (𝓡∂ (d + 1)) k N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (d + 1)) P]
  [IsManifold (𝓡∂ (d + 1)) k P]

omit [IsManifold (𝓡∂ (d + 1)) k M] [IsManifold (𝓡∂ (d + 1)) k N] in
/-- A $C^k$ ($k \ne 0$) diffeomorphism between manifolds modelled on $\mathcal{R}\partial(d + 1)$
carries boundary points of $M$ to boundary points of $N$. -/
theorem apply_mem_boundary (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0)
    {x : M} (hx : x ∈ (𝓡∂ (d + 1)).boundary M) :
    f x ∈ (𝓡∂ (d + 1)).boundary N := by
  have hx' : x ∈ f ⁻¹' (𝓡∂ (d + 1)).boundary N := by
    rw [f.preimage_boundary hk]
    exact hx
  exact hx'

/-- **Intrinsic boundary restriction** $\partial f \in \mathrm{Diff}^k(\partial M, \partial N)$ of
a $C^k$ ($k \ne 0$) diffeomorphism $f \in \mathrm{Diff}^k(M, N)$ between manifolds with boundary
modelled on $\mathcal{R}\partial(d + 1)$. -/
noncomputable def restrictBoundary (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0) :
    ((𝓡∂ (d + 1)).boundary M) ≃ₘ^k⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)), 𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯
      ((𝓡∂ (d + 1)).boundary N) where
  toFun x := ⟨f x, f.apply_mem_boundary hk x.2⟩
  invFun y := ⟨f.symm y, f.symm.apply_mem_boundary hk y.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv y := Subtype.ext (f.apply_symm_apply y)
  contMDiff_toFun := by
    let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary M) := TauCeti.isManifold_boundary M
    exact TauCeti.contMDiff_iff_comp_subtypeVal_boundary.mpr
      (f.contMDiff.comp (TauCeti.isSmoothEmbedding_subtypeVal_boundary (k := k) M).contMDiff)
  contMDiff_invFun := by
    let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary N) := TauCeti.isManifold_boundary N
    exact TauCeti.contMDiff_iff_comp_subtypeVal_boundary.mpr
      (f.symm.contMDiff.comp
        (TauCeti.isSmoothEmbedding_subtypeVal_boundary (k := k) N).contMDiff)

/-- Explicit point-level formula for `Diffeomorph.restrictBoundary`. -/
theorem restrictBoundary_def (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0)
    (x : (𝓡∂ (d + 1)).boundary M) :
    f.restrictBoundary hk x = ⟨f x, f.apply_mem_boundary hk x.2⟩ := (rfl)

/-- Evaluating the boundary restriction of $f$ at $x \in \partial M$ and coercing to $N$ gives
$f(x)$. -/
@[simp, grind =]
theorem coe_restrictBoundary_apply (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0)
    (x : (𝓡∂ (d + 1)).boundary M) :
    (f.restrictBoundary hk x : N) = f x := (rfl)

/-- Boundary restriction commutes with diffeomorphism inversion: $\partial(f^{-1}) =
(\partial f)^{-1}$. -/
@[simp, grind =]
theorem restrictBoundary_symm (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0) :
    (f.restrictBoundary hk).symm = f.symm.restrictBoundary hk := by
  ext y; rfl

/-- Boundary restriction sends the identity diffeomorphism on $M$ to the identity diffeomorphism on
$\partial M$. -/
@[simp]
theorem restrictBoundary_refl (hk : k ≠ 0) :
    (Diffeomorph.refl (𝓡∂ (d + 1)) M k).restrictBoundary hk =
      Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ((𝓡∂ (d + 1)).boundary M) k := by
  ext x; rfl

/-- Boundary restriction sends the group identity $1 \in \mathrm{Diff}^k(M)$ to $1 \in
\mathrm{Diff}^k(\partial M)$. -/
@[simp]
theorem restrictBoundary_one (hk : k ≠ 0) :
    (1 : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M).restrictBoundary hk = 1 :=
  restrictBoundary_refl hk

/-- Boundary restriction is functorial under `Diffeomorph.trans`:
$\partial(f.\mathrm{trans}\; g) = (\partial f).\mathrm{trans}(\partial g)$. -/
@[simp]
theorem restrictBoundary_trans (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N)
    (g : N ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ P) (hk : k ≠ 0) :
    (f.trans g).restrictBoundary hk = (f.restrictBoundary hk).trans (g.restrictBoundary hk) := by
  ext x; rfl

/-- Boundary restriction preserves group multiplication $(g * f)(x) = g(f(x))$ on
$\mathrm{Diff}^k(M)$. -/
@[simp]
theorem restrictBoundary_mul (g f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M) (hk : k ≠ 0) :
    (g * f).restrictBoundary hk = g.restrictBoundary hk * f.restrictBoundary hk :=
  restrictBoundary_trans f g hk

/-- Boundary restriction preserves group inversion $f^{-1}$ on $\mathrm{Diff}^k(M)$. -/
@[simp]
theorem restrictBoundary_inv (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M) (hk : k ≠ 0) :
    (f⁻¹).restrictBoundary hk = (f.restrictBoundary hk)⁻¹ :=
  (restrictBoundary_symm f hk).symm

variable (M) in
/-- **Boundary restriction homomorphism** $\mathrm{res}_{\partial M} \colon \mathrm{Diff}^k(M) \to
\mathrm{Diff}^k(\partial M)$ for a $C^k$ ($k \ne 0$) manifold with boundary $M$ modelled on
$\mathcal{R}\partial(d + 1)$. -/
noncomputable def restrictBoundaryHom (hk : k ≠ 0) :
    (M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M) →*
      (((𝓡∂ (d + 1)).boundary M) ≃ₘ^k⟮𝓘(ℝ, EuclideanSpace ℝ (Fin d)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin d))⟯ ((𝓡∂ (d + 1)).boundary M)) where
  toFun f := f.restrictBoundary hk
  map_one' := restrictBoundary_one hk
  map_mul' g f := restrictBoundary_mul g f hk

/-- Explicit constructor definition of `Diffeomorph.restrictBoundaryHom`. -/
theorem restrictBoundaryHom_def (hk : k ≠ 0) :
    restrictBoundaryHom (d := d) M hk =
      { toFun := fun f ↦ f.restrictBoundary hk
        map_one' := restrictBoundary_one hk
        map_mul' := fun g f ↦ restrictBoundary_mul g f hk } := (rfl)

/-- Applying `Diffeomorph.restrictBoundaryHom` evaluates `Diffeomorph.restrictBoundary`. -/
@[simp, grind =]
theorem restrictBoundaryHom_apply (hk : k ≠ 0) (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M) :
    restrictBoundaryHom M hk f = f.restrictBoundary hk := (rfl)

/-- A self-diffeomorphism lies in $\ker(\mathrm{res}_{\partial M})$ if and only if it fixes every
boundary point of $M$. -/
theorem mem_ker_restrictBoundaryHom_iff (hk : k ≠ 0) {f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M} :
    f ∈ (restrictBoundaryHom M hk).ker ↔ ∀ x ∈ (𝓡∂ (d + 1)).boundary M, f x = x := by
  rw [MonoidHom.mem_ker, restrictBoundaryHom_apply, Diffeomorph.ext_iff]
  refine ⟨fun h x hx ↦ congrArg Subtype.val (h ⟨x, hx⟩),
    fun h x ↦ Subtype.ext (h x.1 x.2)⟩

/-- **Exact kernel identification**: the kernel of the boundary restriction homomorphism
$\mathrm{res}_{\partial M} \colon \mathrm{Diff}^k(M) \to \mathrm{Diff}^k(\partial M)$ is the
pointwise boundary-fixing subgroup $\mathrm{Fix}_{\mathrm{Diff}^k(M)}(\partial M)$. -/
@[simp]
theorem ker_restrictBoundaryHom (hk : k ≠ 0) :
    (restrictBoundaryHom (d := d) M hk).ker = fixingSubgroup ((𝓡∂ (d + 1)).boundary M) := by
  ext f
  rw [mem_ker_restrictBoundaryHom_iff hk, mem_fixingSubgroup_iff]

/-- On the closed unit ball $\overline{B}^{d+1} \subseteq \mathbb{R}^{d+1}$ at smoothness
$k = \infty$, the kernel of `restrictBoundaryHom` equals the pointwise boundary-fixing subgroup
underlying `TauCeti.DiscDiff (d + 1)`. -/
theorem ker_restrictBoundaryHom_closedBall (d : ℕ) :
    (restrictBoundaryHom (d := d) (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (by simp : (∞ : ℕ∞ω) ≠ 0)).ker =
      fixingSubgroup ((𝓡∂ (d + 1)).boundary
        (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  ker_restrictBoundaryHom (by simp)

end BoundaryRestriction

end Diffeomorph

namespace Diffeomorphism

/-- Canonical group isomorphism identifying `TauCeti.DiscDiff (d + 1)` with the kernel of
`Diffeomorph.restrictBoundaryHom` on the closed unit ball $\overline{B}^{d+1} \subseteq
\mathbb{R}^{d+1}$. -/
noncomputable def discDiffEquivKerRestrictBoundaryHom (d : ℕ) :
    TauCeti.DiscDiff (d + 1) ≃*
      (Diffeomorph.restrictBoundaryHom (d := d)
        (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
        (by simp : (∞ : ℕ∞ω) ≠ 0)).ker :=
  MulEquiv.subgroupCongr (Diffeomorph.ker_restrictBoundaryHom_closedBall d).symm

/-- Applying `Diffeomorphism.discDiffEquivKerRestrictBoundaryHom` preserves the underlying
diffeomorphism of the closed unit ball. -/
@[simp, grind =]
theorem coe_discDiffEquivKerRestrictBoundaryHom_apply (d : ℕ)
    (f : TauCeti.DiscDiff (d + 1)) :
    ((discDiffEquivKerRestrictBoundaryHom d f :
      (Diffeomorph.restrictBoundaryHom (d := d)
        (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
        (by simp : (∞ : ℕ∞ω) ≠ 0)).ker) :
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯
        closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      (f : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯
        closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := (rfl)

/-- Applying the inverse of `Diffeomorphism.discDiffEquivKerRestrictBoundaryHom` preserves the
underlying diffeomorphism of the closed unit ball. -/
@[simp, grind =]
theorem coe_discDiffEquivKerRestrictBoundaryHom_symm_apply (d : ℕ)
    (f : (Diffeomorph.restrictBoundaryHom (d := d)
      (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (by simp : (∞ : ℕ∞ω) ≠ 0)).ker) :
    ((discDiffEquivKerRestrictBoundaryHom d).symm f :
      closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯
        closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      (f : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯
        closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := (rfl)

end Diffeomorphism

namespace Diffeomorph

/-! ### Continuity of boundary restriction in the weak Whitney topology -/

section WeakWhitney

open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

variable {d : ℕ} {k : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) k M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
  [IsManifold (𝓡∂ (d + 1)) 1 N] [IsManifold (𝓡∂ (d + 1)) k N]

omit [CompactSpace M] [IsManifold (𝓡∂ (d + 1)) k M]
  [IsManifold (𝓡∂ (d + 1)) k N] in
private lemma extChartAt_boundary_apply {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) X] [IsManifold (𝓡∂ (d + 1)) 1 X]
    (y u : (𝓡∂ (d + 1)).boundary X) :
    extChartAt (𝓡 d) y u =
      TauCeti.euclideanHalfSpaceBoundaryProj d (extChartAt (𝓡∂ (d + 1)) (y : X) (u : X)) := by
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
    modelWithCornersSelf_coe, id_eq, TauCeti.boundaryChartedSpace_chartAt_apply,
    TauCeti.EuclideanHalfSpace.boundaryProj_coe, modelWithCornersEuclideanHalfSpace_toFun]

/-- **Weak Whitney continuity of boundary restriction**: when $M$ is compact and $k \ne 0$,
restricting $C^k$ diffeomorphisms $f \in \mathrm{Diff}^k(M, N)$ to $\partial f \in
\mathrm{Diff}^k(\partial M, \partial N)$ is continuous for the weak Whitney $C^k$ topologies. -/
theorem continuous_restrictBoundary (hk : k ≠ 0) :
    let : CompactSpace ((𝓡∂ (d + 1)).boundary M) :=
      (𝓡∂ (d + 1)).compactSpace_boundary M hk
    let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary M) := TauCeti.isManifold_boundary M
    let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary N) := TauCeti.isManifold_boundary N
    Continuous (fun f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N ↦ f.restrictBoundary hk) := by
  intro _ _ _
  let ιM : C^k⟮𝓡 d, (𝓡∂ (d + 1)).boundary M; 𝓡∂ (d + 1), M⟯ :=
    ⟨Subtype.val, (TauCeti.isSmoothEmbedding_subtypeVal_boundary (k := k) M).contMDiff⟩
  have hιM : ∀ u : (𝓡∂ (d + 1)).boundary M, ιM u = (u : M) := fun _ ↦ rfl
  refine Diffeomorph.continuous_weakWhitney_iff.mpr ?_
  refine continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_iff.mpr fun x y m hm K hK V hV h₀ ↦ ?_
  simp only [ContMDiffMap.mem_chartJetSet] at h₀ ⊢
  refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
  have hw_dom : w.1 ∈ (extChartAt (𝓡 d) x).target := w.2
  have hcomp_cont : Continuous (fun f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N ↦
      f.toContMDiffMap.comp ιM) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (Diffeomorph.continuous_toContMDiffMap.prodMk continuous_const)
  have hf₀_src : (f₀.toContMDiffMap.comp ιM) ((extChartAt (𝓡 d) x).symm w.1) ∈
      (extChartAt (𝓡∂ (d + 1)) (y : N)).source := by
    have h₁ := (h₀ w hw).1
    simpa only [extChartAt_source, TauCeti.boundaryChartedSpace_chartAt_source,
      mem_preimage, Diffeomorph.coe_coe, coe_restrictBoundary_apply,
      ContMDiffMap.comp_apply, hιM] using h₁
  have hprod : Tendsto (fun q : (M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) × (extChartAt (𝓡 d) x).target ↦
      (q.1.toContMDiffMap.comp ιM, (q.2 : EuclideanSpace ℝ (Fin d)))) (𝓝 (f₀, w))
      (𝓝 (f₀.toContMDiffMap.comp ιM) ×ˢ 𝓝[(extChartAt (𝓡 d) x).target] w.1) := by
    rw [nhds_prod_eq]
    exact hcomp_cont.continuousAt.tendsto.prodMap (map_nhds_subtype_val w).le
  have h_ev_src := hprod.eventually
    (ContMDiffMap.eventually_mem_extChartAt_source hw_dom hf₀_src)
  let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanSpace ℝ (Fin d))
    (TauCeti.euclideanHalfSpaceBoundaryProj d)
  have heq_fn (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) :
      (extChartAt (𝓡 d) y ∘ ⇑(f.restrictBoundary hk).toContMDiffMap ∘
        (extChartAt (𝓡 d) x).symm) =
        ⇑(TauCeti.euclideanHalfSpaceBoundaryProj d) ∘
          (extChartAt (𝓡∂ (d + 1)) (y : N) ∘ ⇑(f.toContMDiffMap.comp ιM) ∘
            (extChartAt (𝓡 d) x).symm) := by
    ext z
    simp only [Function.comp_apply, Diffeomorph.coe_coe, extChartAt_boundary_apply,
      coe_restrictBoundary_apply, ContMDiffMap.comp_apply, hιM]
  have hV₀ : V ∈ 𝓝 (P (iteratedFDerivWithin ℝ m
      (extChartAt (𝓡∂ (d + 1)) (y : N) ∘ ⇑(f₀.toContMDiffMap.comp ιM) ∘ (extChartAt (𝓡 d) x).symm)
      (extChartAt (𝓡 d) x).target w.1)) := by
    apply hV.mem_nhds
    have h₂ := (h₀ w hw).2
    rw [heq_fn f₀, ContinuousLinearMap.iteratedFDerivWithin_comp_left _
      ((f₀.toContMDiffMap.comp ιM).contDiffWithinAt_extChartAt hw_dom hf₀_src)
      (uniqueDiffOn_extChartAt_target x) hw_dom hm] at h₂
    exact h₂
  have h_lim := hprod.eventually
    ((P.continuous.continuousAt.tendsto.comp
      (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt hw_dom hf₀_src hm)).eventually_mem hV₀)
  filter_upwards [h_ev_src, h_lim] with q hq_src hq_lim
  refine ⟨?_, ?_⟩
  · simpa only [extChartAt_source, TauCeti.boundaryChartedSpace_chartAt_source,
      mem_preimage, Diffeomorph.coe_coe, coe_restrictBoundary_apply,
      ContMDiffMap.comp_apply, hιM] using hq_src
  · rw [heq_fn q.1, ContinuousLinearMap.iteratedFDerivWithin_comp_left _
      ((q.1.toContMDiffMap.comp ιM).contDiffWithinAt_extChartAt q.2.2 hq_src)
      (uniqueDiffOn_extChartAt_target x) q.2.2 hm]
    exact hq_lim

/-- On a compact $C^k$ ($k \ne 0$) manifold with boundary $M$, the boundary restriction
homomorphism $\mathrm{res}_{\partial M} \colon \mathrm{Diff}^k(M) \to \mathrm{Diff}^k(\partial M)$
is continuous with respect to the weak Whitney $C^k$ topologies. -/
theorem continuous_restrictBoundaryHom (hk : k ≠ 0) :
    let : CompactSpace ((𝓡∂ (d + 1)).boundary M) :=
      (𝓡∂ (d + 1)).compactSpace_boundary M hk
    let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary M) := TauCeti.isManifold_boundary M
    Continuous (restrictBoundaryHom (d := d) M hk) := by
  let : IsManifold (𝓡∂ (d + 1)) 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk)
  exact continuous_restrictBoundary hk

end WeakWhitney

/-! ### Outward-vector invariance and induced boundary orientation equivariance -/

section BoundaryOrientation

variable {d : ℕ} {k : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) 1 M] [IsManifold (𝓡∂ (d + 1)) k M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (d + 1)) N]
  [IsManifold (𝓡∂ (d + 1)) 1 N] [IsManifold (𝓡∂ (d + 1)) k N]

omit [IsManifold (𝓡∂ (d + 1)) k M] in
private lemma exists_cons_boundary_basis (x : (𝓡∂ (d + 1)).boundary M)
    {v : TangentSpace (𝓡∂ (d + 1)) (x : M)} (hv : TauCeti.IsOutwardPointing (x : M) v)
    (b : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 d) x)) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    ∃ b' : Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) (x : M)),
      ⇑b' = Fin.cons v (fun i ↦
        mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary M → M) x (b i)) := by
  intro _
  let vE : EuclideanSpace ℝ (Fin (d + 1)) := v
  let bE : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := b
  have hv0 : vE 0 < 0 := by
    have h := hv.coordinate_deriv_neg
    rw [mfderiv_extChartAt_self] at h
    exact h
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
    Fin.cons vE (fun i ↦ TauCeti.euclideanHalfSpaceBoundaryParam d (bE i))
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have h0 := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))) hg
      rw [map_zero, map_sum, Fin.sum_univ_succ] at h0
      simp only [u, map_smul, Fin.cons_zero, Fin.cons_succ, EuclideanSpace.coe_proj,
        TauCeti.euclideanHalfSpaceBoundaryParam_apply_zero, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hv0.ne
    have hgs : ∀ j : Fin d, g j.succ = 0 := by
      have hsum : ∑ j : Fin d, g j.succ • bE j = 0 := by
        apply TauCeti.euclideanHalfSpaceBoundaryParam_injective d
        rw [map_zero, map_sum]
        have h1 : ∑ i : Fin (d + 1), g i • u i = 0 := hg
        rw [Fin.sum_univ_succ, hg0, zero_smul, zero_add] at h1
        exact (Finset.sum_congr rfl fun j _ ↦ by
          simp only [u, Fin.cons_succ, map_smul]).trans h1
      exact Fintype.linearIndependent_iff.mp bE.linearIndependent (fun j ↦ g j.succ) hsum
    intro i
    exact Fin.cases hg0 hgs i
  let b' : Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) (x : M)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine ⟨b', ?_⟩
  rw [TauCeti.mfderiv_subtypeVal_boundary]
  exact coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)

omit [IsManifold (𝓡∂ (d + 1)) 1 M] [IsManifold (𝓡∂ (d + 1)) 1 N] in
/-- **Outward-vector transport**: for any $C^k$ ($k \ne 0$) diffeomorphism $f \in
\mathrm{Diff}^k(M, N)$ and any boundary point $x \in \partial M$, the differential
$df_x \colon T_x M \xrightarrow{\sim} T_{f(x)} N$ preserves `TauCeti.IsOutwardPointing`. -/
theorem isOutwardPointing_mfderiv_iff (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0)
    {x : M} (hx : x ∈ (𝓡∂ (d + 1)).boundary M) (v : TangentSpace (𝓡∂ (d + 1)) x) :
    TauCeti.IsOutwardPointing (f x) (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x v) ↔
      TauCeti.IsOutwardPointing x v := by
  let : IsManifold (𝓡∂ (d + 1)) 1 M := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk)
  let : IsManifold (𝓡∂ (d + 1)) 1 N := .of_le (ENat.one_le_iff_ne_zero_withTop.mpr hk)
  have hfx : f x ∈ (𝓡∂ (d + 1)).boundary N := f.apply_mem_boundary hk hx
  let I := 𝓡∂ (d + 1)
  let φ := extChartAt I x
  let ψ := extChartAt I (f x)
  let F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    writtenInExtChartAt I I x f
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    mfderiv I I f x
  have hdF : HasFDerivWithinAt F L (range I) (φ x) := (f.mdifferentiable hk x).hasMFDerivAt.2
  have hy0 : (φ x) 0 = 0 := by
    have hb :=
      (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ x)).mp hx
    simpa only [φ, I, extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_toFun] using hb
  have hfy0 : F (φ x) 0 = 0 := by
    have hb := (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      (mem_chart_source _ (f x))).mp hfx
    dsimp only [F, writtenInExtChartAt, Function.comp_apply]
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    simpa only [I, extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_toFun] using hb
  let proj0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hdπF : HasFDerivWithinAt (proj0 ∘ F) (proj0.comp L) (range I) (φ x) :=
    proj0.hasFDerivAt.comp_hasFDerivWithinAt (φ x) hdF
  have hsrc : φ.symm ⁻¹' (f ⁻¹' ψ.source) ∈ 𝓝 (φ x) := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    rw [φ.left_inv (mem_extChartAt_source x)]
    exact f.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  have hmin : IsLocalMinOn (proj0 ∘ F) (range I) (φ x) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hsrc] with z hz
    simp only [Function.comp_apply, proj0, EuclideanSpace.coe_proj]
    rw [hfy0]
    have hm := extChartAt_target_subset_range (f x) (ψ.map_source hz)
    rw [range_modelWithCornersEuclideanHalfSpace] at hm
    exact hm
  have hnonneg (w : EuclideanSpace ℝ (Fin (d + 1))) (hw : 0 ≤ w 0) : 0 ≤ L w 0 := by
    have hcone : w ∈ posTangentConeAt (range I) (φ x) := by
      apply mem_posTangentConeAt_of_segment_subset
      apply I.convex_range.segment_subset (mem_range_self (chartAt _ x x))
      rw [range_modelWithCornersEuclideanHalfSpace]
      simpa only [mem_ofPred_eq, PiLp.add_apply, hy0, zero_add] using hw
    simpa only [ContinuousLinearMap.comp_apply, proj0, EuclideanSpace.coe_proj] using
      hmin.hasFDerivWithinAt_nonneg hdπF hcone
  let ν := EuclideanSpace.single (𝕜 := ℝ) (0 : Fin (d + 1)) 1
  let a : ℝ := L ν 0
  have hfactor (w : EuclideanSpace ℝ (Fin (d + 1))) : L w 0 = a * w 0 :=
    Module.Dual.apply_eq_mul_apply_of_nonneg (EuclideanSpace.projₗ (𝕜 := ℝ) 0)
      (proj0.comp L : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] ℝ)
      (x := ν) (by simp [ν]) hnonneg w
  have ha_nonneg : 0 ≤ a := hnonneg ν (by simp [ν])
  have ha_pos : 0 < a := by
    by_contra hn
    have ha0 : a = 0 := le_antisymm (le_of_not_gt hn) ha_nonneg
    let D := f.mfderivToContinuousLinearEquiv hk x
    have hD : (D : TangentSpace I x →L[ℝ] TangentSpace I (f x)) = mfderiv I I f x :=
      f.mfderivToContinuousLinearEquiv_coe hk
    have hi : L (D.symm ν) = ν := by
      change mfderiv I I f x (D.symm ν) = ν
      rw [← hD]; exact D.apply_symm_apply ν
    have h0 := hfactor (D.symm ν)
    rw [hi, ha0, zero_mul] at h0
    simp [ν] at h0
  rw [TauCeti.isOutwardPointing_iff, TauCeti.isOutwardPointing_iff,
    and_iff_right hfx, and_iff_right hx, mfderiv_extChartAt_self, mfderiv_extChartAt_self]
  let vE : EuclideanSpace ℝ (Fin (d + 1)) := v
  change L vE 0 < 0 ↔ vE 0 < 0
  rw [hfactor vE]
  exact smul_neg_iff_of_pos_left ha_pos

/-- **Pointwise equivariance of induced boundary orientations**: at any boundary point $x \in
\partial M$, a $C^k$ ($k \ne 0$) diffeomorphism $f \in \mathrm{Diff}^k(M, N)$ preserves $(o, o')$
if and only if its boundary restriction $\partial f$ preserves $(\partial o, \partial o')$. -/
theorem isOrientationPreservingAt_restrictBoundary_iff
    (o : Orientation (𝓡∂ (d + 1)) M (Fin (d + 1)))
    (o' : Orientation (𝓡∂ (d + 1)) N (Fin (d + 1)))
    (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0)
    (x : (𝓡∂ (d + 1)).boundary M) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary N) :=
      TauCeti.isManifold_boundary N
    o.IsOrientationPreservingAt o' f x ↔
      (TauCeti.boundaryOrientation o).IsOrientationPreservingAt
        (TauCeti.boundaryOrientation o') (f.restrictBoundary hk) x := by
  intro _ _
  let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary M) :=
    TauCeti.isManifold_boundary M
  let : IsManifold (𝓡 d) k ((𝓡∂ (d + 1)).boundary N) :=
    TauCeti.isManifold_boundary N
  let v : TangentSpace (𝓡∂ (d + 1)) (x : M) := -EuclideanSpace.single 0 1
  have hv : TauCeti.IsOutwardPointing (n := d) (x : M) v := by
    refine TauCeti.isOutwardPointing_iff.mpr ⟨x.2, ?_⟩
    rw [mfderiv_extChartAt_self]
    change (-EuclideanSpace.single (𝕜 := ℝ) (0 : Fin (d + 1)) 1) 0 < 0
    simp
  have hv_f : TauCeti.IsOutwardPointing (n := d) (f x)
      (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x v) :=
    (isOutwardPointing_mfderiv_iff f hk x.2 v).mpr hv
  let D := f.mfderivToContinuousLinearEquiv hk x
  have hD : (D : TangentSpace (𝓡∂ (d + 1)) (x : M) →L[ℝ]
      TangentSpace (𝓡∂ (d + 1)) (f x)) = mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x :=
    f.mfderivToContinuousLinearEquiv_coe hk
  let Db := (f.restrictBoundary hk).mfderivToContinuousLinearEquiv hk x
  have hDb : (Db : TangentSpace (𝓡 d) x →L[ℝ]
      TangentSpace (𝓡 d) (f.restrictBoundary hk x)) =
      mfderiv (𝓡 d) (𝓡 d) (f.restrictBoundary hk) x :=
    (f.restrictBoundary hk).mfderivToContinuousLinearEquiv_coe hk
  let b : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 d) x) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  obtain ⟨b', hb'⟩ := exists_cons_boundary_basis x hv b
  let c : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 d) (f.restrictBoundary hk x)) :=
    b.map Db.toLinearEquiv
  have hbc : ∀ i, mfderiv (𝓡 d) (𝓡 d) (f.restrictBoundary hk) x (b i) = c i := by
    intro i; rw [← hDb]; rfl
  let c' : Module.Basis (Fin (d + 1)) ℝ (TangentSpace (𝓡∂ (d + 1)) (f x)) :=
    b'.map D.toLinearEquiv
  have hb'c' : ∀ i, mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x (b' i) = c' i := by
    intro i; rw [← hD]; rfl
  have hc' : ⇑c' = Fin.cons (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x v)
      (fun i ↦ mfderiv (𝓡 d) (𝓡∂ (d + 1))
        (Subtype.val : (𝓡∂ (d + 1)).boundary N → N) (f.restrictBoundary hk x) (c i)) := by
    have hvalM : MDifferentiableAt (𝓡 d) (𝓡∂ (d + 1))
        (Subtype.val : (𝓡∂ (d + 1)).boundary M → M) x :=
      ((TauCeti.isImmersion_subtypeVal_boundary (k := 1) M).contMDiff x).mdifferentiableAt
        one_ne_zero
    have hvalN : MDifferentiableAt (𝓡 d) (𝓡∂ (d + 1))
        (Subtype.val : (𝓡∂ (d + 1)).boundary N → N) (f.restrictBoundary hk x) :=
      ((TauCeti.isImmersion_subtypeVal_boundary (k := 1) N).contMDiff _).mdifferentiableAt
        one_ne_zero
    have hchain1 : mfderiv (𝓡 d) (𝓡∂ (d + 1))
        ((Subtype.val : (𝓡∂ (d + 1)).boundary N → N) ∘ f.restrictBoundary hk) x =
        (mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary N → N)
          (f.restrictBoundary hk x)).comp (mfderiv (𝓡 d) (𝓡 d) (f.restrictBoundary hk) x) :=
      mfderiv_comp x hvalN ((f.restrictBoundary hk).mdifferentiable hk x)
    have hchain2 : mfderiv (𝓡 d) (𝓡∂ (d + 1))
        (f ∘ (Subtype.val : (𝓡∂ (d + 1)).boundary M → M)) x =
        (mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x).comp
          (mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary M → M) x) :=
      mfderiv_comp x (f.mdifferentiable hk x) hvalM
    have hstep (j : Fin d) :
        mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x
          (mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary M → M) x (b j)) =
        mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary N → N)
          (f.restrictBoundary hk x) (c j) := by
      have h1_apply : mfderiv (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) f x
          (mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary M → M) x (b j)) =
          mfderiv (𝓡 d) (𝓡∂ (d + 1)) (f ∘ (Subtype.val : (𝓡∂ (d + 1)).boundary M → M)) x (b j) :=
        congrArg (fun L ↦ L (b j)) hchain2.symm
      have h2_apply : mfderiv (𝓡 d) (𝓡∂ (d + 1))
          ((Subtype.val : (𝓡∂ (d + 1)).boundary N → N) ∘ f.restrictBoundary hk) x (b j) =
          mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary N → N)
            (f.restrictBoundary hk x) (c j) := by
        have ht := congrArg (fun L ↦ L (b j)) hchain1
        change _ = mfderiv (𝓡 d) (𝓡∂ (d + 1)) (Subtype.val : (𝓡∂ (d + 1)).boundary N → N)
          (f.restrictBoundary hk x) (mfderiv (𝓡 d) (𝓡 d) (f.restrictBoundary hk) x (b j)) at ht
        rwa [hbc j] at ht
      exact h1_apply.trans h2_apply
    funext i
    rw [← hb'c' i, hb']
    exact Fin.cases rfl hstep i
  have h1 := Orientation.isOrientationPreservingAt_iff_of_basis (o := o) (o' := o')
    (f := ⇑f) b' c' hb'c'
  have h2 := Orientation.isOrientationPreservingAt_iff_of_basis
    (o := TauCeti.boundaryOrientation o) (o' := TauCeti.boundaryOrientation o')
    (f := ⇑(f.restrictBoundary hk)) b c hbc
  have h3 := TauCeti.boundaryOrientation_spec o x hv b b' hb'
  have h4 := TauCeti.boundaryOrientation_spec o' (f.restrictBoundary hk x) hv_f c c' hc'
  exact h1.trans ((iff_congr h3.symm h4.symm).trans h2.symm)

/-- Pointwise orientation reversal at $x \in \partial M$ is likewise equivalent to orientation
reversal of the boundary restriction $\partial f$ at $x$. -/
theorem isOrientationReversingAt_restrictBoundary_iff
    (o : Orientation (𝓡∂ (d + 1)) M (Fin (d + 1)))
    (o' : Orientation (𝓡∂ (d + 1)) N (Fin (d + 1)))
    (f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N) (hk : k ≠ 0)
    (x : (𝓡∂ (d + 1)).boundary M) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary N) :=
      TauCeti.isManifold_boundary N
    o.IsOrientationReversingAt o' f x ↔
      (TauCeti.boundaryOrientation o).IsOrientationReversingAt
        (TauCeti.boundaryOrientation o') (f.restrictBoundary hk) x := by
  intro _ _
  have h := isOrientationPreservingAt_restrictBoundary_iff o (-o') f hk x
  simpa only [Orientation.isOrientationPreservingAt_neg_right, TauCeti.boundaryOrientation_neg]
    using h

/-- If $f \in \mathrm{Diff}^k(M, N)$ is globally orientation-preserving for $(o, o')$, then its
boundary restriction $\partial f \in \mathrm{Diff}^k(\partial M, \partial N)$ is globally
orientation-preserving for $(\partial o, \partial o')$. -/
theorem IsOrientationPreserving.restrictBoundary
    {o : Orientation (𝓡∂ (d + 1)) M (Fin (d + 1))}
    {o' : Orientation (𝓡∂ (d + 1)) N (Fin (d + 1))}
    {f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N}
    (hf : IsOrientationPreserving o o' f) (hk : k ≠ 0) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary N) :=
      TauCeti.isManifold_boundary N
    IsOrientationPreserving (TauCeti.boundaryOrientation o)
      (TauCeti.boundaryOrientation o') (f.restrictBoundary hk) := by
  intro _ _
  rw [isOrientationPreserving_iff]
  intro x
  exact (isOrientationPreservingAt_restrictBoundary_iff o o' f hk x).mp
    (isOrientationPreserving_iff.mp hf x)

/-- If $f \in \mathrm{Diff}^k(M, N)$ is globally orientation-reversing for $(o, o')$, then its
boundary restriction $\partial f \in \mathrm{Diff}^k(\partial M, \partial N)$ is globally
orientation-reversing for $(\partial o, \partial o')$. -/
theorem IsOrientationReversing.restrictBoundary
    {o : Orientation (𝓡∂ (d + 1)) M (Fin (d + 1))}
    {o' : Orientation (𝓡∂ (d + 1)) N (Fin (d + 1))}
    {f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ N}
    (hf : IsOrientationReversing o o' f) (hk : k ≠ 0) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary N) :=
      TauCeti.isManifold_boundary N
    IsOrientationReversing (TauCeti.boundaryOrientation o)
      (TauCeti.boundaryOrientation o') (f.restrictBoundary hk) := by
  intro _ _
  rw [isOrientationReversing_iff]
  intro x
  exact (isOrientationReversingAt_restrictBoundary_iff o o' f hk x).mp
    (isOrientationReversing_iff.mp hf x)

/-- Boundary restriction maps elements of $\mathrm{Diff}_+^k(M, o)$ into
$\mathrm{Diff}_+^k(\partial M, \partial o)$. -/
theorem mem_orientationPreservingSubgroup_restrictBoundary
    (o : Orientation (𝓡∂ (d + 1)) M (Fin (d + 1))) (hk : k ≠ 0)
    {f : M ≃ₘ^k⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ M}
    (hf : f ∈ orientationPreservingSubgroup hk o) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    f.restrictBoundary hk ∈
      orientationPreservingSubgroup hk (TauCeti.boundaryOrientation o) := by
  intro _
  rw [mem_orientationPreservingSubgroup_iff, ← isOrientationPreserving_iff] at hf ⊢
  exact hf.restrictBoundary hk

/-- The boundary restriction homomorphism $\mathrm{res}_{\partial M}$ sends the
orientation-preserving subgroup $\mathrm{Diff}_+^k(M, o)$ into
$\mathrm{Diff}_+^k(\partial M, \partial o)$. -/
theorem map_orientationPreservingSubgroup_restrictBoundaryHom_le
    (o : Orientation (𝓡∂ (d + 1)) M (Fin (d + 1))) (hk : k ≠ 0) :
    let : IsManifold (𝓡 d) 1 ((𝓡∂ (d + 1)).boundary M) :=
      TauCeti.isManifold_boundary M
    (orientationPreservingSubgroup hk o).map (restrictBoundaryHom M hk) ≤
      orientationPreservingSubgroup hk (TauCeti.boundaryOrientation o) := by
  intro _
  rintro _ ⟨f, hf, rfl⟩
  exact mem_orientationPreservingSubgroup_restrictBoundary o hk hf

end BoundaryOrientation

/-! ### Explicit separation witnesses on the closed unit interval `[0, 1]` -/

section UnitIntervalWitnesses

open Real

/-- Successor-dimension alias of `instIccChartedSpace` so that $(0 + 1)$-dimensional boundary
restriction typeclass search resolves canonically on `Set.Icc a b`. -/
@[expose, instance_reducible]
noncomputable def instChartedSpaceIccZeroSucc (a b : ℝ) [Fact (a < b)] :
    ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc a b) :=
  instIccChartedSpace a b

attribute [local instance] instChartedSpaceIccZeroSucc

/-- Successor-dimension alias of `instIsManifoldIcc` for $(0 + 1)$-dimensional boundary
restriction on `Set.Icc a b`. -/
theorem isManifold_Icc_zero_succ (a b : ℝ) [Fact (a < b)] {n : ℕ∞ω} :
    let : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Icc a b) :=
      instChartedSpaceIccZeroSucc a b
    IsManifold (𝓡∂ (0 + 1)) n (Icc a b) :=
  instIsManifoldIcc a b

attribute [local instance] isManifold_Icc_zero_succ

/-- Reflection $r(t) = 1 - t$ on $[0, 1]$ as a $C^n$ self-diffeomorphism of the manifold with
boundary `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIntervalFlip (n : ℕ∞ω) :
    Icc (0 : ℝ) 1 ≃ₘ^n⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  contMDiff_toFun := unitInterval.contMDiff_symm
  contMDiff_invFun := unitInterval.contMDiff_symm

/-- Explicit underlying map of `Diffeomorph.unitIntervalFlip`. -/
theorem unitIntervalFlip_def (n : ℕ∞ω) (t : Icc (0 : ℝ) 1) :
    unitIntervalFlip n t = unitInterval.symm t := (rfl)

/-- Real-coordinate evaluation of `Diffeomorph.unitIntervalFlip` is $t \mapsto 1 - t$. -/
@[simp, grind =]
theorem coe_unitIntervalFlip_apply (n : ℕ∞ω) (t : Icc (0 : ℝ) 1) :
    (unitIntervalFlip n t : ℝ) = 1 - (t : ℝ) := (rfl)

/-- `Diffeomorph.unitIntervalFlip` is its own inverse. -/
@[simp, grind =]
theorem unitIntervalFlip_symm (n : ℕ∞ω) :
    (unitIntervalFlip n).symm = unitIntervalFlip n := (rfl)

/-- `Diffeomorph.unitIntervalFlip` is an involution in the self-diffeomorphism group of $[0, 1]$. -/
@[simp]
theorem unitIntervalFlip_mul_self (n : ℕ∞ω) :
    unitIntervalFlip n * unitIntervalFlip n = 1 := by
  exact Diffeomorph.ext unitInterval.symm_symm

/-- On $[0, 1]$, the reflection $r(t) = 1 - t$ has nontrivial boundary restriction
$\mathrm{res}_{\partial[0, 1]}(r) \ne 1$, exchanging the two boundary points $0$ and $1$. -/
theorem restrictBoundaryHom_unitIntervalFlip_ne_one {k : ℕ∞ω} (hk : k ≠ 0) :
    restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk (unitIntervalFlip k) ≠ 1 := by
  intro h
  have hbot : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ (0 + 1)).boundary (Icc (0 : ℝ) 1) :=
    Icc_isBoundaryPoint_bot (x := (0 : ℝ)) (y := 1)
  have hev : (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk (unitIntervalFlip k) ⟨⊥, hbot⟩ :
      Icc (0 : ℝ) 1) = ⊥ :=
    congrArg (fun g ↦ (g ⟨⊥, hbot⟩ : Icc (0 : ℝ) 1)) h
  rw [restrictBoundaryHom_apply, coe_restrictBoundary_apply] at hev
  have hreal : (unitIntervalFlip k ⊥ : ℝ) = (⊥ : Icc (0 : ℝ) 1) := congrArg Subtype.val hev
  rw [coe_unitIntervalFlip_apply, Set.Icc.coe_bot] at hreal
  norm_num at hreal

/-- Reflection $r(t) = 1 - t$ does not belong to $\ker(\mathrm{res}_{\partial[0, 1]})$. -/
theorem unitIntervalFlip_notMem_ker_restrictBoundaryHom {k : ℕ∞ω} (hk : k ≠ 0) :
    unitIntervalFlip k ∉ (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk).ker := by
  rw [MonoidHom.mem_ker]; exact restrictBoundaryHom_unitIntervalFlip_ne_one hk

private noncomputable def sinPerturbFun (t : ℝ) : ℝ :=
  t + (1 / (16 * Real.pi)) * Real.sin (2 * Real.pi * t)

private lemma contDiff_sinPerturbFun {n : ℕ∞ω} : ContDiff ℝ n sinPerturbFun := by
  change ContDiff ℝ n (fun t ↦ t + (1 / (16 * Real.pi)) * Real.sin (2 * Real.pi * t))
  fun_prop

private lemma sinPerturbFun_add_one (t : ℝ) : sinPerturbFun (t + 1) = sinPerturbFun t + 1 := by
  simp only [sinPerturbFun, mul_add, mul_one, Real.sin_add_two_pi]; ring

private lemma hasDerivAt_sinPerturbFun (t : ℝ) :
    HasDerivAt sinPerturbFun (1 + (1 / 8) * Real.cos (2 * Real.pi * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi * 1) t :=
    (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi * 1)) t :=
    (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h1
  refine ((hasDerivAt_id t).add (h2.const_mul (1 / (16 * Real.pi)))).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma deriv_sinPerturbFun_pos (t : ℝ) :
    0 < 1 + (1 / 8 : ℝ) * Real.cos (2 * Real.pi * t) := by
  linarith [Real.neg_one_le_cos (2 * Real.pi * t)]

private lemma strictMono_sinPerturbFun : StrictMono sinPerturbFun :=
  strictMono_of_hasDerivAt_pos hasDerivAt_sinPerturbFun deriv_sinPerturbFun_pos

private lemma sinPerturbFun_zero : sinPerturbFun 0 = 0 := by simp [sinPerturbFun]

private lemma sinPerturbFun_one : sinPerturbFun 1 = 1 := by simp [sinPerturbFun]

private lemma sinPerturbFun_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sinPerturbFun t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← sinPerturbFun_zero]; exact strictMono_sinPerturbFun.monotone ht.1
  · rw [← sinPerturbFun_one]; exact strictMono_sinPerturbFun.monotone ht.2

private noncomputable def sinPerturbHomeomorph : ℝ ≃ₜ ℝ := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hs := Classical.choose_spec (AddCircle.exists_lift_inverse (T := 1)
    hasDerivAt_sinPerturbFun sinPerturbFun_add_one deriv_sinPerturbFun_pos)
  exact
    { toFun := sinPerturbFun
      invFun := Classical.choose (AddCircle.exists_lift_inverse (T := 1)
        hasDerivAt_sinPerturbFun sinPerturbFun_add_one deriv_sinPerturbFun_pos)
      left_inv := hs.1
      right_inv := hs.2.1
      continuous_toFun := (contDiff_sinPerturbFun (n := ∞)).continuous
      continuous_invFun := continuous_iff_continuousAt.mpr fun y ↦ (hs.2.2.2 y).continuousAt }

private lemma sinPerturbHomeomorph_apply (x : ℝ) : sinPerturbHomeomorph x = sinPerturbFun x := rfl

private lemma contDiff_sinPerturbHomeomorph_symm {n : ℕ∞ω} :
    ContDiff ℝ n sinPerturbHomeomorph.symm := by
  refine sinPerturbHomeomorph.contDiff_symm
    (f₀' := fun x ↦ (LinearEquiv.smulOfNeZero ℝ ℝ
      (1 + (1 / 8 : ℝ) * Real.cos (2 * Real.pi * x))
      (deriv_sinPerturbFun_pos x).ne').toContinuousLinearEquiv)
    (fun x ↦ ?_) contDiff_sinPerturbFun
  refine (hasDerivAt_sinPerturbFun x).hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext_ring
  simp [ContinuousLinearMap.toSpanSingleton_apply]

private lemma sinPerturbHomeomorph_symm_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sinPerturbHomeomorph.symm s ∈ Icc (0 : ℝ) 1 := by
  have h0 : sinPerturbHomeomorph.symm 0 = 0 := by
    have h := sinPerturbHomeomorph.symm_apply_apply 0
    rwa [sinPerturbHomeomorph_apply, sinPerturbFun_zero] at h
  have h1 : sinPerturbHomeomorph.symm 1 = 1 := by
    have h := sinPerturbHomeomorph.symm_apply_apply 1
    rwa [sinPerturbHomeomorph_apply, sinPerturbFun_one] at h
  have hmono : Monotone sinPerturbHomeomorph.symm := fun a b hab ↦ by
    by_contra hlt
    push Not at hlt
    have hlt' := strictMono_sinPerturbFun hlt
    have ha : sinPerturbFun (sinPerturbHomeomorph.symm a) = a :=
      sinPerturbHomeomorph.apply_symm_apply a
    have hb : sinPerturbFun (sinPerturbHomeomorph.symm b) = b :=
      sinPerturbHomeomorph.apply_symm_apply b
    linarith
  refine ⟨?_, ?_⟩
  · rw [← h0]; exact hmono hs.1
  · rw [← h1]; exact hmono hs.2

private lemma exists_unitIntervalSinPerturb (n : ℕ∞ω) :
    ∃ h : Icc (0 : ℝ) 1 ≃ₘ^n⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1,
      ∀ t : Icc (0 : ℝ) 1,
        (h t : ℝ) = (t : ℝ) + (1 / (16 * Real.pi)) * Real.sin (2 * Real.pi * (t : ℝ)) := by
  refine ⟨{
    toFun := fun t ↦ ⟨sinPerturbFun t.1, sinPerturbFun_mem_Icc t.2⟩
    invFun := fun s ↦ ⟨sinPerturbHomeomorph.symm s.1, sinPerturbHomeomorph_symm_mem_Icc s.2⟩
    left_inv := fun t ↦ Subtype.ext (sinPerturbHomeomorph.symm_apply_apply t.1)
    right_inv := fun s ↦ Subtype.ext (sinPerturbHomeomorph.apply_symm_apply s.1)
    contMDiff_toFun := contMDiff_iff_comp_subtypeVal_Icc.mpr
      ⟨((contDiff_sinPerturbFun (n := ∞)).continuous.comp continuous_subtype_val).subtype_mk _,
        contDiff_sinPerturbFun.contMDiff.comp contMDiff_subtypeVal_Icc⟩
    contMDiff_invFun := contMDiff_iff_comp_subtypeVal_Icc.mpr
      ⟨(sinPerturbHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _,
        contDiff_sinPerturbHomeomorph_symm.contMDiff.comp contMDiff_subtypeVal_Icc⟩ },
    fun _ ↦ rfl⟩

/-- Smooth interior perturbation $h(t) = t + \frac{1}{16\pi}\sin(2\pi t)$ on $[0, 1]$ as a $C^n$
self-diffeomorphism of `Set.Icc (0 : ℝ) 1` fixing both endpoints $\{0, 1\}$ while moving $1/4$. -/
noncomputable def unitIntervalSinPerturb (n : ℕ∞ω) :
    Icc (0 : ℝ) 1 ≃ₘ^n⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
  Classical.choose (exists_unitIntervalSinPerturb n)

/-- Explicit real-coordinate formula for `Diffeomorph.unitIntervalSinPerturb`. -/
@[simp, grind =]
theorem coe_unitIntervalSinPerturb_apply (n : ℕ∞ω) (t : Icc (0 : ℝ) 1) :
    (unitIntervalSinPerturb n t : ℝ) =
      (t : ℝ) + (1 / (16 * Real.pi)) * Real.sin (2 * Real.pi * (t : ℝ)) :=
  Classical.choose_spec (exists_unitIntervalSinPerturb n) t

/-- `unitIntervalSinPerturb n` fixes the intrinsic boundary $\partial[0, 1] = \{0, 1\}$
pointwise. -/
theorem unitIntervalSinPerturb_mem_fixingSubgroup_boundary (n : ℕ∞ω) :
    unitIntervalSinPerturb n ∈ fixingSubgroup ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) := by
  rw [mem_fixingSubgroup_iff, boundary_Icc]
  rintro x (rfl | rfl) <;> exact Subtype.ext (by simp)

/-- `unitIntervalSinPerturb k` lies in $\ker(\mathrm{res}_{\partial[0, 1]})$ for every
$k \ne 0$. -/
theorem unitIntervalSinPerturb_mem_ker_restrictBoundaryHom {k : ℕ∞ω} (hk : k ≠ 0) :
    unitIntervalSinPerturb k ∈ (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk).ker := by
  rw [ker_restrictBoundaryHom hk]; exact unitIntervalSinPerturb_mem_fixingSubgroup_boundary k

/-- `unitIntervalSinPerturb n` moves the interior point $1/4 \in [0, 1]$. -/
theorem unitIntervalSinPerturb_apply_quarter_ne (n : ℕ∞ω) :
    unitIntervalSinPerturb n ⟨1 / 4, by norm_num⟩ ≠ ⟨1 / 4, by norm_num⟩ := by
  intro h
  have hval : (unitIntervalSinPerturb n ⟨1 / 4, by norm_num⟩ : ℝ) = 1 / 4 :=
    congrArg Subtype.val h
  rw [coe_unitIntervalSinPerturb_apply] at hval
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]
    exact Real.sin_pi_div_two
  rw [hsin, mul_one] at hval
  have hpos : 0 < 1 / (16 * Real.pi) := by positivity
  linarith

/-- `unitIntervalSinPerturb n` is not the identity diffeomorphism on $[0, 1]$. -/
theorem unitIntervalSinPerturb_ne_one (n : ℕ∞ω) :
    unitIntervalSinPerturb n ≠ 1 := by
  intro h
  exact unitIntervalSinPerturb_apply_quarter_ne n (congrArg (· ⟨1 / 4, by norm_num⟩) h)

/-- For every $k \ne 0$, the kernel $\ker(\mathrm{res}_{\partial[0, 1]})$ on `[0, 1]` is a
nontrivial group. -/
theorem nontrivial_ker_restrictBoundaryHom_unitInterval {k : ℕ∞ω} (hk : k ≠ 0) :
    Nontrivial (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk).ker :=
  ⟨⟨unitIntervalSinPerturb k, unitIntervalSinPerturb_mem_ker_restrictBoundaryHom hk⟩, 1,
    fun h ↦ unitIntervalSinPerturb_ne_one k (congrArg Subtype.val h)⟩

/-- On $[0, 1]$ at smoothness $k = \infty$, the kernel of `restrictBoundaryHom` is nontrivial as a
scoped typeclass instance. -/
scoped instance instNontrivialKerRestrictBoundaryHomUnitInterval :
    Nontrivial (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) (by simp : (∞ : ℕ∞ω) ≠ 0)).ker :=
  nontrivial_ker_restrictBoundaryHom_unitInterval (by simp)

/-- For every $k \ne 0$, $\{1\} \subsetneq \ker(\mathrm{res}_{\partial[0, 1]})$. -/
theorem ker_restrictBoundaryHom_unitInterval_ne_bot {k : ℕ∞ω} (hk : k ≠ 0) :
    (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk).ker ≠ ⊥ := by
  intro h
  have hmem := unitIntervalSinPerturb_mem_ker_restrictBoundaryHom hk
  rw [h, Subgroup.mem_bot] at hmem
  exact unitIntervalSinPerturb_ne_one k hmem

/-- For every $k \ne 0$, $\ker(\mathrm{res}_{\partial[0, 1]}) \subsetneq
\mathrm{Diff}^k([0, 1])$. -/
theorem ker_restrictBoundaryHom_unitInterval_ne_top {k : ℕ∞ω} (hk : k ≠ 0) :
    (restrictBoundaryHom (d := 0) (Icc (0 : ℝ) 1) hk).ker ≠ ⊤ := by
  intro h
  exact unitIntervalFlip_notMem_ker_restrictBoundaryHom hk (h.symm ▸ Subgroup.mem_top _)

end UnitIntervalWitnesses

end Diffeomorph
