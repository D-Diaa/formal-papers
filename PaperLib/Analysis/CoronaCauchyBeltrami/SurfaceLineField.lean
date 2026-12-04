module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.SurfaceFlatMetric
import PaperLib.Analysis.CoronaCauchyBeltrami.SurfacePoincareHopf
import PaperLib.Analysis.CoronaCauchyBeltrami.SurfaceVectorField
import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Orientation.Atlas
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth Surface Tangent Line Fields and the Poincaré–Hopf Obstruction

This module formalizes continuous tangent line fields, transverse tangent line splittings, the flat
Euclidean $2$-torus $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$, rational singular-homology
surface Euler characteristics, base cases under standard Lean axioms and hypothesis-sharpness
counterexamples, and
the canonical Poincaré–Hopf tangent line-field obstruction megatheorem with its unconditional
`@[megatheorem_corollary]` consequences,

1. **Continuous tangent line fields and transverse splittings**
   (`Manifold.riemannianOrthProj`, `Manifold.ContinuousSubbundleOn`,
   `Manifold.IsContinuousLineField`, `Manifold.IsContinuousLineSplitting`,
   `Manifold.AdmitsContinuousLineField`, `Manifold.AdmitsContinuousLineSplitting`): fiberwise
   orthogonal projections onto rank-$1$ tangent subbundles, Grassmannian continuity in
   $\mathrm{Hom}(TM, TM)$, and transverse line splittings $TM = L_1 \oplus L_2$.
2. **Flat $2$-torus, Euler characteristics, base cases, and hypothesis sharpness**
   (`Manifold.integerLattice`, `Manifold.EuclideanTorus`, `Manifold.orientable_euclideanTorus2`,
   `Manifold.flatTorusMetric`, `Manifold.admitsContinuousLineSplitting_euclideanTorus2`,
   `Manifold.exists_not_admitsContinuousLineField`, `Manifold.surfaceEulerChar`,
   `Manifold.surfaceEulerChar_metricSphere2`, `Manifold.surfaceEulerChar_euclideanTorus2`,
   `Manifold.surfaceEulerChar_euclideanSpace_fin_two`,
   `Manifold.admitsContinuousLineField_euclideanSpace_fin_two`,
   `Manifold.poincareHopf_baseCase_euclideanTorus2`,
   `Manifold.poincareHopf_baseCase_euclideanTorus2_splitting`,
   `Manifold.poincareHopf_sharpness_noncompact_euclideanSpace2`,
   `Manifold.poincareHopf_sharpness_disconnected_euclideanTorus2_sum`): proved in Lean with standard
   axioms, computations
   $\chi(S^2) = 2$, $\chi(\mathbb{T}^2) = 0$, $\chi(\mathbb{R}^2) = 1$, complete $\mathbb{T}^2$
   base cases, and sharpness counterexamples showing that dropping compactness ($\mathbb{R}^2$) or
   connectedness ($\mathbb{T}^2 \sqcup \mathbb{T}^2$) invalidates the Poincaré–Hopf conclusion.
3. **Poincaré–Hopf surface line-field obstruction megatheorem and corollaries**
   (`Manifold.PoincareHopfSurfaceLineFieldObstruction`,
   `Manifold.poincareHopf_surface_lineField_obstruction`,
   `Manifold.poincareHopfSurfaceLineFieldObstruction`,
   `Manifold.admitsContinuousLineField_iff_surfaceEulerChar_eq_zero`,
   `Manifold.not_admitsContinuousLineField_of_surfaceEulerChar_ne_zero`,
   `Manifold.not_admitsContinuousLineField_metricSphere2`,
   `Manifold.surfaceEulerChar_eq_zero_of_admitsContinuousLineSplitting`,
   `Manifold.nonempty_diffeomorph_torus_of_admitsContinuousLineSplitting`,
   `Manifold.nonempty_homeomorph_torus_of_admitsContinuousLineSplitting`): the canonical
   Poincaré–Hopf + closed-surface classification pillar together with both conditional (Lean with
   standard axioms)
   and unconditional `@[megatheorem_corollary]` consequences.

## Main declarations

- `Manifold.riemannianOrthProj`, `Manifold.ContinuousSubbundleOn`,
  `Manifold.IsContinuousLineField`, `Manifold.IsContinuousLineSplitting`,
  `Manifold.AdmitsContinuousLineField`, `Manifold.AdmitsContinuousLineSplitting`.
- `Manifold.integerLattice`, `Manifold.EuclideanTorus`, `Manifold.orientable_euclideanTorus2`,
  `Manifold.torusTangentEquiv`, `Manifold.euclideanInnerCLM`, `Manifold.flatTorusMetric`,
  `Manifold.exists_isContinuousLineSplitting_euclideanTorus2`,
  `Manifold.admitsContinuousLineSplitting_euclideanTorus2`,
  `Manifold.exists_not_admitsContinuousLineField`.
- `Manifold.surfaceEulerChar`, `Manifold.PoincareHopfSurfaceLineFieldObstruction`,
  `Manifold.surfaceEulerChar_metricSphere2`, `Manifold.surfaceEulerChar_euclideanTorus2`,
  `Manifold.surfaceEulerChar_euclideanSpace_fin_two`,
  `Manifold.admitsContinuousLineField_euclideanSpace_fin_two`,
  `Manifold.poincareHopf_baseCase_euclideanTorus2`,
  `Manifold.poincareHopf_baseCase_euclideanTorus2_splitting`,
  `Manifold.poincareHopf_sharpness_noncompact_euclideanSpace2`,
  `Manifold.poincareHopf_sharpness_disconnected_euclideanTorus2_sum`.
- `Manifold.poincareHopf_surface_lineField_obstruction`,
  `Manifold.poincareHopfSurfaceLineFieldObstruction`,
  `Manifold.admitsContinuousLineField_iff_surfaceEulerChar_eq_zero`,
  `Manifold.not_admitsContinuousLineField_of_surfaceEulerChar_ne_zero`,
  `Manifold.not_admitsContinuousLineField_metricSphere2`,
  `Manifold.surfaceEulerChar_eq_zero_of_admitsContinuousLineSplitting`,
  `Manifold.nonempty_diffeomorph_torus_of_admitsContinuousLineSplitting`,
  `Manifold.nonempty_homeomorph_torus_of_admitsContinuousLineSplitting`.
-/

@[expose] public section

namespace Manifold

section SurfaceLineFieldDefs

open Bundle ContinuousLinearMap Filter Function Metric Module Set Topology
open scoped Bundle ContDiff Manifold

section SmoothSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- Fiberwise $g$-orthogonal projection $P_W : T_x M \toL[\mathbb{R}] T_x M$ onto $W \le T_x M$. -/
noncomputable def riemannianOrthProj
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    {x : M} (W : Submodule ℝ (TangentSpace (𝓡 2) x)) :
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
  W.starProjection

/-- Definitional unfolding of `Manifold.riemannianOrthProj`. -/
lemma riemannianOrthProj_def
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    {x : M} (W : Submodule ℝ (TangentSpace (𝓡 2) x)) :
    riemannianOrthProj g W =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 2) y) :=
         ⟨g.toRiemannianMetric⟩
       have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
         Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
       W.starProjection) := rfl

/-- Grassmannian continuity of $L_x \le T_x M$ on $s \subseteq M$: $x \mapsto P_{L_x}$ is
continuous on $s$ as a section of $\mathrm{Hom}(TM, TM)$. -/
def ContinuousSubbundleOn
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x))
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (s : Set M) : Prop :=
  ContinuousOn
    (fun x : M ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (E := fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y)
      x (riemannianOrthProj g (L x))) s

/-- Characterization of `Manifold.ContinuousSubbundleOn` by continuity of orthogonal projections. -/
@[simp, grind =]
lemma continuousSubbundleOn_iff
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x))
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (s : Set M) :
    ContinuousSubbundleOn L g s ↔
      ContinuousOn
        (fun x : M ↦
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
            (E := fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y)
            x (riemannianOrthProj g (L x))) s := Iff.rfl

/-- A family $L_x \le T_x M$ is a *continuous tangent line field* if $L$ is Grassmannian-continuous
on `Set.univ` and every fiber $L_x$ has real dimension $1$. -/
def IsContinuousLineField
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) : Prop :=
  ContinuousSubbundleOn L g Set.univ ∧ ∀ x : M, Module.finrank ℝ (L x) = 1

/-- Characterization of `Manifold.IsContinuousLineField`. -/
@[simp, grind =]
lemma isContinuousLineField_iff
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) :
    IsContinuousLineField g L ↔
      ContinuousSubbundleOn L g Set.univ ∧ ∀ x : M, Module.finrank ℝ (L x) = 1 := Iff.rfl

/-- A pair $(L_1, L_2)$ is a *continuous transverse line splitting* if both are continuous tangent
line fields and $T_x M = L_{1,x} \oplus L_{2,x}$ (`IsCompl`) everywhere. -/
def IsContinuousLineSplitting
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (L₁ L₂ : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) : Prop :=
  IsContinuousLineField g L₁ ∧ IsContinuousLineField g L₂ ∧
    ∀ x : M, IsCompl (L₁ x) (L₂ x)

/-- Characterization of `Manifold.IsContinuousLineSplitting`. -/
@[simp, grind =]
lemma isContinuousLineSplitting_iff
    (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y))
    (L₁ L₂ : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)) :
    IsContinuousLineSplitting g L₁ L₂ ↔
      IsContinuousLineField g L₁ ∧ IsContinuousLineField g L₂ ∧
        ∀ x : M, IsCompl (L₁ x) (L₂ x) := Iff.rfl

/-- First-factor projection of `IsContinuousLineSplitting`. -/
theorem IsContinuousLineSplitting.isContinuousLineField_left
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y)}
    {L₁ L₂ : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)}
    (h : IsContinuousLineSplitting g L₁ L₂) : IsContinuousLineField g L₁ := h.1

/-- Second-factor projection of `IsContinuousLineSplitting`. -/
theorem IsContinuousLineSplitting.isContinuousLineField_right
    {g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun y : M ↦ TangentSpace (𝓡 2) y)}
    {L₁ L₂ : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)}
    (h : IsContinuousLineSplitting g L₁ L₂) : IsContinuousLineField g L₂ := h.2.1

end SmoothSurface

/-- A charted surface $M$ *admits a continuous tangent line field* if $M$ is a boundaryless
$C^\infty$ manifold carrying a smooth Riemannian metric and a continuous tangent line field. -/
def AdmitsContinuousLineField (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] : Prop :=
  ∃ hM : IsManifold (𝓡 2) ∞ M,
    let _ := hM
    ∃ (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun y : M ↦ TangentSpace (𝓡 2) y))
      (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)),
      IsContinuousLineField g L

/-- Characterization of `Manifold.AdmitsContinuousLineField`. -/
@[simp, grind =]
lemma admitsContinuousLineField_iff (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] :
    AdmitsContinuousLineField M ↔
      ∃ hM : IsManifold (𝓡 2) ∞ M,
        let _ := hM
        ∃ (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
            (fun y : M ↦ TangentSpace (𝓡 2) y))
          (L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)),
          IsContinuousLineField g L := Iff.rfl

/-- A charted surface $M$ *admits a continuous transverse line splitting* if $M$ is a boundaryless
$C^\infty$ manifold carrying a smooth Riemannian metric and a continuous transverse line
splitting. -/
def AdmitsContinuousLineSplitting (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] : Prop :=
  ∃ hM : IsManifold (𝓡 2) ∞ M,
    let _ := hM
    ∃ (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun y : M ↦ TangentSpace (𝓡 2) y))
      (L₁ L₂ : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)),
      IsContinuousLineSplitting g L₁ L₂

/-- Characterization of `Manifold.AdmitsContinuousLineSplitting`. -/
@[simp, grind =]
lemma admitsContinuousLineSplitting_iff (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] :
    AdmitsContinuousLineSplitting M ↔
      ∃ hM : IsManifold (𝓡 2) ∞ M,
        let _ := hM
        ∃ (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
            (fun y : M ↦ TangentSpace (𝓡 2) y))
          (L₁ L₂ : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x)),
          IsContinuousLineSplitting g L₁ L₂ := Iff.rfl

/-- Every continuous transverse line splitting furnishes a continuous tangent line field. -/
theorem AdmitsContinuousLineSplitting.admitsContinuousLineField {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    (h : AdmitsContinuousLineSplitting M) : AdmitsContinuousLineField M := by
  obtain ⟨hM, g, L₁, _, hsplit⟩ := h
  let _ := hM
  exact ⟨hM, g, L₁, hsplit.isContinuousLineField_left⟩

end SurfaceLineFieldDefs

section FlatTorusAndPoincareHopf

open Bundle ContinuousLinearMap Filter Function Metric Module Set Topology
open scoped Bundle ContDiff Manifold

/-- Standard integer lattice $\mathbb{Z}^n \subset \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

/-- Definitional unfolding of `Manifold.integerLattice`. -/
lemma integerLattice_def (n : ℕ) :
    integerLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) :=
  rfl

/-- Discrete subspace topology on `integerLattice n`. -/
instance instDiscreteTopologyIntegerLattice (n : ℕ) : DiscreteTopology (integerLattice n) :=
  inferInstanceAs
    (DiscreteTopology
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))

/-- Full-rank $\mathbb{Z}$-lattice instance on `integerLattice n`. -/
instance instIsZLatticeIntegerLattice (n : ℕ) : IsZLattice ℝ (integerLattice n) :=
  inferInstanceAs
    (IsZLattice ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))

/-- Coordinatewise characterization of membership in `Manifold.integerLattice`. -/
@[simp, grind =]
lemma mem_integerLattice_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ integerLattice n ↔ ∀ i : Fin n, ∃ k : ℤ, v i = (k : ℝ) := by
  rw [integerLattice_def, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  exact forall_congr' fun i ↦ by
    simp [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Set.mem_range,
      eq_comm]

/-- The flat $n$-torus $\mathbb{T}^n = \mathbb{R}^n / \mathbb{Z}^n$ realized as the `TauCeti`
translation orbit space
`AddAction.orbitRel.Quotient (integerLattice n) (EuclideanSpace ℝ (Fin n))`, inheriting compact
Hausdorff second-countable topology and $C^\infty$ Lie group structure. -/
abbrev EuclideanTorus (n : ℕ) : Type :=
  AddAction.orbitRel.Quotient (integerLattice n) (EuclideanSpace ℝ (Fin n))

/-- Nontriviality of the flat $2$-torus $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
instance instNontrivialEuclideanTorus2 : Nontrivial (EuclideanTorus 2) := by
  refine ⟨⟨_root_.Quotient.mk _ ((1 / 2 : ℝ) • EuclideanSpace.single 0 1), 0, ?_⟩⟩
  intro h
  rw [(integerLattice 2).orbitRelQuotient_mk_eq_zero_iff, mem_integerLattice_iff] at h
  obtain ⟨k, hk⟩ := h 0
  have hev : (((1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))).ofLp 0) =
      1 / 2 := by simp [EuclideanSpace.single]
  rw [hev] at hk
  have hk2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have hk2' : (1 : ℤ) = 2 * k := Int.cast_injective hk2
  omega

private lemma eventuallyEq_add_of_mem_atlas_torus {n : ℕ}
    {e₁ e₂ : OpenPartialHomeomorph (EuclideanTorus n) (EuclideanSpace ℝ (Fin n))}
    (he₁ : e₁ ∈ atlas (EuclideanSpace ℝ (Fin n)) (EuclideanTorus n))
    (he₂ : e₂ ∈ atlas (EuclideanSpace ℝ (Fin n)) (EuclideanTorus n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (e₁.symm ≫ₕ e₂).source) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      (⇑(e₁.symm ≫ₕ e₂) : EuclideanSpace ℝ (Fin n) → _) =ᶠ[𝓝 x]
        fun y ↦ y + v := by
  obtain ⟨s₁, z₁, hs₁_eq, hs₁⟩ := TauCeti.exists_trans_eq_of_mem_atlas_addQuotient he₁
  obtain ⟨s₂, z₂, hs₂_eq, hs₂⟩ := TauCeti.exists_trans_eq_of_mem_atlas_addQuotient he₂
  rw [chartAt_self_eq, OpenPartialHomeomorph.trans_refl] at hs₁_eq hs₂_eq
  subst hs₁_eq; subst hs₂_eq
  have hmem : ∀ y ∈ (s₁.symm ≫ₕ s₂).source,
      (s₁.symm ≫ₕ s₂) y - y ∈ integerLattice n := by
    intro y hy
    have hy₁ : y ∈ s₁.target := by simpa using hy.1
    have hy₂ : s₁.symm y ∈ s₂.source := by simpa using hy.2
    rw [← (integerLattice n).orbitRelQuotient_mk_eq_mk_iff]
    change _root_.Quotient.mk _ (s₂ (s₁.symm y)) = _root_.Quotient.mk _ y
    rw [hs₂ _ hy₂, ← hs₁ (s₁.symm y) (s₁.map_target hy₁), s₁.right_inv hy₁]
  let U := (s₁.symm ≫ₕ s₂).source
  have hU : IsOpen U := (s₁.symm ≫ₕ s₂).open_source
  let δ : U → integerLattice n := fun y ↦ ⟨(s₁.symm ≫ₕ s₂) y.1 - y.1, hmem y.1 y.2⟩
  have hδ_cont : Continuous δ :=
    Continuous.subtype_mk
      (((s₁.symm ≫ₕ s₂).continuousOn.comp_continuous continuous_subtype_val
        (fun y ↦ y.2)).sub continuous_subtype_val) _
  have hloc : ∀ᶠ y in 𝓝 (⟨x, hx⟩ : U), δ y = δ ⟨x, hx⟩ :=
    hδ_cont.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({δ ⟨x, hx⟩} : Set _)).mem_nhds rfl)
  obtain ⟨V, hV_mem, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hloc
  rw [nhds_subtype_eq_comap] at hV_mem
  obtain ⟨W, hW_nhds, hWV⟩ := hV_mem
  refine ⟨(s₁.symm ≫ₕ s₂) x - x, ?_⟩
  filter_upwards [hW_nhds, hU.mem_nhds hx] with y hyW hyU
  have hyeq := congrArg Subtype.val (hV_eq ⟨y, hyU⟩ (@hWV ⟨y, hyU⟩ hyW))
  exact (sub_eq_iff_eq_add.mp hyeq).trans (add_comm _ _)

private lemma orientable_of_atlas_eventuallyEq_add
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) 1 M]
    (htrans : ∀ {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))},
      e₁ ∈ atlas (EuclideanSpace ℝ (Fin 2)) M → e₂ ∈ atlas (EuclideanSpace ℝ (Fin 2)) M →
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ (e₁.symm ≫ₕ e₂).source →
      ∃ v : EuclideanSpace ℝ (Fin 2),
        (⇑(e₁.symm ≫ₕ e₂) : EuclideanSpace ℝ (Fin 2) → _) =ᶠ[𝓝 x] fun y ↦ y + v) :
    TauCeti.Orientable (𝓡 2) M := by
  have hgrp : HasGroupoid M (TauCeti.orientationPreservingGroupoid (𝓡 2)) := by
    refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
    rw [TauCeti.mem_orientationPreservingGroupoid_iff]
    have hdir : ∀ {a b : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))},
        a ∈ atlas _ _ → b ∈ atlas _ _ →
        TauCeti.OrientationPreservingOn (𝓡 2) (a.symm ≫ₕ b) (a.symm ≫ₕ b).source := by
      intro a b ha hb
      rw [TauCeti.orientationPreservingOn_iff]
      intro y hy
      obtain ⟨v, hev⟩ := htrans ha hb hy
      have hev' :
          (⇑(𝓡 2) ∘ ⇑(a.symm ≫ₕ b) ∘ ⇑(𝓡 2).symm) =ᶠ[𝓝 ((𝓡 2) y)]
            fun z ↦ z + v :=
        hev.mono fun z hz ↦ by simpa using hz
      have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + v)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ((𝓡 2) y) :=
        (hasFDerivAt_id _).add_const v
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, id_eq] at hd hev' ⊢
      refine ⟨(hd.congr_of_eventuallyEq hev').differentiableAt.differentiableWithinAt, ?_⟩
      rw [(hd.congr_of_eventuallyEq hev').fderiv]; simp
    exact ⟨hdir he₁ he₂, hdir he₂ he₁⟩
  exact TauCeti.Orientable.of_hasGroupoid

private lemma tangentCoordChange_eq_id_of_atlas_eventuallyEq_add
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) 1 M]
    (htrans : ∀ {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))},
      e₁ ∈ atlas (EuclideanSpace ℝ (Fin 2)) M → e₂ ∈ atlas (EuclideanSpace ℝ (Fin 2)) M →
      ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ (e₁.symm ≫ₕ e₂).source →
      ∃ v : EuclideanSpace ℝ (Fin 2),
        (⇑(e₁.symm ≫ₕ e₂) : EuclideanSpace ℝ (Fin 2) → _) =ᶠ[𝓝 x] fun y ↦ y + v)
    {q₁ q₂ q : M}
    (hq₁ : q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) q₁).source)
    (hq₂ : q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) q₂).source) :
    tangentCoordChange (𝓡 2) q₁ q₂ q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let e₁ := chartAt (EuclideanSpace ℝ (Fin 2)) q₁
  let e₂ := chartAt (EuclideanSpace ℝ (Fin 2)) q₂
  have hx : e₁ q ∈ (e₁.symm ≫ₕ e₂).source :=
    ⟨e₁.map_source hq₁, by simpa [e₁.left_inv hq₁] using hq₂⟩
  obtain ⟨v, hev⟩ := htrans (chart_mem_atlas _ q₁) (chart_mem_atlas _ q₂) hx
  let x₀ := extChartAt (𝓡 2) q₁ q
  have hev' :
      (extChartAt (𝓡 2) q₂ ∘ (extChartAt (𝓡 2) q₁).symm) =ᶠ[𝓝 x₀]
        fun z ↦ z + v :=
    hev.mono fun z hz ↦ by simpa [e₁, e₂] using hz
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x₀ :=
    (hasFDerivAt_id _).add_const v
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
    (hd.congr_of_eventuallyEq hev').fderiv]

/-- Orientability (`TauCeti.Orientable`) of the flat $2$-torus $\mathbb{T}^2$: all chart
transitions are local translations with identity Fréchet derivative of determinant $+1 > 0$. -/
theorem orientable_euclideanTorus2 : TauCeti.Orientable (𝓡 2) (EuclideanTorus 2) :=
  orientable_of_atlas_eventuallyEq_add eventuallyEq_add_of_mem_atlas_torus

private lemma tangentCoordChange_euclideanTorus2_eq_id {q₁ q₂ q : EuclideanTorus 2}
    (hq₁ : q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) q₁).source)
    (hq₂ : q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) q₂).source) :
    tangentCoordChange (𝓡 2) q₁ q₂ q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  tangentCoordChange_eq_id_of_atlas_eventuallyEq_add eventuallyEq_add_of_mem_atlas_torus hq₁ hq₂

/-- Canonical chart-trivialization equivalence $T_q \mathbb{T}^2 \simeq_L \mathbb{R}^2$. -/
noncomputable def torusTangentEquiv (q : EuclideanTorus 2) :
    TangentSpace (𝓡 2) q ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q).continuousLinearEquivAt
    ℝ q (FiberBundle.mem_baseSet_trivializationAt' q)

/-- Definitional unfolding of `Manifold.torusTangentEquiv`. -/
lemma torusTangentEquiv_def (q : EuclideanTorus 2) :
    torusTangentEquiv q =
      (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2)) q).continuousLinearEquivAt
        ℝ q (FiberBundle.mem_baseSet_trivializationAt' q) := rfl

private lemma continuousLinearEquivAt_torus_eq {q₀ q : EuclideanTorus 2}
    (hq : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2)) q₀).baseSet) :
    (trivializationAt (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2)) q₀).continuousLinearEquivAt
      ℝ q hq = torusTangentEquiv q := by
  apply ContinuousLinearEquiv.symm_bijective.injective
  apply ContinuousLinearEquiv.coe_injective
  rw [torusTangentEquiv_def, Trivialization.symm_continuousLinearEquivAt_eq',
    Trivialization.symm_continuousLinearEquivAt_eq']
  ext u
  apply (torusTangentEquiv q).injective
  have h1 : torusTangentEquiv q
      ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q₀).symmL ℝ q u) =
      u := by
    change ((torusTangentEquiv q : TangentSpace (𝓡 2) q →L[ℝ] _) _) = u
    rw [torusTangentEquiv_def, Trivialization.coe_continuousLinearEquivAt_eq',
      TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange (by simpa using hq)
        (mem_chart_source _ q),
      tangentCoordChange_euclideanTorus2_eq_id (by simpa using hq) (mem_chart_source _ q)]
    rfl
  have h2 : torusTangentEquiv q
      ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q).symmL ℝ q u) =
      u := by
    rw [← Trivialization.symm_continuousLinearEquivAt_eq _
      (FiberBundle.mem_baseSet_trivializationAt' q)]
    exact (torusTangentEquiv q).apply_symm_apply u
  exact h1.trans h2.symm

/-- Standard Euclidean inner product on $\mathbb{R}^2$ as a bilinear `ContinuousLinearMap`. -/
noncomputable def euclideanInnerCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toLinearMap := (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearMap
  cont := (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).cont

/-- Pointwise evaluation of `Manifold.euclideanInnerCLM` as the standard real inner product. -/
@[simp, grind =]
lemma euclideanInnerCLM_apply (u w : EuclideanSpace ℝ (Fin 2)) :
    euclideanInnerCLM u w = inner ℝ u w := rfl

/-- Definitional unfolding of the underlying linear map of `Manifold.euclideanInnerCLM`. -/
lemma euclideanInnerCLM_def :
    euclideanInnerCLM.toLinearMap =
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearMap := rfl

/-- Flat $C^\infty$ Riemannian metric on $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
noncomputable def flatTorusMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : EuclideanTorus 2 ↦ TangentSpace (𝓡 2) q) where
  inner q :=
    (ContinuousLinearMap.precomp ℝ (torusTangentEquiv q).toContinuousLinearMap).comp
      (euclideanInnerCLM.comp (torusTangentEquiv q).toContinuousLinearMap)
  symm q v w := real_inner_comm (torusTangentEquiv q w) (torusTangentEquiv q v)
  pos q v hv := real_inner_self_pos.mpr ((torusTangentEquiv q).map_ne_zero_iff.mpr hv)
  isVonNBounded q := by
    refine ((NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 2)) 1).image
      (torusTangentEquiv q).symm.toContinuousLinearMap).subset fun v hv ↦ ?_
    refine ⟨torusTangentEquiv q v, ?_, (torusTangentEquiv q).symm_apply_apply v⟩
    have hv' : inner ℝ (torusTangentEquiv q v) (torusTangentEquiv q v) < 1 := hv
    rw [real_inner_self_eq_norm_sq] at hv'
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (torusTangentEquiv q v)]
  contMDiff q₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    have hmem := FiberBundle.mem_baseSet_trivializationAt'
      (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2)) q₀
    have hopen :=
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q₀).open_baseSet
    refine (contMDiffAt_const (c := euclideanInnerCLM)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp only [hom_trivializationAt_apply]
    have hq₂ : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (fun x : EuclideanTorus 2 ↦
          TangentSpace (𝓡 2) x →L[ℝ] Bundle.Trivial (EuclideanTorus 2) ℝ x)
        q₀).baseSet := by simpa [hom_trivializationAt_baseSet] using hq
    rw [inCoordinates_eq hq hq₂, continuousLinearEquivAt_torus_eq hq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearEquiv.coe_coe, (torusTangentEquiv q).apply_symm_apply]
    change ((trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (fun y : EuclideanTorus 2 ↦
        TangentSpace (𝓡 2) y →L[ℝ] Bundle.Trivial (EuclideanTorus 2) ℝ y)
      q₀ ⟨q, _⟩).2) w = _
    rw [hom_trivializationAt_apply, inCoordinates_eq hq (Set.mem_univ q),
      continuousLinearEquivAt_torus_eq hq]
    simp

/-- Fiberwise inner-product evaluation of `Manifold.flatTorusMetric`. -/
lemma flatTorusMetric_def (q : EuclideanTorus 2) (v w : TangentSpace (𝓡 2) q) :
    flatTorusMetric.inner q v w = inner ℝ (torusTangentEquiv q v) (torusTangentEquiv q w) := rfl

/-- Positive `[Nontrivial]` witness: `flatTorusMetric` on $\mathbb{T}^2$ carries a continuous
transverse coordinate line splitting `IsContinuousLineSplitting`. -/
theorem exists_isContinuousLineSplitting_euclideanTorus2 :
    ∃ L₀ L₁ : ∀ q : EuclideanTorus 2, Submodule ℝ (TangentSpace (𝓡 2) q),
      IsContinuousLineSplitting flatTorusMetric L₀ L₁ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let F₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [e₀, EuclideanSpace.single] at this
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [e₁, EuclideanSpace.single] at this
  have hcompl : IsCompl F₀ F₁ := by
    refine ⟨Submodule.disjoint_def.mpr fun v hv₀ hv₁ ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩
    · obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hv₀
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hv₁
      have h0 := congrFun (congrArg WithLp.ofLp hc₁) 0
      have hc₀ : c₀ = 0 := by simpa [e₀, e₁, EuclideanSpace.single] using h0.symm
      rw [hc₀, zero_smul]
    · refine Submodule.mem_sup.mpr
        ⟨v.ofLp 0 • e₀, Submodule.mem_span_singleton.mpr ⟨v.ofLp 0, rfl⟩,
          v.ofLp 1 • e₁, Submodule.mem_span_singleton.mpr ⟨v.ofLp 1, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  let LOf (F : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (q : EuclideanTorus 2) :
      Submodule ℝ (TangentSpace (𝓡 2) q) := F.map (torusTangentEquiv q).symm.toLinearMap
  have hcont : ∀ F : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      ContinuousSubbundleOn (LOf F) flatTorusMetric Set.univ := by
    intro F
    refine Continuous.continuousOn (continuous_iff_continuousAt.mpr fun q₀ ↦ ?_)
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    simp only [hom_trivializationAt_apply]
    have hmem := FiberBundle.mem_baseSet_trivializationAt'
      (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2)) q₀
    have hopen :=
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q₀).open_baseSet
    refine (continuousAt_const : ContinuousAt (fun _ : EuclideanTorus 2 ↦ F.starProjection)
      q₀).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [inCoordinates_eq hq hq, continuousLinearEquivAt_torus_eq hq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    apply (torusTangentEquiv q).symm.injective
    rw [(torusTangentEquiv q).symm_apply_apply]
    let _ : RiemannianBundle (fun y : EuclideanTorus 2 ↦ TangentSpace (𝓡 2) y) :=
      ⟨flatTorusMetric.toRiemannianMetric⟩
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) q) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    change (torusTangentEquiv q).symm (F.starProjection u) =
      (LOf F q).starProjection ((torusTangentEquiv q).symm u)
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ⟨F.starProjection u, Submodule.coe_mem _, rfl⟩ fun z hz ↦ ?_
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    change flatTorusMetric.inner q
      ((torusTangentEquiv q).symm u - (torusTangentEquiv q).symm (F.starProjection u))
      ((torusTangentEquiv q).symm z₀) = 0
    rw [flatTorusMetric_def, map_sub, (torusTangentEquiv q).apply_symm_apply,
      (torusTangentEquiv q).apply_symm_apply, (torusTangentEquiv q).apply_symm_apply]
    exact Submodule.starProjection_inner_eq_zero u z₀ hz₀
  refine ⟨LOf F₀, LOf F₁, ⟨hcont F₀, fun q ↦ ?_⟩,
    ⟨hcont F₁, fun q ↦ ?_⟩, fun q ↦ ?_⟩
  · rw [LinearEquiv.finrank_map_eq (torusTangentEquiv q).symm.toLinearEquiv F₀]
    exact finrank_span_singleton he₀_ne
  · rw [LinearEquiv.finrank_map_eq (torusTangentEquiv q).symm.toLinearEquiv F₁]
    exact finrank_span_singleton he₁_ne
  · let e := (torusTangentEquiv q).symm.toLinearEquiv
    refine ⟨Submodule.disjoint_def.mpr fun w hw₀ hw₁ ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun w _ ↦ ?_)⟩
    · obtain ⟨u₀, hu₀, rfl⟩ := hw₀
      obtain ⟨u₁, hu₁, heq⟩ := hw₁
      have hu : u₀ = u₁ := e.injective heq.symm
      rw [Submodule.disjoint_def.mp hcompl.1 u₀ hu₀ (hu ▸ hu₁), map_zero]
    · have hmem : e.symm w ∈ F₀ ⊔ F₁ := by rw [codisjoint_iff.mp hcompl.2]; trivial
      obtain ⟨u₀, hu₀, u₁, hu₁, hsum⟩ := Submodule.mem_sup.mp hmem
      refine Submodule.mem_sup.mpr
        ⟨e u₀, ⟨u₀, hu₀, rfl⟩, e u₁, ⟨u₁, hu₁, rfl⟩, ?_⟩
      rw [← map_add, hsum, e.apply_symm_apply]

/-- Positive `[Nontrivial]` witness for `IsContinuousLineField` on $\mathbb{T}^2$. -/
theorem exists_isContinuousLineField_euclideanTorus2 :
    ∃ L : ∀ q : EuclideanTorus 2, Submodule ℝ (TangentSpace (𝓡 2) q),
      IsContinuousLineField flatTorusMetric L := by
  obtain ⟨L₀, _, hsplit⟩ := exists_isContinuousLineSplitting_euclideanTorus2
  exact ⟨L₀, hsplit.isContinuousLineField_left⟩

/-- Negative `[Nontrivial]` witness for `IsContinuousLineField` on $\mathbb{T}^2$. -/
theorem not_isContinuousLineField_bot_euclideanTorus2 :
    ¬ IsContinuousLineField flatTorusMetric (fun _ : EuclideanTorus 2 ↦ ⊥) := by
  rintro ⟨_, hrank⟩; have h0 := hrank 0; simp at h0

/-- Negative `[Nontrivial]` witness for `IsContinuousLineSplitting` on $\mathbb{T}^2$. -/
theorem not_isContinuousLineSplitting_diag_euclideanTorus2
    (L : ∀ q : EuclideanTorus 2, Submodule ℝ (TangentSpace (𝓡 2) q)) :
    ¬ IsContinuousLineSplitting flatTorusMetric L L := by
  rintro ⟨⟨_, hrank⟩, _, hcompl⟩
  have hbot : L 0 = ⊥ :=
    eq_bot_iff.mpr fun v hv ↦ Submodule.disjoint_def.mp (hcompl 0).1 v hv hv
  have h1 := hrank 0; rw [hbot] at h1; simp at h1

/-- Positive `[Nontrivial]` witness: $\mathbb{T}^2$ satisfies `AdmitsContinuousLineSplitting`. -/
theorem admitsContinuousLineSplitting_euclideanTorus2 :
    AdmitsContinuousLineSplitting (EuclideanTorus 2) := by
  obtain ⟨L₀, L₁, h⟩ := exists_isContinuousLineSplitting_euclideanTorus2
  exact ⟨inferInstance, flatTorusMetric, L₀, L₁, h⟩

/-- Positive `[Nontrivial]` witness: $\mathbb{T}^2$ satisfies `AdmitsContinuousLineField`. -/
theorem admitsContinuousLineField_euclideanTorus2 :
    AdmitsContinuousLineField (EuclideanTorus 2) :=
  admitsContinuousLineSplitting_euclideanTorus2.admitsContinuousLineField

private noncomputable def bentRealHomeomorph : ℝ ≃ₜ ℝ where
  toFun t := if 0 ≤ t then 2 * t else t
  invFun s := if 0 ≤ s then s / 2 else s
  left_inv t := by
    by_cases ht : 0 ≤ t
    · have h2t : 0 ≤ 2 * t := by linarith
      simp [ht, h2t]
    · simp [ht]
  right_inv s := by
    by_cases hs : 0 ≤ s
    · have hs2 : 0 ≤ s / 2 := by linarith
      simp [hs, hs2]; ring
    · simp [hs]
  continuous_toFun := by
    refine continuous_if_le continuous_const continuous_id
      (continuous_const.mul continuous_id).continuousOn continuous_id.continuousOn fun t ht ↦ ?_
    subst ht; ring
  continuous_invFun := by
    refine continuous_if_le continuous_const continuous_id
      (continuous_id.div_const (2 : ℝ)).continuousOn continuous_id.continuousOn fun s hs ↦ ?_
    subst hs; ring

private noncomputable def bentTwoHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![bentRealHomeomorph (v 0), v 1]
  invFun w := WithLp.toLp 2 ![bentRealHomeomorph.symm (w 0), w 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact bentRealHomeomorph.continuous.comp (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact bentRealHomeomorph.symm.continuous.comp (EuclideanSpace.proj 0).continuous
    · exact (EuclideanSpace.proj 1).continuous)

private structure BentTwoPlane where
  val : EuclideanSpace ℝ (Fin 2)

private instance : TopologicalSpace BentTwoPlane :=
  TopologicalSpace.induced BentTwoPlane.val inferInstance

private instance : Nontrivial BentTwoPlane :=
  ⟨⟨⟨0⟩, ⟨EuclideanSpace.single 0 1⟩, fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp (congrArg BentTwoPlane.val h)) 0
    simp [EuclideanSpace.single] at h0⟩⟩

private noncomputable def bentBaseChart :
    Homeomorph BentTwoPlane (EuclideanSpace ℝ (Fin 2)) where
  toFun p := p.val
  invFun v := ⟨v⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) BentTwoPlane where
  atlas := {bentBaseChart.toOpenPartialHomeomorph,
    (bentBaseChart.trans bentTwoHomeomorph).toOpenPartialHomeomorph}
  chartAt _ := bentBaseChart.toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Or.inl rfl

/-- Unconditionally proved negative `[Nontrivial]` witness for `AdmitsContinuousLineField`. -/
theorem exists_not_admitsContinuousLineField :
    ∃ (M : Type) (hT : TopologicalSpace M) (hC : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M),
      Nontrivial M ∧ ¬ @AdmitsContinuousLineField M hT hC := by
  refine ⟨BentTwoPlane, inferInstance, inferInstance, inferInstance, ?_⟩
  rintro ⟨hMan, _, _, _⟩
  have hmem := hMan.compatible (e := bentBaseChart.toOpenPartialHomeomorph)
    (e' := (bentBaseChart.trans bentTwoHomeomorph).toOpenPartialHomeomorph)
    (Or.inl rfl) (Or.inr rfl)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
  have hDiff2 : DifferentiableAt ℝ bentTwoHomeomorph 0 := by
    have hnhds : (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).symm ⁻¹'
        (bentBaseChart.toOpenPartialHomeomorph.symm ≫ₕ
          (bentBaseChart.trans bentTwoHomeomorph).toOpenPartialHomeomorph).source ∩
        Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∈
          𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
      Filter.inter_mem (Filter.univ_mem' fun _ ↦ ⟨trivial, trivial⟩) (by simp)
    exact (hmem.1.differentiableOn (by simp)).differentiableAt hnhds
  let ι : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • EuclideanSpace.single 0 1
  have hin : DifferentiableAt ℝ ι 0 := differentiableAt_id.smul_const _
  have h0 : ι 0 = 0 := zero_smul _ _
  have hmid : DifferentiableAt ℝ (bentTwoHomeomorph ∘ ι) 0 :=
    DifferentiableAt.comp 0 (h0.symm ▸ hDiff2) hin
  have hcomp : DifferentiableAt ℝ ((EuclideanSpace.proj 0) ∘ (bentTwoHomeomorph ∘ ι)) 0 :=
    (EuclideanSpace.proj 0).differentiableAt.comp 0 hmid
  have hDiff1 : DifferentiableAt ℝ bentRealHomeomorph 0 := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [ι, bentTwoHomeomorph, EuclideanSpace.single]
  have h1 : HasDerivWithinAt bentRealHomeomorph 2 (Set.Ici 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt.congr
      (fun x hx ↦ by simp [bentRealHomeomorph, Set.mem_Ici.mp hx])
      (by simp [bentRealHomeomorph]) : HasDerivWithinAt bentRealHomeomorph (2 * 1) (Set.Ici 0) 0)
      |> (mul_one (2 : ℝ) ▸ ·)
  have h2 : HasDerivWithinAt bentRealHomeomorph 1 (Set.Iic 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun x hx ↦ by
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | rfl
        · simp [bentRealHomeomorph, not_le.mpr hlt]
        · simp [bentRealHomeomorph])
      (by simp [bentRealHomeomorph])
  have hd1 := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici 0 0 le_rfl)
    h1 hDiff1.hasDerivAt.hasDerivWithinAt
  have hd2 := UniqueDiffWithinAt.eq_deriv (Set.Iic 0) (uniqueDiffOn_Iic 0 0 le_rfl)
    h2 hDiff1.hasDerivAt.hasDerivWithinAt
  linarith

/-- Unconditionally proved negative `[Nontrivial]` witness for `AdmitsContinuousLineSplitting`. -/
theorem exists_not_admitsContinuousLineSplitting :
    ∃ (M : Type) (hT : TopologicalSpace M) (hC : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M),
      Nontrivial M ∧ ¬ @AdmitsContinuousLineSplitting M hT hC := by
  obtain ⟨M, hT, hC, hN, hnot⟩ := exists_not_admitsContinuousLineField
  exact ⟨M, hT, hC, hN,
    fun h ↦ hnot (@AdmitsContinuousLineSplitting.admitsContinuousLineField M hT hC h)⟩

/-- Surface Euler characteristic $\chi(X) = b_0(X; \mathbb{Q}) - b_1(X; \mathbb{Q}) +
b_2(X; \mathbb{Q}) \in \mathbb{Z}$. -/
noncomputable def surfaceEulerChar (X : Type) [TopologicalSpace X] : ℤ :=
  (TauCeti.bettiNumber ℚ X 0 : ℤ) - (TauCeti.bettiNumber ℚ X 1 : ℤ) +
    (TauCeti.bettiNumber ℚ X 2 : ℤ)

/-- Definitional unfolding of `Manifold.surfaceEulerChar`. -/
lemma surfaceEulerChar_def (X : Type) [TopologicalSpace X] :
    surfaceEulerChar X =
      (TauCeti.bettiNumber ℚ X 0 : ℤ) - (TauCeti.bettiNumber ℚ X 1 : ℤ) +
        (TauCeti.bettiNumber ℚ X 2 : ℤ) := rfl

/-- **Poincaré–Hopf Tangent Line-Field Obstruction**: a compact connected orientable Hausdorff
boundaryless smooth surface $M$ admits a continuous tangent line field iff `surfaceEulerChar M = 0`,
and in that case $M$ is $C^\infty$-diffeomorphic to $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
def PoincareHopfSurfaceLineFieldObstruction : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M],
    TauCeti.Orientable (𝓡 2) M →
      (AdmitsContinuousLineField M ↔ surfaceEulerChar M = 0) ∧
      (AdmitsContinuousLineField M → Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2))

/-- Characterization of `Manifold.PoincareHopfSurfaceLineFieldObstruction`. -/
@[simp, grind =]
lemma poincareHopfSurfaceLineFieldObstruction_iff :
    PoincareHopfSurfaceLineFieldObstruction ↔
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
        [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M],
        TauCeti.Orientable (𝓡 2) M →
          (AdmitsContinuousLineField M ↔ surfaceEulerChar M = 0) ∧
          (AdmitsContinuousLineField M →
            Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2)) := Iff.rfl

/-- Rational singular-homology Euler characteristic $\chi(S^2) = 1 - 0 + 1 = 2$ of $S^2$. -/
theorem surfaceEulerChar_metricSphere2 :
    surfaceEulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := by simp
  have hb (q : ℕ) :
      TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) q =
        (if q = 2 then 1 else 0) + (if q = 0 then 1 else 0) := by
    rw [TauCeti.bettiNumber_def,
      ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of ℚ ℚ) hfin q]
    simp
  rw [surfaceEulerChar_def, hb 0, hb 1, hb 2]; norm_num

/-- Under `PoincareHopfSurfaceLineFieldObstruction`, no compact connected orientable Hausdorff
smooth surface $M$ with `surfaceEulerChar M ≠ 0` admits a continuous tangent line field. -/
theorem not_admitsContinuousLineField_of_surfaceEulerChar_ne_zero_of_poincareHopf
    (hph : PoincareHopfSurfaceLineFieldObstruction)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hchi : surfaceEulerChar M ≠ 0) :
    ¬ AdmitsContinuousLineField M :=
  fun hL ↦ hchi ((hph M hor).1.mp hL)

/-- Under `PoincareHopfSurfaceLineFieldObstruction`, $S^2$ admits no continuous line field. -/
theorem not_admitsContinuousLineField_metricSphere2_of_poincareHopf
    (hph : PoincareHopfSurfaceLineFieldObstruction) :
    ¬ AdmitsContinuousLineField (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  refine not_admitsContinuousLineField_of_surfaceEulerChar_ne_zero_of_poincareHopf hph
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (TauCeti.orientable_sphere (n := 2)) ?_
  rw [surfaceEulerChar_metricSphere2]; norm_num

/-- Under `PoincareHopfSurfaceLineFieldObstruction`, every continuous transverse line splitting on a
compact connected orientable Hausdorff smooth surface forces `surfaceEulerChar M = 0`. -/
theorem surfaceEulerChar_eq_zero_of_admitsContinuousLineSplitting_of_poincareHopf
    (hph : PoincareHopfSurfaceLineFieldObstruction)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hsplit : AdmitsContinuousLineSplitting M) :
    surfaceEulerChar M = 0 :=
  (hph M hor).1.mp hsplit.admitsContinuousLineField

/-- Under `PoincareHopfSurfaceLineFieldObstruction`, every compact connected orientable Hausdorff
smooth surface admitting a continuous transverse line splitting is $C^\infty$-diffeomorphic to
$\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem nonempty_diffeomorph_torus_of_admitsContinuousLineSplitting_of_poincareHopf
    (hph : PoincareHopfSurfaceLineFieldObstruction)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hsplit : AdmitsContinuousLineSplitting M) :
    Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2) :=
  (hph M hor).2 hsplit.admitsContinuousLineField

/-- Under `PoincareHopfSurfaceLineFieldObstruction`, every compact connected orientable Hausdorff
smooth surface admitting a continuous transverse line splitting is homeomorphic to
$\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem nonempty_homeomorph_torus_of_admitsContinuousLineSplitting_of_poincareHopf
    (hph : PoincareHopfSurfaceLineFieldObstruction)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hsplit : AdmitsContinuousLineSplitting M) :
    Nonempty (M ≃ₜ EuclideanTorus 2) :=
  (nonempty_diffeomorph_torus_of_admitsContinuousLineSplitting_of_poincareHopf hph M hor hsplit).map
    Diffeomorph.toHomeomorph

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

/-- Rational singular-homology Euler characteristic $\chi(\mathbb{T}^2) = 1 - 2 + 1 = 0$ of the
flat $2$-torus $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem surfaceEulerChar_euclideanTorus2 :
    surfaceEulerChar (EuclideanTorus 2) = 0 := by
  let b₀ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hli : LinearIndependent ℤ b₀ := b₀.linearIndependent.restrict_scalars' ℤ
  let b : Module.Basis (Fin 2) ℤ (integerLattice 2) := Module.Basis.span hli
  let e : EuclideanTorus 2 ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
    b.orbitRelQuotientLatticeEquiv.toHomeomorph
  have hb (q : ℕ) : TauCeti.bettiNumber ℚ (EuclideanTorus 2) q = (2 : ℕ).choose q := by
    rw [e.toHomotopyEquiv.bettiNumber_eq ℚ q, TauCeti.bettiNumber_def]
    have : ∀ _ : Fin 2, NeZero (1 : ℝ) := fun _ ↦ inferInstance
    simp [Nat.card_eq_fintype_card]
  rw [surfaceEulerChar_def, hb 0, hb 1, hb 2]; norm_num

/-- Complete base case under standard Lean axioms of Poincaré–Hopf on $\mathbb{T}^2$:
`EuclideanTorus 2` satisfies
all hypotheses (`CompactSpace`, `ConnectedSpace`, `T2Space`, `TauCeti.Orientable`) and both
conclusions (`AdmitsContinuousLineField ↔ surfaceEulerChar = 0` and $C^\infty$-diffeomorphism to
$\mathbb{T}^2$). -/
theorem poincareHopf_baseCase_euclideanTorus2 :
    CompactSpace (EuclideanTorus 2) ∧
    ConnectedSpace (EuclideanTorus 2) ∧
    T2Space (EuclideanTorus 2) ∧
    TauCeti.Orientable (𝓡 2) (EuclideanTorus 2) ∧
    (AdmitsContinuousLineField (EuclideanTorus 2) ↔
      surfaceEulerChar (EuclideanTorus 2) = 0) ∧
    Nonempty (EuclideanTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2) :=
  ⟨inferInstance, inferInstance, inferInstance, orientable_euclideanTorus2,
    ⟨fun _ ↦ surfaceEulerChar_euclideanTorus2,
     fun _ ↦ admitsContinuousLineField_euclideanTorus2⟩,
    ⟨Diffeomorph.refl _ _ _⟩⟩

/-- Complete base case under standard Lean axioms for continuous transverse line splittings on
$\mathbb{T}^2$. -/
theorem poincareHopf_baseCase_euclideanTorus2_splitting :
    CompactSpace (EuclideanTorus 2) ∧
    ConnectedSpace (EuclideanTorus 2) ∧
    T2Space (EuclideanTorus 2) ∧
    TauCeti.Orientable (𝓡 2) (EuclideanTorus 2) ∧
    AdmitsContinuousLineSplitting (EuclideanTorus 2) ∧
    surfaceEulerChar (EuclideanTorus 2) = 0 ∧
    Nonempty (EuclideanTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2) :=
  ⟨inferInstance, inferInstance, inferInstance, orientable_euclideanTorus2,
    admitsContinuousLineSplitting_euclideanTorus2,
    surfaceEulerChar_euclideanTorus2, ⟨Diffeomorph.refl _ _ _⟩⟩

/-- Rational singular-homology Euler characteristic $\chi(\mathbb{R}^2) = 1 - 0 + 0 = 1$ of the
contractible Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem surfaceEulerChar_euclideanSpace_fin_two :
    surfaceEulerChar (EuclideanSpace ℝ (Fin 2)) = 1 := by
  have hb (q : ℕ) :
      TauCeti.bettiNumber ℚ (EuclideanSpace ℝ (Fin 2)) q = if q = 0 then 1 else 0 := by
    rw [TauCeti.bettiNumber_def,
      ModuleCat.finrank_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ)
        (TopCat.of (EuclideanSpace ℝ (Fin 2))) q]
    simp
  rw [surfaceEulerChar_def, hb 0, hb 1, hb 2]; norm_num

private lemma admitsContinuousLineField_of_tangentCoordChange_eq_id
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M]
    (htcc : ∀ {q₁ q₂ q : M},
      q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) q₁).source →
      q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) q₂).source →
      tangentCoordChange (𝓡 2) q₁ q₂ q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :
    AdmitsContinuousLineField M := by
  let tEquiv (q : M) : TangentSpace (𝓡 2) q ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q).continuousLinearEquivAt
      ℝ q (FiberBundle.mem_baseSet_trivializationAt' q)
  have htEquiv : ∀ {q₀ q : M}
      (hq : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2)) q₀).baseSet),
      (trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2)) q₀).continuousLinearEquivAt ℝ q hq = tEquiv q := by
    intro q₀ q hq
    apply ContinuousLinearEquiv.symm_bijective.injective
    apply ContinuousLinearEquiv.coe_injective
    simp only [tEquiv, Trivialization.symm_continuousLinearEquivAt_eq']
    ext u
    apply (tEquiv q).injective
    have h1 : tEquiv q
        ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q₀).symmL ℝ q u) =
        u := by
      change ((tEquiv q : TangentSpace (𝓡 2) q →L[ℝ] _) _) = u
      rw [Trivialization.coe_continuousLinearEquivAt_eq',
        TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange (by simpa using hq)
          (mem_chart_source _ q),
        htcc (by simpa using hq) (mem_chart_source _ q)]
      rfl
    have h2 : tEquiv q
        ((trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q).symmL ℝ q u) =
        u := by
      rw [← Trivialization.symm_continuousLinearEquivAt_eq _
        (FiberBundle.mem_baseSet_trivializationAt' q)]
      exact (tEquiv q).apply_symm_apply u
    exact h1.trans h2.symm
  let g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡 2) q) :=
    { inner q :=
        (ContinuousLinearMap.precomp ℝ (tEquiv q).toContinuousLinearMap).comp
          (euclideanInnerCLM.comp (tEquiv q).toContinuousLinearMap)
      symm q v w := real_inner_comm (tEquiv q w) (tEquiv q v)
      pos q v hv := real_inner_self_pos.mpr ((tEquiv q).map_ne_zero_iff.mpr hv)
      isVonNBounded q := by
        refine ((NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 2)) 1).image
          (tEquiv q).symm.toContinuousLinearMap).subset fun v hv ↦ ?_
        refine ⟨tEquiv q v, ?_, (tEquiv q).symm_apply_apply v⟩
        have hv' : inner ℝ (tEquiv q v) (tEquiv q v) < 1 := hv
        rw [real_inner_self_eq_norm_sq] at hv'
        rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg (tEquiv q v)]
      contMDiff q₀ := by
        rw [Bundle.contMDiffAt_totalSpace_iff]
        refine ⟨contMDiffAt_id, ?_⟩
        have hmem := FiberBundle.mem_baseSet_trivializationAt'
          (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2)) q₀
        have hopen :=
          (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q₀).open_baseSet
        refine (contMDiffAt_const (c := euclideanInnerCLM)).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hmem] with q hq
        refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
        simp only [hom_trivializationAt_apply]
        have hq₂ : q ∈ (trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
            (fun x : M ↦ TangentSpace (𝓡 2) x →L[ℝ] Bundle.Trivial M ℝ x) q₀).baseSet := by
          simpa [hom_trivializationAt_baseSet] using hq
        rw [inCoordinates_eq hq hq₂, htEquiv hq]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
          ContinuousLinearEquiv.coe_coe, (tEquiv q).apply_symm_apply]
        change ((trivializationAt (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace (𝓡 2) y →L[ℝ] Bundle.Trivial M ℝ y) q₀ ⟨q, _⟩).2) w = _
        rw [hom_trivializationAt_apply, inCoordinates_eq hq (Set.mem_univ q), htEquiv hq]
        simp }
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [e₀, EuclideanSpace.single] at this
  let F₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let L₀ (q : M) : Submodule ℝ (TangentSpace (𝓡 2) q) := F₀.map (tEquiv q).symm.toLinearMap
  refine ⟨inferInstance, g, L₀, ?_, fun q ↦ ?_⟩
  · refine Continuous.continuousOn (continuous_iff_continuousAt.mpr fun q₀ ↦ ?_)
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    simp only [hom_trivializationAt_apply]
    have hmem := FiberBundle.mem_baseSet_trivializationAt'
      (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2)) q₀
    have hopen :=
      (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) q₀).open_baseSet
    refine (continuousAt_const : ContinuousAt (fun _ : M ↦ F₀.starProjection) q₀).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    refine ContinuousLinearMap.ext fun u ↦ ?_
    rw [inCoordinates_eq hq hq, htEquiv hq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    apply (tEquiv q).symm.injective
    rw [(tEquiv q).symm_apply_apply]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) q) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    change (tEquiv q).symm (F₀.starProjection u) =
      (L₀ q).starProjection ((tEquiv q).symm u)
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ⟨F₀.starProjection u, Submodule.coe_mem _, rfl⟩ fun z hz ↦ ?_
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    change g.inner q ((tEquiv q).symm u - (tEquiv q).symm (F₀.starProjection u))
      ((tEquiv q).symm z₀) = 0
    change inner ℝ (tEquiv q ((tEquiv q).symm u - (tEquiv q).symm (F₀.starProjection u)))
      (tEquiv q ((tEquiv q).symm z₀)) = 0
    rw [map_sub, (tEquiv q).apply_symm_apply, (tEquiv q).apply_symm_apply,
      (tEquiv q).apply_symm_apply]
    exact Submodule.starProjection_inner_eq_zero u z₀ hz₀
  · rw [LinearEquiv.finrank_map_eq (tEquiv q).symm.toLinearEquiv F₀]
    exact finrank_span_singleton he₀_ne

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` admits a continuous tangent line field given by
the constant horizontal line `Submodule.span ℝ {EuclideanSpace.single 0 1}`. -/
theorem admitsContinuousLineField_euclideanSpace_fin_two :
    AdmitsContinuousLineField (EuclideanSpace ℝ (Fin 2)) := by
  refine admitsContinuousLineField_of_tangentCoordChange_eq_id fun _ _ ↦ ?_
  simp; rfl

/-- Sharpness (under standard Lean axioms) counterexample (dropping `CompactSpace M`):
`EuclideanSpace ℝ (Fin 2)` is
smooth, connected, Hausdorff, orientable, and admits a continuous tangent line field, yet is
noncompact, has $\chi(\mathbb{R}^2) = 1 \ne 0$, and is not $C^\infty$-diffeomorphic to
$\mathbb{T}^2$. -/
theorem poincareHopf_sharpness_noncompact_euclideanSpace2 :
    IsManifold (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2)) ∧
    ConnectedSpace (EuclideanSpace ℝ (Fin 2)) ∧
    T2Space (EuclideanSpace ℝ (Fin 2)) ∧
    TauCeti.Orientable (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∧
    AdmitsContinuousLineField (EuclideanSpace ℝ (Fin 2)) ∧
    ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) ∧
    surfaceEulerChar (EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
    IsEmpty (EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2) := by
  have hnc : ¬ CompactSpace (EuclideanSpace ℝ (Fin 2)) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
      ⟨⟨0, EuclideanSpace.single 0 1, fun h ↦ by
        have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [EuclideanSpace.single] at h0⟩⟩
    exact fun _ ↦ NoncompactSpace.noncompact_univ (isCompact_univ (X := EuclideanSpace ℝ (Fin 2)))
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    admitsContinuousLineField_euclideanSpace_fin_two, hnc,
    by rw [surfaceEulerChar_euclideanSpace_fin_two]; norm_num,
    ⟨fun e ↦ hnc e.symm.toHomeomorph.compactSpace⟩⟩

private lemma eventuallyEq_add_of_mem_atlas_torusSum
    {e₁ e₂ : OpenPartialHomeomorph (EuclideanTorus 2 ⊕ EuclideanTorus 2)
      (EuclideanSpace ℝ (Fin 2))}
    (he₁ : e₁ ∈ atlas (EuclideanSpace ℝ (Fin 2)) (EuclideanTorus 2 ⊕ EuclideanTorus 2))
    (he₂ : e₂ ∈ atlas (EuclideanSpace ℝ (Fin 2)) (EuclideanTorus 2 ⊕ EuclideanTorus 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (e₁.symm ≫ₕ e₂).source) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      (⇑(e₁.symm ≫ₕ e₂) : EuclideanSpace ℝ (Fin 2) → _) =ᶠ[𝓝 x] fun y ↦ y + v := by
  obtain ⟨f₁, hf₁, rfl⟩ | ⟨f₁, hf₁, rfl⟩ := ChartedSpace.mem_atlas_sum he₁ <;>
  obtain ⟨f₂, hf₂, rfl⟩ | ⟨f₂, hf₂, rfl⟩ := ChartedSpace.mem_atlas_sum he₂
  · rw [f₁.lift_openEmbedding_trans f₂ IsOpenEmbedding.inl] at hx ⊢
    exact eventuallyEq_add_of_mem_atlas_torus hf₁ hf₂ hx
  · exfalso; simp_all
  · exfalso; simp_all
  · rw [f₁.lift_openEmbedding_trans f₂ IsOpenEmbedding.inr] at hx ⊢
    exact eventuallyEq_add_of_mem_atlas_torus hf₁ hf₂ hx

/-- Orientability of the disjoint union $\mathbb{T}^2 \sqcup \mathbb{T}^2$. -/
theorem orientable_euclideanTorus2_sum :
    TauCeti.Orientable (𝓡 2) (EuclideanTorus 2 ⊕ EuclideanTorus 2) :=
  orientable_of_atlas_eventuallyEq_add eventuallyEq_add_of_mem_atlas_torusSum

/-- The disjoint union $\mathbb{T}^2 \sqcup \mathbb{T}^2$ admits a continuous tangent line
field. -/
theorem admitsContinuousLineField_euclideanTorus2_sum :
    AdmitsContinuousLineField (EuclideanTorus 2 ⊕ EuclideanTorus 2) :=
  admitsContinuousLineField_of_tangentCoordChange_eq_id
    (tangentCoordChange_eq_id_of_atlas_eventuallyEq_add eventuallyEq_add_of_mem_atlas_torusSum)

/-- Sharpness (under standard Lean axioms) counterexample (dropping `ConnectedSpace M`): the
  disjoint
union
$\mathbb{T}^2 \sqcup \mathbb{T}^2$ is compact, Hausdorff, smooth, orientable, and admits a
continuous tangent line field, yet is disconnected and not $C^\infty$-diffeomorphic to
$\mathbb{T}^2$. -/
theorem poincareHopf_sharpness_disconnected_euclideanTorus2_sum :
    IsManifold (𝓡 2) ∞ (EuclideanTorus 2 ⊕ EuclideanTorus 2) ∧
    CompactSpace (EuclideanTorus 2 ⊕ EuclideanTorus 2) ∧
    T2Space (EuclideanTorus 2 ⊕ EuclideanTorus 2) ∧
    TauCeti.Orientable (𝓡 2) (EuclideanTorus 2 ⊕ EuclideanTorus 2) ∧
    AdmitsContinuousLineField (EuclideanTorus 2 ⊕ EuclideanTorus 2) ∧
    ¬ ConnectedSpace (EuclideanTorus 2 ⊕ EuclideanTorus 2) ∧
    IsEmpty ((EuclideanTorus 2 ⊕ EuclideanTorus 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2) := by
  have hdisc : ¬ ConnectedSpace (EuclideanTorus 2 ⊕ EuclideanTorus 2) := by
    intro hconn
    let inlRange : Set (EuclideanTorus 2 ⊕ EuclideanTorus 2) := Set.range Sum.inl
    let inrRange : Set (EuclideanTorus 2 ⊕ EuclideanTorus 2) := Set.range Sum.inr
    have hcompl : inlRangeᶜ = inrRange := by
      ext x; cases x <;> simp [inlRange, inrRange]
    have hclopen : IsClopen inlRange :=
      ⟨isOpen_compl_iff.mp (hcompl ▸ IsOpenEmbedding.inr.isOpen_range),
        IsOpenEmbedding.inl.isOpen_range⟩
    have hsub : (Set.univ : Set (EuclideanTorus 2 ⊕ EuclideanTorus 2)) ⊆ inlRange :=
      hconn.isPreconnected_univ.subset_isClopen hclopen ⟨Sum.inl 0, trivial, ⟨0, rfl⟩⟩
    obtain ⟨q, hq⟩ := hsub (Set.mem_univ (Sum.inr (0 : EuclideanTorus 2)))
    exact Sum.inl_ne_inr hq
  refine ⟨inferInstance, inferInstance, inferInstance, orientable_euclideanTorus2_sum,
    admitsContinuousLineField_euclideanTorus2_sum, hdisc,
    ⟨fun e ↦ hdisc (e.symm.toHomeomorph.surjective.connectedSpace
      e.symm.toHomeomorph.continuous)⟩⟩

end FlatTorusAndPoincareHopf

section PoincareHopfMegatheorem

open Bundle ContinuousLinearMap Set Topology
open scoped ContDiff Manifold

/-- A nowhere-vanishing continuous tangent vector field on a compact Hausdorff smooth surface spans
a continuous tangent line field (`AdmitsContinuousLineField M`). -/
private lemma admitsContinuousLineField_of_nowhereZero_vectorField
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    (X : ∀ x : M, TangentSpace (𝓡 2) x)
    (hX_cont : Continuous (fun x : M ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (E := TangentSpace (𝓡 2)) x (X x)))
    (hX_ne : ∀ x : M, X x ≠ 0) :
    AdmitsContinuousLineField M := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E2 M
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := 𝓡 2) (n := (⊤ : ℕ∞)) (B := M) (F := E2) (E := fun y : M ↦ TangentSpace (𝓡 2) y)
  let L : ∀ x : M, Submodule ℝ (TangentSpace (𝓡 2) x) := fun x ↦ Submodule.span ℝ {X x}
  refine ⟨inferInstance, g, L,
    Continuous.continuousOn (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_),
    fun x ↦ finrank_span_singleton (hX_ne x)⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  simp only [hom_trivializationAt_apply]
  let e := trivializationAt E2 (TangentSpace (𝓡 2)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let g' : M → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun y ↦
    inCoordinates E2 (TangentSpace (𝓡 2)) (E2 →L[ℝ] ℝ)
      (fun z ↦ TangentSpace (𝓡 2) z →L[ℝ] ℝ) x₀ y x₀ y (g.inner y)
  have hg' : ContinuousAt g' x₀ := by
    have hW := g.contMDiff.continuous.continuousAt (x := x₀)
    simp only [continuousAt_hom_bundle] at hW
    exact hW.2
  let ξ : M → E2 := fun y ↦ (e (TotalSpace.mk' E2 y (X y))).2
  have hξ : ContinuousAt ξ x₀ := by
    have hX' := hX_cont.continuousAt (x := x₀)
    rw [FiberBundle.continuousAt_totalSpace] at hX'
    exact hX'.2
  have hg'_ξ : ContinuousAt (fun y ↦ g' y (ξ y)) x₀ := hg'.clm_apply hξ
  have hden : ContinuousAt (fun y ↦ g' y (ξ y) (ξ y)) x₀ := hg'_ξ.clm_apply hξ
  have hden_ne : g' x₀ (ξ x₀) (ξ x₀) ≠ 0 := by
    have hsymm₀ : e.symm x₀ (ξ x₀) = X x₀ := e.symm_apply_apply_mk hx₀ (X x₀)
    have hval : g' x₀ (ξ x₀) (ξ x₀) = g.inner x₀ (X x₀) (X x₀) := by
      simp only [g']
      rw [inCoordinates_apply_eq₂ hx₀ hx₀ (by simp)]
      simp only [e] at hsymm₀
      rw [hsymm₀]
      simp
    rw [hval]
    exact ne_of_gt (g.pos x₀ (X x₀) (hX_ne x₀))
  let P' : M → E2 →L[ℝ] E2 := fun y ↦
    (g' y (ξ y) (ξ y))⁻¹ • smulRightL ℝ E2 E2 (g' y (ξ y)) (ξ y)
  have hnum : ContinuousAt (fun y ↦ smulRightL ℝ E2 E2 (g' y (ξ y)) (ξ y)) x₀ :=
    ((continuousAt_const (y := smulRightL ℝ E2 E2)).clm_apply hg'_ξ).clm_apply hξ
  have hP' : ContinuousAt P' x₀ := (hden.inv₀ hden_ne).smul hnum
  refine hP'.congr ?_
  filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hsymm_ξ : e.symm y (ξ y) = X y := e.symm_apply_apply_mk hy (X y)
  have hg'_eq : ∀ w : E2, g' y (ξ y) w = g.inner y (X y) (e.symm y w) := fun w ↦ by
    simp only [g']
    rw [inCoordinates_apply_eq₂ hy hy (by simp)]
    simp only [e] at hsymm_ξ ⊢
    simp [hsymm_ξ]
  have hproj : riemannianOrthProj g (L y) (e.symm y u) =
      (g.inner y (X y) (e.symm y u) / g.inner y (X y) (X y)) • X y := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace (𝓡 2) z) := ⟨g.toRiemannianMetric⟩
    have _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) y) :=
      Module.finite_of_finrank_pos (by rw [TauCeti.finrank_tangentSpace]; simp)
    change (Submodule.span ℝ {X y}).starProjection (e.symm y u) = _
    rw [Submodule.starProjection_singleton ℝ (e.symm y u), ← real_inner_self_eq_norm_sq]
    rfl
  simp only [inCoordinates, comp_apply, smul_apply, smulRightL_apply_apply, smulRight_apply, P']
  change (g' y (ξ y) (ξ y))⁻¹ • (g' y (ξ y) u • ξ y) =
    e.continuousLinearMapAt ℝ y (riemannianOrthProj g (L y) (e.symmL ℝ y u))
  rw [e.symmL_apply (R := ℝ) hy, hproj, map_smul,
    e.continuousLinearMapAt_apply_of_mem ℝ hy (X y), hg'_eq u, hg'_eq (ξ y), hsymm_ξ,
    smul_smul, div_eq_inv_mul]

/-- **Poincaré–Hopf Tangent Line-Field Obstruction and Closed Surface Classification**
(Poincaré 1885; Hopf 1927; Radó 1925): a compact connected orientable Hausdorff boundaryless smooth
surface $M$ admits a continuous tangent line field if and only if `surfaceEulerChar M = 0`, and in
that case $M$ is $C^\infty$-diffeomorphic to $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem poincareHopf_surface_lineField_obstruction
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hO : TauCeti.Orientable (𝓡 2) M) :
    (AdmitsContinuousLineField M ↔ surfaceEulerChar M = 0) ∧
    (AdmitsContinuousLineField M → Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2)) := by
  have hforward : AdmitsContinuousLineField M → surfaceEulerChar M = 0 := by
    rintro ⟨hM, g, L, hcont, hrank⟩
    exact @surfaceEulerChar_eq_zero_of_continuousLineField M _ _ hM _ _ hO g L hcont hrank
  have hbackward : surfaceEulerChar M = 0 → AdmitsContinuousLineField M := by
    intro hchi
    obtain ⟨X, hX_smooth, hX_ne⟩ := exists_nowhereZero_vectorField_of_eulerChar_eq_zero M hO hchi
    exact admitsContinuousLineField_of_nowhereZero_vectorField X hX_smooth.continuous hX_ne
  refine ⟨⟨hforward, hbackward⟩, fun hL ↦ ?_⟩
  obtain ⟨X, hX_smooth, hX_ne⟩ :=
    exists_nowhereZero_vectorField_of_eulerChar_eq_zero M hO (hforward hL)
  exact nonempty_diffeomorph_torus_of_nowhereZero_vectorField M hO X hX_smooth hX_ne

/-- The canonical Poincaré–Hopf surface line-field obstruction property holds unconditionally from
`poincareHopf_surface_lineField_obstruction`. -/
theorem poincareHopfSurfaceLineFieldObstruction :
    PoincareHopfSurfaceLineFieldObstruction :=
  fun M _ _ _ _ _ _ hO ↦ poincareHopf_surface_lineField_obstruction M hO

/-- A compact connected orientable Hausdorff smooth surface $M$ admits a continuous tangent line
field if and only if `surfaceEulerChar M = 0`. -/
theorem admitsContinuousLineField_iff_surfaceEulerChar_eq_zero
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) :
    AdmitsContinuousLineField M ↔ surfaceEulerChar M = 0 :=
  (poincareHopf_surface_lineField_obstruction M hor).1

/-- No compact connected orientable Hausdorff smooth surface $M$ with `surfaceEulerChar M ≠ 0`
admits a continuous tangent line field. -/
theorem not_admitsContinuousLineField_of_surfaceEulerChar_ne_zero
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hchi : surfaceEulerChar M ≠ 0) :
    ¬ AdmitsContinuousLineField M :=
  not_admitsContinuousLineField_of_surfaceEulerChar_ne_zero_of_poincareHopf
    poincareHopfSurfaceLineFieldObstruction M hor hchi

/-- The unit $2$-sphere $S^2 \subset \mathbb{R}^3$ admits no continuous tangent line field. -/
theorem not_admitsContinuousLineField_metricSphere2 :
    ¬ AdmitsContinuousLineField (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  not_admitsContinuousLineField_metricSphere2_of_poincareHopf
    poincareHopfSurfaceLineFieldObstruction

/-- Every continuous transverse line splitting on a compact connected orientable Hausdorff smooth
surface forces `surfaceEulerChar M = 0`. -/
theorem surfaceEulerChar_eq_zero_of_admitsContinuousLineSplitting
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hsplit : AdmitsContinuousLineSplitting M) :
    surfaceEulerChar M = 0 :=
  surfaceEulerChar_eq_zero_of_admitsContinuousLineSplitting_of_poincareHopf
    poincareHopfSurfaceLineFieldObstruction M hor hsplit

/-- Every compact connected orientable Hausdorff smooth surface admitting a continuous transverse
line splitting is $C^\infty$-diffeomorphic to $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem nonempty_diffeomorph_torus_of_admitsContinuousLineSplitting
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hsplit : AdmitsContinuousLineSplitting M) :
    Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanTorus 2) :=
  nonempty_diffeomorph_torus_of_admitsContinuousLineSplitting_of_poincareHopf
    poincareHopfSurfaceLineFieldObstruction M hor hsplit

/-- Every compact connected orientable Hausdorff smooth surface admitting a continuous transverse
line splitting is homeomorphic to $\mathbb{T}^2 = \mathbb{R}^2 / \mathbb{Z}^2$. -/
theorem nonempty_homeomorph_torus_of_admitsContinuousLineSplitting
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hor : TauCeti.Orientable (𝓡 2) M) (hsplit : AdmitsContinuousLineSplitting M) :
    Nonempty (M ≃ₜ EuclideanTorus 2) :=
  nonempty_homeomorph_torus_of_admitsContinuousLineSplitting_of_poincareHopf
    poincareHopfSurfaceLineFieldObstruction M hor hsplit

end PoincareHopfMegatheorem

end Manifold
