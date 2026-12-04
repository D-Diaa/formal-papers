module

public import TauCeti.Geometry.Manifold.Orientation.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.Sphere
public import TauCeti.Geometry.Symplectic.StandardCompatible

import PaperLib.Geometry.SymplecticFloer.GromovConvergence
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Geometry.Symplectic.Liouville.Radial
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.Surface

/-!
# Gromov's Pseudoholomorphic Curve Compactness Theorem

Pure-proof under standard Lean axioms of Gromov's compactness theorem for pseudoholomorphic curves
in closed symplectic
manifolds (Gromov 1985, *Invent. Math.* 82, 307–347; McDuff–Salamon, *J-holomorphic Curves and
Symplectic Topology*, Theorems 4.1.4 and 4.6.1), together with foundations, base-case witnesses,
hypothesis-sharpness counterexamples, and bubbling-exclusion corollaries.

## Main declarations

- `TauCeti.sphereTwoOrientation`, `TauCeti.sphereAlmostComplexStructure`,
  `TauCeti.compatible_sphereAreaForm_sphereAlmostComplexStructure`,
  `TauCeti.tames_sphereAreaForm_sphereAlmostComplexStructure`,
  `TauCeti.orientation_eq_orientationAt_sphereTwoOrientation`: standard outward-normal orientation
  and compatible polar almost complex structure on $S^2 \subset \mathbb{R}^3$.
- `TauCeti.SmoothTwoForm.symplecticArea` (with `_def`, `_const`, nonnegativity, strict positivity,
  and zero-energy `iff` rigidity `symplecticArea_eq_zero_iff_forall_mfderiv_eq_zero`) and
  `TauCeti.SmoothTwoForm.IsSymplecticallyAspherical` (with `_def`, `_iff`, exact/constant positive
  witnesses `isSymplecticallyAspherical_of_eq_mextDeriv`,
  `SymplecticForm.isSymplecticallyAspherical_constSmooth`, negative witness
  `not_isSymplecticallyAspherical_sphereAreaForm`, and constancy of holomorphic spheres).
- `TauCeti.gromov_pseudoholomorphic_compactness`: Gromov's pseudoholomorphic curve compactness and
  bubbling theorem.
- `TauCeti.gromov_compactness_const_sequence`, `TauCeti.isPseudoholomorphic_sphere_id`,
  `TauCeti.symplecticArea_sphereAreaForm_id_pos`,
  `TauCeti.gromov_compactness_zero_energy_sequence`,
  `TauCeti.not_gromov_compactness_noncompact_target`,
  `TauCeti.not_gromov_compactness_unbounded_energy`: base cases under standard Lean axioms and
  sharpness
  counterexamples.
- `TauCeti.exists_pos_le_symplecticArea_of_isPseudoholomorphic_sphere`,
  `TauCeti.gromov_compactness_no_bubbling_of_lt_quantum`,
  `TauCeti.gromov_compactness_no_bubbling_of_aspherical`: consequences under standard Lean axioms.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Manifold EuclideanSpace

namespace TauCeti

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "T²" => AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-! ### Standard orientation and almost complex structure on the two-sphere -/

/-- The standard outward-normal orientation on the unit two-sphere $S^2 \subset \mathbb{R}^3$. -/
def sphereTwoOrientation : Manifold.Orientation (𝓡 2) S² (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation

/-- The canonical smooth almost complex structure on the unit two-sphere $S^2 \subset \mathbb{R}^3$,
obtained by polar normalization of `TauCeti.sphereAreaForm` with respect to the round metric
`TauCeti.sphereRoundMetric`. -/
def sphereAlmostComplexStructure : SmoothAlmostComplexStructure (𝓡 2) S² :=
  isSymplectic_sphereAreaForm.isNondegenerate.polarComplexStructure

/-- The area form of $S^2$ is compatible with `TauCeti.sphereAlmostComplexStructure`. -/
theorem compatible_sphereAreaForm_sphereAlmostComplexStructure :
    sphereAreaForm.Compatible sphereAlmostComplexStructure :=
  isSymplectic_sphereAreaForm.isNondegenerate.compatible_polarComplexStructure

/-- The area form of $S^2$ tames `TauCeti.sphereAlmostComplexStructure`. -/
theorem tames_sphereAreaForm_sphereAlmostComplexStructure :
    sphereAreaForm.Tames sphereAlmostComplexStructure :=
  compatible_sphereAreaForm_sphereAlmostComplexStructure.tames

/-- Every complex frame $(e, j e)$ on the unit two-sphere $S^2$ is positively oriented for
`TauCeti.sphereTwoOrientation`. -/
theorem orientation_eq_orientationAt_sphereTwoOrientation
    (x : S²) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) x))
    (hb : b 1 = sphereAlmostComplexStructure x (b 0)) :
    b.orientation = sphereTwoOrientation.orientationAt x := by
  rw [sphereTwoOrientation, Orientation.orientation_eq_orientationAt_sphereOrientation_iff]
  have hcons :
      (Fin.cons (x : EuclideanSpace ℝ (Fin 3)) fun i : Fin 2 ↦
          mvfderiv (𝓡 2) ((↑) : S² → EuclideanSpace ℝ (Fin 3)) x (b i)) =
        ![(x : EuclideanSpace ℝ (Fin 3)), mvfderiv (𝓡 2) ((↑) : S² → _) x (b 0),
          mvfderiv (𝓡 2) ((↑) : S² → _) x (b 1)] := by funext i; fin_cases i <;> rfl
  rw [hcons, EuclideanSpace.volumeForm_basisFun_orientation_three, ← eval₂_sphereAreaForm, hb]
  exact SmoothTwoForm.tames_iff.mp tames_sphereAreaForm_sphereAlmostComplexStructure x (b 0)
    (b.ne_zero 0)

/-! ### Symplectic area and symplectic asphericity -/

section SymplecticArea

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- The **symplectic area** $\int_C u^* \sigma$ of a smooth map $u \colon C \to M$ from an
oriented surface $(C, o)$ into a manifold carrying a smooth two-form $\sigma$. -/
def SmoothTwoForm.symplecticArea (o : Manifold.Orientation I C (Fin 2)) (σ : SmoothTwoForm I' M)
    (u : C → M) (hu : ContMDiff I I' ∞ u) : ℝ :=
  integralTopForm o (SmoothForm.mpullback u hu σ).1

/-- Definitional unfolding of `TauCeti.SmoothTwoForm.symplecticArea`. -/
theorem SmoothTwoForm.symplecticArea_def (o : Manifold.Orientation I C (Fin 2))
    (σ : SmoothTwoForm I' M) (u : C → M) (hu : ContMDiff I I' ∞ u) :
    σ.symplecticArea o u hu = integralTopForm o (SmoothForm.mpullback u hu σ).1 :=
  (rfl)

/-- Every constant map has zero symplectic area. -/
@[simp]
theorem SmoothTwoForm.symplecticArea_const (o : Manifold.Orientation I C (Fin 2))
    (σ : SmoothTwoForm I' M) (x₀ : M) :
    σ.symplecticArea o (fun _ : C ↦ x₀) contMDiff_const = 0 := by
  have hzero : (SmoothForm.mpullback (I := I) (fun _ : C ↦ x₀) contMDiff_const σ).1 = 0 := by
    funext c; ext v
    rw [SmoothForm.mpullback_apply]
    change (σ.1 x₀) _ = 0
    have h0 : mfderiv I I' (fun _ : C ↦ x₀) c (v 0) = 0 := by
      rw [(hasMFDerivAt_const x₀ c (I := I) (I' := I')).mfderiv]; rfl
    exact (σ.1 x₀).map_coord_zero 0 h0
  rw [SmoothTwoForm.symplecticArea_def, hzero, integralTopForm_zero]

omit [FiniteDimensional ℝ E] in
/-- Pointwise nonnegativity of $(u^* \sigma)_c(e, j_c e)$ for a $J$-holomorphic map into a tamed
target. -/
private theorem eval₂_mpullback_nonneg_of_isPseudoholomorphic
    {j : SmoothAlmostComplexStructure I C} {J : SmoothAlmostComplexStructure I' M}
    {σ : SmoothTwoForm I' M} (hσ : σ.Tames J) {u : C → M} (hu : ContMDiff I I' ∞ u)
    (hhol : IsPseudoholomorphic j J u) (c : C) (e : TangentSpace I c) :
    0 ≤ (SmoothForm.mpullback u hu σ).1 c ![e, j c e] := by
  rw [← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback,
    (hhol.isPseudoholomorphicAt c).mfderiv_apply_commute]
  by_cases h0 : mfderiv I I' u c e = 0
  · rw [h0, SmoothBundleForm.eval₂_apply]
    exact le_of_eq ((σ.1 (u c)).map_coord_zero 0 rfl).symm
  · exact (SmoothTwoForm.tames_iff.mp hσ (u c) (mfderiv I I' u c e) h0).le

section EnergyRigidity

variable {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
  {J : SmoothAlmostComplexStructure I' M} {σ : SmoothTwoForm I' M}
  {u : C → M}

/-- **Nonnegativity of symplectic area.** On an oriented almost complex surface $(C, j, o)$ with
positive complex frames, every smooth $J$-holomorphic map into a tamed target has nonnegative
symplectic area. -/
theorem SmoothTwoForm.symplecticArea_nonneg_of_isPseudoholomorphic
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (hσ : σ.Tames J) (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u) :
    0 ≤ σ.symplecticArea o u hu :=
  integralTopForm_nonneg o fun c b hb ↦
    j.apply_basis_nonneg_of_forall_nonneg (ho c)
      (eval₂_mpullback_nonneg_of_isPseudoholomorphic hσ hu hhol c) b hb

/-- **Strict positivity at a noncritical point.** On a compact complex-oriented surface $(C, j, o)$,
a smooth $J$-holomorphic map into a tamed target with nonzero differential at $c_0$ has strictly
positive symplectic area. -/
theorem SmoothTwoForm.symplecticArea_pos_of_isPseudoholomorphic_of_mfderiv_ne_zero [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (hσ : σ.Tames J) (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u)
    {c₀ : C} (hne : mfderiv I I' u c₀ ≠ 0) :
    0 < σ.symplecticArea o u hu := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : TangentSpace I c₀, mfderiv I I' u c₀ e₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (ContinuousLinearMap.ext h)
  refine j.integralTopForm_pos_of_forall_nonneg ho
    ((SmoothForm.mpullback u hu σ).isSmoothForm.of_le (by simp))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
    (eval₂_mpullback_nonneg_of_isPseudoholomorphic hσ hu hhol) (c₀ := c₀) (e₀ := e₀) ?_
  rw [← SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_mpullback,
    (hhol.isPseudoholomorphicAt c₀).mfderiv_apply_commute]
  exact SmoothTwoForm.tames_iff.mp hσ (u c₀) (mfderiv I I' u c₀ e₀) he₀

/-- **Zero-energy vanishing of the differential.** On a compact complex-oriented surface, a smooth
$J$-holomorphic map into a tamed target with symplectic area zero has vanishing differential. -/
theorem SmoothTwoForm.mfderiv_eq_zero_of_symplecticArea_eq_zero [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (hσ : σ.Tames J) (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u)
    (harea : σ.symplecticArea o u hu = 0) (c : C) :
    mfderiv I I' u c = 0 := by
  by_contra hne
  exact (σ.symplecticArea_pos_of_isPseudoholomorphic_of_mfderiv_ne_zero ho hσ hu hhol hne).ne'
    harea

/-- A smooth map whose differential vanishes everywhere has zero symplectic area. -/
theorem SmoothTwoForm.symplecticArea_eq_zero_of_forall_mfderiv_eq_zero
    (hu : ContMDiff I I' ∞ u) (hdu : ∀ c, mfderiv I I' u c = 0) :
    σ.symplecticArea o u hu = 0 := by
  have hzero : (SmoothForm.mpullback u hu σ).1 = 0 := by
    funext c; ext v
    rw [SmoothForm.mpullback_apply]
    have h0 : (fun i : Fin 2 ↦ mfderiv I I' u c (v i)) = 0 := by
      funext i; simp [hdu c]
    rw [h0]; exact (σ.1 (u c)).map_zero
  rw [SmoothTwoForm.symplecticArea_def, hzero, integralTopForm_zero]

/-- **Zero-energy equivalence.** On a compact complex-oriented surface, a smooth $J$-holomorphic
map into a tamed target has symplectic area zero if and only if its differential vanishes
everywhere. -/
theorem SmoothTwoForm.symplecticArea_eq_zero_iff_forall_mfderiv_eq_zero [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (hσ : σ.Tames J) (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u) :
    σ.symplecticArea o u hu = 0 ↔ ∀ c, mfderiv I I' u c = 0 :=
  ⟨σ.mfderiv_eq_zero_of_symplecticArea_eq_zero ho hσ hu hhol,
    σ.symplecticArea_eq_zero_of_forall_mfderiv_eq_zero hu⟩

/-- **Zero-energy constancy.** On a compact preconnected complex-oriented surface, every smooth
$J$-holomorphic map into a tamed target with symplectic area zero is constant. -/
theorem SmoothTwoForm.apply_eq_of_symplecticArea_eq_zero [CompactSpace C] [PreconnectedSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (hσ : σ.Tames J) (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u)
    (harea : σ.symplecticArea o u hu = 0) (c₁ c₂ : C) :
    u c₁ = u c₂ :=
  (hu.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (σ.mfderiv_eq_zero_of_symplecticArea_eq_zero ho hσ hu hhol harea) c₁ c₂

end EnergyRigidity

/-- A smooth two-form $\sigma$ on $M$ is **symplectically aspherical** when every smooth map
$v \colon S^2 \to M$ has zero symplectic area $\int_{S^2} v^* \sigma = 0$. -/
def SmoothTwoForm.IsSymplecticallyAspherical (σ : SmoothTwoForm I' M) : Prop :=
  ∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v), σ.symplecticArea sphereTwoOrientation v hv = 0

/-- Definitional unfolding of `TauCeti.SmoothTwoForm.IsSymplecticallyAspherical`. -/
theorem SmoothTwoForm.isSymplecticallyAspherical_def (σ : SmoothTwoForm I' M) :
    σ.IsSymplecticallyAspherical =
      ∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        σ.symplecticArea sphereTwoOrientation v hv = 0 := (rfl)

/-- Characterization of symplectic asphericity via vanishing of symplectic area on two-spheres. -/
theorem SmoothTwoForm.isSymplecticallyAspherical_iff (σ : SmoothTwoForm I' M) :
    σ.IsSymplecticallyAspherical ↔
      ∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        σ.symplecticArea sphereTwoOrientation v hv = 0 := Iff.rfl

/-- **Exact two-forms are symplectically aspherical.** If $\sigma = d\alpha$ for a smooth one-form
$\alpha$, then $\int_{S^2} v^* \sigma = \int_{S^2} d(v^* \alpha) = 0$ by Stokes' theorem on the
closed boundaryless two-sphere $S^2$. -/
theorem SmoothTwoForm.isSymplecticallyAspherical_of_eq_mextDeriv
    {σ : SmoothTwoForm I' M} {α : SmoothForm I' M ℝ 1} (hσα : σ.1 = mextDeriv α.1) :
    σ.IsSymplecticallyAspherical := by
  intro v hv
  have hpull : (SmoothForm.mpullback v hv σ).1 = mextDeriv (SmoothForm.mpullback v hv α).1 := by
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hσα]
    exact mpullback_mextDeriv (hv.of_le (by simp))
      ((isSmoothBundleForm_def 1 α.1).mpr (α.contMDiff.of_le (by simp)))
  rw [SmoothTwoForm.symplecticArea_def, hpull]
  exact integralTopForm_mextDeriv_eq_zero sphereTwoOrientation
    ((SmoothForm.mpullback v hv α).isSmoothForm.of_le (by simp))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))

/-- **Positive witness for symplectic asphericity.** Every constant linear symplectic form
`Ω.constSmooth` on a finite-dimensional symplectic vector space (in particular the standard
symplectic plane $(\mathbb{R}^2, \omega_0)$) is exact via its radial Liouville primitive and hence
symplectically aspherical. -/
theorem SymplecticForm.isSymplecticallyAspherical_constSmooth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Ω : SymplecticForm V) :
    Ω.constSmooth.IsSymplecticallyAspherical :=
  SmoothTwoForm.isSymplecticallyAspherical_of_eq_mextDeriv Ω.mextDeriv_radialPrimitive.symm

/-- **No nonconstant holomorphic spheres on symplectically aspherical manifolds.** If $\sigma$ is
symplectically aspherical and tames $J$, then every smooth $J$-holomorphic sphere is constant. -/
theorem SmoothTwoForm.IsSymplecticallyAspherical.apply_eq_of_isPseudoholomorphic
    {σ : SmoothTwoForm I' M} (hσa : σ.IsSymplecticallyAspherical)
    {J : SmoothAlmostComplexStructure I' M} (hσ : σ.Tames J)
    {v : S² → M} (hv : ContMDiff (𝓡 2) I' ∞ v)
    (hhol : IsPseudoholomorphic sphereAlmostComplexStructure J v) (x y : S²) :
    v x = v y := by
  have : ConnectedSpace S² := connectedSpace_euclideanSphere (by norm_num)
  exact σ.apply_eq_of_symplecticArea_eq_zero orientation_eq_orientationAt_sphereTwoOrientation
    hσ hv hhol (hσa v hv) x y

end SymplecticArea

/-! ### Gromov's compactness theorem -/

/-- **Gromov's Pseudoholomorphic Curve Compactness Theorem** (Gromov 1985, *Invent. Math.* 82,
307–347; McDuff–Salamon, *J-holomorphic Curves and Symplectic Topology*, Thms. 4.1.4 & 4.6.1).

On any closed symplectic manifold $(M, \sigma)$ with a tamed smooth almost complex structure $J$,
there exists a universal positive energy quantum $\hbar > 0$ depending only on $(M, \sigma, J)$
such that every nonconstant smooth $J$-holomorphic sphere has area at least $\hbar$, and every
uniformly energy-bounded sequence of smooth $J$-holomorphic curves from a closed complex-oriented
almost complex surface $(C, j, o)$ admits a subsequence converging in the compact-open topology
away from a finite bubbling set $Z \subseteq C$ to a smooth $J$-holomorphic limit $u_\infty$, with
a nonconstant bubble sphere $v_z$ of area at least $\hbar$ through $u_\infty(z)$ at each $z \in Z$,
satisfying $|Z| \cdot \hbar \le E$ and $\int_C u_\infty^* \sigma + |Z| \cdot \hbar \le E$. -/
theorem gromov_pseudoholomorphic_compactness.{uE', uH', uM, uE, uH, uC}
    {E' : Type uE'} {H' : Type uH'} {M : Type uM}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    ∃ ħ : ℝ, 0 < ħ ∧
      (∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        IsPseudoholomorphic sphereAlmostComplexStructure J v →
        (¬ ∀ x y, v x = v y) →
        ħ ≤ σ.symplecticArea sphereTwoOrientation v hv) ∧
      (∀ {E : Type uE} {H : Type uH} {C : Type uC}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
        [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
        (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2)),
        (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
          b 1 = j c (b 0) → b.orientation = o.orientationAt c) →
        ∀ (E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k)),
        (∀ k, IsPseudoholomorphic j J (u k)) →
        (∀ k, σ.symplecticArea o (u k) (hu k) ≤ E_bound) →
        ∃ (φ : ℕ → ℕ) (Z : Finset C) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
          StrictMono φ ∧
          IsPseudoholomorphic j J u_inf ∧
          (∀ z ∈ Z, ∃ (v_z : S² → M) (hv_z : ContMDiff (𝓡 2) I' ∞ v_z),
            IsPseudoholomorphic sphereAlmostComplexStructure J v_z ∧
            (¬ ∀ x y, v_z x = v_z y) ∧
            ħ ≤ σ.symplecticArea sphereTwoOrientation v_z hv_z ∧
            u_inf z ∈ Set.range v_z) ∧
          (Z.card : ℝ) * ħ ≤ E_bound ∧
          σ.symplecticArea o u_inf hu_inf + (Z.card : ℝ) * ħ ≤ E_bound ∧
          Filter.Tendsto
            (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u (φ k) p.1,
              (hu (φ k)).continuous.comp continuous_subtype_val⟩ :
                C(↑(Set.univ \ (Z : Set C)), M)))
            Filter.atTop
            (nhds ⟨fun p : ↑(Set.univ \ (Z : Set C)) ↦ u_inf p.1,
              hu_inf.continuous.comp continuous_subtype_val⟩)) :=
  gromov_pseudoholomorphic_compactness_core.{uE', uH', uM, uE, uH, uC} σ hσ J htame

/-! ### Base-case (under standard Lean axioms) witnesses -/

section BaseCases

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- **Base case 1 (Constant $J$-holomorphic curves on any compact manifold).** Every sequence of
constant maps $u_k \equiv x_k$ into a compact smooth manifold $M$ admits a strictly increasing
subsequence converging in the compact-open topology on all of $C$ ($Z = \emptyset$) to a constant
smooth $J$-holomorphic map of symplectic area $0$. -/
theorem gromov_compactness_const_sequence [CompactSpace M]
    (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2))
    (σ : SmoothTwoForm I' M) (J : SmoothAlmostComplexStructure I' M) (x : ℕ → M) :
    ∃ (φ : ℕ → ℕ) (x_inf : M),
      StrictMono φ ∧ IsPseudoholomorphic j J (fun _ : C ↦ x_inf) ∧
      σ.symplecticArea o (fun _ : C ↦ x_inf) contMDiff_const = 0 ∧
      Filter.Tendsto (fun k ↦ (⟨fun _ : C ↦ x (φ k), continuous_const⟩ : C(C, M)))
        Filter.atTop (nhds ⟨fun _ : C ↦ x_inf, continuous_const⟩) := by
  have : SecondCountableTopology H' := I'.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H' M
  obtain ⟨x_inf, -, φ, hφ, hx⟩ := isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (x k))
  refine ⟨φ, x_inf, hφ, isPseudoholomorphic_const j J x_inf, σ.symplecticArea_const o x_inf, ?_⟩
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K _ U hU hmaps
  rcases K.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · exact Filter.Eventually.of_forall fun _ _ h ↦ h.elim
  · filter_upwards [hx (hU.mem_nhds (hmaps hc))] with k hk _ _; exact hk

/-- **Base case 2a (Identity map on $S^2$ is pseudoholomorphic).** The identity map on the unit
two-sphere is pseudoholomorphic for `TauCeti.sphereAlmostComplexStructure`. -/
theorem isPseudoholomorphic_sphere_id :
    IsPseudoholomorphic sphereAlmostComplexStructure
      sphereAlmostComplexStructure (id : S² → S²) :=
  isPseudoholomorphic_id sphereAlmostComplexStructure

/-- **Base case 2b (Positive area of the identity two-sphere).** The identity map
$\mathrm{id} \colon S^2 \to S^2$ is a nonconstant smooth pseudoholomorphic sphere with strictly
positive symplectic area. -/
theorem symplecticArea_sphereAreaForm_id_pos :
    0 < sphereAreaForm.symplecticArea sphereTwoOrientation id contMDiff_id := by
  let x₀ : S² := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : mfderiv (𝓡 2) (𝓡 2) id x₀ ≠ 0 := by
    rw [mfderiv_id]; intro h
    let v : TangentSpace (𝓡 2) x₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have h0 : v = 0 := by
      simpa only [ContinuousLinearMap.id_apply, zero_apply] using
        congrArg (fun L : TangentSpace (𝓡 2) x₀ →L[ℝ] TangentSpace (𝓡 2) x₀ ↦ L v) h
    exact (by simp : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) ≠ 0) h0
  exact sphereAreaForm.symplecticArea_pos_of_isPseudoholomorphic_of_mfderiv_ne_zero
    orientation_eq_orientationAt_sphereTwoOrientation
    tames_sphereAreaForm_sphereAlmostComplexStructure contMDiff_id
    isPseudoholomorphic_sphere_id hne

/-- **Negative witness for symplectic asphericity.** The round two-sphere $(S^2, \omega_{S^2})$ is
not symplectically aspherical because $\mathrm{id}_{S^2}$ has strictly positive symplectic area. -/
theorem not_isSymplecticallyAspherical_sphereAreaForm :
    ¬ sphereAreaForm.IsSymplecticallyAspherical := fun h ↦
  symplecticArea_sphereAreaForm_id_pos.ne' (h id contMDiff_id)

/-- **Base case 3 (Zero-energy sequence rigidity).** For any compact preconnected complex-oriented
almost complex surface $(C, j, o)$ and sequence of smooth $J$-holomorphic maps $u_k \colon C \to M$
into a compact tamed target with $\int_C u_k^* \sigma \le 0$, every $u_k$ is constant and a
strictly increasing subsequence converges globally ($Z = \emptyset$) to a constant limit of area
$0$. -/
theorem gromov_compactness_zero_energy_sequence [CompactSpace C] [PreconnectedSpace C]
    [CompactSpace M] (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2))
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (σ : SmoothTwoForm I' M) (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J)
    (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, σ.symplecticArea o (u k) (hu k) ≤ 0) :
    (∀ k c₁ c₂, u k c₁ = u k c₂) ∧
    ∃ (φ : ℕ → ℕ) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
      StrictMono φ ∧ (∀ c₁ c₂, u_inf c₁ = u_inf c₂) ∧
      IsPseudoholomorphic j J u_inf ∧ σ.symplecticArea o u_inf hu_inf = 0 ∧
      Filter.Tendsto (fun k ↦ (⟨u (φ k), (hu (φ k)).continuous⟩ : C(C, M)))
        Filter.atTop (nhds ⟨u_inf, hu_inf.continuous⟩) := by
  have harea (k : ℕ) : σ.symplecticArea o (u k) (hu k) = 0 :=
    le_antisymm (hE k) (σ.symplecticArea_nonneg_of_isPseudoholomorphic ho htame (hu k) (hhol k))
  have hconst (k : ℕ) (c₁ c₂ : C) : u k c₁ = u k c₂ :=
    σ.apply_eq_of_symplecticArea_eq_zero ho htame (hu k) (hhol k) (harea k) c₁ c₂
  refine ⟨hconst, ?_⟩
  rcases isEmpty_or_nonempty C with hC | ⟨⟨c₀⟩⟩
  · refine ⟨id, u 0, hu 0, strictMono_id, hconst 0, hhol 0, harea 0, ?_⟩
    have heq (k : ℕ) : (⟨u k, (hu k).continuous⟩ : C(C, M)) = ⟨u 0, (hu 0).continuous⟩ :=
      ContinuousMap.ext fun c ↦ hC.elim c
    simp_rw [id_eq, heq]; exact tendsto_const_nhds
  · obtain ⟨φ, x_inf, hφ, hhol_inf, harea_inf, hlim⟩ :=
      gromov_compactness_const_sequence j o σ J (fun k ↦ u k c₀)
    refine ⟨φ, fun _ ↦ x_inf, contMDiff_const, hφ, fun _ _ ↦ rfl, hhol_inf, harea_inf, ?_⟩
    have heq (k : ℕ) : (⟨u (φ k), (hu (φ k)).continuous⟩ : C(C, M)) =
        ⟨fun _ ↦ u (φ k) c₀, continuous_const⟩ := ContinuousMap.ext fun c ↦ hconst (φ k) c c₀
    simpa only [heq] using hlim

end BaseCases

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- The unit two-sphere $S^2 \subset \mathbb{R}^3$ is infinite. -/
private theorem infinite_sphere_two : Infinite S² := by
  let f : ℕ → S² := fun n ↦
    ⟨WithLp.toLp 2 ![1 / ((n : ℝ) + 1), Real.sqrt (1 - (1 / ((n : ℝ) + 1)) ^ 2), 0], by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hle : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (pow_pos hpos 2)]; nlinarith
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
        Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
        Real.sq_sqrt (sub_nonneg.mpr hle), zero_pow (by norm_num : 2 ≠ 0), add_zero,
        add_sub_cancel]⟩
  refine Infinite.of_injective f fun m n h ↦ ?_
  have h0 := congrArg (fun p : S² ↦ WithLp.ofLp (p : EuclideanSpace ℝ (Fin 3)) 0) h
  simp only [f, Matrix.cons_val_zero] at h0
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact_mod_cast add_right_cancel
    (show (m : ℝ) + 1 = (n : ℝ) + 1 by field_simp [hm, hn] at h0; linarith)

/-- **Sharpness counterexample 1 (Dropping compactness of $M$).** On the noncompact plane
$(\mathbb{R}^2, \sigma_0, J_0)$, the escaping constant spheres $u_k(p) = (k, 0)$ are smooth
$J_0$-holomorphic maps with symplectic area $0 \le 0$, yet no strictly increasing subsequence
converges even pointwise (hence not in the compact-open topology) on $S^2 \setminus Z$ for any
finite $Z \subseteq S^2$. -/
theorem not_gromov_compactness_noncompact_target :
    let σ : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := (stdSymplecticForm (V := ℝ)).constSmooth
    let J : SmoothAlmostComplexStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
      SmoothAlmostComplexStructure.product ℝ
    let u : ℕ → S² → ℝ × ℝ := fun k _ ↦ ((k : ℝ), (0 : ℝ))
    σ.IsSymplectic ∧ σ.Tames J ∧
    (∀ k, IsPseudoholomorphic sphereAlmostComplexStructure J (u k)) ∧
    (∀ k, σ.symplecticArea sphereTwoOrientation (u k) contMDiff_const = 0) ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Z : Finset S²) (u_inf : ↑(Set.univ \ (Z : Set S²)) → ℝ × ℝ),
        ¬ ∀ p, Filter.Tendsto (fun k ↦ u (φ k) p.1) Filter.atTop (nhds (u_inf p))) ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Z : Finset S²) (u_inf : C(↑(Set.univ \ (Z : Set S²)), ℝ × ℝ)),
        ¬ Filter.Tendsto
            (fun k ↦ (⟨fun p : ↑(Set.univ \ (Z : Set S²)) ↦ u (φ k) p.1,
              continuous_const⟩ : C(↑(Set.univ \ (Z : Set S²)), ℝ × ℝ)))
            Filter.atTop (nhds u_inf)) := by
  intro σ J u
  have hJ : J = (AlmostComplexStructure.product ℝ).constSmooth :=
    SmoothAlmostComplexStructure.ext_almostComplexStructureAt fun x ↦
      (SmoothAlmostComplexStructure.product_almostComplexStructureAt x).trans
        (AlmostComplexStructure.constSmooth_almostComplexStructureAt _ x).symm
  have hno_ptwise : ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Z : Finset S²) (u_inf : ↑(Set.univ \ (Z : Set S²)) → ℝ × ℝ),
        ¬ ∀ p, Filter.Tendsto (fun k ↦ u (φ k) p.1) Filter.atTop (nhds (u_inf p)) := by
    intro φ hφ Z u_inf hlim
    have := infinite_sphere_two
    obtain ⟨p₀, hp₀⟩ : (Set.univ \ (Z : Set S²)).Nonempty :=
      (Set.infinite_univ.sdiff Z.finite_toSet).nonempty
    have hfst : Filter.Tendsto (fun k ↦ (φ k : ℝ)) Filter.atTop (nhds (u_inf ⟨p₀, hp₀⟩).1) :=
      continuous_fst.continuousAt.tendsto.comp (hlim ⟨p₀, hp₀⟩)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hfst (isOpen_Iio.mem_nhds (lt_add_one _)))
    let k := max N (Nat.ceil ((u_inf ⟨p₀, hp₀⟩).1 + 1))
    have hk1 : (φ k : ℝ) < (u_inf ⟨p₀, hp₀⟩).1 + 1 := hN k (le_max_left _ _)
    have hk2 : (u_inf ⟨p₀, hp₀⟩).1 + 1 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N _)
    have hk3 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
    linarith
  refine ⟨SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ)),
    hJ ▸ SymplecticForm.tames_constSmooth_iff.mpr (stdSymplecticForm_tames_product (V := ℝ)),
    fun _ ↦ isPseudoholomorphic_const _ _ _, fun _ ↦ SmoothTwoForm.symplecticArea_const _ _ _,
    hno_ptwise, fun φ hφ Z u_inf hlim ↦ hno_ptwise φ hφ Z u_inf fun p ↦
      (continuous_eval_const p).continuousAt.tendsto.comp hlim⟩

/-- The circle `AddCircle (1 : ℝ)` is infinite. -/
private theorem infinite_addCircle_one : Infinite (AddCircle (1 : ℝ)) := by
  let f : ℕ → AddCircle (1 : ℝ) := fun n ↦ ((1 / ((n : ℝ) + 2) : ℝ) : AddCircle (1 : ℝ))
  refine Infinite.of_injective f fun m n h ↦ ?_
  have hmem (j : ℕ) : 1 / ((j : ℝ) + 2) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one (by positivity)]; linarith⟩
  have h0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem m) (hmem n)).mp h
  have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
  exact_mod_cast add_right_cancel
    (show (m : ℝ) + 2 = (n : ℝ) + 2 by field_simp [hm0, hn0] at h0; linarith)

/-- Derivative of $(x, y) \mapsto ((k + 1) \cdot x, (k + 1) \cdot y)$ on the unit two-torus. -/
private theorem hasMFDerivAt_torusCover (k : ℕ) (p : T²) :
    HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ))
      (fun q : T² ↦ ((k + 1 : ℕ) • q.1, (k + 1 : ℕ) • q.2)) p
      (((k : ℝ) + 1) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
  have hmul : (fun x : AddCircle (1 : ℝ) ↦ (k + 1 : ℕ) • x) =
      fun x : AddCircle (1 : ℝ) ↦ ((k + 1 : ℕ) : ℤ) • x :=
    funext fun x ↦ (natCast_zsmul x (k + 1)).symm
  have hd1 (x : AddCircle (1 : ℝ)) :
      HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle (1 : ℝ) ↦ (k + 1 : ℕ) • y) x
        (((k : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [hmul]
    refine ((TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) (n := ∞) ((k + 1 : ℕ) : ℤ)).mdifferentiable
      (by simp) x).hasMFDerivAt.congr_mfderiv ?_
    rw [AddCircle.mfderiv_zsmul]
    apply ContinuousLinearMap.ext; intro v
    change ((k + 1 : ℕ) : ℤ) • v = ((k : ℝ) + 1) • v
    simp [zsmul_eq_mul]
  refine (((hd1 p.1).comp p (hasMFDerivAt_fst p)).prodMk
    ((hd1 p.2).comp p (hasMFDerivAt_snd p))).congr_mfderiv ?_
  apply ContinuousLinearMap.ext; intro w; exact Prod.ext rfl rfl

/-- **Sharpness counterexample 2 (Dropping the uniform energy bound $E$).** On the closed unit
symplectic two-torus $(T^2, ds \wedge dt, j_0)$, the degree-$(k + 1)^2$ holomorphic self-covers
$u_k(x, y) = ((k + 1) \cdot x, (k + 1) \cdot y)$ are smooth $j_0$-holomorphic curves with area
$(k + 1)^2$, and no strictly increasing subsequence converges in the compact-open topology on
$T^2 \setminus Z$ for any finite $Z \subseteq T^2$ and any continuous limit map $u_\infty$. -/
theorem not_gromov_compactness_unbounded_energy :
    let σ : SmoothTwoForm (𝓘(ℝ).prod 𝓘(ℝ)) T² :=
      SmoothForm.wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm (1 : ℝ)))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (1 : ℝ)))
    let J : SmoothAlmostComplexStructure (𝓘(ℝ).prod 𝓘(ℝ)) T² :=
      SmoothAlmostComplexStructure.addCircleProd (1 : ℝ) (1 : ℝ)
    let o : Manifold.Orientation (𝓘(ℝ).prod 𝓘(ℝ)) T² (Fin 2) :=
      (AddCircle.orientation (1 : ℝ)).prod (AddCircle.orientation (1 : ℝ))
    let u : ℕ → T² → T² := fun k p ↦ ((k + 1 : ℕ) • p.1, (k + 1 : ℕ) • p.2)
    σ.IsSymplectic ∧ σ.Tames J ∧
    (∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x)),
      b 1 = J x (b 0) → b.orientation = o.orientationAt x) ∧
    (∀ k, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (u k)) ∧
    (∀ k, IsPseudoholomorphic J J (u k)) ∧
    (∀ k (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (u k)),
      σ.symplecticArea o (u k) hu = ((k : ℝ) + 1) ^ 2) ∧
    (∀ (hu : ∀ k, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (u k))
      (φ : ℕ → ℕ), StrictMono φ →
      ∀ (Z : Finset T²) (u_inf : C(↑(Set.univ \ (Z : Set T²)), T²)),
        ¬ Filter.Tendsto
            (fun n ↦ (⟨fun p : ↑(Set.univ \ (Z : Set T²)) ↦ u (φ n) p.1,
              (hu (φ n)).continuous.comp continuous_subtype_val⟩ :
                C(↑(Set.univ \ (Z : Set T²)), T²)))
            Filter.atTop (nhds u_inf)) := by
  intro σ J o u
  have hsymp : σ.IsSymplectic := by
    rw [SmoothTwoForm.isSymplectic_iff_forall_ne_zero_of_finrank_eq_two
      (by simp [Module.finrank_prod])]
    intro x hx
    let v₁ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := (1, 0)
    let v₂ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := (0, 1)
    have hval := AddCircle.eval₂_wedge_timeForm (1 : ℝ) (1 : ℝ) x v₁ v₂
    have h0 : SmoothBundleForm.eval₂ σ x v₁ v₂ = 0 := by
      rw [SmoothBundleForm.eval₂_apply, hx]; rfl
    dsimp only [v₁, v₂] at hval; linarith
  have htame : σ.Tames J := by
    rw [SmoothTwoForm.tames_iff]; intro x v hv
    rw [SmoothAlmostComplexStructure.addCircleProd_apply,
      AddCircle.eval₂_wedge_timeForm (1 : ℝ) (1 : ℝ) x v (-v.2, v.1)]
    dsimp only
    rcases (show v.1 ≠ 0 ∨ v.2 ≠ 0 by by_contra! h; exact hv (Prod.ext h.1 h.2)) with h1 | h2
    · linarith [mul_self_pos.mpr h1, mul_self_nonneg v.2]
    · linarith [mul_self_nonneg v.1, mul_self_pos.mpr h2]
  have ho : ∀ x (b : Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x)),
      b 1 = J x (b 0) → b.orientation = o.orientationAt x := by
    intro x b hb
    rw [AddCircle.orientationAt_orientation_prod_orientation]
    let b' : Basis (Fin 2) ℝ (ℝ × ℝ) := b
    change b'.orientation = (Basis.finTwoProd ℝ).orientation
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_fin_two]
    have hb' : b' 1 = (-(b' 0).2, (b' 0).1) :=
      hb.trans (SmoothAlmostComplexStructure.addCircleProd_apply _ _ _ _)
    simp only [Basis.toMatrix_apply, Basis.coe_finTwoProd_repr, hb',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases (show (b' 0).1 ≠ 0 ∨ (b' 0).2 ≠ 0 by
      by_contra! h; exact b'.ne_zero 0 (Prod.ext h.1 h.2)) with h1 | h2
    · linarith [mul_self_pos.mpr h1, mul_self_nonneg (b' 0).2]
    · linarith [mul_self_nonneg (b' 0).1, mul_self_pos.mpr h2]
  have hsmooth (k : ℕ) : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (u k) := by
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun x : AddCircle (1 : ℝ) ↦ (k + 1 : ℕ) • x) := by
      rw [show (fun x : AddCircle (1 : ℝ) ↦ (k + 1 : ℕ) • x) =
        fun x ↦ ((k + 1 : ℕ) : ℤ) • x from funext fun x ↦ (natCast_zsmul x (k + 1)).symm]
      exact TauCeti.contMDiff_zsmul ((k + 1 : ℕ) : ℤ)
    exact (h1.comp contMDiff_fst).prodMk (h1.comp contMDiff_snd)
  have hhol (k : ℕ) : IsPseudoholomorphic J J (u k) :=
    isPseudoholomorphic_iff.mpr fun p ↦
      isPseudoholomorphicAt_of_hasMFDerivAt (hasMFDerivAt_torusCover k p) fun w ↦ by
        rw [SmoothAlmostComplexStructure.addCircleProd_apply,
          SmoothAlmostComplexStructure.addCircleProd_apply]
        exact Prod.ext (by change ((k : ℝ) + 1) * (-w.2) = -(((k : ℝ) + 1) * w.2); ring) rfl
  have harea (k : ℕ) (hu : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (u k)) :
      σ.symplecticArea o (u k) hu = ((k : ℝ) + 1) ^ 2 := by
    have hpull : (SmoothForm.mpullback (u k) hu σ).1 = (((k : ℝ) + 1) ^ 2) • σ.1 := by
      funext p; ext v
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]; change _ = (((k : ℝ) + 1) ^ 2) * (σ.1 p ![v 0, v 1])
      rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
        SmoothForm.eval₂_mpullback, (hasMFDerivAt_torusCover k p).mfderiv,
        AddCircle.eval₂_wedge_timeForm (1 : ℝ) (1 : ℝ),
        AddCircle.eval₂_wedge_timeForm (1 : ℝ) (1 : ℝ)]
      change (((k : ℝ) + 1) * (v 0).1) * (((k : ℝ) + 1) * (v 1).2) -
        (((k : ℝ) + 1) * (v 1).1) * (((k : ℝ) + 1) * (v 0).2) =
        (((k : ℝ) + 1) ^ 2) * ((v 0).1 * (v 1).2 - (v 1).1 * (v 0).2)
      ring
    rw [SmoothTwoForm.symplecticArea_def, hpull, integralTopForm_smul,
      AddCircle.integralTopForm_wedge_timeForm (1 : ℝ) (1 : ℝ), one_mul, mul_one]
  refine ⟨hsymp, htame, ho, hsmooth, hhol, harea, ?_⟩
  intro _ φ hφ Z u_inf hlim
  have := infinite_addCircle_one
  obtain ⟨y₀, hy₀⟩ : (Set.univ \ ((Z.image Prod.snd : Finset (AddCircle (1 : ℝ))) :
      Set (AddCircle (1 : ℝ)))).Nonempty :=
    (Set.infinite_univ.sdiff (Z.image Prod.snd).finite_toSet).nonempty
  have hy₀_mem (x : AddCircle (1 : ℝ)) : (x, y₀) ∈ Set.univ \ (Z : Set T²) :=
    ⟨Set.mem_univ _, fun hxZ ↦ hy₀.2
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y₀), Finset.mem_coe.mp hxZ, rfl⟩))⟩
  let γ : ℝ → ↑(Set.univ \ (Z : Set T²)) :=
    fun t ↦ ⟨((t : AddCircle (1 : ℝ)), y₀), hy₀_mem (t : AddCircle (1 : ℝ))⟩
  have hγ_cont : Continuous γ :=
    ((continuous_quot_mk.comp continuous_id).prodMk continuous_const).subtype_mk _
  let g : ℝ → AddCircle (1 : ℝ) := fun t ↦ (u_inf (γ t)).1
  have hg_cont : Continuous g := continuous_fst.comp (u_inf.continuous.comp hγ_cont)
  let q : AddCircle (1 : ℝ) := g 0 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hq_ne : g 0 ≠ q := by
    intro h
    have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simpa [q] using congrArg (fun a : AddCircle (1 : ℝ) ↦ a - g 0) h.symm
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hhalf
    obtain ⟨m, hm⟩ := hhalf
    have h2 : (2 * m : ℤ) = 1 := by
      have hm' : (m : ℝ) = 1 / 2 := by simpa using hm
      exact_mod_cast (show ((2 * m : ℤ) : ℝ) = (1 : ℝ) by push_cast; linarith)
    omega
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage hg_cont) 0 (by simpa using hq_ne)
  have hmaps : Set.MapsTo u_inf (γ '' Set.Icc (0 : ℝ) (δ / 2)) (Prod.fst ⁻¹' {q}ᶜ) := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact hδ_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    ContinuousMap.tendsto_nhds_compactOpen.mp hlim (γ '' Set.Icc (0 : ℝ) (δ / 2))
      (isCompact_Icc.image hγ_cont) (Prod.fst ⁻¹' {q}ᶜ)
      (isOpen_compl_singleton.preimage continuous_fst) hmaps
  let n := max N (Nat.ceil (2 / δ))
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective q
  let t : ℝ := Int.fract r / ((φ n : ℝ) + 1)
  have hpos_den : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
  have hge : 2 / δ ≤ (φ n : ℝ) + 1 :=
    (Nat.le_ceil _).trans <| by
      have h1 : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
      have h2 : (Nat.ceil (2 / δ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N _
      linarith
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (δ / 2) := by
    refine ⟨div_nonneg (Int.fract_nonneg r) hpos_den.le, (div_le_iff₀ hpos_den).mpr ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ δ / 2)
    have hsimp : δ / 2 * (2 / δ) = 1 := by field_simp [hδ_pos.ne']
    linarith [Int.fract_lt_one r]
  have hhit : (u (φ n) (γ t).1).1 = q := by
    change (φ n + 1 : ℕ) • (t : AddCircle (1 : ℝ)) = q
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul,
      show ((φ n + 1 : ℕ) : ℝ) * t = Int.fract r by
        simp only [t, Nat.cast_add, Nat.cast_one]; field_simp [hpos_den.ne'],
      ← hr, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨⌊r⌋, by rw [Int.fract, zsmul_eq_mul, mul_one]; ring⟩
  exact hN n (le_max_left _ _) ⟨t, ht_mem, rfl⟩ hhit

end SharpnessCounterexamples

/-! ### Derived corollaries of Gromov's compactness theorem -/

section Corollaries

/-- Transport compact-open convergence on `Set.univ \ ∅` to global convergence on `C`. -/
private theorem tendsto_compactOpen_of_bubblingSet_empty
    {C M : Type*} [TopologicalSpace C] [TopologicalSpace M] {f : ℕ → C(C, M)} {g : C(C, M)}
    (hlim : Filter.Tendsto
      (fun k ↦ (⟨fun p : ↑(Set.univ \ ((∅ : Finset C) : Set C)) ↦ f k p.1,
        (f k).continuous.comp continuous_subtype_val⟩ :
          C(↑(Set.univ \ ((∅ : Finset C) : Set C)), M)))
      Filter.atTop (nhds ⟨fun p ↦ g p.1, g.continuous.comp continuous_subtype_val⟩)) :
    Filter.Tendsto f Filter.atTop (nhds g) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen] at hlim ⊢
  intro K hK U hU hmaps
  let e : C → ↑(Set.univ \ ((∅ : Finset C) : Set C)) := fun c ↦ ⟨c, by simp⟩
  filter_upwards [hlim (e '' K) (hK.image (continuous_id.subtype_mk _)) U hU
    (by rintro _ ⟨c, hc, rfl⟩; exact hmaps hc)] with k hk c hc
  exact hk ⟨c, hc, rfl⟩

/-- **No-bubbling compactness below the energy quantum.** On any closed symplectic manifold
$(M, \sigma)$ with a tamed smooth almost complex structure $J$, there exists $\hbar > 0$ such that
every sequence of smooth $J$-holomorphic maps from a closed complex-oriented almost complex surface
with area bound $E < \hbar$ admits a subsequence converging globally ($Z = \emptyset$). -/
theorem gromov_compactness_no_bubbling_of_lt_quantum.{uE', uH', uM, uE, uH, uC}
    {E' : Type uE'} {H' : Type uH'} {M : Type uM}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    ∃ ħ : ℝ, 0 < ħ ∧
      ∀ {E : Type uE} {H : Type uH} {C : Type uC}
        [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
        [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
        (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2)),
        (∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
          b 1 = j c (b 0) → b.orientation = o.orientationAt c) →
        ∀ (E_bound : ℝ), E_bound < ħ →
        ∀ (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k)),
        (∀ k, IsPseudoholomorphic j J (u k)) →
        (∀ k, σ.symplecticArea o (u k) (hu k) ≤ E_bound) →
        ∃ (φ : ℕ → ℕ) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
          StrictMono φ ∧ IsPseudoholomorphic j J u_inf ∧
          σ.symplecticArea o u_inf hu_inf ≤ E_bound ∧
          Filter.Tendsto (fun k ↦ (⟨u (φ k), (hu (φ k)).continuous⟩ : C(C, M)))
            Filter.atTop (nhds ⟨u_inf, hu_inf.continuous⟩) := by
  obtain ⟨ħ, hħ, -, hcomp⟩ :=
    gromov_pseudoholomorphic_compactness.{uE', uH', uM, uE, uH, uC} σ hσ J htame
  refine ⟨ħ, hħ, fun j o ho E_bound hElt u hu hhol hE ↦ ?_⟩
  obtain ⟨φ, Z, u_inf, hu_inf, hφ, hhol_inf, -, hZcard, harea, hlim⟩ :=
    hcomp j o ho E_bound u hu hhol hE
  have hZ : Z = ∅ := by
    by_contra hne
    have hpos : (1 : ℝ) ≤ (Z.card : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    nlinarith
  subst hZ
  exact ⟨φ, u_inf, hu_inf, hφ, hhol_inf, by simpa using harea,
    tendsto_compactOpen_of_bubblingSet_empty hlim⟩

section TargetCorollaries

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [BoundarylessManifold I' M] [CompactSpace M] [T2Space M]

/-- **Sphere energy quantization.** On any closed symplectic manifold $(M, \sigma)$ with a tamed
smooth almost complex structure $J$, there exists $\hbar > 0$ bounding the symplectic area of all
nonconstant smooth $J$-holomorphic two-spheres from below. -/
theorem exists_pos_le_symplecticArea_of_isPseudoholomorphic_sphere
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J) :
    ∃ ħ : ℝ, 0 < ħ ∧
      ∀ (v : S² → M) (hv : ContMDiff (𝓡 2) I' ∞ v),
        IsPseudoholomorphic sphereAlmostComplexStructure J v →
        (¬ ∀ x y, v x = v y) → ħ ≤ σ.symplecticArea sphereTwoOrientation v hv := by
  obtain ⟨ħ, hħ, hsphere, -⟩ :=
    gromov_pseudoholomorphic_compactness.{_, _, _, 0, 0, 0} σ hσ J htame
  exact ⟨ħ, hħ, hsphere⟩

/-- **Global compactness on symplectically aspherical manifolds.** On any closed symplectically
aspherical manifold $(M, \sigma)$ with a tamed smooth almost complex structure $J$, bubbling is
excluded at every energy level: every uniformly energy-bounded sequence of smooth $J$-holomorphic
curves from a closed complex-oriented surface converges globally along a subsequence. -/
theorem gromov_compactness_no_bubbling_of_aspherical
    (σ : SmoothTwoForm I' M) (hσ : σ.IsSymplectic) (hσa : σ.IsSymplecticallyAspherical)
    (J : SmoothAlmostComplexStructure I' M) (htame : σ.Tames J)
    {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
    [BoundarylessManifold I C] [CompactSpace C] [T2Space C]
    (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2))
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (E_bound : ℝ) (u : ℕ → C → M) (hu : ∀ k, ContMDiff I I' ∞ (u k))
    (hhol : ∀ k, IsPseudoholomorphic j J (u k))
    (hE : ∀ k, σ.symplecticArea o (u k) (hu k) ≤ E_bound) :
    ∃ (φ : ℕ → ℕ) (u_inf : C → M) (hu_inf : ContMDiff I I' ∞ u_inf),
      StrictMono φ ∧ IsPseudoholomorphic j J u_inf ∧
      σ.symplecticArea o u_inf hu_inf ≤ E_bound ∧
      Filter.Tendsto (fun k ↦ (⟨u (φ k), (hu (φ k)).continuous⟩ : C(C, M)))
        Filter.atTop (nhds ⟨u_inf, hu_inf.continuous⟩) := by
  obtain ⟨ħ, hħ, -, hcomp⟩ := gromov_pseudoholomorphic_compactness σ hσ J htame
  obtain ⟨φ, Z, u_inf, hu_inf, hφ, hhol_inf, hbub, -, harea, hlim⟩ :=
    hcomp j o ho E_bound u hu hhol hE
  have hZ : Z = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨v_z, hv_z, -, -, hħ_le, -⟩ := hbub z hz
    rw [hσa v_z hv_z] at hħ_le; linarith
  subst hZ
  exact ⟨φ, u_inf, hu_inf, hφ, hhol_inf, by simpa using harea,
    tendsto_compactOpen_of_bubblingSet_empty hlim⟩

end TargetCorollaries

end Corollaries

end TauCeti

end
