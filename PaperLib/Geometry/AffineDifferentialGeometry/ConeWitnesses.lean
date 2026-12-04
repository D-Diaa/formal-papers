module

public import PaperLib.Geometry.AffineDifferentialGeometry.LorentzModel.Boost
public import PaperLib.Geometry.AffineDifferentialGeometry.LorentzModel.Cone
public import PaperLib.Geometry.AffineDifferentialGeometry.LorentzModel.Hyperbola
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Convex-Projective Predicate Witnesses and Affine-Sphere Sharpness Counterexamples

Explicit proved under standard Lean axioms non-vacuity and non-tautology witnesses for every
convex-projective and
hyperbolic-affine-sphere predicate on `[Nontrivial]` carriers, hypothesis-sharpness counterexamples
showing that dropping parameter positivity, Blaschke normalization, curvature-parameter equality,
metric completeness, or cone sharpness causes the corresponding theorem to fail, and the
3-dimensional lens cone demonstrating sharpness of divisibility in Benoist--Loftin duality.

## Main definitions

- `TauCeti.lightConePosSupportFunctional2`, `TauCeti.openUnitInterval1`.
- `TauCeti.lensCone3`, `TauCeti.lensConeSupportPlus`, `TauCeti.lensConeSupportMinus`.

## Main results

- Dimension-1 joint witness & predicate witnesses:
  `exists_complete_contractible_hyperbolicAffineSphere_dim1`, `isLineFreeCone_futureLightCone2`,
  `not_isLineFreeCone_fullCone_futureLightCone2`,
  `isStrictlyConvexProjectiveDomain_futureLightCone2`,
  `isProperlyConvexProjectiveDomain_futureLightCone2`,
  `not_isProperlyConvexProjectiveDomain_univ2`,
  `not_isStrictlyConvexProjectiveDomain_positiveOctant3`,
  `isPosSupportingFunctionalAt_futureLightCone2`,
  `not_isPosSupportingFunctionalAt_futureLightCone2_fst`,
  `isSupportingFunctionalAt_futureLightCone2`,
  `not_isSupportingFunctionalAt_futureLightCone2_fst`,
  `isProperlyConvexProjectiveQuotient_futureLightCone2`,
  `not_isProperlyConvexProjectiveQuotient_futureLightCone2_top`,
  `not_isAsymptoticToCone_neg_unitHyperbola`, and existential `[Nontrivial]` pairs for each
  predicate.
- Sharpness counterexamples: `not_isHyperbolicAffineSphere_of_nonpos`,
  `not_isHyperbolicAffineSphere_neg_one`, `isHyperbolicAffineSphere_two_smul_unitHyperbola`,
  `isAsymptoticToCone_two_smul_unitHyperbola`, `not_isBlaschkeNormalized_two_smul_unitHyperbola`,
  `disjoint_range_two_smul_unitHyperbola`, `disjoint_range_hyperbolaImm_one_sixteen`,
  `connectedSpace_openUnitInterval1`,
  `isHyperbolicAffineSphere_unitHyperbola_openUnitInterval1`,
  `isBlaschkeNormalized_unitHyperbola_openUnitInterval1`, `not_completeSpace_openUnitInterval1`,
  `not_isProperMap_unitHyperbola_openUnitInterval1`,
  `not_isAsymptoticToCone_unitHyperbola_openUnitInterval1`.
- 3D lens cone sharpness: `closure_lensCone3_eq`, `isSharpConvexCone_lensCone3`,
  `isStrictlyConvexCone_lensCone3`, `isPosSupportingFunctionalAt_lensConeSupportPlus`,
  `isPosSupportingFunctionalAt_lensConeSupportMinus`, `lensConeSupportPlus_ne_smul_minus`,
  `not_isStrictlyConvexCone_openDualCone_lensCone3`.
-/

@[expose] public section

open Bornology Bundle Filter Function Manifold Metric Set Topology
open scoped Bundle ContDiff LinearAlgebra.Projectivization Manifold Pointwise Submodule

namespace TauCeti

/-! ### Non-vacuity and non-tautology predicate witnesses -/

section PredicateWitnesses

/-- Unconditional 1-dimensional joint witness satisfying all conclusions of the hyperbolic affine
sphere classification, uniqueness, completeness, Legendre duality, and Benoist--Loftin duality
theorems on `(EuclideanSpace ℝ (Fin 1), std)` in `(ℝ × ℝ, planarVolumeForm)`. -/
theorem exists_complete_contractible_hyperbolicAffineSphere_dim1 :
    ∃ (M : Type) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : ContractibleSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M)
      (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (vol : AlternatingMap ℝ V ℝ (Fin 2)) (C : Set V)
      (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V))
      (f : ℝ → M → V) (ν : ℝ → M → StrongDual ℝ V),
      Module.finrank ℝ V = 2 ∧ vol ≠ 0 ∧
        IsStrictlyConvexCone C ∧ IsStrictlyConvexCone (openDualCone C) ∧
        IsDivisibleConvexCone C Γ ∧
        ∀ lam : ℝ, 0 < lam →
          IsHyperbolicAffineSphere 1 (f lam) (ν lam) lam ∧
          IsBlaschkeNormalized vol (f lam) lam ∧
          IsAsymptoticToCone C (f lam) ∧ HasUniqueAsymptoticSharpCone (f lam) ∧
          HasLegendreDualInOpenDualCone vol C (f lam) (ν lam) lam :=
  ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ℝ × ℝ, inferInstance, inferInstance, inferInstance,
    planarVolumeForm, futureLightCone2, lorentzBoostSubgroup2, hyperbolaImm, hyperbolaConormal,
    by simp, planarVolumeForm_ne_zero, isStrictlyConvexCone_futureLightCone2,
    isStrictlyConvexCone_openDualCone_futureLightCone2, isDivisibleConvexCone_futureLightCone2,
    fun _ hlam ↦ ⟨isHyperbolicAffineSphere_hyperbola hlam, isBlaschkeNormalized_hyperbola hlam,
      isAsymptoticToCone_hyperbola hlam, hasUniqueAsymptoticSharpCone_hyperbola hlam,
      hasLegendreDualInOpenDualCone_hyperbola hlam⟩⟩

/-- Positive witness: `futureLightCone2` is a line-free cone in `ℝ × ℝ`. -/
theorem isLineFreeCone_futureLightCone2 : IsLineFreeCone futureLightCone2 :=
  isSharpConvexCone_futureLightCone2.isLineFreeCone

/-- Negative witness: `fullCone futureLightCone2` is not line-free. -/
theorem not_isLineFreeCone_fullCone_futureLightCone2 :
    ¬ IsLineFreeCone (fullCone futureLightCone2) := fun hlf ↦
  hlf.neg_notMem (v := ((1 : ℝ), (0 : ℝ))) (Or.inl (by simp)) (Or.inr (by simp))

/-- Existential non-vacuity witness for `IsLineFreeCone` on a nontrivial additive group. -/
theorem exists_nontrivial_isLineFreeCone :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Nontrivial V) (C : Set V),
      C.Nonempty ∧ IsLineFreeCone C :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, futureLightCone2, ⟨(1, 0), by simp⟩,
    isLineFreeCone_futureLightCone2⟩

/-- Existential non-tautology witness for `IsLineFreeCone` on a nontrivial additive group. -/
theorem exists_nontrivial_not_isLineFreeCone :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Nontrivial V) (C : Set V),
      (0 : V) ∉ C ∧ C.Nonempty ∧ ¬ IsLineFreeCone C :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, fullCone futureLightCone2,
    by simp, ⟨(1, 0), Or.inl (by simp)⟩, not_isLineFreeCone_fullCone_futureLightCone2⟩

/-- Positive witness: `projectivizeCone futureLightCone2` is a strictly convex projective domain. -/
theorem isStrictlyConvexProjectiveDomain_futureLightCone2 :
    IsStrictlyConvexProjectiveDomain (projectivizeCone futureLightCone2) :=
  ⟨futureLightCone2, isStrictlyConvexCone_futureLightCone2, rfl⟩

/-- Positive witness: `projectivizeCone futureLightCone2` is a properly convex projective domain. -/
theorem isProperlyConvexProjectiveDomain_futureLightCone2 :
    IsProperlyConvexProjectiveDomain (projectivizeCone futureLightCone2) :=
  isStrictlyConvexProjectiveDomain_futureLightCone2.isProperlyConvexProjectiveDomain

/-- Negative witness: `Set.univ : Set (ℙ ℝ (ℝ × ℝ))` is not a properly convex projective domain. -/
theorem not_isProperlyConvexProjectiveDomain_univ2 :
    ¬ IsProperlyConvexProjectiveDomain (Set.univ : Set (ℙ ℝ (ℝ × ℝ))) := by
  rintro ⟨C, hC, huniv⟩
  obtain ⟨φ₀, hφ₀⟩ := nonempty_openDualCone hC; obtain ⟨u, huC⟩ := hC.nonempty
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ (pos_of_mem_openDualCone hC hφ₀ huC).ne' (by simp [h0])
  have hφ₀_apply : ∀ w : ℝ × ℝ, φ₀ w = φ₀ (1, 0) * w.1 + φ₀ (0, 1) * w.2 := fun w ↦ by
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    simp [mul_comm]
  let v₀ : ℝ × ℝ := (-φ₀ (0, 1), φ₀ (1, 0))
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hφ₀_ne <| ContinuousLinearMap.ext fun w ↦ by
    have h1 : φ₀ (0, 1) = 0 := neg_eq_zero.mp (congrArg Prod.fst h0)
    have h2 : φ₀ (1, 0) = 0 := congrArg Prod.snd h0
    rw [hφ₀_apply w]; simp [h1, h2]
  have hφ₀_v₀ : φ₀ v₀ = 0 := by rw [hφ₀_apply v₀]; dsimp [v₀]; ring
  have hv₀_full : v₀ ∈ fullCone C := by
    rw [← hC.fullRadialLift_projectivizeCone]; exact ⟨hv₀_ne, huniv ▸ mem_univ _⟩
  rcases hv₀_full with h1 | h2
  · exact (pos_of_mem_openDualCone hC hφ₀ h1).ne' hφ₀_v₀
  · have hp := pos_of_mem_openDualCone hC hφ₀ h2; rw [map_neg, hφ₀_v₀, neg_zero] at hp
    exact lt_irrefl 0 hp

private lemma nontrivial_projectivization2 : Nontrivial (ℙ ℝ (ℝ × ℝ)) :=
  ⟨⟨Projectivization.mk ℝ ((1 : ℝ), (0 : ℝ)) (by simp),
    Projectivization.mk ℝ ((0 : ℝ), (1 : ℝ)) (by simp), fun h ↦ by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
      have h1 : a * 0 = 1 := congrArg Prod.fst ha; simp at h1⟩⟩

/-- Existential non-vacuity witness for `IsProperlyConvexProjectiveDomain`. -/
theorem exists_nontrivial_isProperlyConvexProjectiveDomain :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial (ℙ ℝ V))
      (Ω : Set (ℙ ℝ V)), IsProperlyConvexProjectiveDomain Ω :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, nontrivial_projectivization2,
    projectivizeCone futureLightCone2, isProperlyConvexProjectiveDomain_futureLightCone2⟩

/-- Existential non-tautology witness for `IsProperlyConvexProjectiveDomain`. -/
theorem exists_nontrivial_not_isProperlyConvexProjectiveDomain :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial (ℙ ℝ V))
      (Ω : Set (ℙ ℝ V)), IsOpen Ω ∧ Ω.Nonempty ∧ ¬ IsProperlyConvexProjectiveDomain Ω :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, nontrivial_projectivization2, Set.univ, isOpen_univ,
    ⟨Projectivization.mk ℝ ((1 : ℝ), (0 : ℝ)) (by simp), mem_univ _⟩,
    not_isProperlyConvexProjectiveDomain_univ2⟩

/-- Negative witness: `projectivizeCone positiveOctant3` is properly convex but not strictly
convex. -/
theorem not_isStrictlyConvexProjectiveDomain_positiveOctant3 :
    ¬ IsStrictlyConvexProjectiveDomain (projectivizeCone positiveOctant3) := by
  rintro ⟨C, hSC, hproj_eq⟩
  have hfull : fullCone C = fullCone positiveOctant3 := by
    rw [← hSC.1.fullRadialLift_projectivizeCone, ← hproj_eq,
      isSharpConvexCone_positiveOctant3.fullRadialLift_projectivizeCone]
  rcases hSC.1.eq_or_eq_neg_of_fullCone_eq isSharpConvexCone_positiveOctant3 hfull with rfl | rfl
  · exact not_isStrictlyConvexCone_positiveOctant3 hSC
  · exact not_isStrictlyConvexCone_positiveOctant3 (by simpa using hSC.neg)

/-- Existential non-vacuity witness for `IsStrictlyConvexProjectiveDomain`. -/
theorem exists_nontrivial_isStrictlyConvexProjectiveDomain :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial (ℙ ℝ V))
      (Ω : Set (ℙ ℝ V)), IsStrictlyConvexProjectiveDomain Ω :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, nontrivial_projectivization2,
    projectivizeCone futureLightCone2, isStrictlyConvexProjectiveDomain_futureLightCone2⟩

/-- Existential non-tautology witness for `IsStrictlyConvexProjectiveDomain`. -/
theorem exists_nontrivial_not_isStrictlyConvexProjectiveDomain :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial (ℙ ℝ V))
      (Ω : Set (ℙ ℝ V)),
      IsProperlyConvexProjectiveDomain Ω ∧ ¬ IsStrictlyConvexProjectiveDomain Ω :=
  ⟨ℝ × ℝ × ℝ, inferInstance, inferInstance,
    ⟨⟨Projectivization.mk ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ)) (by simp),
      Projectivization.mk ℝ ((0 : ℝ), (1 : ℝ), (0 : ℝ)) (by simp), fun h ↦ by
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
        have h1 : a * 0 = 1 := congrArg Prod.fst ha; simp at h1⟩⟩,
    projectivizeCone positiveOctant3,
    isSharpConvexCone_positiveOctant3.isProperlyConvexProjectiveDomain,
    not_isStrictlyConvexProjectiveDomain_positiveOctant3⟩

/-- Model positive supporting functional `φ₀(t, x) = t - x` of `futureLightCone2` at `(1, 1)`. -/
def lightConePosSupportFunctional2 : StrongDual ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Definitional equality for `lightConePosSupportFunctional2`. -/
lemma lightConePosSupportFunctional2_def :
    lightConePosSupportFunctional2 =
      ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ := rfl

/-- Evaluation of `lightConePosSupportFunctional2` at `(t, x)`: `w.1 - w.2`. -/
@[simp, grind =] lemma lightConePosSupportFunctional2_apply (w : ℝ × ℝ) :
    lightConePosSupportFunctional2 w = w.1 - w.2 := rfl

private lemma fst_strongDual_ne_zero :
    (ContinuousLinearMap.fst ℝ ℝ ℝ : StrongDual ℝ (ℝ × ℝ)) ≠ 0 := fun h0 ↦ by
  have h1 : (ContinuousLinearMap.fst ℝ ℝ ℝ : StrongDual ℝ (ℝ × ℝ)) (1, 0) = 0 := by rw [h0]; rfl
  simp at h1

/-- Positive witness: `lightConePosSupportFunctional2` supports `futureLightCone2` at `(1, 1)`. -/
theorem isPosSupportingFunctionalAt_futureLightCone2 :
    IsPosSupportingFunctionalAt futureLightCone2 (1, 1) lightConePosSupportFunctional2 := by
  refine ⟨by simp, fun h0 ↦ by
      have h1 : lightConePosSupportFunctional2 (1, 0) = 0 := by rw [h0]; rfl
      simp at h1,
    by rw [frontier_futureLightCone2_eq]; simp, by simp, fun w hw ↦ ?_⟩
  rw [closure_futureLightCone2_eq] at hw; have hle : |w.2| ≤ w.1 := hw
  simp only [lightConePosSupportFunctional2_apply]; linarith [le_abs_self w.2]

/-- Negative witness: `fst` does not positively support `futureLightCone2` at `(1, 1)`. -/
theorem not_isPosSupportingFunctionalAt_futureLightCone2_fst :
    ¬ IsPosSupportingFunctionalAt futureLightCone2 (1, 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
  fun h ↦ by have h0 := h.2.2.2.1; simp at h0

/-- Existential non-vacuity witness for `IsPosSupportingFunctionalAt`. -/
theorem exists_nontrivial_isPosSupportingFunctionalAt :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (v : V) (φ : StrongDual ℝ V),
      IsSharpConvexCone C ∧ IsPosSupportingFunctionalAt C v φ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, futureLightCone2, (1, 1),
    lightConePosSupportFunctional2, isSharpConvexCone_futureLightCone2,
    isPosSupportingFunctionalAt_futureLightCone2⟩

/-- Existential non-tautology witness for `IsPosSupportingFunctionalAt`. -/
theorem exists_nontrivial_not_isPosSupportingFunctionalAt :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (v : V) (φ : StrongDual ℝ V),
      IsSharpConvexCone C ∧ v ≠ 0 ∧ v ∈ frontier C ∧ φ ≠ 0 ∧
        ¬ IsPosSupportingFunctionalAt C v φ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, futureLightCone2, (1, 1),
    ContinuousLinearMap.fst ℝ ℝ ℝ, isSharpConvexCone_futureLightCone2, by simp,
    by rw [frontier_futureLightCone2_eq]; simp, fst_strongDual_ne_zero,
    not_isPosSupportingFunctionalAt_futureLightCone2_fst⟩

/-- Positive witness: `-lightConePosSupportFunctional2` supports `fullCone futureLightCone2`
at `(-1, -1)`. -/
theorem isSupportingFunctionalAt_futureLightCone2 :
    IsSupportingFunctionalAt futureLightCone2 (-1, -1) (-lightConePosSupportFunctional2) :=
  Or.inr (Or.inr (by simpa using isPosSupportingFunctionalAt_futureLightCone2))

/-- Negative witness: `fst` does not support `fullCone futureLightCone2` at `(1, 1)`. -/
theorem not_isSupportingFunctionalAt_futureLightCone2_fst :
    ¬ IsSupportingFunctionalAt futureLightCone2 (1, 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
  fun h ↦ by have h0 := h.apply_eq_zero; simp at h0

/-- Existential non-vacuity witness for `IsSupportingFunctionalAt`. -/
theorem exists_nontrivial_isSupportingFunctionalAt :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (v : V) (φ : StrongDual ℝ V),
      IsSharpConvexCone C ∧ IsSupportingFunctionalAt C v φ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, futureLightCone2, (-1, -1),
    -lightConePosSupportFunctional2, isSharpConvexCone_futureLightCone2,
    isSupportingFunctionalAt_futureLightCone2⟩

/-- Existential non-tautology witness for `IsSupportingFunctionalAt`. -/
theorem exists_nontrivial_not_isSupportingFunctionalAt :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (v : V) (φ : StrongDual ℝ V),
      IsSharpConvexCone C ∧ v ≠ 0 ∧ v ∈ frontier C ∧ φ ≠ 0 ∧
        ¬ IsSupportingFunctionalAt C v φ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, futureLightCone2, (1, 1),
    ContinuousLinearMap.fst ℝ ℝ ℝ, isSharpConvexCone_futureLightCone2, by simp,
    by rw [frontier_futureLightCone2_eq]; simp, fst_strongDual_ne_zero,
    not_isSupportingFunctionalAt_futureLightCone2_fst⟩

/-- Positive witness: `(futureLightCone2, lorentzBoostSubgroup2)` is a properly convex projective
quotient. -/
theorem isProperlyConvexProjectiveQuotient_futureLightCone2 :
    IsProperlyConvexProjectiveQuotient futureLightCone2 lorentzBoostSubgroup2 :=
  isDivisibleConvexCone_futureLightCone2.1

private lemma lorentzBoostGL_one_ne_one : lorentzBoostGL 1 ≠ 1 := fun h1 ↦ by
  have h2 : Real.sinh 1 = 0 := by
    simpa using congrArg Prod.snd (congrArg (· • ((1 : ℝ), (0 : ℝ))) h1)
  exact (Real.sinh_pos_iff.mpr zero_lt_one).ne' h2

/-- Negative witness: `⊤` does not define a properly convex projective quotient on
`futureLightCone2`. -/
theorem not_isProperlyConvexProjectiveQuotient_futureLightCone2_top :
    ¬ IsProperlyConvexProjectiveQuotient futureLightCone2 ⊤ := fun hquot ↦ by
  let negId : LinearMap.GeneralLinearGroup ℝ (ℝ × ℝ) :=
    Units.mk (-1) (-1) (by ext <;> simp) (by ext <;> simp)
  have hmem := hquot.2.1 negId (Subgroup.mem_top negId) (1, 0) (by simp)
  rw [show negId • ((1 : ℝ), (0 : ℝ)) = (-1, 0) by
    change (-1 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (1, 0) = (-1, 0); ext <;> simp,
    mem_futureLightCone2_iff, abs_zero] at hmem; linarith

/-- Existential non-vacuity witness for `IsProperlyConvexProjectiveQuotient`. -/
theorem exists_nontrivial_isProperlyConvexProjectiveQuotient :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)),
      Nontrivial Γ ∧ IsProperlyConvexProjectiveQuotient C Γ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, futureLightCone2, lorentzBoostSubgroup2,
    ⟨⟨⟨lorentzBoostGL 1, Subgroup.mem_zpowers _⟩, 1,
      fun h ↦ lorentzBoostGL_one_ne_one (congrArg Subtype.val h)⟩⟩,
    isProperlyConvexProjectiveQuotient_futureLightCone2⟩

/-- Existential non-tautology witness for `IsProperlyConvexProjectiveQuotient`. -/
theorem exists_nontrivial_not_isProperlyConvexProjectiveQuotient :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)),
      IsSharpConvexCone C ∧ Nontrivial Γ ∧ ¬ IsProperlyConvexProjectiveQuotient C Γ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, futureLightCone2, ⊤,
    isSharpConvexCone_futureLightCone2,
    ⟨⟨⟨lorentzBoostGL 1, Subgroup.mem_top _⟩, 1,
      fun h ↦ lorentzBoostGL_one_ne_one (congrArg Subtype.val h)⟩⟩,
    not_isProperlyConvexProjectiveQuotient_futureLightCone2_top⟩

/-- Negative witness: `-unitHyperbolaImm` is not asymptotic to `futureLightCone2`. -/
theorem not_isAsymptoticToCone_neg_unitHyperbola :
    ¬ IsAsymptoticToCone futureLightCone2 (-unitHyperbolaImm) := fun h ↦ by
  have hm := h.mem_cone 0
  simp only [Pi.neg_apply, mem_futureLightCone2_iff, Prod.fst_neg, Prod.snd_neg,
    unitHyperbolaImm_apply, PiLp.zero_apply, Real.cosh_zero, Real.sinh_zero, neg_zero,
    abs_zero] at hm; linarith

/-- Existential non-vacuity witness for `IsAsymptoticToCone`. -/
theorem exists_nontrivial_isAsymptoticToCone :
    ∃ (X V : Type) (_ : TopologicalSpace X) (_ : Nontrivial X)
      (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (f : X → V), IsSharpConvexCone C ∧ IsAsymptoticToCone C f :=
  ⟨EuclideanSpace ℝ (Fin 1), ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, futureLightCone2, unitHyperbolaImm,
    isSharpConvexCone_futureLightCone2, isAsymptoticToCone_hyperbola zero_lt_one⟩

/-- Existential non-tautology witness for `IsAsymptoticToCone`. -/
theorem exists_nontrivial_not_isAsymptoticToCone :
    ∃ (X V : Type) (_ : TopologicalSpace X) (_ : Nontrivial X)
      (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : Nontrivial V)
      (C : Set V) (f : X → V),
      IsSharpConvexCone C ∧ Function.Injective f ∧ ¬ IsAsymptoticToCone C f :=
  ⟨EuclideanSpace ℝ (Fin 1), ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, futureLightCone2, -unitHyperbolaImm, isSharpConvexCone_futureLightCone2,
    neg_injective.comp (isAsymptoticToCone_hyperbola zero_lt_one).isClosedEmbedding.injective,
    not_isAsymptoticToCone_neg_unitHyperbola⟩

end PredicateWitnesses

/-! ### Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- Parameter positivity sharpness: no triple `(f, ν, λ)` with `λ ≤ 0` is a hyperbolic affine
sphere. -/
theorem not_isHyperbolicAffineSphere_of_nonpos {n : ℕ} {M V : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ} (hlam : lam ≤ 0) :
    ¬ IsHyperbolicAffineSphere n f ν lam := fun h ↦ h.lam_pos.not_ge hlam

/-- Concrete parameter positivity counterexample at `λ = -1`. -/
theorem not_isHyperbolicAffineSphere_neg_one :
    ¬ IsHyperbolicAffineSphere 1 (hyperbolaImm 1) (hyperbolaConormal 1) (-1) :=
  not_isHyperbolicAffineSphere_of_nonpos (by norm_num)

/-- Rescaling `hyperbolaImm 1` by `2` and `hyperbolaConormal 1` by `2⁻¹` preserves being a
complete hyperbolic affine sphere of parameter `1`. -/
theorem isHyperbolicAffineSphere_two_smul_unitHyperbola :
    IsHyperbolicAffineSphere 1 (fun p ↦ (2 : ℝ) • hyperbolaImm 1 p)
      (fun p ↦ (2 : ℝ)⁻¹ • hyperbolaConormal 1 p) 1 :=
  (isHyperbolicAffineSphere_hyperbola zero_lt_one).homothety zero_lt_two

/-- Rescaling `hyperbolaImm 1` by `2` preserves asymptoticity to `futureLightCone2`. -/
theorem isAsymptoticToCone_two_smul_unitHyperbola :
    IsAsymptoticToCone futureLightCone2 (fun p ↦ (2 : ℝ) • hyperbolaImm 1 p) :=
  (isAsymptoticToCone_hyperbola zero_lt_one).smul_pos isSharpConvexCone_futureLightCone2 zero_lt_two

/-- Blaschke normalization sharpness: `(2 • hyperbolaImm 1, 2⁻¹ • hyperbolaConormal 1, 1)` fails
Blaschke normalization with respect to `planarVolumeForm`. -/
theorem not_isBlaschkeNormalized_two_smul_unitHyperbola :
    ¬ IsBlaschkeNormalized planarVolumeForm (fun p ↦ (2 : ℝ) • hyperbolaImm 1 p) 1 := fun hB ↦ by
  let e := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) (0 : EuclideanSpace ℝ (Fin 1)))).reindex
    (finCongr (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
                  exact finrank_euclideanSpace_fin))
  have h1 := hB 0 e
  rw [abs_eval_smul_blaschke planarVolumeForm (hyperbolaImm 1) 1 2 zero_lt_two,
    isBlaschkeNormalized_hyperbola zero_lt_one 0 e] at h1
  norm_num at h1

/-- Image uniqueness fails without Blaschke normalization: `2 • hyperbolaImm 1` and
`hyperbolaImm 1` have disjoint ranges. -/
theorem disjoint_range_two_smul_unitHyperbola :
    Disjoint (Set.range (fun p ↦ (2 : ℝ) • hyperbolaImm 1 p)) (Set.range (hyperbolaImm 1)) := by
  rw [Set.disjoint_left]; rintro v ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 : ((2 : ℝ) • hyperbolaImm 1 p).1 ^ 2 - ((2 : ℝ) • hyperbolaImm 1 p).2 ^ 2 = 4 := by
    simp only [Prod.smul_fst, Prod.smul_snd, hyperbolaImm_fst, hyperbolaImm_snd, Real.one_rpow,
      one_mul, Real.sqrt_one, smul_eq_mul]
    linear_combination 4 * Real.cosh_sq_sub_sinh_sq (p 0)
  have h2 : (hyperbolaImm 1 q).1 ^ 2 - (hyperbolaImm 1 q).2 ^ 2 = 1 := by
    simp only [hyperbolaImm_fst, hyperbolaImm_snd, Real.one_rpow, one_mul, Real.sqrt_one]
    exact Real.cosh_sq_sub_sinh_sq (q 0)
  dsimp only at hq; rw [← hq] at h1; linarith

/-- Curvature parameter equality sharpness: `hyperbolaImm 1` and `hyperbolaImm 16` have disjoint
ranges. -/
theorem disjoint_range_hyperbolaImm_one_sixteen :
    Disjoint (Set.range (hyperbolaImm 1)) (Set.range (hyperbolaImm 16)) := by
  rw [Set.disjoint_left, range_hyperbolaImm zero_lt_one,
    range_hyperbolaImm (by norm_num : (0 : ℝ) < 16)]
  rintro v ⟨_, h1⟩ ⟨_, h16⟩
  have h16_eq : (16 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 64 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [Real.one_rpow] at h1; rw [h16_eq] at h16; linarith

/-- The open unit interval `(-1, 1)` as an open submanifold of `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def openUnitInterval1 : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 1) | |p 0| < 1},
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 1)).continuous) continuous_const⟩

/-- Underlying set of `openUnitInterval1`. -/
lemma openUnitInterval1_def :
    (openUnitInterval1 : Set (EuclideanSpace ℝ (Fin 1))) =
      {p : EuclideanSpace ℝ (Fin 1) | |p 0| < 1} := rfl

/-- Membership characterization for `openUnitInterval1`. -/
@[simp, grind =] lemma mem_openUnitInterval1_iff {p : EuclideanSpace ℝ (Fin 1)} :
    p ∈ openUnitInterval1 ↔ |p 0| < 1 := Iff.rfl

/-- `openUnitInterval1` is connected. -/
theorem connectedSpace_openUnitInterval1 : ConnectedSpace openUnitInterval1 := by
  have hconv : Convex ℝ (openUnitInterval1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x hx y hy a b ha hb hab; rw [SetLike.mem_coe, mem_openUnitInterval1_iff] at hx hy ⊢
    change |a * x 0 + b * y 0| < 1
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
        rcases ha.eq_or_lt with rfl | ha_p
        · rw [zero_add] at hab; subst hab; linarith
        · nlinarith [mul_lt_mul_of_pos_left hx ha_p, mul_le_mul_of_nonneg_left hy.le hb]
      _ = 1 := by linarith
  exact Subtype.connectedSpace ⟨⟨0, by simp⟩, hconv.isPreconnected⟩

section OpenIntervalRestriction

open scoped TauCeti

private noncomputable def openToVec (p : openUnitInterval1) :
    TangentSpace (𝓡 1) p ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1)

private lemma mvfderiv_comp_open_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : EuclideanSpace ℝ (Fin 1) → W) (p : openUnitInterval1) (X : TangentSpace (𝓡 1) p) :
    mvfderiv (𝓡 1) (g ∘ Subtype.val) p X =
      mvfderiv (𝓡 1) g p.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p X) := by
  have h1 : mvfderiv (𝓡 1) (g ∘ Subtype.val) p X =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p.1) (mfderiv (𝓡 1) 𝓘(ℝ, W) (g ∘ Subtype.val) p X) :=
    rfl
  have h2 : mvfderiv (𝓡 1) g p.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p X) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (g p.1)
        (mfderiv (𝓡 1) 𝓘(ℝ, W) g p.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p X)) := rfl
  rw [h1, h2, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact congrArg _ (TauCeti.Manifold.mfderiv_comp_subtype_val_apply X)

private lemma inner_openUnitInterval1 {p : openUnitInterval1}
    (X Y : TangentSpace (𝓡 1) p) : inner ℝ X Y = openToVec p X 0 * openToVec p Y 0 := by
  rw [TauCeti.Manifold.inner_tangentSpace_open]
  change inner ℝ (openToVec p X) (openToVec p Y) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma mvfderiv_openUnitInterval1_val (q : openUnitInterval1) (v : TangentSpace (𝓡 1) q) :
    mvfderiv (𝓡 1) (Subtype.val : openUnitInterval1 → EuclideanSpace ℝ (Fin 1)) q v =
      openToVec q v := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1
    (mfderiv (𝓡 1) (𝓡 1) (Subtype.val : openUnitInterval1 → EuclideanSpace ℝ (Fin 1)) q v) = _
  rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl

private lemma openToVec_leviCivita_openUnitInterval1
    {Y : Π x : openUnitInterval1, TangentSpace (𝓡 1) x} (hY : CMDiff ∞ (T% Y))
    (p : openUnitInterval1) (X : TangentSpace (𝓡 1) p) :
    openToVec p (CovariantDerivative.leviCivitaConnection (𝓡 1) openUnitInterval1 Y p X) =
      mvfderiv (𝓡 1) (fun q : openUnitInterval1 ↦ openToVec q (Y q)) p X := by
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  have hG := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 1)
    (M := openUnitInterval1)).inner_apply_eq_inner_mvfderiv
    (f := (Subtype.val : openUnitInterval1 → EuclideanSpace ℝ (Fin 1)))
    (contMDiff_subtype_val.contMDiffAt.of_le le_top)
    (fun y v w ↦ by
      rw [mvfderiv_openUnitInterval1_val, mvfderiv_openUnitInterval1_val,
        TauCeti.Manifold.inner_tangentSpace_open]; rfl)
    (FiberBundle.mdifferentiableAt_extend (𝓡 1) (EuclideanSpace ℝ (Fin 1)) X)
    (hY.mdifferentiable (by simp) p)
  rw [FiberBundle.extend_apply_self,
    show (fun q : openUnitInterval1 ↦
        mvfderiv (𝓡 1) (Subtype.val : openUnitInterval1 → EuclideanSpace ℝ (Fin 1)) q (Y q)) =
        fun q ↦ openToVec q (Y q) from funext fun q ↦ mvfderiv_openUnitInterval1_val q (Y q)] at hG
  refine ext_inner_right ℝ fun w ↦ ?_
  have hw := hG ((openToVec p).symm w)
  rw [mvfderiv_openUnitInterval1_val, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.inner_tangentSpace_open,
    show TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p ((openToVec p).symm w) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm w by
      simp only [openToVec, ContinuousLinearEquiv.symm_trans_apply,
        ContinuousLinearEquiv.apply_symm_apply]] at hw
  exact hw

private lemma mvfderiv_openUnitInterval1_gauss {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g dg : EuclideanSpace ℝ (Fin 1) → W) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ x, HasFDerivAt g
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (dg x)) x)
    {Y : Π x : openUnitInterval1, TangentSpace (𝓡 1) x} (hY : CMDiff ∞ (T% Y))
    (p : openUnitInterval1) (X : TangentSpace (𝓡 1) p) :
    mvfderiv (𝓡 1) (fun q : openUnitInterval1 ↦ (openToVec q (Y q) 0) • g q.1) p X =
      (openToVec p (CovariantDerivative.leviCivitaConnection (𝓡 1) openUnitInterval1 Y p X) 0) •
          g p.1 +
        (openToVec p X 0 * openToVec p (Y p) 0) • dg p.1 := by
  have hY0_diff : MDiffAt (fun q : openUnitInterval1 ↦ openToVec q (Y q)) p := by
    have hm := TauCeti.mdifferentiableAt_mvfderiv_apply
      (contMDiff_subtype_val.contMDiffAt.of_le le_top :
        ContMDiffAt (𝓡 1) (𝓡 1) 2 (Subtype.val : openUnitInterval1 → _) p)
      (by simp) (hY.mdifferentiable (by simp) p)
    simpa only [show (fun q : openUnitInterval1 ↦
        mvfderiv (𝓡 1) (Subtype.val : openUnitInterval1 → EuclideanSpace ℝ (Fin 1)) q (Y q)) =
        fun q ↦ openToVec q (Y q) from funext fun q ↦ mvfderiv_openUnitInterval1_val q (Y q)]
      using hm
  let y0 : openUnitInterval1 → ℝ := fun q ↦ openToVec q (Y q) 0
  have hy0_md : MDiffAt y0 p :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff
      (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)).comp p hY0_diff
  have hsmX := congrArg (fun L : TangentSpace (𝓡 1) p →L[ℝ] W ↦ L X)
    (mvfderiv_smul (I := 𝓡 1) hy0_md
      ((hg.contMDiff.comp contMDiff_subtype_val).mdifferentiable (by simp) p))
  change mvfderiv (𝓡 1) (y0 • (g ∘ Subtype.val)) p X = _
  rw [hsmX, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    show mvfderiv (𝓡 1) y0 p X =
        openToVec p (CovariantDerivative.leviCivitaConnection (𝓡 1) openUnitInterval1 Y p X) 0 by
      rw [openToVec_leviCivita_openUnitInterval1 hY p X]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).mvfderiv_comp_apply hY0_diff X,
    mvfderiv_comp_open_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (hgd p.1).fderiv]
  change y0 p • (openToVec p X 0 • dg p.1) + _ • g p.1 = _
  rw [add_comm, smul_smul, mul_comm (openToVec p X 0)]

/-- Completeness sharpness (sphere equations): restricting
`(hyperbolaImm 1, hyperbolaConormal 1, 1)` to `openUnitInterval1` yields a hyperbolic affine
sphere on the open submanifold. -/
theorem isHyperbolicAffineSphere_unitHyperbola_openUnitInterval1 :
    IsHyperbolicAffineSphere 1 (hyperbolaImm 1 ∘ (Subtype.val : openUnitInterval1 → _))
      (hyperbolaConormal 1 ∘ Subtype.val) 1 := by
  let _ : IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.vectorSpace
  have hS := isHyperbolicAffineSphere_hyperbola zero_lt_one
  let cov := CovariantDerivative.leviCivitaConnection (𝓡 1) openUnitInterval1
  have hcov_tf : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero (𝓡 1))
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hsh1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.sinh (q 0))
        (Real.cosh (x 0) • p0) x := fun x ↦ by
    simpa [Function.comp_def, p0] using
      ((Real.hasDerivAt_sinh (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).congr_fderiv
        (by ext v; simp [p0])
  have hch1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ Real.cosh (q 0))
        (Real.sinh (x 0) • p0) x := fun x ↦ by
    simpa [Function.comp_def, p0] using
      ((Real.hasDerivAt_cosh (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).congr_fderiv
        (by ext v; simp [p0])
  refine ⟨zero_lt_one, hS.contMDiff_imm.comp contMDiff_subtype_val,
    hS.contMDiff_conormal.comp contMDiff_subtype_val,
    fun p X₁ X₂ h ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p).injective
      (hS.injective_mvfderiv p.1 (by simpa only [mvfderiv_comp_open_apply] using h)),
    fun p ↦ by
      rw [show LinearMap.range (mvfderiv (𝓡 1) (hyperbolaImm 1 ∘ Subtype.val) p).toLinearMap =
          LinearMap.range (mvfderiv (𝓡 1) (hyperbolaImm 1) p.1).toLinearMap by
        ext w
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mvfderiv_comp_open_apply]
        exact ⟨fun ⟨X, hX⟩ ↦ ⟨_, hX⟩, fun ⟨X, hX⟩ ↦
          ⟨(TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p).symm X, by
            rw [ContinuousLinearEquiv.apply_symm_apply]; exact hX⟩⟩]
      exact hS.isCompl_range_span p.1,
    fun p X ↦ by rw [mvfderiv_comp_open_apply]; exact hS.conormal_mvfderiv p.1 _,
    fun p ↦ hS.conormal_affineNormal p.1,
    fun p X Y ↦ by
      rw [mvfderiv_comp_open_apply, mvfderiv_comp_open_apply, hS.dconormal_df,
        TauCeti.Manifold.inner_tangentSpace_open]; rfl,
    fun p X ↦ by rw [mvfderiv_comp_open_apply]; exact hS.dconormal_affineNormal p.1 _,
    cov, cov, inferInstance, inferInstance, hcov_tf, hcov_tf, ?_, ?_, fun p X ↦ by
      rw [show (((cov.difference cov p).flip X).toLinearMap) = 0 by
        ext v; change cov.difference cov p v X = 0
        rw [cov.difference_apply_eq_extend cov p v, sub_self, zero_apply], map_zero]⟩
  · intro Y hY p X
    let g : EuclideanSpace ℝ (Fin 1) → ℝ × ℝ := fun x ↦ (Real.sinh (x 0), Real.cosh (x 0))
    rw [show (fun q ↦ mvfderiv (𝓡 1) (hyperbolaImm 1 ∘ Subtype.val) q (Y q)) =
        fun q ↦ (openToVec q (Y q) 0) • g q.1 from funext fun q ↦ by
          rw [mvfderiv_comp_open_apply, mvfderiv_hyperbolaImm_apply zero_lt_one]
          ext <;> simp [g, openToVec],
      mvfderiv_openUnitInterval1_gauss g (hyperbolaImm 1)
        ((Real.contDiff_sinh.comp p0.contDiff).prodMk (Real.contDiff_cosh.comp p0.contDiff))
        (fun x ↦ ((hsh1 x).prodMk (hch1 x)).congr_fderiv (by ext v <;> simp [p0] <;> ring)) hY p X,
      mvfderiv_comp_open_apply, mvfderiv_hyperbolaImm_apply zero_lt_one, inner_openUnitInterval1]
    ext <;> simp [g, openToVec, cov]
  · intro Y hY p X
    let g : EuclideanSpace ℝ (Fin 1) → StrongDual ℝ (ℝ × ℝ) := fun x ↦
      Real.sinh (x 0) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        Real.cosh (x 0) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hg_smooth : ContDiff ℝ ∞ g := by
      let A := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      let B := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      rw [show g = fun x ↦ A (Real.sinh (x 0)) - B (Real.cosh (x 0)) from
        funext fun x ↦ ContinuousLinearMap.ext fun w ↦ by simp [g, A, B]]
      exact (A.contDiff.comp (Real.contDiff_sinh.comp p0.contDiff)).sub
        (B.contDiff.comp (Real.contDiff_cosh.comp p0.contDiff))
    rw [show (fun q ↦ mvfderiv (𝓡 1) (hyperbolaConormal 1 ∘ Subtype.val) q (Y q)) =
        fun q ↦ (openToVec q (Y q) 0) • g q.1 from funext fun q ↦ ContinuousLinearMap.ext fun w ↦ by
          rw [mvfderiv_comp_open_apply, mvfderiv_hyperbolaConormal_apply zero_lt_one]
          simp only [g, openToVec, ContinuousLinearEquiv.trans_apply, smul_apply, sub_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
            Real.one_rpow, one_mul, Real.sqrt_one]; ring,
      mvfderiv_openUnitInterval1_gauss g (hyperbolaConormal 1) hg_smooth
        (fun x ↦ (((hsh1 x).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
          ((hch1 x).smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by simp [p0]; ring))
        hY p X,
      mvfderiv_comp_open_apply, inner_openUnitInterval1]
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [add_apply, smul_apply, add_apply, smul_apply, mvfderiv_hyperbolaConormal_apply zero_lt_one]
    simp only [g, openToVec, ContinuousLinearEquiv.trans_apply, smul_apply, sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Real.one_rpow, one_mul, Real.sqrt_one, comp_apply]; ring

/-- Completeness sharpness (Blaschke normalization): restricting `hyperbolaImm 1` to
`openUnitInterval1` remains Blaschke-normalized with respect to `planarVolumeForm`. -/
theorem isBlaschkeNormalized_unitHyperbola_openUnitInterval1 :
    IsBlaschkeNormalized planarVolumeForm
      (hyperbolaImm 1 ∘ (Subtype.val : openUnitInterval1 → _)) 1 := by
  refine isBlaschkeNormalized_of_exists_orthonormalBasis fun p ↦ ?_
  let e0 : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) p.1) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) p.1)).reindex
      (finCongr (by change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
                    exact finrank_euclideanSpace_fin))
  let e : OrthonormalBasis (Fin 1) ℝ (TangentSpace (𝓡 1) p) :=
    e0.map
      { toLinearEquiv := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p).symm.toLinearEquiv
        norm_map' := fun v ↦ by
          rw [TauCeti.Manifold.norm_tangentSpace_open]
          exact congrArg norm
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p).apply_symm_apply v) }
  refine ⟨e, ?_⟩
  rw [show Fin.snoc (α := fun _ : Fin 2 ↦ ℝ × ℝ)
      (fun i : Fin 1 ↦ mvfderiv (𝓡 1) (hyperbolaImm 1 ∘ Subtype.val) p (e i))
      ((1 : ℝ) • (hyperbolaImm 1 ∘ Subtype.val) p) =
      Fin.snoc (α := fun _ : Fin 2 ↦ ℝ × ℝ)
        (fun i : Fin 1 ↦ mvfderiv (𝓡 1) (hyperbolaImm 1) p.1 (e0 i))
        ((1 : ℝ) • hyperbolaImm 1 p.1) by
    funext j; cases j using Fin.lastCases with
    | last => rfl
    | cast i =>
      simp only [Fin.snoc_castSucc, mvfderiv_comp_open_apply, e, OrthonormalBasis.map_apply]
      congr 1; exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓡 1) p).apply_symm_apply _]
  exact isBlaschkeNormalized_hyperbola zero_lt_one p.1 e0

end OpenIntervalRestriction

private lemma not_isClosed_openUnitInterval1 :
    ¬ IsClosed (openUnitInterval1 : Set (EuclideanSpace ℝ (Fin 1))) := fun hcl ↦ by
  let emb : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hemb : ∀ t : ℝ, emb t 0 = t := fun t ↦ by simp [emb]
  have hmem : emb 1 ∈ closure (openUnitInterval1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    have ht : Tendsto (fun n : ℕ ↦ emb (1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 (emb 1)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      rw [sub_zero] at h1; exact (emb.continuous.tendsto 1).comp h1
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
    rw [SetLike.mem_coe, mem_openUnitInterval1_iff, hemb]
    have hp : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    have hlt : ((n : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
    rw [abs_of_pos (by linarith)]; linarith
  have hin := hcl.closure_subset hmem
  rw [SetLike.mem_coe, mem_openUnitInterval1_iff, hemb, abs_one] at hin; linarith

/-- Completeness sharpness: `openUnitInterval1` is not complete in its induced metric. -/
theorem not_completeSpace_openUnitInterval1 : ¬ CompleteSpace openUnitInterval1 := fun hcomp ↦
  not_isClosed_openUnitInterval1 (completeSpace_coe_iff_isComplete.mp hcomp).isClosed

/-- Completeness sharpness: restricting `hyperbolaImm 1` to `openUnitInterval1` is not proper. -/
theorem not_isProperMap_unitHyperbola_openUnitInterval1 :
    ¬ IsProperMap (hyperbolaImm 1 ∘ (Subtype.val : openUnitInterval1 → _)) := fun hprop ↦ by
  have hpre : (hyperbolaImm 1 ∘ (Subtype.val : openUnitInterval1 → _)) ⁻¹'
      closedBall (0 : ℝ × ℝ) (Real.cosh 1) = univ := by
    ext p; simp only [mem_preimage, mem_closedBall_zero_iff, mem_univ, iff_true, comp_apply]
    rw [Prod.norm_def, max_le_iff]
    have hcosh : Real.cosh (p.1 0) ≤ Real.cosh 1 := by
      rw [← Real.cosh_abs]
      exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_one]; exact p.2.le)
    have hsinh : |Real.sinh (p.1 0)| < Real.cosh (p.1 0) :=
      (sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq (p.1 0)])).trans_eq
        (abs_of_pos (Real.cosh_pos _))
    simp only [hyperbolaImm_fst, hyperbolaImm_snd, Real.one_rpow, one_mul, Real.sqrt_one,
      Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    exact ⟨hcosh, hsinh.le.trans hcosh⟩
  have hcomp : IsCompact ((Subtype.val : openUnitInterval1 → _) '' univ) :=
    (hpre ▸ hprop.isCompact_preimage (isCompact_closedBall (0 : ℝ × ℝ) (Real.cosh 1))).image
      continuous_subtype_val
  rw [image_univ, Subtype.range_coe] at hcomp; exact not_isClosed_openUnitInterval1 hcomp.isClosed

/-- Completeness sharpness: restricting `hyperbolaImm 1` to `openUnitInterval1` is not asymptotic
to any cone `C ⊆ ℝ × ℝ`. -/
theorem not_isAsymptoticToCone_unitHyperbola_openUnitInterval1 :
    ∀ C : Set (ℝ × ℝ), ¬ IsAsymptoticToCone C
      (hyperbolaImm 1 ∘ (Subtype.val : openUnitInterval1 → _)) := fun _ h ↦
  not_isProperMap_unitHyperbola_openUnitInterval1 h.isProperMap

end SharpnessCounterexamples

/-! ### Three-dimensional lens cone and divisibility sharpness in Benoist--Loftin duality -/

section LensConeSharpness

/-- The 3-dimensional lens cone
`{(t, x, y) ∈ ℝ³ | √((x - t/2)² + y²) < t ∧ √((x + t/2)² + y²) < t}`. -/
def lensCone3 : Set (ℝ × ℝ × ℝ) :=
  {v : ℝ × ℝ × ℝ |
    Real.sqrt ((v.2.1 - v.1 / 2) ^ 2 + v.2.2 ^ 2) < v.1 ∧
    Real.sqrt ((v.2.1 + v.1 / 2) ^ 2 + v.2.2 ^ 2) < v.1}

/-- Definitional equality for `lensCone3`. -/
lemma lensCone3_def :
    lensCone3 = {v : ℝ × ℝ × ℝ |
      Real.sqrt ((v.2.1 - v.1 / 2) ^ 2 + v.2.2 ^ 2) < v.1 ∧
      Real.sqrt ((v.2.1 + v.1 / 2) ^ 2 + v.2.2 ^ 2) < v.1} := rfl

/-- Membership characterization for `lensCone3`. -/
@[simp, grind =] lemma mem_lensCone3_iff {v : ℝ × ℝ × ℝ} :
    v ∈ lensCone3 ↔
      Real.sqrt ((v.2.1 - v.1 / 2) ^ 2 + v.2.2 ^ 2) < v.1 ∧
      Real.sqrt ((v.2.1 + v.1 / 2) ^ 2 + v.2.2 ^ 2) < v.1 := Iff.rfl

private noncomputable def lensShearEquiv (s : ℝ) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (v.1, WithLp.toLp 2 ![v.2.1 + s * v.1, v.2.2])
      invFun := fun w ↦ (w.1, w.2 0 - s * w.1, w.2 1)
      map_add' := fun _ _ ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp; ring)
      map_smul' := fun _ _ ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp; ring)
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp) }

private lemma lensCone3_eq_inter :
    lensCone3 =
      ((lensShearEquiv (-(1 / 2 : ℝ))).symm '' futureLorentzCone (EuclideanSpace ℝ (Fin 2))) ∩
      ((lensShearEquiv (1 / 2 : ℝ)).symm '' futureLorentzCone (EuclideanSpace ℝ (Fin 2))) := by
  ext v
  have hnorm : ∀ s : ℝ, ‖(lensShearEquiv s v).2‖ = Real.sqrt ((v.2.1 + s * v.1) ^ 2 + v.2.2 ^ 2) :=
    fun s ↦ by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [lensShearEquiv]
  simp only [mem_lensCone3_iff, mem_inter_iff, ContinuousLinearEquiv.image_symm_eq_preimage,
    mem_preimage, mem_futureLorentzCone_iff, hnorm]
  rw [show v.2.1 + -(1 / 2 : ℝ) * v.1 = v.2.1 - v.1 / 2 by ring,
    show v.2.1 + (1 / 2 : ℝ) * v.1 = v.2.1 + v.1 / 2 by ring]; rfl

/-- The closure of `lensCone3` is given by the corresponding non-strict inequalities. -/
theorem closure_lensCone3_eq :
    closure lensCone3 =
      {v : ℝ × ℝ × ℝ |
        Real.sqrt ((v.2.1 - v.1 / 2) ^ 2 + v.2.2 ^ 2) ≤ v.1 ∧
        Real.sqrt ((v.2.1 + v.1 / 2) ^ 2 + v.2.2 ^ 2) ≤ v.1} := by
  have hcl : IsClosed {v : ℝ × ℝ × ℝ |
      Real.sqrt ((v.2.1 - v.1 / 2) ^ 2 + v.2.2 ^ 2) ≤ v.1 ∧
      Real.sqrt ((v.2.1 + v.1 / 2) ^ 2 + v.2.2 ^ 2) ≤ v.1} :=
    (isClosed_le ((((continuous_fst.comp continuous_snd).sub
      (continuous_fst.div_const 2)).pow 2).add ((continuous_snd.comp continuous_snd).pow 2)).sqrt
      continuous_fst).inter
    (isClosed_le ((((continuous_fst.comp continuous_snd).add
      (continuous_fst.div_const 2)).pow 2).add ((continuous_snd.comp continuous_snd).pow 2)).sqrt
      continuous_fst)
  refine Subset.antisymm (closure_minimal (fun _ hv ↦ ⟨hv.1.le, hv.2.le⟩) hcl) fun v hv ↦ ?_
  have ht : Tendsto (fun n : ℕ ↦ (v.1 + ((n : ℝ) + 1)⁻¹, v.2.1, v.2.2)) atTop (𝓝 v) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [add_zero] using (tendsto_const_nhds.add hinv).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hstep : ∀ s : ℝ, |s| = 1 / 2 →
      Real.sqrt ((v.2.1 + s * v.1) ^ 2 + v.2.2 ^ 2) ≤ v.1 →
      Real.sqrt ((v.2.1 + s * (v.1 + ((n : ℝ) + 1)⁻¹)) ^ 2 + v.2.2 ^ 2) <
        v.1 + ((n : ℝ) + 1)⁻¹ := fun s hs hle ↦ by
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![v.2.1 + s * v.1, v.2.2]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s * ((n : ℝ) + 1)⁻¹, 0]
    have hsum : p₁ + p₂ = WithLp.toLp 2 ![v.2.1 + s * (v.1 + ((n : ℝ) + 1)⁻¹), v.2.2] := by
      ext i; fin_cases i <;> simp [p₁, p₂]; ring
    have hn1 : ‖p₁‖ = Real.sqrt ((v.2.1 + s * v.1) ^ 2 + v.2.2 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [p₁]
    have hn2 : ‖p₂‖ = ((n : ℝ) + 1)⁻¹ / 2 := by
      have hsq : (s * ((n : ℝ) + 1)⁻¹) ^ 2 + (0 : ℝ) ^ 2 = (((n : ℝ) + 1)⁻¹ / 2) ^ 2 := by
        have hs2 : s ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [← sq_abs, hs]
        linear_combination (((n : ℝ) + 1)⁻¹) ^ 2 * hs2
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hn12 : ‖p₁ + p₂‖ = Real.sqrt ((v.2.1 + s * (v.1 + ((n : ℝ) + 1)⁻¹)) ^ 2 + v.2.2 ^ 2) := by
      rw [hsum, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have htri := norm_add_le p₁ p₂; rw [hn1, hn2, hn12] at htri; linarith
  have h1 := hstep (-(1 / 2 : ℝ)) (by norm_num) (by convert hv.1 using 2; ring)
  have h2 := hstep (1 / 2 : ℝ) (by norm_num) (by convert hv.2 using 2; ring)
  rw [mem_lensCone3_iff]; exact ⟨by convert h1 using 2; ring, by convert h2 using 2; ring⟩

/-- `lensCone3` is a sharp open convex cone in `ℝ × ℝ × ℝ`. -/
theorem isSharpConvexCone_lensCone3 : IsSharpConvexCone lensCone3 := by
  have hC1 := (isSharpConvexCone_futureLorentzCone (EuclideanSpace ℝ (Fin 2))).image_cle
    (lensShearEquiv (-(1 / 2 : ℝ))).symm
  have hC2 := (isSharpConvexCone_futureLorentzCone (EuclideanSpace ℝ (Fin 2))).image_cle
    (lensShearEquiv (1 / 2 : ℝ)).symm
  rw [lensCone3_eq_inter]
  refine ⟨hC1.isOpen.inter hC2.isOpen, ⟨(1, 0, 0), ?_⟩, hC1.convex.inter hC2.convex,
    fun h0 ↦ hC1.zero_notMem h0.1, fun v hv t ht ↦ ⟨hC1.smul_mem hv.1 ht, hC2.smul_mem hv.2 ht⟩,
    fun v hv hnv ↦ hC1.pointed (closure_mono inter_subset_left hv)
      (closure_mono inter_subset_left hnv)⟩
  rw [← lensCone3_eq_inter, mem_lensCone3_iff]
  have hsq1 : Real.sqrt ((0 - (1 : ℝ) / 2) ^ 2 + 0 ^ 2) = 1 / 2 := by
    rw [show (0 - (1 : ℝ) / 2) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsq2 : Real.sqrt ((0 + (1 : ℝ) / 2) ^ 2 + 0 ^ 2) = 1 / 2 := by
    rw [show (0 + (1 : ℝ) / 2) ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq1, hsq2]; norm_num

/-- `lensCone3` is a strictly convex sharp open convex cone in `ℝ × ℝ × ℝ`. -/
theorem isStrictlyConvexCone_lensCone3 : IsStrictlyConvexCone lensCone3 := by
  have hstep : ∀ (C : Set (ℝ × ℝ × ℝ)), IsStrictlyConvexCone C → ∀ {u v : ℝ × ℝ × ℝ},
      u ≠ 0 → v ≠ 0 → u ∈ closure C → v ∈ closure C →
      (∀ t : ℝ, 0 < t → u ≠ t • v) → openSegment ℝ u v ⊆ C := fun C hSC u v hu hv huc hvc hnc ↦ by
    by_cases huC : u ∈ C
    · rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have h := hSC.1.convex.combo_interior_closure_mem_interior
        (by rwa [hSC.1.isOpen.interior_eq]) hvc ha hb.le hab
      rwa [hSC.1.isOpen.interior_eq] at h
    · by_cases hvC : v ∈ C
      · rintro w ⟨a, b, ha, hb, hab, rfl⟩
        have h := hSC.1.convex.combo_closure_interior_mem_interior huc
          (by rwa [hSC.1.isOpen.interior_eq]) ha.le hb hab
        rwa [hSC.1.isOpen.interior_eq] at h
      · exact hSC.2 hu hv (hSC.1.frontier_eq.symm ▸ ⟨huc, huC⟩)
          (hSC.1.frontier_eq.symm ▸ ⟨hvc, hvC⟩) hnc
  have hSC1 := (isStrictlyConvexCone_futureLorentzCone (EuclideanSpace ℝ (Fin 2))).image_cle
    (lensShearEquiv (-(1 / 2 : ℝ))).symm
  have hSC2 := (isStrictlyConvexCone_futureLorentzCone (EuclideanSpace ℝ (Fin 2))).image_cle
    (lensShearEquiv (1 / 2 : ℝ)).symm
  refine ⟨isSharpConvexCone_lensCone3, fun u v hu0 hv0 hu_fr hv_fr hnoncol w hw ↦ ?_⟩
  have hs1 : closure lensCone3 ⊆ closure
      ((lensShearEquiv (-(1 / 2 : ℝ))).symm '' futureLorentzCone (EuclideanSpace ℝ (Fin 2))) :=
    closure_mono (lensCone3_eq_inter ▸ inter_subset_left)
  have hs2 : closure lensCone3 ⊆ closure
      ((lensShearEquiv (1 / 2 : ℝ)).symm '' futureLorentzCone (EuclideanSpace ℝ (Fin 2))) :=
    closure_mono (lensCone3_eq_inter ▸ inter_subset_right)
  rw [lensCone3_eq_inter]
  exact ⟨hstep _ hSC1 hu0 hv0 (hs1 hu_fr.1) (hs1 hv_fr.1) hnoncol hw,
    hstep _ hSC2 hu0 hv0 (hs2 hu_fr.1) (hs2 hv_fr.1) hnoncol hw⟩

/-- First supporting functional `φ₊(t, x, y) = 3/4 t + 1/2 x - √3/2 y` of `lensCone3` at
`(1, 0, √3/2)`. -/
noncomputable def lensConeSupportPlus : StrongDual ℝ (ℝ × ℝ × ℝ) :=
  (3 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
    (Real.sqrt 3 / 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Definitional equality for `lensConeSupportPlus`. -/
lemma lensConeSupportPlus_def :
    lensConeSupportPlus =
      (3 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        (Real.sqrt 3 / 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := rfl

/-- Coordinate evaluation of `lensConeSupportPlus` at `v = (t, x, y)`. -/
@[simp, grind =] lemma lensConeSupportPlus_apply (v : ℝ × ℝ × ℝ) :
    lensConeSupportPlus v =
      (3 / 4 : ℝ) * v.1 + (1 / 2 : ℝ) * v.2.1 - (Real.sqrt 3 / 2) * v.2.2 := by
  simp [lensConeSupportPlus]

/-- Second supporting functional `φ₋(t, x, y) = 3/4 t - 1/2 x - √3/2 y` of `lensCone3` at
`(1, 0, √3/2)`. -/
noncomputable def lensConeSupportMinus : StrongDual ℝ (ℝ × ℝ × ℝ) :=
  (3 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
    (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
    (Real.sqrt 3 / 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Definitional equality for `lensConeSupportMinus`. -/
lemma lensConeSupportMinus_def :
    lensConeSupportMinus =
      (3 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) -
        (Real.sqrt 3 / 2) •
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) := rfl

/-- Coordinate evaluation of `lensConeSupportMinus` at `v = (t, x, y)`. -/
@[simp, grind =] lemma lensConeSupportMinus_apply (v : ℝ × ℝ × ℝ) :
    lensConeSupportMinus v =
      (3 / 4 : ℝ) * v.1 - (1 / 2 : ℝ) * v.2.1 - (Real.sqrt 3 / 2) * v.2.2 := by
  simp [lensConeSupportMinus]

private lemma isPosSupportingFunctionalAt_lensConeSupport (φ : StrongDual ℝ (ℝ × ℝ × ℝ)) (s : ℝ)
    (hs : s ^ 2 = 1)
    (hφ : ∀ v : ℝ × ℝ × ℝ, φ v = (3 / 4 : ℝ) * v.1 + s * (1 / 2 : ℝ) * v.2.1 -
      (Real.sqrt 3 / 2) * v.2.2) :
    IsPosSupportingFunctionalAt lensCone3 (1, 0, Real.sqrt 3 / 2) φ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfr : ((1 : ℝ), (0 : ℝ), Real.sqrt 3 / 2) ∈ frontier lensCone3 := by
    rw [isSharpConvexCone_lensCone3.frontier_eq, closure_lensCone3_eq]
    have hsq1 : Real.sqrt ((0 - (1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2) = 1 := by
      rw [show (0 - (1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 by linear_combination h3 / 4,
        Real.sqrt_one]
    have hsq2 : Real.sqrt ((0 + (1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2) = 1 := by
      rw [show (0 + (1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 by linear_combination h3 / 4,
        Real.sqrt_one]
    exact ⟨⟨hsq1.le, hsq2.le⟩, fun h ↦ by rw [mem_lensCone3_iff, hsq1] at h; exact lt_irrefl 1 h.1⟩
  refine ⟨by simp, fun h0 ↦ by have h1 := hφ (1, 0, 0); rw [h0] at h1; norm_num at h1, hfr,
    by rw [hφ]; linear_combination -h3 / 4, fun v hv ↦ ?_⟩
  rw [closure_lensCone3_eq] at hv
  have hle : Real.sqrt ((v.2.1 - s * (v.1 / 2)) ^ 2 + v.2.2 ^ 2) ≤ v.1 := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · simpa using hv.1
    · simpa [sub_eq_add_neg] using hv.2
  have ht : 0 ≤ v.1 := (Real.sqrt_nonneg _).trans hle
  have hsq_le : (v.2.1 - s * (v.1 / 2)) ^ 2 + v.2.2 ^ 2 ≤ v.1 ^ 2 := (Real.sqrt_le_iff.mp hle).2
  have hiden : (-s * (1 / 2 : ℝ) * (v.2.1 - s * (v.1 / 2)) + (Real.sqrt 3 / 2) * v.2.2) ^ 2 +
      ((Real.sqrt 3 / 2) * (v.2.1 - s * (v.1 / 2)) + s * (1 / 2 : ℝ) * v.2.2) ^ 2 =
      (v.2.1 - s * (v.1 / 2)) ^ 2 + v.2.2 ^ 2 := by
    linear_combination ((v.2.1 - s * (v.1 / 2)) ^ 2 + v.2.2 ^ 2) * (hs / 4 + h3 / 4)
  have hbound : -s * (1 / 2 : ℝ) * (v.2.1 - s * (v.1 / 2)) + (Real.sqrt 3 / 2) * v.2.2 ≤ v.1 := by
    nlinarith [sq_nonneg ((Real.sqrt 3 / 2) * (v.2.1 - s * (v.1 / 2)) + s * (1 / 2 : ℝ) * v.2.2)]
  have h1 : v.1 - (-s * (1 / 2 : ℝ) * (v.2.1 - s * (v.1 / 2)) + (Real.sqrt 3 / 2) * v.2.2) =
      (3 / 4 : ℝ) * v.1 + s * (1 / 2 : ℝ) * v.2.1 - (Real.sqrt 3 / 2) * v.2.2 := by
    linear_combination -v.1 / 4 * hs
  rw [hφ]; linarith

/-- `lensConeSupportPlus` is a positive supporting functional of `lensCone3` at `(1, 0, √3/2)`. -/
theorem isPosSupportingFunctionalAt_lensConeSupportPlus :
    IsPosSupportingFunctionalAt lensCone3 (1, 0, Real.sqrt 3 / 2) lensConeSupportPlus :=
  isPosSupportingFunctionalAt_lensConeSupport lensConeSupportPlus 1 (by norm_num) fun v ↦ by simp

/-- `lensConeSupportMinus` is a positive supporting functional of `lensCone3` at `(1, 0, √3/2)`. -/
theorem isPosSupportingFunctionalAt_lensConeSupportMinus :
    IsPosSupportingFunctionalAt lensCone3 (1, 0, Real.sqrt 3 / 2) lensConeSupportMinus :=
  isPosSupportingFunctionalAt_lensConeSupport lensConeSupportMinus (-1) (by norm_num)
    fun v ↦ by rw [lensConeSupportMinus_apply]; ring

/-- `lensConeSupportPlus` and `lensConeSupportMinus` are not positive scalar multiples. -/
theorem lensConeSupportPlus_ne_smul_minus :
    ∀ r : ℝ, 0 < r → lensConeSupportPlus ≠ r • lensConeSupportMinus := fun r _ heq ↦ by
  have h1 : lensConeSupportPlus (1, 0, 0) = (r • lensConeSupportMinus) (1, 0, 0) :=
    congrArg (· (1, 0, 0)) heq
  have h2 : lensConeSupportPlus (0, 1, 0) = (r • lensConeSupportMinus) (0, 1, 0) :=
    congrArg (· (0, 1, 0)) heq
  simp at h1 h2; linarith

/-- **Divisibility sharpness in Benoist--Loftin duality**: `lensCone3` is strictly convex, yet its
open dual cone `openDualCone lensCone3` is not strictly convex. -/
theorem not_isStrictlyConvexCone_openDualCone_lensCone3 :
    ¬ IsStrictlyConvexCone (openDualCone lensCone3) := fun hSC ↦ by
  obtain ⟨r, hr, hreq⟩ := hSC.unique_posSupportingFunctionalAt_ray isSharpConvexCone_lensCone3
    isPosSupportingFunctionalAt_lensConeSupportPlus
    isPosSupportingFunctionalAt_lensConeSupportMinus
  exact lensConeSupportPlus_ne_smul_minus r hr hreq

end LensConeSharpness

end TauCeti
