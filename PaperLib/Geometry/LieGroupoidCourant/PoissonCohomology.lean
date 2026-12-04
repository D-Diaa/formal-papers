module

public import PaperLib.Algebra.LieRinehartAlgebra.DeRham
public import PaperLib.Geometry.LieGroupoidCourant.PoissonBivector
public import PaperLib.Geometry.Manifold.LieAlgebroid.Cohomology
public import PaperLib.RingTheory.Poisson.Basic.Cohomology
public import TauCeti.Algebra.Homology.ModuleCat.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-!
# Lichnerowicz–Poisson Cohomology and Euclidean Separation Witnesses

This module develops all-degree Lichnerowicz–Poisson cohomology of smooth Poisson manifolds via the
Lie–Rinehart de Rham complex of the cotangent Lie algebroid, establishes the canonical low-degree
`ℝ`-linear isomorphisms in degrees `0` and `1`, and constructs the Euclidean Darboux (`ℝ²`) and
linear `𝔰𝔬(3)*` (`ℝ³`) rank, regularity, and Casimir cohomology separation witnesses. All results
are proved under standard Lean axioms.

## Main declarations

* `Manifold.PoissonManifold.poissonCohomologyObj`, `Manifold.PoissonManifold.PoissonCohomology`:
  all-degree Lichnerowicz–Poisson cohomology `H^k_π(M)` defined as the Lie–Rinehart de Rham
  cohomology of `P.cotangentLieAlgebroid.Sections`.
* `Manifold.PoissonManifold.poissonCohomologyZeroEquiv`: canonical `ℝ`-linear isomorphism
  identifying `H^0_π(M)` with the Poisson center `P.isPoissonBracket.poissonCenter` of Casimir
  functions.
* `Manifold.PoissonManifold.oneCochainEquivDerivation`,
  `Manifold.PoissonManifold.cohomology1EquivFirstPoissonCohomology`,
  `Manifold.PoissonManifold.poissonCohomologyOneEquiv`: canonical `ℝ`-linear isomorphisms
  identifying degree-one cotangent Chevalley–Eilenberg cochains with smooth derivations and
  `H^1_π(M)` with `P.isPoissonBracket.FirstPoissonCohomology`.
* `Manifold.darbouxPoissonManifold`, `Manifold.rankAt_darbouxPoissonManifold`,
  `Manifold.isRegularPoisson_darbouxPoissonManifold`,
  `Manifold.darbouxPoissonCohomologyZeroEquivReal`: regular constant-rank-`2` Darboux plane on `ℝ²`
  with `H^0_π(ℝ²) ≃ₗ[ℝ] ℝ`.
* `Manifold.so3LiePoissonManifold`, `Manifold.rankAt_so3LiePoissonManifold_zero`,
  `Manifold.rankAt_so3LiePoissonManifold_single_zero`,
  `Manifold.not_isRegularPoisson_so3LiePoissonManifold`,
  `Manifold.linearIndependent_casimirs_so3LiePoissonManifold`: non-regular `𝔰𝔬(3)*` Lie–Poisson
  manifold on `ℝ³` with jumping rank (`0` vs `2`) and linearly independent Casimir classes.
-/

public section

noncomputable section

open CategoryTheory Filter Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### 1. Lichnerowicz–Poisson Cohomology (`H^k_π(M)`) and Low-Degree Identifications -/

namespace PoissonManifold

section Cohomology
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Bundled `ModuleCat ℝ` object of degree-`k` Lichnerowicz–Poisson cohomology `H^k_π(M)`, defined
as the Lie–Rinehart de Rham cohomology of `P.cotangentLieAlgebroid.Sections`. -/
@[expose] def poissonCohomologyObj (P : PoissonManifold I M) (k : ℕ) : ModuleCat ℝ :=
  LieRinehartAlgebra.cohomology ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ k

/-- Degree-`k` Lichnerowicz–Poisson cohomology module `H^k_π(M)` of a Poisson manifold `P`. -/
abbrev PoissonCohomology (P : PoissonManifold I M) (k : ℕ) : Type _ :=
  ↥(P.poissonCohomologyObj k)

theorem poissonCohomologyObj_def (P : PoissonManifold I M) (k : ℕ) :
    P.poissonCohomologyObj k =
      LieRinehartAlgebra.cohomology ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯ k := by rfl

private theorem invariants_cotangentSections_eq_poissonCenter (P : PoissonManifold I M) :
    LieRinehartAlgebra.invariantsSubmodule ℝ P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ =
      P.isPoissonBracket.poissonCenter.toSubmodule := by
  ext f
  rw [LieRinehartAlgebra.mem_invariantsSubmodule_iff, Subalgebra.mem_toSubmodule]
  refine ⟨fun hf ↦ ?_, fun hf s ↦ ?_⟩
  · rw [P.isPoissonBracket.mem_poissonCenter_iff]
    intro g
    rw [P.isPoissonBracket.skew f g, neg_eq_zero]
    let s : P.cotangentLieAlgebroid.Sections :=
      P.cotangentLieAlgebroid.sectionsEquiv.symm
        (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction g)))
    have hs := hf s
    ext x
    have hx := congr($hs x)
    simpa [LieAlgebroid.Sections.lie_apply, P.cotangentLieAlgebroid_anchor, s,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, P.bracket_apply] using hx
  · have hham : P.hamiltonianVectorField f = 0 := by
      rw [P.hamiltonianVectorField_def]
      exact P.isPoissonBracket.mem_poissonCenter_iff_hamiltonianVectorField_eq_zero.mp hf
    ext x
    rw [LieAlgebroid.Sections.lie_apply, P.cotangentLieAlgebroid_anchor,
      P.bivector.sharp_skew, ← P.hamiltonianVectorField_apply, hham,
      ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, neg_zero, ContMDiffMap.coe_zero,
      Pi.zero_apply]

/-- **Zeroth Lichnerowicz–Poisson cohomology isomorphism**: `H^0_π(M)` is canonically `ℝ`-linearly
isomorphic to the Poisson center `P.isPoissonBracket.poissonCenter` of Casimir functions. -/
def poissonCohomologyZeroEquiv (P : PoissonManifold I M) :
    P.PoissonCohomology 0 ≃ₗ[ℝ] P.isPoissonBracket.poissonCenter := by
  let K := LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
    C^∞⟮I, M; ℝ⟯
  let isoH := ((CochainComplex.isoHomologyπ₀ K).symm ≪≫
    K.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫ (K.sc' 0 0 1).moduleCatCyclesIso).toLinearEquiv
  have hK₀ : ∀ (α : (K.sc' 0 0 1).X₂),
      α ∈ LinearMap.ker (K.sc' 0 0 1).g.hom ↔
        (α : P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ∈
          LinearMap.ker (LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯
            P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ 0) := fun α ↦ by
    change (K.d 0 1).hom α = 0 ↔ _ = 0
    rw [LieRinehartAlgebra.cochainComplex_d_succ]; rfl
  let kerIso : LinearMap.ker (K.sc' 0 0 1).g.hom ≃ₗ[ℝ]
      LinearMap.ker (LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯
        P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ 0) :=
    { toFun α := ⟨α.1, (hK₀ α.1).mp α.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun α := ⟨α.1, (hK₀ α.1).mpr α.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact isoH.trans <| kerIso.trans <|
    (LieRinehartAlgebra.kerDeRhamDerivZeroEquiv ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).trans <|
      LinearEquiv.ofEq _ _ (invariants_cotangentSections_eq_poissonCenter P)

/-- Under `P.poissonCohomologyZeroEquiv`, the homology class of a `0`-cocycle `z` maps to the
underlying `0`-form evaluated on the empty tuple `![]`. -/
@[simp, grind =] theorem poissonCohomologyZeroEquiv_homologyπ (P : PoissonManifold I M)
    (z : (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯).cycles 0) :
    (P.poissonCohomologyZeroEquiv
      ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯).homologyπ 0 z) : C^∞⟮I, M; ℝ⟯) =
      (DFunLike.coe
        (F := P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
        ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
          C^∞⟮I, M; ℝ⟯).iCycles 0 z)) ![] := by
  let K := LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
    C^∞⟮I, M; ℝ⟯
  have hiso0 : (CochainComplex.isoHomologyπ₀ K).inv (K.homologyπ 0 z) = z := by
    change (CochainComplex.isoHomologyπ₀ K).inv ((CochainComplex.isoHomologyπ₀ K).hom z) = z
    rw [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Iso.hom_inv_id,
      CategoryTheory.ConcreteCategory.id_apply]
  have h1 : (K.sc' 0 0 1).moduleCatLeftHomologyData.i
      ((K.sc' 0 0 1).moduleCatCyclesIso.hom ((K.cyclesIsoSc' 0 0 1 (by simp) (by simp)).hom z)) =
      K.iCycles 0 z := by
    rw [← CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i,
      ← CategoryTheory.ConcreteCategory.comp_apply, K.cyclesIsoSc'_hom_iCycles]
  have h1eval := congrArg
    (fun α : P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ ↦ α ![]) h1
  have h0 : (P.poissonCohomologyZeroEquiv (K.homologyπ 0 z) : C^∞⟮I, M; ℝ⟯) =
      (DFunLike.coe
        (F := P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
        ((K.sc' 0 0 1).moduleCatLeftHomologyData.i
          ((K.sc' 0 0 1).moduleCatCyclesIso.hom
            ((K.cyclesIsoSc' 0 0 1 (by simp) (by simp)).hom
              ((CochainComplex.isoHomologyπ₀ K).inv (K.homologyπ 0 z)))))) ![] :=
    LieRinehartAlgebra.kerDeRhamDerivZeroEquiv_apply ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯ _
  rw [hiso0] at h0
  exact h0.trans h1eval

/-- Evaluating `P.poissonCohomologyZeroEquiv` on the homology class of `moduleCatCyclesMk η`. -/
theorem poissonCohomologyZeroEquiv_homologyπ_moduleCatCyclesMk (P : PoissonManifold I M)
    (η : P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
    (hη : (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).d 0 1 η = 0) :
    (P.poissonCohomologyZeroEquiv
      ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯).homologyπ 0
        ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
          C^∞⟮I, M; ℝ⟯).moduleCatCyclesMk η 1 (CochainComplex.next ℕ 0) hη)) :
        C^∞⟮I, M; ℝ⟯) = η ![] := by
  rw [poissonCohomologyZeroEquiv_homologyπ]
  exact congrArg
    (fun α : P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ ↦ α ![])
    (HomologicalComplex.iCycles_moduleCatCyclesMk
      (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯) 0 η 1 (CochainComplex.next ℕ 0) hη)

/-- Inverse action of `P.poissonCohomologyZeroEquiv` on a Casimir function `f` as the homology
class of the constant `0`-cochain `f`. -/
theorem poissonCohomologyZeroEquiv_symm (P : PoissonManifold I M)
    (f : P.isPoissonBracket.poissonCenter)
    (hη : (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).d 0 1
      (AlternatingMap.constOfIsEmpty C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        (Fin 0) f.1) = 0) :
    P.poissonCohomologyZeroEquiv.symm f =
      (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯).homologyπ 0
        ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
          C^∞⟮I, M; ℝ⟯).moduleCatCyclesMk
          (AlternatingMap.constOfIsEmpty C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
            (Fin 0) f.1) 1 (CochainComplex.next ℕ 0) hη) := by
  apply P.poissonCohomologyZeroEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  ext1
  rw [poissonCohomologyZeroEquiv_homologyπ_moduleCatCyclesMk]
  rfl

private lemma oneCochain_congr_of_eventuallyEq (P : PoissonManifold I M)
    (θ : P.cotangentLieAlgebroid.OneCochain) {s₁ s₂ : P.cotangentLieAlgebroid.Sections} {x₀ : M}
    (hs : ∀ᶠ y in 𝓝 x₀,
      P.cotangentLieAlgebroid.sectionsEquiv s₁ y = P.cotangentLieAlgebroid.sectionsEquiv s₂ y) :
    θ s₁ x₀ = θ s₂ x₀ := by
  obtain ⟨χ, hχ_smooth, -, hχ_supp, hχx₀, -⟩ :=
    exists_contMDiff_hasCompactSupport_mvfderiv_eq (I := I) x₀ (1 : ℝ) 0 hs
  let χMap : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ_smooth⟩
  have hmul : χMap • s₁ = χMap • s₂ := by
    apply P.cotangentLieAlgebroid.sectionsEquiv.injective
    ext y α
    simp only [map_smul, ContMDiffSection.smul_apply]
    by_cases hy : χ y = 0
    · change (χ y • P.cotangentLieAlgebroid.sectionsEquiv s₁ y) α =
        (χ y • P.cotangentLieAlgebroid.sectionsEquiv s₂ y) α
      simp [hy]
    · have hyU : y ∈ {z | P.cotangentLieAlgebroid.sectionsEquiv s₁ z =
          P.cotangentLieAlgebroid.sectionsEquiv s₂ z} :=
        hχ_supp (subset_tsupport χ hy)
      rw [Set.mem_ofPred_eq.mp hyU]
  have heval := congrArg (fun f : C^∞⟮I, M; ℝ⟯ ↦ f x₀)
    ((θ.map_smul χMap s₁).symm.trans ((congrArg θ hmul).trans (θ.map_smul χMap s₂)))
  change χ x₀ * θ s₁ x₀ = χ x₀ * θ s₂ x₀ at heval
  rwa [hχx₀, one_mul, one_mul] at heval

private def exactCotangentSection (P : PoissonManifold I M) (f : C^∞⟮I, M; ℝ⟯) :
    P.cotangentLieAlgebroid.Sections :=
  P.cotangentLieAlgebroid.sectionsEquiv.symm
    (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)))

private lemma exactCotangentSection_add (P : PoissonManifold I M) (f g : C^∞⟮I, M; ℝ⟯) :
    exactCotangentSection P (f + g) =
      exactCotangentSection P f + exactCotangentSection P g := by
  apply P.cotangentLieAlgebroid.sectionsEquiv.injective
  ext x v
  simp only [exactCotangentSection, LinearEquiv.apply_symm_apply, map_add,
    ContMDiffSection.coe_add, Pi.add_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ContMDiffMap.coe_add, mvfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)), add_apply]

private lemma exactCotangentSection_smul (P : PoissonManifold I M) (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    exactCotangentSection P (c • f) = c • exactCotangentSection P f := by
  apply P.cotangentLieAlgebroid.sectionsEquiv.injective
  ext x v
  have hs : P.cotangentLieAlgebroid.sectionsEquiv (c • exactCotangentSection P f) x v =
      c * SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x v := by
    rw [exactCotangentSection,
      LinearMapClass.map_smul_of_tower P.cotangentLieAlgebroid.sectionsEquiv,
      LinearEquiv.apply_symm_apply]
    rfl
  rw [hs, exactCotangentSection, LinearEquiv.apply_symm_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
  have hm : mvfderiv I (⇑(c • f)) x = c • mvfderiv I f x :=
    mvfderiv_const_smul (f.contMDiff.mdifferentiableAt (by simp)) c
  rw [hm, smul_apply, smul_eq_mul]

private lemma sectionsEquiv_sum_apply (P : PoissonManifold I M) {ι : Type*} (t : Finset ι)
    (g : ι → P.cotangentLieAlgebroid.Sections) (y : M) (v : TangentSpace I y) :
    P.cotangentLieAlgebroid.sectionsEquiv (∑ i ∈ t, g i) y v =
      ∑ i ∈ t, P.cotangentLieAlgebroid.sectionsEquiv (g i) y v := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha, map_add, ContMDiffSection.coe_add, Pi.add_apply, add_apply, ih]

private def derivationOfOneCochain (P : PoissonManifold I M)
    (θ : P.cotangentLieAlgebroid.OneCochain) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ :=
  Derivation.mk'
    { toFun f := -θ (exactCotangentSection P f)
      map_add' f g := by rw [exactCotangentSection_add, map_add, neg_add]
      map_smul' c f := by
        rw [exactCotangentSection_smul, LinearMapClass.map_smul_of_tower θ, RingHom.id_apply,
          smul_neg] }
    fun f g ↦ by
      have hd : exactCotangentSection P (f * g) =
          f • exactCotangentSection P g + g • exactCotangentSection P f := by
        apply P.cotangentLieAlgebroid.sectionsEquiv.injective
        ext x v
        simp only [exactCotangentSection, LinearEquiv.apply_symm_apply, map_add, map_smul,
          ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
          SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, ContMDiffMap.coe_mul,
          mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
            (g.contMDiff.mdifferentiableAt (by simp)),
          add_apply, smul_apply]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, hd, map_add, map_smul, smul_eq_mul]
      ring

private def oneCochainOfDerivation (P : PoissonManifold I M)
    (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) :
    P.cotangentLieAlgebroid.OneCochain where
  toFun s :=
    let X := derivationEquivSmoothVectorField D
    ⟨fun x ↦ -(P.cotangentLieAlgebroid.sectionsEquiv s x (X x)),
     by
       intro x₀
       have hpair := (P.cotangentLieAlgebroid.sectionsEquiv s).contMDiff.clm_bundle_apply
         (E₂ := Bundle.Trivial M ℝ) X.contMDiff x₀
       rw [Bundle.contMDiffAt_section_iff] at hpair
       have h0 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
           (fun x ↦ P.cotangentLieAlgebroid.sectionsEquiv s x (X x)) x₀ := by
         simpa only [Bundle.Trivial.eq_trivialization M ℝ,
           Bundle.Trivial.trivialization_apply] using hpair
       exact h0.neg⟩
  map_add' s₁ s₂ := by
    ext x
    change -((P.cotangentLieAlgebroid.sectionsEquiv (s₁ + s₂)) x _) =
      -((P.cotangentLieAlgebroid.sectionsEquiv s₁) x _) +
        -((P.cotangentLieAlgebroid.sectionsEquiv s₂) x _)
    rw [map_add, ContMDiffSection.coe_add, Pi.add_apply, add_apply, neg_add]
  map_smul' f s := by
    ext x
    change -((P.cotangentLieAlgebroid.sectionsEquiv (f • s)) x _) =
      f x * -((P.cotangentLieAlgebroid.sectionsEquiv s) x _)
    rw [map_smul, ContMDiffSection.smul_apply, smul_apply, smul_eq_mul, mul_neg]

/-- Canonical `ℝ`-linear equivalence between degree-one Chevalley–Eilenberg cochains of
`P.cotangentLieAlgebroid` and `ℝ`-derivations of `C^∞⟮I, M; ℝ⟯`. -/
def oneCochainEquivDerivation (P : PoissonManifold I M) :
    P.cotangentLieAlgebroid.OneCochain ≃ₗ[ℝ] Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ where
  toFun := derivationOfOneCochain P
  map_add' θ₁ θ₂ := by
    ext f x
    change -(θ₁ (exactCotangentSection P f) x + θ₂ (exactCotangentSection P f) x) =
      -(θ₁ (exactCotangentSection P f) x) + -(θ₂ (exactCotangentSection P f) x)
    ring
  map_smul' c θ := by
    ext f x
    change -((c • θ) (exactCotangentSection P f) x) = _
    simp [derivationOfOneCochain]
  invFun := oneCochainOfDerivation P
  left_inv θ := by
    ext s x₀
    obtain ⟨u, c, huc⟩ := exists_local_coframe_expansion
      (P.cotangentLieAlgebroid.sectionsEquiv s)
      (P.cotangentLieAlgebroid.sectionsEquiv s).contMDiff x₀
    let approx : P.cotangentLieAlgebroid.Sections := ∑ i, u i • exactCotangentSection P (c i)
    have heq : ∀ᶠ y in 𝓝 x₀,
        P.cotangentLieAlgebroid.sectionsEquiv approx y =
          P.cotangentLieAlgebroid.sectionsEquiv s y := by
      filter_upwards [huc] with y hy
      rw [hy]
      ext v
      simp only [approx, sectionsEquiv_sum_apply, map_smul, ContMDiffSection.smul_apply,
        exactCotangentSection, LinearEquiv.apply_symm_apply,
        SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, sum_apply, smul_apply]
    rw [← oneCochain_congr_of_eventuallyEq P θ heq,
      ← oneCochain_congr_of_eventuallyEq P (oneCochainOfDerivation P (derivationOfOneCochain P θ))
        heq]
    simp only [approx, map_sum, map_smul, smul_eq_mul, ContMDiffMap.coe_sum, Finset.sum_apply,
      ContMDiffMap.coe_mul, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    change -(P.cotangentLieAlgebroid.sectionsEquiv (exactCotangentSection P (c i)) x₀
      (derivationEquivSmoothVectorField (derivationOfOneCochain P θ) x₀)) =
      θ (exactCotangentSection P (c i)) x₀
    rw [exactCotangentSection, LinearEquiv.apply_symm_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      Derivation.derivationEquivSmoothVectorField_apply_apply, Derivation.mvfderiv_vectorField]
    simp only [derivationOfOneCochain, Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
    rfl
  right_inv D := by
    ext f x
    change -(-(P.cotangentLieAlgebroid.sectionsEquiv (exactCotangentSection P f) x
      (derivationEquivSmoothVectorField D x))) = D f x
    rw [neg_neg, exactCotangentSection, LinearEquiv.apply_symm_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      Derivation.derivationEquivSmoothVectorField_apply_apply, Derivation.mvfderiv_vectorField]

@[simp, grind =] theorem oneCochainEquivDerivation_apply (P : PoissonManifold I M)
    (θ : P.cotangentLieAlgebroid.OneCochain) (f : C^∞⟮I, M; ℝ⟯) :
    P.oneCochainEquivDerivation θ f =
      -θ (P.cotangentLieAlgebroid.sectionsEquiv.symm
        (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) := by rfl

@[simp, grind =] theorem oneCochainEquivDerivation_symm_apply (P : PoissonManifold I M)
    (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) (s : P.cotangentLieAlgebroid.Sections)
    (x : M) :
    P.oneCochainEquivDerivation.symm D s x =
      -(P.cotangentLieAlgebroid.sectionsEquiv s x
        (derivationEquivSmoothVectorField D x)) := by rfl

private def altFinOneEquiv (P : PoissonManifold I M) :
    (P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ≃ₗ[C^∞⟮I, M; ℝ⟯]
      P.cotangentLieAlgebroid.OneCochain where
  toFun α :=
    { toFun s := α ![s]
      map_add' s₁ s₂ := by
        have h0 : Function.update ![s₁] 0 s₁ = ![s₁] :=
          funext fun i ↦ by fin_cases i; rfl
        have h1 : (![s₁ + s₂] : Fin 1 → _) = Function.update ![s₁] 0 (s₁ + s₂) :=
          funext fun i ↦ by fin_cases i; rfl
        have h2 : (![s₂] : Fin 1 → _) = Function.update ![s₁] 0 s₂ :=
          funext fun i ↦ by fin_cases i; rfl
        rw [h1, α.map_update_add, h0, ← h2]
      map_smul' f s := by
        have h0 : Function.update ![s] 0 s = ![s] :=
          funext fun i ↦ by fin_cases i; rfl
        have h1 : (![f • s] : Fin 1 → _) = Function.update ![s] 0 (f • s) :=
          funext fun i ↦ by fin_cases i; rfl
        rw [h1, α.map_update_smul, h0, RingHom.id_apply] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun θ := AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1) θ
  left_inv α :=
    AlternatingMap.ext fun _ ↦ congrArg α (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := rfl

private lemma twoCochain_eq_zero_of_exact (P : PoissonManifold I M)
    (η : P.cotangentLieAlgebroid.TwoCochain)
    (hexact : ∀ f g : C^∞⟮I, M; ℝ⟯,
      η ![exactCotangentSection P f, exactCotangentSection P g] = 0) :
    η = 0 := by
  ext v x₀
  have hv : v = ![v 0, v 1] := funext fun j ↦ by fin_cases j <;> rfl
  rw [hv, zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  obtain ⟨u₀, c₀, huc₀⟩ := exists_local_coframe_expansion
    (P.cotangentLieAlgebroid.sectionsEquiv (v 0))
    (P.cotangentLieAlgebroid.sectionsEquiv (v 0)).contMDiff x₀
  obtain ⟨u₁, c₁, huc₁⟩ := exists_local_coframe_expansion
    (P.cotangentLieAlgebroid.sectionsEquiv (v 1))
    (P.cotangentLieAlgebroid.sectionsEquiv (v 1)).contMDiff x₀
  let a₀ : P.cotangentLieAlgebroid.Sections := ∑ i, u₀ i • exactCotangentSection P (c₀ i)
  let a₁ : P.cotangentLieAlgebroid.Sections := ∑ j, u₁ j • exactCotangentSection P (c₁ j)
  have heq₀ : ∀ᶠ y in 𝓝 x₀,
      P.cotangentLieAlgebroid.sectionsEquiv (v 0) y =
        P.cotangentLieAlgebroid.sectionsEquiv a₀ y := by
    filter_upwards [huc₀] with y hy; rw [hy]; ext w
    simp only [a₀, sectionsEquiv_sum_apply, map_smul, ContMDiffSection.smul_apply,
      exactCotangentSection, LinearEquiv.apply_symm_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, sum_apply, smul_apply]
  have heq₁ : ∀ᶠ y in 𝓝 x₀,
      P.cotangentLieAlgebroid.sectionsEquiv (v 1) y =
        P.cotangentLieAlgebroid.sectionsEquiv a₁ y := by
    filter_upwards [huc₁] with y hy; rw [hy]; ext w
    simp only [a₁, sectionsEquiv_sum_apply, map_smul, ContMDiffSection.smul_apply,
      exactCotangentSection, LinearEquiv.apply_symm_apply,
      SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, sum_apply, smul_apply]
  have hstep₀ : η ![v 0, v 1] x₀ = η ![a₀, v 1] x₀ := by
    have hflip : ∀ s, η ![s, v 1] = -altFinOneEquiv P (η.curryLeft (v 1)) s := fun s ↦ by
      change η ![s, v 1] = -(η.curryLeft (v 1) ![s])
      rw [AlternatingMap.curryLeft_apply_apply]
      have hcons : Matrix.vecCons (v 1) ![s] = ![s, v 1] ∘ Equiv.swap (0 : Fin 2) 1 :=
        funext fun j ↦ by fin_cases j <;> rfl
      rw [hcons, η.map_swap ![s, v 1] (by decide : (0 : Fin 2) ≠ 1), neg_neg]
    rw [hflip (v 0), hflip a₀, ContMDiffMap.coe_neg, ContMDiffMap.coe_neg, Pi.neg_apply,
      Pi.neg_apply, neg_inj]
    exact oneCochain_congr_of_eventuallyEq P (altFinOneEquiv P (η.curryLeft (v 1))) heq₀
  have hstep₁ : η ![a₀, v 1] x₀ = η ![a₀, a₁] x₀ := by
    have hcur : ∀ s, η ![a₀, s] = altFinOneEquiv P (η.curryLeft a₀) s := fun s ↦ by
      change η ![a₀, s] = η.curryLeft a₀ ![s]
      rw [AlternatingMap.curryLeft_apply_apply]
    rw [hcur (v 1), hcur a₁]
    exact oneCochain_congr_of_eventuallyEq P _ heq₁
  rw [hstep₀, hstep₁]
  have hexpand : η ![a₀, a₁] =
      ∑ i, ∑ j, (u₀ i * u₁ j) • η ![exactCotangentSection P (c₀ i),
        exactCotangentSection P (c₁ j)] := by
    simp only [a₀, a₁]
    rw [show (![∑ i, u₀ i • exactCotangentSection P (c₀ i),
        ∑ j, u₁ j • exactCotangentSection P (c₁ j)] : Fin 2 → _) =
      Function.update ![0, ∑ j, u₁ j • exactCotangentSection P (c₁ j)] 0
        (∑ i, u₀ i • exactCotangentSection P (c₀ i)) from
      funext fun k ↦ by fin_cases k <;> rfl]
    rw [η.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [η.map_update_smul]
    have hupd : Function.update ![0, ∑ j, u₁ j • exactCotangentSection P (c₁ j)] 0
        (exactCotangentSection P (c₀ i)) =
      Function.update ![exactCotangentSection P (c₀ i), 0] 1
        (∑ j, u₁ j • exactCotangentSection P (c₁ j)) :=
      funext fun k ↦ by fin_cases k <;> rfl
    rw [hupd, η.map_update_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [η.map_update_smul, smul_smul]
    congr 2; ext k; fin_cases k <;> rfl
  rw [hexpand]
  simp [hexact]

/-- A degree-one Chevalley–Eilenberg cochain `θ` of `P.cotangentLieAlgebroid` is closed if and
only if the associated derivation `P.oneCochainEquivDerivation θ` is a Poisson derivation. -/
theorem mem_ker_ceDiff1_iff_isPoissonDerivation (P : PoissonManifold I M)
    (θ : P.cotangentLieAlgebroid.OneCochain) :
    θ ∈ LinearMap.ker P.cotangentLieAlgebroid.ceDiff1 ↔
      (P.oneCochainEquivDerivation θ).IsPoissonDerivation P.bracket := by
  let D := P.oneCochainEquivDerivation θ
  have hθdf : ∀ f : C^∞⟮I, M; ℝ⟯, θ (exactCotangentSection P f) = -D f := fun f ↦ by
    change θ (exactCotangentSection P f) = -(-θ (exactCotangentSection P f))
    rw [neg_neg]
  have hanchor : ∀ f g : C^∞⟮I, M; ℝ⟯,
      P.cotangentLieAlgebroid.anchorDeriv
        (P.cotangentLieAlgebroid.sectionsEquiv (exactCotangentSection P f)) g =
        P.bracket f g := fun f g ↦ by
    ext x
    simp [LieAlgebroid.anchorDeriv_apply, exactCotangentSection, P.bracket_apply]
    rfl
  have hlie : ∀ f g : C^∞⟮I, M; ℝ⟯,
      ⁅exactCotangentSection P f, exactCotangentSection P g⁆ =
        exactCotangentSection P (P.bracket f g) := fun f g ↦ by
    apply P.cotangentLieAlgebroid.sectionsEquiv.injective
    simp only [LieAlgebroid.sectionsEquiv_lie, exactCotangentSection,
      LinearEquiv.apply_symm_apply]
    rw [P.cotangentLieAlgebroid_bracket_degreeOneEquiv,
      P.isPoissonBracket.oneFormKoszulBracket_mextDeriv_ofFunction]
  rw [LinearMap.mem_ker, Derivation.isPoissonDerivation_iff]
  constructor
  · intro h f g
    have hfg := congr($h ![exactCotangentSection P f, exactCotangentSection P g])
    rw [LieAlgebroid.ceDiff1_apply, zero_apply] at hfg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hθdf, hlie, hanchor, map_neg,
      P.isPoissonBracket.skew g (D f)] at hfg
    ext x
    have hx := congr($hfg x)
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_zero,
      ContMDiffMap.coe_add, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.add_apply] at hx ⊢
    dsimp only [D] at hx
    linarith
  · intro hD
    refine twoCochain_eq_zero_of_exact P _ fun f g ↦ ?_
    rw [LieAlgebroid.ceDiff1_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hθdf, hlie, hanchor, map_neg,
      P.isPoissonBracket.skew g (D f)]
    have hDfg : D (P.bracket f g) = P.bracket (D f) g + P.bracket f (D g) := hD f g
    rw [hDfg]
    ext x
    simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
      ContMDiffMap.coe_zero, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    ring

/-- Under `P.oneCochainEquivDerivation`, exact `1`-cochains `d^0 h` correspond to Hamiltonian
derivations `{h, ·}`. -/
@[simp, grind =] theorem oneCochainEquivDerivation_ceDiff0 (P : PoissonManifold I M)
    (h : C^∞⟮I, M; ℝ⟯) :
    P.oneCochainEquivDerivation (P.cotangentLieAlgebroid.ceDiff0 h) =
      P.isPoissonBracket.hamiltonianDerivation h := by
  ext f x
  rw [oneCochainEquivDerivation_apply, LinearMap.IsPoissonBracket.hamiltonianDerivation_apply,
    ContMDiffMap.coe_neg, Pi.neg_apply]
  have h1 : P.cotangentLieAlgebroid.ceDiff0 h (exactCotangentSection P f) =
      P.cotangentLieAlgebroid.anchorDeriv
        (P.cotangentLieAlgebroid.sectionsEquiv (exactCotangentSection P f)) h :=
    LieAlgebroid.ceDiff0_apply _ _ _
  change -(P.cotangentLieAlgebroid.ceDiff0 h (exactCotangentSection P f) x) = P.bracket h f x
  rw [h1, P.isPoissonBracket.skew h f, ContMDiffMap.coe_neg, Pi.neg_apply, neg_inj]
  simp [LieAlgebroid.anchorDeriv_apply, exactCotangentSection, P.bracket_apply]
  rfl

/-- Canonical `ℝ`-linear equivalence between `P.cotangentLieAlgebroid.Cohomology1` and the first
algebraic Poisson cohomology `P.isPoissonBracket.FirstPoissonCohomology`. -/
def cohomology1EquivFirstPoissonCohomology (P : PoissonManifold I M) :
    P.cotangentLieAlgebroid.Cohomology1 ≃ₗ[ℝ] P.isPoissonBracket.FirstPoissonCohomology := by
  let kerEquiv : (LinearMap.ker P.cotangentLieAlgebroid.ceDiff1 :
      Submodule ℝ P.cotangentLieAlgebroid.OneCochain) ≃ₗ[ℝ] P.bracket.poissonDerivations :=
    { toFun θ := ⟨P.oneCochainEquivDerivation θ.1,
        (P.bracket.mem_poissonDerivations_iff).mpr
          ((mem_ker_ceDiff1_iff_isPoissonDerivation P θ.1).mp θ.2)⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _)
      map_smul' _ _ := Subtype.ext (map_smul _ _ _)
      invFun D := ⟨(P.oneCochainEquivDerivation).symm D.1,
        (mem_ker_ceDiff1_iff_isPoissonDerivation P _).mpr
          (by
            rw [LinearEquiv.apply_symm_apply]
            exact (P.bracket.mem_poissonDerivations_iff).mp D.2)⟩
      left_inv θ := Subtype.ext (P.oneCochainEquivDerivation.symm_apply_apply θ.1)
      right_inv D := Subtype.ext (P.oneCochainEquivDerivation.apply_symm_apply D.1) }
  refine Submodule.Quotient.equiv _ P.isPoissonBracket.hamiltonianLieIdeal.toSubmodule kerEquiv ?_
  ext ⟨θ, hθ⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    LieSubmodule.mem_toSubmodule, P.isPoissonBracket.mem_hamiltonianLieIdeal_iff]
  constructor
  · rintro ⟨⟨θ', hθ'⟩, ⟨h, rfl⟩, hEq⟩
    refine ⟨h, ?_⟩
    have hval : P.oneCochainEquivDerivation (P.cotangentLieAlgebroid.ceDiff0 h) = θ :=
      congrArg Subtype.val hEq
    exact hval.symm.trans (oneCochainEquivDerivation_ceDiff0 P h)
  · rintro ⟨h, hh⟩
    refine ⟨⟨P.cotangentLieAlgebroid.ceDiff0 h, P.cotangentLieAlgebroid.ceDiff1_ceDiff0 h⟩,
      ⟨h, rfl⟩, Subtype.ext ?_⟩
    exact (oneCochainEquivDerivation_ceDiff0 P h).trans hh.symm

/-- Action of `cohomology1EquivFirstPoissonCohomology` on a quotient class `[θ]`. -/
@[simp, grind =] theorem cohomology1EquivFirstPoissonCohomology_mk (P : PoissonManifold I M)
    (θ : LinearMap.ker P.cotangentLieAlgebroid.ceDiff1) :
    P.cohomology1EquivFirstPoissonCohomology (Submodule.Quotient.mk θ) =
      P.isPoissonBracket.mkFirstPoissonCohomology
        ⟨P.oneCochainEquivDerivation θ.1,
          (P.bracket.mem_poissonDerivations_iff).mpr
            ((mem_ker_ceDiff1_iff_isPoissonDerivation P θ.1).mp θ.2)⟩ := by
  rw [P.isPoissonBracket.mkFirstPoissonCohomology_def]
  rfl

/-- Inverse action of `cohomology1EquivFirstPoissonCohomology` on a quotient class `[D]`. -/
@[simp, grind =] theorem cohomology1EquivFirstPoissonCohomology_symm_mk (P : PoissonManifold I M)
    (D : P.bracket.poissonDerivations) :
    P.cohomology1EquivFirstPoissonCohomology.symm
        (P.isPoissonBracket.mkFirstPoissonCohomology D) =
      Submodule.Quotient.mk
        ⟨P.oneCochainEquivDerivation.symm D.1,
          (mem_ker_ceDiff1_iff_isPoissonDerivation P _).mpr (by
            rw [LinearEquiv.apply_symm_apply]
            exact (P.bracket.mem_poissonDerivations_iff).mp D.2)⟩ := by
  apply P.cohomology1EquivFirstPoissonCohomology.injective
  rw [LinearEquiv.apply_symm_apply, cohomology1EquivFirstPoissonCohomology_mk]
  exact congrArg P.isPoissonBracket.mkFirstPoissonCohomology
    (Subtype.ext (P.oneCochainEquivDerivation.apply_symm_apply D.1).symm)

/-- **First Lichnerowicz–Poisson cohomology isomorphism**: `H^1_π(M)` is canonically `ℝ`-linearly
isomorphic to `P.isPoissonBracket.FirstPoissonCohomology` (Poisson derivations modulo Hamiltonian
derivations). -/
private def poissonCohomologyOneKerIso (P : PoissonManifold I M) :
    ↑((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).sc' 0 1 2).moduleCatLeftHomologyData.K ≃ₗ[ℝ]
      LinearMap.ker P.cotangentLieAlgebroid.ceDiff1 :=
  let K := LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
    C^∞⟮I, M; ℝ⟯
  let e₁ : (P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ≃ₗ[ℝ]
      P.cotangentLieAlgebroid.OneCochain :=
    (altFinOneEquiv P).restrictScalars ℝ
  have hd₁ : ∀ (α : P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯),
      LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯ 1 α =
        P.cotangentLieAlgebroid.ceDiff1 (e₁ α) := fun α ↦ by
    ext v
    have hv : v = ![v 0, v 1] := funext fun j ↦ by fin_cases j <;> rfl
    rw [hv, LieRinehartAlgebra.deRhamDeriv_one_apply, LieAlgebroid.ceDiff1_apply]
    rfl
  have hK₁ : ∀ (α : (K.sc' 0 1 2).X₂),
      α ∈ LinearMap.ker (K.sc' 0 1 2).g.hom ↔
        e₁ α ∈ LinearMap.ker P.cotangentLieAlgebroid.ceDiff1 := fun α ↦ by
    change (K.d 1 2).hom α = 0 ↔ P.cotangentLieAlgebroid.ceDiff1 (e₁ α) = 0
    rw [LieRinehartAlgebra.cochainComplex_d_succ]
    exact (hd₁ α) ▸ Iff.rfl
  { toFun α := ⟨e₁ ((K.sc' 0 1 2).moduleCatLeftHomologyData.i α), (hK₁ _).mp α.2⟩
    map_add' _ _ := Subtype.ext (map_add e₁ _ _)
    map_smul' _ _ := Subtype.ext (map_smul e₁ _ _)
    invFun θ := ⟨e₁.symm θ.1, (hK₁ (e₁.symm θ.1)).mpr (by rw [e₁.apply_symm_apply]; exact θ.2)⟩
    left_inv α := Subtype.ext (e₁.symm_apply_apply α.1)
    right_inv θ := Subtype.ext (e₁.apply_symm_apply θ.1) }

private theorem poissonCohomologyOneKerIso_apply (P : PoissonManifold I M)
    (α : ↑((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).sc' 0 1 2).moduleCatLeftHomologyData.K)
    (s : P.cotangentLieAlgebroid.Sections) :
    (poissonCohomologyOneKerIso P α : P.cotangentLieAlgebroid.OneCochain) s =
      (DFunLike.coe
        (F := P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
        (((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
          P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).sc' 0 1 2).moduleCatLeftHomologyData.i
          α)) ![s] :=
  rfl

/-- Quotient-stage isomorphism factoring `poissonCohomologyOneEquiv` through
`moduleCatLeftHomologyData.H`. -/
private def poissonCohomologyOneQuotEquiv (P : PoissonManifold I M) :
    ↑((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯).sc' 0 1 2).moduleCatLeftHomologyData.H ≃ₗ[ℝ]
      P.isPoissonBracket.FirstPoissonCohomology :=
  let K := LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
    C^∞⟮I, M; ℝ⟯
  let e₀ : (P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ≃ₗ[ℝ]
      C^∞⟮I, M; ℝ⟯ :=
    (AlternatingMap.constLinearEquivOfIsEmpty.symm).restrictScalars ℝ
  let e₁ : (P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ≃ₗ[ℝ]
      P.cotangentLieAlgebroid.OneCochain :=
    (altFinOneEquiv P).restrictScalars ℝ
  have hd₀ : ∀ (α : P.cotangentLieAlgebroid.Sections [⋀^Fin 0]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯),
      e₁ (LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯ 0 α) =
        P.cotangentLieAlgebroid.ceDiff0 (e₀ α) := fun α ↦ by
    refine LinearMap.ext fun s ↦ ?_
    change LieRinehartAlgebra.deRhamDeriv ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯ 0 α ![s] = _
    rw [LieRinehartAlgebra.deRhamDeriv_zero_apply, LieAlgebroid.ceDiff0_apply,
      Matrix.cons_val_zero, LieAlgebroid.Sections.lie_def]
    exact congrArg (P.cotangentLieAlgebroid.anchorDeriv (P.cotangentLieAlgebroid.sectionsEquiv s))
      (congrArg α (Subsingleton.elim _ _))
  have hrange : Submodule.map (poissonCohomologyOneKerIso P).toLinearMap
        (LinearMap.range (K.sc' 0 1 2).moduleCatToCycles) =
      Submodule.comap (LinearMap.ker P.cotangentLieAlgebroid.ceDiff1).subtype
        (LinearMap.range P.cotangentLieAlgebroid.ceDiff0) := by
    ext ⟨θ, hθ⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨α₀, rfl⟩, hEq⟩
      refine ⟨e₀ α₀, ?_⟩
      have h1 : e₁ ((K.d 0 1).hom α₀) = θ := congrArg Subtype.val hEq
      rw [LieRinehartAlgebra.cochainComplex_d_succ] at h1
      exact (hd₀ α₀).symm.trans h1
    · rintro ⟨f, rfl⟩
      refine ⟨(K.sc' 0 1 2).moduleCatToCycles (e₀.symm f), ⟨e₀.symm f, rfl⟩, Subtype.ext ?_⟩
      change e₁ ((K.d 0 1).hom (e₀.symm f)) = P.cotangentLieAlgebroid.ceDiff0 f
      rw [LieRinehartAlgebra.cochainComplex_d_succ]
      exact (hd₀ (e₀.symm f)).trans (congrArg P.cotangentLieAlgebroid.ceDiff0
        (e₀.apply_symm_apply f))
  (Submodule.Quotient.equiv _ _ (poissonCohomologyOneKerIso P) hrange).trans
    (cohomology1EquivFirstPoissonCohomology P)

private theorem poissonCohomologyOneQuotEquiv_π (P : PoissonManifold I M)
    (c : ↑((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯).sc' 0 1 2).moduleCatLeftHomologyData.K) :
    poissonCohomologyOneQuotEquiv P
      (((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯).sc' 0 1 2).moduleCatLeftHomologyData.π c) =
      P.cohomology1EquivFirstPoissonCohomology
        (Submodule.Quotient.mk (poissonCohomologyOneKerIso P c)) :=
  rfl

/-- **First Lichnerowicz–Poisson cohomology isomorphism**: `H^1_π(M)` is canonically `ℝ`-linearly
isomorphic to `P.isPoissonBracket.FirstPoissonCohomology` (Poisson derivations modulo Hamiltonian
derivations). -/
def poissonCohomologyOneEquiv (P : PoissonManifold I M) :
    P.PoissonCohomology 1 ≃ₗ[ℝ] P.isPoissonBracket.FirstPoissonCohomology :=
  let K := LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
    C^∞⟮I, M; ℝ⟯
  let isoH := (K.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    (K.sc' 0 1 2).moduleCatHomologyIso).toLinearEquiv
  isoH.trans (poissonCohomologyOneQuotEquiv P)

/-- Evaluating `P.poissonCohomologyOneEquiv` on the homology class of a `1`-cocycle `z`. -/
theorem poissonCohomologyOneEquiv_homologyπ (P : PoissonManifold I M)
    (z : (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯).cycles 1)
    (D : P.bracket.poissonDerivations)
    (hD : ∀ f : C^∞⟮I, M; ℝ⟯, D.1 f =
      -(DFunLike.coe
        (F := P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯)
        ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
          C^∞⟮I, M; ℝ⟯).iCycles 1 z))
          ![P.cotangentLieAlgebroid.sectionsEquiv.symm
            (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)))]) :
    P.poissonCohomologyOneEquiv
      ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯).homologyπ 1 z) =
      P.isPoissonBracket.mkFirstPoissonCohomology D := by
  let K := LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
    C^∞⟮I, M; ℝ⟯
  let S := K.sc' 0 1 2
  have hπ1 : (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom (K.homologyπ 1 z) =
      S.homologyπ ((K.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom z) := by
    rw [← CategoryTheory.ConcreteCategory.comp_apply, K.π_homologyIsoSc'_hom,
      CategoryTheory.ConcreteCategory.comp_apply]
  have hπ2 : S.moduleCatHomologyIso.hom
      (S.homologyπ ((K.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom z)) =
      S.moduleCatLeftHomologyData.π
        (S.moduleCatCyclesIso.hom ((K.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom z)) := by
    rw [← CategoryTheory.ConcreteCategory.comp_apply, S.π_moduleCatCyclesIso_hom,
      CategoryTheory.ConcreteCategory.comp_apply]
  have hi : S.moduleCatLeftHomologyData.i
      (S.moduleCatCyclesIso.hom ((K.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom z)) =
      K.iCycles 1 z := by
    rw [← CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ShortComplex.moduleCatCyclesIso_hom_i,
      ← CategoryTheory.ConcreteCategory.comp_apply, K.cyclesIsoSc'_hom_iCycles]
  have hdef : P.poissonCohomologyOneEquiv (K.homologyπ 1 z) =
      P.poissonCohomologyOneQuotEquiv
        (S.moduleCatHomologyIso.hom
          ((K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom (K.homologyπ 1 z))) := rfl
  rw [hdef, hπ1, hπ2, poissonCohomologyOneQuotEquiv_π, cohomology1EquivFirstPoissonCohomology_mk]
  refine congrArg P.isPoissonBracket.mkFirstPoissonCohomology (Subtype.ext (Derivation.ext fun f ↦
    ?_))
  rw [oneCochainEquivDerivation_apply, poissonCohomologyOneKerIso_apply]
  have heval := congrArg
    (fun β : P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ ↦
      -(β ![P.cotangentLieAlgebroid.sectionsEquiv.symm
        (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)))])) hi
  exact heval.trans (hD f).symm

/-- Inverse action of `P.poissonCohomologyOneEquiv` on the class `[D]` of a Poisson derivation as
the homology class of the corresponding `1`-cocycle. -/
theorem poissonCohomologyOneEquiv_symm_mk (P : PoissonManifold I M)
    (D : P.bracket.poissonDerivations)
    (hη : (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
      P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).d 1 2
      (AlternatingMap.ofSubsingleton C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
        C^∞⟮I, M; ℝ⟯ (0 : Fin 1) (P.oneCochainEquivDerivation.symm D.1)) = 0) :
    P.poissonCohomologyOneEquiv.symm (P.isPoissonBracket.mkFirstPoissonCohomology D) =
      (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
        P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).homologyπ 1
        ((LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯
          P.cotangentLieAlgebroid.Sections C^∞⟮I, M; ℝ⟯).moduleCatCyclesMk
          (AlternatingMap.ofSubsingleton C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
            C^∞⟮I, M; ℝ⟯ (0 : Fin 1) (P.oneCochainEquivDerivation.symm D.1)) 2
          (CochainComplex.next ℕ 1) hη) := by
  apply P.poissonCohomologyOneEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  refine (P.poissonCohomologyOneEquiv_homologyπ _ D fun f ↦ ?_).symm
  have hi := HomologicalComplex.iCycles_moduleCatCyclesMk
    (LieRinehartAlgebra.cochainComplex ℝ C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯)
    1
    (AlternatingMap.ofSubsingleton C^∞⟮I, M; ℝ⟯ P.cotangentLieAlgebroid.Sections
      C^∞⟮I, M; ℝ⟯ (0 : Fin 1) (P.oneCochainEquivDerivation.symm D.1))
    2 (CochainComplex.next ℕ 1) hη
  have heval := congrArg
    (fun α : P.cotangentLieAlgebroid.Sections [⋀^Fin 1]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯ ↦
      -(α ![P.cotangentLieAlgebroid.sectionsEquiv.symm
        (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)))])) hi
  refine Eq.trans ?_ heval.symm
  change D.1 f = -((P.oneCochainEquivDerivation.symm D.1)
    (P.cotangentLieAlgebroid.sectionsEquiv.symm
      (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 (SmoothForm.ofFunction f)))))
  exact ((P.oneCochainEquivDerivation_apply _ f).symm.trans
    (congrArg (fun d : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ ↦ d f)
      (P.oneCochainEquivDerivation.apply_symm_apply D.1))).symm

end Cohomology

end PoissonManifold

/-! ### 2. Euclidean Darboux and `𝔰𝔬(3)*` Lie–Poisson Separation Witnesses -/

section EuclideanWitnesses

/-- Canonical Darboux `PoissonManifold` on `EuclideanSpace ℝ (Fin 2)`. -/
def darbouxPoissonManifold :
    PoissonManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  PoissonManifold.ofPoissonBracket EuclideanSpace.isPoissonBracket_darbouxPoissonBracket

theorem darbouxPoissonManifold_def :
    darbouxPoissonManifold =
      PoissonManifold.ofPoissonBracket
        EuclideanSpace.isPoissonBracket_darbouxPoissonBracket := by rfl

@[simp, grind =] theorem bracket_darbouxPoissonManifold :
    darbouxPoissonManifold.bracket = EuclideanSpace.darbouxPoissonBracket := by
  rw [darbouxPoissonManifold_def, PoissonManifold.bracket_ofPoissonBracket]

/-- At every `x : EuclideanSpace ℝ (Fin 2)`, `darbouxPoissonManifold` has rank `2`. -/
@[simp, grind =] theorem rankAt_darbouxPoissonManifold (x : EuclideanSpace ℝ (Fin 2)) :
    darbouxPoissonManifold.rankAt x = 2 := by
  rw [darbouxPoissonManifold_def, PoissonManifold.rankAt_ofPoissonBracket,
    EuclideanSpace.characteristicDist_darbouxPoissonBracket, finrank_top]
  exact finrank_euclideanSpace_fin

/-- The Darboux Poisson manifold on `ℝ²` is regular (constant rank `2`). -/
theorem isRegularPoisson_darbouxPoissonManifold : darbouxPoissonManifold.IsRegularPoisson :=
  darbouxPoissonManifold.isRegularPoisson_iff.mpr ⟨2, rankAt_darbouxPoissonManifold⟩

/-- Zeroth Lichnerowicz–Poisson cohomology of the Darboux plane is isomorphic to `ℝ`. -/
def darbouxPoissonCohomologyZeroEquivReal :
    darbouxPoissonManifold.PoissonCohomology 0 ≃ₗ[ℝ] ℝ := by
  have hcenter : (darbouxPoissonManifold.isPoissonBracket.poissonCenter :
      Set C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯) =
      Set.range (algebraMap ℝ _) := by
    rw [darbouxPoissonManifold_def, PoissonManifold.poissonCenter_ofPoissonBracket]
    exact EuclideanSpace.poissonCenter_darbouxPoissonBracket
  have hcenter_iff : ∀ f, f ∈ darbouxPoissonManifold.isPoissonBracket.poissonCenter ↔
      f ∈ Set.range (algebraMap ℝ _) :=
    fun f ↦ Set.ext_iff.mp hcenter f
  let constEquiv : ℝ ≃ₗ[ℝ] darbouxPoissonManifold.isPoissonBracket.poissonCenter :=
    { toFun c := ⟨algebraMap ℝ _ c, (hcenter_iff _).mpr ⟨c, rfl⟩⟩
      map_add' c₁ c₂ := Subtype.ext (map_add _ c₁ c₂)
      map_smul' c₁ c₂ := Subtype.ext (by ext x; simp [Algebra.algebraMap_eq_smul_one, smul_smul])
      invFun f := f.1 0
      left_inv c := by
        change (algebraMap ℝ
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ c) 0 = c
        simp [Algebra.algebraMap_eq_smul_one]
      right_inv f := by
        obtain ⟨c, hc⟩ := (hcenter_iff f.1).mp f.2
        ext x
        have h0 : f.1 0 = c := by
          have := congrArg (· (0 : EuclideanSpace ℝ (Fin 2))) hc.symm
          simpa [Algebra.algebraMap_eq_smul_one] using this
        have hx : f.1 x = c := by
          have := congrArg (· x) hc.symm
          simpa [Algebra.algebraMap_eq_smul_one] using this
        change (algebraMap ℝ
          C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ (f.1 0)) x = f.1 x
        simp [Algebra.algebraMap_eq_smul_one, h0, hx] }
  exact darbouxPoissonManifold.poissonCohomologyZeroEquiv.trans constEquiv.symm

/-- Evaluation of `darbouxPoissonCohomologyZeroEquivReal` recovers the constant value at `0`. -/
@[simp, grind =] theorem darbouxPoissonCohomologyZeroEquivReal_apply
    (c : darbouxPoissonManifold.PoissonCohomology 0) :
    darbouxPoissonCohomologyZeroEquivReal c =
      (darbouxPoissonManifold.poissonCohomologyZeroEquiv c :
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯) 0 := by
  rfl

/-- Inverse of `darbouxPoissonCohomologyZeroEquivReal` sends `r : ℝ` to the class of the constant
function `r`. -/
@[simp, grind =] theorem darbouxPoissonCohomologyZeroEquivReal_symm_apply (r : ℝ) :
    (darbouxPoissonManifold.poissonCohomologyZeroEquiv
      (darbouxPoissonCohomologyZeroEquivReal.symm r) :
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯) =
      algebraMap ℝ _ r := by
  dsimp only [darbouxPoissonCohomologyZeroEquivReal, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm]
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Every degree-`0` Lichnerowicz–Poisson cohomology class on the Darboux plane is constant with
pointwise value `darbouxPoissonCohomologyZeroEquivReal c`. -/
theorem darbouxPoissonCohomologyZeroEquivReal_eq_eval
    (c : darbouxPoissonManifold.PoissonCohomology 0) (x : EuclideanSpace ℝ (Fin 2)) :
    (darbouxPoissonManifold.poissonCohomologyZeroEquiv c :
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯) x =
      darbouxPoissonCohomologyZeroEquivReal c := by
  conv_lhs => rw [← darbouxPoissonCohomologyZeroEquivReal.symm_apply_apply c,
    darbouxPoissonCohomologyZeroEquivReal_symm_apply]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Canonical linear `𝔰𝔬(3)*` Lie–Poisson manifold on `EuclideanSpace ℝ (Fin 3)`. -/
def so3LiePoissonManifold :
    PoissonManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  PoissonManifold.ofPoissonBracket EuclideanSpace.isPoissonBracket_so3LiePoissonBracket

theorem so3LiePoissonManifold_def :
    so3LiePoissonManifold =
      PoissonManifold.ofPoissonBracket
        EuclideanSpace.isPoissonBracket_so3LiePoissonBracket := by rfl

@[simp, grind =] theorem bracket_so3LiePoissonManifold :
    so3LiePoissonManifold.bracket = EuclideanSpace.so3LiePoissonBracket := by
  rw [so3LiePoissonManifold_def, PoissonManifold.bracket_ofPoissonBracket]

/-- At the origin `0 : EuclideanSpace ℝ (Fin 3)`, `so3LiePoissonManifold` has rank `0`. -/
@[simp, grind =] theorem rankAt_so3LiePoissonManifold_zero :
    so3LiePoissonManifold.rankAt 0 = 0 := by
  rw [so3LiePoissonManifold_def, PoissonManifold.rankAt_ofPoissonBracket,
    EuclideanSpace.characteristicDist_so3LiePoissonBracket_zero, finrank_bot]

/-- At `e₀ = EuclideanSpace.single 0 1`, `so3LiePoissonManifold` has rank `2`. -/
theorem rankAt_so3LiePoissonManifold_single_zero :
    so3LiePoissonManifold.rankAt (EuclideanSpace.single 0 1) = 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀ := b 1
  let v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀ := b 2
  have hb := b.lineDerivation_smoothCoord
  have hx₀ : x₀ = b 0 := by simp [x₀, b]
  have hc0 : b.smoothCoord 0 x₀ = 1 := by
    rw [b.smoothCoord_apply, hx₀, b.coord_apply, b.repr_self]; simp
  have hc1 : b.smoothCoord 1 x₀ = 0 := by
    rw [b.smoothCoord_apply, hx₀, b.coord_apply, b.repr_self]; simp
  have hc2 : b.smoothCoord 2 x₀ = 0 := by
    rw [b.smoothCoord_apply, hx₀, b.coord_apply, b.repr_self]; simp
  have hham1 : so3LiePoissonManifold.isPoissonBracket.hamiltonianVectorField
      (b.smoothCoord 1) x₀ = v₂ := by
    apply tangentToPointDerivation_injective x₀
    ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      so3LiePoissonManifold.isPoissonBracket.mvfderiv_hamiltonianVectorField,
      mvfderiv_eq_fderiv_apply, bracket_so3LiePoissonManifold]
    have hdef := congrArg (· x₀) (EuclideanSpace.so3LiePoissonBracket_def (b.smoothCoord 1) g)
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.add_apply,
      Pi.mul_apply, Pi.sub_apply, show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl,
      hc0, hc1, hc2, hb, ↓reduceIte, Fin.isValue, one_ne_zero,
      show (1 : Fin 3) ≠ 2 by decide, ContMDiffMap.coe_one, ContMDiffMap.coe_zero, Pi.one_apply,
      Pi.zero_apply] at hdef
    rw [hdef]
    simp only [one_mul, zero_mul, sub_zero, zero_sub, add_zero, zero_add]
    rw [lineDerivation_apply_apply]
  have hham2 : so3LiePoissonManifold.isPoissonBracket.hamiltonianVectorField
      (-b.smoothCoord 2) x₀ = v₁ := by
    apply tangentToPointDerivation_injective x₀
    ext (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      so3LiePoissonManifold.isPoissonBracket.mvfderiv_hamiltonianVectorField,
      mvfderiv_eq_fderiv_apply, bracket_so3LiePoissonManifold, map_neg, LinearMap.neg_apply,
      ContMDiffMap.coe_neg, Pi.neg_apply]
    have hdef := congrArg (· x₀) (EuclideanSpace.so3LiePoissonBracket_def (b.smoothCoord 2) g)
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.add_apply,
      Pi.mul_apply, Pi.sub_apply, show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis = b from rfl,
      hc0, hc1, hc2, hb, ↓reduceIte, Fin.isValue, show (2 : Fin 3) ≠ 1 by decide,
      ContMDiffMap.coe_one, ContMDiffMap.coe_zero, Pi.one_apply, Pi.zero_apply] at hdef
    rw [hdef]
    simp only [one_mul, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_neg]
    rw [lineDerivation_apply_apply]
  have hmem2 : v₂ ∈ so3LiePoissonManifold.isPoissonBracket.characteristicDist x₀ :=
    (so3LiePoissonManifold.isPoissonBracket
      |>.mem_characteristicDist_iff_exists_hamiltonianVectorField).mpr ⟨b.smoothCoord 1, hham1⟩
  have hmem1 : v₁ ∈ so3LiePoissonManifold.isPoissonBracket.characteristicDist x₀ :=
    (so3LiePoissonManifold.isPoissonBracket
      |>.mem_characteristicDist_iff_exists_hamiltonianVectorField).mpr ⟨-b.smoothCoord 2, hham2⟩
  have hspan : Submodule.span ℝ
      ({v₁, v₂} : Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀)) ≤
      so3LiePoissonManifold.isPoissonBracket.characteristicDist x₀ := by
    rw [Submodule.span_le]
    rintro v (rfl | rfl) <;> assumption
  have hlin : LinearIndependent ℝ ![v₁, v₂] := by
    rw [LinearIndependent.pair_iff]
    intro c₁ c₂ hc
    have hc' : c₁ • b 1 + c₂ • b 2 = 0 := hc
    have h1 := congrArg (b.coord 1) hc'
    have h2 := congrArg (b.coord 2) hc'
    simp only [map_add, map_smul, map_zero, b.coord_apply, b.repr_self] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have h2le : 2 ≤ so3LiePoissonManifold.rankAt x₀ := by
    have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v₁, v₂])) = 2 := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    have hrange : Set.range ![v₁, v₂] =
        ({v₁, v₂} : Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀)) := by
      ext v; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hrange] at hfr
    rw [so3LiePoissonManifold.rankAt_def, ← hfr]
    exact Submodule.finrank_mono hspan
  have hle3 : so3LiePoissonManifold.rankAt x₀ ≤ 3 := by
    rw [so3LiePoissonManifold.rankAt_def]
    have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀) = 3 :=
      finrank_euclideanSpace_fin
    exact (Submodule.finrank_le _).trans hfin.le
  obtain ⟨k, hk⟩ := so3LiePoissonManifold.even_rankAt x₀
  change so3LiePoissonManifold.rankAt x₀ = 2
  omega

/-- The `𝔰𝔬(3)*` Lie–Poisson manifold on `ℝ³` is not regular (`rankAt 0 = 0 ≠ 2 = rankAt e₀`). -/
theorem not_isRegularPoisson_so3LiePoissonManifold :
    ¬ so3LiePoissonManifold.IsRegularPoisson := by
  rw [PoissonManifold.isRegularPoisson_iff]
  rintro ⟨r, hr⟩
  have h0 := hr 0
  have h1 := hr (EuclideanSpace.single 0 1)
  rw [rankAt_so3LiePoissonManifold_zero] at h0
  rw [rankAt_so3LiePoissonManifold_single_zero] at h1
  omega

/-- The cohomology classes of `1` and `so3QuadraticCasimir` are `ℝ`-linearly independent in
`so3LiePoissonManifold.PoissonCohomology 0`. -/
theorem linearIndependent_casimirs_so3LiePoissonManifold :
    ∃ c₁ c₂ : so3LiePoissonManifold.PoissonCohomology 0,
      (so3LiePoissonManifold.poissonCohomologyZeroEquiv c₁ :
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) = 1 ∧
      (so3LiePoissonManifold.poissonCohomologyZeroEquiv c₂ :
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) =
        EuclideanSpace.so3QuadraticCasimir ∧
      LinearIndependent ℝ ![c₁, c₂] := by
  have hmem : EuclideanSpace.so3QuadraticCasimir ∈
      so3LiePoissonManifold.isPoissonBracket.poissonCenter := by
    rw [so3LiePoissonManifold_def, PoissonManifold.poissonCenter_ofPoissonBracket]
    exact EuclideanSpace.so3QuadraticCasimir_mem_poissonCenter
  let e := so3LiePoissonManifold.poissonCohomologyZeroEquiv
  refine ⟨e.symm 1, e.symm ⟨EuclideanSpace.so3QuadraticCasimir, hmem⟩,
    by rw [e.apply_symm_apply]; rfl, by rw [e.apply_symm_apply], ?_⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hab' : a • (1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯) +
      b • EuclideanSpace.so3QuadraticCasimir = 0 := by
    have h0 := congrArg (fun z ↦ (e z :
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)) hab
    simpa only [map_add, map_smul, map_zero, e.apply_symm_apply, Subalgebra.coe_add,
      SetLike.val_smul, ZeroMemClass.coe_zero, OneMemClass.coe_one] using h0
  have hb0 : b = 0 := by
    by_contra hb
    refine EuclideanSpace.so3QuadraticCasimir_notMem_range_algebraMap ⟨-b⁻¹ * a, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    have hsolve : b • EuclideanSpace.so3QuadraticCasimir =
        -(a • (1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯)) :=
      eq_neg_of_add_eq_zero_right hab'
    have hinv := congrArg (b⁻¹ • ·) hsolve
    simpa [smul_smul, inv_mul_cancel₀ hb, neg_mul] using hinv.symm
  subst hb0
  have ha0 : a = 0 := by
    have heval := congrArg (· (0 : EuclideanSpace ℝ (Fin 3))) hab'
    simpa using heval
  exact ⟨ha0, rfl⟩

end EuclideanWitnesses

end Manifold
