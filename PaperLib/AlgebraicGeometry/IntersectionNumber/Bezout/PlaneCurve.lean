module

public import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.Hypersurface
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic

import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Projective Plane Cohomology, Plane Curves, and Scheme-Theoretic Bézout's Theorem

Over a commutative ring `R`, we transport twisting-sheaf cohomology between `Proj R[X₀, …, Xₙ]`
and `Proj (Sym_R (R^{n+1}))` via `SymmetricAlgebra.equivMvPolynomial`, and construct the canonical
closed immersion `projectivePlaneCurve.ι hF : C_F ↪ ℙ²_R` together with its effective Cartier ideal
sheaf. Over a field `k`, we compute the cohomology vanishing and Euler characteristics of
`𝒪_{ℙ²_k}(m)`, deduce the twist Euler characteristic, arithmetic genus formula
`2 χ(C_F, 𝒪_{C_F}) = 2 - (d - 1)(d - 2)`, and hyperplane degree `([𝒪_{ℙ²_k}(m)] · ι_F)_k = m * d`
on any plane curve `C_F` (`F ≠ 0`), and prove scheme-theoretic Bézout's theorem: proper
intersections `C_F ∩ C_G` have `k`-length `d * e` (and are nonempty when `1 ≤ d` and `1 ≤ e`),
accompanied by transverse-line, tangent-conic fat-point, and degree-zero unit witnesses.

## Main declarations

* `TauCeti.AlgebraicGeometry.cohomologyTwistingSheafEquivSym`,
  `TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_twistingSheaf_projPlane`,
  `TauCeti.AlgebraicGeometry.subsingleton_cohomology_one_twistingSheaf_projPlane`,
  `TauCeti.AlgebraicGeometry.subsingleton_cohomology_two_twistingSheaf_projPlane`,
  `TauCeti.AlgebraicGeometry.subsingleton_cohomology_twistingSheaf_projPlane_of_three_le`,
  `TauCeti.AlgebraicGeometry.eulerCharBelow_twistingSheaf_projPlane_three`,
  `TauCeti.AlgebraicGeometry.eulerCharBelow_twistingSheaf_projPlane_two`.
* `TauCeti.AlgebraicGeometry.projectivePlaneCurve.ideal_eq_hypersurfaceIdeal`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.ι`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.isEffectiveCartier_ker`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.isProper_over`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.relativeDimensionLE_one`.
* `projectivePlaneCurve.finiteDimensional_cohomology_pullback_twistingSheaf`,
  `projectivePlaneCurve.finiteDimensional_cohomology_trivial`,
  `projectivePlaneCurve.subsingleton_cohomology_two_pullback_twistingSheaf`,
  `projectivePlaneCurve.eulerCharBelow_pullback_twistingSheaf`,
  `projectivePlaneCurve.eulerCharBelow_pullback_twistingSheaf_eq_degree`,
  `projectivePlaneCurve.two_mul_eulerCharBelow_trivial`,
  `projectivePlaneCurve.eulerCharBelow_trivial_degree_one`,
  `projectivePlaneCurve.eulerCharBelow_trivial_degree_two`,
  `projectivePlaneCurve.eulerCharBelow_trivial_degree_three`.
* `TauCeti.AlgebraicGeometry.projectivePlaneCurve.intersectionNumber_twistingSheaf`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.intersectionNumber_twistingSheaf_of_isIntegral`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.isEffectiveCartier_comap_of_irreducible`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.bezout_finrank`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.bezout_nonempty`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.bezout_finrank_of_irreducible`.
* `TauCeti.AlgebraicGeometry.projectivePlaneCurve.tangentConicPoly`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.coordLines_bezout_witness`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.coordLines_bezout_rat`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.lineTangentConic_bezout_witness`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.lineTangentConic_bezout_rat`,
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.lineUnit_empty_intersection_rat`.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry MvPolynomial HomogeneousLocalization TauCeti.AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra
universe u

namespace TauCeti.AlgebraicGeometry
noncomputable section

private theorem X_mem_one (R : Type u) [CommRing R] {n : ℕ} (i : Fin (n + 1)) :
    (X i : MvPolynomial (Fin (n + 1)) R) ∈ homogeneousSubmodule (Fin (n + 1)) R 1 :=
  (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X R i)

section ProjectiveSpaceCohomology
section CommRing
variable (R : Type u) [CommRing R] (n : ℕ)

private def symToMvGradedHom :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R) →+*ᵍ
      homogeneousSubmodule (Fin (n + 1)) R :=
  ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).toRingHom, fun {d p} hp ↦
    (mem_homogeneousSubmodule d _).mpr <|
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _
        (Pi.basisFun R (Fin (n + 1))) d p).mpr hp⟩

private def mvToSymGradedHom :
    homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R) :=
  ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).symm.toRingHom,
    fun {d q} hq ↦ (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _
      (Pi.basisFun R (Fin (n + 1))) d _).mp <| by
      change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))
        ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (n + 1)))).symm q)).IsHomogeneous d
      rw [AlgEquiv.apply_symm_apply]; exact (mem_homogeneousSubmodule d q).mp hq⟩

/-- `R`-linear equivalence transporting twisting-sheaf cohomology from `Proj R[X₀, …, Xₙ]` to
`Proj (Sym_R (R^{n+1}))` via `SymmetricAlgebra.equivMvPolynomial`. -/
def cohomologyTwistingSheafEquivSym (m : ℤ) (q : ℕ) :
    Cohomology (Proj.twistingSheaf (homogeneousSubmodule (Fin (n + 1)) R) m) q ≃ₗ[R]
      Cohomology (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) m) q := by
  let b := Pi.basisFun R (Fin (n + 1))
  have hfg : Function.RightInverse (mvToSymGradedHom R n) (symToMvGradedHom R n) :=
    (SymmetricAlgebra.equivMvPolynomial b).apply_symm_apply
  have hgf : Function.LeftInverse (mvToSymGradedHom R n) (symToMvGradedHom R n) :=
    (SymmetricAlgebra.equivMvPolynomial b).symm_apply_apply
  have hf := HomogeneousIdeal.irrelevant_le_map_of_surjective (symToMvGradedHom R n) hfg.surjective
  have : IsIso (Proj.map (symToMvGradedHom R n) hf) :=
    (Proj.mapIso_hom (symToMvGradedHom R n) (mvToSymGradedHom R n) hfg hgf).symm ▸ inferInstance
  have : IsClosedImmersion (Proj.map (symToMvGradedHom R n) hf) := inferInstance
  have : (Proj.map (symToMvGradedHom R n) hf).IsOver (Spec (.of R)) :=
    ⟨by
      change Proj.map (symToMvGradedHom R n) hf ≫ TauCeti.SymmetricAlgebra.projToSpec R _ =
        Proj.toSpecCoeff _
      rw [← Proj.toSpecCoeff_homogeneousSubmodule]
      exact Proj.map_toSpecCoeff
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))
        (symToMvGradedHom R n) hf fun r ↦ Subtype.ext <| by
          rw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
            SetLike.GradeZero.coe_algebraMap]
          exact (SymmetricAlgebra.equivMvPolynomial b).commutes r⟩
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (Proj.map (symToMvGradedHom R n) hf)).unit.app
      (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) m)) :=
    Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator _ _ fun U ↦ by
      rw [(Proj.map (symToMvGradedHom R n) hf).ker_eq_bot_of_isIso]; exact bot_le
  have : IsIso (Proj.pullbackTwistingSheafMap (symToMvGradedHom R n) hf m) := inferInstance
  have : IsIso (Proj.twistingSheafMap (symToMvGradedHom R n) hf m) := by
    rw [← Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap]; exact IsIso.comp_isIso
  exact ((Proj.map (symToMvGradedHom R n) hf).cohomologyPushforwardBaseLinearEquiv
      R _ q).symm.trans (Scheme.Modules.cohomologyBaseLinearEquivOfIso R
        (asIso (Proj.twistingSheafMap (symToMvGradedHom R n) hf m)).symm q)

/-- Equality of `R`-module `finrank`s for the `q`-th cohomology of `𝒪(m)` on coordinate and
symmetric-algebra projective `n`-space over any commutative ring `R`. -/
theorem cohomologyTwistingSheafEquivSym_def (m : ℤ) (q : ℕ) :
    Module.finrank R (Cohomology (Proj.twistingSheaf (homogeneousSubmodule (Fin (n + 1)) R) m) q) =
      Module.finrank R (Cohomology (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) m) q) :=
  (cohomologyTwistingSheafEquivSym R n m q).finrank_eq
end CommRing

section PlaneField
variable (k : Type u) [Field k]

/-- On `ℙ²_k`, all cohomology groups `H^q(ℙ²_k, 𝒪(m))` are finite-dimensional over `k`. -/
instance finiteDimensional_cohomology_twistingSheaf_projPlane (m : ℤ) (q : ℕ) :
    FiniteDimensional k (Cohomology (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m) q) :=
  let _ := (Pi.basisFun k (Fin 3)).finite_cohomology_twistingSheaf m q
  Module.Finite.equiv (cohomologyTwistingSheafEquivSym k 2 m q).symm

/-- Intermediate cohomology vanishing on `ℙ²_k`: `H¹(ℙ²_k, 𝒪(m)) = 0` for every `m : ℤ`. -/
theorem subsingleton_cohomology_one_twistingSheaf_projPlane (m : ℤ) :
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m) 1) :=
  let _ := (Pi.basisFun k (Fin 3)).subsingleton_cohomology_twistingSheaf_of_lt_card m one_pos
    (by simp)
  (cohomologyTwistingSheafEquivSym k 2 m 1).toEquiv.subsingleton

/-- Top cohomology vanishing on `ℙ²_k` for `m ≥ -2`: `H²(ℙ²_k, 𝒪(m)) = 0`. -/
theorem subsingleton_cohomology_two_twistingSheaf_projPlane {m : ℤ} (hm : -2 ≤ m) :
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m) 2) :=
  let _ := (Pi.basisFun k (Fin 3)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (m := m) (by simp; omega) two_pos
  (cohomologyTwistingSheafEquivSym k 2 m 2).toEquiv.subsingleton

/-- Dimensional cohomology vanishing on `ℙ²_k` in degrees `q ≥ 3` for `𝒪(m)`. -/
theorem subsingleton_cohomology_twistingSheaf_projPlane_of_three_le (m : ℤ) {q : ℕ} (hq : 3 ≤ q) :
    Subsingleton (Cohomology (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m) q) :=
  let _ := (Pi.basisFun k (Fin 3)).subsingleton_cohomology_proj_of_card_le
    (Proj.twistingSheaf _ m) q (by simpa using hq)
  (cohomologyTwistingSheafEquivSym k 2 m q).toEquiv.subsingleton

/-- **Full three-term Euler characteristic of `𝒪_{ℙ²_k}(m)`** on `ℙ²_k` for all `m : ℤ`:
`χ_{k,<3}(ℙ²_k, 𝒪(m)) = (m + 1)(m + 2) / 2`. -/
theorem eulerCharBelow_twistingSheaf_projPlane_three (m : ℤ) :
    Scheme.Modules.eulerCharBelow k (Proj (homogeneousSubmodule (Fin 3) k))
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m) 3 = (m + 1) * (m + 2) / 2 := by
  have hsym : Scheme.Modules.eulerCharBelow k
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)))
      (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k)) m) 3 =
      (m + 1) * (m + 2) / 2 := by
    have h := (Pi.basisFun k (Fin 3)).factorial_mul_eulerCharBelow_twistingSheaf m (n := 1)
      (by simp)
    rw [show ((1 + 1 : ℕ).factorial : ℤ) = 2 by decide,
      show ∏ j ∈ Finset.range (1 + 1), (m + (j : ℤ) + 1) = (m + 1) * (m + 2) by
        simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
        push_cast; ring] at h
    exact (Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)).symm.trans (congrArg (· / 2) h)
  rw [← hsym]
  simp only [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero,
    cohomologyTwistingSheafEquivSym_def k 2 m 0, cohomologyTwistingSheafEquivSym_def k 2 m 1,
    cohomologyTwistingSheafEquivSym_def k 2 m 2]

/-- **Degree-two truncated Euler characteristic of `𝒪_{ℙ²_k}(m)`** for `m ≥ -2`:
`χ_k(ℙ²_k, 𝒪(m)) = (m + 1)(m + 2) / 2`. -/
theorem eulerCharBelow_twistingSheaf_projPlane_two {m : ℤ} (hm : -2 ≤ m) :
    Scheme.Modules.eulerCharBelow k (Proj (homogeneousSubmodule (Fin 3) k))
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m) 2 = (m + 1) * (m + 2) / 2 := by
  have := subsingleton_cohomology_two_twistingSheaf_projPlane k hm
  have h3 := eulerCharBelow_twistingSheaf_projPlane_three k m
  rwa [Scheme.Modules.eulerCharBelow_succ,
    Module.finrank_zero_of_subsingleton (R := k) (M := Cohomology _ 2), Nat.cast_zero, mul_zero,
    add_zero] at h3
end PlaneField
end ProjectiveSpaceCohomology

namespace projectivePlaneCurve
section CommRing
variable {R : Type u} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 3) R}

/-- `projectivePlaneCurve.ideal hF` equals `projectiveHypersurface.ideal hF`. -/
theorem ideal_eq_hypersurfaceIdeal (hF : F.IsHomogeneous d) :
    ideal hF = projectiveHypersurface.ideal hF := HomogeneousIdeal.ext (toIdeal_ideal hF)

/-- Canonical closed immersion `ι_F : C_F ↪ ℙ²_R` of a projective plane curve. -/
@[expose] def ι (hF : F.IsHomogeneous d) :
    projectivePlaneCurve hF ⟶ Proj (homogeneousSubmodule (Fin 3) R) :=
  projectiveHypersurface.quotientι (ideal hF)

/-- Definitional unfolding of `projectivePlaneCurve.ι hF` as `projectiveHypersurface.quotientι`. -/
theorem ι_def (hF : F.IsHomogeneous d) : ι hF = projectiveHypersurface.quotientι (ideal hF) := (rfl)

/-- Preimage of `Proj.basicOpen _ p` under `projectivePlaneCurve.ι hF`. -/
@[simp, grind =]
theorem ι_preimage_basicOpen (hF : F.IsHomogeneous d) (p : MvPolynomial (Fin 3) R) :
    ι hF ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin 3) R) p =
      Proj.basicOpen (ideal hF).quotientGrading (Ideal.Quotient.mk (ideal hF).toIdeal p) := (rfl)

/-- `projectivePlaneCurve.ι hF` is a closed immersion. -/
instance isClosedImmersion_ι (hF : F.IsHomogeneous d) : IsClosedImmersion (ι hF) :=
  projectiveHypersurface.isClosedImmersion_quotientι (ideal hF)

/-- `projectivePlaneCurve.ι hF` is a morphism of `Spec R`-schemes. -/
instance isOver_ι (hF : F.IsHomogeneous d) : (ι hF).IsOver (Spec (.of R)) :=
  projectiveHypersurface.isOver_quotientι (ideal hF)

/-- The kernel ideal sheaf of `projectivePlaneCurve.ι hF` coincides with that of
`projectiveHypersurface.ι hF`. -/
@[simp, grind =] theorem ker_ι (hF : F.IsHomogeneous d) :
    (ι hF).ker = (projectiveHypersurface.ι hF).ker := by
  rw [ι_def, projectiveHypersurface.ι_def, ← projectiveHypersurface.quotientι_def]
  exact congrArg (fun I ↦ (projectiveHypersurface.quotientι I).ker) (ideal_eq_hypersurfaceIdeal hF)

/-- `(projectivePlaneCurve.ι hF).ker` is effective Cartier when all `dehomogenize i F` are
regular. -/
theorem isEffectiveCartier_ker (hF : F.IsHomogeneous d)
    (hreg : ∀ i : Fin 3, IsSMulRegular (MvPolynomial (Fin 2) R) (TauCeti.dehomogenize i F)) :
    (ι hF).ker.IsEffectiveCartier :=
  (ker_ι hF).symm ▸ projectiveHypersurface.isEffectiveCartier_ker hF hreg

private def twistingSheafNegIsoKer (hF : F.IsHomogeneous d)
    (hreg : ∀ i : Fin 3, IsSMulRegular (MvPolynomial (Fin 2) R) (TauCeti.dehomogenize i F)) :
    Proj.twistingSheaf (homogeneousSubmodule (Fin 3) R) (-(d : ℤ)) ≅ (ι hF).ker.sheaf :=
  projectiveHypersurface.twistingSheafNegIsoKer hF hreg ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.sheaf (ker_ι hF).symm)

private theorem lineBundleClass_inv_ker_eq_twistingSheaf (hF : F.IsHomogeneous d)
    (hreg : ∀ i : Fin 3, IsSMulRegular (MvPolynomial (Fin 2) R) (TauCeti.dehomogenize i F)) :
    (LineBundleClass.mk (isEffectiveCartier_ker hF hreg).toInvertibleSheaf)⁻¹ = LineBundleClass.mk
      ⟨Proj.twistingSheaf (homogeneousSubmodule (Fin 3) R) (d : ℤ), inferInstance⟩ := by
  have h1 : LineBundleClass.mk (isEffectiveCartier_ker hF hreg).toInvertibleSheaf =
      LineBundleClass.mk
        (projectiveHypersurface.isEffectiveCartier_ker hF hreg).toInvertibleSheaf := by
    rw [LineBundleClass.mk_eq_mk_iff,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]
    exact ⟨eqToIso (congrArg Scheme.IdealSheafData.sheaf (ker_ι hF))⟩
  rw [h1, projectiveHypersurface.lineBundleClass_inv_ker_eq_twistingSheaf hF hreg]

/-- Every projective plane curve `projectivePlaneCurve hF` is proper over `Spec R`. -/
theorem isProper_over (hF : F.IsHomogeneous d) :
    IsProper (projectivePlaneCurve hF ↘ Spec (.of R)) := inferInstance
end CommRing

section PlaneCurve
variable (k : Type u) [Field k] {d : ℕ} {F : MvPolynomial (Fin 3) k}

variable {k} in
/-- For nonzero homogeneous `F ∈ k[X₀, X₁, X₂]`, `projectivePlaneCurve hF` has relative dimension
at most `1` over `Spec k`. -/
theorem relativeDimensionLE_one (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    RelativeDimensionLE 1 (projectivePlaneCurve hF ↘ Spec (.of k)) := by
  refine (relativeDimensionLE_iff_of_field _).mpr ?_
  have h1 := Proj.topologicalKrullDim_add_one_le_ringKrullDim (ideal hF).quotientGrading
  have h2 : ringKrullDim (MvPolynomial (Fin 3) k ⧸ (ideal hF).toIdeal) + 1 ≤ 3 := by
    rw [toIdeal_ideal]
    simpa [ringKrullDim_eq_zero_of_field] using
      ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hF0)
  cases hdim : topologicalKrullDim (projectivePlaneCurve hF) with
  | bot => simp
  | coe m =>
    rw [hdim] at h1; cases m with
    | top =>
      exact absurd (le_trans (show (⊤ : WithBot ℕ∞) ≤ _ by
        calc (⊤ : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 + 1 := rfl
          _ ≤ _ := by gcongr) h2) (by decide)
    | coe r =>
      have hr : ((r + 2 : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) :=
        le_trans (by calc ((r + 2 : ℕ) : WithBot ℕ∞) = ((r : ℕ∞) : WithBot ℕ∞) + 1 + 1 := rfl
          _ ≤ _ := by gcongr) h2
      have hr' : r + 2 ≤ 3 := by exact_mod_cast hr
      exact_mod_cast (show r ≤ 1 by omega)

private abbrev projPlaneTwistingBundle (m : ℤ) :
    FiniteLocallyFreeSheaf (Proj (homogeneousSubmodule (Fin 3) k)) :=
  (InvertibleSheaf.toFiniteLocallyFree _).obj
    ⟨Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m, inferInstance⟩

private abbrev twistIdealSeq (hF : F.IsHomogeneous d) (m : ℤ) :
    ShortComplex (Proj (homogeneousSubmodule (Fin 3) k)).Modules :=
  (ShortComplex.mk _ _ (ι hF).ker.sheafι_toPushforwardSubscheme).map
    (tensorLeft (projPlaneTwistingBundle k m).obj)

private theorem shortExact_twistIdealSeq (hF : F.IsHomogeneous d) (m : ℤ) :
    (twistIdealSeq k hF m).ShortExact :=
  (ι hF).ker.shortExact_tensor_toPushforwardSubscheme (projPlaneTwistingBundle k m).obj

private def twistIdealIso1 (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (m : ℤ) :
    (twistIdealSeq k hF m).X₁ ≅ Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) (m - d) :=
  let Lm : InvertibleSheaf (Proj (homogeneousSubmodule (Fin 3) k)) :=
    ⟨Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m, inferInstance⟩
  let Lnd : InvertibleSheaf (Proj (homogeneousSubmodule (Fin 3) k)) :=
    ⟨Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) (-(d : ℤ)), inferInstance⟩
  whiskerLeftIso Lm.obj (twistingSheafNegIsoKer hF
      (projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hF hF0)).symm ≪≫
    (InvertibleSheaf.tensorProductObjIso Lm Lnd).symm ≪≫
    eqToIso (InvertibleSheaf.tensorProduct_obj Lm Lnd) ≪≫
    Proj.twistingSheaf.tensorProductIso (fun i : Fin 3 ↦ X i) (X_mem_one k)
      (iSup_basicOpen_X_eq_top k 2) m (-(d : ℤ)) ≪≫ eqToIso (by rw [sub_eq_add_neg])

private def twistIdealIso2 (hF : F.IsHomogeneous d) (m : ℤ) :
    (twistIdealSeq k hF m).X₂ ≅ Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m :=
  eqToIso (congrArg ((projPlaneTwistingBundle k m).obj ⊗ ·)
    (TauCeti.SheafOfModules.tensorUnit_eq (Proj (homogeneousSubmodule (Fin 3) k)).sheaf).symm) ≪≫
    ρ_ _

private def twistIdealIso3 (hF : F.IsHomogeneous d) (m : ℤ) :
    (twistIdealSeq k hF m).X₃ ≅ (Scheme.Modules.pushforward (ι hF)).obj
      ((Scheme.Modules.pullback (ι hF)).obj
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m)) := by
  let E := projPlaneTwistingBundle k m; let ιF := ι hF
  have : IsIso ιF.toImage := inferInstance
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction ιF.toImage).unit.app
      (𝟙_ ιF.ker.subscheme.Modules)) :=
    Scheme.Modules.isIso_unit_app_of_ker_ideal_le_annihilator _ _ fun U ↦ by
      rw [ιF.toImage.ker_eq_bot_of_isIso]; exact bot_le
  let uIso : @Iso ιF.ker.subscheme.Modules _
      (SheafOfModules.unit ιF.ker.subscheme.ringCatSheaf)
      ((Scheme.Modules.pushforward ιF.toImage).obj (𝟙_ (projectivePlaneCurve hF).Modules)) :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction ιF.toImage).unit.app
      (𝟙_ ιF.ker.subscheme.Modules)) ≪≫
      (Scheme.Modules.pushforward ιF.toImage).mapIso (Scheme.Modules.pullbackObjUnitIso ιF.toImage)
  exact whiskerLeftIso _ ((Scheme.Modules.pushforward ιF.ker.subschemeι).mapIso uIso ≪≫
      (Scheme.Modules.pushforwardComp ιF.toImage ιF.ker.subschemeι).app _ ≪≫
      (Scheme.Modules.pushforwardCongr ιF.toImage_imageι).app _) ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso ιF E ≪≫
    (Scheme.Modules.pushforward ιF).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj ιF E))

/-- Every `H^q(C_F, ι_F^* 𝒪(m))` (`F ≠ 0` of degree `d`) is finite-dimensional over `k`. -/
theorem finiteDimensional_cohomology_pullback_twistingSheaf (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (m : ℤ) (q : ℕ) : FiniteDimensional k
      (Cohomology ((Scheme.Modules.pullback (ι hF)).obj
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m)) q) := by
  have hS := shortExact_twistIdealSeq k hF m
  have : FiniteDimensional k (Cohomology (twistIdealSeq k hF m).X₂ q) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k (twistIdealIso2 k hF m) q).mpr
      inferInstance
  have : FiniteDimensional k (Cohomology (twistIdealSeq k hF m).X₁ (q + 1)) :=
    (Scheme.Modules.finiteDimensional_cohomology_congr k (twistIdealIso1 k hF hF0 m) (q + 1)).mpr
      inferInstance
  have hex : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k _ (twistIdealSeq k hF m).g q)
      (cohomologyδBaseLinear k _ hS q (q + 1) rfl).rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, ← LinearMap.exact_iff]
    exact exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k _ hS q
  exact ((ι hF).moduleFinite_cohomology_pushforward_iff k _ q).mp
    ((Scheme.Modules.finiteDimensional_cohomology_congr k (twistIdealIso3 k hF m) q).mp
      (Module.Finite.of_exact hex (LinearMap.surjective_rangeRestrict _)))

private def pullbackTwistingZeroIsoTrivial (hF : F.IsHomogeneous d) :
    (Scheme.Modules.pullback (ι hF)).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) 0) ≅
      (InvertibleSheaf.trivial (projectivePlaneCurve hF)).obj :=
  let P := Proj (homogeneousSubmodule (Fin 3) k)
  let uIso : @Iso P.Modules _ (𝟙_ P.Modules)
      (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) 0) := Proj.unitIsoTwistingSheafZero _
  (Scheme.Modules.pullback (ι hF)).mapIso uIso.symm ≪≫ Scheme.Modules.pullbackObjUnitIso (ι hF) ≪≫
    (InvertibleSheaf.trivialObjIsoUnit (projectivePlaneCurve hF)).symm

/-- For nonzero homogeneous `F`, all `H^q(C_F, 𝒪_{C_F})` are finite-dimensional over `k`. -/
theorem finiteDimensional_cohomology_trivial (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (q : ℕ) :
    FiniteDimensional k (Cohomology (InvertibleSheaf.trivial (projectivePlaneCurve hF)).obj q) :=
  (Scheme.Modules.finiteDimensional_cohomology_congr k (pullbackTwistingZeroIsoTrivial k hF) q).mp
    (finiteDimensional_cohomology_pullback_twistingSheaf k hF hF0 0 q)

/-- For `m ≥ -2` and `F ≠ 0`, `H²(C_F, ι_F^* 𝒪(m)) = 0`. -/
theorem subsingleton_cohomology_two_pullback_twistingSheaf (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {m : ℤ} (hm : -2 ≤ m) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (ι hF)).obj
      (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m)) 2) := by
  have hS := shortExact_twistIdealSeq k hF m
  have := subsingleton_cohomology_two_twistingSheaf_projPlane k hm
  have : Subsingleton (Cohomology (twistIdealSeq k hF m).X₂ 2) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (twistIdealIso2 k hF m) 2).toEquiv.subsingleton
  have := subsingleton_cohomology_twistingSheaf_projPlane_of_three_le k (m - d) (q := 3) le_rfl
  have : Subsingleton (Cohomology (twistIdealSeq k hF m).X₁ 3) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (twistIdealIso1 k hF hF0 m) 3).toEquiv.subsingleton
  have : Subsingleton (Cohomology (twistIdealSeq k hF m).X₃ 2) :=
    subsingleton_of_forall_eq 0 fun x ↦ by
      obtain ⟨y, rfl⟩ := (exact_cohomologyMapBaseLinear_cohomologyδBaseLinear k _ hS 2 x).mp
        (Subsingleton.elim _ _)
      rw [Subsingleton.elim y 0, map_zero]
  have : Subsingleton (Cohomology ((Scheme.Modules.pushforward (ι hF)).obj
      ((Scheme.Modules.pullback (ι hF)).obj
        (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m))) 2) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (twistIdealIso3 k hF m).symm 2).toEquiv.subsingleton
  exact ((ι hF).cohomologyPushforwardBaseLinearEquiv k _ 2).symm.toEquiv.subsingleton

/-- **Twist Euler characteristic**: for `F ≠ 0` of degree `d` and `m ≥ -2`,
`χ_k(C_F, ι_F^* 𝒪(m)) = (m + 1)(m + 2) / 2 - (m - d + 1)(m - d + 2) / 2`. -/
theorem eulerCharBelow_pullback_twistingSheaf (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {m : ℤ} (hm : -2 ≤ m) :
    Scheme.Modules.eulerCharBelow k (projectivePlaneCurve hF)
        ((Scheme.Modules.pullback (ι hF)).obj
          (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m)) 2 =
      (m + 1) * (m + 2) / 2 - (m - d + 1) * (m - d + 2) / 2 := by
  have := subsingleton_cohomology_twistingSheaf_projPlane_of_three_le k (m - d) (q := 3) le_rfl
  have hadd := Scheme.Modules.eulerCharBelow_eq_add k (shortExact_twistIdealSeq k hF m) 3
    (fun i _ _ ↦ (Scheme.Modules.finiteDimensional_cohomology_congr k
      (twistIdealIso1 k hF hF0 m) i).mpr inferInstance)
    (fun i _ ↦ (Scheme.Modules.finiteDimensional_cohomology_congr k
      (twistIdealIso2 k hF m) i).mpr inferInstance)
    ((Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      (twistIdealIso1 k hF hF0 m) 3).toEquiv.subsingleton)
  have := subsingleton_cohomology_two_pullback_twistingSheaf k hF hF0 hm
  rw [Scheme.Modules.eulerCharBelow_congr k (twistIdealIso2 k hF m) 3,
    Scheme.Modules.eulerCharBelow_congr k (twistIdealIso1 k hF hF0 m) 3,
    Scheme.Modules.eulerCharBelow_congr k (twistIdealIso3 k hF m) 3,
    (ι hF).eulerCharBelow_pushforward k _ 3, eulerCharBelow_twistingSheaf_projPlane_three k m,
    eulerCharBelow_twistingSheaf_projPlane_three k (m - d), Scheme.Modules.eulerCharBelow_succ,
    Module.finrank_zero_of_subsingleton (R := k) (M := Cohomology _ 2), Nat.cast_zero, mul_zero,
    add_zero] at hadd
  linarith

private theorem two_mul_ediv_consec (z : ℤ) : 2 * ((z + 1) * (z + 2) / 2) = (z + 1) * (z + 2) := by
  obtain ⟨r, hr⟩ : 2 ∣ (z + 1) * (z + 2) := by
    rcases Int.even_or_odd z with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨(2 * r + 1) * (r + 1), by rw [hr]; ring⟩
    · exact ⟨(r + 1) * (2 * r + 3), by rw [hr]; ring⟩
  rw [hr, Int.mul_ediv_cancel_left _ (by norm_num)]

private theorem two_mul_ediv_pred_sub_two (d : ℕ) :
    2 * (((d : ℤ) - 1) * ((d : ℤ) - 2) / 2) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
  simpa only [show ((d : ℤ) - 3 + 1) * ((d : ℤ) - 3 + 2) = ((d : ℤ) - 1) * ((d : ℤ) - 2) by ring]
    using two_mul_ediv_consec ((d : ℤ) - 3)

/-- Expanded Riemann–Roch form of the twist Euler characteristic for `m ≥ -2`:
`χ_k(C_F, ι_F^* 𝒪(m)) = m d + 1 - (d - 1)(d - 2) / 2`. -/
theorem eulerCharBelow_pullback_twistingSheaf_eq_degree (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {m : ℤ} (hm : -2 ≤ m) :
    Scheme.Modules.eulerCharBelow k (projectivePlaneCurve hF)
        ((Scheme.Modules.pullback (ι hF)).obj
          (Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m)) 2 =
      m * d + 1 - ((d : ℤ) - 1) * ((d : ℤ) - 2) / 2 := by
  rw [eulerCharBelow_pullback_twistingSheaf k hF hF0 hm]
  linarith [two_mul_ediv_consec m, two_mul_ediv_consec (m - d), two_mul_ediv_pred_sub_two d]

/-- **Arithmetic genus formula**: `2 χ_k(C_F, 𝒪_{C_F}) = 2 - (d - 1)(d - 2)` for `F ≠ 0`. -/
theorem two_mul_eulerCharBelow_trivial (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    2 * Scheme.Modules.eulerCharBelow k (projectivePlaneCurve hF)
        (InvertibleSheaf.trivial (projectivePlaneCurve hF)).obj 2 =
      2 - ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
  rw [← Scheme.Modules.eulerCharBelow_congr k (pullbackTwistingZeroIsoTrivial k hF) 2,
    eulerCharBelow_pullback_twistingSheaf_eq_degree k hF hF0 (by omega)]
  linarith [two_mul_ediv_pred_sub_two d]

/-- Any plane line (`d = 1`, `F ≠ 0`) has `χ_k(C_F, 𝒪_{C_F}) = 1` (arithmetic genus `0`). -/
theorem eulerCharBelow_trivial_degree_one (hF : F.IsHomogeneous 1) (hF0 : F ≠ 0) :
    Scheme.Modules.eulerCharBelow k (projectivePlaneCurve hF)
        (InvertibleSheaf.trivial (projectivePlaneCurve hF)).obj 2 = 1 := by
  have h := two_mul_eulerCharBelow_trivial k hF hF0; omega

/-- Any plane conic (`d = 2`, `F ≠ 0`) has `χ_k(C_F, 𝒪_{C_F}) = 1` (arithmetic genus `0`). -/
theorem eulerCharBelow_trivial_degree_two (hF : F.IsHomogeneous 2) (hF0 : F ≠ 0) :
    Scheme.Modules.eulerCharBelow k (projectivePlaneCurve hF)
        (InvertibleSheaf.trivial (projectivePlaneCurve hF)).obj 2 = 1 := by
  have h := two_mul_eulerCharBelow_trivial k hF hF0; omega

/-- Any plane cubic (`d = 3`, `F ≠ 0`) has `χ_k(C_F, 𝒪_{C_F}) = 0` (arithmetic genus `1`). -/
theorem eulerCharBelow_trivial_degree_three (hF : F.IsHomogeneous 3) (hF0 : F ≠ 0) :
    Scheme.Modules.eulerCharBelow k (projectivePlaneCurve hF)
        (InvertibleSheaf.trivial (projectivePlaneCurve hF)).obj 2 = 0 := by
  have h := two_mul_eulerCharBelow_trivial k hF hF0; omega

/-- **Hyperplane intersection degree**: `([𝒪_{ℙ²_k}(m)] · ι_F)_k = m * d` for `m ≥ -2`. -/
theorem intersectionNumber_twistingSheaf (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {m : ℤ} (hm : -2 ≤ m) :
    LineBundleClass.intersectionNumber k (ι hF)
        (LineBundleClass.mk ⟨Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m, inferInstance⟩)
      = m * d := by
  rw [LineBundleClass.intersectionNumber_mk, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.pullback_obj_obj, eulerCharBelow_pullback_twistingSheaf_eq_degree k hF hF0 hm]
  linarith [two_mul_eulerCharBelow_trivial k hF hF0, two_mul_ediv_pred_sub_two d]

/-- When `projectivePlaneCurve hF` is integral (`F ≠ 0`), `([𝒪_{ℙ²_k}(m)] · ι_F)_k = m * d` holds
for all `m : ℤ`. -/
theorem intersectionNumber_twistingSheaf_of_isIntegral (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    [IsIntegral (projectivePlaneCurve hF)] (m : ℤ) :
    LineBundleClass.intersectionNumber k (ι hF)
        (LineBundleClass.mk ⟨Proj.twistingSheaf (homogeneousSubmodule (Fin 3) k) m, inferInstance⟩)
      = m * d := by
  have := relativeDimensionLE_one hF hF0
  have := finiteDimensional_cohomology_trivial k hF hF0 0
  have := finiteDimensional_cohomology_trivial k hF hF0 1
  rw [projectiveHypersurface.lineBundleClass_twistingSheaf_eq_zpow_proj k 2 m,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_twistingSheaf k hF hF0 (m := 1) (by omega), one_mul]

private theorem dvd_of_dehomogenize_dvd {e : ℕ} {G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) (hirr : Irreducible F) {i : Fin 3}
    (hi : ¬ F ∣ X i) (hdvd : TauCeti.dehomogenize i F ∣ TauCeti.dehomogenize i G) : F ∣ G := by
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨Q, hQ, hQeq⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq i (le_refl q.totalDegree)
  have h1 : (X i ^ (d + q.totalDegree) * G).IsHomogeneous (d + q.totalDegree + e) :=
    (isHomogeneous_X_pow i (d + q.totalDegree)).mul hG
  have h2 : (X i ^ e * (F * Q)).IsHomogeneous (d + q.totalDegree + e) := by
    convert (isHomogeneous_X_pow i e).mul (hF.mul hQ) using 1; omega
  have heq := TauCeti.dehomogenize_injOn i (d + q.totalDegree + e) h1 h2
    (by simp [TauCeti.dehomogenize_X, hq, hQeq])
  exact (hirr.prime.dvd_or_dvd ⟨X i ^ e * Q, by rw [heq]; ring⟩).resolve_left fun hpow ↦
    hi (hirr.prime.dvd_of_dvd_pow hpow)

variable {k} in
/-- **Proper-intersection criterion**: if `Irreducible F`, `G` is homogeneous, and `¬ (F ∣ G)`,
then `((ι hG).ker.comap (ι hF)).IsEffectiveCartier`. -/
theorem isEffectiveCartier_comap_of_irreducible {e : ℕ} {G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d) (hirr : Irreducible F) (hG : G.IsHomogeneous e) (hndvd : ¬ F ∣ G) :
    ((ι hG).ker.comap (ι hF)).IsEffectiveCartier := by
  have hG0 : G ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero F)
  have : Fact (Irreducible F) := ⟨hirr⟩
  refine (isEffectiveCartier_ker hG
    (projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hG hG0)).comap_of_isIntegral
    (ι hF) fun hgen ↦ ?_
  obtain ⟨i, hi⟩ := exists_not_dvd_X hirr
  let V : (projectivePlaneCurve hF).affineOpens :=
    ⟨Proj.basicOpen (ideal hF).quotientGrading (Ideal.Quotient.mk (ideal hF).toIdeal (X i)),
      Proj.isAffineOpen_basicOpen _ _ ((ideal hF).mk_X_mem_quotientGrading i) one_pos⟩
  have : Nonempty V.1 := nonempty_basicOpen (hG := hF) hi
  have hξC : genericPoint (projectivePlaneCurve hF) ∈ V.1 :=
    ((genericPoint_spec (projectivePlaneCurve hF)).mem_open_set_iff V.1.isOpen).mpr
      (by simpa using ‹Nonempty V.1›)
  have hmem : genericPoint (projectivePlaneCurve hF) ∈ ((ι hG).ker.comap (ι hF)).support := by
    rw [Scheme.IdealSheafData.support_comap, ← SetLike.mem_coe, Closeds.coe_preimage]; exact hgen
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) hξC, Scheme.mem_zeroLocus_iff] at hmem
  have hle : (((ι hG).ker.comap (ι hF)).ideal V) ≤ (V.2.primeIdealOf ⟨_, hξC⟩).asIdeal :=
    fun x hx ↦ by
      by_contra hxnot
      exact hmem x hx ((V.2.mem_basicOpen_iff_notMem_primeIdealOf ⟨_, hξC⟩ x).mpr hxnot)
  rw [V.2.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine, PrimeSpectrum.asIdeal_bot,
    Scheme.IdealSheafData.ideal_comap_of_le _ _
      (projectiveHypersurface.chartAffineOpen k i) V le_rfl,
    ker_ι hG, projectiveHypersurface.ker_ideal_basicOpen hG i, Ideal.map_span,
    show _ '' Set.singleton _ = _ from Set.image_singleton,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_bot] at hle
  have hz := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE
    (projectiveHypersurface.quotientGradedHom (ideal hF))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective)
    (X_mem_one k i)) (projectiveHypersurface.chartEquationAway hG i)
  change ((ι hF).appLE _ V.1 le_rfl)
      (Proj.awayToSection _ (X i) (projectiveHypersurface.chartEquationAway hG i)) =
    Proj.awayToSection (ideal hF).quotientGrading (Ideal.Quotient.mk (ideal hF).toIdeal (X i))
      (Away.map (projectiveHypersurface.quotientGradedHom (ideal hF)) (X i)
        (projectiveHypersurface.chartEquationAway hG i)) at hz
  rw [hle] at hz
  have hmk : Away.map (projectiveHypersurface.quotientGradedHom (ideal hF)) (X i)
      (projectiveHypersurface.chartEquationAway hG i) =
      Away.mk (ideal hF).quotientGrading ((ideal hF).mk_X_mem_quotientGrading i) e
        (Ideal.Quotient.mk (ideal hF).toIdeal G)
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
          ((mem_homogeneousSubmodule (e • 1) G).mpr (by simpa using hG))) := by
    rw [projectiveHypersurface.chartEquationAway_def]
    exact Away.map_mk _ _ ((mem_homogeneousSubmodule 1 (X i)).mpr (isHomogeneous_X k i)) _ _ _
  have hsec := (congrArg (chartSectionsEquiv hF i) hz.symm).trans (map_zero _)
  rw [hmk, chartSectionsEquiv_awayToSection_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hsec
  exact hndvd (dvd_of_dehomogenize_dvd k hF hG hirr hi hsec)

/-- **Scheme-theoretic Bézout's theorem**: proper intersections `C_F ∩ C_G` have `k`-length `d * e`
at any point `s : Spec k`. -/
theorem bezout_finrank {e : ℕ} {G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hG : G.IsHomogeneous e) (hG0 : G ≠ 0)
    (hFG : ((ι hG).ker.comap (ι hF)).IsEffectiveCartier) (s : Spec (.of k)) :
    ((((ι hG).ker.comap (ι hF)).subschemeι ≫
        projectivePlaneCurve hF ↘ Spec (.of k)).finrank s) = d * e := by
  have := relativeDimensionLE_one hF hF0
  have := finiteDimensional_cohomology_trivial k hF hF0 0
  have := finiteDimensional_cohomology_trivial k hF hF0 1
  have hregG := projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hG hG0
  have hdeg := LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf k
    (ι hF) (isEffectiveCartier_ker hG hregG) hFG s
  rw [lineBundleClass_inv_ker_eq_twistingSheaf hG hregG,
    intersectionNumber_twistingSheaf k hF hF0 (m := (e : ℤ)) (by omega)] at hdeg
  exact Nat.cast_injective (R := ℤ) (hdeg.symm.trans (by push_cast; ring))

/-- **Positivity / nonemptiness**: under Bézout's hypotheses, `(ι hF ⁻¹' (ι hG).ker.support)` is
nonempty whenever `1 ≤ d` and `1 ≤ e`. -/
theorem bezout_nonempty {e : ℕ} {G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hG : G.IsHomogeneous e) (hG0 : G ≠ 0)
    (hFG : ((ι hG).ker.comap (ι hF)).IsEffectiveCartier) (hd : 1 ≤ d) (he : 1 ≤ e) :
    (ι hF ⁻¹' (ι hG).ker.support).Nonempty := by
  have := relativeDimensionLE_one hF hF0
  have := finiteDimensional_cohomology_trivial k hF hF0 0
  have := finiteDimensional_cohomology_trivial k hF hF0 1
  have hCartG := isEffectiveCartier_ker hG
    (projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hG hG0)
  rw [← LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff k (ι hF) hCartG hFG,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf k (ι hF) hCartG hFG default,
    bezout_finrank k hF hF0 hG hG0 hFG default]
  exact_mod_cast Nat.mul_pos hd he

/-- **Bézout's theorem for an irreducible curve and a coprime form**: `k`-length `d * e`. -/
theorem bezout_finrank_of_irreducible {e : ℕ} {G : MvPolynomial (Fin 3) k}
    (hF : F.IsHomogeneous d) (hirr : Irreducible F) (hG : G.IsHomogeneous e) (hndvd : ¬ F ∣ G)
    (s : Spec (.of k)) :
    ((((ι hG).ker.comap (ι hF)).subschemeι ≫
        projectivePlaneCurve hF ↘ Spec (.of k)).finrank s) = d * e :=
  bezout_finrank k hF hirr.ne_zero hG (fun h0 ↦ hndvd (h0 ▸ dvd_zero F))
    (isEffectiveCartier_comap_of_irreducible hF hirr hG hndvd) s
end PlaneCurve

section Witnesses
/-- The tangent conic polynomial `X₁² - X₀ X₂ ∈ k[X₀, X₁, X₂]`. -/
def tangentConicPoly (k : Type u) [CommRing k] : MvPolynomial (Fin 3) k := X 1 ^ 2 - X 0 * X 2

/-- Definitional unfolding of `tangentConicPoly k` as `X 1 ^ 2 - X 0 * X 2`. -/
theorem tangentConicPoly_def (k : Type u) [CommRing k] :
    tangentConicPoly k = X 1 ^ 2 - X 0 * X 2 := (rfl)

/-- `tangentConicPoly k` is homogeneous of degree `2`. -/
theorem isHomogeneous_tangentConicPoly (k : Type u) [CommRing k] :
    (tangentConicPoly k).IsHomogeneous 2 :=
  IsHomogeneous.sub (isHomogeneous_X_pow (R := k) 1 2)
    (by simpa using (isHomogeneous_X k (0 : Fin 3)).mul (isHomogeneous_X k (2 : Fin 3)))

/-- Over any field `k`, coordinate lines `X₀` (`d = 1`) and `X₁` (`e = 1`) meet properly in length
`1`. -/
theorem coordLines_bezout_witness (k : Type u) [Field k] (s : Spec (.of k)) :
    let hF := isHomogeneous_X k (0 : Fin 3); let hG := isHomogeneous_X k (1 : Fin 3)
    ((ι hG).ker.comap (ι hF)).IsEffectiveCartier ∧
      ((((ι hG).ker.comap (ι hF)).subschemeι ≫
          projectivePlaneCurve hF ↘ Spec (.of k)).finrank s) = 1 ∧
      (ι hF ⁻¹' (ι hG).ker.support).Nonempty := by
  let hF := isHomogeneous_X k (0 : Fin 3); let hG := isHomogeneous_X k (1 : Fin 3)
  have hirr : Irreducible (X 0 : MvPolynomial (Fin 3) k) := (prime_X (i := 0)).irreducible
  have hFG := isEffectiveCartier_comap_of_irreducible hF hirr hG (by rw [X_dvd_X]; decide)
  exact ⟨hFG, bezout_finrank k hF hirr.ne_zero hG (prime_X (i := 1)).ne_zero hFG s,
    bezout_nonempty k hF hirr.ne_zero hG (prime_X (i := 1)).ne_zero hFG le_rfl le_rfl⟩

/-- Explicit specialization over `ℚ` for the transverse coordinate lines `X₀` and `X₁`. -/
theorem coordLines_bezout_rat (s : Spec (.of ℚ)) :
    let hF := isHomogeneous_X ℚ (0 : Fin 3); let hG := isHomogeneous_X ℚ (1 : Fin 3)
    ((ι hG).ker.comap (ι hF)).IsEffectiveCartier ∧
      ((((ι hG).ker.comap (ι hF)).subschemeι ≫
          projectivePlaneCurve hF ↘ Spec (.of ℚ)).finrank s) = 1 ∧
      (ι hF ⁻¹' (ι hG).ker.support).Nonempty := coordLines_bezout_witness ℚ s

/-- Over any field `k`, `X₀` (`d = 1`) and `X₁² - X₀ X₂` (`e = 2`) meet properly in a fat point of
length `2`. -/
theorem lineTangentConic_bezout_witness (k : Type u) [Field k] (s : Spec (.of k)) :
    let hF := isHomogeneous_X k (0 : Fin 3); let hG := isHomogeneous_tangentConicPoly k
    ((ι hG).ker.comap (ι hF)).IsEffectiveCartier ∧
      ((((ι hG).ker.comap (ι hF)).subschemeι ≫
          projectivePlaneCurve hF ↘ Spec (.of k)).finrank s) = 2 ∧
      (ι hF ⁻¹' (ι hG).ker.support).Nonempty := by
  let hF := isHomogeneous_X k (0 : Fin 3); let hG := isHomogeneous_tangentConicPoly k
  have hirr : Irreducible (X 0 : MvPolynomial (Fin 3) k) := (prime_X (i := 0)).irreducible
  have hndvd : ¬ ((X 0 : MvPolynomial (Fin 3) k) ∣ tangentConicPoly k) := by
    rintro ⟨q, hq⟩; have := congrArg (aeval ![0, 1, (0 : k)]) hq; simp [tangentConicPoly] at this
  have hG0 : tangentConicPoly k ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have hFG := isEffectiveCartier_comap_of_irreducible hF hirr hG hndvd
  exact ⟨hFG, bezout_finrank k hF hirr.ne_zero hG hG0 hFG s,
    bezout_nonempty k hF hirr.ne_zero hG hG0 hFG le_rfl (by omega)⟩

/-- Explicit specialization over `ℚ` for `X₀` and `X₁² - X₀ X₂`, yielding fat-point length `2`. -/
theorem lineTangentConic_bezout_rat (s : Spec (.of ℚ)) :
    let hF := isHomogeneous_X ℚ (0 : Fin 3); let hG := isHomogeneous_tangentConicPoly ℚ
    ((ι hG).ker.comap (ι hF)).IsEffectiveCartier ∧
      ((((ι hG).ker.comap (ι hF)).subschemeι ≫
          projectivePlaneCurve hF ↘ Spec (.of ℚ)).finrank s) = 2 ∧
      (ι hF ⁻¹' (ι hG).ker.support).Nonempty := lineTangentConic_bezout_witness ℚ s

/-- Contrasting degree-zero witness over `ℚ`: `F = X₀` (`d = 1`) and `G = 1` (`e = 0`) have
`finrank = 0` and empty intersection support. -/
theorem lineUnit_empty_intersection_rat (s : Spec (.of ℚ)) :
    let hF := isHomogeneous_X ℚ (0 : Fin 3); let hG := isHomogeneous_one (Fin 3) ℚ
    ((ι hG).ker.comap (ι hF)).IsEffectiveCartier ∧
      ((((ι hG).ker.comap (ι hF)).subschemeι ≫
          projectivePlaneCurve hF ↘ Spec (.of ℚ)).finrank s) = 0 ∧
      ¬ (ι hF ⁻¹' (ι hG).ker.support).Nonempty := by
  let hF := isHomogeneous_X ℚ (0 : Fin 3); let hG := isHomogeneous_one (Fin 3) ℚ
  have hirr : Irreducible (X 0 : MvPolynomial (Fin 3) ℚ) := (prime_X (i := 0)).irreducible
  have hndvd : ¬ ((X 0 : MvPolynomial (Fin 3) ℚ) ∣ (1 : MvPolynomial (Fin 3) ℚ)) := by
    rintro ⟨q, hq⟩; have := congrArg (aeval ![0, 0, (0 : ℚ)]) hq; simp at this
  have hFG := isEffectiveCartier_comap_of_irreducible hF hirr hG hndvd
  have hfin := bezout_finrank ℚ hF hirr.ne_zero hG one_ne_zero hFG s
  have := relativeDimensionLE_one hF hirr.ne_zero
  have := finiteDimensional_cohomology_trivial ℚ hF hirr.ne_zero 0
  have := finiteDimensional_cohomology_trivial ℚ hF hirr.ne_zero 1
  have hCartG := isEffectiveCartier_ker hG
    (projectiveHypersurface.isSMulRegular_dehomogenize_of_ne_zero hG one_ne_zero)
  refine ⟨hFG, hfin, ?_⟩
  rw [← LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_pos_iff ℚ (ι hF) hCartG hFG,
    LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf ℚ (ι hF) hCartG hFG s, hfin]
  simp
end Witnesses
end projectivePlaneCurve
end
end TauCeti.AlgebraicGeometry
