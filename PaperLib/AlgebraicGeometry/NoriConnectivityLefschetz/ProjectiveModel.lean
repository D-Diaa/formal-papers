module

public import PaperLib.AlgebraicGeometry.LineBundle.SerreGrothendieck
public import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.PolynomialQuotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-!
# Projective Models of Proper Schemes with an Ample Line Bundle

This module constructs explicit homogeneous-ideal projective models `Proj (R[X₀, …, Xₘ] ⧸ I)` for
closed subschemes of projective space and for proper schemes over a ring equipped with an ample
invertible sheaf, together with the canonical closed immersion into `Proj (Sym_R (Fin (m + 1) → R))`
and the pullback identification of the twisting sheaf `𝒪(1)`.

## Main declarations

* `AlgebraicGeometry.NoriConnectivityLefschetz.projQuotientToSymProj`: canonical closed immersion
  `Proj (R[X₀, …, Xₘ] ⧸ I) ⟶ Proj (Sym_R (Fin (m + 1) → R))` over `Spec R`.
* `AlgebraicGeometry.NoriConnectivityLefschetz.pullbackTwistingSheafIsoProjQuotientToSymProj`:
  canonical isomorphism `ι^* 𝒪_{Sym}(1) ≅ 𝒪_{Proj (R[X]/I)}(1)`.
* `AlgebraicGeometry.NoriConnectivityLefschetz.projQuotientToProjectiveSpace`: canonical closed
  immersion `Proj (R[X₀, …, Xₘ] ⧸ I) ⟶ projectiveSpace R m` over `Spec R`.
* `AlgebraicGeometry.NoriConnectivityLefschetz.exists_homogeneousIdeal_iso_of_isClosedImmersion`:
  every closed subscheme `X ↪ projectiveSpace R m` over `Spec R` is isomorphic over `Spec R` to
  `Proj I.quotientGrading` for a homogeneous ideal `I` of `MvPolynomial (Fin (m + 1)) R`.
* `AlgebraicGeometry.NoriConnectivityLefschetz.exists_projective_model`: given a proper `R`-scheme
  `X` and an ample invertible sheaf `A` on `X`, produces `M > 0`, `m : ℕ`, a homogeneous ideal `I`
  of `MvPolynomial (Fin (m + 2)) R`, an `R`-scheme isomorphism `e : X ≅ Proj I.quotientGrading`,
  and an isomorphism `(((InvertibleSheaf.pullback e.inv).obj A).npow M).obj ≅
  Proj.twistingSheaf I.quotientGrading 1`.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 1. Closed Immersions from `Proj (R[X₀, …, Xₘ] ⧸ I)` into `Proj (Sym)` and `ℙᵐ` -/

section ProjQuotientMaps

variable {R : Type u} [CommRing R] {m : ℕ}
  (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))

/-- Surjective graded `R`-algebra homomorphism `Sym_R (Fin (m + 1) → R) →+*ᵍ R[X₀, …, Xₘ] ⧸ I`. -/
noncomputable def symToQuotientGradedHom :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R) →+*ᵍ I.quotientGrading where
  toRingHom :=
    ((Ideal.Quotient.mkₐ R I.toIdeal).comp
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).toAlgHom).toRingHom
  map_mem {d x} hx := by
    have hmem :
        SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1))) x ∈
          MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R d :=
      (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _
          (Pi.basisFun R (Fin (m + 1))) d x).mpr hx)
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hmem

theorem symToQuotientGradedHom_surjective : Function.Surjective (symToQuotientGradedHom I) :=
  (Ideal.Quotient.mk_surjective).comp
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).surjective

theorem symToQuotientGradedHom_algebraMap (r : R) :
    symToQuotientGradedHom I (algebraMap R _ r) = algebraMap R _ r :=
  AlgHom.commutes
    ((Ideal.Quotient.mkₐ R I.toIdeal).comp
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).toAlgHom) r

/-- Canonical closed immersion `Proj (R[X₀, …, Xₘ] ⧸ I) ⟶ Proj (Sym_R (Fin (m + 1) → R))`. -/
noncomputable def projQuotientToSymProj :
    Proj I.quotientGrading ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)) :=
  Proj.map (symToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (symToQuotientGradedHom_surjective I))

instance instIsClosedImmersionProjQuotientToSymProj :
    IsClosedImmersion (projQuotientToSymProj I) :=
  Proj.isClosedImmersion_map _ _ (symToQuotientGradedHom_surjective I)

instance instIsOverProjQuotientToSymProj :
    (projQuotientToSymProj I).IsOver (Spec (.of R)) where
  comp_over := by
    change Proj.map (symToQuotientGradedHom I) _ ≫
      TauCeti.SymmetricAlgebra.projToSpec R (Fin (m + 1) → R) =
      Proj.toSpecCoeff I.quotientGrading
    rw [← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (symToQuotientGradedHom_algebraMap I r)

/-- Pullback of `𝒪(1)` along `projQuotientToSymProj I` is canonically isomorphic to
`Proj.twistingSheaf I.quotientGrading 1`. -/
noncomputable def pullbackTwistingSheafIsoProjQuotientToSymProj :
    (Scheme.Modules.pullback (projQuotientToSymProj I)).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)) 1) ≅
      Proj.twistingSheaf I.quotientGrading 1 :=
  Proj.pullbackTwistingSheafIso (symToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (symToQuotientGradedHom_surjective I))
    (_root_.SymmetricAlgebra.ι R (Fin (m + 1) → R))
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin (m + 1) → R))
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (m + 1) → R) id (by simp)) 1

/-- The twisting sheaf `Proj.twistingSheaf I.quotientGrading 1` as an `InvertibleSheaf`. -/
noncomputable def twistingSheafOneInvertible : InvertibleSheaf (Proj I.quotientGrading) :=
  ⟨Proj.twistingSheaf I.quotientGrading 1,
    (SheafOfModules.isInvertible (Proj I.quotientGrading)).prop_of_iso
      (eqToIso (InvertibleSheaf.pullback_obj_obj (projQuotientToSymProj I)
          (symTwistingOne R (Fin (m + 1) → R))) ≪≫
        pullbackTwistingSheafIsoProjQuotientToSymProj I)
      ((InvertibleSheaf.pullback (projQuotientToSymProj I)).obj
        (symTwistingOne R (Fin (m + 1) → R))).property⟩

@[simp]
theorem twistingSheafOneInvertible_obj :
    (twistingSheafOneInvertible I).obj = Proj.twistingSheaf I.quotientGrading 1 := by
  unfold twistingSheafOneInvertible; rfl

/-- Surjective graded quotient homomorphism `(R[X₀, …, Xₘ] ⧸ ⊥) →+*ᵍ (R[X₀, …, Xₘ] ⧸ I)`. -/
noncomputable def botToQuotientGradedHom :
    (botHomIdeal R m).quotientGrading →+*ᵍ I.quotientGrading where
  toRingHom :=
    (Ideal.Quotient.factorₐ R (bot_le : (botHomIdeal R m).toIdeal ≤ I.toIdeal)).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I.toIdeal hp

theorem botToQuotientGradedHom_surjective : Function.Surjective (botToQuotientGradedHom I) :=
  Ideal.Quotient.factor_surjective (bot_le : (botHomIdeal R m).toIdeal ≤ I.toIdeal)

/-- Canonical closed immersion `Proj (R[X₀, …, Xₘ] ⧸ I) ⟶ projectiveSpace R m`. -/
noncomputable def projQuotientToProjectiveSpace :
    Proj I.quotientGrading ⟶ projectiveSpace R m :=
  Proj.map (botToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (botToQuotientGradedHom_surjective I))

instance instIsClosedImmersionProjQuotientToProjectiveSpace :
    IsClosedImmersion (projQuotientToProjectiveSpace I) :=
  Proj.isClosedImmersion_map _ _ (botToQuotientGradedHom_surjective I)

instance instIsOverProjQuotientToProjectiveSpace :
    (projQuotientToProjectiveSpace I).IsOver (Spec (.of R)) where
  comp_over := by
    change Proj.map (botToQuotientGradedHom I) _ ≫
      Proj.toSpecCoeff (botHomIdeal R m).quotientGrading = Proj.toSpecCoeff I.quotientGrading
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    exact AlgHom.commutes
      (Ideal.Quotient.factorₐ R (bot_le : (botHomIdeal R m).toIdeal ≤ I.toIdeal)) r

/-- Pullback of `𝒪_{ℙᵐ}(1)` along `projQuotientToProjectiveSpace I` is isomorphic to
`Proj.twistingSheaf I.quotientGrading 1`. -/
noncomputable def pullbackTwistingSheafIsoProjQuotientToProjectiveSpace :
    (Scheme.Modules.pullback (projQuotientToProjectiveSpace I)).obj
        (Proj.twistingSheaf (botHomIdeal R m).quotientGrading 1) ≅
      Proj.twistingSheaf I.quotientGrading 1 :=
  Proj.pullbackTwistingSheafIso (botToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (botToQuotientGradedHom_surjective I))
    (fun j : Fin (m + 1) ↦ Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j))
    (fun j ↦ (botHomIdeal R m).mk_X_mem_quotientGrading j)
    (botHomIdeal R m).iSup_basicOpen_eq_top 1

end ProjQuotientMaps

section ProjBotIsoSym

variable (R : Type u) [CommRing R] (m : ℕ)

/-- Exposed graded homomorphism `(R[X₀, …, Xₘ] ⧸ ⊥) →+*ᵍ Sym_R (Fin (m + 1) → R)`, inverse to
`symToQuotientGradedHom (botHomIdeal R m)`. -/
noncomputable def botToSymGradedHom :
    (botHomIdeal R m).quotientGrading →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R) where
  toRingHom :=
    ((AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).trans
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).symm).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    refine (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R _
      (Pi.basisFun R (Fin (m + 1))) d _).mp ?_
    change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).symm
        (AlgEquiv.quotientBot R _ (Ideal.Quotient.mk ⊥ p)))).IsHomogeneous d
    simp [(MvPolynomial.mem_homogeneousSubmodule d p).mp hp]

theorem botToSymGradedHom_rightInv :
    Function.RightInverse (botToSymGradedHom R m) (symToQuotientGradedHom (botHomIdeal R m)) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (botHomIdeal R m).toIdeal
    (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))
      ((SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).symm
        (AlgEquiv.quotientBot R _ (Ideal.Quotient.mk ⊥ p)))) = Ideal.Quotient.mk _ p
  simp

theorem botToSymGradedHom_leftInv :
    Function.LeftInverse (botToSymGradedHom R m) (symToQuotientGradedHom (botHomIdeal R m)) := by
  intro x
  change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1)))).symm
    (AlgEquiv.quotientBot R _ (Ideal.Quotient.mk ⊥
      (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin (m + 1))) x))) = x
  simp

/-- Exposed isomorphism `projectiveSpace R m ≅ Proj (Sym_R (Fin (m + 1) → R))` whose `.hom` is
`projQuotientToSymProj (botHomIdeal R m)`. -/
noncomputable def projBotIsoSym :
    projectiveSpace R m ≅
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (m + 1) → R)) :=
  Proj.mapIso (symToQuotientGradedHom (botHomIdeal R m)) (botToSymGradedHom R m)
    (botToSymGradedHom_rightInv R m) (botToSymGradedHom_leftInv R m)

theorem projBotIsoSym_hom :
    (projBotIsoSym R m).hom = projQuotientToSymProj (botHomIdeal R m) :=
  Proj.mapIso_hom _ _ _ _

instance instIsOverProjBotIsoSymHom :
    (projBotIsoSym R m).hom.IsOver (Spec (.of R)) where
  comp_over := by
    rw [projBotIsoSym_hom]
    exact comp_over (projQuotientToSymProj (botHomIdeal R m)) (Spec (.of R))

instance instIsOverProjBotIsoSymInv :
    (projBotIsoSym R m).inv.IsOver (Spec (.of R)) where
  comp_over := by
    rw [Iso.inv_comp_eq, ← comp_over (projBotIsoSym R m).hom (Spec (.of R))]

end ProjBotIsoSym

/-! ### 2. Hyperplane Embedding `ℙᵐ ↪ ℙᵐ⁺¹` -/

section HyperplaneEmbedding

variable (R : Type u) [CommRing R] (m : ℕ)

/-- Variable specialization sending `X_j ↦ X_j` (`j ≤ m`) and `X_{m+1} ↦ 0`. -/
noncomputable def hyperplaneVarMap : Fin (m + 2) → MvPolynomial (Fin (m + 1)) R :=
  Fin.snoc (α := fun _ ↦ MvPolynomial (Fin (m + 1)) R) MvPolynomial.X 0

/-- Algebra homomorphism `R[X₀, …, X_{m+1}] →ₐ[R] R[X₀, …, Xₘ]` sending `X_{m+1} ↦ 0`. -/
noncomputable def hyperplanePolyHom :
    MvPolynomial (Fin (m + 2)) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  MvPolynomial.aeval (hyperplaneVarMap R m)

theorem hyperplanePolyHom_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin (m + 2)) R}
    (hp : p.IsHomogeneous d) : (hyperplanePolyHom R m p).IsHomogeneous d := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hs)
  rw [hyperplanePolyHom, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
    Finsupp.prod_fintype _ _ (by simp), map_prod]
  have h0 : (MvPolynomial.C (p.coeff s) : MvPolynomial (Fin (m + 1)) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have haux : ∀ (t : Finset (Fin (m + 2))),
      (∏ i ∈ t, (hyperplaneVarMap R m i) ^ s i).IsHomogeneous (∑ i ∈ t, s i) := by
    intro t
    refine Finset.induction_on t (by simpa using MvPolynomial.isHomogeneous_one _ _) ?_
    intro a t hat ih
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ha : ((hyperplaneVarMap R m a) ^ s a).IsHomogeneous (s a) := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) a
      · simp only [hyperplaneVarMap, Fin.snoc_last]
        simpa using (MvPolynomial.isHomogeneous_zero _ _ 1).pow (s (Fin.last (m + 1)))
      · simp only [hyperplaneVarMap, Fin.snoc_castSucc]
        simpa using (MvPolynomial.isHomogeneous_X R j).pow (s j.castSucc)
    exact ha.mul ih
  have hsum : ∑ i : Fin (m + 2), s i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact hdeg
  simpa [hsum] using h0.mul (haux Finset.univ)

theorem hyperplanePolyHom_surjective : Function.Surjective (hyperplanePolyHom R m) := by
  intro q
  refine ⟨MvPolynomial.rename Fin.castSucc q, ?_⟩
  rw [hyperplanePolyHom, MvPolynomial.aeval_rename]
  have hcomp : hyperplaneVarMap R m ∘ Fin.castSucc = (MvPolynomial.X : Fin (m + 1) → _) := by
    ext j
    simp [hyperplaneVarMap]
  rw [hcomp]
  exact MvPolynomial.aeval_X_left_apply q

/-- Graded ring homomorphism `(botHomIdeal R (m + 1)).quotientGrading →+*ᵍ
(botHomIdeal R m).quotientGrading` sending `X_{m+1} ↦ 0`. -/
noncomputable def hyperplaneGradedHom :
    (botHomIdeal R (m + 1)).quotientGrading →+*ᵍ (botHomIdeal R m).quotientGrading where
  toRingHom :=
    ((Ideal.Quotient.mkₐ R (botHomIdeal R m).toIdeal).comp
      ((hyperplanePolyHom R m).comp
        (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 2)) R)).toAlgHom)).toRingHom
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hhp : p.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d p).mp hp
    have hmem : hyperplanePolyHom R m p ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R d :=
      (MvPolynomial.mem_homogeneousSubmodule d _).mpr (hyperplanePolyHom_isHomogeneous R m hhp)
    simpa [AlgEquiv.quotientBot_mk] using
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (botHomIdeal R m).toIdeal hmem

theorem hyperplaneGradedHom_surjective : Function.Surjective (hyperplaneGradedHom R m) :=
  (Ideal.Quotient.mk_surjective).comp <|
    (hyperplanePolyHom_surjective R m).comp
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 2)) R)).surjective

/-- Hyperplane closed immersion `projectiveSpace R m ↪ projectiveSpace R (m + 1)`. -/
noncomputable def projectiveSpaceHyperplaneEmb :
    projectiveSpace R m ⟶ projectiveSpace R (m + 1) :=
  Proj.map (hyperplaneGradedHom R m)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (hyperplaneGradedHom_surjective R m))

instance instIsClosedImmersionHyperplaneEmb :
    IsClosedImmersion (projectiveSpaceHyperplaneEmb R m) :=
  Proj.isClosedImmersion_map _ _ (hyperplaneGradedHom_surjective R m)

instance instIsOverHyperplaneEmb :
    (projectiveSpaceHyperplaneEmb R m).IsOver (Spec (.of R)) where
  comp_over := by
    change Proj.map (hyperplaneGradedHom R m) _ ≫
      Proj.toSpecCoeff (botHomIdeal R (m + 1)).quotientGrading =
      Proj.toSpecCoeff (botHomIdeal R m).quotientGrading
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    exact AlgHom.commutes ((Ideal.Quotient.mkₐ R (botHomIdeal R m).toIdeal).comp
      ((hyperplanePolyHom R m).comp
        (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 2)) R)).toAlgHom)) r

/-- Pullback of `𝒪_{ℙᵐ⁺¹}(1)` along `projectiveSpaceHyperplaneEmb R m` is isomorphic to
`𝒪_{ℙᵐ}(1)`. -/
noncomputable def pullbackTwistingSheafIsoHyperplaneEmb :
    (Scheme.Modules.pullback (projectiveSpaceHyperplaneEmb R m)).obj
        (Proj.twistingSheaf (botHomIdeal R (m + 1)).quotientGrading 1) ≅
      Proj.twistingSheaf (botHomIdeal R m).quotientGrading 1 :=
  Proj.pullbackTwistingSheafIso (hyperplaneGradedHom R m)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (hyperplaneGradedHom_surjective R m))
    (fun j : Fin (m + 2) ↦ Ideal.Quotient.mk (botHomIdeal R (m + 1)).toIdeal (MvPolynomial.X j))
    (fun j ↦ (botHomIdeal R (m + 1)).mk_X_mem_quotientGrading j)
    (botHomIdeal R (m + 1)).iSup_basicOpen_eq_top 1

end HyperplaneEmbedding

/-! ### 3. Closed Subschemes of `ℙᵐ_R` as `Proj (R[X₀, …, Xₘ] ⧸ I)` -/

section ClosedSubschemeOfProj

/-- Dehomogenization equivalence `Away (botHomIdeal R m).quotientGrading (mk (X j)) ≃ₐ[R]
MvPolynomial (Fin m) R`. -/
private noncomputable def botAwayEquivMvPoly (R : Type u) [CommRing R] (m : ℕ)
    (j : Fin (m + 1)) :
    Away (botHomIdeal R m).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j)) ≃ₐ[R]
      MvPolynomial (Fin m) R :=
  ((botHomIdeal R m).awayEquivDehomogenize j).trans
    ((Ideal.quotientEquivAlgOfEq R
      (show (botHomIdeal R m).toIdeal.map (TauCeti.dehomogenize j) = ⊥ from Ideal.map_bot)).trans
      (AlgEquiv.quotientBot R (MvPolynomial (Fin m) R)))

variable {R : Type u} [CommRing R] {m : ℕ}

private theorem botAwayEquivMvPoly_mk (j : Fin (m + 1)) {d : ℕ}
    {p : MvPolynomial (Fin (m + 1)) R}
    (hp : Ideal.Quotient.mk (botHomIdeal R m).toIdeal p ∈
      (botHomIdeal R m).quotientGrading (d • 1)) :
    botAwayEquivMvPoly R m j
        (Away.mk _ ((botHomIdeal R m).mk_X_mem_quotientGrading j) d _ hp) =
      TauCeti.dehomogenize j p := by
  simp only [botAwayEquivMvPoly, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize j p)

private theorem awayEquivDehomogenize_comp_awayMap
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (j : Fin (m + 1))
    (z : Away (botHomIdeal R m).quotientGrading
      (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j))) :
    I.awayEquivDehomogenize j
        (Away.map (botToQuotientGradedHom I)
          (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j)) z) =
      Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize j))
        (botAwayEquivMvPoly R m j z) := by
  obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective (botHomIdeal R m).quotientGrading
    ((botHomIdeal R m).mk_X_mem_quotientGrading j) z
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
  rw [Away.map_mk, botAwayEquivMvPoly_mk]
  exact I.awayEquivDehomogenize_mk j _

private lemma isHomogeneous_idealSpan {S : Set (MvPolynomial (Fin (m + 1)) R)}
    (hS : ∀ p ∈ S, ∃ d, p.IsHomogeneous d) :
    (Ideal.span S).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) := by
  rw [Ideal.IsHomogeneous.iff_exists]
  refine ⟨{x : SetLike.homogeneousSubmonoid
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) | x.1 ∈ S}, ?_⟩
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨d, hd⟩ := hS p hp
    exact ⟨⟨p, d, (MvPolynomial.mem_homogeneousSubmodule d p).mpr hd⟩, hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

private lemma ideal_comap_map_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (J : Ideal A) : (J.map e.toRingHom).comap e.toRingHom = J := by
  ext a
  simp only [Ideal.mem_comap]
  constructor
  · intro ha
    have hsurj : Function.Surjective e.toRingHom := e.surjective
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at ha
    obtain ⟨a', ha', hae⟩ := ha
    rwa [e.injective hae] at ha'
  · exact Ideal.mem_map_of_mem _

private lemma ideal_mem_of_map_mem_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (J : Ideal A) {a : A} (ha : e a ∈ J.map e.toRingHom) : a ∈ J := by
  have h := ideal_comap_map_of_ringEquiv e J
  rw [← h, Ideal.mem_comap]
  exact ha

private lemma botAwayEquivMvPoly_isLocalizationElem (j j' : Fin (m + 1)) :
    botAwayEquivMvPoly R m j'
        (Away.isLocalizationElem ((botHomIdeal R m).mk_X_mem_quotientGrading j')
          ((botHomIdeal R m).mk_X_mem_quotientGrading j)) =
      TauCeti.dehomogenize j' (MvPolynomial.X j) := by
  let B := botHomIdeal R m
  have h1 : Ideal.Quotient.mk B.toIdeal (MvPolynomial.X j ^ 1) ∈ B.quotientGrading (1 • 1) := by
    rw [pow_one, one_smul]
    exact B.mk_X_mem_quotientGrading j
  have hs' :
      Away.isLocalizationElem (B.mk_X_mem_quotientGrading j') (B.mk_X_mem_quotientGrading j) =
      Away.mk B.quotientGrading (B.mk_X_mem_quotientGrading j') 1
        (Ideal.Quotient.mk B.toIdeal (MvPolynomial.X j ^ 1)) h1 := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.isLocalizationElem, Away.val_mk, pow_one]
  rw [hs', botAwayEquivMvPoly_mk, pow_one]

private lemma awayMap_ideal_eq_comap
    (K : Scheme.IdealSheafData (projectiveSpace R m)) (j j' : Fin (m + 1)) :
    let B := botHomIdeal R m
    let 𝒜 := B.quotientGrading
    let x : Fin (m + 1) → (MvPolynomial (Fin (m + 1)) R ⧸ B.toIdeal) :=
      fun l ↦ Ideal.Quotient.mk B.toIdeal (MvPolynomial.X l)
    let hx : ∀ l, x l ∈ 𝒜 1 := fun l ↦ B.mk_X_mem_quotientGrading l
    let U (l : Fin (m + 1)) : (projectiveSpace R m).affineOpens :=
      ⟨Proj.basicOpen 𝒜 (x l), Proj.isAffineOpen_basicOpen 𝒜 (x l) (hx l) Nat.one_pos⟩
    let Ujj' : (projectiveSpace R m).affineOpens :=
      ⟨Proj.basicOpen 𝒜 (x j' * x j),
        Proj.isAffineOpen_basicOpen 𝒜 (x j' * x j) (SetLike.mul_mem_graded (hx j') (hx j))
          (by decide)⟩
    ((K.ideal (U j')).comap (Proj.awayToSection 𝒜 (x j')).hom).map (awayMap 𝒜 (hx j) rfl) =
      (K.ideal Ujj').comap (Proj.awayToSection 𝒜 (x j' * x j)).hom := by
  intro B 𝒜 x hx U Ujj'
  have hle_j' : Ujj' ≤ U j' := Proj.basicOpen_mono 𝒜 _ _ ⟨x j, rfl⟩
  let rSec_j' : Away 𝒜 (x j') ≃+* Γ(projectiveSpace R m, (U j').1) :=
    (Proj.basicOpenIsoAway 𝒜 (x j') (hx j') Nat.one_pos).commRingCatIsoToRingEquiv
  let rSec_jj' : Away 𝒜 (x j' * x j) ≃+* Γ(projectiveSpace R m, Ujj'.1) :=
    (Proj.basicOpenIsoAway 𝒜 (x j' * x j) (SetLike.mul_mem_graded (hx j') (hx j))
      (by decide)).commRingCatIsoToRingEquiv
  have hr_j' : rSec_j'.toRingHom = (Proj.awayToSection 𝒜 (x j')).hom :=
    congrArg CommRingCat.Hom.hom (Proj.basicOpenIsoAway_hom 𝒜 (x j') (hx j') Nat.one_pos)
  have hr_jj' : rSec_jj'.toRingHom = (Proj.awayToSection 𝒜 (x j' * x j)).hom :=
    congrArg CommRingCat.Hom.hom
      (Proj.basicOpenIsoAway_hom 𝒜 (x j' * x j) (SetLike.mul_mem_graded (hx j') (hx j))
        (by decide))
  have h1 : ((K.ideal (U j')).comap (Proj.awayToSection 𝒜 (x j')).hom).map rSec_j'.toRingHom =
      K.ideal (U j') := by
    rw [← hr_j']
    exact Ideal.map_comap_of_surjective rSec_j'.toRingHom rSec_j'.surjective _
  have hcomm : rSec_jj'.toRingHom.comp (awayMap 𝒜 (hx j) rfl) =
      ((projectiveSpace R m).presheaf.map (homOfLE hle_j').op).hom.comp rSec_j'.toRingHom := by
    rw [hr_j', hr_jj']
    ext z
    exact congrArg (fun φ ↦ φ.hom z) (Proj.awayMap_awayToSection 𝒜 (hx j) rfl)
  have h2 : (((K.ideal (U j')).comap (Proj.awayToSection 𝒜 (x j')).hom).map
      (awayMap 𝒜 (hx j) rfl)).map rSec_jj'.toRingHom = K.ideal Ujj' := by
    rw [Ideal.map_map, hcomm, ← Ideal.map_map, h1, K.map_ideal hle_j']
  rw [← hr_jj', ← h2]
  exact (ideal_comap_map_of_ringEquiv rSec_jj' _).symm

/-- Helper for `exists_homogeneousIdeal_iso_of_isClosedImmersion`: if `q` is homogeneous of degree
`d` whose `j`-th dehomogenization lies in the chart ideal `Jaff j`, then for any chart `j'` some
multiple `X j ^ k * q` has `j'`-th dehomogenization in `Jaff j'`. -/
private lemma exists_pow_X_mul_mem_chartIdeal
    (K : Scheme.IdealSheafData (projectiveSpace R m))
    (j j' : Fin (m + 1)) {d : ℕ} {q : MvPolynomial (Fin (m + 1)) R}
    (hq_hom : q.IsHomogeneous d)
    (hq_j : TauCeti.dehomogenize j q ∈
      ((K.ideal ⟨Proj.basicOpen (botHomIdeal R m).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j)),
        Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal R m).mk_X_mem_quotientGrading j)
          Nat.one_pos⟩).comap
        (Proj.awayToSection (botHomIdeal R m).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j))).hom).map
        (botAwayEquivMvPoly R m j).toRingHom) :
    ∃ k : ℕ, TauCeti.dehomogenize j' (MvPolynomial.X j ^ k * q) ∈
      ((K.ideal ⟨Proj.basicOpen (botHomIdeal R m).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j')),
        Proj.isAffineOpen_basicOpen _ _ ((botHomIdeal R m).mk_X_mem_quotientGrading j')
          Nat.one_pos⟩).comap
        (Proj.awayToSection (botHomIdeal R m).quotientGrading
          (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j'))).hom).map
        (botAwayEquivMvPoly R m j').toRingHom := by
  let B := botHomIdeal R m
  let 𝒜 := B.quotientGrading
  let x : Fin (m + 1) → (MvPolynomial (Fin (m + 1)) R ⧸ B.toIdeal) :=
    fun l ↦ Ideal.Quotient.mk B.toIdeal (MvPolynomial.X l)
  let hx : ∀ l, x l ∈ 𝒜 1 := fun l ↦ B.mk_X_mem_quotientGrading l
  let U : Fin (m + 1) → (projectiveSpace R m).affineOpens :=
    fun l ↦ ⟨Proj.basicOpen 𝒜 (x l), Proj.isAffineOpen_basicOpen 𝒜 (x l) (hx l) Nat.one_pos⟩
  let Jaway (l : Fin (m + 1)) : Ideal (Away 𝒜 (x l)) :=
    (K.ideal (U l)).comap (Proj.awayToSection 𝒜 (x l)).hom
  have hq_piece : Ideal.Quotient.mk B.toIdeal q ∈ 𝒜 (d • 1) := by
    rw [smul_eq_mul, mul_one]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ B.toIdeal
      ((MvPolynomial.mem_homogeneousSubmodule d q).mpr hq_hom)
  let a : Away 𝒜 (x j) := Away.mk 𝒜 (hx j) d (Ideal.Quotient.mk B.toIdeal q) hq_piece
  let b : Away 𝒜 (x j') := Away.mk 𝒜 (hx j') d (Ideal.Quotient.mk B.toIdeal q) hq_piece
  have ha_mem : a ∈ Jaway j := by
    refine ideal_mem_of_map_mem_ringEquiv (botAwayEquivMvPoly R m j).toRingEquiv (Jaway j) ?_
    change botAwayEquivMvPoly R m j a ∈ _
    rw [botAwayEquivMvPoly_mk]
    exact hq_j
  let Ujj' : (projectiveSpace R m).affineOpens :=
    ⟨Proj.basicOpen 𝒜 (x j' * x j),
      Proj.isAffineOpen_basicOpen 𝒜 (x j' * x j) (SetLike.mul_mem_graded (hx j') (hx j))
        (by decide)⟩
  have hle_j : Ujj' ≤ U j := Proj.basicOpen_mono 𝒜 _ _ ⟨x j', mul_comm (x j') (x j)⟩
  let map_j : Away 𝒜 (x j) →+* Away 𝒜 (x j' * x j) := awayMap 𝒜 (hx j') (mul_comm (x j') (x j))
  let map_j' : Away 𝒜 (x j') →+* Away 𝒜 (x j' * x j) := awayMap 𝒜 (hx j) rfl
  have ha_inter : (Proj.awayToSection 𝒜 (x j' * x j)).hom (map_j a) ∈ K.ideal Ujj' := by
    have hcomm := congrArg (fun φ ↦ φ.hom a)
      (Proj.awayMap_awayToSection 𝒜 (hx j') (mul_comm (x j') (x j)))
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at hcomm
    rw [hcomm]
    exact K.ideal_le_comap_ideal hle_j ha_mem
  let s : Away 𝒜 (x j') := Away.isLocalizationElem (hx j') (hx j)
  have hrel : map_j' b = (map_j' s) ^ d * map_j a := by
    apply HomogeneousLocalization.val_injective
    simp only [map_j, map_j', a, b, s, Away.isLocalizationElem,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.awayMap_mk, Away.val_mk,
      Localization.mk_pow, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one]
    ring
  have hb_map : map_j' b ∈ (Jaway j').map map_j' := by
    rw [awayMap_ideal_eq_comap K j j']
    change (Proj.awayToSection 𝒜 (x j' * x j)).hom (map_j' b) ∈ K.ideal Ujj'
    rw [hrel, map_mul]
    exact Ideal.mul_mem_left _ _ ha_inter
  let _ : Algebra (Away 𝒜 (x j')) (Away 𝒜 (x j' * x j)) := map_j'.toAlgebra
  have _ : IsLocalization.Away s (Away 𝒜 (x j' * x j)) :=
    HomogeneousLocalization.Away.isLocalization_mul (hx j') (hx j) rfl Nat.one_ne_zero
  have hb_loc : algebraMap (Away 𝒜 (x j')) (Away 𝒜 (x j' * x j)) b ∈
      (Jaway j').map (algebraMap (Away 𝒜 (x j')) (Away 𝒜 (x j' * x j))) := hb_map
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s)] at hb_loc
  obtain ⟨⟨y, ⟨t, k, rfl⟩⟩, hyt⟩ := hb_loc
  have hsb_eq :
      algebraMap (Away 𝒜 (x j')) (Away 𝒜 (x j' * x j)) (s ^ k * b) =
        algebraMap (Away 𝒜 (x j')) (Away 𝒜 (x j' * x j)) y :=
    (map_mul _ (s ^ k) b).trans ((mul_comm _ _).trans hyt)
  obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers s) (Away 𝒜 (x j' * x j))).mp hsb_eq
  have hmem_sk : s ^ (l + k) * b ∈ Jaway j' := by
    have hmul_eq : s ^ (l + k) * b = s ^ l * y := (by rw [pow_add, mul_assoc] : _ = _).trans hl
    exact hmul_eq.symm ▸ Ideal.mul_mem_left _ _ y.2
  refine ⟨l + k, ?_⟩
  have hprod_eq : botAwayEquivMvPoly R m j' (s ^ (l + k) * b) =
      TauCeti.dehomogenize j' (MvPolynomial.X j ^ (l + k) * q) := by
    rw [map_mul, map_pow, botAwayEquivMvPoly_isLocalizationElem, botAwayEquivMvPoly_mk,
      map_mul, map_pow]
  rw [← hprod_eq]
  exact Ideal.mem_map_of_mem _ hmem_sk

private lemma presheaf_map_injective_of_eq {Z : Scheme.{u}} {V₁ V₂ : Z.Opens} (h : V₁ = V₂) :
    Function.Injective (Z.presheaf.map (homOfLE h.ge).op).hom := by
  subst h
  intro a b hab
  have hid : Z.presheaf.map (homOfLE le_rfl).op = 𝟙 Γ(Z, V₁) := by
    rw [show homOfLE (le_rfl : V₁ ≤ V₁) = 𝟙 V₁ from Subsingleton.elim _ _, op_id,
      Z.presheaf.map_id]
  simpa only [hid, CommRingCat.hom_id, RingHom.id_apply] using hab

private lemma ker_projMap_app_comap_awayToSection
    {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {x : A} {d : ℕ} (hx : x ∈ 𝒜 d) (hd : 0 < d) :
    (RingHom.ker ((Proj.map f hf).app (Proj.basicOpen 𝒜 x)).hom).comap
      (Proj.awayToSection 𝒜 x).hom =
      RingHom.ker (Away.map f x) := by
  have hfx : f x ∈ ℬ d := f.map_mem hx
  let rSecB : Away ℬ (f x) ≃+* Γ(Proj ℬ, Proj.basicOpen ℬ (f x)) :=
    (Proj.basicOpenIsoAway ℬ (f x) hfx hd).commRingCatIsoToRingEquiv
  have hrSecB : rSecB.toRingHom = (Proj.awayToSection ℬ (f x)).hom :=
    congrArg CommRingCat.Hom.hom (Proj.basicOpenIsoAway_hom ℬ (f x) hfx hd)
  have hcomm := Proj.awayToSection_comp_appLE f hf hx
  have hpre : Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 x = Proj.basicOpen ℬ (f x) :=
    Proj.map_preimage_basicOpen f hf x
  have hres_inj := presheaf_map_injective_of_eq hpre
  ext z
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  have happ :
      ((Proj ℬ).presheaf.map (homOfLE hpre.ge).op).hom
        (((Proj.map f hf).app (Proj.basicOpen 𝒜 x)).hom ((Proj.awayToSection 𝒜 x).hom z)) =
      rSecB (Away.map f x z) := by
    change _ = rSecB.toRingHom _
    rw [hrSecB]
    have h' := congrArg (fun φ ↦ φ.hom z) hcomm
    simpa only [Scheme.Hom.appLE, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply] using h'
  rw [← hres_inj.eq_iff, map_zero, happ, ← map_zero rSecB, rSecB.injective.eq_iff]

private lemma ker_projQuotientToProjectiveSpace_comap
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
    (j : Fin (m + 1)) :
    (RingHom.ker ((projQuotientToProjectiveSpace I).app
      (Proj.basicOpen (botHomIdeal R m).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j)))).hom).comap
      (Proj.awayToSection (botHomIdeal R m).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j))).hom =
      (I.toIdeal.map (TauCeti.dehomogenize j)).comap (botAwayEquivMvPoly R m j).toRingHom := by
  have hker := ker_projMap_app_comap_awayToSection
    (𝒜 := (botHomIdeal R m).quotientGrading) (ℬ := I.quotientGrading)
    (botToQuotientGradedHom I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (botToQuotientGradedHom_surjective I))
    ((botHomIdeal R m).mk_X_mem_quotientGrading j) Nat.one_pos
  refine hker.trans ?_
  ext z
  simp only [RingHom.mem_ker, Ideal.mem_comap]
  have hdehom_eq := awayEquivDehomogenize_comp_awayMap I j z
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : Ideal.Quotient.mk (I.toIdeal.map (TauCeti.dehomogenize j))
        ((botAwayEquivMvPoly R m j) z) = 0 := by
      rw [← hdehom_eq]
      exact (congrArg (I.awayEquivDehomogenize j) h).trans (map_zero _)
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · have h1 : (I.awayEquivDehomogenize j)
        (Away.map (botToQuotientGradedHom I)
          (Ideal.Quotient.mk (botHomIdeal R m).toIdeal (MvPolynomial.X j)) z) =
        (I.awayEquivDehomogenize j) 0 := by
      rw [hdehom_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact h
    exact (I.awayEquivDehomogenize j).injective h1

/-- Every closed immersion `i : X ⟶ projectiveSpace R m` over `Spec R` identifies `X` over `Spec R`
with `Proj I.quotientGrading` for a homogeneous ideal `I` of `MvPolynomial (Fin (m + 1)) R`. -/
theorem exists_homogeneousIdeal_iso_of_isClosedImmersion {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (i : X ⟶ projectiveSpace R m)
    [IsClosedImmersion i] [i.IsOver (Spec (.of R))] :
    ∃ (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
      (e : X ≅ Proj I.quotientGrading),
      e.hom ≫ projQuotientToProjectiveSpace I = i ∧ e.hom.IsOver (Spec (.of R)) := by
  classical
  let B := botHomIdeal R m
  let 𝒜 := B.quotientGrading
  let x : Fin (m + 1) → (MvPolynomial (Fin (m + 1)) R ⧸ B.toIdeal) :=
    fun j ↦ Ideal.Quotient.mk B.toIdeal (MvPolynomial.X j)
  let hx : ∀ j, x j ∈ 𝒜 1 := fun j ↦ B.mk_X_mem_quotientGrading j
  let U : Fin (m + 1) → (projectiveSpace R m).affineOpens :=
    fun j ↦ ⟨Proj.basicOpen 𝒜 (x j), Proj.isAffineOpen_basicOpen 𝒜 (x j) (hx j) Nat.one_pos⟩
  let Jaway (j : Fin (m + 1)) : Ideal (Away 𝒜 (x j)) :=
    (i.ker.ideal (U j)).comap (Proj.awayToSection 𝒜 (x j)).hom
  let Jaff (j : Fin (m + 1)) : Ideal (MvPolynomial (Fin m) R) :=
    (Jaway j).map (botAwayEquivMvPoly R m j).toRingHom
  let S : Set (MvPolynomial (Fin (m + 1)) R) :=
    {p | ∃ d, p.IsHomogeneous d ∧ ∀ j, TauCeti.dehomogenize j p ∈ Jaff j}
  obtain ⟨I, hdehom⟩ :
      ∃ I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R),
        ∀ j : Fin (m + 1), I.toIdeal.map (TauCeti.dehomogenize j) = Jaff j := by
    refine ⟨⟨Ideal.span S, isHomogeneous_idealSpan fun _ ⟨d, hd, _⟩ ↦ ⟨d, hd⟩⟩, fun j ↦ ?_⟩
    apply le_antisymm
    · rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨p, ⟨_, _, hp⟩, rfl⟩
      exact hp j
    · intro f hf
      let d := f.totalDegree
      obtain ⟨q, hq_hom, hq_dehom⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq j (le_refl d)
      have hq_mem : ∀ j' : Fin (m + 1),
          ∃ k : ℕ, TauCeti.dehomogenize j' (MvPolynomial.X j ^ k * q) ∈ Jaff j' :=
        fun j' ↦ exists_pow_X_mul_mem_chartIdeal i.ker j j' hq_hom (hq_dehom.symm ▸ hf)
      choose k hk using hq_mem
      let K : ℕ := Finset.univ.sup k
      let q' : MvPolynomial (Fin (m + 1)) R := MvPolynomial.X j ^ K * q
      have hq'_hom : q'.IsHomogeneous (K + d) :=
        (MvPolynomial.isHomogeneous_X_pow j K).mul hq_hom
      have hq'_S : q' ∈ S := by
        refine ⟨K + d, hq'_hom, fun j' ↦ ?_⟩
        have hle : k j' ≤ K := Finset.le_sup (f := k) (Finset.mem_univ j')
        have hfac : q' = MvPolynomial.X j ^ (K - k j') * (MvPolynomial.X j ^ k j' * q) := by
          dsimp only [q']
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hfac, map_mul]
        exact Ideal.mul_mem_left _ _ (hk j')
      have hq'_dehom : TauCeti.dehomogenize j q' = f := by
        simp [q', hq_dehom]
      rw [← hq'_dehom]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span hq'_S)
  have hker : i.ker = (projQuotientToProjectiveSpace I).ker := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top U B.iSup_basicOpen_eq_top fun j ↦ ?_
    rw [Scheme.Hom.ker_apply (projQuotientToProjectiveSpace I)]
    let rSec : Away 𝒜 (x j) ≃+* Γ(projectiveSpace R m, (U j).1) :=
      (Proj.basicOpenIsoAway 𝒜 (x j) (hx j) Nat.one_pos).commRingCatIsoToRingEquiv
    let awayHom : Away 𝒜 (x j) →+* Γ(projectiveSpace R m, (U j).1) :=
      (Proj.awayToSection 𝒜 (x j)).hom
    have hrSec : rSec.toRingHom = awayHom :=
      congrArg CommRingCat.Hom.hom (Proj.basicOpenIsoAway_hom 𝒜 (x j) (hx j) Nat.one_pos)
    suffices hcomap : (i.ker.ideal (U j)).comap rSec.toRingHom =
        (RingHom.ker ((projQuotientToProjectiveSpace I).app (U j).1).hom).comap rSec.toRingHom by
      have hsurj : Function.Surjective rSec.toRingHom := rSec.surjective
      have h1 := Ideal.map_comap_of_surjective rSec.toRingHom hsurj (i.ker.ideal (U j))
      have h2 := Ideal.map_comap_of_surjective rSec.toRingHom hsurj
        (RingHom.ker ((projQuotientToProjectiveSpace I).app (U j).1).hom)
      rw [← h1, ← h2, hcomap]
    have hker_j :
        (RingHom.ker ((projQuotientToProjectiveSpace I).app (U j).1).hom).comap awayHom =
          (I.toIdeal.map (TauCeti.dehomogenize j)).comap (botAwayEquivMvPoly R m j).toRingHom :=
      ker_projQuotientToProjectiveSpace_comap I j
    rw [hrSec, hker_j, hdehom j]
    exact (ideal_comap_map_of_ringEquiv (botAwayEquivMvPoly R m j).toRingEquiv (Jaway j)).symm
  let f : X ⟶ Proj I.quotientGrading :=
    IsClosedImmersion.lift (projQuotientToProjectiveSpace I) i hker.symm.le
  have hf_fac : f ≫ projQuotientToProjectiveSpace I = i :=
    IsClosedImmersion.lift_fac (projQuotientToProjectiveSpace I) i hker.symm.le
  have _ : IsIso f := IsClosedImmersion.isIso_lift (projQuotientToProjectiveSpace I) i hker.symm
  let e : X ≅ Proj I.quotientGrading := asIso f
  have he_over : e.hom.IsOver (Spec (.of R)) := by
    refine ⟨?_⟩
    rw [← comp_over (projQuotientToProjectiveSpace I) (Spec (.of R)), ← Category.assoc]
    change f ≫ projQuotientToProjectiveSpace I ≫ (projectiveSpace R m ↘ Spec (.of R)) =
      (X ↘ Spec (.of R))
    rw [← Category.assoc, hf_fac, comp_over i (Spec (.of R))]
  exact ⟨I, e, hf_fac, he_over⟩

end ClosedSubschemeOfProj

/-! ### 4. Projective Model for Proper Schemes with an Ample Line Bundle -/

section ProjectiveModel

variable {R : Type u} [CommRing R]

/-- **Projective model with ample line bundle**: for any proper scheme `X` over `Spec R` and ample
invertible sheaf `A` on `X`, there exist `M > 0`, `m : ℕ`, a homogeneous ideal `I` of
`MvPolynomial (Fin (m + 2)) R` (so the variable index type `Fin (m + 2)` is automatically
`Nontrivial`), an `R`-scheme isomorphism `e : X ≅ Proj I.quotientGrading`, and an isomorphism
`(((InvertibleSheaf.pullback e.inv).obj A).npow M).obj ≅ Proj.twistingSheaf I.quotientGrading 1`. -/
theorem exists_projective_model {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] (A : InvertibleSheaf X) (hA : A.IsAmple) :
    ∃ (M : ℕ) (_ : 0 < M) (m : ℕ)
      (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) R))
      (e : X ≅ Proj I.quotientGrading),
      e.hom.IsOver (Spec (.of R)) ∧
        Nonempty ((((InvertibleSheaf.pullback e.inv).obj A).npow M).obj ≅
          Proj.twistingSheaf I.quotientGrading 1) := by
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  obtain ⟨M, hM, hAM_va⟩ := (InvertibleSheaf.isAmple_iff_exists_npow_isVeryAmple R A).mp hA
  obtain ⟨m, i, _, _, ⟨hi_iso⟩⟩ :=
    (InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion R).mp hAM_va
  let b := Pi.basisFun R (Fin (m + 1))
  let eSym := projSymmetricAlgebraIsoProjectiveSpace b
  let eBot := projBotIsoSym R m
  let iBot : X ⟶ projectiveSpace R m := i ≫ eSym.inv ≫ eBot.inv
  let i' : X ⟶ projectiveSpace R (m + 1) := iBot ≫ projectiveSpaceHyperplaneEmb R m
  have _ : IsClosedImmersion iBot := inferInstance
  have _ : iBot.IsOver (Spec (.of R)) := inferInstance
  have _ : IsClosedImmersion i' := inferInstance
  have _ : i'.IsOver (Spec (.of R)) := inferInstance
  obtain ⟨I, e, he_fac, he_over⟩ := exists_homogeneousIdeal_iso_of_isClosedImmersion i'
  have _ : e.hom.IsOver (Spec (.of R)) := he_over
  refine ⟨M, hM, m, I, e, he_over, ?_⟩
  let O1_bot_m : InvertibleSheaf (projectiveSpace R m) :=
    twistingSheafOneInvertible (botHomIdeal R m)
  let O1_bot_m1 : InvertibleSheaf (projectiveSpace R (m + 1)) :=
    twistingSheafOneInvertible (botHomIdeal R (m + 1))
  let O1_I : InvertibleSheaf (Proj I.quotientGrading) :=
    twistingSheafOneInvertible I
  have h1 : LineBundleClass.pullback eBot.hom
      (LineBundleClass.mk (symTwistingOne R (Fin (m + 1) → R))) =
      LineBundleClass.mk O1_bot_m := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj eBot.hom _) ≪≫
      eqToIso (congrArg (fun f ↦ (Scheme.Modules.pullback f).obj _) (projBotIsoSym_hom R m)) ≪≫
      pullbackTwistingSheafIsoProjQuotientToSymProj (botHomIdeal R m)⟩
  have h2 : LineBundleClass.pullback iBot (LineBundleClass.mk O1_bot_m) =
      LineBundleClass.mk A ^ M := by
    rw [← h1]
    have hcomp : iBot ≫ eBot.hom = i ≫ eSym.inv := by
      simp [iBot, Category.assoc]
    have hpb : LineBundleClass.pullback iBot
        (LineBundleClass.pullback eBot.hom
          (LineBundleClass.mk (symTwistingOne R (Fin (m + 1) → R)))) =
        LineBundleClass.pullback (i ≫ eSym.inv)
          (LineBundleClass.mk (symTwistingOne R (Fin (m + 1) → R))) := by
      rw [← hcomp, LineBundleClass.pullback_comp]
    rw [hpb, ← LineBundleClass.pullback_comp, ← InvertibleSheaf.mk_npow,
      LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨hi_iso.symm⟩
  have h3 : LineBundleClass.pullback (projectiveSpaceHyperplaneEmb R m)
      (LineBundleClass.mk O1_bot_m1) = LineBundleClass.mk O1_bot_m := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      pullbackTwistingSheafIsoHyperplaneEmb R m⟩
  have h4 : LineBundleClass.pullback (projQuotientToProjectiveSpace I)
      (LineBundleClass.mk O1_bot_m1) = LineBundleClass.mk O1_I := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      pullbackTwistingSheafIsoProjQuotientToProjectiveSpace I⟩
  have he_fac' : e.hom ≫ projQuotientToProjectiveSpace I =
      iBot ≫ projectiveSpaceHyperplaneEmb R m := he_fac
  have h5 : LineBundleClass.mk (((InvertibleSheaf.pullback e.inv).obj A).npow M) =
      LineBundleClass.mk O1_I := by
    rw [InvertibleSheaf.mk_npow, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullbackHom_apply, ← map_pow, LineBundleClass.pullbackHom_apply,
      ← h2, ← h3, LineBundleClass.pullback_comp (f := iBot), ← he_fac',
      ← LineBundleClass.pullback_comp, LineBundleClass.pullback_comp (f := e.inv),
      e.inv_hom_id, LineBundleClass.pullback_id, h4]
  exact LineBundleClass.mk_eq_mk_iff.mp h5

end ProjectiveModel

end AlgebraicGeometry.NoriConnectivityLefschetz
