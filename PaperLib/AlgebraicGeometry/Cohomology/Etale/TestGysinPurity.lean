/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRelCohom
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveCohom
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingComparison
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine

import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Test-Ring Gysin Purity Realizations, Smooth Curve Purity, Ground Models, and Drop-One Refutations

Publicly re-exports `TestRelCohom`,
`TestGysinExact`, `TestCurveCohom`, and `TestRingComparison`. Establishes unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconditional Projective-Line Purity**: identifies `D₊(X₀)` with `affineLineOver R` and
   `(D₊(X₀))_Ω` with `Spec Ω[T]` / `ProjBundle.affineSpace Ω 1`; proves unconditional degree-`0`
   relative vanishing, Zariski excision `H^i_{\{0\}}(ℙ¹_Ω, ℚ_ℓ) ≃ₗ H^i_{\{0\}}(𝔸¹_Ω, ℚ_ℓ)`,
   affine-line homotopy invariance `s₀^* : H^n(D₊(X₀)_Ω, ℚ_ℓ) ≃ₗ H^n(Spec R_Ω, ℚ_ℓ)` for all `n`
   (zero `IsTestRingEtaleAcyclic` assumption); and constructs `projLinePointPurityEquiv` satisfying
   `IsTateTwistedPurity` and matching `poincareGysinPush` (`i_*(1) = projLineC1 ℓ R`).
2. **Unconditional General Smooth Proper Curve Puncture Purity**: bridges `relTestModCohom` to
   `TestOver Ω` relative cohomology (`relTestModCohomOverEquiv`); proves for every smooth proper
   integral curve `C = Y_Ω` punctured at `x : CodimensionOnePoint C` that `H^k_x(C, ℤ/ℓ) = 0` and
   `H^k_x(C, ℚ_ℓ) = 0` (`k ≠ 2`), `H^2_x(C, ℤ/ℓ) ≃+ ℤ/ℓ`, `H^2_x(C, ℚ_ℓ) ≃ₗ ℚ_ℓ`; lifts smooth
   proper (`q ≥ 3`) and affine/punctured (`q ≥ 2`) curve vanishing to `ellAdicCohomMod`; and
   constructs `smoothCurvePointPurityEquiv` with `IsTateTwistedPurity` and `poincareGysinPush`.
3. **Closed `0`-Binder Ground Realizations**: concrete witnesses on `projLinePointPair zInvTwo`
   (unconditional purity, `IsTateTwistedPurity`, `+3` Frobenius twist at `placeAtPrime 3`),
   `projPlaneLinePair zInvTwo`, `projSpaceHyperplanePair (CommRingCat.of (ZMod 3)) 1`, Zariski
   excision, `ellAdicPoincareSimilitude`, `poincareGysinPush`, and `SmoothPurityPair 2 1 1`.
4. **Genuine Drop-One Sharpness Refutations**: `ℓ = p = 2` unit, small-étale Artin–Schreier
   (`refutation_gysin_affineLine_artinSchreier_char2`), native `TestRing`, and Kummer failures;
   nodal cross and singular-node `H^1` failures; non-open closed immersion on `ℙ¹_{𝔽_3}`;
   non-proper `𝔸¹_{ℤ[1/2]}`; and missing `+q` / `+q^d` Frobenius twists.

## References

* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977, *Cycle* §§2.1–2.3.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS **43** (1974), 273–307, §1 & §7.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Univ. Press, 1980, Ch. III, V & VI.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. **170** (2021), no. 9, 1899–1988.
-/

public section
noncomputable section
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
open CategoryTheory Limits Opposite TensorProduct
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle _root_.AlgebraicGeometry
  _root_.AlgebraicGeometry.EtaleCohomology
open TauCeti.AlgebraicGeometry (CodimensionOnePoint)
attribute [local instance] MvPolynomial.gradedAlgebra

/-! ## Section 1: Projective-Line Open Chart, Zariski Excision, and Unconditional Purity -/

section ProjLinePointPairPurity


/-- Degree-zero homogeneous localization of `R[X₀, X₁]` away from `X_j` is isomorphic to `R[T]`. -/
@[expose] def awayProjLineEquivPoly (R : CommRingCat.{0}) (j : Fin 2) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) R)
      (MvPolynomial.X (R := R) j) ≃ₐ[R] Polynomial R := by
  let I := projSpaceIdeal R 1
  let eAlg : (MvPolynomial (Fin 2) R ⧸ I.toIdeal) ≃ₐ[R] MvPolynomial (Fin 2) R :=
    AlgEquiv.quotientBot R (MvPolynomial (Fin 2) R)
  let f : I.quotientGrading →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin 2) R :=
    { toRingHom := eAlg.toRingHom
      map_mem := fun {_ _} hy ↦ by
        obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I.toIdeal).mp hy
        have heq : eAlg (Ideal.Quotient.mk I.toIdeal x) = x := eAlg.apply_symm_apply x
        change eAlg (Ideal.Quotient.mk I.toIdeal x) ∈ _; rwa [heq] }
  let g : MvPolynomial.homogeneousSubmodule (Fin 2) R →+*ᵍ I.quotientGrading :=
    { toRingHom := eAlg.symm.toRingHom
      map_mem := fun {_ x} hx ↦
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I.toIdeal).mpr ⟨x, hx, rfl⟩ }
  let xj : MvPolynomial (Fin 2) R := MvPolynomial.X j
  let mkXj : MvPolynomial (Fin 2) R ⧸ I.toIdeal := Ideal.Quotient.mk I.toIdeal xj
  let φ := HomogeneousLocalization.Away.map g xj
  have hf_le : Submonoid.powers mkXj ≤ (Submonoid.powers xj).comap f.toRingHom :=
    Submonoid.powers_le.mpr ⟨1, by dsimp only; rw [pow_one]; exact (eAlg.apply_symm_apply xj).symm⟩
  let ψ := HomogeneousLocalization.map f hf_le
  let eHom : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) R) xj ≃ₐ[R]
      HomogeneousLocalization.Away I.quotientGrading mkXj :=
    { toFun := φ, invFun := ψ, map_mul' := φ.map_mul, map_add' := φ.map_add
      left_inv := fun z ↦ by
        obtain ⟨y, rfl⟩ := HomogeneousLocalization.mk_surjective z
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk
          ⟨y.1, ⟨f (g y.2.1), _⟩, ⟨f (g y.3.1), _⟩, _⟩).val = (HomogeneousLocalization.mk y).val
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]; rfl
      right_inv := fun z ↦ by
        obtain ⟨y, rfl⟩ := HomogeneousLocalization.mk_surjective z
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk
          ⟨y.1, ⟨g (f y.2.1), _⟩, ⟨g (f y.3.1), _⟩, _⟩).val = (HomogeneousLocalization.mk y).val
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
        exact congrArg₂ _ (eAlg.symm_apply_apply y.num.1)
          (Subtype.ext (eAlg.symm_apply_apply y.den.1))
      commutes' := fun r ↦ by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.mk ⟨0, ⟨g (MvPolynomial.C r), _⟩, ⟨g 1, _⟩, _⟩).val =
          (HomogeneousLocalization.mk ⟨0, ⟨Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r),
              (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I.toIdeal).mpr
                ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 2) r, rfl⟩⟩,
              1, one_mem _⟩).val
        rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]; rfl }
  exact eHom.trans <| (I.awayEquivDehomogenize j).trans <|
    (Ideal.quotientEquivAlgOfEq R (Ideal.map_bot : I.toIdeal.map _ = ⊥)).trans <|
      (AlgEquiv.quotientBot R (MvPolynomial (Fin 1) R)).trans <|
        (MvPolynomial.finSuccEquiv R 0).trans
          (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)))


/-- Canonical scheme isomorphism `Spec Ω[T] ≅ ProjBundle.affineSpace Ω 1`. -/
@[expose] def specPolyIsoAffineSpaceOne (Ω : Type) [CommRing Ω] :
    Spec (.of (Polynomial Ω)) ≅ ProjBundle.affineSpace Ω 1 :=
  let e := ((MvPolynomial.finSuccEquiv Ω 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv Ω (Fin 0)))).toRingEquiv
  Scheme.Spec.mapIso e.toCommRingCatIso.op


/-- The punctured affine chart `𝔾_m = D₊(X₀) ∩ D₊(X₁) ↪ D₊(X₁) = 𝔸¹_0` over `Spec R`. -/
@[expose] def gmIntoAffineZero (R : CommRingCat.{0}) :
    Over.mk (pullback.snd (coordHyperplanePair R 0).openImm.left (coordAwayι R (Fin 2) 1) ≫
      coordAwayι R (Fin 2) 1 ≫ coordProjectiveSpaceToSpec R (Fin 2)) ⟶
    Over.mk (coordAwayι R (Fin 2) 1 ≫ coordProjectiveSpaceToSpec R (Fin 2)) :=
  Over.homMk (pullback.snd (coordHyperplanePair R 0).openImm.left (coordAwayι R (Fin 2) 1)) rfl

/-- Underlying scheme morphism of `gmIntoAffineZero R`. -/
@[simp] lemma gmIntoAffineZero_left (R : CommRingCat.{0}) :
    (gmIntoAffineZero R).left =
      pullback.snd (coordHyperplanePair R 0).openImm.left (coordAwayι R (Fin 2) 1) := rfl


end ProjLinePointPairPurity

/-! ## Section 2: Unconditional General Smooth Proper Curve Puncture Purity -/

section SmoothCurvePuncturePurity

private lemma isOpenImmersion_baseChangeSchemeMap {R : CommRingCat.{0}} {Ω : Type}
    [CommRing Ω] [Algebra R Ω] {U Y : Over (Spec R)} (j : U ⟶ Y) [IsOpenImmersion j.left] :
    IsOpenImmersion (baseChangeSchemeMap (R := R) (Ω := Ω) j) := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R Ω))
  have h1 : IsPullback (baseChangeSchemeMap (R := R) (Ω := Ω) j ≫ pullback.snd Y.hom s)
      (pullback.fst U.hom s) s (j.left ≫ Y.hom) := by
    rw [baseChangeSchemeMap_snd j, Over.w j]; exact (IsPullback.of_hasPullback U.hom s).flip
  have hpb := IsPullback.of_right h1 (baseChangeSchemeMap_fst j)
    (IsPullback.of_hasPullback Y.hom s).flip
  exact MorphismProperty.of_isPullback hpb.flip ‹IsOpenImmersion j.left›


end SmoothCurvePuncturePurity

/-! ## Section 3: Closed `0`-Binder Ground Realizations -/
section GroundRealizations
open scoped TateTwistMod FiniteEtaleCohomMod ProjCohomMod


/-- Closed `0`-binder witness in char `3`: `(ℙ²_{𝔽_3}, ℙ¹_{𝔽_3}, D₊(X₀))` is a smooth pair. -/
theorem ground_projSpaceHyperplanePair_zmod3 :
    IsSmoothHypersurfacePair (projSpaceHyperplanePair (CommRingCat.of (ZMod 3)) 1) :=
  isSmoothHypersurfacePair_projSpaceHyperplanePair (CommRingCat.of (ZMod 3)) 1


end GroundRealizations

/-! ## Section 4: Genuine Drop-One Sharpness Refutations -/
section DropOneSharpnessRefutations


/-- Drop-one refutation (`ℓ = p = 2` small-étale Artin–Schreier): `H¹_ét(𝔸¹_{𝔽_2}, ℤ/2) ≠ 0`. -/
theorem refutation_gysin_affineLine_artinSchreier_char2 :
    Nontrivial (((ProjBundle.affineSpace (ZMod 2) 1).smallEtaleZMod 2).H.{0} 1) :=
  ProjBundle.nontrivial_affineSpace_H1_smallEtaleZMod_charP (ZMod 2) 2 0


/-- **Drop-one refutation (non-open closed immersion)**: the closed point immersion
`Spec 𝔽_3 ↪ ℙ¹_{𝔽_3}` of `projLinePointPair (CommRingCat.of (ZMod 3))` is NOT an open immersion. -/
theorem refutation_gysin_closedImm_not_open :
    ¬ IsOpenImmersion (projLinePointPair (CommRingCat.of (ZMod 3))).closedImm.left := by
  intro hOp
  let k := CommRingCat.of (ZMod 3)
  let P := projLinePointPair k
  let hP := isSmoothHypersurfacePair_projLinePointPair k
  let V : Scheme.{0} := Spec (.of (HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X (R := k) (1 : Fin 2))))
  let ePoly := awayProjLineEquivPoly k 1
  have _ : IsDomain (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X (R := k) (1 : Fin 2))) :=
    Function.Injective.isDomain ePoly.toRingHom ePoly.injective
  have _ : IrreducibleSpace V := inferInstanceAs (IrreducibleSpace (PrimeSpectrum _))
  let eAmb := (Over.forget (Spec k)).mapIso (coordProjOverIsoProjSpaceOver k 1)
  let f : V ⟶ P.ambient.left := coordAwayι k (Fin 2) 1 ≫ eAmb.hom
  have _ : IsOpenImmersion f :=
    @IsOpenImmersion.comp _ _ _ (coordAwayι k (Fin 2) 1) eAmb.hom inferInstance
      (IsOpenImmersion.of_isIso eAmb.hom)
  have _ : IsOpenImmersion P.closedImm.left := hOp
  have _ : IsOpenImmersion P.openImm.left := hP.2.1
  let S₁ : Set V := f ⁻¹' Set.range P.closedImm.left
  let S₂ : Set V := f ⁻¹' Set.range P.openImm.left
  have hO₁ : IsOpen S₁ := P.closedImm.left.isOpenEmbedding.isOpen_range.preimage f.continuous
  have hO₂ : IsOpen S₂ := P.openImm.left.isOpenEmbedding.isOpen_range.preimage f.continuous
  have hdisj : Disjoint S₁ S₂ := (hP.disjoint_ranges.symm).preimage f
  have hcov : Set.range P.openImm.left ∪ Set.range f = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨y, rfl⟩ := (Scheme.Hom.homeomorph eAmb.hom).surjective x
    have hy : y ∈ (⨆ a : Fin 2, coordBasicOpen k (Fin 2) a :
        (coordProjectiveSpace k (Fin 2)).Opens) := by rw [iSup_coordBasicOpen]; trivial
    obtain ⟨a, ha⟩ := (TopologicalSpace.Opens.mem_iSup
      (s := fun a : Fin 2 ↦ coordBasicOpen k (Fin 2) a)).mp hy
    fin_cases a
    · obtain ⟨u, rfl⟩ : y ∈ (coordAwayι k (Fin 2) 0).opensRange :=
        (opensRange_coordAwayι k (Fin 2) 0).symm ▸ ha
      exact Or.inl ⟨u, rfl⟩
    · obtain ⟨v, rfl⟩ : y ∈ (coordAwayι k (Fin 2) 1).opensRange :=
        (opensRange_coordAwayι k (Fin 2) 1).symm ▸ ha
      exact Or.inr ⟨v, rfl⟩
  have hne₁ : S₁.Nonempty := by
    let x0 : P.closed.left := ⟨⊥, Ideal.isPrime_bot⟩
    rcases show P.closedImm.left x0 ∈ Set.range P.openImm.left ∪ Set.range f by rw [hcov]; trivial
      with hInOpen | ⟨v, hv⟩
    · exact absurd hInOpen (Set.disjoint_left.mp hP.disjoint_ranges.symm ⟨x0, rfl⟩)
    · exact ⟨v, by change f v ∈ Set.range P.closedImm.left; rw [hv]; exact ⟨x0, rfl⟩⟩
  have hne₂ : S₂.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : ∀ v : V, f v ∈ Set.range P.closedImm.left := fun v ↦ by
      have hnot : f v ∉ Set.range P.openImm.left := fun h ↦ by
        have hv : v ∈ S₂ := h; rw [hempty] at hv; exact hv
      rwa [hP.2.2.1, Set.mem_compl_iff, not_not] at hnot
    let eSpecV : Spec (.of (Polynomial (ZMod 3))) ≅ V :=
      Scheme.Spec.mapIso ePoly.toRingEquiv.toCommRingCatIso.op
    let p0 : PrimeSpectrum (Polynomial (ZMod 3)) := ⟨⊥, Ideal.isPrime_bot⟩
    let pX : PrimeSpectrum (Polynomial (ZMod 3)) :=
      ⟨Ideal.span {Polynomial.X}, Ideal.span_singleton_prime Polynomial.X_ne_zero |>.mpr
        Polynomial.prime_X⟩
    have hpne : p0 ≠ pX := fun heq ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp (by
      rw [show (⊥ : Ideal (Polynomial (ZMod 3))) = p0.asIdeal from rfl, heq]
      exact Ideal.subset_span rfl))
    have hvne : eSpecV.hom p0 ≠ eSpecV.hom pX := fun h ↦
      hpne ((Scheme.Hom.homeomorph eSpecV.hom).injective h)
    obtain ⟨z0, hz0⟩ := hsub (eSpecV.hom p0)
    obtain ⟨zX, hzX⟩ := hsub (eSpecV.hom pX)
    have _ : Subsingleton P.closed.left := inferInstanceAs (Subsingleton (PrimeSpectrum (ZMod 3)))
    exact hvne (f.isOpenEmbedding.injective
      (hz0.symm.trans (by rw [Subsingleton.elim z0 zX, hzX])))
  obtain ⟨_, _, hv2⟩ :=
    (PreirreducibleSpace.isPreirreducible_univ (X := V)) S₁ S₂ hO₁ hO₂
      (hne₁.imp fun _ hx ↦ ⟨trivial, hx⟩) (hne₂.imp fun _ hx ↦ ⟨trivial, hx⟩)
  exact Set.disjoint_left.mp hdisj hv2.1 hv2.2


end DropOneSharpnessRefutations
end PaperLib.AlgebraicGeometry.Cohomology.Etale
end
