/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AbelianReciprocityChar
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.RankOneAdmissibility
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local-Global Artin Reciprocity Evaluation and Rank-One Polarized Galois Attachment

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`AbelianReciprocityChar` and `RankOneAdmissibility`, this module proves exact local-global Artin
evaluation at spherical places above $\ell$ (`exists_rayClass_reciprocity_character`), the global
polarized clauses (`isPolarizedGlobalClauses_rankOne`), rank-one polarized Galois attachment for
locally eventually cyclotomic weights, and unconditional rank-one polarized Galois attachment for
parallel weight zero across all primes $\ell$ (following J.-P. Serre (1968), Ch. II, and
J.-M. Fontaine (1982, 1994)).

## Source correspondence (`AbelianReciprocityAttach.tex`, `\label{sec:pra-ara-overview}`)

- `\label{def:pra-ara-rank-one-hom}`: `rankOneGLHom`, `rankOneGLHom_apply`.
- `\label{thm:pra-ara-global-and-local}`: `isPolarizedGlobalClauses_rankOne`.
- `\label{thm:pra-ara-reciprocity-and-attach}`: `exists_rayClass_reciprocity_character`,
  `exists_polarizedGaloisRep_rankOne_of_eventually_cyclotomic`,
  `exists_polarizedGaloisRep_rankOne_parallelZero`.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial ValuativeRel
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.Huber TauCeti.Perfectoid
open PaperLib.HenselianPeriodUnits (IsCanonicalBDeRhamAction)
open scoped BigOperators ComplexOrder MatrixGroups NumberField nonZeroDivisors
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Rank-One Matrix Homomorphism and Global Polarized Clauses -/


section RankOneGlobalAndLocal

/-- Canonical $1 \times 1$ matrix group homomorphism $G \to \mathrm{GL}_1(R)$ attached to a
multiplicative character $\chi : G \to R^\times$. -/
@[expose]
def rankOneGLHom {G R : Type*} [Group G] [CommRing R] (χ : G →* Rˣ) : G →* GL (Fin 1) R :=
  PaperLib.RankOneAdmissibility.rankOneGLHom χ

/-- Entrywise evaluation of `rankOneGLHom`. -/
@[simp, grind =]
theorem rankOneGLHom_apply {G R : Type*} [Group G] [CommRing R]
    (χ : G →* Rˣ) (g : G) (i j : Fin 1) :
    (rankOneGLHom χ g : Matrix (Fin 1) (Fin 1) R) i j = (χ g : R) :=
  PaperLib.RankOneAdmissibility.rankOneGLHom_apply χ g i j

/-- **Global Polarized Clauses for a Rank-$1$ $L$-Character**: continuity, semisimplicity,
CM conjugate-self-duality, and unramified Frobenius compatibility away from $S \cup \{v \mid \ell\}$
for $\rho = \mathrm{map}(\iota_L) \circ \mathrm{rankOneGLHom}(\chi_L)$. -/
theorem isPolarizedGlobalClauses_rankOne
    {E : Type*} [Field E] [NumberField E] [IsCMField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (χ_L : Field.absoluteGaloisGroup E →* Lˣ)
    (hcont : Continuous χ_L)
    (hcm : ∀ σ : Field.absoluteGaloisGroup E,
      χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) =
        (χ_L σ)⁻¹)
    (hfrob : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ β_w : AlgebraicClosure ℚ, i_inf β_w = (α w 0 : ℂ) ∧
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          (∀ σ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E), χ_L σ = 1) ∧
          ∀ σ : Field.absoluteGaloisGroup E,
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
            ((χ_L σ : L) : PadicAlgCl ℓ) = i_ℓ β_w) :
    let ρ : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ) :=
      (Matrix.GeneralLinearGroup.map L.val.toRingHom).comp (rankOneGLHom χ_L)
    Continuous (fun σ : Field.absoluteGaloisGroup E ↦
      (ρ σ : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ))) ∧
    (glLinearRep ρ).IsSemisimpleRepresentation ∧
    Nonempty ((glLinearRep (ρ.comp
        (TauCeti.absoluteGaloisGroupMapEquiv
          (IsCMField.complexConj E).toRingEquiv).toMonoidHom)).Equiv
      (Representation.tateTwist ℓ ((1 : ℕ) - 1 : ℤ) (glLinearRep ρ).dual)) ∧
    (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ Qw : (AlgebraicClosure ℚ)[X],
        Qw.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly (fun j : Fin 1 ↦
          ((Ideal.absNorm w.asIdeal : ℂ) ^ (((((1 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
          ∀ σ : Field.absoluteGaloisGroup E,
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
            (glLinearRep ρ σ).projectiveCharpolyRev = Qw.map i_ℓ) := by
  intro ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hval : (fun σ : Field.absoluteGaloisGroup E ↦
        (ρ σ : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) i j) =
        fun σ ↦ ((χ_L σ : L) : PadicAlgCl ℓ) := funext fun σ ↦ by
      simp [ρ, rankOneGLHom_apply]
    rw [hval]
    exact continuous_subtype_val.comp (Units.continuous_val.comp hcont)
  · refine ⟨fun W ↦ ?_⟩
    by_cases hW : W.toSubmodule = ⊥
    · have hWbot : W = ⊥ := Subrepresentation.ext hW
      exact hWbot ▸ ⟨⊤, isCompl_bot_top⟩
    · have htop : W = ⊤ := by
        rw [Subrepresentation.ext_iff]
        refine eq_top_iff.mpr fun v _ ↦ ?_
        obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
        have hu0' : u 0 ≠ 0 := fun h0 ↦ hu0 (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
        have hv : v = (v 0 * (u 0)⁻¹) • u := funext fun i ↦ by
          rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu0',
            mul_one]
        rw [hv]
        exact W.toSubmodule.smul_mem _ huW
      exact htop ▸ ⟨⊥, isCompl_top_bot⟩
  · let eEquiv : (Fin 1 → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ]
        Module.Dual (PadicAlgCl ℓ) (Fin 1 → PadicAlgCl ℓ) :=
      { toFun := fun v ↦
          { toFun := fun w ↦ v 0 * w 0
            map_add' := fun _ _ ↦ by simp; ring
            map_smul' := fun _ _ ↦ by simp; ring }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; ring
        invFun := fun f _ ↦ f (fun _ ↦ 1)
        left_inv := fun v ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
        right_inv := fun f ↦ LinearMap.ext fun w ↦ by
          have hw : w = w 0 • (fun _ : Fin 1 ↦ (1 : PadicAlgCl ℓ)) :=
            funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
          conv_rhs => rw [hw, map_smul]
          simp [mul_comm] }
    refine ⟨Representation.Equiv.mk eEquiv fun σ ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_⟩
    have hsub0 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.tateTwist_apply_apply, hsub0,
      TauCeti.cyclotomicCharacterPow_zero, MonoidHom.one_apply, Units.val_one, one_smul,
      Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    simp only [eEquiv, LinearMap.coe_mk, AddHom.coe_mk, glLinearRep_apply,
      MonoidHom.comp_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    change (ρ (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) :
        Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) 0 0 * v 0 * w 0 =
      v 0 * ((ρ σ⁻¹ : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) 0 0 * w 0)
    simp only [ρ, MonoidHom.comp_apply, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      rankOneGLHom_apply, hcm σ]
    rw [map_inv]
    ring
  · intro w hwS hwℓ
    obtain ⟨β_w, hβ_inf, hβ_frob⟩ := hfrob w hwS hwℓ
    refine ⟨1 - C β_w * X, ?_, fun Q _ _ ↦ ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩⟩
    · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one]
      have hexp0 : (((((1 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ) = 0 := by norm_num
      rw [hexp0, Complex.cpow_zero, one_mul, hβ_inf]
    · let σ' : Field.absoluteGaloisGroup E := σ
      change (Matrix.GeneralLinearGroup.map L.val.toRingHom) (rankOneGLHom χ_L σ') = 1
      have h1 : rankOneGLHom χ_L σ' = 1 := Units.ext <| Matrix.ext fun i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp only [rankOneGLHom_apply, Units.val_one, Matrix.one_apply_eq]
        exact congrArg Units.val ((hβ_frob Q).1 σ hσ)
      rw [h1, map_one]
    · rw [LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun (PadicAlgCl ℓ) (Fin 1))]
      have hmat : LinearMap.toMatrix (Pi.basisFun (PadicAlgCl ℓ) (Fin 1))
          (Pi.basisFun (PadicAlgCl ℓ) (Fin 1)) (glLinearRep ρ σ) =
          (ρ σ : Matrix (Fin 1) (Fin 1) (PadicAlgCl ℓ)) := by
        ext i j; simp [glLinearRep_apply, Matrix.mulVec_single]
      rw [hmat, Matrix.charpolyRev, Matrix.det_fin_one]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, ρ, MonoidHom.comp_apply, Matrix.GeneralLinearGroup.val_map_apply,
        rankOneGLHom_apply, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      change 1 - X * C (((χ_L σ : L) : PadicAlgCl ℓ)) = 1 - C (i_ℓ β_w) * X
      rw [(hβ_frob Q).2 σ hσ, mul_comm X]

end RankOneGlobalAndLocal


/-! ### 2. Local-Global Artin Reciprocity Evaluation and Rank-One Polarized Attachment -/

section LocalArtinAndAttachment

private def algClosureEquivPadic (ℓ : ℕ) [Fact ℓ.Prime] (F : Type*) [Field F]
    [Algebra ℚ_[ℓ] F] [Algebra F (PadicAlgCl ℓ)] [IsScalarTower ℚ_[ℓ] F (PadicAlgCl ℓ)] :
    AlgebraicClosure F ≃ₐ[F] PadicAlgCl ℓ :=
  let _ : Algebra.IsIntegral F (PadicAlgCl ℓ) := Algebra.IsIntegral.tower_top ℚ_[ℓ]
  let f : AlgebraicClosure F →ₐ[F] PadicAlgCl ℓ := IsAlgClosed.lift
  AlgEquiv.ofBijective f <| by
    let _ : Algebra (AlgebraicClosure F) (PadicAlgCl ℓ) := f.toRingHom.toAlgebra
    have _ : Algebra.IsIntegral (AlgebraicClosure F) (PadicAlgCl ℓ) :=
      Algebra.IsIntegral.tower_top F
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral


private lemma exists_galois_lift_padicAlgCl (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [Normal ℚ_[ℓ] L]
    (E_w : Type*) [Field E_w] [Algebra ℚ_[ℓ] E_w] [Algebra E_w L]
    [Algebra E_w (PadicAlgCl ℓ)] [IsScalarTower ℚ_[ℓ] E_w L]
    [IsScalarTower ℚ_[ℓ] E_w (PadicAlgCl ℓ)] [IsScalarTower E_w L (PadicAlgCl ℓ)]
    (φ : L →ₐ[E_w] PadicAlgCl ℓ) :
    ∃ δ : Gal(L / E_w), ∀ y : L, ((δ y : L) : PadicAlgCl ℓ) = φ y := by
  have hφ_q : ∀ c : ℚ_[ℓ], φ (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c :=
    fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w L, φ.commutes,
      IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w (PadicAlgCl ℓ)]
  obtain ⟨h_aut, hh_aut⟩ := MulAction.exists_smul_eq (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)
    L.val { φ.toRingHom with commutes' := hφ_q }
  let δ₀ : Gal(L / ℚ_[ℓ]) := h_aut.restrictNormal L
  refine ⟨{ δ₀.toRingEquiv with
    commutes' := fun z ↦ L.val.injective <| by
      change algebraMap L (PadicAlgCl ℓ) (δ₀ (algebraMap E_w L z)) =
        algebraMap L (PadicAlgCl ℓ) (algebraMap E_w L z)
      rw [h_aut.restrictNormal_commutes L (algebraMap E_w L z)]
      have h1 : h_aut (L.val (algebraMap E_w L z)) = φ (algebraMap E_w L z) :=
        DFunLike.congr_fun hh_aut (algebraMap E_w L z)
      exact h1.trans ((φ.commutes z).trans
        (IsScalarTower.algebraMap_apply E_w L (PadicAlgCl ℓ) z)) },
    fun y ↦ by
      change algebraMap L (PadicAlgCl ℓ) (δ₀ y) = φ y
      rw [h_aut.restrictNormal_commutes L y]
      exact DFunLike.congr_fun hh_aut y⟩



private def adicCompletionTransport {E : Type*} [Field E] [NumberField E]
    {w₁ w₂ : HeightOneSpectrum (𝓞 E)} (h : w₁ = w₂) :
    w₁.adicCompletion E ≃+* w₂.adicCompletion E := by
  subst h; exact RingEquiv.refl _

private lemma continuous_adicCompletionTransport {E : Type*} [Field E] [NumberField E]
    {w₁ w₂ : HeightOneSpectrum (𝓞 E)} (h : w₁ = w₂) :
    Continuous (adicCompletionTransport h) := by
  subst h; exact continuous_id

private lemma adicCompletionTransport_algebraMap {E : Type*} [Field E] [NumberField E]
    {w₁ w₂ : HeightOneSpectrum (𝓞 E)} (h : w₁ = w₂) (x : E) :
    adicCompletionTransport h (algebraMap E (w₁.adicCompletion E) x) =
      algebraMap E (w₂.adicCompletion E) x := by
  subst h; rfl

private lemma adicCompletionTransport_ideleFiniteCoord {E : Type*} [Field E]
    [NumberField E] {w₁ w₂ : HeightOneSpectrum (𝓞 E)} (h : w₁ = w₂)
    (x : (w₁.adicCompletion E)ˣ) :
    Units.map (adicCompletionTransport h).toRingHom.toMonoidHom x =
      w₂.ideleFiniteCoord (IdeleGroup.ofAdicCompletion (𝓞 E) E w₁ x) := by
  subst h
  simp [adicCompletionTransport, HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]

private lemma local_galois_fiber_prod
    {E : Type} [Field E] [NumberField E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L] [IsGalois ℚ_[ℓ] L]
    (hemb_L : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), i_ℓ (σ₀ x) ∈ L)
    (τ₀ : E →+* AlgebraicClosure ℚ)
    (j_ℚℓ : ℚ_[ℓ] →+* (placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀)).adicCompletion E)
    (hκj : ∀ c : ℚ_[ℓ],
      completionHomToCoeffField ℓ L (i_ℓ.comp τ₀) (hemb_L τ₀) (j_ℚℓ c) =
        algebraMap ℚ_[ℓ] L c)
    (hFD_EwL :
      let _ := (completionHomToCoeffField ℓ L (i_ℓ.comp τ₀) (hemb_L τ₀)).toAlgebra
      FiniteDimensional ((placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀)).adicCompletion E) L)
    (hcont_j : Continuous j_ℚℓ)
    (hcont_alg : @Continuous ℚ_[ℓ] L _ (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)
      (algebraMap ℚ_[ℓ] L))
    (embOfGal : Gal(L / ℚ_[ℓ]) → (E →+* AlgebraicClosure ℚ))
    (hembOfGal_spec : ∀ (γ : Gal(L / ℚ_[ℓ])) (x : E),
      i_ℓ (embOfGal γ x) =
        ((γ (completionHomToCoeffField ℓ L (i_ℓ.comp τ₀) (hemb_L τ₀)
          (algebraMap E ((placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀)).adicCompletion E) x)) : L) :
          PadicAlgCl ℓ))
    (u_L : Lˣ) :
    let w₀ := placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀)
    let _ := (completionHomToCoeffField ℓ L (i_ℓ.comp τ₀) (hemb_L τ₀)).toAlgebra
    ∏ σ₀ : E →+* AlgebraicClosure ℚ,
        (Units.map (completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀)).toMonoidHom
          ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord
            (IdeleGroup.ofAdicCompletion (𝓞 E) E w₀
              (Algebra.normUnits (w₀.adicCompletion E) u_L)))) ^
          (-a (i_inf.comp σ₀) 0) =
      ∏ γ : Gal(L / ℚ_[ℓ]),
        (Units.map (γ : L →+* L).toMonoidHom u_L) ^
          (-a (i_inf.comp (embOfGal γ)) 0) := by
  classical
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let tL := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have htL : tL = instTopologicalSpaceSubtype := algebraicExtensionTopology_eq_subtype ℓ L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
  let w₀ := placeAboveOfEmbedding ℓ τ_ℓ
  let E_w := w₀.adicCompletion E
  let wOf : (E →+* AlgebraicClosure ℚ) → HeightOneSpectrum (𝓞 E) :=
    fun σ₀ ↦ placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)
  let κOf : ∀ σ₀ : E →+* AlgebraicClosure ℚ, (wOf σ₀).adicCompletion E →+* L :=
    fun σ₀ ↦ completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀)
  let κ₀ : E_w →+* L := κOf τ₀
  let _ : Algebra ℚ_[ℓ] E_w := j_ℚℓ.toAlgebra
  let _ : Algebra E_w L := κ₀.toAlgebra
  have _ : IsScalarTower ℚ_[ℓ] E_w L := IsScalarTower.of_algebraMap_eq fun c ↦ (hκj c).symm
  have _ : FiniteDimensional E_w L := hFD_EwL
  have _ : FiniteDimensional ℚ_[ℓ] E_w := FiniteDimensional.left ℚ_[ℓ] E_w L
  have _ : IsGalois E_w L := IsGalois.tower_top_of_isGalois ℚ_[ℓ] E_w L
  let _ : Algebra E_w (PadicAlgCl ℓ) := (L.val.toRingHom.comp κ₀).toAlgebra
  have _ : IsScalarTower ℚ_[ℓ] E_w (PadicAlgCl ℓ) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c = L.val (κ₀ (j_ℚℓ c))
    rw [hκj c]; rfl
  have _ : IsScalarTower E_w L (PadicAlgCl ℓ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let std_L_Padic : L →ₐ[E_w] PadicAlgCl ℓ := { L.val.toRingHom with commutes' := fun _ ↦ rfl }
  have hκ₀_cont : Continuous κ₀ := by
    rw [htL]
    exact continuous_completionHomToCoeffField ℓ L τ_ℓ (hemb_L τ₀)
  let x_norm : E_wˣ := Algebra.normUnits E_w u_L
  let resGal : Gal(L / ℚ_[ℓ]) → (E_w →ₐ[ℚ_[ℓ]] L) :=
    fun γ ↦ γ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[ℓ] E_w L)
  have hres_surj : Function.Surjective resGal := fun ψ ↦ by
    let ψ_padic : E_w →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := L.val.comp ψ
    obtain ⟨g_aut, hg_aut⟩ := MulAction.exists_smul_eq
      (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (IsScalarTower.toAlgHom ℚ_[ℓ] E_w (PadicAlgCl ℓ))
      ψ_padic
    let γ : Gal(L / ℚ_[ℓ]) := g_aut.restrictNormal L
    refine ⟨γ, AlgHom.ext fun z ↦ L.val.injective ?_⟩
    change algebraMap L (PadicAlgCl ℓ) ((g_aut.restrictNormal L) (κ₀ z)) = ψ_padic z
    rw [g_aut.restrictNormal_commutes L (κ₀ z), ← hg_aut]
    rfl
  have hemb_depends : ∀ γ₁ γ₂ : Gal(L / ℚ_[ℓ]), resGal γ₁ = resGal γ₂ →
      embOfGal γ₁ = embOfGal γ₂ := fun γ₁ γ₂ h ↦
    RingHom.ext fun x ↦ i_ℓ.injective <| by
      rw [hembOfGal_spec γ₁ x, hembOfGal_spec γ₂ x]
      have hz : γ₁ (κ₀ (algebraMap E E_w x)) = γ₂ (κ₀ (algebraMap E E_w x)) :=
        DFunLike.congr_fun h (algebraMap E E_w x)
      exact congrArg L.val hz
  choose liftGal hliftGal using hres_surj
  have hnorm_aut : κ₀ (Algebra.norm E_w (u_L : L)) = ∏ δ : Gal(L / E_w), δ (u_L : L) := by
    apply L.val.injective
    change algebraMap E_w (PadicAlgCl ℓ) (Algebra.norm E_w (u_L : L)) =
      L.val (∏ δ : Gal(L / E_w), δ (u_L : L))
    rw [Algebra.norm_eq_prod_embeddings E_w (PadicAlgCl ℓ) (u_L : L), map_prod]
    symm
    refine Finset.prod_bij (fun δ _ ↦ std_L_Padic.comp δ.toAlgHom)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun δ₁ _ δ₂ _ h ↦ AlgEquiv.ext fun y ↦ L.val.injective (DFunLike.congr_fun h y))
      (fun φ _ ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨δ, hδ⟩ := exists_galois_lift_padicAlgCl ℓ L E_w φ
    exact ⟨δ, Finset.mem_univ _, AlgHom.ext hδ⟩
  have hfiber_prod : ∀ ψ : E_w →ₐ[ℚ_[ℓ]] L,
      (∏ γ ∈ Finset.univ.filter (fun γ : Gal(L / ℚ_[ℓ]) ↦ resGal γ = ψ),
        Units.map (γ : L →+* L).toMonoidHom u_L ^ (-a (i_inf.comp (embOfGal γ)) 0)) =
      Units.map ψ.toRingHom.toMonoidHom x_norm ^ (-a (i_inf.comp (embOfGal (liftGal ψ))) 0) := by
    intro ψ
    have hexp_eq : ∀ γ ∈ Finset.univ.filter (fun γ : Gal(L / ℚ_[ℓ]) ↦ resGal γ = ψ),
        embOfGal γ = embOfGal (liftGal ψ) := fun γ hγ ↦
      hemb_depends γ (liftGal ψ) ((Finset.mem_filter.mp hγ).2.trans (hliftGal ψ).symm)
    calc
      (∏ γ ∈ Finset.univ.filter (fun γ : Gal(L / ℚ_[ℓ]) ↦ resGal γ = ψ),
          Units.map (γ : L →+* L).toMonoidHom u_L ^ (-a (i_inf.comp (embOfGal γ)) 0))
        = (∏ γ ∈ Finset.univ.filter (fun γ : Gal(L / ℚ_[ℓ]) ↦ resGal γ = ψ),
            Units.map (γ : L →+* L).toMonoidHom u_L) ^
            (-a (i_inf.comp (embOfGal (liftGal ψ))) 0) := by
          rw [← Finset.prod_zpow]
          exact Finset.prod_congr rfl fun γ hγ ↦ by rw [hexp_eq γ hγ]
      _ = Units.map ψ.toRingHom.toMonoidHom x_norm ^
            (-a (i_inf.comp (embOfGal (liftGal ψ))) 0) := by
          congr 1; apply Units.ext; apply Subtype.ext
          rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
            show (x_norm : E_w) = Algebra.norm E_w (u_L : L) from Algebra.coe_normUnits E_w u_L]
          change L.val (Units.coeHom L (∏ γ ∈ _, _)) =
            (ψ (Algebra.norm E_w (u_L : L)) : PadicAlgCl ℓ)
          rw [map_prod, map_prod]
          have hψ_eq : (ψ (Algebra.norm E_w (u_L : L)) : PadicAlgCl ℓ) =
              ((liftGal ψ) (κ₀ (Algebra.norm E_w (u_L : L))) : PadicAlgCl ℓ) := by
            have h1 := DFunLike.congr_fun (hliftGal ψ) (Algebra.norm E_w (u_L : L))
            exact congrArg L.val h1.symm
          rw [hψ_eq, hnorm_aut, map_prod]
          change _ = L.val (∏ δ : Gal(L / E_w), (liftGal ψ) (δ (u_L : L)))
          rw [map_prod]
          symm
          let liftOf : Gal(L / E_w) → Gal(L / ℚ_[ℓ]) := fun δ ↦
            (liftGal ψ) * { δ.toRingEquiv with
              commutes' := fun c ↦ by
                rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w L]
                exact δ.commutes (j_ℚℓ c) }
          have hliftOf_apply : ∀ (δ : Gal(L / E_w)) (y : L), liftOf δ y = (liftGal ψ) (δ y) :=
            fun _ _ ↦ rfl
          refine Finset.prod_bij (fun (δ : Gal(L / E_w)) _ ↦ liftOf δ)
            (fun δ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, AlgHom.ext fun z ↦ by
              change liftOf δ (κ₀ z) = ψ z
              rw [hliftOf_apply]
              change (liftGal ψ) (δ (algebraMap E_w L z)) = ψ z
              rw [δ.commutes z]
              exact DFunLike.congr_fun (hliftGal ψ) z⟩)
            (fun δ₁ _ δ₂ _ h ↦ AlgEquiv.ext fun y ↦ (liftGal ψ).injective (by
              simpa only [hliftOf_apply] using AlgEquiv.congr_fun h y))
            (fun γ hγ ↦ ?_)
            (fun _ _ ↦ rfl)
          have hγ_res : resGal γ = ψ := (Finset.mem_filter.mp hγ).2
          let δ₀ : Gal(L / ℚ_[ℓ]) := (liftGal ψ)⁻¹ * γ
          let δ : Gal(L / E_w) :=
            { δ₀.toRingEquiv with
              commutes' := fun z ↦ (liftGal ψ).injective <| by
                change (liftGal ψ) (((liftGal ψ)⁻¹ * γ) (κ₀ z)) = (liftGal ψ) (κ₀ z)
                rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
                exact (DFunLike.congr_fun hγ_res z).trans
                  (DFunLike.congr_fun (hliftGal ψ) z).symm }
          exact ⟨δ, Finset.mem_univ _, mul_inv_cancel_left (liftGal ψ) γ⟩
  dsimp only
  rw [← Finset.prod_fiberwise_of_maps_to (g := resGal)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun γ ↦ Units.map (γ : L →+* L).toMonoidHom u_L ^ (-a (i_inf.comp (embOfGal γ)) 0))]
  rw [Finset.prod_congr rfl fun ψ _ ↦ hfiber_prod ψ]
  rw [← Finset.prod_subset (s₁ := Finset.univ.filter fun σ₀ : E →+* AlgebraicClosure ℚ ↦
      wOf σ₀ = w₀) (Finset.subset_univ _) fun σ₀ _ hnot ↦ by
    have hne : placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀) ≠ w₀ :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne _ hne, map_one, _root_.one_zpow]]
  have hnorm_gal : ∀ (γ : Gal(L / ℚ_[ℓ])) (y : L),
      ‖((γ y : L) : PadicAlgCl ℓ)‖ = ‖(y : PadicAlgCl ℓ)‖ := fun γ y ↦ by
    obtain ⟨g_aut, hg_aut⟩ := MulAction.exists_smul_eq
      (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) L.val (L.val.comp γ.toAlgHom)
    have h1 : g_aut (y : PadicAlgCl ℓ) = ((γ y : L) : PadicAlgCl ℓ) :=
      DFunLike.congr_fun hg_aut y
    rw [← h1, AlgEquiv.norm_apply]
  have hcont_gal : ∀ γ : Gal(L / ℚ_[ℓ]), Continuous (γ : L → L) := fun γ ↦ by
    rw [htL]
    refine Isometry.continuous fun x y ↦ ?_
    rw [edist_dist, edist_dist]
    congr 1
    change ‖L.val (γ x) - L.val (γ y)‖ = ‖L.val x - L.val y‖
    rw [← map_sub L.val, ← map_sub]
    change ‖((γ (x - y) : L) : PadicAlgCl ℓ)‖ = ‖L.val x - L.val y‖
    rw [hnorm_gal γ (x - y)]
    change ‖L.val (x - y)‖ = ‖L.val x - L.val y‖
    rw [map_sub L.val]
  let toAlg : ∀ σ₀ : E →+* AlgebraicClosure ℚ, wOf σ₀ = w₀ → (E_w →ₐ[ℚ_[ℓ]] L) :=
    fun σ₀ hw_eq ↦
      let κ_σ : E_w →+* L := (κOf σ₀).comp (adicCompletionTransport hw_eq.symm).toRingHom
      have hcont_σ : Continuous κ_σ := by
        rw [htL]
        change @Continuous E_w L _ instTopologicalSpaceSubtype
          ((completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀)) ∘
            (adicCompletionTransport hw_eq.symm))
        exact @Continuous.comp _ _ L _ _ instTopologicalSpaceSubtype _ _
          (continuous_completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀))
          (continuous_adicCompletionTransport hw_eq.symm)
      have hq_σ : ∀ c : ℚ_[ℓ], κ_σ (j_ℚℓ c) = algebraMap ℚ_[ℓ] L c := by
        have h_eq : (κ_σ.comp j_ℚℓ : ℚ_[ℓ] → L) = algebraMap ℚ_[ℓ] L :=
          DenseRange.equalizer (Padic.denseRange_ratCast (p := ℓ)) (hcont_σ.comp hcont_j)
            hcont_alg (funext fun q ↦ by simp)
        exact congrFun h_eq
      { κ_σ with commutes' := hq_σ }
  have htoAlg_alg : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (hw_eq : wOf σ₀ = w₀) (x : E),
      ((toAlg σ₀ hw_eq (algebraMap E E_w x) : L) : PadicAlgCl ℓ) = i_ℓ (σ₀ x) := by
    intro σ₀ hw_eq x
    change ((κOf σ₀ (adicCompletionTransport hw_eq.symm (algebraMap E E_w x)) : L) :
      PadicAlgCl ℓ) = i_ℓ (σ₀ x)
    rw [adicCompletionTransport_algebraMap]
    exact completionHomToCoeffField_algebraMap ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀) x
  refine Finset.prod_bij (fun σ₀ hσ₀ ↦ toAlg σ₀ (Finset.mem_filter.mp hσ₀).2)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ hσ₁ σ₂ hσ₂ h_eq ↦ RingHom.ext fun x ↦ i_ℓ.injective <| by
      rw [← htoAlg_alg σ₁ (Finset.mem_filter.mp hσ₁).2 x,
        ← htoAlg_alg σ₂ (Finset.mem_filter.mp hσ₂).2 x, h_eq])
    (fun ψ _ ↦ ?_)
    (fun σ₀ hσ₀ ↦ ?_)
  · let σ₀ := embOfGal (liftGal ψ)
    have hψ_eq : ∀ z : E_w, ψ z = (liftGal ψ) (κ₀ z) := fun z ↦
      (DFunLike.congr_fun (hliftGal ψ) z).symm
    have hw_eq : wOf σ₀ = w₀ := by
      apply HeightOneSpectrum.ext
      ext x
      rw [mem_placeAboveOfEmbedding_iff, mem_placeAboveOfEmbedding_iff]
      change ‖i_ℓ (σ₀ (x : E))‖ < 1 ↔ ‖i_ℓ (τ₀ (x : E))‖ < 1
      rw [hembOfGal_spec (liftGal ψ) (x : E), hnorm_gal (liftGal ψ),
        completionHomToCoeffField_algebraMap ℓ L τ_ℓ (hemb_L τ₀) (x : E)]
      rfl
    refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩, ?_⟩
    apply AlgHom.ext
    have hcont_l : Continuous (toAlg σ₀ hw_eq) := by
      rw [htL]
      change @Continuous E_w L _ instTopologicalSpaceSubtype
        ((completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀)) ∘
          (adicCompletionTransport hw_eq.symm))
      exact @Continuous.comp _ _ L _ _ instTopologicalSpaceSubtype _ _
        (continuous_completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) (hemb_L σ₀))
        (continuous_adicCompletionTransport hw_eq.symm)
    have hcont_r : Continuous ψ := by
      have : (ψ : E_w → L) = (liftGal ψ) ∘ κ₀ := funext hψ_eq
      rw [this]
      exact (hcont_gal (liftGal ψ)).comp hκ₀_cont
    have hdense_Ew : DenseRange ((HeightOneSpectrum.adicCompletion.equiv E w₀).symm ∘
        UniformSpace.Completion.coe' (α := WithVal (w₀.valuation E))) :=
      (RingEquiv.surjective (HeightOneSpectrum.adicCompletion.equiv E w₀).symm).denseRange.comp
        (UniformSpace.Completion.denseRange_coe (α := WithVal (w₀.valuation E)))
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion E w₀)
    exact congrFun (DenseRange.equalizer hdense_Ew hcont_l hcont_r (funext fun x ↦ by
      have halg : ((HeightOneSpectrum.adicCompletion.equiv E w₀).symm ∘
          UniformSpace.Completion.coe' (α := WithVal (w₀.valuation E))) x =
          algebraMap E E_w (WithVal.equiv (w₀.valuation E) x) := by
        apply HeightOneSpectrum.adicCompletion.ext
        rw [HeightOneSpectrum.algebraMap_adicCompletion_toCompletion]
        change (x : (w₀.valuation E).Completion) =
          (((WithVal.equiv (w₀.valuation E)).symm (WithVal.equiv (w₀.valuation E) x) :
            WithVal (w₀.valuation E)) : (w₀.valuation E).Completion)
        rw [RingEquiv.symm_apply_apply]
      change toAlg σ₀ hw_eq _ = ψ _
      rw [halg]
      exact Subtype.ext (by
        rw [htoAlg_alg σ₀ hw_eq _, hembOfGal_spec (liftGal ψ) _, ← hψ_eq])))
  · have hw_eq : wOf σ₀ = w₀ := (Finset.mem_filter.mp hσ₀).2
    have hemb_eq : embOfGal (liftGal (toAlg σ₀ hw_eq)) = σ₀ :=
      RingHom.ext fun x ↦ i_ℓ.injective <| by
      rw [hembOfGal_spec (liftGal (toAlg σ₀ hw_eq)) x]
      have h1 := DFunLike.congr_fun (hliftGal (toAlg σ₀ hw_eq)) (algebraMap E E_w x)
      exact (congrArg L.val h1).trans (htoAlg_alg σ₀ hw_eq x)
    rw [hemb_eq]
    congr 1
    rw [← adicCompletionTransport_ideleFiniteCoord hw_eq.symm x_norm]
    exact Units.ext (by
      change (κOf σ₀) ((adicCompletionTransport hw_eq.symm) (x_norm : E_w)) =
        (toAlg σ₀ hw_eq) (x_norm : E_w)
      rfl)

private lemma rayClass_local_artin_eval
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    (a : (E →+* ℂ) → Fin 1 → ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (𝔣 : Modulus E) (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo 𝔣 →* Mˣ)
    (ψ_ℓ : IdeleClassGroup (𝓞 E) E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (kSeq : ℕ → ℕ)
    (χ_L : Field.absoluteGaloisGroup E →* (avatarCoeffField ℓ M i_ℓ)ˣ)
    (hψ_congr : ∀ z : IdeleGroup (𝓞 E) E, ∀ hz : z ∈ ideleCongrOneSubgroup 𝔣,
      ψ_ℓ z = Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          (Units.map (completionHomToCoeffField ℓ (avatarCoeffField ℓ M i_ℓ) (i_ℓ.comp σ₀)
            (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
            ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z)) ^
            (-a (i_inf.comp σ₀) 0))
    (hχ_mod : ∀ (m : ℕ) (c : IdeleClassGroup (𝓞 E) E) (σ : Field.absoluteGaloisGroup E),
      IsRayClassArtinCompat (powerModulus 𝔣 ℓ (kSeq m)) c σ →
        let _ := algebraicExtensionValuativeRel ℚ_[ℓ] (avatarCoeffField ℓ M i_ℓ)
        let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] (avatarCoeffField ℓ M i_ℓ)
        have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] (avatarCoeffField ℓ M i_ℓ)
        χ_L σ * (ψ_ℓ c)⁻¹ ∈ unitFiltration (avatarCoeffField ℓ M i_ℓ) m)
    (τ₀ : E →+* AlgebraicClosure ℚ)
    (hw₀_𝔣 : placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀) ∉ 𝔣.support)
    (ext_τ : let _ := (i_ℓ.comp τ₀).toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    let L := avatarCoeffField ℓ M i_ℓ
    let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    ∃ (embOfGal : Gal(L / ℚ_[ℓ]) → (E →+* AlgebraicClosure ℚ))
      (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ),
      embOfGal 1 = τ₀ ∧
      ∀ (u_L : Lˣ), u_L ∈ unitFiltration L 0 →
        ∀ (τ_L : Field.absoluteGaloisGroup L),
          (τ_L : Field.absoluteGaloisGroupAbelianization L) = artinMap L u_L →
          ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ])
            (hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ),
            (∀ z : AlgebraicClosure L, e_L ((galEquiv τ_L) z) = (galEquiv g) (e_L z)) →
            χ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
              ∏ γ : Gal(L / ℚ_[ℓ]),
                (Units.map (γ : L →+* L).toMonoidHom u_L) ^
                  (-a (i_inf.comp (embOfGal γ)) 0) := by
  classical
  let L := avatarCoeffField ℓ M i_ℓ
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let tL := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have htL : tL = instTopologicalSpaceSubtype := algebraicExtensionTopology_eq_subtype ℓ L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  let wOf : (E →+* AlgebraicClosure ℚ) → HeightOneSpectrum (𝓞 E) :=
    fun σ₀ ↦ placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)
  let κOf : ∀ σ₀ : E →+* AlgebraicClosure ℚ, (wOf σ₀).adicCompletion E →+* L :=
    fun σ₀ ↦ completionHomToCoeffField ℓ L (i_ℓ.comp σ₀)
      (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)
  let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
  let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
  let w₀ := placeAboveOfEmbedding ℓ τ_ℓ
  let E_w := w₀.adicCompletion E
  have _ : Finite (𝓞 E ⧸ w₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w₀.ne_bot
  let κ₀ : E_w →+* L := κOf τ₀
  have hκ₀_cont : Continuous κ₀ := by
    rw [htL]
    exact continuous_completionHomToCoeffField ℓ L τ_ℓ _
  let e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ := algClosureEquivPadic ℓ L
  have hex_embOfGal : ∀ γ : Gal(L / ℚ_[ℓ]),
      ∃! σ₀ : E →+* AlgebraicClosure ℚ,
        ∀ x : E, i_ℓ (σ₀ x) = ((γ (κ₀ (algebraMap E E_w x)) : L) : PadicAlgCl ℓ) := by
    intro γ
    let ι_γ : E →+* PadicAlgCl ℓ :=
      L.val.toRingHom.comp ((γ : L →+* L).comp (κ₀.comp (algebraMap E E_w)))
    have halg_img : ∀ x : E, ∃! y : AlgebraicClosure ℚ, i_ℓ y = ι_γ x := fun x ↦ by
      have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      let P : ℚ[X] := minpoly ℚ x
      let Q : (AlgebraicClosure ℚ)[X] := P.map (algebraMap ℚ (AlgebraicClosure ℚ))
      have hQ_prod : Q = (Q.roots.map fun r ↦ X - C r).prod :=
        (IsAlgClosed.splits Q).eq_prod_roots_of_monic (minpoly.monic hx_int |>.map _)
      have heval0 : Polynomial.eval (ι_γ x) (Q.map i_ℓ) = 0 := by
        rw [Polynomial.map_map, RingHom.ext_rat (i_ℓ.comp _) (algebraMap ℚ (PadicAlgCl ℓ)),
          Polynomial.eval_map, ← Polynomial.aeval_def,
          show ι_γ x = (ι_γ.toRatAlgHom) x from rfl, aeval_algHom_apply, minpoly.aeval, map_zero]
      rw [hQ_prod, Polynomial.map_multiset_prod, Multiset.map_map,
        Polynomial.eval_multiset_prod] at heval0
      obtain ⟨q, hq_mem, hq_eval⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval0)
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hq_mem
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        eval_sub, eval_X, eval_C] at hq_eval
      exact ⟨y, (sub_eq_zero.mp hq_eval).symm, fun y' hy' ↦
        i_ℓ.injective (hy'.trans (sub_eq_zero.mp hq_eval))⟩
    choose f_γ hf_γ hf_uniq using halg_img
    let σ₀ : E →+* AlgebraicClosure ℚ :=
      { toFun := f_γ
        map_one' := i_ℓ.injective ((hf_γ 1).trans (by simp [ι_γ]))
        map_mul' := fun x y ↦ i_ℓ.injective ((hf_γ (x * y)).trans
          (by rw [map_mul, map_mul, hf_γ, hf_γ]))
        map_zero' := i_ℓ.injective ((hf_γ 0).trans (by simp [ι_γ]))
        map_add' := fun x y ↦ i_ℓ.injective ((hf_γ (x + y)).trans
          (by rw [map_add, map_add, hf_γ, hf_γ])) }
    exact ⟨σ₀, hf_γ, fun σ' hσ' ↦ RingHom.ext fun x ↦ hf_uniq x (σ' x) (hσ' x)⟩
  let embOfGal : Gal(L / ℚ_[ℓ]) → (E →+* AlgebraicClosure ℚ) := fun γ ↦ (hex_embOfGal γ).choose
  have hembOfGal_spec : ∀ (γ : Gal(L / ℚ_[ℓ])) (x : E),
      i_ℓ (embOfGal γ x) = ((γ (κ₀ (algebraMap E E_w x)) : L) : PadicAlgCl ℓ) :=
    fun γ x ↦ (hex_embOfGal γ).choose_spec.1 x
  have hembOfGal_one : embOfGal 1 = τ₀ :=
    ((hex_embOfGal 1).choose_spec.2 τ₀ fun x ↦ by
      simp only [AlgEquiv.one_apply]
      exact (completionHomToCoeffField_algebraMap ℓ L τ_ℓ _ x).symm).symm
  refine ⟨embOfGal, e_L, hembOfGal_one, fun u_L hu_L τ_L hτ_L g hg hg_comm ↦ ?_⟩
  have h_iso : @IsUniformInducing E_w L _ instUniformSpaceSubtype κ₀ := by
    have hnhds_zero : Filter.comap κ₀ (𝓝 (0 : L)) = 𝓝 (0 : E_w) := by
      rw [Filter.ext_iff]
      intro s
      rw [Filter.mem_comap, (IsValuativeTopology.hasBasis_nhds_zero E_w).mem_iff]
      constructor
      · rintro ⟨t, ht, hts⟩
        obtain ⟨γ_L, -, hγ_L⟩ := (IsValuativeTopology.hasBasis_nhds_zero L).mem_iff.mp ht
        obtain ⟨π_w, hπ_w⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[E_w])
        have hπ_lt : valuation L (κ₀ (π_w : E_w)) < 1 := by
          have hlt1 : valuation E_w (π_w : E_w) < 1 :=
            Valuation.integer.v_irreducible_lt_one (v := valuation E_w) hπ_w
          rw [← map_one (valuation E_w), ← not_le, ← (valuation E_w).vle_iff_le,
            ← κ₀.map_vle_map_iff_of_continuous hκ₀_cont, map_one, (valuation L).vle_iff_le,
            not_le] at hlt1
          exact hlt1
        obtain ⟨n, hn⟩ := exists_pow_lt₀ hπ_lt γ_L
        have hpow_ne : valuation E_w ((π_w : E_w) ^ n) ≠ 0 := by
          rw [map_pow]
          exact pow_ne_zero n (by simpa using hπ_w.ne_zero)
        refine ⟨Units.mk0 _ hpow_ne, trivial, fun z hz ↦ hts (hγ_L ?_)⟩
        have hz_le : valuation E_w z ≤ valuation E_w ((π_w : E_w) ^ n) := le_of_lt hz
        rw [← (valuation E_w).vle_iff_le, ← κ₀.map_vle_map_iff_of_continuous hκ₀_cont,
          map_pow, (valuation L).vle_iff_le, map_pow] at hz_le
        exact hz_le.trans_lt hn
      · rintro ⟨γ_v, -, hγ_v⟩
        obtain ⟨a_v, ha_v⟩ := valuation_surjective (γ_v : ValueGroupWithZero E_w)
        have ha_ne : a_v ≠ 0 := by
          rintro rfl
          exact Units.ne_zero γ_v (ha_v.symm.trans (map_zero _))
        have hfa_ne : valuation L (κ₀ a_v) ≠ 0 := by
          simpa using κ₀.injective.ne ha_ne
        refine ⟨{y : L | valuation L y < valuation L (κ₀ a_v)},
          (IsValuativeTopology.hasBasis_nhds_zero L).mem_of_mem (i := Units.mk0 _ hfa_ne)
            trivial, fun z hz ↦ hγ_v ?_⟩
        change valuation E_w z < (γ_v : ValueGroupWithZero E_w)
        rw [← ha_v, ← not_le, ← (valuation E_w).vle_iff_le,
          ← κ₀.map_vle_map_iff_of_continuous hκ₀_cont, (valuation L).vle_iff_le, not_le]
        exact hz
    have hnhds_sub : Filter.comap κ₀ (@nhds L instTopologicalSpaceSubtype 0) = 𝓝 (0 : E_w) := by
      have htop : algebraicExtensionNormedFieldTopology ℚ_[ℓ] L = instTopologicalSpaceSubtype :=
        algebraicExtensionTopology_eq_subtype ℓ L
      rw [← htop]
      exact hnhds_zero
    refine @IsUniformInducing.mk E_w L _ instUniformSpaceSubtype κ₀ ?_
    rw [@uniformity_eq_comap_nhds_zero L instUniformSpaceSubtype _ _,
      uniformity_eq_comap_nhds_zero, Filter.comap_comap]
    have hcomp : (fun p : L × L ↦ p.2 - p.1) ∘ (fun p : E_w × E_w ↦ (κ₀ p.1, κ₀ p.2)) =
        κ₀ ∘ fun p : E_w × E_w ↦ p.2 - p.1 := funext fun p ↦ (map_sub κ₀ p.2 p.1).symm
    rw [hcomp, ← Filter.comap_comap, hnhds_sub]
  have hκ₀_closed : @IsClosed L (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)
      (κ₀.fieldRange : Set L) := by
    rw [algebraicExtensionTopology_eq_subtype ℓ L]
    exact @IsComplete.isClosed L instUniformSpaceSubtype _ _
      (@IsUniformInducing.isComplete_range E_w L _ instUniformSpaceSubtype κ₀ _ h_iso)
  have hcont_alg_sub : @Continuous ℚ_[ℓ] L _ instTopologicalSpaceSubtype (algebraMap ℚ_[ℓ] L) := by
    refine Continuous.subtype_mk ?_ _
    have hsmul : (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) : ℚ_[ℓ] → PadicAlgCl ℓ) =
        fun c : ℚ_[ℓ] ↦ c • (1 : PadicAlgCl ℓ) := funext fun c ↦ by
      rw [Algebra.smul_def, mul_one]
    rw [hsmul]
    exact Continuous.smul (f := fun c : ℚ_[ℓ] ↦ c) (g := fun _ ↦ (1 : PadicAlgCl ℓ))
      continuous_id continuous_const
  have hcont_alg : @Continuous ℚ_[ℓ] L _ (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)
      (algebraMap ℚ_[ℓ] L) := by
    rw [algebraicExtensionTopology_eq_subtype ℓ L]
    exact hcont_alg_sub
  have h_qell_mem : ∀ c : ℚ_[ℓ], algebraMap ℚ_[ℓ] L c ∈ κ₀.fieldRange := by
    have hclosed_pre : IsClosed ((algebraMap ℚ_[ℓ] L) ⁻¹' (κ₀.fieldRange : Set L)) :=
      hκ₀_closed.preimage hcont_alg
    refine fun c ↦ closure_minimal ?_ hclosed_pre (Padic.denseRange_ratCast (p := ℓ) c)
    rintro _ ⟨q, rfl⟩
    exact ⟨algebraMap ℚ E_w q, by simp⟩
  let K₀ : IntermediateField ℚ_[ℓ] L :=
    { κ₀.fieldRange with algebraMap_mem' := h_qell_mem }
  let e_K₀ : E_w ≃+* K₀ := κ₀.rangeRestrictFieldEquiv
  let j_ℚℓ : ℚ_[ℓ] →+* E_w := e_K₀.symm.toRingHom.comp (algebraMap ℚ_[ℓ] K₀)
  let _ : Algebra ℚ_[ℓ] E_w := j_ℚℓ.toAlgebra
  let _ : Algebra E_w L := κ₀.toAlgebra
  have h_tower : IsScalarTower ℚ_[ℓ] E_w L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℚ_[ℓ] L c = κ₀ (e_K₀.symm (algebraMap ℚ_[ℓ] K₀ c))
    have h_app : κ₀ (e_K₀.symm (algebraMap ℚ_[ℓ] K₀ c)) =
        ((e_K₀ (e_K₀.symm (algebraMap ℚ_[ℓ] K₀ c)) : K₀) : L) := rfl
    rw [h_app, e_K₀.apply_symm_apply]; rfl
  have _ : FiniteDimensional K₀ L := FiniteDimensional.right ℚ_[ℓ] K₀ L
  have _ : FiniteDimensional E_w L := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K₀) (M := L)
    refine Module.finite_def.mpr ⟨s, eq_top_iff.mpr fun y _ ↦ ?_⟩
    have hy : y ∈ Submodule.span K₀ (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c x _ hx ↦ ?_) hy
    have hsm : c • x = (e_K₀.symm c) • x := by
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      change ((c : K₀) : L) = ((e_K₀ (e_K₀.symm c) : K₀) : L)
      rw [e_K₀.apply_symm_apply]
    rw [hsm]
    exact Submodule.smul_mem _ _ hx
  have _ : FiniteDimensional ℚ_[ℓ] E_w := FiniteDimensional.left ℚ_[ℓ] E_w L
  have _ : ValuativeExtension E_w L := ⟨fun {a b} ↦ κ₀.map_vle_map_iff_of_continuous hκ₀_cont a b⟩
  have _ : IsGalois E_w L := IsGalois.tower_top_of_isGalois ℚ_[ℓ] E_w L
  let iota_L : L →ₐ[E_w] SeparableClosure E_w := IsSepClosed.lift
  let τ_Ew_ext := absoluteGaloisGroupExtend E_w L iota_L τ_L
  have h_art_norm : (τ_Ew_ext : Field.absoluteGaloisGroupAbelianization E_w) =
      artinMap E_w (Algebra.normUnits E_w u_L) :=
    artinMap_norm L iota_L u_L τ_L hτ_L
  let _ : Algebra E_w (PadicAlgCl ℓ) := (L.val.toRingHom.comp κ₀).toAlgebra
  have _ : IsScalarTower ℚ_[ℓ] E_w (PadicAlgCl ℓ) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c = L.val (κ₀ (j_ℚℓ c))
    have ht : κ₀ (j_ℚℓ c) = algebraMap ℚ_[ℓ] L c :=
      (IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w L c).symm
    rw [ht]; rfl
  have _ : IsScalarTower E E_w (PadicAlgCl ℓ) := IsScalarTower.of_algebraMap_eq fun x ↦
    (completionHomToCoeffField_algebraMap ℓ L τ_ℓ _ x).symm
  let e_Ew0 : AlgebraicClosure E_w ≃ₐ[E_w] PadicAlgCl ℓ := algClosureEquivPadic ℓ E_w
  let emb_L_Ew : L →ₐ[E_w] AlgebraicClosure E_w :=
    ((Algebra.ofId (SeparableClosure E_w) (AlgebraicClosure E_w)).restrictScalars E_w).comp iota_L
  let emb_L_Padic : L →ₐ[E_w] PadicAlgCl ℓ := e_Ew0.toAlgHom.comp emb_L_Ew
  let std_L_Padic : L →ₐ[E_w] PadicAlgCl ℓ :=
    { L.val.toRingHom with commutes' := fun _ ↦ rfl }
  have _ : Algebra.IsIntegral E_w (PadicAlgCl ℓ) := Algebra.IsIntegral.tower_top ℚ_[ℓ]
  have _ : Normal E_w (PadicAlgCl ℓ) := { splits' := fun _ ↦ IsAlgClosed.splits _ }
  obtain ⟨α_align, hα_align⟩ :=
    MulAction.exists_smul_eq (PadicAlgCl ℓ ≃ₐ[E_w] PadicAlgCl ℓ) emb_L_Padic std_L_Padic
  let e_Ew : AlgebraicClosure E_w ≃ₐ[E_w] PadicAlgCl ℓ := e_Ew0.trans α_align
  let e_LEw : AlgebraicClosure L ≃+* AlgebraicClosure E_w :=
    e_L.toRingEquiv.trans e_Ew.symm.toRingEquiv
  have he_LEw : ∀ y : L, e_LEw (algebraMap L (AlgebraicClosure L) y) = iota_L y := fun y ↦ by
    change e_Ew.symm (e_L (algebraMap L (AlgebraicClosure L) y)) = emb_L_Ew y
    rw [e_L.commutes]
    apply e_Ew.injective
    rw [e_Ew.apply_symm_apply]
    have hsm : (α_align • emb_L_Padic) y = std_L_Padic y := DFunLike.congr_fun hα_align y
    exact hsm.symm
  have hg_fixes_Ew : ∀ z : E_w, (galEquiv g) (algebraMap E_w (PadicAlgCl ℓ) z) =
      algebraMap E_w (PadicAlgCl ℓ) z := fun z ↦ by
    change (galEquiv g) ((κ₀ z : L) : PadicAlgCl ℓ) = ((κ₀ z : L) : PadicAlgCl ℓ)
    have h1 := hg_comm (algebraMap L (AlgebraicClosure L) (κ₀ z))
    rw [(galEquiv τ_L).commutes, e_L.commutes] at h1
    exact h1.symm
  let g_Ew_padic : PadicAlgCl ℓ ≃ₐ[E_w] PadicAlgCl ℓ :=
    { galEquiv g with commutes' := hg_fixes_Ew }
  let τ'_Ew : Field.absoluteGaloisGroup E_w :=
    e_Ew.trans (g_Ew_padic.trans e_Ew.symm)
  obtain ⟨γ_c, hγ_c⟩ := exists_absoluteGaloisGroupExtend_eq_conj E_w L iota_L e_LEw he_LEw
  have h_conj_eq : τ_Ew_ext = γ_c * τ'_Ew * γ_c⁻¹ := hγ_c τ_L τ'_Ew fun y ↦ by
    change e_Ew.symm (e_L ((galEquiv τ_L) y)) =
      e_Ew.symm ((galEquiv g) (e_Ew (e_Ew.symm (e_L y))))
    rw [e_Ew.apply_symm_apply, hg_comm y]
  have hτ'_art : (τ'_Ew : Field.absoluteGaloisGroupAbelianization E_w) =
      artinMap E_w (Algebra.normUnits E_w u_L) := by
    rw [← h_art_norm, h_conj_eq]
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_comm _ (QuotientGroup.mk τ'_Ew),
      mul_assoc, mul_inv_cancel, mul_one]
  have hχ_ofAdic : χ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
      ψ_ℓ (IdeleGroup.ofAdicCompletion (𝓞 E) E w₀ (Algebra.normUnits E_w u_L)) := by
    let σ_glob := embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩
    let c_loc : IdeleClassGroup (𝓞 E) E :=
      IdeleGroup.ofAdicCompletion (𝓞 E) E w₀ (Algebra.normUnits E_w u_L)
    have h_mem : χ_L σ_glob * (ψ_ℓ c_loc)⁻¹ ∈ ⨅ m : ℕ, unitFiltration L m := by
      refine Subgroup.mem_iInf.mpr fun m ↦ ?_
      let 𝔪_m := powerModulus 𝔣 ℓ (kSeq m)
      let ι_m : rayClassField 𝔪_m →ₐ[E] AlgebraicClosure E :=
        (IsScalarTower.toAlgHom E (SeparableClosure E) (AlgebraicClosure E)).comp
          (rayClassField 𝔪_m).val
      let j_m : rayClassField 𝔪_m →ₐ[E] AlgebraicClosure E_w :=
        ((e_Ew.symm.toAlgHom.restrictScalars E).comp ext_τ).comp ι_m
      have hj_comm : ∀ y : rayClassField 𝔪_m,
          j_m ((ι_m.restrictNormalHom σ_glob) y) = τ'_Ew.toRingEquiv (j_m y) := fun y ↦ by
        change e_Ew.symm (ext_τ (ι_m ((ι_m.restrictNormalHom σ_glob) y))) =
          e_Ew.symm ((galEquiv g) (e_Ew (e_Ew.symm (ext_τ (ι_m y)))))
        have hι : ι_m ((ι_m.restrictNormalHom (galEquiv σ_glob)) y) =
            (galEquiv σ_glob) (ι_m y) := ι_m.restrictNormalHom_commutes (galEquiv σ_glob) y
        rw [e_Ew.apply_symm_apply]
        change e_Ew.symm (ext_τ (ι_m ((ι_m.restrictNormalHom (galEquiv σ_glob)) y))) = _
        rw [hι]
        exact congrArg e_Ew.symm (ext_τ.restrictNormalHom_commutes _ (ι_m y))
      have hloc_art := localArtinAt_eq_of_mk_eq_artinMap w₀ τ'_Ew hτ'_art j_m
        (ι_m.restrictNormalHom σ_glob) hj_comm
      have hglob_art : globalArtinMap E (rayClassField 𝔪_m) (rayClassField 𝔪_m).val
          (.ofMul c_loc) = .ofMul (Group.Abelianization.of (ι_m.restrictNormalHom σ_glob)) := by
        rw [globalArtinMap_local, hloc_art]
      have h_idele_art : ι_m.restrictNormalHom σ_glob =
          ideleClassArtinMap E (rayClassField 𝔪_m) c_loc := by
        have hof : Group.Abelianization.of (ι_m.restrictNormalHom σ_glob) =
            Group.Abelianization.of (ideleClassArtinMap E (rayClassField 𝔪_m) c_loc) := by
          rw [of_ideleClassArtinMap E _ (rayClassField 𝔪_m).val, hglob_art, toMul_ofMul]
        have h2 := congrArg
          (Group.Abelianization.lift (MonoidHom.id Gal(rayClassField 𝔪_m / E))) hof
        simpa only [Group.Abelianization.lift_apply_of, MonoidHom.id_apply] using h2
      exact hχ_mod m c_loc σ_glob h_idele_art
    rw [iInf_unitFiltration, Subgroup.mem_bot] at h_mem
    exact mul_inv_eq_one.mp h_mem
  rw [hχ_ofAdic]
  let x_norm : E_wˣ := Algebra.normUnits E_w u_L
  have hx_val1 : Valued.v (x_norm : E_w) = 1 := by
    rw [← w₀.mem_unitFiltration_zero_adicCompletion_iff (K := E)]
    -- `u_L ∈ unitFiltration L 0`, so `N_{L/E_w}(u_L) ∈ unitFiltration E_w 0`.
    rw [mem_unitFiltration_zero]
    have hnorm_padic : ‖(algebraMap E_w (PadicAlgCl ℓ) (x_norm : E_w))‖ = 1 := by
      rw [show (x_norm : E_w) = Algebra.norm E_w (u_L : L) from Algebra.coe_normUnits E_w u_L]
      rw [Algebra.norm_eq_prod_embeddings E_w (PadicAlgCl ℓ) (u_L : L), norm_prod]
      refine Finset.prod_eq_one fun ψ _ ↦ ?_
      have hψ_qell : ∀ c : ℚ_[ℓ], ψ (algebraMap ℚ_[ℓ] L c) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c :=
        fun c ↦ by
          rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w L, ψ.commutes,
            IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w (PadicAlgCl ℓ)]
      let ψ_q : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := { ψ.toRingHom with commutes' := hψ_qell }
      obtain ⟨h_aut, hh_aut⟩ := MulAction.exists_smul_eq
        (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) L.val ψ_q
      change ‖ψ_q (u_L : L)‖ = 1
      rw [← hh_aut, AlgEquiv.smul_algHom_apply, IntermediateField.coe_val, AlgEquiv.norm_apply]
      exact (norm_eq_one_iff_mem_unitFiltration_zero ℓ L u_L).mp hu_L
    have hv_L : valuation L (κ₀ (x_norm : E_w)) = 1 := by
      change valuation L ((Units.map κ₀.toMonoidHom x_norm : Lˣ) : L) = 1
      exact (mem_unitFiltration_zero (Units.map κ₀.toMonoidHom x_norm)).mp
        ((norm_eq_one_iff_mem_unitFiltration_zero ℓ L (Units.map κ₀.toMonoidHom x_norm)).mpr
          hnorm_padic)
    rw [← map_one (valuation L), le_antisymm_iff, ← (valuation L).vle_iff_le,
      ← (valuation L).vle_iff_le, ← map_one κ₀, κ₀.map_vle_map_iff_of_continuous hκ₀_cont,
      κ₀.map_vle_map_iff_of_continuous hκ₀_cont, (valuation E_w).vle_iff_le,
      (valuation E_w).vle_iff_le, ← le_antisymm_iff, map_one] at hv_L
    exact hv_L
  have hz_congr : IdeleGroup.ofAdicCompletion (𝓞 E) E w₀ x_norm ∈
      ideleCongruenceSubgroup 𝔣 := by
    refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ ?_, fun v hv ↦ ?_, fun ⟨w', hw'⟩ _ ↦
      False.elim (InfinitePlace.not_isReal_iff_isComplex.mpr
        (IsTotallyComplex.isComplex w') hw')⟩
    · rcases eq_or_ne v w₀ with rfl | hne
      · simpa using hx_val1
      · simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v hne]
    · have hne : v ≠ w₀ := fun h ↦ hw₀_𝔣 (by
        change w₀ ∈ 𝔣.support
        rw [← h]
        exact (Modulus.mem_support_iff 𝔣 v).mpr hv)
      simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v hne]
  have hz1 : IdeleGroup.ofAdicCompletion (𝓞 E) E w₀ x_norm ∈ ideleCongrOneSubgroup 𝔣 :=
    ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔣 hz_congr
  rw [hψ_congr _ hz1]
  have hI1 : (⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E
        (IdeleGroup.ofAdicCompletion (𝓞 E) E w₀ x_norm)),
      toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz1⟩ : idealsPrimeTo 𝔣) = 1 := by
    apply Subtype.ext; dsimp only [OneMemClass.coe_one]
    rw [toFractionalIdeal_toFiniteIdele_eq_one_iff]
    exact fun v ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz_congr v
  rw [hI1, map_one, map_one, one_mul]
  have hcont_j : Continuous j_ℚℓ := by
    have h_ind : @Topology.IsInducing E_w L _ tL κ₀ := by
      rw [htL]
      exact @IsUniformInducing.isInducing E_w L _ instUniformSpaceSubtype κ₀ h_iso
    refine h_ind.continuous_iff.mpr ?_
    have hcomp : κ₀ ∘ j_ℚℓ = algebraMap ℚ_[ℓ] L := funext fun c ↦
      (IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w L c).symm
    rw [hcomp]
    exact hcont_alg
  exact local_galois_fiber_prod a ℓ i_inf i_ℓ L
    (fun σ₀ x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩) τ₀ j_ℚℓ
    (fun c ↦ (IsScalarTower.algebraMap_apply ℚ_[ℓ] E_w L c).symm) inferInstance
    hcont_j hcont_alg embOfGal hembOfGal_spec u_L

/-- For a CM number field $E : \mathrm{Type}$, construct the continuous $\mathcal{O}_L^\times$
Galois reciprocity character $\chi_L : \mathrm{Gal}(\overline{E}/E) \to^* L^\times$ with CM
conjugate-self-duality, finite-image factorization at parallel weight zero, unramified Frobenius
compatibility, and exact local-global Artin evaluation at every $S$-spherical place above $\ell$. -/
theorem exists_rayClass_reciprocity_character
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    {a : (E →+* ℂ) → Fin 1 → ℤ}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : AutomorphicForm.IsRegularAlgebraicArchimedeanOfWeight a π)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hα : ∀ w ∉ S, AutomorphicForm.HasUnramifiedSatakeParameter π w (α w))
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    ∃ (M : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ M),
      (∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M) ∧
      let L := avatarCoeffField ℓ M i_ℓ
      ∃ χ_L : Field.absoluteGaloisGroup E →* Lˣ,
        Continuous χ_L ∧
        (∀ σ : Field.absoluteGaloisGroup E, ‖((χ_L σ : L) : PadicAlgCl ℓ)‖ = 1) ∧
        (∀ σ : Field.absoluteGaloisGroup E,
          χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) =
            (χ_L σ)⁻¹) ∧
        (a = 0 → ∃ (K_fin : IntermediateField E (AlgebraicClosure E))
            (_ : FiniteDimensional E K_fin),
            ∀ σ ∈ K_fin.fixingSubgroup, χ_L σ = 1) ∧
        (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
          ∃ β_w : AlgebraicClosure ℚ, i_inf β_w = (α w 0 : ℂ) ∧
            ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
              (∀ σ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E), χ_L σ = 1) ∧
              ∀ σ : Field.absoluteGaloisGroup E,
                IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
                ((χ_L σ : L) : PadicAlgCl ℓ) = i_ℓ β_w) ∧
        ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
          (∀ w : HeightOneSpectrum (𝓞 E),
            (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
          let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
          let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
          ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
            let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
            let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
            let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
            ∃ (embOfGal : Gal(L / ℚ_[ℓ]) → (E →+* AlgebraicClosure ℚ))
              (e_L : AlgebraicClosure L ≃ₐ[L] PadicAlgCl ℓ),
              embOfGal 1 = τ₀ ∧
              ∀ (u_L : Lˣ), u_L ∈ unitFiltration L 0 →
                ∀ (τ_L : Field.absoluteGaloisGroup L),
                  (τ_L : Field.absoluteGaloisGroupAbelianization L) = artinMap L u_L →
                  ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ])
                    (hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ),
                    (∀ z : AlgebraicClosure L, e_L ((galEquiv τ_L) z) = (galEquiv g) (e_L z)) →
                    χ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
                      ∏ γ : Gal(L / ℚ_[ℓ]),
                        (Units.map (γ : L →+* L).toMonoidHom u_L) ^
                          (-a (i_inf.comp (embOfGal γ)) 0) := by
  obtain ⟨M, hFD_M, hemb_M, ω_alg, ψ_ℓ, kSeq, χ_L, hψ_congr, hχ_cont, hχ_norm, hcm_conj,
      hfin_zero, hfrob_global, hχ_mod⟩ :=
    exists_rayClass_tower_reciprocity_character hπ hreg S α hα hcsd ℓ i_inf i_ℓ
  refine ⟨M, hFD_M, hemb_M, χ_L, hχ_cont, hχ_norm, hcm_conj, hfin_zero, hfrob_global,
    fun τ₀ hw_sph ext_τ ↦ ?_⟩
  have hw₀_S : placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀) ∉ S :=
    hw_sph _ (mem_placeAboveOfEmbedding_iff ℓ (i_ℓ.comp τ₀))
  have hw₀_𝔣 : placeAboveOfEmbedding ℓ (i_ℓ.comp τ₀) ∉ (finiteConductorModulus ω).support :=
    notMem_support_finiteConductorModulus_of_hasUnramifiedSatake hπ (hα _ hw₀_S)
  exact rayClass_local_artin_eval a ℓ i_inf i_ℓ (finiteConductorModulus ω) M hemb_M ω_alg ψ_ℓ
    kSeq χ_L hψ_congr hχ_mod τ₀ hw₀_𝔣 ext_τ

private lemma localDecompToGlobal_eq_embedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    CaraianiLocalGlobal.localDecompToGlobal ℓ τ_ℓ ext_τ = embeddingDecompToGlobal ℓ τ_ℓ ext_τ := by
  let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
  refine MonoidHom.ext fun g ↦ AlgEquiv.ext fun x ↦ ext_τ.injective ?_
  change ext_τ ((ext_τ.restrictNormalHom _) x) = ext_τ ((ext_τ.restrictNormalHom _) x)
  rw [ext_τ.restrictNormalHom_commutes]

private lemma localDecompQellRep_eq_caraiani {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ : let _ := τ_ℓ.toAlgebra; AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    CaraianiLocalGlobal.localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L =
      localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ funext fun i ↦ ?_
  change ((ρ_L (CaraianiLocalGlobal.localDecompToGlobal ℓ τ_ℓ ext_τ g) :
    Matrix (Fin n) (Fin n) L).mulVec v) i =
    ((ρ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ g) : Matrix (Fin n) (Fin n) L).mulVec v) i
  rw [localDecompToGlobal_eq_embedding]
  rfl

/-- **Rank-One Polarized Galois Attachment Under Potentially Cyclotomic Local Restrictions**:
given a finite extension $L / \mathbb{Q}_\ell$ inside $\overline{\mathbb{Q}}_\ell$ and a continuous
CM conjugate-self-dual character $\chi_L : G_E \to L^\times$ matching unramified Satake parameters
$\alpha$ away from $S \cup \{v \mid \ell\}$ that is locally eventually cyclotomic of weight
$a_{i_\infty \circ \tau_0}(0)$ at every $S$-spherical embedding $\tau_0 : E \to
\overline{\mathbb{Q}}$, the induced representation
$\rho = \mathrm{map}(\iota_L) \circ \mathrm{rankOneGLHom}(\chi_L)$ satisfies
`IsPolarizedGaloisRepWith`. -/
theorem exists_polarizedGaloisRep_rankOne_of_eventually_cyclotomic
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (a : (E →+* ℂ) → Fin 1 → ℤ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (padicComplexGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hcoe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      padicComplexGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x))
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (χ_L : Field.absoluteGaloisGroup E →* Lˣ)
    (hχ_cont : Continuous χ_L)
    (hcm : ∀ σ : Field.absoluteGaloisGroup E,
      χ_L (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) =
        (χ_L σ)⁻¹)
    (hfrob : ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
      ∃ β_w : AlgebraicClosure ℚ, i_inf β_w = (α w 0 : ℂ) ∧
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
          (∀ σ ∈ Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E), χ_L σ = 1) ∧
          ∀ σ : Field.absoluteGaloisGroup E,
            IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
            ((χ_L σ : L) : PadicAlgCl ℓ) = i_ℓ β_w)
    (hloc : ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
      let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        ∃ (M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] M₀),
          ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]), g ∈ M₀.fixingSubgroup →
            ∀ hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ,
              χ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
                TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L (a (i_inf.comp τ₀) 0) g) :
    ∃ ρ : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ),
      ρ = (Matrix.GeneralLinearGroup.map L.val.toRingHom).comp (rankOneGLHom χ_L) ∧
      IsPolarizedGaloisRepWith ℓ padicComplexGal i_inf i_ℓ a S α ρ := by
  let ρ_L := rankOneGLHom χ_L
  let ρ : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ) :=
    (Matrix.GeneralLinearGroup.map L.val.toRingHom).comp ρ_L
  obtain ⟨hcont, hss, hdual, hunr⟩ :=
    isPolarizedGlobalClauses_rankOne ℓ i_inf i_ℓ S α L χ_L hχ_cont hcm hfrob
  refine ⟨ρ, rfl, hcont, hss, hdual, hunr, L, inferInstance, ρ_L, fun _ ↦ rfl,
    fun τ₀ hw_sph ext_τ ↦ ?_⟩
  obtain ⟨M₀, _, hevent⟩ := hloc τ₀ hw_sph ext_τ
  have hzero_shift : ∀ k : Fin 1, a (i_inf.comp τ₀) k + ((1 : ℕ) - 1 - (k.1 : ℤ)) =
      a (i_inf.comp τ₀) 0 := fun k ↦ by rw [Subsingleton.elim k 0]; norm_num
  have hres :=
    RankOneAdmissibility.rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis_of_eventually_cyclotomic
      ℓ hcan padicComplexGal hcoe (i_ℓ.comp τ₀) ext_τ L M₀ χ_L (a (i_inf.comp τ₀) 0)
      (fun g hgM0 hg ↦ by
        rw [localDecompToGlobal_eq_embedding]
        exact hevent g hgM0 hg)
  rw [localDecompQellRep_eq_caraiani, localDecompToGlobal_eq_embedding] at hres
  refine ⟨hres.1, ?_⟩
  obtain ⟨P, hP⟩ := hres.2
  refine ⟨P, fun g hgL hg ↦ ?_⟩
  have hEq : (fun k : Fin 1 ↦ Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
      (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
        (a (i_inf.comp τ₀) k + ((1 : ℕ) - 1 - (k.1 : ℤ))) g)) =
      (fun _ : Fin 1 ↦ Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
        (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (a (i_inf.comp τ₀) 0) g)) :=
    funext fun k ↦ by rw [hzero_shift k]
  rw [hEq]
  convert hP g hgL hg using 2
  rfl

/-- **Unconditional Rank-One Polarized Galois Attachment for Parallel Weight Zero**: for any
CM number field $E$, any prime $\ell$, and any conjugate-self-dual regular $C$-algebraic cuspidal
representation $\pi$ of $\mathrm{GL}_1(\mathbb{A}_E)$ of parallel weight $a = 0$, there exists a
polarized Galois representation $\rho : G_E \to \mathrm{GL}_1(\overline{\mathbb{Q}}_\ell)$
satisfying `IsPolarizedGaloisRepWith` unconditionally. -/
theorem exists_polarizedGaloisRep_rankOne_parallelZero
    {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter E}
    {π : ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 E) E)) H}
    (hπ : AutomorphicForm.IsUnitaryCuspidalAutomorphicRep ω π)
    (hreg : AutomorphicForm.IsRegularAlgebraicArchimedeanOfWeight (fun _ (_ : Fin 1) ↦ (0 : ℤ)) π)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ)
    (hα : ∀ w ∉ S, AutomorphicForm.HasUnramifiedSatakeParameter π w (α w))
    (hcsd : ∀ w ∉ S, AutomorphicForm.conjPrime E w ∉ S →
      AutomorphicForm.unramifiedSatakeInvPoly
        (fun j ↦ (α (AutomorphicForm.conjPrime E w) j : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun j ↦ (((α w j)⁻¹ : ℂˣ) : ℂ)))
    (ℓ : ℕ) [Fact ℓ.Prime]
    (padicComplexGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hcoe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      padicComplexGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x))
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    ∃ ρ : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ),
      IsPolarizedGaloisRepWith ℓ padicComplexGal i_inf i_ℓ
        (fun _ (_ : Fin 1) ↦ (0 : ℤ)) S α ρ := by
  obtain ⟨M, _, _, χ_L, hχ_cont, _, hcm, hfin_zero, hfrob, _⟩ :=
    exists_rayClass_reciprocity_character hπ hreg S α hα hcsd ℓ i_inf i_ℓ
  obtain ⟨K_fin, hFD_K, hK_ker⟩ := hfin_zero rfl
  let L := avatarCoeffField ℓ M i_ℓ
  obtain ⟨ρ, _, hρ⟩ := exists_polarizedGaloisRep_rankOne_of_eventually_cyclotomic
    (fun _ (_ : Fin 1) ↦ (0 : ℤ)) S α ℓ padicComplexGal hcoe hcan i_inf i_ℓ L χ_L hχ_cont hcm
    hfrob fun τ₀ _ ext_τ ↦ by
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
      let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      let _ : FiniteDimensional ℚ K_fin := Module.Finite.trans E K_fin
      let bK := Module.finBasis ℚ K_fin
      let M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
        IntermediateField.adjoin ℚ_[ℓ] (Set.range fun j ↦ ext_τ (bK j : AlgebraicClosure E))
      have _ : FiniteDimensional ℚ_[ℓ] M₀ :=
        IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z
      refine ⟨M₀, inferInstance, fun g hgM0 hg ↦ ?_⟩
      rw [TauCeti.cyclotomicCharacterPow_zero, MonoidHom.one_apply]
      refine hK_ker _ ((IntermediateField.mem_fixingSubgroup_iff K_fin _).mpr fun y hy ↦ ?_)
      apply ext_τ.injective
      change ext_τ ((ext_τ.restrictNormalHom _) y) = ext_τ y
      rw [ext_τ.restrictNormalHom_commutes]
      change (galEquiv g) (ext_τ y) = ext_τ y
      have hy_sum := congrArg Subtype.val (bK.sum_repr ⟨y, hy⟩)
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hy_sum
      rw [← hy_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]
      congr 1
      exact (IntermediateField.mem_fixingSubgroup_iff M₀ g).mp hgM0 _
        (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨j, rfl⟩)
  exact ⟨ρ, hρ⟩

end LocalArtinAndAttachment

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
