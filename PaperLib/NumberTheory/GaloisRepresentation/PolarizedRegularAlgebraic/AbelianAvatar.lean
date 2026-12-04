/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.AlgebraicHeckeAvatar
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.TiltingWittTheta
public import PaperLib.NumberTheory.GaloisRepresentation.CompatibleSystem
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.NumberTheory.GaloisDeformation.ModularGaloisRep
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polarized Rank-Zero Galois Attachment and $\ell$-Adic Idelic Hecke Avatars

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`AlgebraicHeckeAvatar`, this module establishes:

1. **Local decomposition mirrors and the unconditional rank-zero (`n = 0`) base case**:
   `glLinearRep`, `embeddingDecompSubgroup`, `embeddingDecompToGlobal`, `localDecompQellRep`,
   `IsPolarizedGaloisRepWith`, and `exists_polarizedGaloisRep_rankZero`.
2. **Coefficient field $L / \mathbb{Q}_\ell$ and continuous $\mathcal{O}_L^\times$-valued idelic
   avatar $\psi_\ell$**: `avatarCoeffField`, `coeffFieldFromNumberField`,
   `algebraicExtensionTopology_eq_subtype`, `norm_eq_one_iff_mem_unitFiltration_zero`,
   `placeAboveOfEmbedding`, `completionHomToCoeffField`, and `exists_ideleClass_padicAvatar`.

## Source correspondence (`AbelianAvatar.tex`, `\label{sec:pra-aa-overview}`)

- `\label{def:pra-aa-polarized-interface}`: `galEquiv`, `glLinearRep`, `glLinearRep_apply`,
  `embeddingDecompSubgroup`, `embeddingDecompToGlobal`, `localDecompQellRep`,
  `IsPolarizedGaloisRepWith`.
- `\label{thm:pra-aa-rank-zero}`: `embeddingDecompSubgroup_fixes`,
  `exists_polarizedGaloisRep_rankZero`.
- `\label{def:pra-aa-coeff-field}`: `avatarCoeffField`, `instFiniteDimensionalAvatarCoeffField`,
  `instNormalAvatarCoeffField`, `instIsGaloisAvatarCoeffField`, `coeffFieldFromNumberField`,
  `coe_coeffFieldFromNumberField`, `placeAboveOfEmbedding`, `completionHomToCoeffField`.
- `\label{thm:pra-aa-idelic-avatar}`: `map_mem_avatarCoeffField`,
  `algebraicExtensionTopology_eq_subtype`, `norm_eq_one_iff_mem_unitFiltration_zero`,
  `mem_placeAboveOfEmbedding_iff`, `liesOver_placeAboveOfEmbedding`,
  `prime_mem_placeAboveOfEmbedding`, `continuous_completionHomToCoeffField`,
  `completionHomToCoeffField_algebraMap`, `exists_ideleClass_padicAvatar`.
-/

public noncomputable section

open Complex IsDedekindDomain Matrix NumberField Polynomial ValuativeRel
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.Huber TauCeti.Perfectoid
open scoped BigOperators ComplexOrder MatrixGroups NumberField nonZeroDivisors
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Local Decomposition Mirrors, Fontaine Galois Actions, and Rank-Zero Base Case -/

section PolarizedInterfaceAndRankZero

/-- Underlying $K$-algebra automorphism of an element of `Field.absoluteGaloisGroup K`. -/
abbrev galEquiv {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  g

/-- Canonical $k$-linear representation on $k^n$ (`Fin n → k`) attached to a matrix group
homomorphism $\rho : G \to \mathrm{GL}_n(k)$. -/
@[expose]
def glLinearRep {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) k)
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

/-- Matrix-vector action formula for `glLinearRep`. -/
@[simp]
theorem glLinearRep_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) (v : Fin n → k) :
    glLinearRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v :=
  rfl

/-- Local decomposition subgroup of $\mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$
fixing $\tau_\ell(E)$ pointwise. -/
@[expose]
def embeddingDecompSubgroup {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ) :
    Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
  (IntermediateField.adjoin ℚ_[ℓ]
    (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))).fixingSubgroup

/-- Every element of `embeddingDecompSubgroup ℓ τ_ℓ` fixes `τ_ℓ x` for all `x : E`. -/
theorem embeddingDecompSubgroup_fixes {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    {g : Field.absoluteGaloisGroup ℚ_[ℓ]} (hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ)
    (x : E) : (galEquiv g) (τ_ℓ x) = τ_ℓ x := by
  let b := Module.finBasis ℚ E
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]
  congr 1
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg (τ_ℓ (b i))
    (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨i, rfl⟩)

/-- Canonical restriction homomorphism from `embeddingDecompSubgroup ℓ τ_ℓ` to
`Field.absoluteGaloisGroup E` along an $E$-algebra embedding `ext_τ : Ē →ₐ[E] Q̄_ℓ`. -/
@[expose]
def embeddingDecompToGlobal {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    embeddingDecompSubgroup ℓ τ_ℓ →* Field.absoluteGaloisGroup E where
  toFun g :=
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { galEquiv g.1 with
        commutes' := fun x ↦ embeddingDecompSubgroup_fixes ℓ τ_ℓ g.2 x }
    ext_τ.restrictNormalHom gE
  map_one' := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { galEquiv (1 : embeddingDecompSubgroup ℓ τ_ℓ).1 with
        commutes' := fun x ↦ embeddingDecompSubgroup_fixes ℓ τ_ℓ (Subgroup.one_mem _) x }
    change (ext_τ.restrictNormalHom g1 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = 1
    rw [show g1 = 1 from AlgEquiv.ext fun _ ↦ rfl, map_one]
  map_mul' g₁ g₂ := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g12 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { galEquiv (g₁ * g₂).1 with
        commutes' := fun x ↦ embeddingDecompSubgroup_fixes ℓ τ_ℓ (g₁ * g₂).2 x }
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { galEquiv g₁.1 with commutes' := fun x ↦ embeddingDecompSubgroup_fixes ℓ τ_ℓ g₁.2 x }
    let g2 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { galEquiv g₂.1 with commutes' := fun x ↦ embeddingDecompSubgroup_fixes ℓ τ_ℓ g₂.2 x }
    change (ext_τ.restrictNormalHom g12 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) =
      ext_τ.restrictNormalHom g1 * ext_τ.restrictNormalHom g2
    rw [show g12 = g1 * g2 from AlgEquiv.ext fun _ ↦ rfl, map_mul]

/-- Local $\mathbb{Q}_\ell$-linear representation of `embeddingDecompSubgroup ℓ τ_ℓ` on `Fin n → L`
induced by $\rho_L : \mathrm{Gal}(\overline{E}/E) \to \mathrm{GL}_n(L)$. -/
@[expose]
def localDecompQellRep {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    Representation ℚ_[ℓ] (embeddingDecompSubgroup ℓ τ_ℓ) (Fin n → L) where
  toFun g :=
    (Matrix.toLin' (ρ_L (embeddingDecompToGlobal ℓ τ_ℓ ext_τ g) :
      Matrix (Fin n) (Fin n) L)).restrictScalars ℚ_[ℓ]
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [Matrix.toLin'_mul]

/-- Polymorphic local-global polarized Galois representation predicate parameterized over the
continuous Galois action `padicComplexGal` on $\mathbb{C}_\ell$ and the $\mathbb{Q}_\ell$-linear
Galois action on Fontaine's de Rham period field `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`, unfolding
definitionally (`rfl`) to `AutomorphicForm.IsPolarizedAutomorphicGaloisRep`. -/
@[expose]
def IsPolarizedGaloisRepWith {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ}
    (padicComplexGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin n → ℤ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (ρ : Field.absoluteGaloisGroup E →* GL (Fin n) (PadicAlgCl ℓ)) : Prop :=
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
    IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
  Continuous (fun σ : Field.absoluteGaloisGroup E ↦
    (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
  (glLinearRep ρ).IsSemisimpleRepresentation ∧
  Nonempty ((glLinearRep (ρ.comp
      (TauCeti.absoluteGaloisGroupMapEquiv
        (IsCMField.complexConj E).toRingEquiv).toMonoidHom)).Equiv
    (Representation.tateTwist ℓ ((n : ℤ) - 1)
      (glLinearRep ρ).dual)) ∧
  (∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
    ∃ Qw : (AlgebraicClosure ℚ)[X],
      Qw.map i_inf = AutomorphicForm.unramifiedSatakeInvPoly (fun j : Fin n ↦
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((n : ℝ) - 1) / 2 : ℝ) : ℂ)) * (α w j : ℂ)) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
        Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ρ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup E,
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
          (glLinearRep ρ σ).projectiveCharpolyRev = Qw.map i_ℓ) ∧
  ∃ (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (_hL : FiniteDimensional ℚ_[ℓ] L)
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L),
    (∀ σ : Field.absoluteGaloisGroup E,
      Matrix.GeneralLinearGroup.map L.val.toRingHom (ρ_L σ) = ρ σ) ∧
    ∀ (τ₀ : E →+* AlgebraicClosure ℚ),
      (∀ w : HeightOneSpectrum (𝓞 E),
        (∀ x : 𝓞 E, x ∈ w.asIdeal ↔ ‖(i_ℓ.comp τ₀) (x : E)‖ < 1) → w ∉ S) →
      let τ_ℓ : E →+* PadicAlgCl ℓ := i_ℓ.comp τ₀
      let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
      ∀ (ext_τ : AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ),
        PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L) ∧
        ∃ P : GL (Fin n) ℂ_[ℓ],
          ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
            (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
            ∀ hg : g ∈ embeddingDecompSubgroup ℓ τ_ℓ,
              Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
                  (ρ (embeddingDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
                Matrix.GeneralLinearGroup.map (padicComplexGal g).toRingHom P =
              P * AutomorphicForm.diagonalGL (fun k : Fin n ↦
                Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
                  (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ]
                    (a (i_inf.comp τ₀) k + ((n : ℤ) - 1 - (k.1 : ℤ))) g))

/-- **Unconditional Rank-Zero (`n = 0`) Polarized Galois Attachment**: over every CM number field
$E$, the unique homomorphism $\rho = 1 : \mathrm{Gal}(\overline{E}/E) \to
\mathrm{GL}_0(\overline{\mathbb{Q}}_\ell)$ satisfies `IsPolarizedGaloisRepWith` unconditionally. -/
theorem exists_polarizedGaloisRep_rankZero {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (padicComplexGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 0 → ℤ)
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (α : HeightOneSpectrum (𝓞 E) → Fin 0 → ℂˣ) :
    ∃ ρ : Field.absoluteGaloisGroup E →* GL (Fin 0) (PadicAlgCl ℓ),
      IsPolarizedGaloisRepWith ℓ padicComplexGal i_inf i_ℓ a S α ρ := by
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
    IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
  refine ⟨1, continuous_const, ⟨fun W ↦ ?_⟩, ?_, fun w _ _ ↦ ?_, ?_⟩
  · have hbot : W = ⊥ := SetLike.ext fun u ↦
      ⟨fun _ ↦ Subsingleton.elim u 0, fun hu ↦ by
        change u = 0 at hu; rw [hu]; exact W.toSubmodule.zero_mem⟩
    exact hbot ▸ ⟨⊤, isCompl_bot_top⟩
  · let eEquiv : (Fin 0 → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ]
        Module.Dual (PadicAlgCl ℓ) (Fin 0 → PadicAlgCl ℓ) :=
      { toFun := fun _ ↦ 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
        invFun := fun _ ↦ 0, left_inv := fun v ↦ Subsingleton.elim _ v
        right_inv := fun f ↦ LinearMap.ext fun w ↦ by
          rw [Subsingleton.elim w 0, map_zero]; exact (map_zero f).symm }
    refine ⟨Representation.Equiv.mk eEquiv fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun w ↦ ?_⟩
    rw [Subsingleton.elim w 0, map_zero, map_zero]
  · refine ⟨1, by simp [AutomorphicForm.unramifiedSatakeInvPoly_def],
      fun Q _ _ ↦ ⟨fun _ _ ↦ rfl, fun σ _ ↦ ?_⟩⟩
    have hid : glLinearRep (1 : Field.absoluteGaloisGroup E →* GL (Fin 0) (PadicAlgCl ℓ)) σ =
        LinearMap.id := LinearMap.ext fun v ↦ Subsingleton.elim _ v
    rw [hid, LinearMap.projectiveCharpolyRev_eq_charpolyRev (Pi.basisFun (PadicAlgCl ℓ) (Fin 0)),
      LinearMap.toMatrix_id (Pi.basisFun (PadicAlgCl ℓ) (Fin 0)), Matrix.charpolyRev]
    simp
  · refine ⟨⊥, inferInstance, 1, fun _ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i),
      fun τ₀ _ ext_τ ↦ ⟨?_, 1, fun _ _ _ ↦ Units.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩⟩
    have htriv_loc : localDecompQellRep ℓ (i_ℓ.comp τ₀) ext_τ ⊥
        (1 : Field.absoluteGaloisGroup E →*
          GL (Fin 0) (⊥ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))) = 1 :=
      MonoidHom.ext fun _ ↦ LinearMap.ext fun v ↦ Subsingleton.elim _ v
    exact htriv_loc ▸ PadicHodge.isPeriodAdmissible_trivial _

end PolarizedInterfaceAndRankZero

/-! ### 2. Coefficient Field $L / \mathbb{Q}_\ell$ and $\ell$-Adic Idelic Avatar -/

section GlobalAvatar

/-- Finite Galois extension $L / \mathbb{Q}_\ell$ inside $\overline{\mathbb{Q}}_\ell$ generated as
the normal closure of $i_\ell(M)$ over $\mathbb{Q}_\ell$. -/
def avatarCoeffField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
  let bM := Module.finBasis ℚ M
  IntermediateField.normalClosure ℚ_[ℓ]
    (IntermediateField.adjoin ℚ_[ℓ] (Set.range fun j ↦ i_ℓ (bM j : AlgebraicClosure ℚ)))
    (PadicAlgCl ℓ)

/-- Finite-dimensionality of `avatarCoeffField ℓ M i_ℓ` over `ℚ_[ℓ]`. -/
instance instFiniteDimensionalAvatarCoeffField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    FiniteDimensional ℚ_[ℓ] (avatarCoeffField ℓ M i_ℓ) := by
  dsimp only [avatarCoeffField]
  let bM := Module.finBasis ℚ M
  let S_M : Set (PadicAlgCl ℓ) := Set.range fun j ↦ i_ℓ (bM j : AlgebraicClosure ℚ)
  have _ : Finite S_M := (Set.finite_range _).to_subtype
  let M_ℓ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := IntermediateField.adjoin ℚ_[ℓ] S_M
  have _ : FiniteDimensional ℚ_[ℓ] M_ℓ :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  exact normalClosure.is_finiteDimensional ℚ_[ℓ] M_ℓ (PadicAlgCl ℓ)

/-- Normality of `avatarCoeffField ℓ M i_ℓ` over `ℚ_[ℓ]`. -/
instance instNormalAvatarCoeffField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    Normal ℚ_[ℓ] (avatarCoeffField ℓ M i_ℓ) := by
  dsimp only [avatarCoeffField]
  exact normalClosure.normal ℚ_[ℓ] _ (PadicAlgCl ℓ)

/-- Galois property of `avatarCoeffField ℓ M i_ℓ` over `ℚ_[ℓ]`. -/
instance instIsGaloisAvatarCoeffField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    IsGalois ℚ_[ℓ] (avatarCoeffField ℓ M i_ℓ) :=
  IsGalois.mk

/-- Every element of $M \subseteq \overline{\mathbb{Q}}$ maps under $i_\ell$ into
`avatarCoeffField ℓ M i_ℓ`. -/
theorem map_mem_avatarCoeffField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) (y : M) :
    i_ℓ (y : AlgebraicClosure ℚ) ∈ avatarCoeffField ℓ M i_ℓ := by
  let bM := Module.finBasis ℚ M
  let S_M : Set (PadicAlgCl ℓ) := Set.range fun j ↦ i_ℓ (bM j : AlgebraicClosure ℚ)
  let M_ℓ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := IntermediateField.adjoin ℚ_[ℓ] S_M
  apply IntermediateField.le_normalClosure M_ℓ
  have hy_eq : (y : AlgebraicClosure ℚ) =
      ∑ j, algebraMap ℚ (AlgebraicClosure ℚ) (bM.repr y j) * (bM j : AlgebraicClosure ℚ) := by
    conv_lhs => rw [(bM.sum_repr y).symm]
    change M.val (∑ j, bM.repr y j • bM j) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, map_mul]; rfl
  rw [hy_eq, map_sum]
  refine M_ℓ.sum_mem fun j _ ↦ ?_
  rw [map_mul, eq_ratCast, map_ratCast]
  refine M_ℓ.mul_mem ?_ (IntermediateField.subset_adjoin ℚ_[ℓ] S_M ⟨j, rfl⟩)
  rw [← map_ratCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))]
  exact M_ℓ.algebraMap_mem _

/-- Canonical ring homomorphism $M \to+* L$ induced by $i_\ell$ into `avatarCoeffField ℓ M i_ℓ`. -/
@[expose]
def coeffFieldFromNumberField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    M →+* avatarCoeffField ℓ M i_ℓ :=
  (i_ℓ.comp M.val.toRingHom).codRestrict (avatarCoeffField ℓ M i_ℓ).toSubring
    (map_mem_avatarCoeffField ℓ M i_ℓ)

/-- Coercion to `PadicAlgCl ℓ` of `coeffFieldFromNumberField`. -/
@[simp]
theorem coe_coeffFieldFromNumberField (ℓ : ℕ) [Fact ℓ.Prime]
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) (y : M) :
    (coeffFieldFromNumberField ℓ M i_ℓ y : PadicAlgCl ℓ) = i_ℓ (y : AlgebraicClosure ℚ) :=
  rfl

private lemma algebraicExtension_norm_eq_subtype (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (x : L) :
    @Norm.norm L (algebraicExtensionNormedField ℚ_[ℓ] L).toNorm x = ‖(x : PadicAlgCl ℓ)‖ := by
  let fAbs : AbsoluteValue L ℝ :=
    { toFun := fun z ↦ ‖(z : PadicAlgCl ℓ)‖
      map_mul' := fun u v ↦ norm_mul (u : PadicAlgCl ℓ) (v : PadicAlgCl ℓ)
      nonneg' := fun u ↦ norm_nonneg (u : PadicAlgCl ℓ)
      eq_zero' := fun u ↦ norm_eq_zero.trans
        ⟨fun h ↦ Subtype.ext (h.trans (ZeroMemClass.coe_zero L).symm),
          fun h ↦ by rw [h]; exact ZeroMemClass.coe_zero L⟩
      add_le' := fun u v ↦ norm_add_le (u : PadicAlgCl ℓ) (v : PadicAlgCl ℓ) }
  have hfAbs : ∀ c : ℚ_[ℓ], fAbs (algebraMap ℚ_[ℓ] L c) =
      TauCeti.normalizedAbsoluteValue ℚ_[ℓ] c := fun c ↦ by
    change ‖algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c‖ = _
    rw [PadicAlgCl.norm_extends ℓ c]
    change ((‖c‖₊ : NNReal) : ℝ) = _
    exact congrArg ((↑) : NNReal → ℝ) (_root_.Padic.normalizedAbsoluteValue_eq_nnnorm ℓ c).symm
  exact (TauCeti.algebraicExtensionNormedField_norm_unique ℚ_[ℓ] hfAbs x).symm

private lemma dist_eq_norm_of_normedField {K : Type*} (nf : NormedField K) (y z : K) :
    @Dist.dist K nf.toPseudoMetricSpace.toDist y z = @Norm.norm K nf.toNorm (y - z) := by
  let _ := nf
  exact dist_eq_norm y z

private lemma mem_nhds_iff_of_pseudoMetric {X : Type*} (ms : PseudoMetricSpace X)
    (x : X) (s : Set X) :
    s ∈ @nhds X ms.toUniformSpace.toTopologicalSpace x ↔
      ∃ ε > 0, ∀ y : X, @Dist.dist X ms.toDist y x < ε → y ∈ s := by
  let _ := ms
  rw [Metric.mem_nhds_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  simp only [Set.subset_def, Metric.mem_ball]

/-- On any finite intermediate field $L / \mathbb{Q}_\ell$ inside $\overline{\mathbb{Q}}_\ell$,
the spectral-norm local-field topology `algebraicExtensionNormedFieldTopology ℚ_[ℓ] L`
coincides with the normed-subspace topology inherited from `PadicAlgCl ℓ`. -/
theorem algebraicExtensionTopology_eq_subtype (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) :
    algebraicExtensionNormedFieldTopology ℚ_[ℓ] L =
      (inferInstance : TopologicalSpace L) := by
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦ ?_
  rw [mem_nhds_iff_of_pseudoMetric (algebraicExtensionNormedField ℚ_[ℓ] L).toPseudoMetricSpace,
    Metric.mem_nhds_iff]
  refine exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  simp only [Set.subset_def, Metric.mem_ball]
  refine ⟨fun h y hy ↦ h y ?_, fun h y hy ↦ h y ?_⟩
  · rw [dist_eq_norm_of_normedField (algebraicExtensionNormedField ℚ_[ℓ] L),
      algebraicExtension_norm_eq_subtype ℓ L, AddSubgroupClass.coe_sub, ← dist_eq_norm,
      ← Subtype.dist_eq]
    exact hy
  · rw [Subtype.dist_eq, dist_eq_norm, ← AddSubgroupClass.coe_sub,
      ← algebraicExtension_norm_eq_subtype ℓ L,
      ← dist_eq_norm_of_normedField (algebraicExtensionNormedField ℚ_[ℓ] L)]
    exact hy

/-- Every element of $L \subseteq \overline{\mathbb{Q}}_\ell$ of norm $= 1$ lies in
`unitFiltration L 0`. -/
theorem norm_eq_one_iff_mem_unitFiltration_zero (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L] (x : Lˣ) :
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    x ∈ unitFiltration L 0 ↔ ‖((x : L) : PadicAlgCl ℓ)‖ = 1 := by
  dsimp only
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  rw [mem_unitFiltration_zero]
  have hvle : ∀ u v : L,
      valuation L u ≤ valuation L v ↔ ‖(u : PadicAlgCl ℓ)‖ ≤ ‖(v : PadicAlgCl ℓ)‖ := fun u v ↦ by
    rw [← (valuation L).vle_iff_le, TauCeti.algebraicExtensionValuativeRel_vle_iff,
      algebraicExtension_norm_eq_subtype ℓ L u, algebraicExtension_norm_eq_subtype ℓ L v]
  rw [← map_one (valuation L), le_antisymm_iff, hvle, hvle, OneMemClass.coe_one, norm_one,
    ← le_antisymm_iff]

/-- Chosen height-one prime $w_{\sigma_0}$ above $\ell$ cut out by $\| \iota(x) \| < 1$. -/
def placeAboveOfEmbedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : E →+* PadicAlgCl ℓ) :
    HeightOneSpectrum (𝓞 E) :=
  (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ ι).choose

/-- Norm characterization of membership in `(placeAboveOfEmbedding ℓ ι).asIdeal`. -/
theorem mem_placeAboveOfEmbedding_iff {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : E →+* PadicAlgCl ℓ) (x : 𝓞 E) :
    x ∈ (placeAboveOfEmbedding ℓ ι).asIdeal ↔ ‖ι (x : E)‖ < 1 :=
  (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ
    ι).choose_spec.choose_spec.2.1 x

/-- `(placeAboveOfEmbedding ℓ ι).asIdeal` lies over `(ℓ : ℤ)`. -/
theorem liesOver_placeAboveOfEmbedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : E →+* PadicAlgCl ℓ) :
    (placeAboveOfEmbedding ℓ ι).asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
  (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ
    ι).choose_spec.choose_spec.1

/-- The rational prime `ℓ` belongs to `(placeAboveOfEmbedding ℓ ι).asIdeal`. -/
theorem prime_mem_placeAboveOfEmbedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : E →+* PadicAlgCl ℓ) :
    (ℓ : 𝓞 E) ∈ (placeAboveOfEmbedding ℓ ι).asIdeal := by
  rw [mem_placeAboveOfEmbedding_iff]
  have hcast : ι ((ℓ : 𝓞 E) : E) = ((ℓ : ℚ_[ℓ]) : PadicAlgCl ℓ) := by simp
  rw [hcast, PadicAlgCl.norm_extends, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)

private lemma completionHomToCoeffField_mem {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (ι : E →+* PadicAlgCl ℓ) (hιL : ∀ x : E, ι x ∈ L)
    (z : (placeAboveOfEmbedding ℓ ι).adicCompletion E) :
    (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ
      ι).choose_spec.choose z ∈ L := by
  let w := placeAboveOfEmbedding ℓ ι
  let spec :=
    (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl
      ℓ ι).choose_spec
  let κ : w.adicCompletion E →+* PadicAlgCl ℓ := spec.choose
  have hκ_cont : Continuous κ := spec.choose_spec.2.2.2.1
  have hκ_alg : ∀ x : E, κ (algebraMap E (w.adicCompletion E) x) = ι x := spec.choose_spec.2.2.2.2
  have _ : CompleteSpace L := FiniteDimensional.completeSpace ℚ_[ℓ] L
  have hL_closed : IsClosed (L : Set (PadicAlgCl ℓ)) := by
    refine IsComplete.isClosed ?_
    rw [← Subtype.range_coe (s := (L : Set (PadicAlgCl ℓ)))]
    exact (Isometry.isUniformInducing (f := (Subtype.val : L → PadicAlgCl ℓ))
      fun _ _ ↦ rfl).isComplete_range
  have hsub : Set.range ((HeightOneSpectrum.adicCompletion.equiv E w).symm ∘
      UniformSpace.Completion.coe' (α := WithVal (w.valuation E))) ⊆
      κ ⁻¹' (L : Set (PadicAlgCl ℓ)) := by
    rintro _ ⟨x, rfl⟩
    change κ (HeightOneSpectrum.adicCompletion.ofCompletion (x : (w.valuation E).Completion)) ∈ L
    have halg : HeightOneSpectrum.adicCompletion.ofCompletion (x : (w.valuation E).Completion) =
        algebraMap E (w.adicCompletion E) (WithVal.equiv (w.valuation E) x) := by
      apply HeightOneSpectrum.adicCompletion.ext
      rw [HeightOneSpectrum.algebraMap_adicCompletion_toCompletion]
      change (x : (w.valuation E).Completion) =
        (((WithVal.equiv (w.valuation E)).symm (WithVal.equiv (w.valuation E) x) :
          WithVal (w.valuation E)) : (w.valuation E).Completion)
      rw [RingEquiv.symm_apply_apply]
    rw [halg, hκ_alg]
    exact hιL _
  have hdense : DenseRange ((HeightOneSpectrum.adicCompletion.equiv E w).symm ∘
      UniformSpace.Completion.coe' (α := WithVal (w.valuation E))) :=
    (RingEquiv.surjective (HeightOneSpectrum.adicCompletion.equiv E w).symm).denseRange.comp
      (UniformSpace.Completion.denseRange_coe (α := WithVal (w.valuation E)))
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion E w)
  exact closure_minimal hsub (hL_closed.preimage hκ_cont) (hdense z)

/-- Continuous completion ring homomorphism $(E_{w_\iota}) \to+* L$ factoring the completion map to
`PadicAlgCl ℓ` whenever $\iota(E) \subseteq L$. -/
def completionHomToCoeffField {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (ι : E →+* PadicAlgCl ℓ) (hιL : ∀ x : E, ι x ∈ L) :
    (placeAboveOfEmbedding ℓ ι).adicCompletion E →+* L :=
  ((NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ
    ι).choose_spec.choose).codRestrict L.toSubring (completionHomToCoeffField_mem ℓ L ι hιL)

/-- Continuity of `completionHomToCoeffField`. -/
theorem continuous_completionHomToCoeffField {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (ι : E →+* PadicAlgCl ℓ) (hιL : ∀ x : E, ι x ∈ L) :
    Continuous (completionHomToCoeffField ℓ L ι hιL) :=
  Continuous.subtype_mk
    (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ
      ι).choose_spec.choose_spec.2.2.2.1 _

/-- Compatibility of `completionHomToCoeffField` with `algebraMap E _`. -/
@[simp]
theorem completionHomToCoeffField_algebraMap {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (ι : E →+* PadicAlgCl ℓ) (hιL : ∀ x : E, ι x ∈ L) (x : E) :
    (completionHomToCoeffField ℓ L ι hιL
      (algebraMap E ((placeAboveOfEmbedding ℓ ι).adicCompletion E) x) : PadicAlgCl ℓ) = ι x :=
  (NumberField.exists_heightOneSpectrum_and_continuous_adicCompletion_to_padicAlgCl ℓ
    ι).choose_spec.choose_spec.2.2.2.2 x

/-- Every unit in $K_w$ of valuation $1$ maps under any continuous ring homomorphism
$\kappa : K_w \to+* L$ to a unit in `unitFiltration L 0`. -/
private lemma unitsMap_mem_unitFiltration_zero_of_valued_eq_one
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} [FiniteDimensional ℚ_[ℓ] L]
    {w : HeightOneSpectrum (𝓞 E)} (κ : w.adicCompletion E →+* L) (hκ : Continuous κ)
    {u : (w.adicCompletion E)ˣ} (hu : Valued.v (u : w.adicCompletion E) = 1) :
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    Units.map κ.toMonoidHom u ∈ unitFiltration L 0 := by
  dsimp only
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have _ : Finite (𝓞 E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hκ' : @Continuous (w.adicCompletion E) L _
      (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L) κ := by
    rw [algebraicExtensionTopology_eq_subtype ℓ L]; exact hκ
  have hu0 : u ∈ unitFiltration (w.adicCompletion E) 0 :=
    (w.mem_unitFiltration_zero_adicCompletion_iff (K := E)).mpr hu
  rw [mem_unitFiltration_zero] at hu0 ⊢
  rw [← map_one (valuation (w.adicCompletion E)), le_antisymm_iff,
    ← (valuation (w.adicCompletion E)).vle_iff_le,
    ← (valuation (w.adicCompletion E)).vle_iff_le] at hu0
  rw [← map_one (valuation L), le_antisymm_iff, ← (valuation L).vle_iff_le,
    ← (valuation L).vle_iff_le]
  change κ (u : w.adicCompletion E) ≤ᵥ 1 ∧ 1 ≤ᵥ κ (u : w.adicCompletion E)
  rw [← map_one κ, κ.map_vle_map_iff_of_continuous hκ', κ.map_vle_map_iff_of_continuous hκ']
  exact hu0

/-- In any nonarchimedean local field $L$, an element $x \in L^\times$ whose $N$-th power
($N \ge 1$) lies in `unitFiltration L 0` already lies in `unitFiltration L 0`. -/
private lemma mem_unitFiltration_zero_of_pow_mem {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {x : Lˣ} {N : ℕ} (hN : 0 < N)
    (hx : x ^ N ∈ unitFiltration L 0) : x ∈ unitFiltration L 0 := by
  rw [mem_unitFiltration_zero] at hx ⊢
  rw [Units.val_pow_eq_pow_val, map_pow] at hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ zero_le hlt hN.ne').ne hx
  · exact (one_lt_pow₀ hgt hN.ne').ne hx.symm

/-- Construct the $\ell$-adic idelic avatar $\psi_\ell : C_E \to^* L^\times$ of an algebraic ideal
character $\omega_{\mathrm{alg}} : I^{\mathfrak{f}} \to^* M^\times$ of infinity weight $a$, valued
in $\mathcal{O}_L^\times$ (`unitFiltration L 0`), trivial on infinite completions, and continuous.
-/
theorem exists_ideleClass_padicAvatar {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ)
    (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (a : (E →+* ℂ) → Fin 1 → ℤ)
    {𝔣 : Modulus E}
    (M : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ M]
    (hemb_M : ∀ (σ₀ : E →+* AlgebraicClosure ℚ) (x : E), σ₀ x ∈ M)
    (ω_alg : idealsPrimeTo 𝔣 →* Mˣ)
    (hprinc_ω : ∀ (x : Eˣ) (hx : IsCongrOne 𝔣 x),
      ((ω_alg ⟨toPrincipalIdeal (𝓞 E) E x, hx.toPrincipalIdeal_mem_idealsPrimeTo⟩ :
          M) : AlgebraicClosure ℚ) =
        ∏ σ₀ : E →+* AlgebraicClosure ℚ, σ₀ (x : E) ^ (a (i_inf.comp σ₀) 0)) :
    let L := avatarCoeffField ℓ M i_ℓ
    let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
    let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
    let _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
    ∃ ψ_ℓ : IdeleClassGroup (𝓞 E) E →* Lˣ,
      Continuous ψ_ℓ ∧
      (∀ c : IdeleClassGroup (𝓞 E) E, ψ_ℓ c ∈ unitFiltration L 0) ∧
      (∀ (z : IdeleGroup (𝓞 E) E) (hz : z ∈ ideleCongrOneSubgroup 𝔣),
        ψ_ℓ z =
          Units.map (coeffFieldFromNumberField ℓ M i_ℓ).toMonoidHom
            (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
              toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz⟩) *
          ∏ σ₀ : E →+* AlgebraicClosure ℚ,
            Units.map (completionHomToCoeffField ℓ L (i_ℓ.comp σ₀)
                (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)).toMonoidHom
              ((placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)).ideleFiniteCoord z) ^
              (-a (i_inf.comp σ₀) 0)) ∧
      (∀ (w : InfinitePlace E) (u : w.Completionˣ),
        ψ_ℓ (IdeleClassGroup.ofCompletion (𝓞 E) E w u) = 1) := by
  classical
  let L := avatarCoeffField ℓ M i_ℓ
  let jM : M →+* L := coeffFieldFromNumberField ℓ M i_ℓ
  let wOf : (E →+* AlgebraicClosure ℚ) → HeightOneSpectrum (𝓞 E) :=
    fun σ₀ ↦ placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀)
  let κOf : ∀ σ₀ : E →+* AlgebraicClosure ℚ, (wOf σ₀).adicCompletion E →+* L :=
    fun σ₀ ↦ completionHomToCoeffField ℓ L (i_ℓ.comp σ₀)
      (fun x ↦ map_mem_avatarCoeffField ℓ M i_ℓ ⟨σ₀ x, hemb_M σ₀ x⟩)
  let Φ : ideleCongrOneSubgroup 𝔣 →* Lˣ :=
    { toFun := fun z ↦
        Units.map jM.toMonoidHom
          (ω_alg ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z.1),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo z.2⟩) *
        ∏ σ₀ : E →+* AlgebraicClosure ℚ,
          Units.map (κOf σ₀).toMonoidHom ((wOf σ₀).ideleFiniteCoord z.1) ^ (-a (i_inf.comp σ₀) 0)
      map_one' := by
        have hI1 : (⟨FiniteAdeleRing.toFractionalIdeal
              (IdeleGroup.toFiniteIdele (𝓞 E) E (1 : ideleCongrOneSubgroup 𝔣).1),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo
              (1 : ideleCongrOneSubgroup 𝔣).2⟩ : idealsPrimeTo 𝔣) = 1 :=
          Subtype.ext (by simp)
        rw [hI1, map_one, map_one, one_mul]
        exact Finset.prod_eq_one fun σ₀ _ ↦ by simp
      map_mul' := fun z₁ z₂ ↦ by
        have hI : (⟨FiniteAdeleRing.toFractionalIdeal
              (IdeleGroup.toFiniteIdele (𝓞 E) E (z₁ * z₂).1),
            toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo (z₁ * z₂).2⟩ : idealsPrimeTo 𝔣) =
            ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z₁.1),
              toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo z₁.2⟩ *
            ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z₂.1),
              toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo z₂.2⟩ :=
          Subtype.ext (by simp [Subgroup.coe_mul, map_mul])
        rw [hI, map_mul, map_mul]
        have hprod : (∏ σ₀ : E →+* AlgebraicClosure ℚ,
            Units.map (κOf σ₀).toMonoidHom ((wOf σ₀).ideleFiniteCoord (z₁ * z₂).1) ^
              (-a (i_inf.comp σ₀) 0)) =
            (∏ σ₀ : E →+* AlgebraicClosure ℚ,
              Units.map (κOf σ₀).toMonoidHom ((wOf σ₀).ideleFiniteCoord z₁.1) ^
                (-a (i_inf.comp σ₀) 0)) *
            (∏ σ₀ : E →+* AlgebraicClosure ℚ,
              Units.map (κOf σ₀).toMonoidHom ((wOf σ₀).ideleFiniteCoord z₂.1) ^
                (-a (i_inf.comp σ₀) 0)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun σ₀ _ ↦ by
            rw [Subgroup.coe_mul, map_mul, map_mul, mul_zpow]
        rw [hprod]
        exact mul_mul_mul_comm _ _ _ _ }
  have hΦ_princ : ∀ (β : Eˣ) (hβ : IdeleGroup.unitEmbedding (𝓞 E) E β ∈ ideleCongrOneSubgroup 𝔣),
      Φ ⟨_, hβ⟩ = 1 := by
    intro β hβ
    have hβ_congr : IsCongrOne 𝔣 β := unitEmbedding_mem_ideleCongrOneSubgroup_iff.mp hβ
    apply Units.ext
    apply Subtype.ext
    have hI_eq : (⟨FiniteAdeleRing.toFractionalIdeal
          (IdeleGroup.toFiniteIdele (𝓞 E) E (IdeleGroup.unitEmbedding (𝓞 E) E β)),
        toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hβ⟩ : idealsPrimeTo 𝔣) =
        ⟨toPrincipalIdeal (𝓞 E) E β, hβ_congr.toPrincipalIdeal_mem_idealsPrimeTo⟩ :=
      Subtype.ext (by simp)
    change ((Φ ⟨_, hβ⟩ : Lˣ) : PadicAlgCl ℓ) = 1
    dsimp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk]
    have hcoe_jM : ((Units.map jM.toMonoidHom
          (ω_alg ⟨toPrincipalIdeal (𝓞 E) E β,
            hβ_congr.toPrincipalIdeal_mem_idealsPrimeTo⟩) : Lˣ) : PadicAlgCl ℓ) =
        i_ℓ (∏ σ₀ : E →+* AlgebraicClosure ℚ, σ₀ (β : E) ^ (a (i_inf.comp σ₀) 0)) := by
      change (jM (ω_alg _) : PadicAlgCl ℓ) = _
      rw [coe_coeffFieldFromNumberField, hprinc_ω β hβ_congr]
    have hcoe_prod : ∀ g : (E →+* AlgebraicClosure ℚ) → Lˣ,
        (((∏ σ₀, g σ₀ : Lˣ) : L) : PadicAlgCl ℓ) = ∏ σ₀, ((g σ₀ : L) : PadicAlgCl ℓ) :=
      fun g ↦ by change L.val (Units.coeHom L (∏ σ₀, g σ₀)) = _; rw [map_prod, map_prod]; rfl
    rw [hI_eq, Units.val_mul, IntermediateField.coe_mul, hcoe_jM, map_prod, hcoe_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ₀ _ ↦ ?_
    have hκ_β : (((Units.map (κOf σ₀).toMonoidHom
          ((wOf σ₀).ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E β))) ^
          (-a (i_inf.comp σ₀) 0) : Lˣ) : PadicAlgCl ℓ) =
        (i_ℓ (σ₀ (β : E))) ^ (-a (i_inf.comp σ₀) 0) := by
      change L.val (((Units.map (κOf σ₀).toMonoidHom
        ((wOf σ₀).ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 E) E β))) ^
        (-a (i_inf.comp σ₀) 0) : Lˣ) : L) = _
      rw [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding, Units.val_zpow_eq_zpow_val, map_zpow₀]
      change (κOf σ₀ (algebraMap E ((wOf σ₀).adicCompletion E) (β : E)) : PadicAlgCl ℓ) ^
        (-a (i_inf.comp σ₀) 0) = _
      rw [completionHomToCoeffField_algebraMap]; rfl
    have hne : i_ℓ (σ₀ (β : E)) ≠ 0 := (map_ne_zero i_ℓ).mpr ((map_ne_zero σ₀).mpr β.ne_zero)
    rw [hκ_β, map_zpow₀ i_ℓ, ← zpow_add₀ hne, add_neg_cancel, zpow_zero]
  have hΦ_indep : ∀ (x : IdeleGroup (𝓞 E) E) (α₁ α₂ : Eˣ)
      (h₁ : IdeleGroup.unitEmbedding (𝓞 E) E α₁ * x ∈ ideleCongrOneSubgroup 𝔣)
      (h₂ : IdeleGroup.unitEmbedding (𝓞 E) E α₂ * x ∈ ideleCongrOneSubgroup 𝔣),
      Φ ⟨_, h₁⟩ = Φ ⟨_, h₂⟩ := fun x α₁ α₂ h₁ h₂ ↦ by
    have h₁₂ : IdeleGroup.unitEmbedding (𝓞 E) E (α₁ * α₂⁻¹) ∈ ideleCongrOneSubgroup 𝔣 := by
      convert (ideleCongrOneSubgroup 𝔣).mul_mem h₁ ((ideleCongrOneSubgroup 𝔣).inv_mem h₂) using 1
      rw [map_mul, map_inv]; group
    have hsplit : (⟨_, h₁⟩ : ideleCongrOneSubgroup 𝔣) = ⟨_, h₁₂⟩ * ⟨_, h₂⟩ :=
      Subtype.ext (by simp only [Subgroup.coe_mul, map_mul, map_inv]; group)
    rw [hsplit, map_mul, hΦ_princ _ h₁₂, one_mul]
  let ψ_idele : IdeleGroup (𝓞 E) E →* Lˣ :=
    { toFun := fun x ↦
        Φ ⟨_, (exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔣 x).choose_spec⟩
      map_one' := by
        rw [hΦ_indep 1 _ 1 _ (by simp)]
        exact (congrArg Φ (Subtype.ext (by simp))).trans (map_one Φ)
      map_mul' := fun x y ↦ by
        obtain ⟨α₁, h₁⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔣 x
        obtain ⟨α₂, h₂⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔣 y
        have hmul : IdeleGroup.unitEmbedding (𝓞 E) E (α₁ * α₂) * (x * y) =
            (IdeleGroup.unitEmbedding (𝓞 E) E α₁ * x) *
              (IdeleGroup.unitEmbedding (𝓞 E) E α₂ * y) := by rw [map_mul, mul_mul_mul_comm]
        have h₁₂ : IdeleGroup.unitEmbedding (𝓞 E) E (α₁ * α₂) * (x * y) ∈
            ideleCongrOneSubgroup 𝔣 := hmul ▸ (ideleCongrOneSubgroup 𝔣).mul_mem h₁ h₂
        rw [hΦ_indep (x * y) _ (α₁ * α₂) _ h₁₂, hΦ_indep x _ α₁ _ h₁, hΦ_indep y _ α₂ _ h₂,
          ← map_mul]
        exact congrArg Φ (Subtype.ext hmul) }
  have hψ_idele_mem : ∀ (z : IdeleGroup (𝓞 E) E) (hz : z ∈ ideleCongrOneSubgroup 𝔣),
      ψ_idele z = Φ ⟨z, hz⟩ := fun z hz ↦ by
    change Φ _ = Φ ⟨z, hz⟩
    rw [hΦ_indep z _ 1 _ (by simpa using hz)]
    exact congrArg Φ (Subtype.ext (by simp))
  let ψ_ℓ : IdeleClassGroup (𝓞 E) E →* Lˣ :=
    QuotientGroup.lift _ ψ_idele fun y hy ↦ by
      obtain ⟨β, rfl⟩ := hy
      rw [MonoidHom.mem_ker]
      change Φ _ = 1
      rw [hΦ_indep _ _ β⁻¹ _ (by simp)]
      exact (congrArg Φ (Subtype.ext (by simp))).trans (map_one Φ)
  have hψ_congr : ∀ (z : IdeleGroup (𝓞 E) E) (hz : z ∈ ideleCongrOneSubgroup 𝔣),
      ψ_ℓ z = Φ ⟨z, hz⟩ := fun z hz ↦ (QuotientGroup.lift_mk _ _ _).trans (hψ_idele_mem z hz)
  have hψ_ray_formula : ∀ z ∈ ideleCongruenceSubgroup 𝔣,
      ψ_ℓ z = ∏ σ₀ : E →+* AlgebraicClosure ℚ,
        Units.map (κOf σ₀).toMonoidHom ((wOf σ₀).ideleFiniteCoord z) ^ (-a (i_inf.comp σ₀) 0) := by
    intro z hz
    have hz1 : z ∈ ideleCongrOneSubgroup 𝔣 :=
      ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔣 hz
    rw [hψ_congr z hz1]
    dsimp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk]
    have hI1 : (⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 E) E z),
        toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hz1⟩ : idealsPrimeTo 𝔣) = 1 := by
      apply Subtype.ext
      dsimp only [OneMemClass.coe_one]
      rw [toFractionalIdeal_toFiniteIdele_eq_one_iff]
      exact fun v ↦ ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz v
    rw [hI1, map_one, map_one, one_mul]
  have hψ_inf : ∀ (w : InfinitePlace E) (u : w.Completionˣ),
      ψ_ℓ (IdeleClassGroup.ofCompletion (𝓞 E) E w u) = 1 := fun w u ↦ by
    have hmem : IdeleGroup.ofCompletion (𝓞 E) E w u ∈ ideleCongruenceSubgroup 𝔣 := by
      refine mem_ideleCongruenceSubgroup_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        fun ⟨w', hw'⟩ _ ↦ False.elim (InfinitePlace.not_isReal_iff_isComplex.mpr
          (IsTotallyComplex.isComplex w') hw')⟩
    change ψ_ℓ (IdeleGroup.ofCompletion (𝓞 E) E w u : IdeleClassGroup (𝓞 E) E) = 1
    rw [hψ_ray_formula _ hmem]
    exact Finset.prod_eq_one fun σ₀ _ ↦ by simp [HeightOneSpectrum.ideleFiniteCoord_ofCompletion]
  let _ := algebraicExtensionValuativeRel ℚ_[ℓ] L
  let _ := algebraicExtensionNormedFieldTopology ℚ_[ℓ] L
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have hψ_ray_int : ∀ z ∈ ideleCongruenceSubgroup 𝔣, ψ_ℓ z ∈ unitFiltration L 0 := fun z hz ↦ by
    rw [hψ_ray_formula z hz]
    refine Subgroup.prod_mem _ fun σ₀ _ ↦ Subgroup.zpow_mem _ ?_ _
    exact unitsMap_mem_unitFiltration_zero_of_valued_eq_one ℓ (κOf σ₀)
      (continuous_completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) _)
      (ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hz (wOf σ₀))
  have hψ_int : ∀ c : IdeleClassGroup (𝓞 E) E, ψ_ℓ c ∈ unitFiltration L 0 := fun c ↦ by
    let _ : Fintype (RayClassGroup 𝔣) := Fintype.ofFinite (RayClassGroup 𝔣)
    have hmem_ray : c ^ Fintype.card (RayClassGroup 𝔣) ∈ raySubgroup 𝔣 := by
      rw [← TauCeti.GlobalNumberFields.ker_rayClassQuotient, MonoidHom.mem_ker, map_pow,
        pow_card_eq_one]
    obtain ⟨z, hz, hzc⟩ := mem_raySubgroup_iff.mp hmem_ray
    exact mem_unitFiltration_zero_of_pow_mem Fintype.card_pos
      (by rw [← map_pow, ← hzc]; exact hψ_ray_int z hz)
  have hψ_cont : Continuous ψ_ℓ := by
    refine continuous_of_continuousAt_one ψ_ℓ fun U hU ↦ ?_
    rw [map_one] at hU
    obtain ⟨m, -, hmU⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hU
    have hopen_Um : IsOpen (unitFiltration L m : Set Lˣ) := isOpen_unitFiltration m
    have hbasis : ∀ σ₀ : E →+* AlgebraicClosure ℚ,
        ∃ k : ℕ, ∀ u ∈ unitFiltration ((wOf σ₀).adicCompletion E) k,
          Units.map (κOf σ₀).toMonoidHom u ^ (-a (i_inf.comp σ₀) 0) ∈ unitFiltration L m := by
      intro σ₀
      have _ : Finite (𝓞 E ⧸ (wOf σ₀).asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient (wOf σ₀).ne_bot
      have hcont_κ : @Continuous _ L _ (algebraicExtensionNormedFieldTopology ℚ_[ℓ] L)
          (κOf σ₀) := by
        rw [algebraicExtensionTopology_eq_subtype ℓ L]
        exact continuous_completionHomToCoeffField ℓ L (i_ℓ.comp σ₀) _
      have hcont_term : Continuous (fun u : ((wOf σ₀).adicCompletion E)ˣ ↦
          Units.map (κOf σ₀).toMonoidHom u ^ (-a (i_inf.comp σ₀) 0)) :=
        (continuous_zpow _).comp (Continuous.units_map _ hcont_κ)
      have hnhds : (fun u : ((wOf σ₀).adicCompletion E)ˣ ↦
          Units.map (κOf σ₀).toMonoidHom u ^ (-a (i_inf.comp σ₀) 0)) ⁻¹'
            (unitFiltration L m : Set Lˣ) ∈ 𝓝 1 :=
        hcont_term.continuousAt (by simpa using hopen_Um.mem_nhds (one_mem _))
      obtain ⟨k, -, hk⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp hnhds
      exact ⟨k, fun u hu ↦ hk hu⟩
    choose kOf hkOf using hbasis
    let k : ℕ := Finset.univ.sup kOf
    let 𝔪_k : Modulus E :=
      { finitePart := 𝔣.finitePart * (Ideal.span {(ℓ : 𝓞 E)}) ^ k
        finitePart_ne_bot := mul_ne_zero 𝔣.finitePart_ne_bot
          (pow_ne_zero k (by
            rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
            exact Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero))
        infinitePart := 𝔣.infinitePart }
    have hdvd_k : 𝔣 ∣ 𝔪_k := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.rfl⟩
    refine Filter.mem_map.mpr (Filter.mem_of_superset
      ((isOpen_raySubgroup 𝔪_k).mem_nhds (one_mem _)) ?_)
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_raySubgroup_iff.mp hc
    apply hmU
    change ψ_ℓ z ∈ unitFiltration L m
    rw [hψ_ray_formula z (ideleCongruenceSubgroup_antitone hdvd_k hz)]
    refine Subgroup.prod_mem _ fun σ₀ _ ↦ hkOf σ₀ _ ?_
    have hk_exp : kOf σ₀ ≤ 𝔪_k.exponent (wOf σ₀) := by
      refine (Finset.le_sup (Finset.mem_univ σ₀)).trans ?_
      rw [← 𝔪_k.pow_dvd_finitePart_iff_le_exponent]
      have hdvd1 : (wOf σ₀).asIdeal ∣ Ideal.span {(ℓ : 𝓞 E)} :=
        Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (prime_mem_placeAboveOfEmbedding ℓ (i_ℓ.comp σ₀))))
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd1 k) _
    exact unitFiltration_antitone hk_exp
      (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hz (wOf σ₀))
  exact ⟨ψ_ℓ, hψ_cont, hψ_int, fun z hz ↦ hψ_congr z hz, hψ_inf⟩

end GlobalAvatar

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
