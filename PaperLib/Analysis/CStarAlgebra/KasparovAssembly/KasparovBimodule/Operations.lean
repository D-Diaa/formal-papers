/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.KasparovBimodule.Homotopy
public import TauCeti.NoncommutativeGeometry.FredholmModule.Basic

/-!
# Pullback, Direct Sums, Fredholm Module Equivalence, and `ℓ²(ℕ, ℂ)` Witnesses

This module develops contravariant pullback (`comap`) and orthogonal block-diagonal direct sums
(`directSum`) of odd Kasparov `(A, B)`-bimodules, establishes the canonical bijection at `B = ℂ`
with Connes' odd Fredholm modules `TauCeti.FredholmModule A H` (and its compatibility with
real-part symmetrization), and provides nontrivial positive and negative non-vacuity witnesses on
`ℓ²(ℕ, ℂ)`.

## Main declarations

* `CStarModule.KasparovBimodule.comap`, `CStarModule.KasparovBimodule.comap_id`,
  `CStarModule.KasparovBimodule.comap_comp`, `CStarModule.KasparovBimodule.UnitarilyEquiv.comap`,
  and `CStarModule.KasparovBimodule.OperatorHomotopic.comap`: contravariant pullback along
  `⋆`-homomorphisms preserving degeneracy, unitary equivalence, and operator homotopy.
* `CStarModule.KasparovBimodule.directSum`,
  `CStarModule.KasparovBimodule.isSelfAdjointCycle_directSum_iff`,
  `CStarModule.KasparovBimodule.isDegenerate_directSum_iff`,
  `CStarModule.KasparovBimodule.conj_directSum`,
  `CStarModule.KasparovBimodule.UnitarilyEquiv.directSum`,
  `CStarModule.KasparovBimodule.OperatorHomotopic.directSum`, and
  `CStarModule.KasparovBimodule.comap_directSum`: orthogonal direct sums of odd Kasparov
  bimodules.
* `CStarModule.KasparovBimodule.toFredholmModule`,
  `CStarModule.KasparovBimodule.ofFredholmModule`,
  `CStarModule.KasparovBimodule.selfAdjointEquivFredholmModule`,
  `CStarModule.KasparovBimodule.toFredholmModuleOfRealPart`, and
  `CStarModule.KasparovBimodule.toFredholmModuleOfRealPart_eq_symmetrize`: canonical equivalence
  at `B = ℂ` with `TauCeti.FredholmModule A H`.
* `CStarModule.scalarStarRep`, `CStarModule.rankOneDefectKasparovLpNat`,
  `CStarModule.exists_isDegenerate_and_not_isDegenerate_lp_nat`,
  `CStarModule.exists_pair_not_mul_self_sub_one_mem_compactIdeal_lp_nat`, and
  `CStarModule.exists_isSelfAdjointCycle_and_not_isSelfAdjointCycle_lp_nat`: nontrivial positive
  and negative witnesses on `lp (fun _ : ℕ ↦ ℂ) 2`.
-/

@[expose] public section

open scoped ComplexStarModule ComplexOrder
open WithCStarModule
open PaperLib.CStarModule.KasparovBimodule

namespace CStarModule

namespace KasparovBimodule

/-! ### Contravariant Pullback and Orthogonal Direct Sums -/

section ComapAndDirectSum
variable {A A' A'' B E E₁ E₂ F₁ F₂ : Type*}
  [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalNonAssocSemiring A'] [Module ℂ A'] [Star A']
  [NonUnitalNonAssocSemiring A''] [Module ℂ A''] [Star A'']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul B E₁] [CStarModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul B E₂] [CStarModule B E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul B F₁] [CStarModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul B F₂] [CStarModule B F₂]

/-- Contravariant pullback `(φ ∘ ψ, F)` of an odd Kasparov `(A, B)`-bimodule along `ψ`. -/
def comap (M : KasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A) : KasparovBimodule A' B E where
  rep := M.rep.comp ψ
  operator := M.operator
  skew_mem_compactIdeal a' := M.skew_mem_compactIdeal (ψ a')
  mul_self_sub_one_mem_compactIdeal a' := M.mul_self_sub_one_mem_compactIdeal (ψ a')
  commutator_mem_compactIdeal a' := M.commutator_mem_compactIdeal (ψ a')

/-- The representation of the pullback `M.comap ψ` is the composition `M.rep.comp ψ`. -/
lemma comap_rep (M : KasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A) :
    (M.comap ψ).rep = M.rep.comp ψ := rfl

@[simp, grind =] lemma comap_rep_apply (M : KasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A)
    (a' : A') : (M.comap ψ).rep a' = M.rep (ψ a') := rfl

@[simp, grind =] lemma comap_operator (M : KasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A) :
    (M.comap ψ).operator = M.operator := rfl

/-- Pulling back along the identity `⋆`-homomorphism is the identity. -/
@[simp, grind =] theorem comap_id (M : KasparovBimodule A B E) :
    M.comap (NonUnitalStarAlgHom.id ℂ A) = M := by ext <;> rfl

/-- Contravariant functoriality of `KasparovBimodule.comap`. -/
theorem comap_comp (M : KasparovBimodule A B E) (ψ : A' →⋆ₙₐ[ℂ] A)
    (χ : A'' →⋆ₙₐ[ℂ] A') : M.comap (ψ.comp χ) = (M.comap ψ).comap χ := by ext <;> rfl

/-- Pullback preserves self-adjointness of odd Kasparov cycles. -/
@[simp, grind =] theorem isSelfAdjointCycle_comap_iff (M : KasparovBimodule A B E)
    (ψ : A' →⋆ₙₐ[ℂ] A) : (M.comap ψ).IsSelfAdjointCycle ↔ M.IsSelfAdjointCycle := Iff.rfl

/-- Pullback along any `⋆`-homomorphism preserves degeneracy. -/
theorem IsDegenerate.comap {M : KasparovBimodule A B E} (hM : M.IsDegenerate)
    (ψ : A' →⋆ₙₐ[ℂ] A) : (M.comap ψ).IsDegenerate := fun a' ↦ hM (ψ a')

/-- Pullback commutes with unitary conjugation. -/
theorem comap_conj (M : KasparovBimodule A B E₁) (ψ : A' →⋆ₙₐ[ℂ] A)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).comap ψ = (M.comap ψ).conj U := by ext <;> rfl

/-- Pullback preserves unitary equivalence. -/
theorem UnitarilyEquiv.comap {M₁ : KasparovBimodule A B E₁} {M₂ : KasparovBimodule A B E₂}
    (h : UnitarilyEquiv M₁ M₂) (ψ : A' →⋆ₙₐ[ℂ] A) :
    UnitarilyEquiv (M₁.comap ψ) (M₂.comap ψ) := by
  obtain ⟨U, rfl⟩ := h; exact ⟨U, (M₁.comap_conj ψ U).symm⟩

/-- Pullback preserves operator homotopy. -/
theorem OperatorHomotopic.comap {M₀ M₁ : KasparovBimodule A B E}
    (h : OperatorHomotopic M₀ M₁) (ψ : A' →⋆ₙₐ[ℂ] A) :
    OperatorHomotopic (M₀.comap ψ) (M₁.comap ψ) := by
  obtain ⟨hrep, F, h0, h1, hF⟩ := h
  exact ⟨by rw [comap_rep, comap_rep, hrep], F, h0, h1, fun t a' ↦ hF t (ψ a')⟩

/-- Orthogonal block-diagonal direct sum `(φ₁ ⊕ φ₂, F₁ ⊕ F₂)` on `C⋆ᵐᵒᵈ(B, E₁ × E₂)`. -/
noncomputable def directSum (M₁ : KasparovBimodule A B E₁) (M₂ : KasparovBimodule A B E₂) :
    KasparovBimodule A B C⋆ᵐᵒᵈ(B, E₁ × E₂) where
  rep := (NonUnitalStarAlgHom.ofClass AdjointableMap.prodMapStarAlgHom).comp
    (NonUnitalStarAlgHom.prod M₁.rep M₂.rep)
  operator := AdjointableMap.prodMap M₁.operator M₂.operator
  skew_mem_compactIdeal a :=
    (AdjointableEnd.prodMap_pair_compact (M₁.skew_mem_compactIdeal a)
      (M₁.mul_self_sub_one_mem_compactIdeal a) (M₁.commutator_mem_compactIdeal a)
      (M₂.skew_mem_compactIdeal a) (M₂.mul_self_sub_one_mem_compactIdeal a)
      (M₂.commutator_mem_compactIdeal a)).1
  mul_self_sub_one_mem_compactIdeal a :=
    (AdjointableEnd.prodMap_pair_compact (M₁.skew_mem_compactIdeal a)
      (M₁.mul_self_sub_one_mem_compactIdeal a) (M₁.commutator_mem_compactIdeal a)
      (M₂.skew_mem_compactIdeal a) (M₂.mul_self_sub_one_mem_compactIdeal a)
      (M₂.commutator_mem_compactIdeal a)).2.1
  commutator_mem_compactIdeal a :=
    (AdjointableEnd.prodMap_pair_compact (M₁.skew_mem_compactIdeal a)
      (M₁.mul_self_sub_one_mem_compactIdeal a) (M₁.commutator_mem_compactIdeal a)
      (M₂.skew_mem_compactIdeal a) (M₂.mul_self_sub_one_mem_compactIdeal a)
      (M₂.commutator_mem_compactIdeal a)).2.2

/-- The representation of `M₁.directSum M₂` is the block-diagonal product of `M₁.rep` and
`M₂.rep`. -/
lemma directSum_rep (M₁ : KasparovBimodule A B E₁) (M₂ : KasparovBimodule A B E₂) :
    (M₁.directSum M₂).rep =
      (NonUnitalStarAlgHom.ofClass AdjointableMap.prodMapStarAlgHom).comp
        (NonUnitalStarAlgHom.prod M₁.rep M₂.rep) := rfl

@[simp, grind =] lemma directSum_rep_apply (M₁ : KasparovBimodule A B E₁)
    (M₂ : KasparovBimodule A B E₂) (a : A) :
    (M₁.directSum M₂).rep a = AdjointableMap.prodMap (M₁.rep a) (M₂.rep a) := rfl

@[simp, grind =] lemma directSum_operator (M₁ : KasparovBimodule A B E₁)
    (M₂ : KasparovBimodule A B E₂) :
    (M₁.directSum M₂).operator = AdjointableMap.prodMap M₁.operator M₂.operator := rfl

/-- A direct sum of odd Kasparov bimodules is self-adjoint iff both summands are self-adjoint. -/
@[simp, grind =] theorem isSelfAdjointCycle_directSum_iff (M₁ : KasparovBimodule A B E₁)
    (M₂ : KasparovBimodule A B E₂) :
    (M₁.directSum M₂).IsSelfAdjointCycle ↔ M₁.IsSelfAdjointCycle ∧ M₂.IsSelfAdjointCycle := by
  let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hsub : AdjointableMap.prodMap (star M₁.operator - M₁.operator)
        (star M₂.operator - M₂.operator) = 0 := by
      change f (star (M₁.operator, M₂.operator) - (M₁.operator, M₂.operator)) = 0
      rw [map_sub, map_star]; exact sub_eq_zero.mpr h.star_eq
    obtain ⟨h₁, h₂⟩ := AdjointableMap.prodMap_eq_zero_iff.mp hsub
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  · change star (f (M₁.operator, M₂.operator)) = f (M₁.operator, M₂.operator)
    rw [← map_star]; exact congrArg f (Prod.ext h₁.star_eq h₂.star_eq)

/-- A direct sum of odd Kasparov bimodules is degenerate iff both summands are degenerate. -/
@[simp, grind =] theorem isDegenerate_directSum_iff (M₁ : KasparovBimodule A B E₁)
    (M₂ : KasparovBimodule A B E₂) :
    (M₁.directSum M₂).IsDegenerate ↔ M₁.IsDegenerate ∧ M₂.IsDegenerate := by
  simp only [isDegenerate_iff, directSum_operator, directSum_rep_apply, ← forall_and]
  refine forall_congr' fun a ↦ ?_
  obtain ⟨e₁, e₂, e₃⟩ :=
    AdjointableMap.prodMap_defects_eq M₁.operator (M₁.rep a) M₂.operator (M₂.rep a)
  rw [e₁, e₂, e₃]; simp only [AdjointableMap.prodMap_eq_zero_iff]; tauto

/-- Block-diagonal unitary conjugation distributes over `KasparovBimodule.directSum`. -/
theorem conj_directSum (M₁ : KasparovBimodule A B E₁) (M₂ : KasparovBimodule A B E₂)
    (U₁ : UnitaryEquiv B E₁ F₁) (U₂ : UnitaryEquiv B E₂ F₂) :
    (M₁.directSum M₂).conj (U₁.prodMap U₂) = (M₁.conj U₁).directSum (M₂.conj U₂) := by
  ext1
  · ext1 a; simp
  · simp

/-- Orthogonal direct sums preserve unitary equivalence of odd Kasparov bimodules. -/
theorem UnitarilyEquiv.directSum
    {M₁ : KasparovBimodule A B E₁} {N₁ : KasparovBimodule A B F₁}
    {M₂ : KasparovBimodule A B E₂} {N₂ : KasparovBimodule A B F₂}
    (h₁ : UnitarilyEquiv M₁ N₁) (h₂ : UnitarilyEquiv M₂ N₂) :
    UnitarilyEquiv (M₁.directSum M₂) (N₁.directSum N₂) := by
  obtain ⟨U₁, rfl⟩ := h₁; obtain ⟨U₂, rfl⟩ := h₂; exact ⟨U₁.prodMap U₂, conj_directSum M₁ M₂ U₁ U₂⟩

/-- Orthogonal direct sums preserve operator homotopy. -/
theorem OperatorHomotopic.directSum {M₁ N₁ : KasparovBimodule A B E₁}
    {M₂ N₂ : KasparovBimodule A B E₂}
    (h₁ : OperatorHomotopic M₁ N₁) (h₂ : OperatorHomotopic M₂ N₂) :
    OperatorHomotopic (M₁.directSum M₂) (N₁.directSum N₂) := by
  obtain ⟨hr₁, F₁, h₁0, h₁1, hF₁⟩ := h₁; obtain ⟨hr₂, F₂, h₂0, h₂1, hF₂⟩ := h₂
  have hrep : (M₁.directSum M₂).rep = (N₁.directSum N₂).rep := by
    ext1 a; simp only [directSum_rep_apply, hr₁, hr₂]
  refine ⟨hrep, AdjointableMap.prodMapContinuousMap.comp (F₁.prodMk F₂),
    by simp [h₁0, h₂0], by simp [h₁1, h₂1],
    fun t a ↦ AdjointableEnd.prodMap_pair_compact (hF₁ t a).1 (hF₁ t a).2.1 (hF₁ t a).2.2
      (hF₂ t a).1 (hF₂ t a).2.1 (hF₂ t a).2.2⟩

/-- Pullback commutes with orthogonal direct sums. -/
theorem comap_directSum (M₁ : KasparovBimodule A B E₁) (M₂ : KasparovBimodule A B E₂)
    (ψ : A' →⋆ₙₐ[ℂ] A) :
    (M₁.directSum M₂).comap ψ = (M₁.comap ψ).directSum (M₂.comap ψ) := by ext <;> rfl

end ComapAndDirectSum

/-! ### Equivalence with Connes' Odd Fredholm Modules at `B = ℂ` -/

section FredholmModuleEquiv
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Convert a self-adjoint odd Kasparov `(A, ℂ)`-bimodule on `H` to `TauCeti.FredholmModule A H`. -/
noncomputable def toFredholmModule (M : KasparovBimodule A ℂ H) (hM : M.IsSelfAdjointCycle) :
    TauCeti.FredholmModule A H where
  rep := (NonUnitalStarAlgHom.ofClass
    (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))).comp M.rep
  operator := AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.operator
  isSelfAdjoint_operator := hM.map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))
  isCompactOperator_commutator a := by
    have hm := (AdjointableEnd.mem_compactIdeal_complex_iff
      (M.operator * M.rep a - M.rep a * M.operator)).mp (M.commutator_mem_compactIdeal a)
    rwa [← AdjointableEnd.complexToCLMStarAlgEquiv_apply, map_sub, map_mul, map_mul] at hm
  isCompactOperator_mul_self_sub_one_mul a := by
    have hm := (AdjointableEnd.mem_compactIdeal_complex_iff
      ((M.operator * M.operator - 1) * M.rep a)).mp (M.mul_self_sub_one_mem_compactIdeal a)
    rwa [← AdjointableEnd.complexToCLMStarAlgEquiv_apply, map_mul, map_sub, map_mul, map_one] at hm

/-- The representation of `M.toFredholmModule hM` is `M.rep` transferred along
`AdjointableEnd.complexToCLMStarAlgEquiv`. -/
lemma toFredholmModule_rep (M : KasparovBimodule A ℂ H) (hM : M.IsSelfAdjointCycle) :
    (M.toFredholmModule hM).rep = (NonUnitalStarAlgHom.ofClass
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))).comp M.rep := rfl

@[simp, grind =] lemma toFredholmModule_rep_apply (M : KasparovBimodule A ℂ H)
    (hM : M.IsSelfAdjointCycle) (a : A) : (M.toFredholmModule hM).rep a =
      AdjointableEnd.complexToCLMStarAlgEquiv (H := H) (M.rep a) := rfl

@[simp, grind =] lemma toFredholmModule_operator (M : KasparovBimodule A ℂ H)
    (hM : M.IsSelfAdjointCycle) : (M.toFredholmModule hM).operator =
      AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.operator := rfl

/-- Convert any `TauCeti.FredholmModule A H` to a self-adjoint odd Kasparov `(A, ℂ)`-bimodule. -/
noncomputable def ofFredholmModule (F : TauCeti.FredholmModule A H) : KasparovBimodule A ℂ H where
  rep := (NonUnitalStarAlgHom.ofClass
    (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm).comp F.rep
  operator := (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm F.operator
  skew_mem_compactIdeal a := by
    have hsa : star ((AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm F.operator) =
        (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm F.operator := by
      rw [← map_star, F.star_operator]
    rw [hsa, sub_self, zero_mul]; exact (AdjointableEnd.compactIdeal ℂ H).zero_mem
  mul_self_sub_one_mem_compactIdeal a := by
    rw [AdjointableEnd.mem_compactIdeal_complex_iff,
      ← AdjointableEnd.complexToCLMStarAlgEquiv_apply]
    simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass,
      map_mul, map_sub, map_one, StarAlgEquiv.apply_symm_apply] using
      F.isCompactOperator_mul_self_sub_one_mul a
  commutator_mem_compactIdeal a := by
    rw [AdjointableEnd.mem_compactIdeal_complex_iff,
      ← AdjointableEnd.complexToCLMStarAlgEquiv_apply]
    simpa only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_ofClass,
      map_mul, map_sub, StarAlgEquiv.apply_symm_apply] using F.isCompactOperator_commutator a

/-- The representation of `ofFredholmModule F` is `F.rep` transferred along the inverse of
`AdjointableEnd.complexToCLMStarAlgEquiv`. -/
lemma ofFredholmModule_rep (F : TauCeti.FredholmModule A H) :
    (ofFredholmModule F).rep = (NonUnitalStarAlgHom.ofClass
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm).comp F.rep := rfl

@[simp, grind =] lemma ofFredholmModule_rep_apply (F : TauCeti.FredholmModule A H) (a : A) :
    (ofFredholmModule F).rep a =
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm (F.rep a) := rfl

@[simp, grind =] lemma ofFredholmModule_operator (F : TauCeti.FredholmModule A H) :
    (ofFredholmModule F).operator =
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm F.operator := rfl

/-- Every Kasparov `(A, ℂ)`-bimodule converted from `TauCeti.FredholmModule A H` is self-adjoint. -/
@[simp] theorem isSelfAdjointCycle_ofFredholmModule (F : TauCeti.FredholmModule A H) :
    (ofFredholmModule F).IsSelfAdjointCycle :=
  F.isSelfAdjoint_operator.map (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).symm

/-- Canonical bijection between self-adjoint odd Kasparov `(A, ℂ)`-bimodules on `H` and
Connes' odd Fredholm modules `TauCeti.FredholmModule A H`. -/
noncomputable def selfAdjointEquivFredholmModule :
    {M : KasparovBimodule A ℂ H // M.IsSelfAdjointCycle} ≃ TauCeti.FredholmModule A H where
  toFun M := M.1.toFredholmModule M.2
  invFun F := ⟨ofFredholmModule F, isSelfAdjointCycle_ofFredholmModule F⟩
  left_inv M := by
    apply Subtype.ext; ext1
    · ext1 a; exact (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).left_inv (M.1.rep a)
    · exact (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).left_inv M.1.operator
  right_inv F := TauCeti.FredholmModule.ext
    (NonUnitalStarAlgHom.ext fun a ↦
      (AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).right_inv (F.rep a))
    ((AdjointableEnd.complexToCLMStarAlgEquiv (H := H)).right_inv F.operator)

lemma selfAdjointEquivFredholmModule_def :
    ⇑(selfAdjointEquivFredholmModule (A := A) (H := H)) = fun M ↦ M.1.toFredholmModule M.2 := rfl

@[simp, grind =] lemma selfAdjointEquivFredholmModule_apply
    (M : {M : KasparovBimodule A ℂ H // M.IsSelfAdjointCycle}) :
    selfAdjointEquivFredholmModule M = M.1.toFredholmModule M.2 := rfl

@[simp, grind =] lemma selfAdjointEquivFredholmModule_symm_apply
    (F : TauCeti.FredholmModule A H) : selfAdjointEquivFredholmModule.symm F =
      ⟨ofFredholmModule F, isSelfAdjointCycle_ofFredholmModule F⟩ := rfl

/-- The underlying bimodule of `selfAdjointEquivFredholmModule.symm F` is
`ofFredholmModule F`. -/
lemma selfAdjointEquivFredholmModule_symm_coe (F : TauCeti.FredholmModule A H) :
    (selfAdjointEquivFredholmModule.symm F).1 = ofFredholmModule F := rfl

/-- Any odd Kasparov `(A, ℂ)`-bimodule on `H` induces a `TauCeti.FredholmModule A H` via
`TauCeti.FredholmModule.ofRealPart`. -/
noncomputable def toFredholmModuleOfRealPart (M : KasparovBimodule A ℂ H) :
    TauCeti.FredholmModule A H :=
  TauCeti.FredholmModule.ofRealPart
    ((NonUnitalStarAlgHom.ofClass (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))).comp M.rep)
    (AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.operator)
    (fun a ↦ by
      have hm := (AdjointableEnd.mem_compactIdeal_complex_iff
        (M.operator * M.rep a - M.rep a * M.operator)).mp (M.commutator_mem_compactIdeal a)
      rwa [← AdjointableEnd.complexToCLMStarAlgEquiv_apply, map_sub, map_mul, map_mul] at hm)
    (fun a ↦ by
      have hm := (AdjointableEnd.mem_compactIdeal_complex_iff
        ((M.operator * M.operator - 1) * M.rep a)).mp (M.mul_self_sub_one_mem_compactIdeal a)
      rwa [← AdjointableEnd.complexToCLMStarAlgEquiv_apply, map_mul, map_sub, map_mul,
        map_one] at hm)
    (fun a ↦ by
      have hm := (AdjointableEnd.mem_compactIdeal_complex_iff
        ((M.operator - star M.operator) * M.rep a)).mp (M.skew_mem_compactIdeal a)
      rwa [← AdjointableEnd.complexToCLMStarAlgEquiv_apply, map_mul, map_sub,
        map_star (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))] at hm)

/-- The representation of `M.toFredholmModuleOfRealPart` is `M.rep` transferred along
`AdjointableEnd.complexToCLMStarAlgEquiv`. -/
lemma toFredholmModuleOfRealPart_rep (M : KasparovBimodule A ℂ H) :
    M.toFredholmModuleOfRealPart.rep =
      (NonUnitalStarAlgHom.ofClass (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))).comp M.rep :=
  TauCeti.FredholmModule.ofRealPart_rep _ _ _ _ _

@[simp, grind =] lemma toFredholmModuleOfRealPart_rep_apply (M : KasparovBimodule A ℂ H) (a : A) :
    M.toFredholmModuleOfRealPart.rep a =
      AdjointableEnd.complexToCLMStarAlgEquiv (H := H) (M.rep a) := by
  rw [toFredholmModuleOfRealPart_rep]; rfl

@[simp, grind =] lemma toFredholmModuleOfRealPart_operator (M : KasparovBimodule A ℂ H) :
    M.toFredholmModuleOfRealPart.operator =
      ℜ (AdjointableEnd.complexToCLMStarAlgEquiv (H := H) M.operator) :=
  TauCeti.FredholmModule.ofRealPart_operator _ _ _ _ _

/-- Over an involutive `⋆`-algebra `A'`, `toFredholmModuleOfRealPart` agrees with
`M.symmetrize.toFredholmModule`. -/
theorem toFredholmModuleOfRealPart_eq_symmetrize {A' : Type*}
    [NonUnitalNonAssocSemiring A'] [Module ℂ A'] [InvolutiveStar A']
    (M : KasparovBimodule A' ℂ H) : M.toFredholmModuleOfRealPart =
      (symmetrize M).toFredholmModule (isSelfAdjointCycle_symmetrize M) := by
  ext1
  · ext1 a; rw [toFredholmModuleOfRealPart_rep_apply, toFredholmModule_rep_apply, symmetrize_rep]
  · rw [toFredholmModuleOfRealPart_operator, toFredholmModule_operator, symmetrize_operator,
      realPart_apply_coe, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      map_smul, map_add, map_star (AdjointableEnd.complexToCLMStarAlgEquiv (H := H))]

end FredholmModuleEquiv

end KasparovBimodule

/-! ### Nontrivial Positive and Negative Witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

/-- Scalar `⋆`-representation `z ↦ z • 1` of `ℂ` on any Hilbert `C*`-module `E` over `B`. -/
noncomputable def scalarStarRep (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E] :
    ℂ →⋆ₙₐ[ℂ] AdjointableEnd B E :=
  (StarAlgHom.ofId ℂ (AdjointableEnd B E)).toNonUnitalStarAlgHom

lemma scalarStarRep_def (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E] :
    ⇑(scalarStarRep B E) = fun z : ℂ ↦ z • (1 : AdjointableEnd B E) := rfl

@[simp, grind =] lemma scalarStarRep_apply {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E] (z : ℂ) :
    scalarStarRep B E z = z • (1 : AdjointableEnd B E) := rfl

private noncomputable abbrev projZero : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  AdjointableMap.rankOne ℂ AdjointableEnd.lpNatBasisZero AdjointableEnd.lpNatBasisZero

private lemma one_sub_projZero_sq_sub_one : (1 - projZero) * (1 - projZero) - 1 = -projZero := by
  have hr : projZero * projZero = projZero := by
    change projZero.comp projZero = projZero
    rw [AdjointableMap.rankOne_comp_rankOne, AdjointableEnd.inner_lpNatBasisZero_self, one_smul]
  rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hr]; abel

private lemma star_one_sub_projZero : star (1 - projZero) = 1 - projZero := by
  rw [star_sub, star_one, AdjointableMap.star_rankOne]

/-- Nontrivial non-degenerate Kasparov `(ℂ, ℂ)`-bimodule on `ℓ²(ℕ, ℂ)` with `z ↦ z • 1` and
Fredholm operator `1 - θ_{e₀, e₀}` (whose square defect at `1` is `-θ_{e₀, e₀} ≠ 0`). -/
noncomputable def rankOneDefectKasparovLpNat :
    KasparovBimodule ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  rep := scalarStarRep ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  operator := (1 : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) -
    AdjointableMap.rankOne ℂ AdjointableEnd.lpNatBasisZero AdjointableEnd.lpNatBasisZero
  skew_mem_compactIdeal z := by
    change ((1 - projZero) - star (1 - projZero)) * scalarStarRep ℂ _ z ∈ _
    rw [star_one_sub_projZero, sub_self, zero_mul]
    exact (AdjointableEnd.compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).zero_mem
  mul_self_sub_one_mem_compactIdeal z := by
    change ((1 - projZero) * (1 - projZero) - 1) * scalarStarRep ℂ _ z ∈ _
    rw [scalarStarRep_apply, mul_smul_comm, mul_one, one_sub_projZero_sq_sub_one]
    exact AdjointableEnd.smul_mem_compactIdeal z
      ((AdjointableEnd.compactIdeal ℂ _).neg_mem (AdjointableEnd.rankOne_mem_compactIdeal _ _))
  commutator_mem_compactIdeal z := by
    change (1 - projZero) * scalarStarRep ℂ _ z - scalarStarRep ℂ _ z * (1 - projZero) ∈ _
    rw [scalarStarRep_apply, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
    exact (AdjointableEnd.compactIdeal ℂ _).zero_mem

@[simp, grind =] lemma rankOneDefectKasparovLpNat_rep :
    rankOneDefectKasparovLpNat.rep = scalarStarRep ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := rfl

@[simp, grind =] lemma rankOneDefectKasparovLpNat_operator :
    rankOneDefectKasparovLpNat.operator =
      (1 : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) -
        AdjointableMap.rankOne ℂ (lp.single 2 0 (1 : ℂ)) (lp.single 2 0 (1 : ℂ)) := rfl

/-- `rankOneDefectKasparovLpNat` is a self-adjoint Kasparov cycle on `ℓ²(ℕ, ℂ)`. -/
@[simp] theorem isSelfAdjointCycle_rankOneDefectKasparovLpNat :
    rankOneDefectKasparovLpNat.IsSelfAdjointCycle := star_one_sub_projZero

/-- `rankOneDefectKasparovLpNat` is not degenerate on `ℓ²(ℕ, ℂ)`. -/
@[simp] theorem not_isDegenerate_rankOneDefectKasparovLpNat :
    ¬ rankOneDefectKasparovLpNat.IsDegenerate := by
  intro hdeg
  have hsq := (hdeg 1).2.1
  rw [rankOneDefectKasparovLpNat_operator, rankOneDefectKasparovLpNat_rep, scalarStarRep_apply,
    one_smul, mul_one] at hsq
  change (1 - projZero) * (1 - projZero) - 1 = 0 at hsq
  rw [one_sub_projZero_sq_sub_one, neg_eq_zero] at hsq
  exact AdjointableEnd.rankOne_lpNatBasisZero_mem_and_ne_zero.2 hsq

/-- Positive and negative witnesses for `KasparovBimodule.IsDegenerate` on `ℓ²(ℕ, ℂ)`. -/
theorem exists_isDegenerate_and_not_isDegenerate_lp_nat :
    (∃ M : KasparovBimodule ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2), M.rep ≠ 0 ∧ M.IsDegenerate) ∧
      (∃ M : KasparovBimodule ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2), ¬ M.IsDegenerate) := by
  refine ⟨⟨KasparovBimodule.ofOne (scalarStarRep ℂ (lp (fun _ : ℕ ↦ ℂ) 2)), ?_,
    KasparovBimodule.isDegenerate_ofOne _⟩,
    ⟨rankOneDefectKasparovLpNat, not_isDegenerate_rankOneDefectKasparovLpNat⟩⟩
  intro h0; rw [KasparovBimodule.ofOne_rep] at h0
  have h1 : scalarStarRep ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 1 AdjointableEnd.lpNatBasisZero = 0 := by
    rw [h0]; rfl
  simp only [scalarStarRep_apply, one_smul, AdjointableMap.one_apply] at h1
  exact AdjointableEnd.lpNatBasisZero_ne_zero h1

/-- Non-tautology witness on `ℓ²(ℕ, ℂ)`: `(z ↦ z • 1, 0)` fails square-defect compactness. -/
theorem exists_pair_not_mul_self_sub_one_mem_compactIdeal_lp_nat :
    ∃ (φ : ℂ →⋆ₙₐ[ℂ] AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
      (F : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      ¬ ∀ a : ℂ, (F * F - 1) * φ a ∈ AdjointableEnd.compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  refine ⟨scalarStarRep ℂ (lp (fun _ : ℕ ↦ ℂ) 2), 0, fun h ↦ ?_⟩
  have h1 := h 1; rw [mul_zero, zero_sub, scalarStarRep_apply, one_smul, mul_one] at h1
  have hone : (1 : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∈
      AdjointableEnd.compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    simpa using (AdjointableEnd.compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).neg_mem h1
  exact AdjointableEnd.one_notMem_compactIdeal_lp_nat hone

/-- Non-vacuity positive and negative witnesses for `IsSelfAdjointCycle` on `ℓ²(ℕ, ℂ)`. -/
theorem exists_isSelfAdjointCycle_and_not_isSelfAdjointCycle_lp_nat :
    (∃ M : KasparovBimodule ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2), M.IsSelfAdjointCycle) ∧
      (∃ M : KasparovBimodule ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2), ¬ M.IsSelfAdjointCycle) := by
  refine ⟨⟨rankOneDefectKasparovLpNat, isSelfAdjointCycle_rankOneDefectKasparovLpNat⟩, ?_⟩
  let K : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := Complex.I • projZero
  have hK : K ∈ AdjointableEnd.compactIdeal ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
    AdjointableEnd.smul_mem_compactIdeal Complex.I
      AdjointableEnd.rankOne_lpNatBasisZero_mem_and_ne_zero.1
  let M := PaperLib.CStarModule.KasparovBimodule.perturbOfMemCompactIdeal
    (KasparovBimodule.ofOne (scalarStarRep ℂ (lp (fun _ : ℕ ↦ ℂ) 2))) hK
  refine ⟨M, fun hsa ↦ ?_⟩
  rw [KasparovBimodule.isSelfAdjointCycle_iff, IsSelfAdjoint,
    PaperLib.CStarModule.KasparovBimodule.perturbOfMemCompactIdeal_operator,
    KasparovBimodule.ofOne_operator] at hsa
  have hstar : star ((1 : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) + K) =
      (1 : AdjointableEnd ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) - K := by
    rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I,
      AdjointableMap.star_rankOne, neg_smul, sub_eq_add_neg]
  rw [hstar] at hsa
  have h2K : K + K = 0 := by
    have hsub : ((1 : AdjointableEnd ℂ _) + K) - (1 - K) = 0 := sub_eq_zero.mpr hsa.symm
    have heq : ((1 : AdjointableEnd ℂ _) + K) - (1 - K) = K + K := by abel
    rwa [heq] at hsub
  have heval : (K + K) AdjointableEnd.lpNatBasisZero = 0 := by rw [h2K, AdjointableMap.zero_apply]
  have hval : (K + K) AdjointableEnd.lpNatBasisZero =
      (2 * Complex.I) • AdjointableEnd.lpNatBasisZero := by
    simp only [K, projZero, AdjointableMap.add_apply, AdjointableMap.smul_apply',
      AdjointableMap.rankOne_apply, AdjointableEnd.inner_lpNatBasisZero_self, one_smul]
    module
  rw [hval, smul_eq_zero] at heval
  exact heval.elim (mul_ne_zero two_ne_zero Complex.I_ne_zero) AdjointableEnd.lpNatBasisZero_ne_zero

end Witnesses

end CStarModule
