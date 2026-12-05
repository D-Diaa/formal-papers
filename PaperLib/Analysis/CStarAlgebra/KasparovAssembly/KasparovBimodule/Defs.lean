/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import PaperLib.Analysis.KasparovAssembly.Adjointable.RankOne

/-!
# Odd Kasparov `(A, B)`-Bimodules, Unitary Equivalence, and Block-Diagonal Helpers

This module defines ungraded (odd) Kasparov `(A, B)`-bimodules on Hilbert `C*`-modules
(`CStarModule B E`), covering right Hilbert `B₀`-modules via `B = B₀ᵐᵒᵖ` and complex Hilbert
spaces via `B = ℂ` without separability or `σ`-unitality assumptions, together with unitary
conjugation, unitary equivalence, degeneracy/self-adjointness predicates, and reusable unitary,
block-diagonal, and compact-ideal helpers.

## Main declarations

* `CStarModule.UnitaryEquiv.conjStarAlgEquiv_refl`,
  `CStarModule.UnitaryEquiv.continuous_conjStarAlgEquiv`, `CStarModule.UnitaryEquiv.prodMap`,
  `CStarModule.AdjointableMap.prodMapContinuousMap`,
  `CStarModule.AdjointableMap.prodMap_eq_zero_iff`,
  `CStarModule.AdjointableMap.prodMap_defects_eq`,
  `CStarModule.AdjointableEnd.smul_mem_compactIdeal`,
  `CStarModule.AdjointableEnd.real_smul_mem_compactIdeal`,
  `CStarModule.AdjointableEnd.conjStarAlgEquiv_pair_compact`, and
  `CStarModule.AdjointableEnd.prodMap_pair_compact`: unitary conjugation, block-diagonal
  direct-sum, and compact-ideal helpers.
* `CStarModule.KasparovBimodule`, `CStarModule.KasparovBimodule.zeroRep`,
  `CStarModule.KasparovBimodule.IsSelfAdjointCycle`, and
  `CStarModule.KasparovBimodule.IsDegenerate`: odd Kasparov `(A, B)`-bimodules `(φ, F)` with
  compact skew defect, square defect, and commutators, plus constructors `ofDegenerate`, `ofOne`,
  and `Zero` instance `(zeroRep, 0)`.
* `CStarModule.KasparovBimodule.conj`, `CStarModule.KasparovBimodule.UnitarilyEquiv`, and
  `CStarModule.KasparovBimodule.equivalence_unitarilyEquiv`: transport along
  `UnitaryEquiv B E₁ E₂` and unitary equivalence of odd Kasparov bimodules.
-/

@[expose] public section

open scoped ComplexOrder
open WithCStarModule

namespace CStarModule

/-! ### Unitary, Block-Diagonal, and Compact-Ideal Helpers -/

section SandwichAndRefl
variable {B E F G : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B G] [CStarModule B G]

@[simp, grind =] lemma UnitaryEquiv.invAdjointableMap_refl :
    (UnitaryEquiv.refl : UnitaryEquiv B E E).invAdjointableMap = .id := rfl

@[simp, grind =] lemma UnitaryEquiv.conjStarAlgEquiv_refl :
    (UnitaryEquiv.refl : UnitaryEquiv B E E).conjStarAlgEquiv = .refl _ _ := by ext T x; simp

/-- Unitary conjugation of adjointable endomorphisms is functorial under composition. -/
lemma UnitaryEquiv.conjStarAlgEquiv_trans (U : UnitaryEquiv B E F) (V : UnitaryEquiv B F G) :
    (U.trans V).conjStarAlgEquiv = U.conjStarAlgEquiv.trans V.conjStarAlgEquiv := rfl

/-- Unitary conjugation `U.conjStarAlgEquiv` is continuous in the operator norm topology. -/
theorem UnitaryEquiv.continuous_conjStarAlgEquiv (U : UnitaryEquiv B E F) :
    Continuous U.conjStarAlgEquiv :=
  (AdjointableEnd.sandwichCLM U.toAdjointableMap U.invAdjointableMap).continuous

end SandwichAndRefl

section BlockAndCompactHelpers
variable {B E E₁ E₂ F₁ F₂ G₁ G₂ : Type*}
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul B E₁] [CStarModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul B E₂] [CStarModule B E₂]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul B F₁] [CStarModule B F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul B F₂] [CStarModule B F₂]
  [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [SMul B G₁] [CStarModule B G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [SMul B G₂] [CStarModule B G₂]

namespace UnitaryEquiv

/-- Block-diagonal direct sum `U₁ ⊕ U₂` of unitary equivalences on `C⋆ᵐᵒᵈ(B, E₁ × E₂)`. -/
noncomputable def prodMap (U₁ : UnitaryEquiv B E₁ F₁) (U₂ : UnitaryEquiv B E₂ F₂) :
    UnitaryEquiv B C⋆ᵐᵒᵈ(B, E₁ × E₂) C⋆ᵐᵒᵈ(B, F₁ × F₂) where
  toAdjointableMap := AdjointableMap.prodMap U₁.toAdjointableMap U₂.toAdjointableMap
  invAdjointableMap := AdjointableMap.prodMap U₁.invAdjointableMap U₂.invAdjointableMap
  left_inv' x := by
    change ((AdjointableMap.prodMap U₁.invAdjointableMap U₂.invAdjointableMap).comp
      (AdjointableMap.prodMap U₁.toAdjointableMap U₂.toAdjointableMap)) x = x
    rw [AdjointableMap.prodMap_comp, U₁.inv_comp_self, U₂.inv_comp_self,
      AdjointableMap.prodMap_id, AdjointableMap.id_apply]
  right_inv' y := by
    change ((AdjointableMap.prodMap U₁.toAdjointableMap U₂.toAdjointableMap).comp
      (AdjointableMap.prodMap U₁.invAdjointableMap U₂.invAdjointableMap)) y = y
    rw [AdjointableMap.prodMap_comp, U₁.self_comp_inv, U₂.self_comp_inv,
      AdjointableMap.prodMap_id, AdjointableMap.id_apply]
  adjoint_eq_inv := by
    rw [← AdjointableMap.toContinuousLinearMap_symm, AdjointableMap.prodMap_symm,
      U₁.symm_toAdjointableMap, U₂.symm_toAdjointableMap]

lemma prodMap_def (U₁ : UnitaryEquiv B E₁ F₁) (U₂ : UnitaryEquiv B E₂ F₂) :
    ⇑(U₁.prodMap U₂) =
      ⇑(AdjointableMap.prodMap U₁.toAdjointableMap U₂.toAdjointableMap) := rfl

@[simp, grind =] lemma toAdjointableMap_prodMap (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) : (U₁.prodMap U₂).toAdjointableMap =
      AdjointableMap.prodMap U₁.toAdjointableMap U₂.toAdjointableMap := rfl

@[simp, grind =] lemma invAdjointableMap_prodMap (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) : (U₁.prodMap U₂).invAdjointableMap =
      AdjointableMap.prodMap U₁.invAdjointableMap U₂.invAdjointableMap := rfl

@[simp, grind =] lemma prodMap_fst (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) (x : C⋆ᵐᵒᵈ(B, E₁ × E₂)) : (U₁.prodMap U₂ x).fst = U₁ x.fst :=
  AdjointableMap.prodMap_fst U₁.toAdjointableMap U₂.toAdjointableMap x

@[simp, grind =] lemma prodMap_snd (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) (x : C⋆ᵐᵒᵈ(B, E₁ × E₂)) : (U₁.prodMap U₂ x).snd = U₂ x.snd :=
  AdjointableMap.prodMap_snd U₁.toAdjointableMap U₂.toAdjointableMap x

@[simp, grind =] lemma symm_prodMap (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) : (U₁.prodMap U₂).symm = U₁.symm.prodMap U₂.symm := rfl

@[simp, grind =] lemma prodMap_refl :
    (refl : UnitaryEquiv B E₁ E₁).prodMap (refl : UnitaryEquiv B E₂ E₂) = refl := by
  ext x; apply (WithCStarModule.equiv B (E₁ × E₂)).injective; ext <;> simp

@[simp, grind =] lemma prodMap_trans (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) (V₁ : UnitaryEquiv B F₁ G₁) (V₂ : UnitaryEquiv B F₂ G₂) :
    (U₁.prodMap U₂).trans (V₁.prodMap V₂) = (U₁.trans V₁).prodMap (U₂.trans V₂) := by
  ext x; apply (WithCStarModule.equiv B (G₁ × G₂)).injective; ext <;> simp

/-- Conjugation by a block-diagonal unitary equivalence distributes over block-diagonal
endomorphisms. -/
@[grind =] lemma conjStarAlgEquiv_prodMap (U₁ : UnitaryEquiv B E₁ F₁)
    (U₂ : UnitaryEquiv B E₂ F₂) (T₁ : AdjointableEnd B E₁) (T₂ : AdjointableEnd B E₂) :
    (U₁.prodMap U₂).conjStarAlgEquiv (AdjointableMap.prodMap T₁ T₂) =
      AdjointableMap.prodMap (U₁.conjStarAlgEquiv T₁) (U₂.conjStarAlgEquiv T₂) := by simp

end UnitaryEquiv

namespace AdjointableMap

/-- Block-diagonal direct sum `(T₁, T₂) ↦ T₁ ⊕ T₂` bundled as a norm-continuous map. -/
noncomputable def prodMapContinuousMap :
    C(AdjointableEnd B E₁ × AdjointableEnd B E₂, AdjointableEnd B C⋆ᵐᵒᵈ(B, E₁ × E₂)) where
  toFun p := AdjointableMap.prodMap p.1 p.2
  continuous_toFun := by
    let _ : NormedAddCommGroup C⋆ᵐᵒᵈ(B, E₁ × E₂) := inferInstance
    let _ : CStarModule B C⋆ᵐᵒᵈ(B, E₁ × E₂) := inferInstance
    let _ : ContinuousAdd (AdjointableEnd B C⋆ᵐᵒᵈ(B, E₁ × E₂)) := inferInstance
    have heq : (fun p : AdjointableEnd B E₁ × AdjointableEnd B E₂ ↦
        AdjointableMap.prodMap p.1 p.2) = fun p ↦
          AdjointableEnd.sandwichCLM (AdjointableMap.inl B E₁ E₂)
              (AdjointableMap.fst B E₁ E₂) p.1 +
            AdjointableEnd.sandwichCLM (AdjointableMap.inr B E₁ E₂)
              (AdjointableMap.snd B E₁ E₂) p.2 :=
      funext fun p ↦ AdjointableMap.prodMap_def p.1 p.2
    rw [heq]
    exact ((AdjointableEnd.sandwichCLM _ _).continuous.comp continuous_fst).add
      ((AdjointableEnd.sandwichCLM _ _).continuous.comp continuous_snd)

lemma prodMapContinuousMap_def :
    ⇑(prodMapContinuousMap (B := B) (E₁ := E₁) (E₂ := E₂)) =
      fun p ↦ AdjointableMap.prodMap p.1 p.2 := rfl

@[simp, grind =] lemma prodMapContinuousMap_apply (p : AdjointableEnd B E₁ × AdjointableEnd B E₂) :
    prodMapContinuousMap p = AdjointableMap.prodMap p.1 p.2 := rfl

@[simp, grind =] lemma prodMap_eq_zero_iff
    {T₁ : AdjointableMap B E₁ F₁} {T₂ : AdjointableMap B E₂ F₂} :
    AdjointableMap.prodMap T₁ T₂ = 0 ↔ T₁ = 0 ∧ T₂ = 0 := by
  refine ⟨fun h ↦ ⟨AdjointableMap.ext fun x₁ ↦ ?_,
    AdjointableMap.ext fun x₂ ↦ ?_⟩, ?_⟩
  · simpa using congrArg (AdjointableMap.fst B F₁ F₂)
      (DFunLike.congr_fun h (AdjointableMap.inl B E₁ E₂ x₁))
  · simpa using congrArg (AdjointableMap.snd B F₁ F₂)
      (DFunLike.congr_fun h (AdjointableMap.inr B E₁ E₂ x₂))
  · rintro ⟨rfl, rfl⟩
    ext x; apply (WithCStarModule.equiv B (F₁ × F₂)).injective; ext <;> simp

/-- The skew, square, and commutator defects of a block-diagonal pair `(S₁ ⊕ S₂, R₁ ⊕ R₂)` are
the block-diagonal sums of the componentwise defects. -/
lemma prodMap_defects_eq (S₁ R₁ : AdjointableEnd B E₁) (S₂ R₂ : AdjointableEnd B E₂) :
    (AdjointableMap.prodMap S₁ S₂ - star (AdjointableMap.prodMap S₁ S₂)) *
        AdjointableMap.prodMap R₁ R₂ =
      AdjointableMap.prodMap ((S₁ - star S₁) * R₁) ((S₂ - star S₂) * R₂) ∧
    (AdjointableMap.prodMap S₁ S₂ * AdjointableMap.prodMap S₁ S₂ - 1) *
        AdjointableMap.prodMap R₁ R₂ =
      AdjointableMap.prodMap ((S₁ * S₁ - 1) * R₁) ((S₂ * S₂ - 1) * R₂) ∧
    AdjointableMap.prodMap S₁ S₂ * AdjointableMap.prodMap R₁ R₂ -
        AdjointableMap.prodMap R₁ R₂ * AdjointableMap.prodMap S₁ S₂ =
      AdjointableMap.prodMap (S₁ * R₁ - R₁ * S₁) (S₂ * R₂ - R₂ * S₂) := by
  let f := AdjointableMap.prodMapStarAlgHom (A := B) (E₁ := E₁) (E₂ := E₂)
  refine ⟨?_, ?_, ?_⟩
  · change (f (S₁, S₂) - star (f (S₁, S₂))) * f (R₁, R₂) =
      f (((S₁, S₂) - star (S₁, S₂)) * (R₁, R₂)); rw [map_mul, map_sub, map_star]
  · change (f (S₁, S₂) * f (S₁, S₂) - 1) * f (R₁, R₂) =
      f (((S₁, S₂) * (S₁, S₂) - 1) * (R₁, R₂)); rw [map_mul, map_sub, map_mul, map_one]
  · change f (S₁, S₂) * f (R₁, R₂) - f (R₁, R₂) * f (S₁, S₂) =
      f ((S₁, S₂) * (R₁, R₂) - (R₁, R₂) * (S₁, S₂)); rw [map_sub, map_mul, map_mul]

end AdjointableMap

namespace AdjointableEnd
/-- `AdjointableEnd.compactIdeal B E` is closed under complex scalar multiplication. -/
lemma smul_mem_compactIdeal (c : ℂ) {T : AdjointableEnd B E} (hT : T ∈ compactIdeal B E) :
    c • T ∈ compactIdeal B E := by
  rw [← mem_compactSubalgebra_iff] at hT ⊢
  exact SMulMemClass.smul_mem c hT

/-- `AdjointableEnd.compactIdeal B E` is closed under real scalar multiplication. -/
lemma real_smul_mem_compactIdeal (r : ℝ) {T : AdjointableEnd B E} (hT : T ∈ compactIdeal B E) :
    r • T ∈ compactIdeal B E := by
  rw [← Complex.coe_smul]; exact smul_mem_compactIdeal (r : ℂ) hT

/-- Unitary conjugation preserves the three Kasparov compactness defects of an operator pair. -/
lemma conjStarAlgEquiv_pair_compact (U : UnitaryEquiv B E₁ F₁) {S R : AdjointableEnd B E₁}
    (hs : (S - star S) * R ∈ compactIdeal B E₁)
    (hq : (S * S - 1) * R ∈ compactIdeal B E₁)
    (hc : S * R - R * S ∈ compactIdeal B E₁) :
    (U.conjStarAlgEquiv S - star (U.conjStarAlgEquiv S)) * U.conjStarAlgEquiv R ∈
        compactIdeal B F₁ ∧
      (U.conjStarAlgEquiv S * U.conjStarAlgEquiv S - 1) * U.conjStarAlgEquiv R ∈
        compactIdeal B F₁ ∧
      U.conjStarAlgEquiv S * U.conjStarAlgEquiv R -
        U.conjStarAlgEquiv R * U.conjStarAlgEquiv S ∈ compactIdeal B F₁ :=
  ⟨by simpa only [map_mul, map_sub, map_star] using
      (conjStarAlgEquiv_mem_compactIdeal_iff U _).mpr hs,
   by simpa only [map_mul, map_sub, map_one] using
      (conjStarAlgEquiv_mem_compactIdeal_iff U _).mpr hq,
   by simpa only [map_sub, map_mul] using
      (conjStarAlgEquiv_mem_compactIdeal_iff U _).mpr hc⟩

/-- Block-diagonal direct sums preserve compactness of the skew, square, and commutator defects
of operator pairs. -/
lemma prodMap_pair_compact {S₁ R₁ : AdjointableEnd B E₁} {S₂ R₂ : AdjointableEnd B E₂}
    (hs₁ : (S₁ - star S₁) * R₁ ∈ compactIdeal B E₁)
    (hq₁ : (S₁ * S₁ - 1) * R₁ ∈ compactIdeal B E₁)
    (hc₁ : S₁ * R₁ - R₁ * S₁ ∈ compactIdeal B E₁)
    (hs₂ : (S₂ - star S₂) * R₂ ∈ compactIdeal B E₂)
    (hq₂ : (S₂ * S₂ - 1) * R₂ ∈ compactIdeal B E₂)
    (hc₂ : S₂ * R₂ - R₂ * S₂ ∈ compactIdeal B E₂) :
    (AdjointableMap.prodMap S₁ S₂ - star (AdjointableMap.prodMap S₁ S₂)) *
        AdjointableMap.prodMap R₁ R₂ ∈ compactIdeal B C⋆ᵐᵒᵈ(B, E₁ × E₂) ∧
      (AdjointableMap.prodMap S₁ S₂ * AdjointableMap.prodMap S₁ S₂ - 1) *
        AdjointableMap.prodMap R₁ R₂ ∈ compactIdeal B C⋆ᵐᵒᵈ(B, E₁ × E₂) ∧
      AdjointableMap.prodMap S₁ S₂ * AdjointableMap.prodMap R₁ R₂ -
        AdjointableMap.prodMap R₁ R₂ * AdjointableMap.prodMap S₁ S₂ ∈
        compactIdeal B C⋆ᵐᵒᵈ(B, E₁ × E₂) := by
  obtain ⟨e₁, e₂, e₃⟩ := AdjointableMap.prodMap_defects_eq S₁ R₁ S₂ R₂
  rw [e₁, e₂, e₃]
  exact ⟨prodMap_mem_compactIdeal hs₁ hs₂, prodMap_mem_compactIdeal hq₁ hq₂,
    prodMap_mem_compactIdeal hc₁ hc₂⟩

end AdjointableEnd

end BlockAndCompactHelpers

/-! ### Odd, Self-Adjoint, and Degenerate Kasparov `(A, B)`-Bimodules -/

section Definitions
variable (A : Type*) [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
variable (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- An odd (ungraded) Kasparov `(A, B)`-bimodule `(φ, F)` on a Hilbert `C*`-module `E` over `B`:
a `⋆`-homomorphism `rep` and an adjointable operator `operator` whose skew defect, square defect,
and commutators against `rep a` lie in `AdjointableEnd.compactIdeal B E`. -/
@[ext] structure KasparovBimodule where
  /-- The `⋆`-homomorphism `φ : A → 𝓛_B(E)` (not required to be unital). -/
  rep : A →⋆ₙₐ[ℂ] AdjointableEnd B E
  /-- The Fredholm-type adjointable operator `F ∈ 𝓛_B(E)`. -/
  operator : AdjointableEnd B E
  /-- Skew-adjointness defect `(F - F*) φ(a) ∈ 𝓚_B(E)` for every `a : A`. -/
  skew_mem_compactIdeal (a : A) :
    (operator - star operator) * rep a ∈ AdjointableEnd.compactIdeal B E
  /-- Square defect `(F² - 1) φ(a) ∈ 𝓚_B(E)` for every `a : A`. -/
  mul_self_sub_one_mem_compactIdeal (a : A) :
    (operator * operator - 1) * rep a ∈ AdjointableEnd.compactIdeal B E
  /-- Commutator defect `[F, φ(a)] = F φ(a) - φ(a) F ∈ 𝓚_B(E)` for every `a : A`. -/
  commutator_mem_compactIdeal (a : A) :
    operator * rep a - rep a * operator ∈ AdjointableEnd.compactIdeal B E

end Definitions

namespace KasparovBimodule

section ZeroRep
variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- Zero `⋆`-representation `a ↦ 0` of `A` into `AdjointableEnd B E`. -/
def zeroRep : A →⋆ₙₐ[ℂ] AdjointableEnd B E where
  toFun _ := 0
  map_smul' _ _ := (smul_zero _).symm
  map_zero' := rfl
  map_add' _ _ := (add_zero 0).symm
  map_mul' _ _ := (zero_mul 0).symm
  map_star' _ := AdjointableMap.ext fun _ ↦ rfl

lemma zeroRep_def : ⇑(zeroRep : A →⋆ₙₐ[ℂ] AdjointableEnd B E) = fun _ ↦ 0 := rfl

@[simp, grind =] lemma zeroRep_apply (a : A) :
    (zeroRep : A →⋆ₙₐ[ℂ] AdjointableEnd B E) a = 0 := rfl

end ZeroRep

section Basic
variable {A B E : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]

/-- An odd Kasparov `(A, B)`-bimodule `(φ, F)` is self-adjoint if `IsSelfAdjoint F`. -/
def IsSelfAdjointCycle (M : KasparovBimodule A B E) : Prop := IsSelfAdjoint M.operator

lemma isSelfAdjointCycle_def (M : KasparovBimodule A B E) :
    M.IsSelfAdjointCycle = IsSelfAdjoint M.operator := rfl

@[grind =] lemma isSelfAdjointCycle_iff {M : KasparovBimodule A B E} :
    M.IsSelfAdjointCycle ↔ IsSelfAdjoint M.operator := Iff.rfl

/-- The Fredholm operator of a self-adjoint odd Kasparov `(A, B)`-bimodule equals its adjoint. -/
lemma IsSelfAdjointCycle.star_operator {M : KasparovBimodule A B E}
    (hM : M.IsSelfAdjointCycle) : star M.operator = M.operator := hM.star_eq

/-- An odd Kasparov `(A, B)`-bimodule `(φ, F)` is degenerate if `(F - F*) φ(a) = 0`,
`(F² - 1) φ(a) = 0`, and `[F, φ(a)] = 0` for every `a : A`. -/
def IsDegenerate (M : KasparovBimodule A B E) : Prop :=
  ∀ a : A, (M.operator - star M.operator) * M.rep a = 0 ∧
    (M.operator * M.operator - 1) * M.rep a = 0 ∧
    M.operator * M.rep a - M.rep a * M.operator = 0

lemma isDegenerate_def (M : KasparovBimodule A B E) :
    M.IsDegenerate = ∀ a : A, (M.operator - star M.operator) * M.rep a = 0 ∧
      (M.operator * M.operator - 1) * M.rep a = 0 ∧
      M.operator * M.rep a - M.rep a * M.operator = 0 := rfl

@[grind =] lemma isDegenerate_iff {M : KasparovBimodule A B E} :
    M.IsDegenerate ↔ ∀ a : A, (M.operator - star M.operator) * M.rep a = 0 ∧
      (M.operator * M.operator - 1) * M.rep a = 0 ∧
      M.operator * M.rep a - M.rep a * M.operator = 0 := Iff.rfl

/-- Construct an odd Kasparov `(A, B)`-bimodule from exact vanishing of the three defects. -/
def ofDegenerate (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) (F : AdjointableEnd B E)
    (hskew : ∀ a, (F - star F) * φ a = 0) (hsq : ∀ a, (F * F - 1) * φ a = 0)
    (hcomm : ∀ a, F * φ a - φ a * F = 0) : KasparovBimodule A B E where
  rep := φ
  operator := F
  skew_mem_compactIdeal a := by rw [hskew a]; exact (AdjointableEnd.compactIdeal B E).zero_mem
  mul_self_sub_one_mem_compactIdeal a := by
    rw [hsq a]; exact (AdjointableEnd.compactIdeal B E).zero_mem
  commutator_mem_compactIdeal a := by
    rw [hcomm a]; exact (AdjointableEnd.compactIdeal B E).zero_mem

@[simp, grind =] lemma ofDegenerate_rep (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E)
    (F : AdjointableEnd B E) (hskew hsq hcomm) :
    (ofDegenerate φ F hskew hsq hcomm).rep = φ := rfl

@[simp, grind =] lemma ofDegenerate_operator (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E)
    (F : AdjointableEnd B E) (hskew hsq hcomm) :
    (ofDegenerate φ F hskew hsq hcomm).operator = F := rfl

/-- Every bimodule built via `ofDegenerate` is degenerate. -/
theorem isDegenerate_ofDegenerate (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E)
    (F : AdjointableEnd B E) (hskew : ∀ a, (F - star F) * φ a = 0)
    (hsq : ∀ a, (F * F - 1) * φ a = 0) (hcomm : ∀ a, F * φ a - φ a * F = 0) :
    (ofDegenerate φ F hskew hsq hcomm).IsDegenerate := fun a ↦ ⟨hskew a, hsq a, hcomm a⟩

/-- The zero odd Kasparov `(A, B)`-bimodule `(0, 0)` on `E`. -/
instance instZero : Zero (KasparovBimodule A B E) where
  zero := ofDegenerate zeroRep 0 (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp, grind =] lemma zero_rep : (0 : KasparovBimodule A B E).rep = zeroRep := rfl

@[simp, grind =] lemma zero_operator : (0 : KasparovBimodule A B E).operator = 0 := rfl

/-- The zero odd Kasparov `(A, B)`-bimodule is degenerate. -/
@[simp] theorem isDegenerate_zero : (0 : KasparovBimodule A B E).IsDegenerate := fun _ ↦ by simp

/-- The zero odd Kasparov `(A, B)`-bimodule is self-adjoint. -/
@[simp] theorem isSelfAdjointCycle_zero : (0 : KasparovBimodule A B E).IsSelfAdjointCycle :=
  IsSelfAdjoint.zero _

/-- For any `φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E`, `(φ, 1)` is degenerate and self-adjoint. -/
def ofOne (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) : KasparovBimodule A B E :=
  ofDegenerate φ 1 (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp, grind =] lemma ofOne_rep (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) : (ofOne φ).rep = φ := rfl

@[simp, grind =] lemma ofOne_operator (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) :
    (ofOne φ).operator = 1 := rfl

/-- Every bimodule `(φ, 1)` built via `ofOne` is degenerate. -/
@[simp] theorem isDegenerate_ofOne (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) :
    (ofOne φ).IsDegenerate := isDegenerate_ofDegenerate _ _ _ _ _

/-- Every bimodule `(φ, 1)` built via `ofOne` is self-adjoint. -/
@[simp] theorem isSelfAdjointCycle_ofOne (φ : A →⋆ₙₐ[ℂ] AdjointableEnd B E) :
    (ofOne φ).IsSelfAdjointCycle := IsSelfAdjoint.one _

end Basic

/-! ### Unitary Conjugation and Unitary Equivalence -/

section UnitaryEquiv
variable {A B E₁ E₂ E₃ : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul B E₁] [CStarModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul B E₂] [CStarModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul B E₃] [CStarModule B E₃]

/-- Transport `(φ, F)` along `U : UnitaryEquiv B E₁ E₂` to `(U φ(·) U*, U F U*)`. -/
def conj (M : KasparovBimodule A B E₁) (U : UnitaryEquiv B E₁ E₂) :
    KasparovBimodule A B E₂ where
  rep := (NonUnitalStarAlgHom.ofClass U.conjStarAlgEquiv).comp M.rep
  operator := U.conjStarAlgEquiv M.operator
  skew_mem_compactIdeal a :=
    (AdjointableEnd.conjStarAlgEquiv_pair_compact U (M.skew_mem_compactIdeal a)
      (M.mul_self_sub_one_mem_compactIdeal a) (M.commutator_mem_compactIdeal a)).1
  mul_self_sub_one_mem_compactIdeal a :=
    (AdjointableEnd.conjStarAlgEquiv_pair_compact U (M.skew_mem_compactIdeal a)
      (M.mul_self_sub_one_mem_compactIdeal a) (M.commutator_mem_compactIdeal a)).2.1
  commutator_mem_compactIdeal a :=
    (AdjointableEnd.conjStarAlgEquiv_pair_compact U (M.skew_mem_compactIdeal a)
      (M.mul_self_sub_one_mem_compactIdeal a) (M.commutator_mem_compactIdeal a)).2.2

/-- The representation of `M.conj U` is `M.rep` post-composed with unitary conjugation by `U`. -/
lemma conj_rep (M : KasparovBimodule A B E₁) (U : UnitaryEquiv B E₁ E₂) :
    (M.conj U).rep = (NonUnitalStarAlgHom.ofClass U.conjStarAlgEquiv).comp M.rep := rfl

@[simp, grind =] lemma conj_rep_apply (M : KasparovBimodule A B E₁) (U : UnitaryEquiv B E₁ E₂)
    (a : A) : (M.conj U).rep a = U.conjStarAlgEquiv (M.rep a) := rfl

@[simp, grind =] lemma conj_operator (M : KasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).operator = U.conjStarAlgEquiv M.operator := rfl

/-- Unitary conjugation along `UnitaryEquiv.refl` is the identity. -/
@[simp, grind =] theorem conj_refl (M : KasparovBimodule A B E₁) :
    M.conj (UnitaryEquiv.refl : UnitaryEquiv B E₁ E₁) = M := by
  ext1
  · ext1 a; simp
  · simp

/-- Unitary conjugation is functorial with respect to `UnitaryEquiv.trans`. -/
theorem conj_trans (M : KasparovBimodule A B E₁) (U : UnitaryEquiv B E₁ E₂)
    (V : UnitaryEquiv B E₂ E₃) : (M.conj U).conj V = M.conj (U.trans V) := by ext a x <;> rfl

/-- Conjugating by `U` and then `U.symm` recovers `M`. -/
@[simp, grind =] theorem conj_conj_symm (M : KasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).conj U.symm = M := by
  ext1
  · ext1 a; exact U.conjStarAlgEquiv.left_inv (M.rep a)
  · exact U.conjStarAlgEquiv.left_inv M.operator

/-- Conjugating by `U.symm` and then `U` recovers `M`. -/
@[simp, grind =] theorem conj_symm_conj (M : KasparovBimodule A B E₂)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U.symm).conj U = M := by
  simpa using M.conj_conj_symm U.symm

/-- Unitary conjugation preserves self-adjointness of odd Kasparov cycles. -/
@[simp, grind =] theorem isSelfAdjointCycle_conj_iff (M : KasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).IsSelfAdjointCycle ↔ M.IsSelfAdjointCycle := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map U.conjStarAlgEquiv⟩
  have h' := h.map U.symm.conjStarAlgEquiv
  rwa [conj_operator, ← UnitaryEquiv.conjStarAlgEquiv_symm, StarAlgEquiv.symm_apply_apply] at h'

private lemma isDegenerate_conj {M : KasparovBimodule A B E₁} (hM : M.IsDegenerate)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).IsDegenerate := fun a ↦ by
  obtain ⟨h₁, h₂, h₃⟩ := hM a
  refine ⟨?_, ?_, ?_⟩
  · change (U.conjStarAlgEquiv M.operator - star (U.conjStarAlgEquiv M.operator)) *
      U.conjStarAlgEquiv (M.rep a) = 0; rw [← map_star, ← map_sub, ← map_mul, h₁, map_zero]
  · change (U.conjStarAlgEquiv M.operator * U.conjStarAlgEquiv M.operator - 1) *
      U.conjStarAlgEquiv (M.rep a) = 0
    rw [← map_one U.conjStarAlgEquiv, ← map_mul, ← map_sub, ← map_mul, h₂, map_zero]
  · change U.conjStarAlgEquiv M.operator * U.conjStarAlgEquiv (M.rep a) -
      U.conjStarAlgEquiv (M.rep a) * U.conjStarAlgEquiv M.operator = 0
    rw [← map_mul, ← map_mul, ← map_sub, h₃, map_zero]

/-- Unitary conjugation preserves degeneracy of odd Kasparov cycles. -/
@[simp, grind =] theorem isDegenerate_conj_iff (M : KasparovBimodule A B E₁)
    (U : UnitaryEquiv B E₁ E₂) : (M.conj U).IsDegenerate ↔ M.IsDegenerate :=
  ⟨fun h ↦ by simpa using isDegenerate_conj h U.symm, fun h ↦ isDegenerate_conj h U⟩

/-- Unitary equivalence of odd Kasparov `(A, B)`-bimodules (`∃ U, M₁.conj U = M₂`). -/
def UnitarilyEquiv (M₁ : KasparovBimodule A B E₁) (M₂ : KasparovBimodule A B E₂) : Prop :=
  ∃ U : UnitaryEquiv B E₁ E₂, M₁.conj U = M₂

lemma unitarilyEquiv_def (M₁ : KasparovBimodule A B E₁) (M₂ : KasparovBimodule A B E₂) :
    UnitarilyEquiv M₁ M₂ = ∃ U : UnitaryEquiv B E₁ E₂, M₁.conj U = M₂ := rfl

@[simp, grind =] lemma unitarilyEquiv_iff {M₁ : KasparovBimodule A B E₁}
    {M₂ : KasparovBimodule A B E₂} :
    UnitarilyEquiv M₁ M₂ ↔ ∃ U : UnitaryEquiv B E₁ E₂, M₁.conj U = M₂ := Iff.rfl

/-- Reflexivity of unitary equivalence on odd Kasparov bimodules. -/
@[refl] theorem UnitarilyEquiv.refl (M : KasparovBimodule A B E₁) : UnitarilyEquiv M M :=
  ⟨UnitaryEquiv.refl, M.conj_refl⟩

/-- Symmetry of unitary equivalence on odd Kasparov bimodules. -/
@[symm] theorem UnitarilyEquiv.symm {M₁ : KasparovBimodule A B E₁}
    {M₂ : KasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) : UnitarilyEquiv M₂ M₁ := by
  obtain ⟨U, rfl⟩ := h; exact ⟨U.symm, M₁.conj_conj_symm U⟩

/-- Transitivity of unitary equivalence on odd Kasparov bimodules. -/
@[trans] theorem UnitarilyEquiv.trans {M₁ : KasparovBimodule A B E₁}
    {M₂ : KasparovBimodule A B E₂} {M₃ : KasparovBimodule A B E₃}
    (h₁₂ : UnitarilyEquiv M₁ M₂) (h₂₃ : UnitarilyEquiv M₂ M₃) : UnitarilyEquiv M₁ M₃ := by
  obtain ⟨U, rfl⟩ := h₁₂; obtain ⟨V, rfl⟩ := h₂₃; exact ⟨U.trans V, (M₁.conj_trans U V).symm⟩

/-- `UnitarilyEquiv` is an equivalence relation on `KasparovBimodule A B E₁`. -/
theorem equivalence_unitarilyEquiv :
    Equivalence (UnitarilyEquiv : KasparovBimodule A B E₁ → KasparovBimodule A B E₁ → Prop) :=
  ⟨UnitarilyEquiv.refl, UnitarilyEquiv.symm, UnitarilyEquiv.trans⟩

/-- Unitary equivalence preserves self-adjointness of odd Kasparov cycles. -/
theorem UnitarilyEquiv.isSelfAdjointCycle_iff {M₁ : KasparovBimodule A B E₁}
    {M₂ : KasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) :
    M₁.IsSelfAdjointCycle ↔ M₂.IsSelfAdjointCycle := by
  obtain ⟨U, rfl⟩ := h; exact (M₁.isSelfAdjointCycle_conj_iff U).symm

/-- Unitary equivalence preserves degeneracy of odd Kasparov cycles. -/
theorem UnitarilyEquiv.isDegenerate_iff {M₁ : KasparovBimodule A B E₁}
    {M₂ : KasparovBimodule A B E₂} (h : UnitarilyEquiv M₁ M₂) :
    M₁.IsDegenerate ↔ M₂.IsDegenerate := by
  obtain ⟨U, rfl⟩ := h; exact (M₁.isDegenerate_conj_iff U).symm

end UnitaryEquiv

end KasparovBimodule

end CStarModule
