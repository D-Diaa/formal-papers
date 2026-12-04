module

public import PaperLib.AlgebraicGeometry.Motives.SmashIdeal
public import TauCeti.RepresentationTheory.FDRep.Pivotal

import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Conservativity Parity Lifting, Jannsen's Converse, and Voevodsky's & Kimura's Conjectures

This module builds on `PaperLib.AlgebraicGeometry.Motives.SmashIdeal` (re-exporting all of
`KimuraClosure` and `SmashIdeal`) to establish:

1. **Conservativity parity lifting and odd-decomposition smash-equivalence**:
   `TauCeti.symmetrizer_eq_zero_of_mem_negligibleIdeal`,
   `TauCeti.antisymmetrizer_eq_zero_of_mem_negligibleIdeal`,
   `TauCeti.isOddlyFiniteDim_of_symmetrizer_mem_negligibleIdeal`,
   `TauCeti.isEvenlyFiniteDim_of_antisymmetrizer_mem_negligibleIdeal`,
   `TauCeti.negligibleIdeal_hom_tateLine_self`, `TauCeti.negligibleIdeal_hom_biproduct_eq_bot`,
   `TauCeti.mem_negligibleIdeal_iff_isSmashNilpotent_of_odd_decomp`, and
   `TauCeti.negligibleHomSubmodule_eq_smashNilpotentSubmodule_of_odd_decomp`.
2. **Jannsen's converse, canonical (under standard Lean axioms) open conjectures, and André's
   implication**:
   `TauCeti.IsNumericallyParitySplit`,
   `TauCeti.isKimuraFiniteDim_iff_isNumericallyParitySplit_and_forall_nilpotent`,
   `TauCeti.KimuraConjectureFor`, `TauCeti.VoevodskyConjectureFor` (strictly as (Lean with standard
   axioms) `Prop`
   predicates following the `Mathlib` `RiemannHypothesis` pattern),
   `TauCeti.VoevodskyConjectureFor.kimuraConjectureFor`, and
   `TauCeti.voevodskyConjectureFor_id_imp_kimuraConjectureFor_id`.
3. **André's strictness separation on `FDRep.{0, 0} ℚ (Multiplicative ℤ)`**:
   every finite-dimensional rational group representation is evenly finite-dimensional
   (`TauCeti.isEvenlyFiniteDim_fdRep`, `TauCeti.kimuraConjectureFor_id_fdRep`), yet the
   2-dimensional unipotent Jordan representation carries a numerically trivial morphism that is not
   smash-nilpotent (`TauCeti.unipotentJordanIncl_mem_negligibleIdeal`,
   `TauCeti.not_isSmashNilpotent_unipotentJordanIncl`), proving
   `TauCeti.smashNilpotentIdeal_lt_negligibleIdeal_fdRep_multInt` and
   `TauCeti.not_kimuraConjectureFor_imp_voevodskyConjectureFor`.

## Main declarations

- `TauCeti.symmetrizer_eq_zero_of_mem_negligibleIdeal`,
  `TauCeti.antisymmetrizer_eq_zero_of_mem_negligibleIdeal`,
  `TauCeti.isOddlyFiniteDim_of_symmetrizer_mem_negligibleIdeal`,
  `TauCeti.isEvenlyFiniteDim_of_antisymmetrizer_mem_negligibleIdeal`
- `TauCeti.negligibleIdeal_hom_tateLine_self`, `TauCeti.negligibleIdeal_hom_biproduct_eq_bot`,
  `TauCeti.mem_negligibleIdeal_iff_isSmashNilpotent_of_odd_decomp`,
  `TauCeti.negligibleHomSubmodule_eq_smashNilpotentSubmodule_of_odd_decomp`
- `TauCeti.IsNumericallyParitySplit`,
  `TauCeti.isKimuraFiniteDim_iff_isNumericallyParitySplit_and_forall_nilpotent`
- `TauCeti.KimuraConjectureFor`, `TauCeti.VoevodskyConjectureFor`,
  `TauCeti.voevodskyConjectureFor_iff_eq_negligibleIdeal`,
  `TauCeti.voevodskyConjectureFor_iff_smashEquivalent`,
  `TauCeti.VoevodskyConjectureFor.kimuraConjectureFor`,
  `TauCeti.voevodskyConjectureFor_id_imp_kimuraConjectureFor_id`
- `TauCeti.isEvenlyFiniteDim_fdRep`, `TauCeti.kimuraConjectureFor_id_fdRep`,
  `TauCeti.unipotentJordanRep`, `TauCeti.unipotentJordanIncl`,
  `TauCeti.unipotentJordanIncl_mem_negligibleIdeal`,
  `TauCeti.not_isSmashNilpotent_unipotentJordanIncl`,
  `TauCeti.not_voevodskyConjectureFor_id_fdRep_multInt`,
  `TauCeti.smashNilpotentIdeal_lt_negligibleIdeal_fdRep_multInt`,
  `TauCeti.not_kimuraConjectureFor_imp_voevodskyConjectureFor`
-/

public section

open scoped BigOperators TensorProduct ZeroObject PaperLib.CategoryTheory.MonoidalIdeal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory
  BraidedCategory ExactPairing TauCeti.BraidGroup PaperLib.CategoryTheory

namespace TauCeti

universe v u

/-! ### 1. Tate-Line Vanishing, Voevodsky's & Kimura's Conjectures, and Parity Splitting -/

section NegligibleAndConjectures

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [SymmetricCategory C] [RigidCategory C]

/-- Every Tate line `T.line m` has trivial negligible endomorphisms:
`(negligibleIdeal C).hom (T.line m) (T.line m) = ⊥`. -/
theorem negligibleIdeal_hom_tateLine_self (T : PaperLib.AlgebraicGeometry.TateLineBundle C)
    (m : ℤ) :
    (negligibleIdeal C).hom (T.line m) (T.line m) = ⊥ := by
  ext f; rw [AddSubgroup.mem_bot]
  refine ⟨fun hf ↦ ?_, fun h0 ↦ h0 ▸ zero_mem _⟩
  let e : T.line m ⊗ T.line (-m) ≅ 𝟙_ C := T.lineTensorNegIso m
  have hf1 :
      e.inv ≫ (f ▷ T.line (-m)) ≫ e.hom ∈ (negligibleIdeal C).hom (𝟙_ C) (𝟙_ C) :=
    (negligibleIdeal C).comp_mem_left e.inv
      ((negligibleIdeal C).comp_mem_right e.hom ((negligibleIdeal C).whiskerRight_mem _ hf))
  rw [negligibleIdeal_hom_unit, AddSubgroup.mem_bot] at hf1
  have hf2 : f ▷ T.line (-m) = 0 := by
    simpa [Category.assoc] using congrArg (fun u ↦ e.hom ≫ u ≫ e.inv) hf1
  let eX : T.line m ≅ (T.line m ⊗ T.line (-m)) ⊗ T.line m :=
    (ρ_ (T.line m)).symm ≪≫ whiskerLeftIso (T.line m) (T.negTensorLineIso m).symm ≪≫
      (α_ (T.line m) (T.line (-m)) (T.line m)).symm
  have hnat : eX.hom ≫ ((f ▷ T.line (-m)) ▷ T.line m) ≫ eX.inv = f := by
    dsimp only [eX, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
    simp only [Category.assoc]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← hnat, hf2, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

/-- If `(negligibleIdeal C).hom L (f j) = ⊥` for every `j`, then
`(negligibleIdeal C).hom L (⨁ f) = ⊥`. -/
theorem negligibleIdeal_hom_biproduct_eq_bot {J : Type*} {L : C} (f : J → C)
    [HasBiproduct f] (hf : ∀ j, (negligibleIdeal C).hom L (f j) = ⊥) :
    (negligibleIdeal C).hom L (⨁ f) = ⊥ := by
  ext φ; rw [AddSubgroup.mem_bot]
  refine ⟨fun hφ ↦ biproduct.hom_ext _ _ fun j ↦ ?_, fun h0 ↦ h0 ▸ zero_mem _⟩
  have hj : φ ≫ biproduct.π f j ∈ (negligibleIdeal C).hom L (f j) :=
    (negligibleIdeal C).comp_mem_right _ hφ
  rw [hf j, AddSubgroup.mem_bot] at hj; simp [hj]

/-- **Voevodsky's Conjecture** for a family of objects `M : α → C` (canonical (Lean with standard
axioms) `Prop`
predicate following the `Mathlib` `RiemannHypothesis` pattern): every numerically trivial morphism
between objects in the image of `M` is smash-nilpotent. -/
def VoevodskyConjectureFor {α : Type*} (M : α → C) : Prop :=
  ∀ x y : α, (negligibleIdeal C).hom (M x) (M y) ≤ (smashNilpotentIdeal C).hom (M x) (M y)

/-- Definitional characterization of `VoevodskyConjectureFor`. -/
theorem voevodskyConjectureFor_def {α : Type*} (M : α → C) :
    VoevodskyConjectureFor M ↔
      ∀ x y : α,
        (negligibleIdeal C).hom (M x) (M y) ≤ (smashNilpotentIdeal C).hom (M x) (M y) :=
  Iff.rfl

/-- Morphismwise characterization of `VoevodskyConjectureFor`. -/
@[grind =] theorem voevodskyConjectureFor_iff {α : Type*} {M : α → C} :
    VoevodskyConjectureFor M ↔
      ∀ (x y : α) (f : M x ⟶ M y),
        f ∈ (negligibleIdeal C).hom (M x) (M y) → IsSmashNilpotent f := by
  simp only [voevodskyConjectureFor_def, IsConcreteLE.le_iff, mem_smashNilpotentIdeal_iff]

/-- Voevodsky's conjecture holds trivially for an empty indexing family. -/
@[simp] theorem voevodskyConjectureFor_empty {α : Type*} [IsEmpty α] (M : α → C) :
    VoevodskyConjectureFor M := fun x ↦ isEmptyElim x

/-- Whenever `End (𝟙_ C)` is reduced, `VoevodskyConjectureFor M` is equivalent to exact equality
of the negligible and smash-nilpotent ideals on all hom-groups `M x ⟶ M y`. -/
theorem voevodskyConjectureFor_iff_eq_negligibleIdeal [IsReduced (End (𝟙_ C))] {α : Type*}
    {M : α → C} :
    VoevodskyConjectureFor M ↔
      ∀ x y : α, (negligibleIdeal C).hom (M x) (M y) = (smashNilpotentIdeal C).hom (M x) (M y) :=
  ⟨fun h x y ↦ le_antisymm (h x y)
      (fun _ hf ↦ (mem_smashNilpotentIdeal_iff.mp hf).mem_negligibleIdeal),
    fun h x y ↦ (h x y).le⟩

/-- Equivalence-relation form of `VoevodskyConjectureFor`: numerical equivalence coincides with
smash-equivalence on all hom-groups `M x ⟶ M y`. -/
theorem voevodskyConjectureFor_iff_smashEquivalent [IsReduced (End (𝟙_ C))] {α : Type*}
    {M : α → C} :
    VoevodskyConjectureFor M ↔
      ∀ (x y : α) (f g : M x ⟶ M y),
        (toNumericalQuotient C).map f = (toNumericalQuotient C).map g ↔
          IsSmashEquivalent f g := by
  rw [voevodskyConjectureFor_iff]
  refine ⟨fun h x y f g ↦ ?_, fun h x y f hf ↦ ?_⟩
  · rw [(negligibleIdeal C).toMorphismIdeal.quotientFunctor_map_eq_iff, isSmashEquivalent_iff]
    exact ⟨h x y (f - g), fun hs ↦ hs.mem_negligibleIdeal⟩
  · have hfg := (h x y f 0).mp <| by
      rw [(negligibleIdeal C).toMorphismIdeal.quotientFunctor_map_eq_iff, sub_zero]; exact hf
    rwa [isSmashEquivalent_iff, sub_zero] at hfg

end NegligibleAndConjectures

section KimuraConjectureDef

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C] [HasBinaryBiproducts C]

/-- **Kimura's Conjecture** for a family of objects `M : α → C` (canonical (Lean with standard
axioms) `Prop`
predicate following the `Mathlib` `RiemannHypothesis` pattern): every object `M x` is
Kimura–O'Sullivan finite-dimensional. -/
def KimuraConjectureFor {α : Type*} (M : α → C) : Prop := ∀ x : α, IsKimuraFiniteDim (M x)

/-- Definitional characterization of `KimuraConjectureFor`. -/
theorem kimuraConjectureFor_def {α : Type*} (M : α → C) :
    KimuraConjectureFor M ↔ ∀ x : α, IsKimuraFiniteDim (M x) := Iff.rfl

/-- Implicit-argument characterization of `KimuraConjectureFor`. -/
@[grind =] theorem kimuraConjectureFor_iff {α : Type*} {M : α → C} :
    KimuraConjectureFor M ↔ ∀ x : α, IsKimuraFiniteDim (M x) := Iff.rfl

/-- Kimura's conjecture holds trivially for an empty indexing family. -/
@[simp] theorem kimuraConjectureFor_empty {α : Type*} [IsEmpty α] (M : α → C) :
    KimuraConjectureFor M := fun x ↦ isEmptyElim x

end KimuraConjectureDef

/-! ### 2. Conservativity Parity Lifting, Odd Smash-Equivalence, and Jannsen's Converse -/

section ConservativityAndJannsen

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C] [RigidCategory C]

/-- An object `X` is *numerically parity-split* if its image in `NumericalQuotient C` splits via
complementary orthogonal idempotents lifting to `ePos`, `eNeg : X ⟶ X` whose `(d₁ + 1)`-st
antisymmetrizer and `(d₂ + 1)`-st symmetrizer vanish numerically. -/
def IsNumericallyParitySplit (X : C) : Prop :=
  ∃ (ePos eNeg : X ⟶ X) (d₁ d₂ : ℕ),
    (toNumericalQuotient C).map ePos ≫ (toNumericalQuotient C).map ePos =
      (toNumericalQuotient C).map ePos ∧
    (toNumericalQuotient C).map (ePos + eNeg) = 𝟙 ((toNumericalQuotient C).obj X) ∧
    tensorPowMap ePos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) ∈
      (negligibleIdeal C).hom (tensorPow X (d₁ + 1)) (tensorPow X (d₁ + 1)) ∧
    tensorPowMap eNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) ∈
      (negligibleIdeal C).hom (tensorPow X (d₂ + 1)) (tensorPow X (d₂ + 1))

/-- Definitional characterization of `IsNumericallyParitySplit`. -/
theorem isNumericallyParitySplit_def (X : C) :
    IsNumericallyParitySplit X ↔
      ∃ (ePos eNeg : X ⟶ X) (d₁ d₂ : ℕ),
        (toNumericalQuotient C).map ePos ≫ (toNumericalQuotient C).map ePos =
          (toNumericalQuotient C).map ePos ∧
        (toNumericalQuotient C).map (ePos + eNeg) = 𝟙 ((toNumericalQuotient C).obj X) ∧
        tensorPowMap ePos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) ∈
          (negligibleIdeal C).hom (tensorPow X (d₁ + 1)) (tensorPow X (d₁ + 1)) ∧
        tensorPowMap eNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) ∈
          (negligibleIdeal C).hom (tensorPow X (d₂ + 1)) (tensorPow X (d₂ + 1)) := Iff.rfl

/-- Implicit-argument characterization of `IsNumericallyParitySplit`. -/
@[grind =] theorem isNumericallyParitySplit_iff {X : C} :
    IsNumericallyParitySplit X ↔
      ∃ (ePos eNeg : X ⟶ X) (d₁ d₂ : ℕ),
        (toNumericalQuotient C).map ePos ≫ (toNumericalQuotient C).map ePos =
          (toNumericalQuotient C).map ePos ∧
        (toNumericalQuotient C).map (ePos + eNeg) = 𝟙 ((toNumericalQuotient C).obj X) ∧
        tensorPowMap ePos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) ∈
          (negligibleIdeal C).hom (tensorPow X (d₁ + 1)) (tensorPow X (d₁ + 1)) ∧
        tensorPowMap eNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) ∈
          (negligibleIdeal C).hom (tensorPow X (d₂ + 1)) (tensorPow X (d₂ + 1)) := Iff.rfl

/-- **Odd-decomposition smash-equivalence criterion**: if `X ≅ O ⊞ E` where `O` is oddly
finite-dimensional, `L` is an even line object, and every numerically trivial morphism `L ⟶ E` is
smash-nilpotent (in particular, if `(negligibleIdeal C).hom L E = ⊥`), then numerical triviality
and smash-nilpotence coincide on `L ⟶ X`. -/
theorem mem_negligibleIdeal_iff_isSmashNilpotent_of_odd_decomp [HasBinaryBiproducts C]
    [IsReduced (End (𝟙_ C))] {L X O E : C} (e : X ≅ O ⊞ E) (hL : IsEvenLineObject L)
    (hO : IsOddlyFiniteDim O)
    (hE : (negligibleIdeal C).hom L E ≤ (smashNilpotentIdeal C).hom L E) (f : L ⟶ X) :
    f ∈ (negligibleIdeal C).hom L X ↔ IsSmashNilpotent f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.mem_negligibleIdeal⟩
  have hdecomp : f = (f ≫ e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
      (f ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) := by
    calc f = f ≫ e.hom ≫ 𝟙 (O ⊞ E) ≫ e.inv := by simp
      _ = f ≫ e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
          rw [biprod.total]
      _ = _ := by simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [hdecomp]
  exact ((hO.isSmashNilpotent_of_isEvenLineObject hL _).comp_right _).add
    ((mem_smashNilpotentIdeal_iff.mp
      (hE ((negligibleIdeal C).comp_mem_right (e.hom ≫ biprod.snd) hf))).comp_right _)

/-- Every Kimura finite-dimensional object is numerically parity-split. -/
theorem IsKimuraFiniteDim.isNumericallyParitySplit [HasBinaryBiproducts C] {X : C}
    (hX : IsKimuraFiniteDim X) : IsNumericallyParitySplit X := by
  obtain ⟨Xp, Xn, hXp, hXn, ⟨e⟩⟩ := isKimuraFiniteDim_iff.mp hX
  obtain ⟨d₁, hd₁⟩ := isEvenlyFiniteDim_iff.mp hXp
  obtain ⟨d₂, hd₂⟩ := isOddlyFiniteDim_iff.mp hXn
  let ePos : X ⟶ X := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
  let eNeg : X ⟶ X := e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv
  refine ⟨ePos, eNeg, d₁, d₂, ?_, ?_, ?_, ?_⟩
  · rw [← (toNumericalQuotient C).map_comp]; congr 1; simp [ePos]
  · rw [show ePos + eNeg = 𝟙 X by
      dsimp only [ePos, eNeg]
      rw [← Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        ← Preadditive.add_comp, biprod.total, Category.id_comp, e.hom_inv_id]]
    exact (toNumericalQuotient C).map_id X
  · have h0 : tensorPowMap ePos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) = 0 := by
      dsimp only [ePos]
      rw [tensorPowMap_comp, tensorPowMap_comp, tensorPowMap_comp, Category.assoc, Category.assoc,
        Category.assoc, tensorPowMap_comp_antisymmetrizer, tensorPowMap_comp_antisymmetrizer_assoc,
        hd₁, zero_comp, comp_zero, comp_zero]
    rw [h0]; exact zero_mem _
  · have h0 : tensorPowMap eNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) = 0 := by
      dsimp only [eNeg]
      rw [tensorPowMap_comp, tensorPowMap_comp, tensorPowMap_comp, Category.assoc, Category.assoc,
        Category.assoc, tensorPowMap_comp_symmetrizer, tensorPowMap_comp_symmetrizer_assoc,
        hd₂, zero_comp, comp_zero, comp_zero]
    rw [h0]; exact zero_mem _

/-- The monoidal unit `𝟙_ C` is numerically parity-split. -/
@[simp] theorem isNumericallyParitySplit_tensorUnit [HasZeroObject C] [HasBinaryBiproducts C] :
    IsNumericallyParitySplit (𝟙_ C) :=
  isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim.isNumericallyParitySplit

variable [MonoidalLinear ℚ C]

private lemma eq_zero_of_isIdempotentElem_of_isNilpotent {R : Type*} [Ring R] {e : R}
    (he : e * e = e) (hnil : IsNilpotent e) : e = 0 := by
  obtain ⟨m, hm⟩ := hnil
  cases m with
  | zero => rw [pow_zero] at hm; calc e = e * 1 := (mul_one e).symm
      _ = e * 0 := by rw [hm]
      _ = 0 := mul_zero e
  | succ k =>
    have hpow : ∀ n : ℕ, e ^ (n + 1) = e := fun n ↦ by
      induction n with | zero => exact pow_one e | succ n ih => rw [pow_succ, ih, he]
    rwa [hpow k] at hm

/-- **Conservativity lifting for `symmetrizer`**: if `X` is Kimura finite-dimensional and
`symmetrizer X n` is numerically trivial, then `symmetrizer X n = 0`. -/
theorem symmetrizer_eq_zero_of_mem_negligibleIdeal [HasZeroObject C] [HasBinaryBiproducts C]
    {X : C} (hX : IsKimuraFiniteDim X) {n : ℕ}
    (hsym : symmetrizer X n ∈ (negligibleIdeal C).hom (tensorPow X n) (tensorPow X n)) :
    symmetrizer X n = 0 :=
  congrArg End.asHom <| eq_zero_of_isIdempotentElem_of_isNilpotent
    (End.ext (by rw [End.mul_asHom]; exact symmetrizer_idem X n))
    (PaperLib.CategoryTheory.IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal
      (hX.tensorPow n) (mem_negligibleEndTwoSidedIdeal_iff.mpr hsym))

/-- **Conservativity lifting for `antisymmetrizer`**: if `X` is Kimura finite-dimensional and
`antisymmetrizer X n` is numerically trivial, then `antisymmetrizer X n = 0`. -/
theorem antisymmetrizer_eq_zero_of_mem_negligibleIdeal [HasZeroObject C] [HasBinaryBiproducts C]
    {X : C} (hX : IsKimuraFiniteDim X) {n : ℕ}
    (halt : antisymmetrizer X n ∈ (negligibleIdeal C).hom (tensorPow X n) (tensorPow X n)) :
    antisymmetrizer X n = 0 :=
  congrArg End.asHom <| eq_zero_of_isIdempotentElem_of_isNilpotent
    (End.ext (by rw [End.mul_asHom]; exact antisymmetrizer_idem X n))
    (PaperLib.CategoryTheory.IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal
      (hX.tensorPow n) (mem_negligibleEndTwoSidedIdeal_iff.mpr halt))

/-- If `X` is Kimura finite-dimensional and `symmetrizer X (d + 1)` is numerically trivial, then
`X` is oddly finite-dimensional. -/
theorem isOddlyFiniteDim_of_symmetrizer_mem_negligibleIdeal [HasZeroObject C]
    [HasBinaryBiproducts C] {X : C} (hX : IsKimuraFiniteDim X) {d : ℕ}
    (hsym : symmetrizer X (d + 1) ∈
      (negligibleIdeal C).hom (tensorPow X (d + 1)) (tensorPow X (d + 1))) :
    IsOddlyFiniteDim X :=
  isOddlyFiniteDim_iff.mpr ⟨d, symmetrizer_eq_zero_of_mem_negligibleIdeal hX hsym⟩

/-- If `X` is Kimura finite-dimensional and `antisymmetrizer X (d + 1)` is numerically trivial, then
`X` is evenly finite-dimensional. -/
theorem isEvenlyFiniteDim_of_antisymmetrizer_mem_negligibleIdeal [HasZeroObject C]
    [HasBinaryBiproducts C] {X : C} (hX : IsKimuraFiniteDim X) {d : ℕ}
    (halt : antisymmetrizer X (d + 1) ∈
      (negligibleIdeal C).hom (tensorPow X (d + 1)) (tensorPow X (d + 1))) :
    IsEvenlyFiniteDim X :=
  isEvenlyFiniteDim_iff.mpr ⟨d, antisymmetrizer_eq_zero_of_mem_negligibleIdeal hX halt⟩

/-- Submodule equality form of `mem_negligibleIdeal_iff_isSmashNilpotent_of_odd_decomp`. -/
theorem negligibleHomSubmodule_eq_smashNilpotentSubmodule_of_odd_decomp [HasBinaryBiproducts C]
    [IsReduced (End (𝟙_ C))] {L X O E : C} (e : X ≅ O ⊞ E) (hL : IsEvenLineObject L)
    (hO : IsOddlyFiniteDim O)
    (hE : (negligibleIdeal C).hom L E ≤ (smashNilpotentIdeal C).hom L E) :
    negligibleHomSubmodule L X = smashNilpotentSubmodule L X :=
  Submodule.ext fun f ↦ by
    rw [mem_negligibleHomSubmodule_iff, mem_smashNilpotentSubmodule_iff]
    exact mem_negligibleIdeal_iff_isSmashNilpotent_of_odd_decomp e hL hO hE f

omit [Linear ℚ C] [SymmetricCategory C] [RigidCategory C] [MonoidalLinear ℚ C] in
private lemma tensorPowMap_sub_mem_ideal (I : MonoidalIdeal C) {X Y : C} {f g : X ⟶ Y}
    (hfg : f - g ∈ I.hom X Y) :
    ∀ n : ℕ, tensorPowMap f n - tensorPowMap g n ∈ I.hom (tensorPow X n) (tensorPow Y n)
  | 0 => by rw [tensorPowMap_zero, tensorPowMap_zero, sub_self]; exact zero_mem _
  | n + 1 => by
    have hsubL :
        (f - g) ⊗ₘ tensorPowMap f n = f ⊗ₘ tensorPowMap f n - g ⊗ₘ tensorPowMap f n :=
      eq_sub_of_add_eq (by rw [← MonoidalPreadditive.add_tensor, sub_add_cancel])
    have hsubR : g ⊗ₘ (tensorPowMap f n - tensorPowMap g n) =
        g ⊗ₘ tensorPowMap f n - g ⊗ₘ tensorPowMap g n :=
      eq_sub_of_add_eq (by rw [← MonoidalPreadditive.tensor_add, sub_add_cancel])
    rw [tensorPowMap_succ, tensorPowMap_succ,
      show (f ⊗ₘ tensorPowMap f n) - (g ⊗ₘ tensorPowMap g n) =
        ((f - g) ⊗ₘ tensorPowMap f n) + (g ⊗ₘ (tensorPowMap f n - tensorPowMap g n)) by
        rw [hsubL, hsubR]; abel]
    refine add_mem ?_ ?_
    · rw [tensorHom_def]; exact I.comp_mem_right _ (I.whiskerRight_mem _ hfg)
    · rw [tensorHom_def']; exact I.comp_mem_right _ (I.whiskerLeft_mem _
        (tensorPowMap_sub_mem_ideal I hfg n))

/-- **Jannsen's converse / Kimura characterization**: in an idempotent-complete `ℚ`-linear
symmetric rigid category with finite binary biproducts and a zero object, an object `X` is Kimura
finite-dimensional if and only if `X` is numerically parity-split and every numerically trivial
endomorphism of every tensor power `tensorPow X n` is nilpotent. -/
theorem isKimuraFiniteDim_iff_isNumericallyParitySplit_and_forall_nilpotent [HasZeroObject C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] (X : C) :
    IsKimuraFiniteDim X ↔
      IsNumericallyParitySplit X ∧
        ∀ (n : ℕ) (u : End (tensorPow X n)),
          u.asHom ∈ (negligibleIdeal C).hom (tensorPow X n) (tensorPow X n) →
            IsNilpotent u := by
  refine ⟨fun hX ↦ ⟨hX.isNumericallyParitySplit, fun n u hu ↦
    PaperLib.CategoryTheory.IsKimuraFiniteDim.isNilpotent_of_mem_negligibleEndTwoSidedIdeal
      (hX.tensorPow n) (mem_negligibleEndTwoSidedIdeal_iff.mpr hu)⟩, fun ⟨hsplit, hnil⟩ ↦ ?_⟩
  obtain ⟨ePos, eNeg, d₁, d₂, hpIdem, hpSum, hposNeg, hnegNeg⟩ := hsplit
  have hnilX :
      ∀ u : End X, u.asHom ∈ (negligibleIdeal C).hom X X → IsNilpotent u := fun u hu ↦ by
    let e1 : tensorPow X 1 ≅ X := ρ_ X
    let u1 : End (tensorPow X 1) := End.of (e1.hom ≫ u.asHom ≫ e1.inv)
    obtain ⟨m, hm⟩ := hnil 1 u1
      ((negligibleIdeal C).comp_mem_left e1.hom ((negligibleIdeal C).comp_mem_right e1.inv hu))
    refine ⟨m, End.ext ?_⟩
    have hpow : ∀ k : ℕ, (u1 ^ k).asHom = e1.hom ≫ (u ^ k).asHom ≫ e1.inv := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, ih]; simp [u1, Category.assoc]
    have h0 := congrArg End.asHom hm; rw [hpow m, End.zero_asHom] at h0
    simpa [Category.assoc] using congrArg (fun f ↦ e1.inv ≫ f ≫ e1.hom) h0
  obtain ⟨qPos, hqPos_idem, hqPos_map, hqNeg_idem, hqPN, hqNP, hqNeg_map⟩ :=
    exists_orthogonal_idempotent_lift_toNumericalQuotient hnilX ((toNumericalQuotient C).map ePos)
      hpIdem
  let qNeg : X ⟶ X := 𝟙 X - qPos
  have hqNeg_eq : (toNumericalQuotient C).map qNeg = (toNumericalQuotient C).map eNeg := by
    rw [hqNeg_map]
    have h := (toNumericalQuotient C).map_add (f := ePos) (g := eNeg)
    rw [hpSum] at h; exact (eq_sub_of_add_eq' h.symm).symm
  obtain ⟨Xp, iP, rP, hirP, hriP⟩ := IsIdempotentComplete.idempotents_split X qPos hqPos_idem
  obtain ⟨Xn, iN, rN, hirN, hriN⟩ := IsIdempotentComplete.idempotents_split X qNeg hqNeg_idem
  have hPN : iP ≫ rN = 0 := by
    calc iP ≫ rN = (iP ≫ rP) ≫ iP ≫ rN ≫ (iN ≫ rN) := by
          rw [hirP, hirN, Category.id_comp, Category.comp_id]
      _ = iP ≫ ((rP ≫ iP) ≫ (rN ≫ iN)) ≫ rN := by simp only [Category.assoc]
      _ = 0 := by rw [hriP, hriN, hqPN, zero_comp, comp_zero]
  have hNP : iN ≫ rP = 0 := by
    calc iN ≫ rP = (iN ≫ rN) ≫ iN ≫ rP ≫ (iP ≫ rP) := by
          rw [hirN, hirP, Category.id_comp, Category.comp_id]
      _ = iN ≫ ((rN ≫ iN) ≫ (rP ≫ iP)) ≫ rP := by simp only [Category.assoc]
      _ = 0 := by rw [hriN, hriP, hqNP, zero_comp, comp_zero]
  let eIso : X ≅ Xp ⊞ Xn :=
    { hom := biprod.lift rP rN, inv := biprod.desc iP iN
      hom_inv_id := by rw [biprod.lift_desc, hriP, hriN]; simp [qNeg]
      inv_hom_id := by ext <;> simp [hirP, hirN, hPN, hNP] }
  have hqPos_diff : qPos - ePos ∈ (negligibleIdeal C).hom X X :=
    (negligibleIdeal C).toMorphismIdeal.quotientFunctor_map_eq_iff.mp hqPos_map
  have hqNeg_diff : qNeg - eNeg ∈ (negligibleIdeal C).hom X X :=
    (negligibleIdeal C).toMorphismIdeal.quotientFunctor_map_eq_iff.mp hqNeg_eq
  have hposZero : tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) = 0 := by
    have hmem : tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) ∈
        (negligibleIdeal C).hom (tensorPow X (d₁ + 1)) (tensorPow X (d₁ + 1)) := by
      rw [show tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) =
          (tensorPowMap qPos (d₁ + 1) - tensorPowMap ePos (d₁ + 1)) ≫
            antisymmetrizer X (d₁ + 1) +
          tensorPowMap ePos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1) by
          rw [Preadditive.sub_comp, sub_add_cancel]]
      exact add_mem ((negligibleIdeal C).comp_mem_right _
        (tensorPowMap_sub_mem_ideal (negligibleIdeal C) hqPos_diff (d₁ + 1))) hposNeg
    have hidem : End.of (tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1)) *
        End.of (tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1)) =
        End.of (tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1)) := End.ext <| by
      rw [End.mul_asHom]
      change (tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1)) ≫
        (tensorPowMap qPos (d₁ + 1) ≫ antisymmetrizer X (d₁ + 1)) = _
      rw [Category.assoc, ← tensorPowMap_comp_antisymmetrizer_assoc, ← tensorPowMap_comp_assoc,
        hqPos_idem, antisymmetrizer_idem]
    exact congrArg End.asHom <| eq_zero_of_isIdempotentElem_of_isNilpotent hidem
      (hnil (d₁ + 1) _ hmem)
  have hnegZero : tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) = 0 := by
    have hmem : tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) ∈
        (negligibleIdeal C).hom (tensorPow X (d₂ + 1)) (tensorPow X (d₂ + 1)) := by
      rw [show tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) =
          (tensorPowMap qNeg (d₂ + 1) - tensorPowMap eNeg (d₂ + 1)) ≫
            symmetrizer X (d₂ + 1) +
          tensorPowMap eNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1) by
          rw [Preadditive.sub_comp, sub_add_cancel]]
      exact add_mem ((negligibleIdeal C).comp_mem_right _
        (tensorPowMap_sub_mem_ideal (negligibleIdeal C) hqNeg_diff (d₂ + 1))) hnegNeg
    have hidem : End.of (tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1)) *
        End.of (tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1)) =
        End.of (tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1)) := End.ext <| by
      rw [End.mul_asHom]
      change (tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1)) ≫
        (tensorPowMap qNeg (d₂ + 1) ≫ symmetrizer X (d₂ + 1)) = _
      rw [Category.assoc, ← tensorPowMap_comp_symmetrizer_assoc, ← tensorPowMap_comp_assoc,
        hqNeg_idem, symmetrizer_idem]
    exact congrArg End.asHom <| eq_zero_of_isIdempotentElem_of_isNilpotent hidem
      (hnil (d₂ + 1) _ hmem)
  have hXp_even : IsEvenlyFiniteDim Xp := isEvenlyFiniteDim_iff.mpr ⟨d₁, by
    calc antisymmetrizer Xp (d₁ + 1)
        = tensorPowMap (iP ≫ rP) (d₁ + 1) ≫ antisymmetrizer Xp (d₁ + 1) ≫
            tensorPowMap (iP ≫ rP) (d₁ + 1) := by simp [hirP]
      _ = tensorPowMap iP (d₁ + 1) ≫ (tensorPowMap (rP ≫ iP) (d₁ + 1) ≫
            antisymmetrizer X (d₁ + 1)) ≫ tensorPowMap rP (d₁ + 1) := by
          simp only [tensorPowMap_comp, Category.assoc, tensorPowMap_comp_antisymmetrizer_assoc]
      _ = 0 := by rw [hriP, hposZero, zero_comp, comp_zero]⟩
  have hXn_odd : IsOddlyFiniteDim Xn := isOddlyFiniteDim_iff.mpr ⟨d₂, by
    calc symmetrizer Xn (d₂ + 1)
        = tensorPowMap (iN ≫ rN) (d₂ + 1) ≫ symmetrizer Xn (d₂ + 1) ≫
            tensorPowMap (iN ≫ rN) (d₂ + 1) := by simp [hirN]
      _ = tensorPowMap iN (d₂ + 1) ≫ (tensorPowMap (rN ≫ iN) (d₂ + 1) ≫
            symmetrizer X (d₂ + 1)) ≫ tensorPowMap rN (d₂ + 1) := by
          simp only [tensorPowMap_comp, Category.assoc, tensorPowMap_comp_symmetrizer_assoc]
      _ = 0 := by rw [hriN, hnegZero, zero_comp, comp_zero]⟩
  exact isKimuraFiniteDim_iff.mpr ⟨Xp, Xn, hXp_even, hXn_odd, ⟨eIso⟩⟩

/-- **André's Conditional Implication (Théorème 3.33)**: if `M : α → C` is closed under tensor
powers up to isomorphism, every `M x` is numerically parity-split, and Voevodsky's conjecture
holds for `M`, then Kimura's conjecture holds for `M`. -/
theorem VoevodskyConjectureFor.kimuraConjectureFor [HasZeroObject C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] {α : Type*} {M : α → C} (hVoe : VoevodskyConjectureFor M)
    (hpow : ∀ (x : α) (n : ℕ), ∃ y : α, Nonempty (tensorPow (M x) n ≅ M y))
    (hsplit : ∀ x : α, IsNumericallyParitySplit (M x)) : KimuraConjectureFor M := fun x ↦ by
  rw [isKimuraFiniteDim_iff_isNumericallyParitySplit_and_forall_nilpotent]
  refine ⟨hsplit x, fun n u hu ↦ ?_⟩
  obtain ⟨y, ⟨e⟩⟩ := hpow x n
  have hsmash : IsSmashNilpotent (e.inv ≫ u.asHom ≫ e.hom) :=
    mem_smashNilpotentIdeal_iff.mp <| hVoe y y
      ((negligibleIdeal C).comp_mem_left e.inv ((negligibleIdeal C).comp_mem_right e.hom hu))
  have huSmash : IsSmashNilpotent u.asHom := by
    simpa [Category.assoc] using (hsmash.comp_left e.hom).comp_right e.inv
  exact huSmash.isNilpotent_end

/-- Whole-category form of André's implication: if every object of `C` is numerically parity-split,
then `VoevodskyConjectureFor id → KimuraConjectureFor id`. -/
theorem voevodskyConjectureFor_id_imp_kimuraConjectureFor_id [HasZeroObject C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C]
    (hsplit : ∀ X : C, IsNumericallyParitySplit X)
    (hVoe : VoevodskyConjectureFor (id : C → C)) : KimuraConjectureFor (id : C → C) :=
  hVoe.kimuraConjectureFor (fun X n ↦ ⟨tensorPow X n, ⟨Iso.refl _⟩⟩) hsplit

end ConservativityAndJannsen

/-! ### 3. André's Strictness Separation on `FDRep.{0, 0} ℚ (Multiplicative ℤ)` -/

section AndreStrictness

section FDRepEven

variable {G : Type} [Group G]

private def pureTensorFDRep (V : FDRep.{0, 0} ℚ G) :
    ∀ (n : ℕ), (Fin n → V) → (tensorPow V n : FDRep.{0, 0} ℚ G)
  | 0, _ => (1 : ℚ)
  | n + 1, v => v 0 ⊗ₜ[ℚ] pureTensorFDRep V n (fun i ↦ v i.succ)

private lemma pureTensorFDRep_update_add (V : FDRep.{0, 0} ℚ G) :
    ∀ {n : ℕ} (v : Fin n → V) (i : Fin n) (x y : V),
      pureTensorFDRep V n (Function.update v i (x + y)) =
        pureTensorFDRep V n (Function.update v i x) + pureTensorFDRep V n (Function.update v i y)
  | 0, _, i, _, _ => i.elim0
  | n + 1, v, i, x, y => Fin.cases (by
      have ht : ∀ z : V, (fun k : Fin n ↦ Function.update v 0 z k.succ) = fun k ↦ v k.succ :=
        fun _ ↦ funext fun k ↦ Function.update_of_ne (Fin.succ_ne_zero k) _ _
      simp only [pureTensorFDRep, Function.update_self, TensorProduct.add_tmul, ht]) (fun j ↦ by
      have ht : ∀ z : V, (fun k : Fin n ↦ Function.update v j.succ z k.succ) =
          Function.update (fun k : Fin n ↦ v k.succ) j z := fun z ↦ funext fun k ↦ by
        rcases eq_or_ne k j with rfl | hne
        · simp
        · simp [Function.update_of_ne hne, Function.update_of_ne ((Fin.succ_injective _).ne hne)]
      simp only [pureTensorFDRep, Function.update_of_ne (Fin.succ_ne_zero j).symm, ht,
        pureTensorFDRep_update_add V (fun k ↦ v k.succ) j x y, TensorProduct.tmul_add]) i

private lemma pureTensorFDRep_update_smul (V : FDRep.{0, 0} ℚ G) :
    ∀ {n : ℕ} (v : Fin n → V) (i : Fin n) (c : ℚ) (x : V),
      pureTensorFDRep V n (Function.update v i (c • x)) =
        c • pureTensorFDRep V n (Function.update v i x)
  | 0, _, i, _, _ => i.elim0
  | n + 1, v, i, c, x => Fin.cases (by
      have ht : ∀ z : V, (fun k : Fin n ↦ Function.update v 0 z k.succ) = fun k ↦ v k.succ :=
        fun _ ↦ funext fun k ↦ Function.update_of_ne (Fin.succ_ne_zero k) _ _
      simp only [pureTensorFDRep, Function.update_self, ht,
        ← TensorProduct.smul_tmul']) (fun j ↦ by
      have ht : ∀ z : V, (fun k : Fin n ↦ Function.update v j.succ z k.succ) =
          Function.update (fun k : Fin n ↦ v k.succ) j z := fun z ↦ funext fun k ↦ by
        rcases eq_or_ne k j with rfl | hne
        · simp
        · simp [Function.update_of_ne hne, Function.update_of_ne ((Fin.succ_injective _).ne hne)]
      simp only [pureTensorFDRep, Function.update_of_ne (Fin.succ_ne_zero j).symm, ht,
        pureTensorFDRep_update_smul V (fun k ↦ v k.succ) j c x, TensorProduct.tmul_smul]) i

private lemma pureTensorFDRep_update_sum (V : FDRep.{0, 0} ℚ G) {n : ℕ} {ι : Type*}
    (s : Finset ι) (v : Fin n → V) (i : Fin n) (f : ι → V) :
    pureTensorFDRep V n (Function.update v i (∑ a ∈ s, f a)) =
      ∑ a ∈ s, pureTensorFDRep V n (Function.update v i (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pureTensorFDRep_update_smul V v i 0 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pureTensorFDRep_update_add, ih]

private lemma span_pureTensorFDRep_eq_top (V : FDRep.{0, 0} ℚ G) :
    ∀ n : ℕ, Submodule.span ℚ (Set.range (pureTensorFDRep V n)) = ⊤
  | 0 => eq_top_iff.mpr fun (q : ℚ) _ ↦ by
      have h1 : (1 : ℚ) ∈ Submodule.span ℚ (Set.range (pureTensorFDRep V 0)) :=
        Submodule.subset_span ⟨Fin.elim0, rfl⟩
      simpa using Submodule.smul_mem _ q h1
  | n + 1 => eq_top_iff.mpr fun x _ ↦ by
      refine TensorProduct.inductionOn x (fun v w ↦ ?_) (fun _ _ hx hy ↦ add_mem hx hy)
      have hw : w ∈ Submodule.span ℚ (Set.range (pureTensorFDRep V n)) := by
        rw [span_pureTensorFDRep_eq_top V n]; trivial
      refine Submodule.span_induction (p := fun w _ ↦
        v ⊗ₜ[ℚ] w ∈ Submodule.span ℚ (Set.range (pureTensorFDRep V (n + 1)))) ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact add_mem ha hb)
        (fun c _ _ ha ↦ by rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ c ha) hw
      rintro _ ⟨u, rfl⟩; exact Submodule.subset_span ⟨Fin.cons v u, rfl⟩

private lemma adjBraidingSwapHom_pureTensorFDRep (V : FDRep.{0, 0} ℚ G) :
    ∀ (n : ℕ) (i : Fin (n - 1)) (v : Fin n → V),
      (adjBraidingSwapHom V n i).hom.hom.hom (pureTensorFDRep V n v) =
        pureTensorFDRep V n (v ∘ transposition i)
  | 0, i, _ => i.elim0
  | 1, i, _ => i.elim0
  | m + 2, i, v => Fin.cases (by
      rw [adjBraidingSwapHom_zero]
      change v (Fin.succ 0) ⊗ₜ[ℚ]
          (v 0 ⊗ₜ[ℚ] pureTensorFDRep V m (fun k ↦ v k.succ.succ)) =
        pureTensorFDRep V (m + 2) (v ∘ transposition (n := m + 2) (0 : Fin (m + 1)))
      dsimp only [pureTensorFDRep, Function.comp_apply]
      rw [show transposition (n := m + 2) (0 : Fin (m + 1)) = Equiv.swap 0 (Fin.succ 0) by
        rw [transposition_eq_swap_castSucc_succ]; rfl, Equiv.swap_apply_left,
        Equiv.swap_apply_right, show (fun k : Fin m ↦
          v (Equiv.swap (0 : Fin (m + 2)) (Fin.succ 0) k.succ.succ)) =
          (fun k : Fin m ↦ v k.succ.succ) from funext fun k ↦
            congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              ((Fin.succ_injective _).ne (Fin.succ_ne_zero k)))])
      (fun j ↦ by
        rw [adjBraidingSwapHom_succ, ← permShiftSucc_transposition]
        change v 0 ⊗ₜ[ℚ] (adjBraidingSwapHom V (m + 1) j).hom.hom.hom
            (pureTensorFDRep V (m + 1) (fun k ↦ v k.succ)) =
          v (permShiftSucc (transposition (n := m + 1) j) 0) ⊗ₜ[ℚ]
            pureTensorFDRep V (m + 1)
              (fun k ↦ v (permShiftSucc (transposition (n := m + 1) j) k.succ))
        rw [adjBraidingSwapHom_pureTensorFDRep V (m + 1) j (fun k ↦ v k.succ)]; simp; rfl) i

private lemma tensorPowPerm_pureTensorFDRep (V : FDRep.{0, 0} ℚ G) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → V) :
    (tensorPowPerm V n σ).hom.hom.hom (pureTensorFDRep V n v) =
      pureTensorFDRep V n (v ∘ ⇑(σ⁻¹)) :=
  (permCoxeterSystem n).simple_induction (p := fun σ ↦ ∀ w : Fin n → V,
    (tensorPowPerm V n σ).hom.hom.hom (pureTensorFDRep V n w) =
      pureTensorFDRep V n (w ∘ ⇑(σ⁻¹))) σ
    (fun i w ↦ by
      rw [permCoxeterSystem_simple, tensorPowPerm_transposition,
        inv_eq_of_mul_eq_one_right (transposition_mul_self i)]
      exact adjBraidingSwapHom_pureTensorFDRep V n i w)
    (fun _ ↦ by rw [tensorPowPerm_one, inv_one]; rfl)
    (fun _ _ h₁ h₂ w ↦ by
      rw [tensorPowPerm_mul, Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
        h₂, h₁, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_assoc]) v

/-- Every finite-dimensional rational group representation `V : FDRep.{0, 0} ℚ G` is evenly
finite-dimensional (with `antisymmetrizer V (Module.finrank ℚ V + 1) = 0`). -/
theorem isEvenlyFiniteDim_fdRep (V : FDRep.{0, 0} ℚ G) : IsEvenlyFiniteDim V := by
  let d := Module.finrank ℚ V
  refine isEvenlyFiniteDim_iff.mpr ⟨d, Action.Hom.ext <| FGModuleCat.hom_ext <| ?_⟩
  have hrep : ∀ (w : Fin (d + 1) → V) {i₀ i₁ : Fin (d + 1)},
      i₀ ≠ i₁ → w i₀ = w i₁ →
      (antisymmetrizer V (d + 1)).hom.hom.hom (pureTensorFDRep V (d + 1) w) = 0 := by
    intro w i₀ i₁ hne heq
    let τ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i₀ i₁
    have hfix : w ∘ ⇑(τ⁻¹) = w := funext fun k ↦ by
      simp only [Function.comp_apply, τ, Equiv.swap_inv]
      by_cases h0 : k = i₀
      · subst h0; simp [heq]
      · by_cases h1 : k = i₁
        · subst h1; simp [heq]
        · simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hcomp := congrArg (fun f : tensorPow V (d + 1) ⟶ tensorPow V (d + 1) ↦
      f.hom.hom.hom (pureTensorFDRep V (d + 1) w)) (tensorPowPerm_comp_antisymmetrizer V (d + 1) τ)
    rw [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply,
      tensorPowPerm_pureTensorFDRep, hfix, Equiv.Perm.sign_swap hne] at hcomp
    have hneg : (antisymmetrizer V (d + 1)).hom.hom.hom (pureTensorFDRep V (d + 1) w) =
        -((antisymmetrizer V (d + 1)).hom.hom.hom (pureTensorFDRep V (d + 1) w)) := by
      simpa using hcomp
    have h2 :
        (2 : ℚ) • ((antisymmetrizer V (d + 1)).hom.hom.hom (pureTensorFDRep V (d + 1) w)) =
        0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
    simpa [smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) h2
  have hpure : ∀ v : Fin (d + 1) → V,
      (antisymmetrizer V (d + 1)).hom.hom.hom (pureTensorFDRep V (d + 1) v) = 0 := fun v ↦ by
    have hdep : ¬ LinearIndependent ℚ v := fun hli ↦ by
      have hcard := hli.fintype_card_le_finrank; rw [Fintype.card_fin] at hcard; omega
    rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
    have hvi₀ : v i₀ = ∑ i ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c i) • v i := by
      rw [← Finset.add_sum_erase _ (fun i ↦ c i • v i) (Finset.mem_univ i₀)] at hsum
      have h2 := congrArg ((c i₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsum)
      rw [smul_smul, inv_mul_cancel₀ hi₀, one_smul, smul_neg, ← neg_smul,
        Finset.smul_sum] at h2
      simpa [smul_smul] using h2
    have hupd : pureTensorFDRep V (d + 1) v = ∑ i ∈ Finset.univ.erase i₀,
        (-(c i₀)⁻¹ * c i) • pureTensorFDRep V (d + 1) (Function.update v i₀ (v i)) := by
      conv_lhs => rw [← Function.update_eq_self i₀ v, hvi₀]
      rw [pureTensorFDRep_update_sum]
      exact Finset.sum_congr rfl fun i _ ↦ pureTensorFDRep_update_smul V v i₀ _ (v i)
    rw [hupd, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul, hrep (Function.update v i₀ (v i)) (Finset.ne_of_mem_erase hi).symm
      (by simp [Finset.ne_of_mem_erase hi]), smul_zero]
  refine LinearMap.ext fun x ↦ ?_
  have hx : x ∈ Submodule.span ℚ (Set.range (pureTensorFDRep V (d + 1))) := by
    rw [span_pureTensorFDRep_eq_top]; trivial
  refine Submodule.span_induction (p := fun x _ ↦
    (antisymmetrizer V (d + 1)).hom.hom.hom x = 0) ?_ (map_zero _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
  rintro _ ⟨v, rfl⟩; exact hpure v

/-- Kimura's conjecture holds unconditionally on `FDRep.{0, 0} ℚ G`. -/
theorem kimuraConjectureFor_id_fdRep :
    let _ : HasBinaryBiproducts (FDRep.{0, 0} ℚ G) := Abelian.hasBinaryBiproducts
    KimuraConjectureFor (id : FDRep.{0, 0} ℚ G → FDRep.{0, 0} ℚ G) := by
  let _ : HasBinaryBiproducts (FDRep.{0, 0} ℚ G) := Abelian.hasBinaryBiproducts
  exact fun V ↦ (isEvenlyFiniteDim_fdRep V).isKimuraFiniteDim

end FDRepEven

section JordanSeparation

private abbrev RepMultInt : Type 1 := FDRep.{0, 0} ℚ (Multiplicative ℤ)

private def unipotentJordanAction (g : Multiplicative ℤ) :
    (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![v 0 + ((Multiplicative.toAdd g : ℤ) : ℚ) * v 1, v 1]
  map_add' u v := by
    ext i; fin_cases i
    · simp [mul_add]; ring
    · simp
  map_smul' c v := by
    ext i; fin_cases i
    · simp; ring
    · simp

private def unipotentJordanLinearRep :
    Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun := unipotentJordanAction
  map_one' := LinearMap.ext fun v ↦ by ext i; fin_cases i <;> simp [unipotentJordanAction]
  map_mul' g h := LinearMap.ext fun v ↦ by
    ext i; fin_cases i
    · simp [unipotentJordanAction, toAdd_mul]; ring
    · simp [unipotentJordanAction]

/-- The 2-dimensional unipotent Jordan representation of `Multiplicative ℤ` over `ℚ`, with
generator `1 ∈ ℤ` acting by `[[1, 1], [0, 1]]`. -/
noncomputable def unipotentJordanRep : FDRep.{0, 0} ℚ (Multiplicative ℤ) :=
  FDRep.of unipotentJordanLinearRep

/-- The `Multiplicative ℤ`-equivariant inclusion `𝟙_ _ ⟶ unipotentJordanRep` sending
`q ↦ (q, 0)`. -/
noncomputable def unipotentJordanIncl :
    𝟙_ (FDRep.{0, 0} ℚ (Multiplicative ℤ)) ⟶ unipotentJordanRep where
  hom := FGModuleCat.ofHom
    { toFun := fun q ↦ ![q, 0]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  comm g := FGModuleCat.hom_ext <| LinearMap.ext fun (q : ℚ) ↦ funext fun i ↦ by
    change (![q, 0] : Fin 2 → ℚ) i = unipotentJordanAction g ![q, 0] i
    fin_cases i <;> simp [unipotentJordanAction]

/-- `unipotentJordanIncl` lies in `negligibleIdeal (FDRep.{0, 0} ℚ (Multiplicative ℤ))`. -/
theorem unipotentJordanIncl_mem_negligibleIdeal :
    unipotentJordanIncl ∈
      (negligibleIdeal (FDRep.{0, 0} ℚ (Multiplicative ℤ))).hom
        (𝟙_ (FDRep.{0, 0} ℚ (Multiplicative ℤ))) unipotentJordanRep :=
  mem_negligibleIdeal_iff.mpr fun g ↦ by
    let glin : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := g.hom.hom.hom
    have hcomm := LinearMap.congr_fun
      (FDRep.hom_hom_hom_comm g (Multiplicative.ofAdd (1 : ℤ))) ![0, 1]
    have h11 : glin ![1, 1] = glin ![0, 1] := by
      change glin (unipotentJordanAction (Multiplicative.ofAdd (1 : ℤ)) ![0, 1]) = glin ![0, 1]
        at hcomm
      have hv : unipotentJordanAction (Multiplicative.ofAdd (1 : ℤ)) ![0, 1] = ![1, 1] := by
        ext i; fin_cases i <;> simp [unipotentJordanAction]
      rwa [hv] at hcomm
    have h10 : glin ![1, 0] = 0 := by
      have hdiff : (![1, 0] : Fin 2 → ℚ) = ![1, 1] - ![0, 1] := by ext i; fin_cases i <;> simp
      rw [hdiff, map_sub, h11, sub_self]
    have hcomp0 : unipotentJordanIncl ≫ g = 0 := Action.Hom.ext <| FGModuleCat.hom_ext <|
      LinearMap.ext fun (q : ℚ) ↦ by
        have hq : (![q, 0] : Fin 2 → ℚ) = q • ![1, 0] := by ext i; fin_cases i <;> simp
        change glin ![q, 0] = 0
        rw [hq, map_smul, h10, smul_zero]
    rw [hcomp0, trace_zero]

private noncomputable def evalTensorFDRep {V : FDRep.{0, 0} ℚ (Multiplicative ℤ)} :
    ∀ (n : ℕ), (Fin n → (V →ₗ[ℚ] ℚ)) →
      ((tensorPow V n : FDRep.{0, 0} ℚ (Multiplicative ℤ)) →ₗ[ℚ] ℚ)
  | 0, _ => LinearMap.id
  | n + 1, φ => TensorProduct.lift ((φ 0).smulRight (evalTensorFDRep n (fun i ↦ φ i.succ)))

private lemma evalTensorFDRep_tensorPowMap {U V : FDRep.{0, 0} ℚ (Multiplicative ℤ)}
    (f : U ⟶ V) (u : U) (φ : V →ₗ[ℚ] ℚ) :
    ∀ n : ℕ, evalTensorFDRep n (fun _ ↦ φ)
      ((tensorPowMap f n).hom.hom.hom (pureTensorFDRep U n (fun _ ↦ u))) =
        (φ (f.hom.hom.hom u)) ^ n
  | 0 => by simp [evalTensorFDRep, pureTensorFDRep]
  | n + 1 => by
    rw [tensorPowMap_succ, pureTensorFDRep, evalTensorFDRep]
    change TensorProduct.lift (φ.smulRight (evalTensorFDRep n (fun _ ↦ φ)))
      (f.hom.hom.hom u ⊗ₜ[ℚ]
        (tensorPowMap f n).hom.hom.hom (pureTensorFDRep U n (fun _ ↦ u))) = _
    rw [TensorProduct.lift.tmul, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      evalTensorFDRep_tensorPowMap f u φ n, pow_succ']

/-- `unipotentJordanIncl` is NOT smash-nilpotent: all its tensor powers are nonzero. -/
theorem not_isSmashNilpotent_unipotentJordanIncl : ¬ IsSmashNilpotent unipotentJordanIncl := by
  intro h
  obtain ⟨m, _, hm⟩ := isSmashNilpotent_iff.mp h
  let φ : (unipotentJordanRep : Type) →ₗ[ℚ] ℚ := LinearMap.proj (R := ℚ) (0 : Fin 2)
  have h1 := evalTensorFDRep_tensorPowMap unipotentJordanIncl (1 : ℚ) φ m
  rw [hm] at h1
  have hzero : (0 : tensorPow (𝟙_ RepMultInt) m ⟶ tensorPow unipotentJordanRep m).hom.hom.hom =
      0 := rfl
  rw [hzero, LinearMap.zero_apply, map_zero] at h1
  have hval : φ (unipotentJordanIncl.hom.hom.hom (1 : ℚ)) = 1 := rfl
  rw [hval, one_pow] at h1
  exact one_ne_zero h1.symm

/-- Voevodsky's conjecture fails on `FDRep.{0, 0} ℚ (Multiplicative ℤ)`. -/
theorem not_voevodskyConjectureFor_id_fdRep_multInt :
    ¬ VoevodskyConjectureFor (id : FDRep.{0, 0} ℚ (Multiplicative ℤ) → _) := fun hVoe ↦
  not_isSmashNilpotent_unipotentJordanIncl <| mem_smashNilpotentIdeal_iff.mp <|
    hVoe (𝟙_ RepMultInt) unipotentJordanRep unipotentJordanIncl_mem_negligibleIdeal

/-- Strict inclusion `smashNilpotentIdeal < negligibleIdeal` on
`FDRep.{0, 0} ℚ (Multiplicative ℤ)`. -/
theorem smashNilpotentIdeal_lt_negligibleIdeal_fdRep_multInt :
    smashNilpotentIdeal (FDRep.{0, 0} ℚ (Multiplicative ℤ)) <
      negligibleIdeal (FDRep.{0, 0} ℚ (Multiplicative ℤ)) := by
  let evalUnit : End (𝟙_ RepMultInt) →+* ℚ :=
    { toFun := fun f ↦ (f.asHom.hom.hom.hom : ℚ →ₗ[ℚ] ℚ) (1 : ℚ)
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun f g ↦ by
        let flin : ℚ →ₗ[ℚ] ℚ := f.asHom.hom.hom.hom
        let glin : ℚ →ₗ[ℚ] ℚ := g.asHom.hom.hom.hom
        change flin (glin 1) = flin 1 * glin 1
        have hy : glin 1 = glin 1 • (1 : ℚ) := (mul_one (glin 1)).symm
        conv_lhs => rw [hy]
        rw [map_smul, smul_eq_mul, mul_comm] }
  have heval_inj : Function.Injective evalUnit := fun f g hfg ↦
    End.ext <| Action.Hom.ext <| FGModuleCat.hom_ext <| LinearMap.ext fun (q : ℚ) ↦ by
      let flin : ℚ →ₗ[ℚ] ℚ := f.asHom.hom.hom.hom
      let glin : ℚ →ₗ[ℚ] ℚ := g.asHom.hom.hom.hom
      have hq : q = q • (1 : ℚ) := (mul_one q).symm
      change flin q = glin q
      rw [hq, map_smul, map_smul]; exact congrArg (q • ·) hfg
  have _ : IsReduced (End (𝟙_ RepMultInt)) :=
    ⟨fun x ⟨n, hn⟩ ↦ heval_inj <| by
      rw [map_zero]
      exact IsReduced.eq_zero (evalUnit x) ⟨n, by rw [← map_pow, hn, map_zero]⟩⟩
  refine lt_of_le_of_ne smashNilpotentIdeal_le_negligibleIdeal fun heq ↦ ?_
  have hmem := unipotentJordanIncl_mem_negligibleIdeal
  rw [← heq, mem_smashNilpotentIdeal_iff] at hmem
  exact not_isSmashNilpotent_unipotentJordanIncl hmem

/-- **André's strictness separation**: Kimura's conjecture does NOT imply Voevodsky's conjecture
on general `ℚ`-linear symmetric rigid abelian categories (witnessed on
`FDRep.{0, 0} ℚ (Multiplicative ℤ)`). -/
theorem not_kimuraConjectureFor_imp_voevodskyConjectureFor :
    ¬ ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℚ C] [MonoidalCategory C]
        [MonoidalPreadditive C] [MonoidalLinear ℚ C] [SymmetricCategory C] [RigidCategory C]
        [HasBinaryBiproducts C],
      KimuraConjectureFor (id : C → C) → VoevodskyConjectureFor (id : C → C) := fun h ↦ by
  let _ : HasBinaryBiproducts RepMultInt := Abelian.hasBinaryBiproducts
  exact not_voevodskyConjectureFor_id_fdRep_multInt (h RepMultInt kimuraConjectureFor_id_fdRep)

end JordanSeparation
end AndreStrictness
end TauCeti
