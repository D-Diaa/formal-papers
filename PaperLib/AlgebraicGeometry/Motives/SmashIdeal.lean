module

public import PaperLib.AlgebraicGeometry.Motives.KimuraClosure
public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.BlowupMotive
public import PaperLib.AlgebraicGeometry.Motives.ProjectiveChowMotive.PoincareDuality

/-!
# Even Line Objects, Voevodsky's Smash-Nilpotent Ideal, and Kimura Retract/Tate/Blowup Closure

This module builds on `PaperLib.AlgebraicGeometry.Motives.KimuraClosure` to develop:

1. **Even line objects and Tate twists**: `TauCeti.IsEvenLineObject`, its equivalence with
   `antisymmetrizer L 2 = 0`, closure under isomorphisms, tensor products, tensor inverses, and
   `PaperLib.AlgebraicGeometry.TateLineBundle`.
2. **Voevodsky's smash-nilpotent tensor ideal and Kimura Proposition 6.1**:
   `TauCeti.IsSmashNilpotent`, `TauCeti.IsSmashEquivalent`, `TauCeti.smashEquivSetoid`,
   `TauCeti.smashNilpotentIdeal`, `TauCeti.smashNilpotentSubmodule`,
   `TauCeti.negligibleHomSubmodule`, multiplicativity of categorical trace on tensor powers
   containment in `TauCeti.negligibleIdeal` (`TauCeti.smashNilpotentIdeal_le_negligibleIdeal`),
   unconditional nilpotence of smash-nilpotent endomorphisms
   (`TauCeti.IsSmashNilpotent.isNilpotent_end`), and Kimura Proposition 6.1 for even-odd and
   line-odd morphisms.
3. **Retracts, Tate twists, blowups, and abelian-type motives**:
   `TauCeti.IsKimuraFiniteDim.of_retract` (Kimura Proposition 6.9), `.biprod_iff`,
   `.biproduct_iff`, `.tateTwist_iff`, `.blowup_iff`, and the inductive thick tensor subcategory
   `TauCeti.IsAbelianTypeMotive` with `TauCeti.IsAbelianTypeMotive.isKimuraFiniteDim`.
4. **Active `[Nontrivial]` witnesses** on `FGModuleCat.{0} ℚ`.

## Main declarations

- `TauCeti.IsEvenLineObject`, `TauCeti.isEvenLineObject_iff_antisymmetrizer_two_eq_zero`,
  `TauCeti.IsEvenLineObject.tateLine`
- `TauCeti.IsSmashNilpotent`, `TauCeti.IsSmashEquivalent`, `TauCeti.smashEquivSetoid`,
  `TauCeti.smashNilpotentIdeal`, `TauCeti.smashNilpotentSubmodule`,
  `TauCeti.negligibleHomSubmodule`, `TauCeti.trace_tensorPowMap`,
  `TauCeti.IsSmashNilpotent.isNilpotent_end`, `TauCeti.smashNilpotentIdeal_le_negligibleIdeal`
- `TauCeti.IsEvenlyFiniteDim.isSmashNilpotent_of_isOddlyFiniteDim`,
  `TauCeti.IsOddlyFiniteDim.isSmashNilpotent_of_isEvenlyFiniteDim`,
  `TauCeti.IsOddlyFiniteDim.isSmashNilpotent_of_isEvenLineObject`
- `TauCeti.IsEvenlyFiniteDim.biprod`, `TauCeti.IsOddlyFiniteDim.biprod`,
  `TauCeti.IsKimuraFiniteDim.biprod`, `TauCeti.IsKimuraFiniteDim.tensor`,
  `TauCeti.IsKimuraFiniteDim.tensorPow`, `TauCeti.IsEvenlyFiniteDim.biproduct`,
  `TauCeti.IsOddlyFiniteDim.biproduct`, `TauCeti.IsKimuraFiniteDim.biproduct`
- `TauCeti.IsKimuraFiniteDim.of_retract`, `TauCeti.IsKimuraFiniteDim.biprod_iff`,
  `TauCeti.IsKimuraFiniteDim.biproduct_iff`, `TauCeti.IsKimuraFiniteDim.tateTwist_iff`,
  `TauCeti.IsKimuraFiniteDim.blowup_iff`, `TauCeti.IsAbelianTypeMotive`,
  `TauCeti.IsAbelianTypeMotive.isKimuraFiniteDim`
- `TauCeti.smashNilpotence_fgModuleCatRat_witness`
-/

public section

open scoped BigOperators ZeroObject PaperLib.CategoryTheory.MonoidalIdeal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory
  BraidedCategory ExactPairing TauCeti.BraidGroup PaperLib.CategoryTheory

namespace TauCeti

universe v u

/-! ### 1. Even Line Objects and Tate Twists -/

section EvenLineObjects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- An object `L` of a symmetric monoidal category is an *even line object* if its self-braiding
`(β_ L L).hom` equals `𝟙 (L ⊗ L)`. -/
def IsEvenLineObject (L : C) : Prop := (β_ L L).hom = 𝟙 (L ⊗ L)

/-- Definitional characterization of `IsEvenLineObject`. -/
theorem isEvenLineObject_def (L : C) :
    IsEvenLineObject L ↔ (β_ L L).hom = 𝟙 (L ⊗ L) := Iff.rfl

/-- Implicit-argument equivalence characterizing `IsEvenLineObject`. -/
@[grind =] theorem isEvenLineObject_iff {L : C} :
    IsEvenLineObject L ↔ (β_ L L).hom = 𝟙 (L ⊗ L) := Iff.rfl

/-- The monoidal unit `𝟙_ C` is an even line object. -/
@[simp] theorem isEvenLineObject_tensorUnit : IsEvenLineObject (𝟙_ C) := by
  rw [isEvenLineObject_iff, braiding_tensorUnit_left, ← unitors_inv_equal, Iso.hom_inv_id]

/-- Being an even line object transfers along isomorphisms. -/
theorem IsEvenLineObject.of_iso {L L' : C} (hL : IsEvenLineObject L) (e : L ≅ L') :
    IsEvenLineObject L' := by
  rw [isEvenLineObject_iff] at hL ⊢
  rw [← cancel_epi (e.hom ⊗ₘ e.hom), braiding_naturality, hL,
    Category.id_comp, Category.comp_id]

/-- Isomorphic objects have equivalent `IsEvenLineObject` predicates. -/
theorem isEvenLineObject_congr {L L' : C} (e : L ≅ L') :
    IsEvenLineObject L ↔ IsEvenLineObject L' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Tensor products of even line objects are even line objects. -/
theorem IsEvenLineObject.tensor {L₁ L₂ : C} (h₁ : IsEvenLineObject L₁)
    (h₂ : IsEvenLineObject L₂) : IsEvenLineObject (L₁ ⊗ L₂) := by
  rw [isEvenLineObject_iff] at h₁ h₂ ⊢
  have h := SymmetricCategory.tensorμ_braid_swap L₁ L₂
  rw [h₁, h₂, id_tensorHom_id, Category.id_comp] at h
  have : IsIso (tensorμ L₁ L₁ L₂ L₂) :=
    ⟨tensorδ L₁ L₁ L₂ L₂, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  exact (cancel_epi (tensorμ L₁ L₁ L₂ L₂)).mp (h.trans (Category.comp_id _).symm)

/-- A tensor inverse of an even line object is an even line object. -/
theorem IsEvenLineObject.of_tensorInverse {L L' : C} (hL : IsEvenLineObject L)
    (e : L ⊗ L' ≅ 𝟙_ C) : IsEvenLineObject L' := by
  have hLL' : IsEvenLineObject (L ⊗ L') := isEvenLineObject_tensorUnit.of_iso e.symm
  have hswap := SymmetricCategory.tensorμ_braid_swap L L'
  rw [isEvenLineObject_iff.mp hL, isEvenLineObject_iff.mp hLL', Category.comp_id,
    id_tensorHom] at hswap
  have : IsIso (tensorμ L L L' L') :=
    ⟨tensorδ L L L' L', tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  have hwh : (L ⊗ L) ◁ (β_ L' L').hom = (L ⊗ L) ◁ 𝟙 (L' ⊗ L') := by
    rw [MonoidalCategory.whiskerLeft_id]
    exact (cancel_mono (tensorμ L L L' L')).mp (hswap.symm.trans (Category.id_comp _).symm)
  let e2 : (L' ⊗ L') ⊗ (L ⊗ L) ≅ 𝟙_ C :=
    ⟨tensorμ L' L' L L, tensorδ L' L' L L, tensorμ_tensorδ _ _ _ _,
      tensorδ_tensorμ _ _ _ _⟩ ≪≫
      ((β_ L' L ≪≫ e) ⊗ᵢ (β_ L' L ≪≫ e)) ≪≫ λ_ (𝟙_ C)
  let cancelIso : (L' ⊗ L') ⊗ ((L ⊗ L) ⊗ (L' ⊗ L')) ≅ L' ⊗ L' :=
    (α_ (L' ⊗ L') (L ⊗ L) (L' ⊗ L')).symm ≪≫
      whiskerRightIso e2 (L' ⊗ L') ≪≫ λ_ (L' ⊗ L')
  have hnat : ∀ f : L' ⊗ L' ⟶ L' ⊗ L',
      cancelIso.inv ≫ (L' ⊗ L') ◁ ((L ⊗ L) ◁ f) ≫ cancelIso.hom = f := fun f ↦ by
    dsimp only [cancelIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
    rw [Category.assoc, Category.assoc, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
      whiskerRightIso_inv, whiskerRightIso_hom, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [isEvenLineObject_iff, ← hnat (β_ L' L').hom, ← hnat (𝟙 (L' ⊗ L')), hwh]

/-- Every permutation acts as the identity on tensor powers of an even line object. -/
theorem IsEvenLineObject.tensorPowPerm_eq_id {L : C} (hL : IsEvenLineObject L) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : tensorPowPerm L n σ = 𝟙 (tensorPow L n) := by
  have hswap : ∀ (k : ℕ) (i : Fin (k - 1)),
      adjBraidingSwapHom L k i = 𝟙 (tensorPow L k) := by
    intro k; induction k with
    | zero => exact fun i ↦ i.elim0
    | succ k ih =>
      cases k with
      | zero => exact fun i ↦ i.elim0
      | succ m =>
        refine Fin.cases ?_ (fun j ↦ ?_)
        · rw [adjBraidingSwapHom_zero, isEvenLineObject_iff.mp hL, id_whiskerRight,
            Category.id_comp, Iso.inv_hom_id]
        · rw [adjBraidingSwapHom_succ, ih j, MonoidalCategory.whiskerLeft_id]
  exact (permCoxeterSystem n).simple_induction
    (p := fun σ ↦ tensorPowPerm L n σ = 𝟙 (tensorPow L n)) σ
    (fun i ↦ by rw [permCoxeterSystem_simple, tensorPowPerm_transposition, hswap])
    (by simp) (fun _ _ h₁ h₂ ↦ by rw [tensorPowPerm_mul, h₁, h₂, Category.comp_id])

/-- Every line `T.line m` (`m : ℤ`) of a `TateLineBundle` is an even line object once
`T.line 1` is. -/
theorem IsEvenLineObject.tateLine {T : PaperLib.AlgebraicGeometry.TateLineBundle C}
    (h1 : IsEvenLineObject (T.line 1)) (m : ℤ) : IsEvenLineObject (T.line m) := by
  have hnat : ∀ n : ℕ, IsEvenLineObject (T.line (n : ℤ)) := fun n ↦ by
    induction n with
    | zero => exact isEvenLineObject_tensorUnit.of_iso T.unitIso.symm
    | succ n ih => rw [Nat.cast_succ]; exact (ih.tensor h1).of_iso (T.addIso (n : ℤ) 1).symm
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hneg : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := rfl
    exact (hnat (n + 1)).of_tensorInverse (hneg ▸ T.lineTensorNegIso ((n + 1 : ℕ) : ℤ))

section RatLinear
variable [Preadditive C] [Linear ℚ C]

/-- On an even line object `L`, `symmetrizer L n = 𝟙 (tensorPow L n)` in every degree `n`. -/
theorem IsEvenLineObject.symmetrizer_eq_id {L : C} (hL : IsEvenLineObject L) (n : ℕ) :
    symmetrizer L n = 𝟙 (tensorPow L n) := by
  rw [symmetrizer_def]
  simp only [hL.tensorPowPerm_eq_id, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℚ).mpr n.factorial_ne_zero), one_smul]

/-- On an even line object `L`, `antisymmetrizer L n = 0` for all `2 ≤ n`. -/
theorem IsEvenLineObject.antisymmetrizer_eq_zero {L : C} (hL : IsEvenLineObject L) {n : ℕ}
    (hn : 2 ≤ n) : antisymmetrizer L n = 0 := by
  have h := symmetrizer_comp_antisymmetrizer L hn
  rwa [hL.symmetrizer_eq_id n, Category.id_comp] at h

/-- Every even line object is evenly finite-dimensional (of Kimura dimension `≤ 1`). -/
theorem IsEvenLineObject.isEvenlyFiniteDim {L : C} (hL : IsEvenLineObject L) :
    IsEvenlyFiniteDim L := isEvenlyFiniteDim_iff.mpr ⟨1, hL.antisymmetrizer_eq_zero le_rfl⟩

/-- In a `ℚ`-linear symmetric monoidal category, `IsEvenLineObject L` holds if and only if
`antisymmetrizer L 2 = 0`. -/
theorem isEvenLineObject_iff_antisymmetrizer_two_eq_zero (L : C) :
    IsEvenLineObject L ↔ antisymmetrizer L 2 = 0 := by
  refine ⟨fun hL ↦ hL.antisymmetrizer_eq_zero le_rfl, fun h0 ↦ ?_⟩
  let s : Equiv.Perm (Fin 2) := transposition (n := 2) (0 : Fin 1)
  have hs_eq : s = Equiv.swap (0 : Fin 2) 1 := by
    change transposition (n := 2) (0 : Fin 1) = Equiv.swap 0 1
    rw [transposition_eq_swap_castSucc_succ]; rfl
  have hs_ne : s ≠ 1 := by rw [hs_eq]; decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s} := by rw [hs_eq]; decide
  have hsign_s : Equiv.Perm.sign s = -1 := by rw [hs_eq]; exact Equiv.Perm.sign_swap (by decide)
  rw [antisymmetrizer_def, huniv, Finset.sum_pair hs_ne.symm, Equiv.Perm.sign_one,
    tensorPowPerm_one, hsign_s, tensorPowPerm_transposition] at h0
  simp only [Units.val_one, one_smul, Units.val_neg, neg_smul, ← sub_eq_add_neg] at h0
  have hadj : adjBraidingSwapHom L 2 0 = 𝟙 (tensorPow L 2) :=
    (sub_eq_zero.mp (by simpa [Nat.factorial] using congrArg ((2 : ℚ) • ·) h0)).symm
  rw [adjBraidingSwapHom_zero] at hadj
  have hwh : (β_ L L).hom ▷ 𝟙_ C = 𝟙 ((L ⊗ L) ⊗ 𝟙_ C) := by
    simpa [Category.assoc] using
      congrArg (fun u ↦ (α_ L L (𝟙_ C)).hom ≫ u ≫ (α_ L L (𝟙_ C)).inv) hadj
  exact isEvenLineObject_iff.mpr <| by
    simpa [rightUnitor_inv_naturality_assoc] using
      congrArg (fun u ↦ (ρ_ (L ⊗ L)).inv ≫ u ≫ (ρ_ (L ⊗ L)).hom) hwh

end RatLinear
end EvenLineObjects

/-! ### 2. Voevodsky's Smash-Nilpotence and Kimura Proposition 6.1 -/

section SmashNilpotenceBasic

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A morphism `f : X ⟶ Y` in a preadditive monoidal category is *smash-nilpotent* (in the sense
of Voevodsky) if `tensorPowMap f m = 0` for some `m > 0`. -/
def IsSmashNilpotent {X Y : C} (f : X ⟶ Y) : Prop := ∃ m : ℕ, 0 < m ∧ tensorPowMap f m = 0

/-- Definitional characterization of `IsSmashNilpotent`. -/
theorem isSmashNilpotent_def {X Y : C} (f : X ⟶ Y) :
    IsSmashNilpotent f ↔ ∃ m : ℕ, 0 < m ∧ tensorPowMap f m = 0 := Iff.rfl

/-- Implicit-argument characterization of `IsSmashNilpotent`. -/
@[grind =] theorem isSmashNilpotent_iff {X Y : C} {f : X ⟶ Y} :
    IsSmashNilpotent f ↔ ∃ m : ℕ, 0 < m ∧ tensorPowMap f m = 0 := Iff.rfl

/-- Two morphisms `f g : X ⟶ Y` are *smash-equivalent* if `f - g` is smash-nilpotent. -/
def IsSmashEquivalent {X Y : C} (f g : X ⟶ Y) : Prop := IsSmashNilpotent (f - g)

/-- Definitional characterization of `IsSmashEquivalent`. -/
theorem isSmashEquivalent_def {X Y : C} (f g : X ⟶ Y) :
    IsSmashEquivalent f g ↔ IsSmashNilpotent (f - g) := Iff.rfl

/-- Implicit-argument characterization of `IsSmashEquivalent`. -/
@[grind =] theorem isSmashEquivalent_iff {X Y : C} {f g : X ⟶ Y} :
    IsSmashEquivalent f g ↔ IsSmashNilpotent (f - g) := Iff.rfl

/-- Smash-nilpotence is preserved under left composition. -/
theorem IsSmashNilpotent.comp_left {W X Y : C} (h : W ⟶ X) {f : X ⟶ Y}
    (hf : IsSmashNilpotent f) : IsSmashNilpotent (h ≫ f) :=
  let ⟨m, hm, h0⟩ := hf; ⟨m, hm, by rw [tensorPowMap_comp, h0, comp_zero]⟩

/-- Smash-nilpotence is preserved under right composition. -/
theorem IsSmashNilpotent.comp_right {X Y Z : C} {f : X ⟶ Y} (k : Y ⟶ Z)
    (hf : IsSmashNilpotent f) : IsSmashNilpotent (f ≫ k) :=
  let ⟨m, hm, h0⟩ := hf; ⟨m, hm, by rw [tensorPowMap_comp, h0, zero_comp]⟩

end SmashNilpotenceBasic

section TraceTensorPow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [RigidCategory C]

/-- Categorical trace is multiplicative on tensor powers:
`trace (tensorPowMap u m) = (End.of (trace u) ^ m).asHom`. -/
theorem trace_tensorPowMap {X : C} (u : X ⟶ X) :
    ∀ m : ℕ, trace (tensorPowMap u m) = (End.of (trace u) ^ m).asHom
  | 0 => by rw [tensorPowMap_zero, trace_unit, pow_zero]; rfl
  | m + 1 => by
    rw [tensorPowMap_succ, trace_tensorHom, trace_tensorPowMap u m, pow_succ, End.mul_asHom]

end TraceTensorPow

section SmashNilpotence

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Zero morphisms are smash-nilpotent (already at exponent `1`). -/
@[simp] theorem isSmashNilpotent_zero {X Y : C} : IsSmashNilpotent (0 : X ⟶ Y) :=
  ⟨1, Nat.one_pos, by rw [tensorPowMap_succ, MonoidalPreadditive.zero_tensor]⟩

/-- Tensor powers of a scalar multiple pull out the power of the scalar. -/
theorem tensorPowMap_smul {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    {X Y : C} (r : R) (f : X ⟶ Y) :
    ∀ m : ℕ, tensorPowMap (r • f) m = (r ^ m) • tensorPowMap f m
  | 0 => by simp
  | m + 1 => by
    rw [tensorPowMap_succ, tensorPowMap_succ, tensorPowMap_smul r f m, tensorHom_def, tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, pow_succ']

/-- Tensor powers of `-f` pull out `(-1) ^ m`. -/
theorem tensorPowMap_neg {X Y : C} (f : X ⟶ Y) :
    ∀ m : ℕ, tensorPowMap (-f) m = ((-1 : ℤ) ^ m) • tensorPowMap f m
  | 0 => by simp
  | m + 1 => by
    have hneg_left : ∀ {A B D E : C} (a : A ⟶ B) (b : D ⟶ E), (-a) ⊗ₘ b = -(a ⊗ₘ b) :=
      fun a b ↦ eq_neg_of_add_eq_zero_left (by
        rw [← MonoidalPreadditive.add_tensor, neg_add_cancel, MonoidalPreadditive.zero_tensor])
    have hneg_right : ∀ {A B D E : C} (a : A ⟶ B) (b : D ⟶ E),
        a ⊗ₘ (-b) = -(a ⊗ₘ b) :=
      fun a b ↦ eq_neg_of_add_eq_zero_left (by
        rw [← MonoidalPreadditive.tensor_add, neg_add_cancel, MonoidalPreadditive.tensor_zero])
    have hzsmul_right : ∀ {A B D E : C} (z : ℤ) (a : A ⟶ B) (b : D ⟶ E),
        a ⊗ₘ (z • b) = z • (a ⊗ₘ b) := fun z a b ↦ by
      induction z using Int.induction_on with
      | zero => simp [MonoidalPreadditive.tensor_zero]
      | succ k ih => rw [add_zsmul, one_zsmul, MonoidalPreadditive.tensor_add, ih, add_zsmul,
          one_zsmul]
      | pred k ih =>
        rw [sub_eq_add_neg, add_zsmul, MonoidalPreadditive.tensor_add, ih, neg_one_zsmul,
          hneg_right, add_zsmul, neg_one_zsmul]
    rw [tensorPowMap_succ, tensorPowMap_succ, tensorPowMap_neg f m, hneg_left, hzsmul_right,
      pow_succ', neg_one_mul, neg_zsmul]

/-- Negatives of smash-nilpotent morphisms are smash-nilpotent. -/
theorem IsSmashNilpotent.neg {X Y : C} {f : X ⟶ Y} (hf : IsSmashNilpotent f) :
    IsSmashNilpotent (-f) :=
  let ⟨m, hm, h0⟩ := hf; ⟨m, hm, by rw [tensorPowMap_neg, h0, smul_zero]⟩

/-- Scalar multiples of smash-nilpotent morphisms are smash-nilpotent. -/
theorem IsSmashNilpotent.smul {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    {X Y : C} (r : R) {f : X ⟶ Y} (hf : IsSmashNilpotent f) : IsSmashNilpotent (r • f) :=
  let ⟨m, hm, h0⟩ := hf; ⟨m, hm, by rw [tensorPowMap_smul, h0, smul_zero]⟩

section SymmetricSmash

variable [SymmetricCategory C]

/-- Left tensor products with smash-nilpotent morphisms are smash-nilpotent. -/
theorem IsSmashNilpotent.tensorHom_left {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁}
    (g : X₂ ⟶ Y₂) (hf : IsSmashNilpotent f) : IsSmashNilpotent (f ⊗ₘ g) := by
  obtain ⟨m, hm, h0⟩ := hf
  refine ⟨m, hm, ?_⟩
  have h := tensorPowMap_tensorHom_comp_tensorPowTensorIso_hom f g m
  rw [h0, MonoidalPreadditive.zero_tensor, comp_zero] at h
  simpa [Category.assoc] using congrArg (· ≫ (tensorPowTensorIso Y₁ Y₂ m).inv) h

/-- Right tensor products with smash-nilpotent morphisms are smash-nilpotent. -/
theorem IsSmashNilpotent.tensorHom_right {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁)
    {g : X₂ ⟶ Y₂} (hg : IsSmashNilpotent g) : IsSmashNilpotent (f ⊗ₘ g) := by
  obtain ⟨m, hm, h0⟩ := hg
  refine ⟨m, hm, ?_⟩
  have h := tensorPowMap_tensorHom_comp_tensorPowTensorIso_hom f g m
  rw [h0, MonoidalPreadditive.tensor_zero, comp_zero] at h
  simpa [Category.assoc] using congrArg (· ≫ (tensorPowTensorIso Y₁ Y₂ m).inv) h

/-- Left whiskering preserves smash-nilpotence. -/
theorem IsSmashNilpotent.whiskerLeft (W : C) {X Y : C} {f : X ⟶ Y} (hf : IsSmashNilpotent f) :
    IsSmashNilpotent (W ◁ f) := by rw [← id_tensorHom]; exact hf.tensorHom_right (𝟙 W)

/-- Right whiskering preserves smash-nilpotence. -/
theorem IsSmashNilpotent.whiskerRight {X Y : C} {f : X ⟶ Y} (W : C) (hf : IsSmashNilpotent f) :
    IsSmashNilpotent (f ▷ W) := by rw [← tensorHom_id]; exact hf.tensorHom_left (𝟙 W)

/-- Sums of smash-nilpotent morphisms are smash-nilpotent: if `f^{⊗ m} = 0` and `g^{⊗ n} = 0`,
then `(f + g)^{⊗ (m + n - 1)} = 0`. -/
theorem IsSmashNilpotent.add {X Y : C} {f g : X ⟶ Y} (hf : IsSmashNilpotent f)
    (hg : IsSmashNilpotent g) : IsSmashNilpotent (f + g) := by
  classical
  obtain ⟨m, hm, hf0⟩ := hf; obtain ⟨n, hn, hg0⟩ := hg
  refine ⟨m + n - 1, by omega, ?_⟩
  rw [tensorPowMap_add_eq_sum_tensorPowMapTuple]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have hsum : (Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = true)).card +
      (Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = false)).card = m + n - 1 := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2),
      show Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = true) ∪
          Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = false) = Finset.univ from
        by ext i; cases w i <;> simp, Finset.card_univ, Fintype.card_fin]
  by_cases h1 : m ≤ (Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = true)).card
  · exact tensorPowMapTuple_eq_zero_of_card_eq
      (Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = true)) h1
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]) hf0
  · exact tensorPowMapTuple_eq_zero_of_card_eq
      (Finset.univ.filter (fun i : Fin (m + n - 1) ↦ w i = false)) (by omega)
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]) hg0

/-- Smash-equivalence forms a `Setoid` on `X ⟶ Y`. -/
def smashEquivSetoid (X Y : C) : Setoid (X ⟶ Y) where
  r := IsSmashEquivalent
  iseqv :=
    { refl := fun f ↦ by rw [isSmashEquivalent_iff, sub_self]; exact isSmashNilpotent_zero
      symm := fun {f g} h ↦ by rw [isSmashEquivalent_iff, ← neg_sub]; exact h.neg
      trans := fun {f g h} h1 h2 ↦ by
        rw [isSmashEquivalent_iff, show f - h = (f - g) + (g - h) by abel]; exact h1.add h2 }

section SmashNilpotentIdealDef

variable (C)

/-- Voevodsky's *smash-nilpotent tensor ideal* `smashNilpotentIdeal C` of a preadditive symmetric
monoidal category. -/
def smashNilpotentIdeal : MonoidalIdeal C where
  hom X Y :=
    { carrier := {f : X ⟶ Y | IsSmashNilpotent f}
      zero_mem' := isSmashNilpotent_zero
      add_mem' := fun hf hg ↦ hf.add hg
      neg_mem' := fun hf ↦ hf.neg }
  comp_mem_left {_ _ _} h {_} hf := hf.comp_left h
  comp_mem_right {_ _ _} {_} k hf := hf.comp_right k
  whiskerLeft_mem W {_ _} {_} hf := hf.whiskerLeft W
  whiskerRight_mem {_ _} {_} W hf := hf.whiskerRight W

end SmashNilpotentIdealDef

/-- Membership characterization of `smashNilpotentIdeal C`. -/
@[simp, grind =] theorem mem_smashNilpotentIdeal_iff {X Y : C} {f : X ⟶ Y} :
    f ∈ (smashNilpotentIdeal C).hom X Y ↔ IsSmashNilpotent f := Iff.rfl

/-- The `ℚ`-submodule of smash-nilpotent morphisms in `X ⟶ Y`. -/
def smashNilpotentSubmodule [Linear ℚ C] [MonoidalLinear ℚ C] (X Y : C) :
    Submodule ℚ (X ⟶ Y) where
  carrier := {f : X ⟶ Y | IsSmashNilpotent f}
  zero_mem' := isSmashNilpotent_zero
  add_mem' := fun hf hg ↦ hf.add hg
  smul_mem' := fun r _ hf ↦ hf.smul r

/-- Membership characterization of `smashNilpotentSubmodule X Y`. -/
@[simp, grind =] theorem mem_smashNilpotentSubmodule_iff [Linear ℚ C] [MonoidalLinear ℚ C]
    {X Y : C} {f : X ⟶ Y} : f ∈ smashNilpotentSubmodule X Y ↔ IsSmashNilpotent f := Iff.rfl

/-- The `ℚ`-submodule of numerically trivial morphisms in `X ⟶ Y`. -/
noncomputable def negligibleHomSubmodule [Linear ℚ C] [MonoidalLinear ℚ C]
    [RigidCategory C] (X Y : C) : Submodule ℚ (X ⟶ Y) where
  carrier := {f : X ⟶ Y | f ∈ (negligibleIdeal C).hom X Y}
  zero_mem' := zero_mem _
  add_mem' := fun hf hg ↦ add_mem hf hg
  smul_mem' := fun r _ hf ↦ mem_negligibleIdeal_iff.mpr fun g ↦ by
    rw [Linear.smul_comp, trace_smul, mem_negligibleIdeal_iff.mp hf g, smul_zero]

/-- Membership characterization of `negligibleHomSubmodule X Y`. -/
@[simp, grind =] theorem mem_negligibleHomSubmodule_iff [Linear ℚ C] [MonoidalLinear ℚ C]
    [RigidCategory C] {X Y : C} {f : X ⟶ Y} :
    f ∈ negligibleHomSubmodule X Y ↔ f ∈ (negligibleIdeal C).hom X Y := Iff.rfl

section RigidSmash

variable [RigidCategory C]

/-- Every smash-nilpotent morphism is numerically trivial whenever `End (𝟙_ C)` is reduced. -/
theorem IsSmashNilpotent.mem_negligibleIdeal [IsReduced (End (𝟙_ C))] {X Y : C} {f : X ⟶ Y}
    (hf : IsSmashNilpotent f) : f ∈ (negligibleIdeal C).hom X Y :=
  mem_negligibleIdeal_iff.mpr fun g ↦ by
    obtain ⟨m, _, h0⟩ := hf
    have hfg : tensorPowMap (f ≫ g) m = 0 := by rw [tensorPowMap_comp, h0, zero_comp]
    have hpow : End.of (trace (f ≫ g)) ^ m = 0 := End.ext <| by
      rw [← trace_tensorPowMap, hfg, trace_zero]; rfl
    exact congrArg End.asHom (IsReduced.eq_zero _ ⟨m, hpow⟩)

/-- Voevodsky's smash-nilpotent tensor ideal is contained in `negligibleIdeal C` whenever
`End (𝟙_ C)` is reduced. -/
theorem smashNilpotentIdeal_le_negligibleIdeal [IsReduced (End (𝟙_ C))] :
    smashNilpotentIdeal C ≤ negligibleIdeal C :=
  MonoidalIdeal.le_def.mpr fun _ _ _ hf ↦ hf.mem_negligibleIdeal

/-- Submodule form of `smashNilpotentIdeal_le_negligibleIdeal`. -/
theorem smashNilpotentSubmodule_le_negligibleHomSubmodule [Linear ℚ C] [MonoidalLinear ℚ C]
    [IsReduced (End (𝟙_ C))] (X Y : C) :
    smashNilpotentSubmodule X Y ≤ negligibleHomSubmodule X Y :=
  fun _ hf ↦ hf.mem_negligibleIdeal

section RatRigidSmash
variable [Linear ℚ C] [MonoidalLinear ℚ C]

/-- Cyclic shift morphism on `tensorPow X (k + 1)` contracting rightmost factors stepwise. -/
private noncomputable def cyclicShiftHom (X : C) :
    ∀ k : ℕ, tensorPow X (k + 1) ⟶ tensorPow X (k + 1)
  | 0 => 𝟙 (tensorPow X 1)
  | k + 1 => X ◁ cyclicShiftHom X k ≫ adjBraidingSwapHom X (k + 2) (0 : Fin (k + 1))

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C]
  [Linear ℚ C] [MonoidalLinear ℚ C] in
private lemma cyclicShiftHom_succ (X : C) (k : ℕ) :
    cyclicShiftHom X (k + 1) =
      X ◁ cyclicShiftHom X k ≫ adjBraidingSwapHom X (k + 2) (0 : Fin (k + 1)) := rfl

private lemma rightPartialTrace_tensorPowMap_comp_cyclicShiftHom {X : C} (u : X ⟶ X) :
    ∀ k : ℕ, rightPartialTrace X (tensorPow X k)
        (tensorPowMap u (k + 1) ≫ cyclicShiftHom X k) = (End.of u ^ (k + 1)).asHom
  | 0 => by
    rw [pow_one, tensorPowMap_succ, tensorPowMap_zero, cyclicShiftHom, Category.comp_id,
      tensorHom_id, ← Category.comp_id (u ▷ _), rightPartialTrace_whiskerRight_comp,
      tensorPow_zero, rightPartialTrace_tensorUnit_id, Category.comp_id]
  | k + 1 => by
    rw [cyclicShiftHom_succ, tensorPowMap_succ, tensorHom_def, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, rightPartialTrace_whiskerRight_comp,
      adjBraidingSwapHom_zero, rightPartialTrace_tensorObj X X (tensorPow X k)]
    have hassoc : (α_ X X (tensorPow X k)).hom ≫
        (X ◁ (tensorPowMap u (k + 1) ≫ cyclicShiftHom X k) ≫
          (α_ X X (tensorPow X k)).inv ≫ (β_ X X).hom ▷ tensorPow X k ≫
          (α_ X X (tensorPow X k)).hom) ≫ (α_ X X (tensorPow X k)).inv =
        ((α_ X X (tensorPow X k)).hom ≫ X ◁ (tensorPowMap u (k + 1) ≫ cyclicShiftHom X k) ≫
          (α_ X X (tensorPow X k)).inv) ≫ (β_ X X).hom ▷ tensorPow X k := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hassoc, rightPartialTrace_comp_whiskerRight, rightPartialTrace_whiskerLeft,
      rightPartialTrace_tensorPowMap_comp_cyclicShiftHom u k, ← id_tensorHom,
      rightPartialTrace_tensorHom_comp_braiding, Category.id_comp, pow_succ]; rfl

/-- Unconditional nilpotence from tensor-power vanishing: if `tensorPowMap u (k + 1) = 0`, then
`(End.of u ^ (k + 1)).asHom = 0`. -/
theorem pow_asHom_eq_zero_of_tensorPowMap_eq_zero {X : C} {u : X ⟶ X} {k : ℕ}
    (hu : tensorPowMap u (k + 1) = 0) : (End.of u ^ (k + 1)).asHom = 0 := by
  have h := rightPartialTrace_tensorPowMap_comp_cyclicShiftHom u k
  rw [hu, zero_comp, map_zero] at h; exact h.symm

/-- Every smash-nilpotent endomorphism in a `ℚ`-linear symmetric rigid category is nilpotent in
`End X` (unconditionally, with no reducedness hypothesis on `End (𝟙_ C)`). -/
theorem IsSmashNilpotent.isNilpotent_end {X : C} {u : X ⟶ X} (hu : IsSmashNilpotent u) :
    IsNilpotent (End.of u) := by
  obtain ⟨m, hm, h0⟩ := hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  exact ⟨k + 1, End.ext (pow_asHom_eq_zero_of_tensorPowMap_eq_zero h0)⟩

end RatRigidSmash
end RigidSmash

section KimuraProp61Corollaries

variable [Linear ℚ C]

omit [MonoidalPreadditive C] in
/-- Explicit degree bound for Kimura Prop. 6.1 out of an even line object `L` into an object `Y`
with `symmetrizer Y (d + 1) = 0`: every `f : L ⟶ Y` satisfies `tensorPowMap f (d + 1) = 0`. -/
theorem tensorPowMap_eq_zero_of_isEvenLineObject_symmetrizer {L Y : C}
    (hL : IsEvenLineObject L) {d : ℕ} (hY : symmetrizer Y (d + 1) = 0) (f : L ⟶ Y) :
    tensorPowMap f (d + 1) = 0 := by
  calc tensorPowMap f (d + 1)
      = 𝟙 (tensorPow L (d + 1)) ≫ tensorPowMap f (d + 1) := (Category.id_comp _).symm
    _ = symmetrizer L (d + 1) ≫ tensorPowMap f (d + 1) := by rw [hL.symmetrizer_eq_id]
    _ = tensorPowMap f (d + 1) ≫ symmetrizer Y (d + 1) := (tensorPowMap_comp_symmetrizer f _).symm
    _ = 0 := by rw [hY, comp_zero]

omit [MonoidalPreadditive C] in
/-- **Kimura Prop. 6.1 (even line → odd)**: every morphism from an even line object `L` to an
oddly finite-dimensional object `Y` is smash-nilpotent. -/
theorem IsOddlyFiniteDim.isSmashNilpotent_of_isEvenLineObject {L Y : C}
    (hL : IsEvenLineObject L) (hY : IsOddlyFiniteDim Y) (f : L ⟶ Y) : IsSmashNilpotent f :=
  let ⟨d, hd⟩ := isOddlyFiniteDim_iff.mp hY
  ⟨d + 1, Nat.succ_pos _, tensorPowMap_eq_zero_of_isEvenLineObject_symmetrizer hL hd f⟩

variable [MonoidalLinear ℚ C]

/-- **Kimura Prop. 6.1 (even → odd)**: every morphism from an evenly finite-dimensional object to
an oddly finite-dimensional object is smash-nilpotent. -/
theorem IsEvenlyFiniteDim.isSmashNilpotent_of_isOddlyFiniteDim {X Y : C}
    (hX : IsEvenlyFiniteDim X) (hY : IsOddlyFiniteDim Y) (f : X ⟶ Y) : IsSmashNilpotent f := by
  obtain ⟨d₁, hd₁⟩ := isEvenlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isOddlyFiniteDim_iff.mp hY
  exact ⟨d₁ * d₂ + 1, Nat.succ_pos _,
    tensorPowMap_eq_zero_of_antisymmetrizer_symmetrizer hd₁ hd₂ f⟩

/-- **Kimura Prop. 6.1 (odd → even)**: every morphism from an oddly finite-dimensional object to
an evenly finite-dimensional object is smash-nilpotent. -/
theorem IsOddlyFiniteDim.isSmashNilpotent_of_isEvenlyFiniteDim {X Y : C}
    (hX : IsOddlyFiniteDim X) (hY : IsEvenlyFiniteDim Y) (f : X ⟶ Y) : IsSmashNilpotent f := by
  obtain ⟨d₁, hd₁⟩ := isOddlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isEvenlyFiniteDim_iff.mp hY
  exact ⟨d₁ * d₂ + 1, Nat.succ_pos _,
    tensorPowMap_eq_zero_of_symmetrizer_antisymmetrizer hd₁ hd₂ f⟩

/-- For an even line object `L` and an oddly finite-dimensional object `Y`,
`smashNilpotentSubmodule L Y = ⊤`. -/
theorem IsOddlyFiniteDim.smashNilpotentSubmodule_eq_top_of_isEvenLineObject {L Y : C}
    (hL : IsEvenLineObject L) (hY : IsOddlyFiniteDim Y) : smashNilpotentSubmodule L Y = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ hY.isSmashNilpotent_of_isEvenLineObject hL f

end KimuraProp61Corollaries
end SymmetricSmash
end SmashNilpotence

/-! ### 3. Retracts, Tate Twists, Blowups, and Abelian-Type Motives -/

section RetractsTateBlowups

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C] [SymmetricCategory C]

/-- Binary biproducts of evenly finite-dimensional objects are evenly finite-dimensional. -/
theorem IsEvenlyFiniteDim.biprod [HasBinaryBiproducts C] {X Y : C}
    (hX : IsEvenlyFiniteDim X) (hY : IsEvenlyFiniteDim Y) : IsEvenlyFiniteDim (X ⊞ Y) := by
  obtain ⟨d₁, hd₁⟩ := isEvenlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isEvenlyFiniteDim_iff.mp hY
  exact isEvenlyFiniteDim_iff.mpr ⟨d₁ + d₂, antisymmetrizer_biprod_eq_zero hd₁ hd₂⟩

/-- Binary biproducts of oddly finite-dimensional objects are oddly finite-dimensional. -/
theorem IsOddlyFiniteDim.biprod [HasBinaryBiproducts C] {X Y : C}
    (hX : IsOddlyFiniteDim X) (hY : IsOddlyFiniteDim Y) : IsOddlyFiniteDim (X ⊞ Y) := by
  obtain ⟨d₁, hd₁⟩ := isOddlyFiniteDim_iff.mp hX
  obtain ⟨d₂, hd₂⟩ := isOddlyFiniteDim_iff.mp hY
  exact isOddlyFiniteDim_iff.mpr ⟨d₁ + d₂, symmetrizer_biprod_eq_zero hd₁ hd₂⟩

/-- Binary biproducts of Kimura finite-dimensional objects are Kimura finite-dimensional. -/
theorem IsKimuraFiniteDim.biprod [HasBinaryBiproducts C] {X Y : C}
    (hX : IsKimuraFiniteDim X) (hY : IsKimuraFiniteDim Y) : IsKimuraFiniteDim (X ⊞ Y) := by
  obtain ⟨Xp, Xn, hXp, hXn, ⟨eX⟩⟩ := isKimuraFiniteDim_iff.mp hX
  obtain ⟨Yp, Yn, hYp, hYn, ⟨eY⟩⟩ := isKimuraFiniteDim_iff.mp hY
  let e4 : (Xp ⊞ Xn) ⊞ (Yp ⊞ Yn) ≅ (Xp ⊞ Yp) ⊞ (Xn ⊞ Yn) :=
    { hom := biprod.desc
        (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
        (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
      inv := biprod.desc
        (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
        (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  exact isKimuraFiniteDim_iff.mpr
    ⟨Xp ⊞ Yp, Xn ⊞ Yn, hXp.biprod hYp, hXn.biprod hYn, ⟨biprod.mapIso eX eY ≪≫ e4⟩⟩

/-- Tensor products of Kimura finite-dimensional objects are Kimura finite-dimensional. -/
theorem IsKimuraFiniteDim.tensor [HasBinaryBiproducts C] {X Y : C}
    (hX : IsKimuraFiniteDim X) (hY : IsKimuraFiniteDim Y) : IsKimuraFiniteDim (X ⊗ Y) := by
  obtain ⟨Xp, Xn, hXp, hXn, ⟨eX⟩⟩ := isKimuraFiniteDim_iff.mp hX
  obtain ⟨Yp, Yn, hYp, hYn, ⟨eY⟩⟩ := isKimuraFiniteDim_iff.mp hY
  let dR (A B D : C) : (A ⊞ B) ⊗ D ≅ (A ⊗ D) ⊞ (B ⊗ D) :=
    { hom := biprod.lift (biprod.fst ▷ D) (biprod.snd ▷ D)
      inv := biprod.desc (biprod.inl ▷ D) (biprod.inr ▷ D)
      hom_inv_id := by
        rw [biprod.lift_desc, ← comp_whiskerRight, ← comp_whiskerRight,
          ← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
      inv_hom_id := by
        ext <;> simp [← comp_whiskerRight, MonoidalPreadditive.zero_whiskerRight] }
  let dL (D A B : C) : D ⊗ (A ⊞ B) ≅ (D ⊗ A) ⊞ (D ⊗ B) :=
    { hom := biprod.lift (D ◁ biprod.fst) (D ◁ biprod.snd)
      inv := biprod.desc (D ◁ biprod.inl) (D ◁ biprod.inr)
      hom_inv_id := by
        rw [biprod.lift_desc, ← MonoidalCategory.whiskerLeft_comp,
          ← MonoidalCategory.whiskerLeft_comp, ← MonoidalPreadditive.whiskerLeft_add,
          biprod.total, MonoidalCategory.whiskerLeft_id]
      inv_hom_id := by
        ext <;> simp [← MonoidalCategory.whiskerLeft_comp, MonoidalPreadditive.whiskerLeft_zero] }
  let e4 : ((Xp ⊗ Yp) ⊞ (Xp ⊗ Yn)) ⊞ ((Xn ⊗ Yp) ⊞ (Xn ⊗ Yn)) ≅
      ((Xp ⊗ Yp) ⊞ (Xn ⊗ Yn)) ⊞ ((Xp ⊗ Yn) ⊞ (Xn ⊗ Yp)) :=
    { hom := biprod.desc
        (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
        (biprod.desc (biprod.inr ≫ biprod.inr) (biprod.inr ≫ biprod.inl))
      inv := biprod.desc
        (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inr ≫ biprod.inr))
        (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp }
  exact isKimuraFiniteDim_iff.mpr
    ⟨(Xp ⊗ Yp) ⊞ (Xn ⊗ Yn), (Xp ⊗ Yn) ⊞ (Xn ⊗ Yp),
      (hXp.tensor_even hYp).biprod (hXn.tensor_odd hYn),
      (hXp.tensor_odd hYn).biprod (hXn.tensor_even hYp),
      ⟨(eX ⊗ᵢ eY) ≪≫ dR Xp Xn (Yp ⊞ Yn) ≪≫
        biprod.mapIso (dL Xp Yp Yn) (dL Xn Yp Yn) ≪≫ e4⟩⟩

/-- Tensor powers of Kimura finite-dimensional objects are Kimura finite-dimensional. -/
theorem IsKimuraFiniteDim.tensorPow [HasZeroObject C] [HasBinaryBiproducts C] {X : C}
    (hX : IsKimuraFiniteDim X) : ∀ n : ℕ, IsKimuraFiniteDim (tensorPow X n)
  | 0 => isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim
  | n + 1 => hX.tensor (hX.tensorPow n)

omit [Linear ℚ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C]
  [SymmetricCategory C] in
private lemma biproduct_of_closed [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {P : C → Prop} (hiso : ∀ {X Y : C}, P X → (X ≅ Y) → P Y)
    (hzero : ∀ {Z : C}, IsZero Z → P Z) (hbip : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y))
    {J : Type*} [Finite J] (f : J → C) [HasBiproduct f] (hf : ∀ j, P (f j)) : P (⨁ f) := by
  classical
  have hfin : ∀ (n : ℕ) (g : Fin n → C), (∀ i, P (g i)) → P (⨁ g) := fun n ↦ by
    induction n with
    | zero =>
      intro g _
      refine hzero
        ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ i.elim0⟩⟩,
         fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ i.elim0⟩⟩⟩
    | succ n ih =>
      intro g hg
      let e : (⨁ g) ≅ g 0 ⊞ (⨁ fun i : Fin n ↦ g i.succ) :=
        { hom := biproduct.desc fun i ↦
            Fin.cases biprod.inl
              (fun j ↦ biproduct.ι (fun k : Fin n ↦ g k.succ) j ≫ biprod.inr) i
          inv := biprod.desc (biproduct.ι g 0)
            (biproduct.desc fun j : Fin n ↦ biproduct.ι g j.succ)
          hom_inv_id := by
            refine biproduct.hom_ext' _ _ fun i ↦ ?_
            refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
          inv_hom_id := by ext <;> simp }
      exact hiso (hbip (hg 0) (ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ))) e.symm
  have : Fintype J := Fintype.ofFinite J
  let eJ := Fintype.equivFin J
  let eObj : (⨁ (f ∘ eJ.symm)) ≅ ⨁ f :=
    biproduct.whiskerEquiv eJ.symm (fun i ↦ Iso.refl (f (eJ.symm i)))
  exact hiso (hfin (Fintype.card J) (f ∘ eJ.symm) (fun i ↦ hf (eJ.symm i))) eObj

/-- Finite biproducts of evenly finite-dimensional objects are evenly finite-dimensional. -/
theorem IsEvenlyFiniteDim.biproduct [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {J : Type*} [Finite J] (f : J → C) [HasBiproduct f]
    (hf : ∀ j, IsEvenlyFiniteDim (f j)) : IsEvenlyFiniteDim (⨁ f) :=
  biproduct_of_closed (fun h e ↦ h.of_iso e) isEvenlyFiniteDim_of_isZero
    (fun h₁ h₂ ↦ h₁.biprod h₂) f hf

/-- Finite biproducts of oddly finite-dimensional objects are oddly finite-dimensional. -/
theorem IsOddlyFiniteDim.biproduct [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {J : Type*} [Finite J] (f : J → C) [HasBiproduct f]
    (hf : ∀ j, IsOddlyFiniteDim (f j)) : IsOddlyFiniteDim (⨁ f) :=
  biproduct_of_closed (fun h e ↦ h.of_iso e) isOddlyFiniteDim_of_isZero
    (fun h₁ h₂ ↦ h₁.biprod h₂) f hf

/-- Finite biproducts of Kimura finite-dimensional objects are Kimura finite-dimensional. -/
theorem IsKimuraFiniteDim.biproduct [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {J : Type*} [Finite J] (f : J → C) [HasBiproduct f]
    (hf : ∀ j, IsKimuraFiniteDim (f j)) : IsKimuraFiniteDim (⨁ f) :=
  biproduct_of_closed (fun h e ↦ h.of_iso e)
    (fun hZ ↦ by
      have : HasZeroObject C := ⟨_, hZ⟩
      exact (isEvenlyFiniteDim_of_isZero hZ).isKimuraFiniteDim)
    (fun h₁ h₂ ↦ h₁.biprod h₂) f hf

/-- **Kimura Prop. 6.9 (direct-summand / retract closure)**: in an idempotent-complete `ℚ`-linear
symmetric rigid category with binary biproducts, any retract of a Kimura finite-dimensional object
is Kimura finite-dimensional. -/
theorem IsKimuraFiniteDim.of_retract [HasBinaryBiproducts C] [IsIdempotentComplete C]
    [RigidCategory C] {Y X : C} (r : Retract Y X) (hX : IsKimuraFiniteDim X) :
    IsKimuraFiniteDim Y := by
  obtain ⟨Xp, Xn, hXp, hXn, ⟨eX⟩⟩ := isKimuraFiniteDim_iff.mp hX
  let r' : Retract Y (Xp ⊞ Xn) := r.trans ⟨eX.hom, eX.inv, eX.hom_inv_id⟩
  let p : Xp ⊞ Xn ⟶ Xp ⊞ Xn := r'.r ≫ r'.i
  have hp : p ≫ p = p := by simp only [p, Category.assoc, r'.retract_assoc]
  let p00 : Xp ⟶ Xp := biprod.inl ≫ p ≫ biprod.fst
  let p01 : Xp ⟶ Xn := biprod.inl ≫ p ≫ biprod.snd
  let p10 : Xn ⟶ Xp := biprod.inr ≫ p ≫ biprod.fst
  let p11 : Xn ⟶ Xn := biprod.inr ≫ p ≫ biprod.snd
  have hp01 : IsSmashNilpotent p01 := hXp.isSmashNilpotent_of_isOddlyFiniteDim hXn p01
  have hp10 : IsSmashNilpotent p10 := hXn.isSmashNilpotent_of_isEvenlyFiniteDim hXp p10
  let I : MorphismIdeal C := (smashNilpotentIdeal C).toMorphismIdeal
  have hnil : ∀ (Z : C) (u : End Z),
      u ∈ I.endTwoSidedIdeal Z → IsNilpotent u := fun _ _ hu ↦
    IsSmashNilpotent.isNilpotent_end (MorphismIdeal.mem_endTwoSidedIdeal_iff.mp hu)
  have hp00_sq : End.of p00 ^ 2 - End.of p00 ∈ I.endTwoSidedIdeal Xp := by
    rw [MorphismIdeal.mem_endTwoSidedIdeal_iff, sq, End.sub_asHom, End.mul_asHom]
    have hcalc : p00 ≫ p00 + p01 ≫ p10 = p00 := by
      have htot : biprod.inl ≫ p ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          p ≫ biprod.fst = p00 := by rw [biprod.total, Category.id_comp, reassoc_of% hp]
      dsimp only [p00, p01, p10]
      simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] using htot
    change p00 ≫ p00 - p00 ∈ (smashNilpotentIdeal C).hom Xp Xp
    rw [show p00 ≫ p00 - p00 = -(p01 ≫ p10) from eq_neg_of_add_eq_zero_left
      (by rw [sub_add_eq_add_sub, hcalc, sub_self])]
    exact (hp01.comp_right p10).neg
  have hp11_sq : End.of p11 ^ 2 - End.of p11 ∈ I.endTwoSidedIdeal Xn := by
    rw [MorphismIdeal.mem_endTwoSidedIdeal_iff, sq, End.sub_asHom, End.mul_asHom]
    have hcalc : p10 ≫ p01 + p11 ≫ p11 = p11 := by
      have htot : biprod.inr ≫ p ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          p ≫ biprod.snd = p11 := by rw [biprod.total, Category.id_comp, reassoc_of% hp]
      dsimp only [p01, p10, p11]
      simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc] using htot
    change p11 ≫ p11 - p11 ∈ (smashNilpotentIdeal C).hom Xn Xn
    rw [show p11 ≫ p11 - p11 = -(p10 ≫ p01) from eq_neg_of_add_eq_zero_left
      (by rw [sub_add_eq_add_sub, add_comm, hcalc, sub_self])]
    exact (hp10.comp_right p01).neg
  obtain ⟨e0, he0_idem, he0_mod⟩ :=
    TwoSidedIdeal.exists_idempotent_lift_of_isNilpotent (hnil Xp) hp00_sq
  obtain ⟨e1, he1_idem, he1_mod⟩ :=
    TwoSidedIdeal.exists_idempotent_lift_of_isNilpotent (hnil Xn) hp11_sq
  have he0_hom : e0.asHom ≫ e0.asHom = e0.asHom := by
    have h := congrArg End.asHom he0_idem; rwa [End.mul_asHom Xp] at h
  have he1_hom : e1.asHom ≫ e1.asHom = e1.asHom := by
    have h := congrArg End.asHom he1_idem; rwa [End.mul_asHom Xn] at h
  obtain ⟨Yp, i0, r0, hir0, hri0⟩ := IsIdempotentComplete.idempotents_split Xp e0.asHom he0_hom
  obtain ⟨Yn, i1, r1, hir1, hri1⟩ := IsIdempotentComplete.idempotents_split Xn e1.asHom he1_hom
  have hYp : IsEvenlyFiniteDim Yp := Retract.isEvenlyFiniteDim ⟨i0, r0, hir0⟩ hXp
  have hYn : IsOddlyFiniteDim Yn := Retract.isOddlyFiniteDim ⟨i1, r1, hir1⟩ hXn
  let iY' : Yp ⊞ Yn ⟶ Xp ⊞ Xn := Limits.biprod.map i0 i1
  let rY' : Xp ⊞ Xn ⟶ Yp ⊞ Yn := Limits.biprod.map r0 r1
  have hirY' : iY' ≫ rY' = 𝟙 (Yp ⊞ Yn) := by dsimp only [iY', rY']; ext <;> simp [hir0, hir1]
  let q : Xp ⊞ Xn ⟶ Xp ⊞ Xn := rY' ≫ iY'
  have hqp : q - p ∈ (smashNilpotentIdeal C).hom (Xp ⊞ Xn) (Xp ⊞ Xn) := by
    have hqeq : q = Limits.biprod.map e0.asHom e1.asHom := by
      dsimp only [q, rY', iY']; ext <;> simp [hri0, hri1]
    have hblock : q - p =
        biprod.fst ≫ (e0.asHom - p00) ≫ biprod.inl + biprod.fst ≫ (-p01) ≫ biprod.inr +
        biprod.snd ≫ (-p10) ≫ biprod.inl + biprod.snd ≫ (e1.asHom - p11) ≫ biprod.inr := by
      ext <;> simp [hqeq, p00, p01, p10, p11, Preadditive.sub_comp, Preadditive.comp_sub]
    rw [hblock]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact (smashNilpotentIdeal C).comp_mem_left biprod.fst
        ((smashNilpotentIdeal C).comp_mem_right biprod.inl
          (MorphismIdeal.mem_endTwoSidedIdeal_iff.mp he0_mod))
    · exact (smashNilpotentIdeal C).comp_mem_left biprod.fst
        ((smashNilpotentIdeal C).comp_mem_right biprod.inr hp01.neg)
    · exact (smashNilpotentIdeal C).comp_mem_left biprod.snd
        ((smashNilpotentIdeal C).comp_mem_right biprod.inl hp10.neg)
    · exact (smashNilpotentIdeal C).comp_mem_left biprod.snd
        ((smashNilpotentIdeal C).comp_mem_right biprod.inr
          (MorphismIdeal.mem_endTwoSidedIdeal_iff.mp he1_mod))
  let φ : Y ⟶ Yp ⊞ Yn := r'.i ≫ rY'
  let ψ : Yp ⊞ Yn ⟶ Y := iY' ≫ r'.r
  have hφψ :
      I.quotientFunctor.map φ ≫ I.quotientFunctor.map ψ = 𝟙 (I.quotientFunctor.obj Y) := by
    rw [← I.quotientFunctor.map_comp, ← I.quotientFunctor.map_id, I.quotientFunctor_map_eq_iff]
    rw [show φ ≫ ψ - 𝟙 Y = r'.i ≫ (q - p) ≫ r'.r by
      simp only [φ, ψ, q, p, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
        r'.retract, r'.retract_assoc]]
    exact I.comp_mem_left r'.i (I.comp_mem_right r'.r hqp)
  have hψφ : I.quotientFunctor.map ψ ≫ I.quotientFunctor.map φ =
      𝟙 (I.quotientFunctor.obj (Yp ⊞ Yn)) := by
    rw [← I.quotientFunctor.map_comp, ← I.quotientFunctor.map_id, I.quotientFunctor_map_eq_iff]
    rw [show ψ ≫ φ - 𝟙 (Yp ⊞ Yn) = -(iY' ≫ (q - p) ≫ rY') by
      simp only [φ, ψ, q, p, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
        reassoc_of% hirY', hirY', neg_sub]]
    exact neg_mem (I.comp_mem_left iY' (I.comp_mem_right rY' hqp))
  have hIso : IsIso φ :=
    (PaperLib.CategoryTheory.MorphismIdeal.isIso_iff_isIso_quotientFunctor_map I
      (hnil Y) (hnil (Yp ⊞ Yn)) φ).mpr
      ⟨⟨I.quotientFunctor.map ψ, hφψ, hψφ⟩⟩
  exact isKimuraFiniteDim_iff.mpr ⟨Yp, Yn, hYp, hYn, ⟨asIso φ⟩⟩

/-- Binary biproduct iff for Kimura finite-dimensionality in an idempotent-complete rigid
category. -/
theorem IsKimuraFiniteDim.biprod_iff [HasBinaryBiproducts C] [IsIdempotentComplete C]
    [RigidCategory C] (X Y : C) :
    IsKimuraFiniteDim (X ⊞ Y) ↔ IsKimuraFiniteDim X ∧ IsKimuraFiniteDim Y :=
  ⟨fun h ↦ ⟨h.of_retract ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩,
      h.of_retract ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩⟩,
    fun ⟨hX, hY⟩ ↦ hX.biprod hY⟩

/-- Finite biproduct iff for Kimura finite-dimensionality in an idempotent-complete rigid
category. -/
theorem IsKimuraFiniteDim.biproduct_iff [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] [RigidCategory C] {J : Type*} [Finite J] (f : J → C)
    [HasBiproduct f] : IsKimuraFiniteDim (⨁ f) ↔ ∀ j, IsKimuraFiniteDim (f j) :=
  ⟨fun h j ↦ h.of_retract ⟨biproduct.ι f j, biproduct.π f j, biproduct.ι_π_self f j⟩,
    IsKimuraFiniteDim.biproduct f⟩

/-- Even finite-dimensionality is invariant under Tate twists by an even `TateLineBundle`. -/
theorem IsEvenlyFiniteDim.tateTwist_iff {T : PaperLib.AlgebraicGeometry.TateLineBundle C}
    (h1 : IsEvenLineObject (T.line 1)) (X : C) (m : ℤ) :
    IsEvenlyFiniteDim (T.twistObj X m) ↔ IsEvenlyFiniteDim X :=
  ⟨fun h ↦ (h.tensor_even (h1.tateLine (-m)).isEvenlyFiniteDim).of_iso
    (T.twistAddIso X m (-m) ≪≫
      whiskerLeftIso X (eqToIso (congrArg T.line (add_neg_cancel m))) ≪≫
      T.twistZeroIso X), fun h ↦ h.tensor_even (h1.tateLine m).isEvenlyFiniteDim⟩

/-- Odd finite-dimensionality is invariant under Tate twists by an even `TateLineBundle`. -/
theorem IsOddlyFiniteDim.tateTwist_iff {T : PaperLib.AlgebraicGeometry.TateLineBundle C}
    (h1 : IsEvenLineObject (T.line 1)) (X : C) (m : ℤ) :
    IsOddlyFiniteDim (T.twistObj X m) ↔ IsOddlyFiniteDim X :=
  ⟨fun h ↦ (h.tensor_even (h1.tateLine (-m)).isEvenlyFiniteDim).of_iso
    (T.twistAddIso X m (-m) ≪≫
      whiskerLeftIso X (eqToIso (congrArg T.line (add_neg_cancel m))) ≪≫
      T.twistZeroIso X), fun h ↦ h.tensor_even (h1.tateLine m).isEvenlyFiniteDim⟩

/-- Kimura finite-dimensionality is invariant under Tate twists by an even `TateLineBundle`. -/
theorem IsKimuraFiniteDim.tateTwist_iff [HasZeroObject C] [HasBinaryBiproducts C]
    {T : PaperLib.AlgebraicGeometry.TateLineBundle C} (h1 : IsEvenLineObject (T.line 1))
    (X : C) (m : ℤ) :
    IsKimuraFiniteDim (T.twistObj X m) ↔ IsKimuraFiniteDim X :=
  ⟨fun h ↦ (h.tensor (h1.tateLine (-m)).isEvenlyFiniteDim.isKimuraFiniteDim).of_iso
    (T.twistAddIso X m (-m) ≪≫
      whiskerLeftIso X (eqToIso (congrArg T.line (add_neg_cancel m))) ≪≫
      T.twistZeroIso X), fun h ↦ h.tensor (h1.tateLine m).isEvenlyFiniteDim.isKimuraFiniteDim⟩

/-- **Motivic blowup closure for Kimura finite-dimensionality**: given a codimension-`c` motivic
blowup decomposition `MXtilde ≅ MX ⊞ (⨁ MZ)`, `MXtilde` is Kimura finite-dimensional iff
`MX` and every exceptional summand `MZ k` are Kimura finite-dimensional. -/
theorem IsKimuraFiniteDim.blowup_iff [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] [RigidCategory C] {c : ℕ} {MX MXtilde : C} {MZ : Fin (c - 1) → C}
    {pPull : MX ⟶ MXtilde} {pPush : MXtilde ⟶ MX}
    {excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde}
    {excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k}
    (hb : PaperLib.CategoryTheory.IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    IsKimuraFiniteDim MXtilde ↔ IsKimuraFiniteDim MX ∧ ∀ k, IsKimuraFiniteDim (MZ k) := by
  rw [← isKimuraFiniteDim_congr hb.blowupIso, IsKimuraFiniteDim.biprod_iff,
    IsKimuraFiniteDim.biproduct_iff]

end RetractsTateBlowups

section AbelianTypeMotives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The thick tensor subcategory of motives *of abelian type* generated by a set of objects `G`
and a Tate line bundle `T`: the smallest predicate on objects of `C` containing `G` and closed
under isomorphisms, zero objects, monoidal unit, binary biproducts, tensor products, retracts, and
Tate twists. -/
inductive IsAbelianTypeMotive [HasBinaryBiproducts C] (G : Set C)
    (T : PaperLib.AlgebraicGeometry.TateLineBundle C) : C → Prop
  | of_mem {X : C} : X ∈ G → IsAbelianTypeMotive G T X
  | of_iso {X Y : C} :
      IsAbelianTypeMotive G T X → Nonempty (X ≅ Y) → IsAbelianTypeMotive G T Y
  | of_isZero {Z : C} : IsZero Z → IsAbelianTypeMotive G T Z
  | tensorUnit : IsAbelianTypeMotive G T (𝟙_ C)
  | biprod {X Y : C} : IsAbelianTypeMotive G T X → IsAbelianTypeMotive G T Y →
      IsAbelianTypeMotive G T (X ⊞ Y)
  | tensor {X Y : C} : IsAbelianTypeMotive G T X → IsAbelianTypeMotive G T Y →
      IsAbelianTypeMotive G T (X ⊗ Y)
  | of_retract {Y X : C} : Nonempty (Retract Y X) → IsAbelianTypeMotive G T X →
      IsAbelianTypeMotive G T Y
  | tateTwist {X : C} (m : ℤ) : IsAbelianTypeMotive G T X →
      IsAbelianTypeMotive G T (T.twistObj X m)

/-- Isomorphic objects have equivalent `IsAbelianTypeMotive` predicates. -/
theorem isAbelianTypeMotive_congr [HasBinaryBiproducts C] {G : Set C}
    {T : PaperLib.AlgebraicGeometry.TateLineBundle C} {X Y : C} (e : X ≅ Y) :
    IsAbelianTypeMotive G T X ↔ IsAbelianTypeMotive G T Y :=
  ⟨fun h ↦ h.of_iso ⟨e⟩, fun h ↦ h.of_iso ⟨e.symm⟩⟩

/-- Every Tate line `T.line m` belongs to `IsAbelianTypeMotive G T`. -/
theorem IsAbelianTypeMotive.tateLine [HasBinaryBiproducts C] (G : Set C)
    (T : PaperLib.AlgebraicGeometry.TateLineBundle C) (m : ℤ) :
    IsAbelianTypeMotive G T (T.line m) :=
  (IsAbelianTypeMotive.tensorUnit.tateTwist m).of_iso ⟨λ_ (T.line m)⟩

/-- `IsAbelianTypeMotive G T` is invariant under Tate twists. -/
theorem IsAbelianTypeMotive.tateTwist_iff [HasBinaryBiproducts C] {G : Set C}
    {T : PaperLib.AlgebraicGeometry.TateLineBundle C} (X : C) (m : ℤ) :
    IsAbelianTypeMotive G T (T.twistObj X m) ↔ IsAbelianTypeMotive G T X :=
  ⟨fun h ↦ (h.tateTwist (-m)).of_iso ⟨T.twistAddIso X m (-m) ≪≫
      whiskerLeftIso X (eqToIso (congrArg T.line (add_neg_cancel m))) ≪≫ T.twistZeroIso X⟩,
    fun h ↦ h.tateTwist m⟩

/-- Finite biproducts preserve `IsAbelianTypeMotive G T`. -/
theorem IsAbelianTypeMotive.biproduct [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {G : Set C} {T : PaperLib.AlgebraicGeometry.TateLineBundle C} {J : Type*} [Finite J]
    (f : J → C) [HasBiproduct f] (hf : ∀ j, IsAbelianTypeMotive G T (f j)) :
    IsAbelianTypeMotive G T (⨁ f) := by
  classical
  have hfin : ∀ (n : ℕ) (g : Fin n → C), (∀ i, IsAbelianTypeMotive G T (g i)) →
      IsAbelianTypeMotive G T (⨁ g) := fun n ↦ by
    induction n with
    | zero =>
      intro g _
      exact IsAbelianTypeMotive.of_isZero
        ⟨fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext' _ _ fun i ↦ i.elim0⟩⟩,
         fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ biproduct.hom_ext _ _ fun i ↦ i.elim0⟩⟩⟩
    | succ n ih =>
      intro g hg
      let e : (⨁ g) ≅ g 0 ⊞ (⨁ fun i : Fin n ↦ g i.succ) :=
          { hom := biproduct.desc fun i ↦
              Fin.cases biprod.inl
                (fun j ↦ biproduct.ι (fun k : Fin n ↦ g k.succ) j ≫ biprod.inr) i
            inv := biprod.desc (biproduct.ι g 0)
              (biproduct.desc fun j : Fin n ↦ biproduct.ι g j.succ)
            hom_inv_id := biproduct.hom_ext' _ _ fun i ↦ by
              refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
            inv_hom_id := by ext <;> simp }
      exact ((hg 0).biprod (ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ))).of_iso ⟨e.symm⟩
  have : Fintype J := Fintype.ofFinite J
  let eJ := Fintype.equivFin J
  exact (hfin (Fintype.card J) (f ∘ eJ.symm) (fun i ↦ hf (eJ.symm i))).of_iso
    ⟨biproduct.whiskerEquiv eJ.symm (fun i ↦ Iso.refl (f (eJ.symm i)))⟩

/-- Blowup iff for `IsAbelianTypeMotive G T`. -/
theorem IsAbelianTypeMotive.blowup_iff [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    {G : Set C} {T : PaperLib.AlgebraicGeometry.TateLineBundle C} {c : ℕ} {MX MXtilde : C}
    {MZ : Fin (c - 1) → C} {pPull : MX ⟶ MXtilde} {pPush : MXtilde ⟶ MX}
    {excPush : ∀ k : Fin (c - 1), MZ k ⟶ MXtilde}
    {excPull : ∀ k : Fin (c - 1), MXtilde ⟶ MZ k}
    (hb : PaperLib.CategoryTheory.IsMotivicBlowupDecomp pPull pPush excPush excPull) :
    IsAbelianTypeMotive G T MXtilde ↔
      IsAbelianTypeMotive G T MX ∧ ∀ k, IsAbelianTypeMotive G T (MZ k) := by
  rw [← isAbelianTypeMotive_congr hb.blowupIso]
  refine ⟨fun h ↦ ⟨h.of_retract ⟨⟨biprod.inl, biprod.fst, biprod.inl_fst⟩⟩, fun k ↦
      h.of_retract
        ⟨⟨biproduct.ι MZ k ≫ biprod.inr, biprod.snd ≫ biproduct.π MZ k, by simp⟩⟩⟩,
    fun ⟨hX, hZ⟩ ↦ hX.biprod (IsAbelianTypeMotive.biproduct MZ hZ)⟩

/-- Every object in `IsAbelianTypeMotive G T` is Kimura finite-dimensional whenever all generators
in `G` are Kimura finite-dimensional and `T.line 1` is an even line object. -/
theorem IsAbelianTypeMotive.isKimuraFiniteDim [Linear ℚ C] [MonoidalPreadditive C]
    [MonoidalLinear ℚ C] [SymmetricCategory C] [HasZeroObject C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] [RigidCategory C] {G : Set C}
    {T : PaperLib.AlgebraicGeometry.TateLineBundle C} (h1 : IsEvenLineObject (T.line 1))
    (hG : ∀ X ∈ G, IsKimuraFiniteDim X) {X : C} (hX : IsAbelianTypeMotive G T X) :
    IsKimuraFiniteDim X := by
  induction hX with
  | of_mem hmem => exact hG _ hmem
  | of_iso _ he ih => exact he.elim fun e ↦ ih.of_iso e
  | of_isZero hZ => exact (isEvenlyFiniteDim_of_isZero hZ).isKimuraFiniteDim
  | tensorUnit => exact isEvenlyFiniteDim_tensorUnit.isKimuraFiniteDim
  | biprod _ _ ih₁ ih₂ => exact ih₁.biprod ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂
  | of_retract hr _ ih => exact hr.elim fun r ↦ ih.of_retract r
  | tateTwist m _ ih => exact (IsKimuraFiniteDim.tateTwist_iff h1 _ m).mpr ih

end AbelianTypeMotives

/-! ### 4. Active `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Active `[Nontrivial]` witnesses for `IsEvenLineObject`, `IsSmashNilpotent`, and
`IsAbelianTypeMotive` on `FGModuleCat.{0} ℚ` (both positive and negative instances). -/
theorem smashNilpotence_fgModuleCatRat_witness :
    let U : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ)
    let T := PaperLib.AlgebraicGeometry.trivialTateLineBundle (FGModuleCat.{0} ℚ)
    Nontrivial (FGModuleCat.{0} ℚ) ∧
      IsEvenLineObject U ∧
      ¬ IsEvenLineObject (U ⊞ U) ∧
      IsSmashNilpotent (0 : U ⟶ U) ∧
      ¬ IsSmashNilpotent (𝟙 U) ∧
      IsAbelianTypeMotive ∅ T U ∧
      IsKimuraFiniteDim (U ⊞ U) := by
  dsimp only
  let U : FGModuleCat.{0} ℚ := 𝟙_ (FGModuleCat.{0} ℚ)
  let T := PaperLib.AlgebraicGeometry.trivialTateLineBundle (FGModuleCat.{0} ℚ)
  have hnotLine : ¬ IsEvenLineObject (U ⊞ U) := fun h ↦ by
    have hsw : (biprod.inl ⊗ₘ biprod.inr) ≫ (β_ (U ⊞ U) (U ⊞ U)).hom ≫
        (biprod.fst ⊗ₘ biprod.snd) =
        (biprod.inl ⊗ₘ biprod.inr) ≫ 𝟙 ((U ⊞ U) ⊗ (U ⊞ U)) ≫
        (biprod.fst ⊗ₘ biprod.snd) := by rw [isEvenLineObject_iff.mp h]
    rw [Category.id_comp, tensorHom_comp_tensorHom, biprod.inl_fst, biprod.inr_snd,
      id_tensorHom_id, braiding_naturality_assoc, tensorHom_comp_tensorHom, biprod.inr_fst,
      biprod.inl_snd, MonoidalPreadditive.zero_tensor, comp_zero] at hsw
    have h2 : (λ_ U).inv ≫ 𝟙 (U ⊗ U) ≫ (λ_ U).hom =
        (λ_ U).inv ≫ (0 : U ⊗ U ⟶ U ⊗ U) ≫ (λ_ U).hom := by rw [hsw]
    rw [Category.id_comp, Iso.inv_hom_id, zero_comp, comp_zero] at h2
    exact one_ne_zero (α := ℚ) (congrArg (fun f : U ⟶ U ↦ f.hom.hom (1 : ℚ)) h2)
  have hnotSmash : ¬ IsSmashNilpotent (𝟙 U) := by
    rintro ⟨m, _, hm⟩
    rw [tensorPowMap_id] at hm
    have htr := congrArg
      (fun f : tensorPow U m ⟶ tensorPow U m ↦ (trace f).hom.hom (1 : ℚ)) hm
    have hqd : ∀ k : ℕ, quantumDim (tensorPow U k) = 𝟙 U := fun k ↦ by
      induction k with
      | zero => exact quantumDim_unit
      | succ k ih => rw [tensorPow_succ, quantumDim_tensor, quantumDim_unit, Category.id_comp, ih]
    rw [trace_id, trace_zero, hqd] at htr
    exact one_ne_zero (α := ℚ) htr
  exact ⟨PaperLib.CategoryTheory.instNontrivialFGModuleCatRat,
    isEvenLineObject_tensorUnit, hnotLine, isSmashNilpotent_zero, hnotSmash,
    IsAbelianTypeMotive.tensorUnit,
    (isEvenlyFiniteDim_tensorUnit.biprod isEvenlyFiniteDim_tensorUnit).isKimuraFiniteDim⟩

end ConcreteWitnesses

end TauCeti
