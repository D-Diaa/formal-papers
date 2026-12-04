/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenExtension

/-!
# Tensor Words of Minuscule Modules and Coordinate Operators

Builds tensor-word modules `tensorWordMod L` / `tensorWordRibbon L` and canonically identifies each
carrier with the fixed $t$-independent coordinate space `TensorWordIdx L → ℂ` via
`tensorWordEquiv hr t ht L`. Defines globally continuous extensions of the Chevalley generators,
right partial trace, and quantum trace on all tensor words of minuscule
$U_q(\mathfrak{so}_{2r})$-modules.
-/

@[expose] public section

open scoped TensorProduct BigOperators
open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory

lemma kroneckerMap_eq {ι₁ ι₂ κ₁ κ₂ : Type}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) (h : (κ₁ → ℂ) →ₗ[ℂ] (κ₂ → ℂ)) :
    kroneckerMap g h =
      tensorPiEquiv.toLinearMap ∘ₗ TensorProduct.map g h ∘ₗ tensorPiEquiv.symm.toLinearMap := rfl

/-- Canonical carrier equivalence for the unit module `SoEvenMod.unitMod`. -/
def unitCarrierEquiv {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    (SoEvenMod.unitMod r hr t ht).carrier ≃ₗ[ℂ] ℂ :=
  LinearEquiv.refl ℂ ℂ

/-- Canonical carrier equivalence for a minuscule module `G.toSoEvenMod`. -/
def minCarrierEquiv {r : ℕ} (G : MinusculeRep r) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) :
    (G.toSoEvenMod hr t ht).carrier ≃ₗ[ℂ] (G.idx → ℂ) :=
  LinearEquiv.refl ℂ (G.idx → ℂ)

/-- Canonical carrier equivalence for a tensor product `X ⊗ Y`. -/
def tensorCarrierEquiv {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (X Y : SoEvenMod r hr t ht) :
    (X ⊗ Y).carrier ≃ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
  LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)

/-- Combine two carrier coordinate equivalences into a coordinate equivalence on `X ⊗ Y`. -/
noncomputable def tensorPairEquiv {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht} {ιX ιY : Type} [Fintype ιX] [Fintype ιY]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ)) :
    (X ⊗ Y).carrier ≃ₗ[ℂ] (ιX × ιY → ℂ) :=
  (tensorCarrierEquiv X Y).trans ((TensorProduct.congr eX eY).trans tensorPiEquiv)

lemma tensorPairEquiv_apply {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht} {ιX ιY : Type} [Fintype ιX] [Fintype ιY]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (x : (X ⊗ Y).carrier) :
    tensorPairEquiv eX eY x =
      tensorPiEquiv (TensorProduct.congr eX eY (tensorCarrierEquiv X Y x)) := rfl

lemma tensorPairEquiv_apply_tmul {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht} {ιX ιY : Type} [Fintype ιX] [Fintype ιY]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (u : X.carrier) (v : Y.carrier) :
    tensorPairEquiv eX eY ((tensorCarrierEquiv X Y).symm (u ⊗ₜ[ℂ] v)) =
      tensorPiEquiv (eX u ⊗ₜ[ℂ] eY v) := by
  simp [tensorPairEquiv]

lemma tensorPairEquiv_symm_single {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht} {ιX ιY : Type}
    [Fintype ιX] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιY]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (a : ιX) (b : ιY) :
    (tensorPairEquiv eX eY).symm (Pi.single (a, b) 1) =
      (tensorCarrierEquiv X Y).symm (eX.symm (Pi.single a 1) ⊗ₜ[ℂ] eY.symm (Pi.single b 1)) := by
  dsimp only [tensorPairEquiv]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, tensorPiEquiv_symm_single, TensorProduct.congr_symm,
    TensorProduct.congr_tmul]

/-- Coordinate transport of a morphism `X ⊗ Y ⟶ Z ⊗ W` via carrier equivalences. -/
noncomputable def toPairCoord {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z W : SoEvenMod r hr t ht} {ιX ιY ιZ ιW : Type}
    [Fintype ιX] [Fintype ιY] [Fintype ιZ] [Fintype ιW]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (eZ : Z.carrier ≃ₗ[ℂ] (ιZ → ℂ)) (eW : W.carrier ≃ₗ[ℂ] (ιW → ℂ))
    (f : X ⊗ Y ⟶ Z ⊗ W) :
    (ιX × ιY → ℂ) →ₗ[ℂ] (ιZ × ιW → ℂ) :=
  (tensorPairEquiv eZ eW).toLinearMap ∘ₗ f.toLinearMap ∘ₗ
    (tensorPairEquiv eX eY).symm.toLinearMap

lemma toPairCoord_apply {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y Z W : SoEvenMod r hr t ht} {ιX ιY ιZ ιW : Type}
    [Fintype ιX] [Fintype ιY] [Fintype ιZ] [Fintype ιW]
    (eX : X.carrier ≃ₗ[ℂ] (ιX → ℂ)) (eY : Y.carrier ≃ₗ[ℂ] (ιY → ℂ))
    (eZ : Z.carrier ≃ₗ[ℂ] (ιZ → ℂ)) (eW : W.carrier ≃ₗ[ℂ] (ιW → ℂ))
    (f : X ⊗ Y ⟶ Z ⊗ W) (v : ιX × ιY → ℂ) :
    toPairCoord eX eY eZ eW f v =
      tensorPairEquiv eZ eW (f.toLinearMap ((tensorPairEquiv eX eY).symm v)) := rfl

/-! ### Tensor-Word Modules and Coordinate Identifications -/

/-- Basis index type of a tensor word of minuscule representations. -/
abbrev TensorWordIdx {r : ℕ} : List (MinusculeRep r) → Type
  | [] => Unit
  | G :: L => G.idx × TensorWordIdx L

instance instFintypeTensorWordIdx {r : ℕ} :
    (L : List (MinusculeRep r)) → Fintype (TensorWordIdx L)
  | [] => inferInstanceAs (Fintype Unit)
  | G :: L => @instFintypeProd G.idx (TensorWordIdx L) G.fintype (instFintypeTensorWordIdx L)

instance instDecidableEqTensorWordIdx {r : ℕ} :
    (L : List (MinusculeRep r)) → DecidableEq (TensorWordIdx L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | G :: L => @instDecidableEqProd G.idx (TensorWordIdx L) G.decEq (instDecidableEqTensorWordIdx L)

/-- Weight of a basis index in `TensorWordIdx L`. -/
def tensorWordWt {r : ℕ} : (L : List (MinusculeRep r)) → TensorWordIdx L → SoEvenWt r
  | [], _ => 0
  | G :: L, (a, b) => G.wt a + tensorWordWt L b

/-- Fixed $t$-independent weight projection onto weight `w` on `TensorWordIdx L → ℂ`. -/
def tensorWordWtProj {r : ℕ} (L : List (MinusculeRep r)) (w : SoEvenWt r) :
    (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ) where
  toFun v p := if tensorWordWt L p = w then v p else 0
  map_add' u v := by funext p; by_cases h : tensorWordWt L p = w <;> simp [h]
  map_smul' c v := by funext p; by_cases h : tensorWordWt L p = w <;> simp [h]

@[simp] lemma tensorWordWtProj_apply {r : ℕ} (L : List (MinusculeRep r)) (w : SoEvenWt r)
    (v : TensorWordIdx L → ℂ) (p : TensorWordIdx L) :
    tensorWordWtProj L w v p = if tensorWordWt L p = w then v p else 0 := rfl

lemma tensorWordWtProj_single {r : ℕ} (L : List (MinusculeRep r)) (w : SoEvenWt r)
    (p : TensorWordIdx L) :
    tensorWordWtProj L w (Pi.single p 1) =
      if tensorWordWt L p = w then Pi.single p 1 else 0 := by
  funext q
  by_cases h : tensorWordWt L p = w
  · simp only [h, ↓reduceIte, tensorWordWtProj_apply]
    by_cases hqp : q = p
    · subst hqp; simp [h]
    · simp [Pi.single_eq_of_ne hqp]
  · simp only [h, ↓reduceIte, tensorWordWtProj_apply, Pi.zero_apply]
    by_cases hqp : q = p
    · subst hqp; simp [h]
    · simp [Pi.single_eq_of_ne hqp]

/-- Tensor-word $U_q(\mathfrak{so}_{2r})$-module associated to a list `L` of minuscule reps. -/
noncomputable def tensorWordMod {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    (L : List (MinusculeRep r)) → SoEvenMod r hr t ht
  | [] => SoEvenMod.unitMod r hr t ht
  | G :: L => (G.toSoEvenMod hr t ht) ⊗ (tensorWordMod hr t ht L)

lemma tensorWordMod_isRibbonObj {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (L : List (MinusculeRep r)) :
    SoEvenMod.isRibbonObj r hr t ht (tensorWordMod hr t ht L) := by
  induction L with
  | nil => exact SoEvenMod.isRibbonObj_unit
  | cons G L ih =>
    exact SoEvenMod.isRibbonObj_tensor (G.toSoEvenMod_isRibbonObj hr t ht) ih

/-- Tensor-word ribbon module in `RibbonSoEvenMod r hr t ht`. -/
noncomputable def tensorWordRibbon {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (L : List (MinusculeRep r)) : RibbonSoEvenMod r hr t ht :=
  ⟨tensorWordMod hr t ht L, tensorWordMod_isRibbonObj hr t ht L⟩

/-- Canonical linear equivalence identifying `(tensorWordMod hr t ht L).carrier` with the fixed
$t$-independent coordinate space `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordEquiv {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    (L : List (MinusculeRep r)) →
      (tensorWordMod hr t ht L).carrier ≃ₗ[ℂ] (TensorWordIdx L → ℂ)
  | [] => (unitCarrierEquiv hr t ht).trans (LinearEquiv.funUnique Unit ℂ ℂ).symm
  | G :: L => tensorPairEquiv (minCarrierEquiv G hr t ht) (tensorWordEquiv hr t ht L)

lemma tensorWordEquiv_nil_apply {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (x : (SoEvenMod.unitMod r hr t ht).carrier) :
    tensorWordEquiv hr t ht [] x =
      (LinearEquiv.funUnique Unit ℂ ℂ).symm (unitCarrierEquiv hr t ht x) := rfl

lemma tensorWordEquiv_cons_apply {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (G : MinusculeRep r) (L : List (MinusculeRep r))
    (x : (G.toSoEvenMod hr t ht ⊗ tensorWordMod hr t ht L).carrier) :
    tensorWordEquiv hr t ht (G :: L) x =
      tensorPairEquiv (minCarrierEquiv G hr t ht) (tensorWordEquiv hr t ht L) x := rfl

/-- Canonical linear equivalence identifying `(tensorWordMod L₁ ⊗ tensorWordMod L₂).carrier`
with `TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ`. -/
noncomputable def tensorWordPairEquiv {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (L₁ L₂ : List (MinusculeRep r)) :
    (tensorWordMod hr t ht L₁ ⊗ tensorWordMod hr t ht L₂).carrier ≃ₗ[ℂ]
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) :=
  tensorPairEquiv (tensorWordEquiv hr t ht L₁) (tensorWordEquiv hr t ht L₂)

/-- Transport a morphism between tensor-word modules to a linear map between fixed coordinate
spaces `TensorWordIdx L₁ → ℂ` and `TensorWordIdx L₂ → ℂ`. -/
noncomputable def toWordMap {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) :
    (TensorWordIdx L₁ → ℂ) →ₗ[ℂ] (TensorWordIdx L₂ → ℂ) :=
  (tensorWordEquiv hr t ht L₂).toLinearMap ∘ₗ f.toLinearMap ∘ₗ
    (tensorWordEquiv hr t ht L₁).symm.toLinearMap

/-- Transport a morphism between tensor products of tensor-word modules to a linear map between
fixed product coordinate spaces. -/
noncomputable def toWordPairMap {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ L₃ L₄ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⊗ tensorWordMod hr t ht L₂ ⟶
      tensorWordMod hr t ht L₃ ⊗ tensorWordMod hr t ht L₄) :
    (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
      (TensorWordIdx L₃ × TensorWordIdx L₄ → ℂ) :=
  toPairCoord (tensorWordEquiv hr t ht L₁) (tensorWordEquiv hr t ht L₂)
    (tensorWordEquiv hr t ht L₃) (tensorWordEquiv hr t ht L₄) f

lemma toWordMap_apply {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) (v : TensorWordIdx L₁ → ℂ) :
    toWordMap f v =
      tensorWordEquiv hr t ht L₂ (f.toLinearMap ((tensorWordEquiv hr t ht L₁).symm v)) := rfl

lemma toWordPairMap_eq {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ L₃ L₄ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⊗ tensorWordMod hr t ht L₂ ⟶
      tensorWordMod hr t ht L₃ ⊗ tensorWordMod hr t ht L₄) :
    toWordPairMap f =
      toPairCoord (tensorWordEquiv hr t ht L₁) (tensorWordEquiv hr t ht L₂)
        (tensorWordEquiv hr t ht L₃) (tensorWordEquiv hr t ht L₄) f := rfl

@[simp] lemma toWordMap_id {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    (L : List (MinusculeRep r)) :
    toWordMap (𝟙 (tensorWordMod hr t ht L)) = LinearMap.id := by
  apply LinearMap.ext; intro v
  simp [toWordMap]

lemma toWordMap_comp {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ L₃ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂)
    (g : tensorWordMod hr t ht L₂ ⟶ tensorWordMod hr t ht L₃) :
    toWordMap (f ≫ g) = toWordMap g ∘ₗ toWordMap f := by
  apply LinearMap.ext; intro v
  simp [toWordMap]

@[simp] lemma toWordMap_zero {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)} :
    toWordMap (0 : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) = 0 := by
  apply LinearMap.ext; intro v
  simp [toWordMap]

lemma toWordMap_add {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)}
    (f g : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) :
    toWordMap (f + g) = toWordMap f + toWordMap g := by
  apply LinearMap.ext; intro v
  simp [toWordMap]

lemma toWordMap_sub {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)}
    (f g : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) :
    toWordMap (f - g) = toWordMap f - toWordMap g := by
  apply LinearMap.ext; intro v
  simp [toWordMap]

lemma toWordMap_smul {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)} (c : ℂ)
    (f : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₂) :
    toWordMap (c • f) = c • toWordMap f := by
  apply LinearMap.ext; intro v
  simp [toWordMap]

lemma toWordMap_injective {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ : List (MinusculeRep r)} :
    Function.Injective (@toWordMap r hr t ht L₁ L₂) := by
  intro f g h
  apply SoEvenModHom.ext
  apply LinearMap.ext; intro x
  have h1 := congrArg (fun L : _ →ₗ[ℂ] _ ↦ L (tensorWordEquiv hr t ht L₁ x)) h
  simp only [toWordMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h1
  exact (tensorWordEquiv hr t ht L₂).injective h1

lemma toWordPairMap_comp {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ L₃ L₄ L₅ L₆ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⊗ tensorWordMod hr t ht L₂ ⟶
      tensorWordMod hr t ht L₃ ⊗ tensorWordMod hr t ht L₄)
    (g : tensorWordMod hr t ht L₃ ⊗ tensorWordMod hr t ht L₄ ⟶
      tensorWordMod hr t ht L₅ ⊗ tensorWordMod hr t ht L₆) :
    toWordPairMap (f ≫ g) = toWordPairMap g ∘ₗ toWordPairMap f := by
  apply LinearMap.ext; intro v
  simp [toWordPairMap, toPairCoord]

lemma toWordPairMap_tensorHom {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {L₁ L₂ L₃ L₄ : List (MinusculeRep r)}
    (f : tensorWordMod hr t ht L₁ ⟶ tensorWordMod hr t ht L₃)
    (g : tensorWordMod hr t ht L₂ ⟶ tensorWordMod hr t ht L₄) :
    toWordPairMap (f ⊗ₘ g) = kroneckerMap (toWordMap f) (toWordMap g) := by
  apply (Pi.basisFun ℂ (TensorWordIdx L₁ × TensorWordIdx L₂)).ext
  rintro ⟨a, b⟩
  simp only [Pi.basisFun_apply, toWordPairMap, toPairCoord, kroneckerMap_eq, toWordMap,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single,
    tensorPiEquiv_symm_single, TensorProduct.map_tmul]
  have hfg : (f ⊗ₘ g).toLinearMap
        ((tensorCarrierEquiv _ _).symm
          ((tensorWordEquiv hr t ht L₁).symm (Pi.single a 1) ⊗ₜ[ℂ]
            (tensorWordEquiv hr t ht L₂).symm (Pi.single b 1))) =
      (tensorCarrierEquiv _ _).symm
        (f.toLinearMap ((tensorWordEquiv hr t ht L₁).symm (Pi.single a 1)) ⊗ₜ[ℂ]
          g.toLinearMap ((tensorWordEquiv hr t ht L₂).symm (Pi.single b 1))) := by
    change TensorProduct.map f.toLinearMap g.toLinearMap _ = _
    exact TensorProduct.map_tmul _ _ _ _
  rw [hfg, tensorPairEquiv_apply_tmul]

lemma tensorWordEquiv_nil_apply_one {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    tensorWordEquiv hr t ht [] ((unitCarrierEquiv hr t ht).symm 1) =
      Pi.single (() : TensorWordIdx ([] : List (MinusculeRep r))) (1 : ℂ) := by
  funext u; cases u
  rw [tensorWordEquiv_nil_apply, LinearEquiv.apply_symm_apply]
  simp

lemma tensorWordEquiv_nil_symm_single {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) :
    (tensorWordEquiv hr t ht []).symm
        (Pi.single (() : TensorWordIdx ([] : List (MinusculeRep r))) (1 : ℂ)) =
      (unitCarrierEquiv hr t ht).symm 1 := by
  apply (tensorWordEquiv hr t ht []).injective
  rw [LinearEquiv.apply_symm_apply, tensorWordEquiv_nil_apply_one]

lemma tensorWordEquiv_cons_symm_single {r : ℕ} (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) (G : MinusculeRep r) (L : List (MinusculeRep r))
    (a : G.idx) (b : TensorWordIdx L) :
    (tensorWordEquiv hr t ht (G :: L)).symm (Pi.single (a, b) 1) =
      (tensorCarrierEquiv (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L)).symm
        ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
          (tensorWordEquiv hr t ht L).symm (Pi.single b 1)) := by
  apply (tensorWordEquiv hr t ht (G :: L)).injective
  rw [LinearEquiv.apply_symm_apply, tensorWordEquiv_cons_apply, tensorPairEquiv_apply_tmul,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, tensorPiEquiv_tmul_single]

lemma tensorWordEquiv_symm_wtProj {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (L : List (MinusculeRep r)) (w : SoEvenWt r) (p : TensorWordIdx L) :
    (tensorWordMod hr t ht L).wtProj w ((tensorWordEquiv hr t ht L).symm (Pi.single p 1)) =
      if tensorWordWt L p = w then
        (tensorWordEquiv hr t ht L).symm (Pi.single p 1)
      else 0 := by
  induction L generalizing w with
  | nil =>
    cases p
    rw [tensorWordEquiv_nil_symm_single]
    change (if w = 0 then LinearMap.id else (0 : ℂ →ₗ[ℂ] ℂ)) 1 =
      if (0 : SoEvenWt r) = w then 1 else 0
    by_cases hw : w = 0
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  | cons G L ih =>
    rcases p with ⟨a, b⟩
    dsimp only [tensorWordWt]
    rw [tensorWordEquiv_cons_symm_single]
    let X : SoEvenMod r hr t ht := G.toSoEvenMod hr t ht
    let Y : SoEvenMod r hr t ht := tensorWordMod hr t ht L
    let ea : X.carrier := (minCarrierEquiv G hr t ht).symm (Pi.single a 1)
    let eb : Y.carrier := (tensorWordEquiv hr t ht L).symm (Pi.single b 1)
    have ha : X.wtProj (G.wt a) ea = ea := by
      change G.wtProj (G.wt a) (Pi.single a 1) = Pi.single a 1
      simp [MinusculeRep.wtProj_single]
    have hb : Y.wtProj (tensorWordWt L b) eb = eb := by
      simpa [Y, eb] using ih (tensorWordWt L b) b
    change SoEvenMod.tensorWtProj X Y w (ea ⊗ₜ[ℂ] eb) =
      if G.wt a + tensorWordWt L b = w then ea ⊗ₜ[ℂ] eb else 0
    rw [SoEvenMod.tensorWtProj_eq_sum_of_subset (Finset.Subset.refl _) (Finset.Subset.refl _),
      LinearMap.sum_apply]
    have haSupp : G.wt a ∈ X.wtSupp :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hbSupp : tensorWordWt L b ∈ Y.wtSupp := by
      by_contra hnot
      have hb0 := Y.wtProj_eq_zero_of_notMem _ hnot
      rw [hb0, LinearMap.zero_apply] at hb
      have hne : eb ≠ 0 := by
        intro h0
        have := congrArg (fun f : TensorWordIdx L → ℂ ↦ f b)
          ((tensorWordEquiv hr t ht L).symm.injective (h0.trans (map_zero _).symm))
        simp at this
      exact hne hb.symm
    by_cases hsum : G.wt a + tensorWordWt L b = w
    · simp only [hsum, ↓reduceIte]
      rw [Finset.sum_eq_single (G.wt a, tensorWordWt L b)]
      · rw [TensorProduct.map_tmul, ha, hb]
      · intro q _ hq
        have hne : q.1 ≠ G.wt a ∨ q.2 ≠ tensorWordWt L b := by
          by_contra h
          exact hq (Prod.ext (by by_contra hc; exact h (Or.inl hc))
            (by by_contra hc; exact h (Or.inr hc)))
        rcases hne with h1 | h2
        · rw [TensorProduct.map_tmul, SoEvenMod.wtProj_eq_zero_of_ne X h1 ha,
            TensorProduct.zero_tmul]
        · rw [TensorProduct.map_tmul, SoEvenMod.wtProj_eq_zero_of_ne Y h2 hb,
            TensorProduct.tmul_zero]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨haSupp, hbSupp⟩, hsum⟩)).elim
    · simp only [hsum, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hne : q.1 ≠ G.wt a ∨ q.2 ≠ tensorWordWt L b := by
        by_contra h
        have h1 : q.1 = G.wt a := by by_contra hc; exact h (Or.inl hc)
        have h2 : q.2 = tensorWordWt L b := by by_contra hc; exact h (Or.inr hc)
        exact hsum (by rw [← h1, ← h2]; exact (Finset.mem_filter.mp hq).2)
      rcases hne with h1 | h2
      · rw [TensorProduct.map_tmul, SoEvenMod.wtProj_eq_zero_of_ne X h1 ha,
          TensorProduct.zero_tmul]
      · rw [TensorProduct.map_tmul, SoEvenMod.wtProj_eq_zero_of_ne Y h2 hb,
          TensorProduct.tmul_zero]

lemma tensorWordEquiv_wtProj {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (L : List (MinusculeRep r)) (w : SoEvenWt r) :
    (tensorWordEquiv hr t ht L).toLinearMap ∘ₗ (tensorWordMod hr t ht L).wtProj w ∘ₗ
        (tensorWordEquiv hr t ht L).symm.toLinearMap =
      tensorWordWtProj L w := by
  apply (Pi.basisFun ℂ (TensorWordIdx L)).ext; intro p
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tensorWordEquiv_symm_wtProj, tensorWordWtProj_single]
  split_ifs <;> simp

/-! ### Globally Continuous Chevalley Generators on Tensor Words -/

/-- Globally continuous Cartan operator $K_i(t)$ on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordOpKExt {r : ℕ} :
    (L : List (MinusculeRep r)) → ℝ → Fin r →
      (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  | [], _, _ => LinearMap.id
  | G :: L, t, i => kroneckerMap (G.opKExt t i) (tensorWordOpKExt L t i)

/-- Globally continuous inverse Cartan operator $K_i^{-1}(t)$ on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordOpKInvExt {r : ℕ} :
    (L : List (MinusculeRep r)) → ℝ → Fin r →
      (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  | [], _, _ => LinearMap.id
  | G :: L, t, i => kroneckerMap (G.opKInvExt t i) (tensorWordOpKInvExt L t i)

/-- Globally continuous raising generator $E_i(t)$ on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordOpEExt {r : ℕ} :
    (L : List (MinusculeRep r)) → ℝ → Fin r →
      (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  | [], _, _ => 0
  | G :: L, t, i =>
    kroneckerMap (G.opE i) (LinearMap.id : (TensorWordIdx L → ℂ) →ₗ[ℂ] _) +
      kroneckerMap (G.opKInvExt t i) (tensorWordOpEExt L t i)

/-- Globally continuous lowering generator $F_i(t)$ on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordOpFExt {r : ℕ} :
    (L : List (MinusculeRep r)) → ℝ → Fin r →
      (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)
  | [], _, _ => 0
  | G :: L, t, i =>
    kroneckerMap (G.opF i) (tensorWordOpKExt L t i) +
      kroneckerMap (LinearMap.id : (G.idx → ℂ) →ₗ[ℂ] _) (tensorWordOpFExt L t i)

/-- Classical ($t = 0$) $\mathfrak{so}_{2r}$ raising operator on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordClOpE {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ) :=
  tensorWordOpEExt L 0 i

/-- Classical ($t = 0$) $\mathfrak{so}_{2r}$ lowering operator on `TensorWordIdx L → ℂ`. -/
noncomputable def tensorWordClOpF {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ) :=
  tensorWordOpFExt L 0 i

lemma tensorWordOpKExt_zero {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    tensorWordOpKExt L 0 i = LinearMap.id := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [tensorWordOpKExt, ih, MinusculeRep.opKExt_zero]
    apply (Pi.basisFun ℂ (G.idx × TensorWordIdx L)).ext; rintro ⟨a, b⟩
    simp [kroneckerMap_eq]

lemma tensorWordOpKInvExt_zero {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    tensorWordOpKInvExt L 0 i = LinearMap.id := by
  induction L with
  | nil => rfl
  | cons G L ih =>
    simp only [tensorWordOpKInvExt, ih, MinusculeRep.opKInvExt_zero]
    apply (Pi.basisFun ℂ (G.idx × TensorWordIdx L)).ext; rintro ⟨a, b⟩
    simp [kroneckerMap_eq]

lemma continuousPiFamily_tensorWordOpKExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    ContinuousPiFamily Set.univ (fun t ↦ tensorWordOpKExt L t i) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons G L ih =>
    exact continuousPiFamily_kronecker (continuousPiFamily_opKExt G i) ih

lemma continuousPiFamily_tensorWordOpKInvExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    ContinuousPiFamily Set.univ (fun t ↦ tensorWordOpKInvExt L t i) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons G L ih =>
    exact continuousPiFamily_kronecker (continuousPiFamily_opKInvExt G i) ih

lemma continuousPiFamily_tensorWordOpEExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    ContinuousPiFamily Set.univ (fun t ↦ tensorWordOpEExt L t i) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons G L ih =>
    exact continuousPiFamily_add
      (continuousPiFamily_kronecker (continuousPiFamily_const _ _) (continuousPiFamily_const _ _))
      (continuousPiFamily_kronecker (continuousPiFamily_opKInvExt G i) ih)

lemma continuousPiFamily_tensorWordOpFExt {r : ℕ} (L : List (MinusculeRep r)) (i : Fin r) :
    ContinuousPiFamily Set.univ (fun t ↦ tensorWordOpFExt L t i) := by
  induction L with
  | nil => exact continuousPiFamily_const _ _
  | cons G L ih =>
    exact continuousPiFamily_add
      (continuousPiFamily_kronecker (continuousPiFamily_const _ _)
        (continuousPiFamily_tensorWordOpKExt L i))
      (continuousPiFamily_kronecker (continuousPiFamily_const _ _) ih)

private lemma unitMod_opK_eq {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) (i : Fin r) :
    (SoEvenMod.unitMod r hr t ht).opK i =
      (LinearMap.id : (SoEvenMod.unitMod r hr t ht).carrier →ₗ[ℂ] _) := by
  rw [SoEvenMod.opK_def, SoEvenMod.wtDiag_def]
  change ∑ w ∈ ({0} : Finset (SoEvenWt r)),
      qParam t ^ soEvenCartanPair r w i • (if w = 0 then LinearMap.id else 0) =
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  simp [soEvenCartanPair_zero]

private lemma unitMod_opKInv_eq {r : ℕ} (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0) (i : Fin r) :
    (SoEvenMod.unitMod r hr t ht).opKInv i =
      (LinearMap.id : (SoEvenMod.unitMod r hr t ht).carrier →ₗ[ℂ] _) := by
  rw [SoEvenMod.opKInv_def, SoEvenMod.wtDiag_def]
  change ∑ w ∈ ({0} : Finset (SoEvenWt r)),
      qParam t ^ (-soEvenCartanPair r w i) • (if w = 0 then LinearMap.id else 0) =
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  simp [soEvenCartanPair_zero]

lemma tensorWordOpKExt_eq_opK {r : ℕ} (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) (i : Fin r) :
    tensorWordOpKExt L t i =
      (tensorWordEquiv hr t ht L).toLinearMap ∘ₗ
        (tensorWordMod hr t ht L).opK i ∘ₗ
        (tensorWordEquiv hr t ht L).symm.toLinearMap := by
  induction L with
  | nil =>
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap]
    have h : (tensorWordMod hr t ht []).opK i = LinearMap.id := unitMod_opK_eq hr t ht i
    rw [h, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    rfl
  | cons G L ih =>
    apply (Pi.basisFun ℂ (TensorWordIdx (G :: L))).ext; rintro ⟨a, b⟩
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorWordEquiv_cons_symm_single]
    have hop : (tensorWordMod hr t ht (G :: L)).opK i
          ((tensorCarrierEquiv _ _).symm
            ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht L).symm (Pi.single b 1))) =
        (tensorCarrierEquiv _ _).symm
          ((G.toSoEvenMod hr t ht).opK i ((minCarrierEquiv G hr t ht).symm (Pi.single a 1)) ⊗ₜ[ℂ]
            (tensorWordMod hr t ht L).opK i
              ((tensorWordEquiv hr t ht L).symm (Pi.single b 1))) :=
      (congrArg (fun f ↦ f ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
        (tensorWordEquiv hr t ht L).symm (Pi.single b 1)))
        (SoEvenMod.tensorMod_opK (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L) i)).trans
        (TensorProduct.map_tmul _ _ _ _)
    rw [hop, tensorWordEquiv_cons_apply, tensorPairEquiv_apply_tmul]
    dsimp only [tensorWordOpKExt, instDecidableEqTensorWordIdx]
    rw [kroneckerMap_eq, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorPiEquiv_symm_single,
      TensorProduct.map_tmul, ih, G.opKExt_eq_opK hr t ht i]
    rfl

lemma tensorWordOpKInvExt_eq_opKInv {r : ℕ} (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) (i : Fin r) :
    tensorWordOpKInvExt L t i =
      (tensorWordEquiv hr t ht L).toLinearMap ∘ₗ
        (tensorWordMod hr t ht L).opKInv i ∘ₗ
        (tensorWordEquiv hr t ht L).symm.toLinearMap := by
  induction L with
  | nil =>
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap]
    have h : (tensorWordMod hr t ht []).opKInv i = LinearMap.id := unitMod_opKInv_eq hr t ht i
    rw [h, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    rfl
  | cons G L ih =>
    apply (Pi.basisFun ℂ (TensorWordIdx (G :: L))).ext; rintro ⟨a, b⟩
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorWordEquiv_cons_symm_single]
    have hop : (tensorWordMod hr t ht (G :: L)).opKInv i
          ((tensorCarrierEquiv _ _).symm
            ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht L).symm (Pi.single b 1))) =
        (tensorCarrierEquiv _ _).symm
          ((G.toSoEvenMod hr t ht).opKInv i
              ((minCarrierEquiv G hr t ht).symm (Pi.single a 1)) ⊗ₜ[ℂ]
            (tensorWordMod hr t ht L).opKInv i
              ((tensorWordEquiv hr t ht L).symm (Pi.single b 1))) :=
      (congrArg (fun f ↦ f ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
        (tensorWordEquiv hr t ht L).symm (Pi.single b 1)))
        (SoEvenMod.tensorMod_opKInv (G.toSoEvenMod hr t ht) (tensorWordMod hr t ht L) i)).trans
        (TensorProduct.map_tmul _ _ _ _)
    rw [hop, tensorWordEquiv_cons_apply, tensorPairEquiv_apply_tmul]
    dsimp only [tensorWordOpKInvExt, instDecidableEqTensorWordIdx]
    rw [kroneckerMap_eq, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorPiEquiv_symm_single,
      TensorProduct.map_tmul, ih, G.opKInvExt_eq_opKInv hr t ht i]
    rfl

lemma tensorWordOpEExt_eq_opE {r : ℕ} (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) (i : Fin r) :
    tensorWordOpEExt L t i =
      (tensorWordEquiv hr t ht L).toLinearMap ∘ₗ
        (tensorWordMod hr t ht L).opE i ∘ₗ
        (tensorWordEquiv hr t ht L).symm.toLinearMap := by
  induction L with
  | nil =>
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change (0 : TensorWordIdx [] → ℂ) = tensorWordEquiv hr t ht [] 0
    simp
  | cons G L ih =>
    apply (Pi.basisFun ℂ (TensorWordIdx (G :: L))).ext; rintro ⟨a, b⟩
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorWordEquiv_cons_symm_single]
    have hop : (tensorWordMod hr t ht (G :: L)).opE i
          ((tensorCarrierEquiv _ _).symm
            ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht L).symm (Pi.single b 1))) =
        (tensorCarrierEquiv _ _).symm
          ((G.toSoEvenMod hr t ht).opE i ((minCarrierEquiv G hr t ht).symm (Pi.single a 1)) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht L).symm (Pi.single b 1)) +
          (tensorCarrierEquiv _ _).symm
            ((G.toSoEvenMod hr t ht).opKInv i
                ((minCarrierEquiv G hr t ht).symm (Pi.single a 1)) ⊗ₜ[ℂ]
              (tensorWordMod hr t ht L).opE i
                ((tensorWordEquiv hr t ht L).symm (Pi.single b 1))) := by
      change (TensorProduct.map ((G.toSoEvenMod hr t ht).opE i)
          (LinearMap.id : (tensorWordMod hr t ht L).carrier →ₗ[ℂ] _) +
        TensorProduct.map ((G.toSoEvenMod hr t ht).opKInv i)
          ((tensorWordMod hr t ht L).opE i))
          ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
            (tensorWordEquiv hr t ht L).symm (Pi.single b 1)) = _
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    rw [hop, tensorWordEquiv_cons_apply, map_add, tensorPairEquiv_apply_tmul,
      tensorPairEquiv_apply_tmul, LinearEquiv.apply_symm_apply]
    dsimp only [tensorWordOpEExt, instDecidableEqTensorWordIdx]
    rw [LinearMap.add_apply, kroneckerMap_eq, kroneckerMap_eq,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorPiEquiv_symm_single,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, ih,
      G.opKInvExt_eq_opKInv hr t ht i]
    rfl

lemma tensorWordOpFExt_eq_opF {r : ℕ} (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) (i : Fin r) :
    tensorWordOpFExt L t i =
      (tensorWordEquiv hr t ht L).toLinearMap ∘ₗ
        (tensorWordMod hr t ht L).opF i ∘ₗ
        (tensorWordEquiv hr t ht L).symm.toLinearMap := by
  induction L with
  | nil =>
    apply LinearMap.ext; intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change (0 : TensorWordIdx [] → ℂ) = tensorWordEquiv hr t ht [] 0
    simp
  | cons G L ih =>
    apply (Pi.basisFun ℂ (TensorWordIdx (G :: L))).ext; rintro ⟨a, b⟩
    rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorWordEquiv_cons_symm_single]
    have hop : (tensorWordMod hr t ht (G :: L)).opF i
          ((tensorCarrierEquiv _ _).symm
            ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
              (tensorWordEquiv hr t ht L).symm (Pi.single b 1))) =
        (tensorCarrierEquiv _ _).symm
          ((G.toSoEvenMod hr t ht).opF i ((minCarrierEquiv G hr t ht).symm (Pi.single a 1)) ⊗ₜ[ℂ]
              (tensorWordMod hr t ht L).opK i ((tensorWordEquiv hr t ht L).symm (Pi.single b 1))) +
          (tensorCarrierEquiv _ _).symm
            ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
              (tensorWordMod hr t ht L).opF i
                ((tensorWordEquiv hr t ht L).symm (Pi.single b 1))) := by
      change (TensorProduct.map ((G.toSoEvenMod hr t ht).opF i) ((tensorWordMod hr t ht L).opK i) +
        TensorProduct.map (LinearMap.id : (G.toSoEvenMod hr t ht).carrier →ₗ[ℂ] _)
          ((tensorWordMod hr t ht L).opF i))
          ((minCarrierEquiv G hr t ht).symm (Pi.single a 1) ⊗ₜ[ℂ]
            (tensorWordEquiv hr t ht L).symm (Pi.single b 1)) = _
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
      rfl
    rw [hop, tensorWordEquiv_cons_apply, map_add, tensorPairEquiv_apply_tmul,
      tensorPairEquiv_apply_tmul, LinearEquiv.apply_symm_apply]
    dsimp only [tensorWordOpFExt, instDecidableEqTensorWordIdx]
    rw [LinearMap.add_apply, kroneckerMap_eq, kroneckerMap_eq,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorPiEquiv_symm_single,
      TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply, ih,
      tensorWordOpKExt_eq_opK L hr t ht i]
    rfl

/-! ### Globally Continuous Right Partial Trace and Quantum Trace -/

/-- Coordinate-space right partial trace of an endomorphism on
`TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ`, defined globally for all `t : ℝ`. -/
noncomputable def rightPartialTracePiExt {r : ℕ} (L₁ L₂ : List (MinusculeRep r)) (t : ℝ)
    (F : (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ)) :
    (TensorWordIdx L₁ → ℂ) →ₗ[ℂ] (TensorWordIdx L₁ → ℂ) where
  toFun v p :=
    ∑ q : TensorWordIdx L₂,
      qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 *
        F (fun x ↦ if x.2 = q then v x.1 else 0) (p, q)
  map_add' u v := by
    funext p
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hfun : (fun x : TensorWordIdx L₁ × TensorWordIdx L₂ ↦
          if x.2 = q then u x.1 + v x.1 else 0) =
        (fun x ↦ if x.2 = q then u x.1 else 0) + (fun x ↦ if x.2 = q then v x.1 else 0) := by
      funext x; by_cases h : x.2 = q <;> simp [h]
    rw [hfun, map_add, Pi.add_apply, mul_add]
  map_smul' c v := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hfun : (fun x : TensorWordIdx L₁ × TensorWordIdx L₂ ↦
          if x.2 = q then c * v x.1 else 0) =
        c • (fun x ↦ if x.2 = q then v x.1 else 0) := by
      funext x; by_cases h : x.2 = q <;> simp [h]
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma rightPartialTracePiExt_single_apply {r : ℕ} (L₁ L₂ : List (MinusculeRep r)) (t : ℝ)
    (F : (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ))
    (a p : TensorWordIdx L₁) :
    rightPartialTracePiExt L₁ L₂ t F (Pi.single a 1) p =
      ∑ q : TensorWordIdx L₂,
        qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 *
          F (Pi.single (a, q) 1) (p, q) := by
  change ∑ q : TensorWordIdx L₂, _ = _
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hfun : (fun x : TensorWordIdx L₁ × TensorWordIdx L₂ ↦
        if x.2 = q then Pi.single (M := fun _ ↦ ℂ) a (1 : ℂ) x.1 else 0) =
      Pi.single (a, q) 1 := by
    funext ⟨x₁, x₂⟩
    by_cases h1 : x₁ = a <;> by_cases h2 : x₂ = q
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  rw [hfun]

lemma continuousPiFamily_rightPartialTracePiExt {r : ℕ} (L₁ L₂ : List (MinusculeRep r))
    {S : Set ℝ}
    {F : ℝ → (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ) →ₗ[ℂ]
      (TensorWordIdx L₁ × TensorWordIdx L₂ → ℂ)}
    (hF : ContinuousPiFamily S F) :
    ContinuousPiFamily S (fun t ↦ rightPartialTracePiExt L₁ L₂ t (F t)) := fun p a ↦ by
  have heq : (fun t ↦ rightPartialTracePiExt L₁ L₂ t (F t) (Pi.single a 1) p) =
      fun t ↦ ∑ q : TensorWordIdx L₂,
        qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 *
          F t (Pi.single (a, q) 1) (p, q) := by
    funext t; exact rightPartialTracePiExt_single_apply L₁ L₂ t (F t) a p
  rw [heq]
  exact continuousOn_finset_sum_ce fun q _ ↦
    (continuous_qZeta_zpow _).continuousOn.mul (hF (p, q) (a, q))

private lemma coevaluation_eq_sum_basis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) :
    coevaluation ℂ V 1 = ∑ j : ι, b j ⊗ₜ[ℂ] b.coord j := by
  classical
  rw [coevaluation_apply_one]
  let b₀ := Module.Basis.ofVectorSpace ℂ V
  have hcoord : ∀ j : ι, ∑ i : Module.Basis.ofVectorSpaceIndex ℂ V,
      b.repr (b₀ i) j • b₀.coord i = b.coord j := by
    intro j
    apply b₀.ext; intro k
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [b₀.repr_self, Finsupp.single_eq_same, mul_one]
    · intro i _ hik; rw [b₀.repr_self, Finsupp.single_eq_of_ne hik, mul_zero]
    · intro h; exact (h (Finset.mem_univ k)).elim
  calc ∑ i : Module.Basis.ofVectorSpaceIndex ℂ V, b₀ i ⊗ₜ[ℂ] b₀.coord i
      = ∑ i, (∑ j : ι, b.repr (b₀ i) j • b j) ⊗ₜ[ℂ] b₀.coord i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [b.sum_repr (b₀ i)]
    _ = ∑ i, ∑ j : ι, b j ⊗ₜ[ℂ] (b.repr (b₀ i) j • b₀.coord i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul _ _ _
    _ = ∑ j : ι, ∑ i, b j ⊗ₜ[ℂ] (b.repr (b₀ i) j • b₀.coord i) := Finset.sum_comm
    _ = ∑ j : ι, b j ⊗ₜ[ℂ] b.coord j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← TensorProduct.tmul_sum, hcoord j]

private lemma rightPartialTrace_eq {r : ℕ} {hr : 2 ≤ r} {t : ℝ} {ht : qDiff t ≠ 0}
    {X Y : SoEvenMod r hr t ht} (f : X ⊗ Y ⟶ X ⊗ Y) :
    SoEvenMod.rightPartialTrace f =
      (ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫ f ▷ Yᘁ ≫ (α_ X Y Yᘁ).hom ≫
        X ◁ ((TauCeti.pivotalIsoApp Y).hom ▷ Yᘁ ≫ ε_ Yᘁ Yᘁᘁ) ≫ (ρ_ X).hom := rfl

lemma rightPartialTracePiExt_eq {r : ℕ} (L₁ L₂ : List (MinusculeRep r))
    (hr : 2 ≤ r) (t : ℝ) (ht : qDiff t ≠ 0)
    (f : tensorWordMod hr t ht L₁ ⊗ tensorWordMod hr t ht L₂ ⟶
      tensorWordMod hr t ht L₁ ⊗ tensorWordMod hr t ht L₂) :
    rightPartialTracePiExt L₁ L₂ t (toWordPairMap f) =
      toWordMap (SoEvenMod.rightPartialTrace f) := by
  let X : SoEvenMod r hr t ht := tensorWordMod hr t ht L₁
  let Y : SoEvenMod r hr t ht := tensorWordMod hr t ht L₂
  let g : X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
    (tensorCarrierEquiv X Y).toLinearMap ∘ₗ f.toLinearMap ∘ₗ
      (tensorCarrierEquiv X Y).symm.toLinearMap
  let eX := tensorWordEquiv hr t ht L₁
  let eY := tensorWordEquiv hr t ht L₂
  let bX := (Pi.basisFun ℂ (TensorWordIdx L₁)).map eX.symm
  let bY := (Pi.basisFun ℂ (TensorWordIdx L₂)).map eY.symm
  have hK2 : ∀ q : TensorWordIdx L₂,
      Y.opK2Rho (bY q) =
        qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 • bY q := by
    intro q
    rw [SoEvenMod.opK2Rho_def]
    refine SoEvenMod.wtDiag_apply_of_wtProj Y _ ?_
    simpa [bY] using tensorWordEquiv_symm_wtProj hr t ht L₂ (tensorWordWt L₂ q) q
  have hcontract : ∀ (z : X.carrier ⊗[ℂ] Y.carrier) (ψ : Module.Dual ℂ Y.carrier),
      (TensorProduct.rid ℂ X.carrier)
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
          (contractLeft ℂ (Module.Dual ℂ Y.carrier) ∘ₗ
            TensorProduct.map ((Module.evalEquiv ℂ Y.carrier).toLinearMap ∘ₗ Y.opK2Rho)
              (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _))
          ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier))
            (z ⊗ₜ[ℂ] ψ))) =
      TensorProduct.rid ℂ X.carrier
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier) (ψ ∘ₗ Y.opK2Rho) z) := by
    intro z ψ
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, contractLeft_apply,
        Module.evalEquiv_apply, Module.Dual.eval_apply, TensorProduct.rid_tmul]
    | add u v ihu ihv =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, ihu, ihv]
  have hptr : ∀ x : X.carrier,
      (SoEvenMod.rightPartialTrace f).toLinearMap x =
        ∑ q : TensorWordIdx L₂,
          TensorProduct.rid ℂ X.carrier
            (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (bY.coord q ∘ₗ Y.opK2Rho)
              (g (x ⊗ₜ[ℂ] bY q))) := by
    intro x
    rw [rightPartialTrace_eq]
    simp only [SoEvenMod.comp_toLinearMap, SoEvenMod.rightUnitor_inv_toLinearMap,
      SoEvenMod.whiskerLeft_toLinearMap, SoEvenMod.coevaluation_toLinearMap,
      SoEvenMod.associator_inv_toLinearMap, SoEvenMod.whiskerRight_toLinearMap,
      SoEvenMod.associator_hom_toLinearMap, SoEvenMod.pivotalIsoApp_eq,
      SoEvenMod.pivotalIsoApp_hom_toLinearMap, SoEvenMod.evaluation_toLinearMap,
      SoEvenMod.rightUnitor_hom_toLinearMap]
    change (TensorProduct.rid ℂ X.carrier)
      (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
        (contractLeft ℂ (Module.Dual ℂ Y.carrier) ∘ₗ
          TensorProduct.map ((Module.evalEquiv ℂ Y.carrier).toLinearMap ∘ₗ Y.opK2Rho)
            (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _))
        ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier))
          (TensorProduct.map g (LinearMap.id : Module.Dual ℂ Y.carrier →ₗ[ℂ] _)
            ((TensorProduct.assoc ℂ X.carrier Y.carrier (Module.Dual ℂ Y.carrier)).symm
              (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
                (coevaluation ℂ Y.carrier) (x ⊗ₜ[ℂ] (1 : ℂ))))))) = _
    rw [TensorProduct.map_tmul, LinearMap.id_apply, coevaluation_eq_sum_basis bY,
      TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    exact hcontract (g (x ⊗ₜ[ℂ] bY q)) (bY.coord q)
  have hterm : ∀ (z : X.carrier ⊗[ℂ] Y.carrier) (q : TensorWordIdx L₂) (p : TensorWordIdx L₁),
      eX (TensorProduct.rid ℂ X.carrier
        (TensorProduct.map (LinearMap.id : X.carrier →ₗ[ℂ] _) (bY.coord q ∘ₗ Y.opK2Rho) z)) p =
      qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 *
        tensorPiEquiv (TensorProduct.congr eX eY z) (p, q) := by
    intro z q p
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      have hv : v = ∑ q' : TensorWordIdx L₂, eY v q' • bY q' := by
        have h1 : eY v = ∑ q' : TensorWordIdx L₂, eY v q' • Pi.single q' (1 : ℂ) := by
          funext q'; simp [Finset.sum_apply, Pi.single_apply]
        calc v = eY.symm (eY v) := (eY.symm_apply_apply v).symm
          _ = ∑ q', eY v q' • bY q' := by
            conv_lhs => rw [h1]
            rw [map_sum]
            refine Finset.sum_congr rfl fun q' _ ↦ ?_
            rw [map_smul]; simp [bY]
      have hqv : bY.coord q (Y.opK2Rho v) =
          qZeta t ^ soEvenInner4 (tensorWordWt L₂ q).1 (soEvenFourRho r).1 * eY v q := by
        conv_lhs => rw [hv]
        rw [map_sum, map_sum, Finset.sum_eq_single q]
        · rw [map_smul, hK2 q, map_smul, map_smul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
          ring
        · intro q' _ hq'
          rw [map_smul, hK2 q', map_smul, map_smul, Module.Basis.coord_apply,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hq'.symm, smul_eq_mul, smul_eq_mul,
            mul_zero, mul_zero]
        · intro h; exact (h (Finset.mem_univ q)).elim
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply, TensorProduct.rid_tmul,
        map_smul, Pi.smul_apply, smul_eq_mul, hqv, TensorProduct.congr_tmul,
        tensorPiEquiv_tmul_apply]
      ring
    | add u v ihu ihv =>
      simp only [map_add, Pi.add_apply, ihu, ihv, ← mul_add]
  apply (Pi.basisFun ℂ (TensorWordIdx L₁)).ext; intro a
  funext p
  simp only [Pi.basisFun_apply]
  rw [rightPartialTracePiExt_single_apply]
  simp only [toWordMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have hbXa : (tensorWordEquiv hr t ht L₁).symm (Pi.single a 1) = bX a := by simp [bX, eX]
  rw [hbXa]
  change _ = eX ((SoEvenMod.rightPartialTrace f).toLinearMap (bX a)) p
  rw [hptr (bX a), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hterm (g (bX a ⊗ₜ[ℂ] bY q)) q p]
  congr 1
  rw [toWordPairMap, toPairCoord, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, tensorPairEquiv_symm_single]
  simp only [tensorPairEquiv, LinearEquiv.trans_apply, g, bX, bY, eX, eY,
    Module.Basis.map_apply, Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rfl

/-- Globally continuous quantum trace of an endomorphism on `TensorWordIdx L → ℂ`. -/
noncomputable def rightTracePiExt {r : ℕ} (L : List (MinusculeRep r)) (t : ℝ)
    (F : (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)) : ℂ :=
  ∑ p : TensorWordIdx L,
    qZeta t ^ soEvenInner4 (tensorWordWt L p).1 (soEvenFourRho r).1 * F (Pi.single p 1) p

lemma continuousOn_rightTracePiExt {r : ℕ} (L : List (MinusculeRep r)) {S : Set ℝ}
    {F : ℝ → (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ)}
    (hF : ContinuousPiFamily S F) :
    ContinuousOn (fun t ↦ rightTracePiExt L t (F t)) S :=
  continuousOn_finset_sum_ce fun p _ ↦
    (continuous_qZeta_zpow _).continuousOn.mul (hF p p)

lemma rightTracePiExt_eq {r : ℕ} (L : List (MinusculeRep r)) (hr : 2 ≤ r) (t : ℝ)
    (ht : qDiff t ≠ 0) (f : tensorWordMod hr t ht L ⟶ tensorWordMod hr t ht L) :
    rightTracePiExt L t (toWordMap f) = SoEvenMod.unitScalar (TauCeti.rightTrace f) := by
  let X : SoEvenMod r hr t ht := tensorWordMod hr t ht L
  let eX := tensorWordEquiv hr t ht L
  let bX := (Pi.basisFun ℂ (TensorWordIdx L)).map eX.symm
  rw [SoEvenMod.rightTrace_apply_one f, LinearMap.trace_eq_matrix_trace ℂ bX]
  simp only [rightTracePiExt, Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hv : f.toLinearMap (bX p) = ∑ q : TensorWordIdx L, toWordMap f (Pi.single p 1) q • bX q := by
    have h1 : toWordMap f (Pi.single p 1) =
        ∑ q : TensorWordIdx L, toWordMap f (Pi.single p 1) q • Pi.single q (1 : ℂ) := by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    calc f.toLinearMap (bX p)
        = eX.symm (toWordMap f (Pi.single p 1)) := by simp [toWordMap, bX, eX]
      _ = ∑ q, toWordMap f (Pi.single p 1) q • bX q := by
        conv_lhs => rw [h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul]; simp [bX]
  have hK2 : ∀ q : TensorWordIdx L,
      X.opK2Rho (bX q) =
        qZeta t ^ soEvenInner4 (tensorWordWt L q).1 (soEvenFourRho r).1 • bX q := by
    intro q
    rw [SoEvenMod.opK2Rho_def]
    refine SoEvenMod.wtDiag_apply_of_wtProj X _ ?_
    simpa [bX] using tensorWordEquiv_symm_wtProj hr t ht L (tensorWordWt L q) q
  change qZeta t ^ soEvenInner4 (tensorWordWt L p).1 (soEvenFourRho r).1 *
      toWordMap f (Pi.single p 1) p = bX.repr (X.opK2Rho (f.toLinearMap (bX p))) p
  rw [hv, map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · rw [map_smul, hK2 p, map_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  · intro q _ hqp
    rw [map_smul, hK2 q, map_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.single_eq_of_ne hqp.symm, smul_eq_mul, smul_eq_mul,
      mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ p)).elim

end CategoryTheory
