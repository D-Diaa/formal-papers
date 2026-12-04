/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import TauCeti.CategoryTheory.Monoidal.Mono
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple

/-!
# Simplicity of the Tensor Unit and Exact Additivity of Categorical Traces

In a rigid monoidal abelian category `C` whose tensor product is additive in each variable, left
and right tensoring preserve all limits, colimits, and short exact sequences, and right-dualization
carries short exact sequences contravariantly to short exact sequences. Building on these exactness
properties, this file proves two foundational theorems of Deligne for rigid monoidal abelian
categories:

1. **Splitting of unit subobjects and simplicity of the monoidal unit**: every monomorphism
   `i : U ⟶ 𝟙_ C` into the monoidal unit satisfies `IsIso (i ≫ iᘁ)` and is therefore a split
   monomorphism; when `C` is `k`-linear over a field `k` and `algebraMap k (End (𝟙_ C))` is
   bijective, `𝟙_ C` is automatically simple and `X ⊗ Y` is nonzero whenever `X` and `Y` are
   nonzero.
2. **Exact additivity of categorical traces and dimensions**: in a pivotal (respectively spherical,
   respectively symmetric) rigid monoidal abelian category, the right and left categorical traces
   (and hence the pivotal, spherical, and symmetric quantum dimensions) are additive across any
   short exact sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0` equipped with compatible endomorphisms, proved via
   Deligne's intermediate kernel filtration on `Y ⊗ Yᘁ` without assuming projectivity of `𝟙_ C`.

## Main declarations

* `CategoryTheory.epi_whiskerLeft`, `CategoryTheory.epi_whiskerRight`: whiskering preserves
  epimorphisms whenever the corresponding tensoring functor preserves epimorphisms.
* `CategoryTheory.preservesLimits_tensorLeft`, `CategoryTheory.preservesColimits_tensorLeft`,
  `CategoryTheory.preservesFiniteLimits_tensorLeft`,
  `CategoryTheory.preservesFiniteColimits_tensorLeft`,
  `CategoryTheory.preservesLimits_tensorRight`, `CategoryTheory.preservesColimits_tensorRight`,
  `CategoryTheory.preservesFiniteLimits_tensorRight`,
  `CategoryTheory.preservesFiniteColimits_tensorRight`: left and right tensoring in a rigid
  monoidal category preserve all limits and colimits.
* `CategoryTheory.ShortComplex.ShortExact.map_tensorLeft`,
  `CategoryTheory.ShortComplex.ShortExact.map_tensorRight`: left and right tensoring in a rigid
  monoidal abelian category preserve short exact sequences.
* `CategoryTheory.ShortComplex.rightDual`, `CategoryTheory.ShortComplex.ShortExact.rightDual`:
  contravariant exactness of right-dualization on short exact sequences (reusing
  `PaperLib.CategoryTheory.mono_rightAdjointMate_of_epi` and
  `PaperLib.CategoryTheory.epi_rightAdjointMate_of_mono` from
  `PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal`).
* `CategoryTheory.isIso_comp_rightAdjointMate_of_mono_tensorUnit`,
  `CategoryTheory.isSplitMono_of_mono_tensorUnit`: every subobject inclusion `i : U ⟶ 𝟙_ C` into
  the monoidal unit satisfies `IsIso (i ≫ iᘁ)` and splits.
* `CategoryTheory.simple_tensorUnit_of_bijective_algebraMap`,
  `CategoryTheory.not_isZero_tensorObj_of_bijective_algebraMap`: bijectivity of
  `algebraMap k (End (𝟙_ C))` over a field `k` implies simplicity of `𝟙_ C` and nonvanishing of
  tensor products of nonzero objects.
* `CategoryTheory.rightTrace_shortExact`, `CategoryTheory.leftTrace_shortExact`,
  `CategoryTheory.rightDim_shortExact`, `CategoryTheory.leftDim_shortExact`,
  `CategoryTheory.trace_shortExact`, `CategoryTheory.quantumDim_shortExact`,
  `CategoryTheory.trace_shortExact_of_symmetric`,
  `CategoryTheory.quantumDim_shortExact_of_symmetric`:
  additivity of categorical traces and dimensions across short exact sequences.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory ExactPairing

universe v u w

/-! ### 1. Exactness of Tensoring and Right-Dualization in Rigid Abelian Categories -/

namespace CategoryTheory

section WhiskerEpi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y Z : C}

/-- Left whiskering preserves epimorphisms whenever `tensorLeft X` preserves epimorphisms. -/
instance epi_whiskerLeft (X : C) (f : Y ⟶ Z) [(tensorLeft X).PreservesEpimorphisms] [Epi f] :
    Epi (X ◁ f) :=
  (tensorLeft X).map_epi f

/-- Right whiskering preserves epimorphisms whenever `tensorRight X` preserves epimorphisms. -/
instance epi_whiskerRight (f : Y ⟶ Z) (X : C) [(tensorRight X).PreservesEpimorphisms] [Epi f] :
    Epi (f ▷ X) :=
  (tensorRight X).map_epi f

end WhiskerEpi

section RigidLimitsColimits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] (W : C)

/-- In a rigid monoidal category, `tensorLeft W` preserves all small limits. -/
theorem preservesLimits_tensorLeft : PreservesLimits (tensorLeft W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorLeft W` preserves all small colimits. -/
theorem preservesColimits_tensorLeft : PreservesColimits (tensorLeft W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorLeft W` preserves all finite limits. -/
theorem preservesFiniteLimits_tensorLeft : PreservesFiniteLimits (tensorLeft W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorLeft W` preserves all finite colimits. -/
theorem preservesFiniteColimits_tensorLeft : PreservesFiniteColimits (tensorLeft W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorRight W` preserves all small limits. -/
theorem preservesLimits_tensorRight : PreservesLimits (tensorRight W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorRight W` preserves all small colimits. -/
theorem preservesColimits_tensorRight : PreservesColimits (tensorRight W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorRight W` preserves all finite limits. -/
theorem preservesFiniteLimits_tensorRight : PreservesFiniteLimits (tensorRight W) :=
  inferInstance

/-- In a rigid monoidal category, `tensorRight W` preserves all finite colimits. -/
theorem preservesFiniteColimits_tensorRight : PreservesFiniteColimits (tensorRight W) :=
  inferInstance

end RigidLimitsColimits

namespace ShortComplex

section RightDualDef

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

/-- Contravariant right-dual short complex `0 ⟶ S.X₃ᘁ -S.gᘁ→ S.X₂ᘁ -S.fᘁ→ S.X₁ᘁ ⟶ 0` attached to a
short complex `S` in a right-rigid monoidal preadditive category. -/
@[expose] noncomputable def rightDual (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (S.gᘁ) (S.fᘁ)
    (by rw [← comp_rightAdjointMate, S.zero, TauCeti.rightAdjointMate_zero])

/-- Unfolding formula for `ShortComplex.rightDual`. -/
theorem rightDual_def (S : ShortComplex C) :
    S.rightDual =
      ShortComplex.mk (S.gᘁ) (S.fᘁ)
        (by rw [← comp_rightAdjointMate, S.zero, TauCeti.rightAdjointMate_zero]) :=
  (rfl)

@[simp, grind =]
theorem rightDual_X₁ (S : ShortComplex C) : S.rightDual.X₁ = S.X₃ᘁ :=
  (rfl)

@[simp, grind =]
theorem rightDual_X₂ (S : ShortComplex C) : S.rightDual.X₂ = S.X₂ᘁ :=
  (rfl)

@[simp, grind =]
theorem rightDual_X₃ (S : ShortComplex C) : S.rightDual.X₃ = S.X₁ᘁ :=
  (rfl)

@[simp, grind =]
theorem rightDual_f (S : ShortComplex C) : S.rightDual.f = S.gᘁ :=
  (rfl)

@[simp, grind =]
theorem rightDual_g (S : ShortComplex C) : S.rightDual.g = S.fᘁ :=
  (rfl)

end RightDualDef

section RigidAbelianExactness

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C]

/-- In a rigid monoidal abelian category with additive tensor product, left tensoring by `W`
preserves short exact sequences. -/
theorem ShortExact.map_tensorLeft {S : ShortComplex C} (hS : S.ShortExact) (W : C) :
    (S.map (tensorLeft W)).ShortExact :=
  hS.map_of_exact (tensorLeft W)

/-- In a rigid monoidal abelian category with additive tensor product, right tensoring by `W`
preserves short exact sequences. -/
theorem ShortExact.map_tensorRight {S : ShortComplex C} (hS : S.ShortExact) (W : C) :
    (S.map (tensorRight W)).ShortExact :=
  hS.map_of_exact (tensorRight W)

/-- In a rigid monoidal abelian category with additive tensor product, right-dualization sends
every short exact sequence `0 ⟶ X -f→ Y -g→ Z ⟶ 0` to a short exact sequence
`0 ⟶ Zᘁ -gᘁ→ Yᘁ -fᘁ→ Xᘁ ⟶ 0`. -/
theorem ShortExact.rightDual {S : ShortComplex C} (hS : S.ShortExact) :
    S.rightDual.ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hmono : Mono S.rightDual.f := PaperLib.CategoryTheory.mono_rightAdjointMate_of_epi S.g
  have hepi : Epi S.rightDual.g := PaperLib.CategoryTheory.epi_rightAdjointMate_of_mono S.f
  have hk : IsLimit (KernelFork.ofι S.rightDual.f S.rightDual.zero) :=
    KernelFork.IsLimit.ofι' S.rightDual.f S.rightDual.zero fun {W} k hk ↦ by
      let k' : W ⟶ S.X₂ᘁ := k
      have hk' : S.f ≫ leftAdjointMate k' = 0 := by
        apply rightAdjointMate_injective
        rw [comp_rightAdjointMate, rightAdjointMate_leftAdjointMate,
          TauCeti.rightAdjointMate_zero]
        exact hk
      let d : S.X₃ ⟶ ᘁW := hS.gIsCokernel.desc (CokernelCofork.ofπ (leftAdjointMate k') hk')
      have hd : S.g ≫ d = leftAdjointMate k' :=
        hS.gIsCokernel.fac (CokernelCofork.ofπ (leftAdjointMate k') hk') WalkingParallelPair.one
      refine ⟨(dᘁ : W ⟶ S.X₃ᘁ), ?_⟩
      change dᘁ ≫ S.gᘁ = k'
      rw [← comp_rightAdjointMate, hd, rightAdjointMate_leftAdjointMate]
  exact ShortExact.mk' (S.rightDual.exact_of_f_is_kernel hk) hmono hepi

end RigidAbelianExactness

end ShortComplex

/-! ### 2. Splitting of Unit Subobjects and Simplicity of the Monoidal Unit -/

section UnitSplitting

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C]

/-- Orthogonality through `𝟙_ C` (left whiskering): if a monomorphism `a : A ⟶ 𝟙_ C` and a
morphism `b : 𝟙_ C ⟶ B` satisfy `a ≫ b = 0`, then `A ◁ b = 0`. -/
private theorem whiskerLeft_eq_zero_of_comp_unit_eq_zero {A B : C} (a : A ⟶ 𝟙_ C) [Mono a]
    (b : 𝟙_ C ⟶ B) (hab : a ≫ b = 0) : A ◁ b = 0 := by
  apply (cancel_mono (a ▷ B)).mp
  rw [zero_comp, whisker_exchange a b]
  have ha : a ▷ 𝟙_ C = (ρ_ A).hom ≫ a ≫ (ρ_ (𝟙_ C)).inv :=
    (cancel_mono (ρ_ (𝟙_ C)).hom).mp (by simp)
  have hb : 𝟙_ C ◁ b = (λ_ (𝟙_ C)).hom ≫ b ≫ (λ_ B).inv :=
    (cancel_mono (λ_ B).hom).mp (by simp)
  rw [ha, hb, unitors_equal]
  simp [Category.assoc, reassoc_of% hab]

/-- Orthogonality through `𝟙_ C`: if `a : A ⟶ 𝟙_ C` is a monomorphism, `b : 𝟙_ C ⟶ B` is an
epimorphism, and `a ≫ b = 0`, then `IsZero (A ⊗ B)`. -/
private theorem isZero_tensorObj_of_comp_unit_eq_zero {A B : C} (a : A ⟶ 𝟙_ C) [Mono a]
    (b : 𝟙_ C ⟶ B) [Epi b] (hab : a ≫ b = 0) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (A ◁ b)).mp
  rw [whiskerLeft_eq_zero_of_comp_unit_eq_zero a b hab, zero_comp, zero_comp]

/-- Mirror orthogonality through `𝟙_ C` (right whiskering): if `a : A ⟶ 𝟙_ C` is a monomorphism,
`b : 𝟙_ C ⟶ B` is a morphism, and `a ≫ b = 0`, then `b ▷ A = 0`. -/
private theorem whiskerRight_eq_zero_of_comp_unit_eq_zero {A B : C} (a : A ⟶ 𝟙_ C) [Mono a]
    (b : 𝟙_ C ⟶ B) (hab : a ≫ b = 0) : b ▷ A = 0 := by
  apply (cancel_mono (B ◁ a)).mp
  rw [zero_comp, ← whisker_exchange b a]
  have ha : 𝟙_ C ◁ a = (λ_ A).hom ≫ a ≫ (λ_ (𝟙_ C)).inv :=
    (cancel_mono (λ_ (𝟙_ C)).hom).mp (by simp)
  have hb : b ▷ 𝟙_ C = (ρ_ (𝟙_ C)).hom ≫ b ≫ (ρ_ B).inv :=
    (cancel_mono (ρ_ B).hom).mp (by simp)
  rw [ha, hb, unitors_inv_equal]
  simp [Category.assoc, reassoc_of% hab]

/-- Mirror orthogonality through `𝟙_ C`: if `a : A ⟶ 𝟙_ C` is a monomorphism, `b : 𝟙_ C ⟶ B` is an
epimorphism, and `a ≫ b = 0`, then `IsZero (B ⊗ A)`. -/
private theorem isZero_tensorObj_swap_of_comp_unit_eq_zero {A B : C} (a : A ⟶ 𝟙_ C) [Mono a]
    (b : 𝟙_ C ⟶ B) [Epi b] (hab : a ≫ b = 0) : IsZero (B ⊗ A) := by
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (b ▷ A)).mp
  rw [whiskerRight_eq_zero_of_comp_unit_eq_zero a b hab, zero_comp, zero_comp]

/-- **Deligne's unit-subobject theorem**: in a rigid monoidal abelian category with additive tensor
product, for every monomorphism `i : U ⟶ 𝟙_ C` into the monoidal unit, the composite
`i ≫ iᘁ : U ⟶ Uᘁ` with its right adjoint mate `iᘁ : 𝟙_ C ⟶ Uᘁ` is an isomorphism. -/
theorem isIso_comp_rightAdjointMate_of_mono_tensorUnit {U : C} (i : U ⟶ 𝟙_ C) [Mono i] :
    IsIso (i ≫ (iᘁ : 𝟙_ C ⟶ Uᘁ)) := by
  let ψ : 𝟙_ C ⟶ Uᘁ := iᘁ
  have hψ_epi : Epi ψ := ⟨fun {W} u₁ u₂ hu ↦ by
    have hcoev : η_ U Uᘁ ≫ U ◁ u₁ = η_ U Uᘁ ≫ U ◁ u₂ := by
      apply (cancel_mono (i ▷ W)).mp
      rw [Category.assoc, whisker_exchange i u₁, ← Category.assoc,
        ← coevaluation_comp_rightAdjointMate i, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, hu, MonoidalCategory.whiskerLeft_comp,
        ← Category.assoc, coevaluation_comp_rightAdjointMate i, Category.assoc,
        ← whisker_exchange i u₂, ← Category.assoc]
    have hcontract (u : Uᘁ ⟶ W) :
        (ρ_ Uᘁ).inv ≫ Uᘁ ◁ (η_ U Uᘁ ≫ U ◁ u) ≫ (α_ Uᘁ U W).inv ≫ ε_ U Uᘁ ▷ W ≫
          (λ_ W).hom = u := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      calc
        (ρ_ Uᘁ).inv ≫ Uᘁ ◁ η_ U Uᘁ ≫ Uᘁ ◁ U ◁ u ≫
            (α_ Uᘁ U W).inv ≫ ε_ U Uᘁ ▷ W ≫ (λ_ W).hom
          = (ρ_ Uᘁ).inv ≫ (Uᘁ ◁ η_ U Uᘁ ≫ (α_ Uᘁ U Uᘁ).inv ≫ ε_ U Uᘁ ▷ Uᘁ) ≫
              𝟙_ C ◁ u ≫ (λ_ W).hom := by
            simp only [Category.assoc, associator_inv_naturality_right_assoc,
              whisker_exchange_assoc]
        _ = (ρ_ Uᘁ).inv ≫ ((ρ_ Uᘁ).hom ≫ (λ_ Uᘁ).inv) ≫ (λ_ Uᘁ).hom ≫ u := by
            rw [ExactPairing.coevaluation_evaluation, leftUnitor_naturality]
        _ = u := by simp
    calc
      u₁ = (ρ_ Uᘁ).inv ≫ Uᘁ ◁ (η_ U Uᘁ ≫ U ◁ u₁) ≫ (α_ Uᘁ U W).inv ≫ ε_ U Uᘁ ▷ W ≫
            (λ_ W).hom := (hcontract u₁).symm
      _ = (ρ_ Uᘁ).inv ≫ Uᘁ ◁ (η_ U Uᘁ ≫ U ◁ u₂) ≫ (α_ Uᘁ U W).inv ≫ ε_ U Uᘁ ▷ W ≫
            (λ_ W).hom := by rw [hcoev]
      _ = u₂ := hcontract u₂⟩
  let π : 𝟙_ C ⟶ cokernel i := cokernel.π i
  let S₁ : ShortComplex C := ShortComplex.mk i π (cokernel.condition i)
  have hS₁ : S₁.ShortExact := { exact := ShortComplex.exact_cokernel i }
  let κ : kernel ψ ⟶ 𝟙_ C := kernel.ι ψ
  let S₂ : ShortComplex C := ShortComplex.mk κ ψ (kernel.condition ψ)
  have hS₂ : S₂.ShortExact := { exact := ShortComplex.exact_kernel ψ }
  -- Step 1: `i ▷ U`, `ψ ▷ U`, `i ▷ Uᘁ`, and `ψ ▷ Uᘁ` are all isomorphisms.
  have hiso_iU : IsIso (i ▷ U) :=
    (hS₁.map_tensorRight U).isIso_f_iff.mpr
      (isZero_tensorObj_swap_of_comp_unit_eq_zero i π (cokernel.condition i))
  have hiso_ψU : IsIso (ψ ▷ U) := by
    have hκU : κ ▷ U = 0 := by
      have hmate : ψ ▷ U ≫ ε_ U Uᘁ = 𝟙_ C ◁ i ≫ ε_ (𝟙_ C) (𝟙_ C) :=
        rightAdjointMate_comp_evaluation i
      have hev : (κ ▷ U) ≫ (𝟙_ C ◁ i) ≫ ε_ (𝟙_ C) (𝟙_ C) = 0 := by
        rw [← hmate, ← comp_whiskerRight_assoc, kernel.condition ψ,
          MonoidalPreadditive.zero_whiskerRight, zero_comp]
      rw [TauCeti.ExactPairing.unit_evaluation] at hev
      have h1 : (κ ▷ U) ≫ (𝟙_ C ◁ i) = 0 := by
        simpa using (cancel_mono (ρ_ (𝟙_ C)).hom).mp (by simpa [Category.assoc] using hev)
      exact (cancel_mono (𝟙_ C ◁ i)).mp (by simpa using h1)
    have hzero_κU : IsZero (kernel ψ ⊗ U) := by
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_mono (κ ▷ U)).mp (by simp [hκU])
    exact (hS₂.map_tensorRight U).isIso_g_iff.mpr hzero_κU
  have hiso_iUdual : IsIso (i ▷ Uᘁ) := by
    have hπUdual : π ▷ Uᘁ = 0 := by
      have hmate' : η_ (𝟙_ C) (𝟙_ C) ≫ 𝟙_ C ◁ ψ = η_ U Uᘁ ≫ i ▷ Uᘁ :=
        coevaluation_comp_rightAdjointMate i
      have hcoev : (η_ (𝟙_ C) (𝟙_ C) ≫ (𝟙_ C ◁ ψ)) ≫ (π ▷ Uᘁ) = 0 := by
        rw [hmate', Category.assoc, ← comp_whiskerRight, cokernel.condition i,
          MonoidalPreadditive.zero_whiskerRight, comp_zero]
      have hl : η_ (𝟙_ C) (𝟙_ C) ≫ (𝟙_ C ◁ ψ) = ψ ≫ (λ_ Uᘁ).inv := by
        rw [TauCeti.ExactPairing.unit_coevaluation, ← unitors_inv_equal, Iso.inv_comp_eq,
          ← Category.assoc, Iso.eq_comp_inv]
        exact leftUnitor_naturality ψ
      rw [hl, Category.assoc] at hcoev
      have h1 : (λ_ Uᘁ).inv ≫ (π ▷ Uᘁ) = 0 := (cancel_epi ψ).mp (by simpa using hcoev)
      exact (cancel_epi (λ_ Uᘁ).inv).mp (by simpa using h1)
    have hzero_πUdual : IsZero (cokernel i ⊗ Uᘁ) := by
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_epi (π ▷ Uᘁ)).mp (by simp [hπUdual])
    exact (hS₁.map_tensorRight Uᘁ).isIso_f_iff.mpr hzero_πUdual
  have hiso_ψUdual : IsIso (ψ ▷ Uᘁ) :=
    (hS₂.map_tensorRight Uᘁ).isIso_g_iff.mpr
      (isZero_tensorObj_of_comp_unit_eq_zero κ ψ (kernel.condition ψ))
  -- Step 2: `f := i ≫ ψ` satisfies `IsIso (f ▷ U)` and `IsIso (f ▷ Uᘁ)`, hence is mono and epi.
  let f : U ⟶ Uᘁ := i ≫ ψ
  have hiso_fU : IsIso (f ▷ U) := by
    change IsIso ((i ≫ ψ) ▷ U)
    rw [comp_whiskerRight]
    infer_instance
  have hiso_fUdual : IsIso (f ▷ Uᘁ) := by
    change IsIso ((i ≫ ψ) ▷ Uᘁ)
    rw [comp_whiskerRight]
    infer_instance
  have hmono_f : Mono f := by
    let n : kernel f ⟶ U := kernel.ι f
    have hnU : n ▷ U = 0 := by
      apply (cancel_mono (f ▷ U)).mp
      rw [← comp_whiskerRight, kernel.condition f, MonoidalPreadditive.zero_whiskerRight,
        zero_comp]
    have hzero_nU : IsZero (kernel f ⊗ U) := by
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_mono (n ▷ U)).mp (by simp [hnU])
    have hiso_ni : IsIso (kernel f ◁ i) :=
      (hS₁.map_tensorLeft (kernel f)).isIso_f_iff.mpr
        (isZero_tensorObj_of_comp_unit_eq_zero (n ≫ i) π
          (by rw [Category.assoc, cokernel.condition i, comp_zero]))
    have hzero_ker : IsZero (kernel f) :=
      (hzero_nU.of_iso (asIso (kernel f ◁ i)).symm).of_iso (ρ_ (kernel f)).symm
    exact Preadditive.mono_of_kernel_zero (hzero_ker.eq_of_src n 0)
  have hepi_f : Epi f := by
    let p : Uᘁ ⟶ cokernel f := cokernel.π f
    have hpUdual : p ▷ Uᘁ = 0 := by
      apply (cancel_epi (f ▷ Uᘁ)).mp
      rw [← comp_whiskerRight, cokernel.condition f, MonoidalPreadditive.zero_whiskerRight,
        comp_zero]
    have hzero_pUdual : IsZero (cokernel f ⊗ Uᘁ) := by
      rw [IsZero.iff_id_eq_zero]
      exact (cancel_epi (p ▷ Uᘁ)).mp (by simp [hpUdual])
    have hiso_pψ : IsIso (cokernel f ◁ ψ) :=
      (hS₂.map_tensorLeft (cokernel f)).isIso_g_iff.mpr
        (isZero_tensorObj_swap_of_comp_unit_eq_zero κ (ψ ≫ p)
          (by rw [← Category.assoc, kernel.condition ψ, zero_comp]))
    have hzero_coker : IsZero (cokernel f) :=
      (hzero_pUdual.of_iso (asIso (cokernel f ◁ ψ))).of_iso (ρ_ (cokernel f)).symm
    exact Preadditive.epi_of_cokernel_zero (hzero_coker.eq_of_tgt p 0)
  exact isIso_of_mono_of_epi f

/-- Every monomorphism `i : U ⟶ 𝟙_ C` into the monoidal unit of a rigid monoidal abelian category
with additive tensor product is a split monomorphism. -/
theorem isSplitMono_of_mono_tensorUnit {U : C} (i : U ⟶ 𝟙_ C) [Mono i] : IsSplitMono i := by
  let g : U ⟶ Uᘁ := i ≫ (iᘁ : 𝟙_ C ⟶ Uᘁ)
  have : IsIso g := isIso_comp_rightAdjointMate_of_mono_tensorUnit i
  exact IsSplitMono.mk' ⟨(iᘁ : 𝟙_ C ⟶ Uᘁ) ≫ inv g, by rw [← Category.assoc, IsIso.hom_inv_id g]⟩

end UnitSplitting

section SimpleTensorUnit

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

/-- Over a field `k`, if `C` is a `k`-linear rigid monoidal abelian category with additive tensor
product and `algebraMap k (End (𝟙_ C))` is bijective, then the monoidal unit `𝟙_ C` is a simple
object. -/
theorem simple_tensorUnit_of_bijective_algebraMap
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) : Simple (𝟙_ C) where
  mono_isIso_iff_nonzero {U} i _ := by
    refine ⟨fun _ hi0 ↦ ?_, fun hi0 ↦ ?_⟩
    · have hid0 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 :=
        ((IsIso.inv_hom_id i).symm.trans (congrArg (inv i ≫ ·) hi0)).trans comp_zero
      have h10 : (1 : k) = 0 := hbij.injective <| by
        ext
        simp [Algebra.algebraMap_eq_smul_one, hid0]
      exact one_ne_zero h10
    · have hsplit : IsSplitMono i := isSplitMono_of_mono_tensorUnit i
      let r : 𝟙_ C ⟶ U := retraction i
      let e : End (𝟙_ C) := End.of (r ≫ i)
      have he_idem : e * e = e := by
        ext
        simp [e, r]
      obtain ⟨c, hc⟩ := hbij.surjective e
      have hc_idem : c * c = c := hbij.injective <| by
        rw [map_mul, hc, he_idem]
      by_cases hc0 : c = 0
      · exfalso
        have hri : r ≫ i = 0 := by
          have h0 := congrArg End.asHom hc.symm
          simpa [e, hc0] using h0
        have hi_eq : i = 0 := by
          calc
            i = (i ≫ r) ≫ i := by simp [r]
            _ = i ≫ (r ≫ i) := Category.assoc i r i
            _ = 0 := by rw [hri, comp_zero]
        exact hi0 hi_eq
      · have hc1 : c = 1 := mul_left_cancel₀ hc0 (hc_idem.trans (mul_one c).symm)
        have hri : r ≫ i = 𝟙 (𝟙_ C) := by
          have h1 := congrArg End.asHom hc.symm
          simpa [e, hc1] using h1
        exact ⟨⟨r, IsSplitMono.id i, hri⟩⟩

/-- Over a field `k`, if `C` is a `k`-linear rigid monoidal abelian category with additive tensor
product and `algebraMap k (End (𝟙_ C))` is bijective, then the tensor product `X ⊗ Y` of any two
nonzero objects `X, Y : C` is nonzero. -/
theorem not_isZero_tensorObj_of_bijective_algebraMap
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) {X Y : C}
    (hX : ¬ IsZero X) (hY : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  have : Simple (𝟙_ C) := simple_tensorUnit_of_bijective_algebraMap hbij
  exact TauCeti.not_isZero_tensorObj hX hY

end SimpleTensorUnit

end CategoryTheory

/-! ### 3. Additivity of Categorical Traces and Dimensions on Short Exact Sequences -/

namespace CategoryTheory

open TauCeti

section PivotalShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C]

/-- **Additivity of the right pivotal trace across short exact sequences**: for any short exact
sequence `0 ⟶ S.X₁ -S.f→ S.X₂ -S.g→ S.X₃ ⟶ 0` in a pivotal rigid monoidal abelian category with
additive tensor product and endomorphisms `f₁, f₂, f₃` satisfying `S.f ≫ f₂ = f₁ ≫ S.f` and
`S.g ≫ f₃ = f₂ ≫ S.g`, one has `rightTrace f₂ = rightTrace f₁ + rightTrace f₃`. -/
theorem rightTrace_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (f₁ : S.X₁ ⟶ S.X₁) (f₂ : S.X₂ ⟶ S.X₂) (f₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ f₂ = f₁ ≫ S.f) (h₂₃ : S.g ≫ f₃ = f₂ ≫ S.g) :
    rightTrace f₂ = rightTrace f₁ + rightTrace f₃ := by
  have := hS.mono_f
  have := hS.epi_g
  have hSdual := hS.rightDual
  let i : S.X₁ ⟶ S.X₂ := S.f
  let p : S.X₂ ⟶ S.X₃ := S.g
  have : Mono (pᘁ) := PaperLib.CategoryTheory.mono_rightAdjointMate_of_epi p
  have : Epi (iᘁ) := PaperLib.CategoryTheory.epi_rightAdjointMate_of_mono i
  -- Intermediate kernel `F = kernel q` where `q = (p ▷ Yᘁ) ≫ (Z ◁ iᘁ) : Y ⊗ Yᘁ ⟶ Z ⊗ Xᘁ`.
  let q : S.X₂ ⊗ S.X₂ᘁ ⟶ S.X₃ ⊗ S.X₁ᘁ := (p ▷ S.X₂ᘁ) ≫ (S.X₃ ◁ iᘁ)
  have hq_alt : q = (S.X₂ ◁ iᘁ) ≫ (p ▷ S.X₁ᘁ) := (whisker_exchange p (iᘁ)).symm
  let F : C := kernel q
  let ι : F ⟶ S.X₂ ⊗ S.X₂ᘁ := kernel.ι q
  -- (a) Coevaluation lift `η_F : 𝟙_ C ⟶ F`.
  have hη_cond : η_ S.X₂ S.X₂ᘁ ≫ q = 0 := by
    dsimp only [q]
    rw [← Category.assoc, ← coevaluation_comp_rightAdjointMate p, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate, S.zero,
      TauCeti.rightAdjointMate_zero, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
  let ηF : 𝟙_ C ⟶ F := kernel.lift q (η_ S.X₂ S.X₂ᘁ) hη_cond
  have hηF_ι : ηF ≫ ι = η_ S.X₂ S.X₂ᘁ := kernel.lift_ι q _ hη_cond
  -- (b) Restricted endomorphism `f_F : F ⟶ F`.
  have hf_cond : (ι ≫ (f₂ ▷ S.X₂ᘁ)) ≫ q = 0 := by
    calc
      (ι ≫ (f₂ ▷ S.X₂ᘁ)) ≫ (p ▷ S.X₂ᘁ) ≫ (S.X₃ ◁ iᘁ)
        = ι ≫ ((f₂ ≫ p) ▷ S.X₂ᘁ) ≫ (S.X₃ ◁ iᘁ) := by
          rw [Category.assoc, ← comp_whiskerRight_assoc]
      _ = ι ≫ ((p ≫ f₃) ▷ S.X₂ᘁ) ≫ (S.X₃ ◁ iᘁ) := by rw [← h₂₃]
      _ = (ι ≫ q) ≫ (f₃ ▷ S.X₁ᘁ) := by
          dsimp only [q]
          rw [comp_whiskerRight_assoc, ← whisker_exchange f₃ (iᘁ)]
          simp only [Category.assoc]
      _ = 0 := by rw [kernel.condition q, zero_comp]
  let fF : F ⟶ F := kernel.lift q (ι ≫ (f₂ ▷ S.X₂ᘁ)) hf_cond
  have hfF_ι : fF ≫ ι = ι ≫ (f₂ ▷ S.X₂ᘁ) := kernel.lift_ι q _ hf_cond
  -- (c) Inclusions `κX : X ⊗ Yᘁ ⟶ F` and `κZ : Y ⊗ Zᘁ ⟶ F`.
  have hκX_cond : (i ▷ S.X₂ᘁ) ≫ q = 0 := by
    dsimp only [q]
    rw [← comp_whiskerRight_assoc, S.zero, MonoidalPreadditive.zero_whiskerRight, zero_comp]
  let κX : S.X₁ ⊗ S.X₂ᘁ ⟶ F := kernel.lift q (i ▷ S.X₂ᘁ) hκX_cond
  have hκX_ι : κX ≫ ι = i ▷ S.X₂ᘁ := kernel.lift_ι q _ hκX_cond
  have hmono_κX : Mono κX := mono_of_mono_fac hκX_ι
  have hκZ_cond : (S.X₂ ◁ pᘁ) ≫ q = 0 := by
    rw [hq_alt, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate, S.zero,
      TauCeti.rightAdjointMate_zero, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  let κZ : S.X₂ ⊗ S.X₃ᘁ ⟶ F := kernel.lift q (S.X₂ ◁ pᘁ) hκZ_cond
  have hκZ_ι : κZ ≫ ι = S.X₂ ◁ pᘁ := kernel.lift_ι q _ hκZ_cond
  -- (d) Projections `πX : F ⟶ X ⊗ Xᘁ` and `πZ : F ⟶ Z ⊗ Zᘁ`.
  have hπX_cond : (ι ≫ (S.X₂ ◁ iᘁ)) ≫ (p ▷ S.X₁ᘁ) = 0 := by
    rw [Category.assoc, ← hq_alt, kernel.condition q]
  let hkX := (hS.map_tensorRight S.X₁ᘁ).fIsKernel
  let πX : F ⟶ S.X₁ ⊗ S.X₁ᘁ := hkX.lift (KernelFork.ofι (ι ≫ (S.X₂ ◁ iᘁ)) hπX_cond)
  have hπX_fac : πX ≫ (i ▷ S.X₁ᘁ) = ι ≫ (S.X₂ ◁ iᘁ) :=
    hkX.fac (KernelFork.ofι (ι ≫ (S.X₂ ◁ iᘁ)) hπX_cond) WalkingParallelPair.zero
  have hπZ_cond : (ι ≫ (p ▷ S.X₂ᘁ)) ≫ (S.X₃ ◁ iᘁ) = 0 := by
    rw [Category.assoc]
    exact kernel.condition q
  let hkZ := (hSdual.map_tensorLeft S.X₃).fIsKernel
  let πZ : F ⟶ S.X₃ ⊗ S.X₃ᘁ := hkZ.lift (KernelFork.ofι (ι ≫ (p ▷ S.X₂ᘁ)) hπZ_cond)
  have hπZ_fac : πZ ≫ (S.X₃ ◁ pᘁ) = ι ≫ (p ▷ S.X₂ᘁ) :=
    hkZ.fac (KernelFork.ofι (ι ≫ (p ▷ S.X₂ᘁ)) hπZ_cond) WalkingParallelPair.zero
  -- Cross-composites and exactness of `0 ⟶ X ⊗ Yᘁ -κX→ F -πZ→ Z ⊗ Zᘁ ⟶ 0`.
  have h_κX_πZ : κX ≫ πZ = 0 := by
    apply (cancel_mono (S.X₃ ◁ (pᘁ))).mp
    rw [zero_comp, Category.assoc, hπZ_fac, ← Category.assoc, hκX_ι, ← comp_whiskerRight, S.zero,
      MonoidalPreadditive.zero_whiskerRight]
  have h_κZ_πZ : κZ ≫ πZ = p ▷ S.X₃ᘁ := by
    apply (cancel_mono (S.X₃ ◁ (pᘁ))).mp
    rw [Category.assoc, hπZ_fac, ← Category.assoc, hκZ_ι, whisker_exchange]
  have hepi_πZ : Epi πZ := by
    have : Epi (κZ ≫ πZ) := by
      rw [h_κZ_πZ]
      infer_instance
    exact epi_of_epi κZ πZ
  have h_κX_πX : κX ≫ πX = S.X₁ ◁ iᘁ := by
    apply (cancel_mono (i ▷ S.X₁ᘁ)).mp
    rw [Category.assoc, hπX_fac, ← Category.assoc, hκX_ι, whisker_exchange]
  have h_κZ_πX : κZ ≫ πX = 0 := by
    apply (cancel_mono (i ▷ S.X₁ᘁ)).mp
    rw [zero_comp, Category.assoc, hπX_fac, ← Category.assoc, hκZ_ι,
      ← MonoidalCategory.whiskerLeft_comp, ← comp_rightAdjointMate, S.zero,
      TauCeti.rightAdjointMate_zero, MonoidalPreadditive.whiskerLeft_zero]
  let hkXY := (hS.map_tensorRight S.X₂ᘁ).fIsKernel
  have hk_κX : IsLimit (KernelFork.ofι κX h_κX_πZ) :=
    KernelFork.IsLimit.ofι' κX h_κX_πZ fun {W} k hk ↦
      ⟨hkXY.lift (KernelFork.ofι (k ≫ ι) (by
          rw [Category.assoc]
          change k ≫ (ι ≫ p ▷ S.X₂ᘁ) = 0
          rw [← hπZ_fac, ← Category.assoc, hk, zero_comp])),
        by
          apply (cancel_mono ι).mp
          rw [Category.assoc, hκX_ι]
          exact hkXY.fac (KernelFork.ofι (k ≫ ι) _) WalkingParallelPair.zero⟩
  let SF : ShortComplex C := ShortComplex.mk κX πZ h_κX_πZ
  have hSF : SF.ShortExact :=
    ShortComplex.ShortExact.mk' (SF.exact_of_f_is_kernel hk_κX) hmono_κX hepi_πZ
  -- Decompose the pivotal evaluation restricted to `F`.
  let ev₁ : S.X₁ ⊗ S.X₁ᘁ ⟶ 𝟙_ C :=
    @ExactPairing.evaluation C _ _ S.X₁ᘁ S.X₁ (pivotalExactPairing S.X₁)
  let ev₂ : S.X₂ ⊗ S.X₂ᘁ ⟶ 𝟙_ C :=
    @ExactPairing.evaluation C _ _ S.X₂ᘁ S.X₂ (pivotalExactPairing S.X₂)
  let ev₃ : S.X₃ ⊗ S.X₃ᘁ ⟶ 𝟙_ C :=
    @ExactPairing.evaluation C _ _ S.X₃ᘁ S.X₃ (pivotalExactPairing S.X₃)
  let δ : F ⟶ 𝟙_ C := ι ≫ ev₂ - πX ≫ ev₁ - πZ ≫ ev₃
  have hδ_κX : κX ≫ δ = 0 := by
    dsimp only [δ, ev₁, ev₂]
    rw [Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc, hκX_ι,
      ← Category.assoc, h_κX_πX, ← Category.assoc, h_κX_πZ, zero_comp, sub_zero,
      pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
      whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight i, sub_self]
  let hcoker := hSF.gIsCokernel
  let hdesc : S.X₃ ⊗ S.X₃ᘁ ⟶ 𝟙_ C := hcoker.desc (CokernelCofork.ofπ δ hδ_κX)
  have hπZ_hdesc : πZ ≫ hdesc = δ :=
    hcoker.fac (CokernelCofork.ofπ δ hδ_κX) WalkingParallelPair.one
  have hhdesc_zero : hdesc = 0 := by
    apply (cancel_epi (p ▷ S.X₃ᘁ)).mp
    rw [comp_zero, ← h_κZ_πZ, Category.assoc, hπZ_hdesc]
    dsimp only [δ, ev₂, ev₃]
    rw [Preadditive.comp_sub, Preadditive.comp_sub, ← Category.assoc, hκZ_ι,
      ← Category.assoc, h_κZ_πX, zero_comp, sub_zero, ← Category.assoc, h_κZ_πZ,
      pivotalExactPairing_evaluation, pivotalExactPairing_evaluation,
      whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight p, sub_self]
  have hδ_zero : δ = 0 := by rw [← hπZ_hdesc, hhdesc_zero, comp_zero]
  have hev_decomp : ι ≫ ev₂ = πX ≫ ev₁ + πZ ≫ ev₃ := by
    have hsub : ι ≫ ev₂ - (πX ≫ ev₁ + πZ ≫ ev₃) = 0 := by
      simpa [δ, sub_sub] using hδ_zero
    exact sub_eq_zero.mp hsub
  -- Compatibility of `ηF` and `fF` with `πX` and `πZ`.
  have hηF_πX : ηF ≫ πX = η_ S.X₁ S.X₁ᘁ := by
    apply (cancel_mono (i ▷ S.X₁ᘁ)).mp
    rw [Category.assoc, hπX_fac, ← Category.assoc, hηF_ι, coevaluation_comp_rightAdjointMate i]
  have hηF_πZ : ηF ≫ πZ = η_ S.X₃ S.X₃ᘁ := by
    apply (cancel_mono (S.X₃ ◁ pᘁ)).mp
    rw [Category.assoc, hπZ_fac, ← Category.assoc, hηF_ι, ← coevaluation_comp_rightAdjointMate p]
  have hfF_πX : fF ≫ πX = πX ≫ (f₁ ▷ S.X₁ᘁ) := by
    apply (cancel_mono (i ▷ S.X₁ᘁ)).mp
    calc
      (fF ≫ πX) ≫ (i ▷ S.X₁ᘁ)
        = (fF ≫ ι) ≫ (S.X₂ ◁ iᘁ) := by rw [Category.assoc, hπX_fac, Category.assoc]
      _ = ι ≫ (S.X₂ ◁ iᘁ) ≫ (f₂ ▷ S.X₁ᘁ) := by
          rw [hfF_ι, Category.assoc, whisker_exchange]
      _ = πX ≫ ((i ≫ f₂) ▷ S.X₁ᘁ) := by
          rw [← Category.assoc, ← hπX_fac, Category.assoc, comp_whiskerRight]
      _ = (πX ≫ (f₁ ▷ S.X₁ᘁ)) ≫ (i ▷ S.X₁ᘁ) := by
          rw [h₁₂, comp_whiskerRight, Category.assoc]
  have hfF_πZ : fF ≫ πZ = πZ ≫ (f₃ ▷ S.X₃ᘁ) := by
    apply (cancel_mono (S.X₃ ◁ pᘁ)).mp
    calc
      (fF ≫ πZ) ≫ (S.X₃ ◁ pᘁ)
        = (fF ≫ ι) ≫ (p ▷ S.X₂ᘁ) := by rw [Category.assoc, hπZ_fac, Category.assoc]
      _ = ι ≫ ((f₂ ≫ p) ▷ S.X₂ᘁ) := by rw [hfF_ι, Category.assoc, comp_whiskerRight]
      _ = ι ≫ (p ▷ S.X₂ᘁ) ≫ (f₃ ▷ S.X₂ᘁ) := by rw [← h₂₃, comp_whiskerRight]
      _ = πZ ≫ (S.X₃ ◁ pᘁ) ≫ (f₃ ▷ S.X₂ᘁ) := by rw [← Category.assoc, ← hπZ_fac, Category.assoc]
      _ = (πZ ≫ (f₃ ▷ S.X₃ᘁ)) ≫ (S.X₃ ◁ pᘁ) := by
          rw [whisker_exchange f₃ (pᘁ), Category.assoc]
  -- Conclude `rightTrace f₂ = rightTrace f₁ + rightTrace f₃`.
  calc
    rightTrace f₂
      = ηF ≫ (fF ≫ (ι ≫ ev₂)) := by
          rw [rightTrace_def]
          change η_ S.X₂ S.X₂ᘁ ≫ f₂ ▷ S.X₂ᘁ ≫ ev₂ = ηF ≫ (fF ≫ (ι ≫ ev₂))
          rw [← hηF_ι, Category.assoc, ← reassoc_of% hfF_ι]
    _ = ηF ≫ (fF ≫ (πX ≫ ev₁ + πZ ≫ ev₃)) := by rw [hev_decomp]
    _ = (ηF ≫ (fF ≫ πX) ≫ ev₁) + (ηF ≫ (fF ≫ πZ) ≫ ev₃) := by
          simp only [Preadditive.comp_add, Category.assoc]
    _ = ((ηF ≫ πX) ≫ (f₁ ▷ S.X₁ᘁ) ≫ ev₁) + ((ηF ≫ πZ) ≫ (f₃ ▷ S.X₃ᘁ) ≫ ev₃) := by
          rw [hfF_πX, hfF_πZ, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    _ = rightTrace f₁ + rightTrace f₃ := by
          rw [hηF_πX, hηF_πZ, rightTrace_def, rightTrace_def]

/-- **Additivity of the left pivotal trace across short exact sequences**: for any short exact
sequence `0 ⟶ S.X₁ -S.f→ S.X₂ -S.g→ S.X₃ ⟶ 0` in a pivotal rigid monoidal abelian category with
additive tensor product and endomorphisms `f₁, f₂, f₃` satisfying `S.f ≫ f₂ = f₁ ≫ S.f` and
`S.g ≫ f₃ = f₂ ≫ S.g`, one has `leftTrace f₂ = leftTrace f₁ + leftTrace f₃`. -/
theorem leftTrace_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (f₁ : S.X₁ ⟶ S.X₁) (f₂ : S.X₂ ⟶ S.X₂) (f₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ f₂ = f₁ ≫ S.f) (h₂₃ : S.g ≫ f₃ = f₂ ≫ S.g) :
    leftTrace f₂ = leftTrace f₁ + leftTrace f₃ := by
  have hd : rightTrace (f₂ᘁ) = rightTrace (f₃ᘁ) + rightTrace (f₁ᘁ) :=
    rightTrace_shortExact hS.rightDual (f₃ᘁ) (f₂ᘁ) (f₁ᘁ)
      (by
        change S.gᘁ ≫ f₂ᘁ = f₃ᘁ ≫ S.gᘁ
        rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, h₂₃])
      (by
        change S.fᘁ ≫ f₁ᘁ = f₂ᘁ ≫ S.fᘁ
        rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, h₁₂])
  calc
    leftTrace f₂ = rightTrace (f₂ᘁ) := (rightTrace_rightAdjointMate f₂).symm
    _ = rightTrace (f₃ᘁ) + rightTrace (f₁ᘁ) := hd
    _ = leftTrace f₃ + leftTrace f₁ :=
        congrArg₂ (· + ·) (rightTrace_rightAdjointMate f₃) (rightTrace_rightAdjointMate f₁)
    _ = leftTrace f₁ + leftTrace f₃ := add_comm _ _

/-- **Additivity of right pivotal dimension across short exact sequences**: in a pivotal rigid
monoidal abelian category with additive tensor product,
`rightDim S.X₂ = rightDim S.X₁ + rightDim S.X₃` for every short exact sequence `S`. -/
theorem rightDim_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    rightDim S.X₂ = rightDim S.X₁ + rightDim S.X₃ := by
  rw [← rightTrace_id, ← rightTrace_id, ← rightTrace_id]
  exact rightTrace_shortExact hS (𝟙 S.X₁) (𝟙 S.X₂) (𝟙 S.X₃) (by simp) (by simp)

/-- **Additivity of left pivotal dimension across short exact sequences**: in a pivotal rigid
monoidal abelian category with additive tensor product, `leftDim S.X₂ = leftDim S.X₁ + leftDim S.X₃`
for every short exact sequence `S`. -/
theorem leftDim_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    leftDim S.X₂ = leftDim S.X₁ + leftDim S.X₃ := by
  rw [← leftTrace_id, ← leftTrace_id, ← leftTrace_id]
  exact leftTrace_shortExact hS (𝟙 S.X₁) (𝟙 S.X₂) (𝟙 S.X₃) (by simp) (by simp)

end PivotalShortExact

section SphericalShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategory C] [SphericalCategory C]

/-- **Additivity of spherical categorical trace across short exact sequences**: for any short exact
sequence `S` in a spherical rigid monoidal abelian category with additive tensor product and
compatible endomorphisms `f₁, f₂, f₃`, `trace f₂ = trace f₁ + trace f₃`. -/
theorem trace_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (f₁ : S.X₁ ⟶ S.X₁) (f₂ : S.X₂ ⟶ S.X₂) (f₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ f₂ = f₁ ≫ S.f) (h₂₃ : S.g ≫ f₃ = f₂ ≫ S.g) :
    trace f₂ = trace f₁ + trace f₃ := by
  simp only [trace_eq_rightTrace]
  exact rightTrace_shortExact hS f₁ f₂ f₃ h₁₂ h₂₃

/-- **Additivity of quantum dimension across short exact sequences**: in a spherical rigid monoidal
abelian category with additive tensor product, `quantumDim S.X₂ = quantumDim S.X₁ + quantumDim S.X₃`
for every short exact sequence `S`. -/
theorem quantumDim_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    quantumDim S.X₂ = quantumDim S.X₁ + quantumDim S.X₃ := by
  rw [← trace_id, ← trace_id, ← trace_id]
  exact trace_shortExact hS (𝟙 S.X₁) (𝟙 S.X₂) (𝟙 S.X₃) (by simp) (by simp)

end SphericalShortExact

section SymmetricShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [SymmetricCategory C] [RigidCategory C]

/-- **Additivity of symmetric categorical trace across short exact sequences**: in a symmetric
rigid monoidal abelian category with additive tensor product (equipped with its canonical Drinfeld
spherical structure), `trace f₂ = trace f₁ + trace f₃` for compatible endomorphisms of any short
exact sequence `S`. -/
theorem trace_shortExact_of_symmetric {S : ShortComplex C} (hS : S.ShortExact)
    (f₁ : S.X₁ ⟶ S.X₁) (f₂ : S.X₂ ⟶ S.X₂) (f₃ : S.X₃ ⟶ S.X₃)
    (h₁₂ : S.f ≫ f₂ = f₁ ≫ S.f) (h₂₃ : S.g ≫ f₃ = f₂ ≫ S.g) :
    trace f₂ = trace f₁ + trace f₃ :=
  trace_shortExact hS f₁ f₂ f₃ h₁₂ h₂₃

/-- **Additivity of symmetric quantum dimension across short exact sequences**: in a symmetric
rigid monoidal abelian category with additive tensor product (equipped with its canonical Drinfeld
spherical structure), `quantumDim S.X₂ = quantumDim S.X₁ + quantumDim S.X₃` for every short exact
sequence `S`. -/
theorem quantumDim_shortExact_of_symmetric {S : ShortComplex C} (hS : S.ShortExact) :
    quantumDim S.X₂ = quantumDim S.X₁ + quantumDim S.X₃ :=
  quantumDim_shortExact hS

end SymmetricShortExact

end CategoryTheory
