/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.PositiveKostantSubring
public import Mathlib.Data.Finsupp.Antidiagonal
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.HopfAlgebra

/-!
# Graded Positive Kostant Hopf Components and Laws

This module equips the `(B →₀ ℕ)`-graded components `posKostantDeg A β` and
`posKostantExclDeg A i β` (constructed in `PositiveKostantSubring`) with integral graded
Hopf algebra operations (`posKostantComulComponent`, `posKostantMulComponent`,
`posKostantAntipodeComponent`, `posKostantCounit`, and their `Excl` counterparts) and proves
the graded Hopf laws (antidiagonal decomposition, coassociativity, counit, and antipode
cancellation) over `ℤ`.

## Main declarations

* `AlgebraicGeometry.Parahoric.posKostantComul`,
  `AlgebraicGeometry.Parahoric.posKostantExclComul`: integral comultiplication on
  `posKostantSubring A` and `posKostantExclSubring A i`.
* `AlgebraicGeometry.Parahoric.posKostantComulComponent`,
  `AlgebraicGeometry.Parahoric.posKostantExclComulComponent`,
  `AlgebraicGeometry.Parahoric.posKostantMulComponent`,
  `AlgebraicGeometry.Parahoric.posKostantExclMulComponent`,
  `AlgebraicGeometry.Parahoric.posKostantAntipodeComponent`,
  `AlgebraicGeometry.Parahoric.posKostantExclAntipodeComponent`,
  `AlgebraicGeometry.Parahoric.posKostantCounit`: graded Hopf components.
* `AlgebraicGeometry.Parahoric.posKostantComul_eq_sum_antidiagonal`,
  `AlgebraicGeometry.Parahoric.posKostantExclComul_eq_sum_antidiagonal`,
  `AlgebraicGeometry.Parahoric.posKostantComulComponent_coassoc`,
  `AlgebraicGeometry.Parahoric.posKostantComulComponent_counit_left`,
  `AlgebraicGeometry.Parahoric.posKostantComulComponent_counit_right`,
  `AlgebraicGeometry.Parahoric.posKostantAntipode_sum_left`,
  `AlgebraicGeometry.Parahoric.posKostantAntipode_sum_right`,
  `AlgebraicGeometry.Parahoric.posKostantExclAntipode_sum_left`:
  graded Hopf laws over `ℤ`.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

attribute [local instance] TauCeti.moduleNNRat

section GradedHopf

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

private theorem comul_mem_envelopingSubalgebra (W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A))
    {u : SerreUEA A} (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W) :
    Coalgebra.comul (R := ℚ) u ∈
      LinearMap.range (TensorProduct.map
        (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W).toSubmodule.subtype
        (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W).toSubmodule.subtype) := by
  let E := TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W
  let T : Subalgebra ℚ (SerreUEA A ⊗[ℚ] SerreUEA A) :=
    (Algebra.TensorProduct.map E.val E.val).range
  have hT_eq : T.toSubmodule = LinearMap.range (TensorProduct.map E.toSubmodule.subtype
      E.toSubmodule.subtype) := rfl
  rw [← hT_eq]
  change Coalgebra.comul (R := ℚ) u ∈ T
  rw [envelopingSubalgebra_eq_adjoin] at hu
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rw [TauCeti.UniversalEnvelopingAlgebra.comul_ι]
    have hxE : UniversalEnvelopingAlgebra.ι ℚ x ∈ E := by
      change UniversalEnvelopingAlgebra.ι ℚ x ∈
        TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W
      rw [envelopingSubalgebra_eq_adjoin]
      exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    refine T.add_mem ?_ ?_
    · exact ⟨⟨UniversalEnvelopingAlgebra.ι ℚ x, hxE⟩ ⊗ₜ[ℚ] 1, rfl⟩
    · exact ⟨1 ⊗ₜ[ℚ] ⟨UniversalEnvelopingAlgebra.ι ℚ x, hxE⟩, rfl⟩
  | algebraMap r =>
    have h1 : Coalgebra.comul (R := ℚ) (1 : SerreUEA A) = 1 ⊗ₜ[ℚ] 1 := by
      rw [← Bialgebra.comulAlgHom_apply (R := ℚ), map_one]; rfl
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]
    exact T.smul_mem T.one_mem r
  | add a b _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
  | mul a b _ _ ha hb => rw [Bialgebra.comul_mul]; exact T.mul_mem ha hb

private theorem comul_mem_tensorSubmodule_of_kostant {u : SerreUEA A}
    (hu : u ∈ TauCeti.serreKostantForm A) :
    Coalgebra.comul (R := ℚ) u ∈
      LinearMap.range (tensorSubmoduleMap
        (TauCeti.serreKostantForm A).toAddSubgroup.toIntSubmodule
        (TauCeti.serreKostantForm A).toAddSubgroup.toIntSubmodule) := by
  have hu' : u ∈ kostantForm (TauCeti.serreRootGenerator A) (serreH ℚ A) := by
    rwa [← TauCeti.serreKostantForm_def]
  have hK := TauCeti.UniversalEnvelopingAlgebra.comul_mem_kostantTensorForm
    (TauCeti.serreRootGenerator A) (serreH ℚ A) hu'
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_kostantTensorForm_iff] at hK
  obtain ⟨t, ht⟩ := hK
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TauCeti.UniversalEnvelopingAlgebra.kostantTensorMap_tmul]
    have ha : (a : SerreUEA A) ∈ TauCeti.serreKostantForm A := by
      rw [TauCeti.serreKostantForm_def]; exact a.2
    have hb : (b : SerreUEA A) ∈ TauCeti.serreKostantForm A := by
      rw [TauCeti.serreKostantForm_def]; exact b.2
    exact ⟨⟨(a : SerreUEA A), ha⟩ ⊗ₜ[ℤ] ⟨(b : SerreUEA A), hb⟩,
      tensorSubmoduleMap_tmul _ _ _ _⟩
  | add _ _ h1 h2 =>
    rw [map_add]
    exact Submodule.add_mem _ h1 h2

/-- Canonical `ℤ`-linear embedding of `posKostantSubring A ⊗[ℤ] posKostantSubring A` into
`SerreUEA A ⊗[ℚ] SerreUEA A`. -/
noncomputable def posKostantTensorMap :
    posKostantSubring A ⊗[ℤ] posKostantSubring A →ₗ[ℤ] SerreUEA A ⊗[ℚ] SerreUEA A :=
  (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A) (SerreUEA A)).symm.toLinearMap.comp
    (TensorProduct.map (posKostantSubring A).subtype.toAddMonoidHom.toIntLinearMap
      (posKostantSubring A).subtype.toAddMonoidHom.toIntLinearMap)

@[simp]
theorem posKostantTensorMap_tmul (a b : posKostantSubring A) :
    posKostantTensorMap A (a ⊗ₜ[ℤ] b) = (a : SerreUEA A) ⊗ₜ[ℚ] (b : SerreUEA A) := by
  rw [posKostantTensorMap]
  rfl

/-- `posKostantTensorMap A` is injective. -/
theorem posKostantTensorMap_injective : Function.Injective (posKostantTensorMap A) := by
  let M := (posKostantSubring A).toAddSubgroup.toIntSubmodule
  let e : posKostantSubring A ≃ₗ[ℤ] M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfac : ∀ t : posKostantSubring A ⊗[ℤ] posKostantSubring A,
      posKostantTensorMap A t =
        tensorSubmoduleMap M M (TensorProduct.map e.toLinearMap e.toLinearMap t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [posKostantTensorMap_tmul, TensorProduct.map_tmul, tensorSubmoduleMap_tmul]; rfl
    | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy]
  intro t₁ t₂ h
  apply (TensorProduct.congr e e).injective
  apply tensorSubmoduleMap_injective M M
  change tensorSubmoduleMap M M (TensorProduct.map e.toLinearMap e.toLinearMap t₁) =
    tensorSubmoduleMap M M (TensorProduct.map e.toLinearMap e.toLinearMap t₂)
  rw [← hfac t₁, ← hfac t₂, h]

/-- Canonical `ℤ`-linear embedding of `posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i`
into `SerreUEA A ⊗[ℚ] SerreUEA A`. -/
noncomputable def posKostantExclTensorMap (i : B) :
    posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i →ₗ[ℤ]
      SerreUEA A ⊗[ℚ] SerreUEA A :=
  (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A) (SerreUEA A)).symm.toLinearMap.comp
    (TensorProduct.map (posKostantExclSubring A i).subtype.toAddMonoidHom.toIntLinearMap
      (posKostantExclSubring A i).subtype.toAddMonoidHom.toIntLinearMap)

@[simp]
theorem posKostantExclTensorMap_tmul (i : B) (a b : posKostantExclSubring A i) :
    posKostantExclTensorMap A i (a ⊗ₜ[ℤ] b) = (a : SerreUEA A) ⊗ₜ[ℚ] (b : SerreUEA A) := by
  rw [posKostantExclTensorMap]; rfl

/-- `posKostantExclTensorMap A i` is injective. -/
theorem posKostantExclTensorMap_injective (i : B) :
    Function.Injective (posKostantExclTensorMap A i) := by
  let M := (posKostantExclSubring A i).toAddSubgroup.toIntSubmodule
  let e : posKostantExclSubring A i ≃ₗ[ℤ] M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfac : ∀ t : posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i,
      posKostantExclTensorMap A i t =
        tensorSubmoduleMap M M (TensorProduct.map e.toLinearMap e.toLinearMap t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [posKostantExclTensorMap_tmul, TensorProduct.map_tmul, tensorSubmoduleMap_tmul]; rfl
    | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx, hy]
  intro t₁ t₂ h
  apply (TensorProduct.congr e e).injective
  apply tensorSubmoduleMap_injective M M
  change tensorSubmoduleMap M M (TensorProduct.map e.toLinearMap e.toLinearMap t₁) =
    tensorSubmoduleMap M M (TensorProduct.map e.toLinearMap e.toLinearMap t₂)
  rw [← hfac t₁, ← hfac t₂, h]

private theorem comul_mem_subring_tensor {S : Subring (SerreUEA A)}
    {W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A)}
    (hS : ∀ {u}, u ∈ S ↔ u ∈ TauCeti.serreKostantForm A ∧
      u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W)
    (f : S ⊗[ℤ] S →ₗ[ℤ] SerreUEA A ⊗[ℚ] SerreUEA A)
    (hf : ∀ a b : S, f (a ⊗ₜ[ℤ] b) = (a : SerreUEA A) ⊗ₜ[ℚ] (b : SerreUEA A))
    (x : S) :
    Coalgebra.comul (R := ℚ) (x : SerreUEA A) ∈ LinearMap.range f := by
  have hx := hS.mp x.2
  have hmem : Coalgebra.comul (R := ℚ) (x : SerreUEA A) ∈
      LinearMap.range (tensorSubmoduleMap
        (TauCeti.serreKostantForm A).toAddSubgroup.toIntSubmodule
        (TauCeti.serreKostantForm A).toAddSubgroup.toIntSubmodule) ⊓
        (LinearMap.range (TensorProduct.map
          (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W).toSubmodule.subtype
          (TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W).toSubmodule.subtype
          )).restrictScalars ℤ :=
    ⟨comul_mem_tensorSubmodule_of_kostant A hx.1, comul_mem_envelopingSubalgebra A W hx.2⟩
  rw [tensorSquare_inf_ratTensorSubspace] at hmem
  have hsub : S.toAddSubgroup.toIntSubmodule =
      (TauCeti.serreKostantForm A).toAddSubgroup.toIntSubmodule ⊓
        ((TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W).toSubmodule.restrictScalars
          ℤ) := by
    ext u; exact hS
  rw [← hsub] at hmem
  obtain ⟨t, ht⟩ := hmem
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul a b => rw [tensorSubmoduleMap_tmul]; exact ⟨⟨a.1, a.2⟩ ⊗ₜ[ℤ] ⟨b.1, b.2⟩, hf _ _⟩
  | add _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2

private theorem comul_mem_posKostantTensor (x : posKostantSubring A) :
    Coalgebra.comul (R := ℚ) (x : SerreUEA A) ∈ LinearMap.range (posKostantTensorMap A) :=
  comul_mem_subring_tensor A (mem_posKostantSubring_iff A)
    (posKostantTensorMap A) (posKostantTensorMap_tmul A) x

private theorem comul_mem_posKostantExclTensor (i : B) (x : posKostantExclSubring A i) :
    Coalgebra.comul (R := ℚ) (x : SerreUEA A) ∈
      LinearMap.range (posKostantExclTensorMap A i) :=
  comul_mem_subring_tensor A (mem_posKostantExclSubring_iff A i)
    (posKostantExclTensorMap A i) (posKostantExclTensorMap_tmul A i) x

private theorem antipode_mem_envelopingSubalgebra (W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A))
    {u : SerreUEA A} (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W) :
    HopfAlgebra.antipode ℚ u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W := by
  let E := TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W
  have hS : ∀ v : SerreUEA A,
      HopfAlgebra.antipode ℚ v = UniversalEnvelopingAlgebra.antipode ℚ v := fun _ ↦ rfl
  rw [hS]
  let H : Subalgebra ℚ (SerreUEA A) :=
    { carrier := {v | UniversalEnvelopingAlgebra.antipode ℚ v ∈ E}
      mul_mem' := fun {a b} ha hb ↦ by
        change UniversalEnvelopingAlgebra.antipode ℚ (a * b) ∈ E
        rw [UniversalEnvelopingAlgebra.antipode_mul_antidistrib]
        exact E.mul_mem hb ha
      one_mem' := by simp [E.one_mem]
      add_mem' := fun {a b} ha hb ↦ by
        change UniversalEnvelopingAlgebra.antipode ℚ (a + b) ∈ E
        rw [map_add]
        exact E.add_mem ha hb
      zero_mem' := by simp [E.zero_mem]
      algebraMap_mem' := fun r ↦ by simp [E.algebraMap_mem] }
  have hle : E ≤ H := by
    change TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W ≤ H
    rw [envelopingSubalgebra_eq_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    change UniversalEnvelopingAlgebra.antipode ℚ (UniversalEnvelopingAlgebra.ι ℚ x) ∈ E
    rw [UniversalEnvelopingAlgebra.antipode_ι]
    apply E.neg_mem
    change UniversalEnvelopingAlgebra.ι ℚ x ∈
      TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W
    rw [envelopingSubalgebra_eq_adjoin]
    exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
  exact hle hu

/-- Antipode preserves `posKostantSubring A`. -/
theorem antipode_mem_posKostantSubring {u : SerreUEA A} (hu : u ∈ posKostantSubring A) :
    HopfAlgebra.antipode ℚ u ∈ posKostantSubring A := by
  have hu' := (mem_posKostantSubring_iff A).mp hu
  have huK : u ∈ kostantForm (TauCeti.serreRootGenerator A) (serreH ℚ A) :=
    TauCeti.serreKostantForm_def A ▸ hu'.1
  have hK : HopfAlgebra.antipode ℚ u ∈ TauCeti.serreKostantForm A :=
    (TauCeti.serreKostantForm_def A).symm ▸
      TauCeti.UniversalEnvelopingAlgebra.antipode_mem_kostantForm
        (TauCeti.serreRootGenerator A) (serreH ℚ A) huK
  exact (mem_posKostantSubring_iff A).mpr
    ⟨hK, antipode_mem_envelopingSubalgebra A (serreNPlus A) hu'.2⟩

/-- Antipode preserves `posKostantExclSubring A i`. -/
theorem antipode_mem_posKostantExclSubring (i : B) {u : SerreUEA A}
    (hu : u ∈ posKostantExclSubring A i) :
    HopfAlgebra.antipode ℚ u ∈ posKostantExclSubring A i := by
  have hu' := (mem_posKostantExclSubring_iff A i).mp hu
  have huK : u ∈ kostantForm (TauCeti.serreRootGenerator A) (serreH ℚ A) :=
    TauCeti.serreKostantForm_def A ▸ hu'.1
  have hK : HopfAlgebra.antipode ℚ u ∈ TauCeti.serreKostantForm A :=
    (TauCeti.serreKostantForm_def A).symm ▸
      TauCeti.UniversalEnvelopingAlgebra.antipode_mem_kostantForm
        (TauCeti.serreRootGenerator A) (serreH ℚ A) huK
  exact (mem_posKostantExclSubring_iff A i).mpr
    ⟨hK, antipode_mem_envelopingSubalgebra A (serreNPlusExcluding A i) hu'.2⟩

private theorem antipode_mem_serreUEADeg {γ : B →₀ ℤ} {u : SerreUEA A}
    (hu : u ∈ serreUEADeg A γ) :
    HopfAlgebra.antipode ℚ u ∈ serreUEADeg A γ := by
  let p : Submodule ℚ (SerreUEA A) :=
    { carrier := {v | HopfAlgebra.antipode ℚ v ∈ serreUEADeg A γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change HopfAlgebra.antipode ℚ (a + b) ∈ serreUEADeg A γ
        rw [map_add]; exact (serreUEADeg A γ).add_mem ha hb
      smul_mem' := fun c {a} ha ↦ by
        change HopfAlgebra.antipode ℚ (c • a) ∈ serreUEADeg A γ
        rw [map_smul]; exact (serreUEADeg A γ).smul_mem c ha }
  refine (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff (serreLieDeg A) γ p).mpr
    ?_ hu
  intro l hl
  change HopfAlgebra.antipode ℚ _ ∈ serreUEADeg A γ
  have hS : ∀ v : SerreUEA A,
      HopfAlgebra.antipode ℚ v = UniversalEnvelopingAlgebra.antipode ℚ v := fun _ ↦ rfl
  rw [hS]
  clear hu p
  induction l generalizing γ with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil] at hl ⊢
    subst hl
    simpa using SetLike.one_mem_graded (serreUEADeg A)
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons,
      UniversalEnvelopingAlgebra.antipode_mul_antidistrib, UniversalEnvelopingAlgebra.antipode_ι]
      at hl ⊢
    have h1 : (-UniversalEnvelopingAlgebra.ι ℚ (a.2 : Matrix.ToLieAlgebra ℚ A)) ∈
        serreUEADeg A a.1 :=
      (serreUEADeg A a.1).neg_mem (ι_mem_serreUEADeg A a.2.property)
    have h2 : UniversalEnvelopingAlgebra.antipode ℚ
        (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : Matrix.ToLieAlgebra ℚ A)).prod ∈
        serreUEADeg A (l.map Sigma.fst).sum := ih rfl
    rw [← hl, add_comm a.1]
    exact SetLike.mul_mem_graded h2 h1

/-- Integral comultiplication on `posKostantSubring A`. -/
noncomputable def posKostantComul :
    posKostantSubring A →ₗ[ℤ] posKostantSubring A ⊗[ℤ] posKostantSubring A :=
  let equiv := LinearEquiv.ofInjective (posKostantTensorMap A)
    (posKostantTensorMap_injective A)
  { toFun := fun x ↦ equiv.symm ⟨Coalgebra.comul (R := ℚ) (x : SerreUEA A),
      comul_mem_posKostantTensor A x⟩
    map_add' := fun x y ↦ by
      apply equiv.injective
      apply Subtype.ext
      rw [LinearEquiv.map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change Coalgebra.comul (R := ℚ) ((x : SerreUEA A) + (y : SerreUEA A)) =
        Coalgebra.comul (R := ℚ) (x : SerreUEA A) + Coalgebra.comul (R := ℚ) (y : SerreUEA A)
      exact map_add (Coalgebra.comul (R := ℚ)) (x : SerreUEA A) (y : SerreUEA A)
    map_smul' := fun r x ↦ by
      apply equiv.injective
      apply Subtype.ext
      have hL : ((equiv (equiv.symm ⟨Coalgebra.comul (R := ℚ) ((r • x : posKostantSubring A) :
            SerreUEA A), comul_mem_posKostantTensor A (r • x)⟩) :
            (posKostantTensorMap A).range) : SerreUEA A ⊗[ℚ] SerreUEA A) =
          Coalgebra.comul (R := ℚ) ((r • x : posKostantSubring A) : SerreUEA A) :=
        congrArg Subtype.val (equiv.apply_symm_apply _)
      have hR : ((equiv ((RingHom.id ℤ) r • equiv.symm ⟨Coalgebra.comul (R := ℚ) (x : SerreUEA A),
            comul_mem_posKostantTensor A x⟩) : (posKostantTensorMap A).range) :
            SerreUEA A ⊗[ℚ] SerreUEA A) =
          r • Coalgebra.comul (R := ℚ) (x : SerreUEA A) := by
        rw [LinearEquiv.map_smul, SetLike.val_smul, RingHom.id_apply,
          congrArg Subtype.val (equiv.apply_symm_apply _)]
      rw [hL, hR]
      change Coalgebra.comul (R := ℚ) (r • (x : SerreUEA A)) =
        r • Coalgebra.comul (R := ℚ) (x : SerreUEA A)
      rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul] }

/-- `posKostantTensorMap` applied to `posKostantComul` recovers rational `Coalgebra.comul`. -/
@[simp]
theorem posKostantTensorMap_posKostantComul (x : posKostantSubring A) :
    posKostantTensorMap A (posKostantComul A x) =
      Coalgebra.comul (R := ℚ) (x : SerreUEA A) := by
  let equiv := LinearEquiv.ofInjective (posKostantTensorMap A)
    (posKostantTensorMap_injective A)
  rw [posKostantComul]
  exact congrArg Subtype.val (equiv.apply_symm_apply ⟨_, comul_mem_posKostantTensor A x⟩)

/-- Integral comultiplication on `posKostantExclSubring A i`. -/
noncomputable def posKostantExclComul (i : B) :
    posKostantExclSubring A i →ₗ[ℤ] posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i :=
  let equiv := LinearEquiv.ofInjective (posKostantExclTensorMap A i)
    (posKostantExclTensorMap_injective A i)
  { toFun := fun x ↦ equiv.symm ⟨Coalgebra.comul (R := ℚ) (x : SerreUEA A),
      comul_mem_posKostantExclTensor A i x⟩
    map_add' := fun x y ↦ by
      apply equiv.injective
      apply Subtype.ext
      rw [LinearEquiv.map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change Coalgebra.comul (R := ℚ) ((x : SerreUEA A) + (y : SerreUEA A)) =
        Coalgebra.comul (R := ℚ) (x : SerreUEA A) + Coalgebra.comul (R := ℚ) (y : SerreUEA A)
      exact map_add (Coalgebra.comul (R := ℚ)) (x : SerreUEA A) (y : SerreUEA A)
    map_smul' := fun r x ↦ by
      apply equiv.injective
      apply Subtype.ext
      have hL : ((equiv (equiv.symm ⟨Coalgebra.comul (R := ℚ) ((r • x : posKostantExclSubring A i) :
            SerreUEA A), comul_mem_posKostantExclTensor A i (r • x)⟩) :
            (posKostantExclTensorMap A i).range) : SerreUEA A ⊗[ℚ] SerreUEA A) =
          Coalgebra.comul (R := ℚ) ((r • x : posKostantExclSubring A i) : SerreUEA A) :=
        congrArg Subtype.val (equiv.apply_symm_apply _)
      have hR : ((equiv ((RingHom.id ℤ) r • equiv.symm ⟨Coalgebra.comul (R := ℚ) (x : SerreUEA A),
            comul_mem_posKostantExclTensor A i x⟩) : (posKostantExclTensorMap A i).range) :
            SerreUEA A ⊗[ℚ] SerreUEA A) =
          r • Coalgebra.comul (R := ℚ) (x : SerreUEA A) := by
        rw [LinearEquiv.map_smul, SetLike.val_smul, RingHom.id_apply,
          congrArg Subtype.val (equiv.apply_symm_apply _)]
      rw [hL, hR]
      change Coalgebra.comul (R := ℚ) (r • (x : SerreUEA A)) =
        r • Coalgebra.comul (R := ℚ) (x : SerreUEA A)
      rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul] }

/-- `posKostantExclTensorMap` applied to `posKostantExclComul` recovers rational
`Coalgebra.comul`. -/
@[simp]
theorem posKostantExclTensorMap_posKostantExclComul (i : B) (x : posKostantExclSubring A i) :
    posKostantExclTensorMap A i (posKostantExclComul A i x) =
      Coalgebra.comul (R := ℚ) (x : SerreUEA A) := by
  let equiv := LinearEquiv.ofInjective (posKostantExclTensorMap A i)
    (posKostantExclTensorMap_injective A i)
  rw [posKostantExclComul]
  exact congrArg Subtype.val (equiv.apply_symm_apply ⟨_, comul_mem_posKostantExclTensor A i x⟩)

/-- Projection from `posKostantSubring A` to `posKostantDeg A β`. -/
noncomputable def posKostantProj (β : B →₀ ℕ) :
    posKostantSubring A →ₗ[ℤ] posKostantDeg A β where
  toFun x := ⟨⟨serreUEAProj A (natToIntRootDeg β) x,
      (mem_posKostantSubring_iff A).mpr
        ⟨isHomogeneous_serreKostantForm A x ((mem_posKostantSubring_iff A).mp x.2).1 _,
          isHomogeneous_envelopingSubalgebra_of_lieHomog A (serreNPlus A)
            (fun _ hx ↦ lie_decompose_mem_serreNPlus A hx) x
            ((mem_posKostantSubring_iff A).mp x.2).2 _⟩⟩,
      (mem_posKostantDeg_iff A β _).mpr (serreUEAProj_mem A x)⟩
  map_add' a b := by ext; simp [map_add]
  map_smul' r a := by
    ext
    change serreUEAProj A (natToIntRootDeg β) (r • (a : SerreUEA A)) =
      r • serreUEAProj A (natToIntRootDeg β) (a : SerreUEA A)
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul]

/-- Coercion of `posKostantProj`. -/
@[simp]
theorem coe_posKostantProj (β : B →₀ ℕ) (x : posKostantSubring A) :
    ((posKostantProj A β x : posKostantDeg A β) : SerreUEA A) =
      serreUEAProj A (natToIntRootDeg β) (x : SerreUEA A) := by
  rw [posKostantProj]
  rfl

/-- `posKostantProj A β` fixes elements of `posKostantDeg A β`. -/
@[simp]
theorem posKostantProj_of_mem {β : B →₀ ℕ} {x : posKostantSubring A} (hx : x ∈ posKostantDeg A β) :
    (posKostantProj A β x : posKostantSubring A) = x := by
  ext
  rw [coe_posKostantProj]
  exact serreUEAProj_of_mem A ((mem_posKostantDeg_iff A β x).mp hx)

/-- `posKostantProj A β` vanishes on `posKostantDeg A δ` when `δ ≠ β`. -/
theorem posKostantProj_of_mem_ne {β δ : B →₀ ℕ} {x : posKostantSubring A}
    (hx : x ∈ posKostantDeg A δ) (hne : δ ≠ β) :
    posKostantProj A β x = 0 := by
  ext
  rw [coe_posKostantProj, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  exact serreUEAProj_of_mem_ne A ((mem_posKostantDeg_iff A δ x).mp hx)
    (fun h ↦ hne (natToIntRootDeg_injective h))

/-- Projection from `posKostantExclSubring A i` to `posKostantExclDeg A i β`. -/
noncomputable def posKostantExclProj (i : B) (β : B →₀ ℕ) :
    posKostantExclSubring A i →ₗ[ℤ] posKostantExclDeg A i β where
  toFun x := ⟨⟨serreUEAProj A (natToIntRootDeg β) x,
      (mem_posKostantExclSubring_iff A i).mpr
        ⟨isHomogeneous_serreKostantForm A x ((mem_posKostantExclSubring_iff A i).mp x.2).1 _,
          isHomogeneous_envelopingSubalgebra_of_lieHomog A (serreNPlusExcluding A i)
            (fun _ hx ↦ lie_decompose_mem_serreNPlusExcluding A i hx) x
            ((mem_posKostantExclSubring_iff A i).mp x.2).2 _⟩⟩,
    (mem_posKostantExclDeg_iff A i β _).mpr (serreUEAProj_mem A x)⟩
  map_add' a b := by ext; simp [map_add]
  map_smul' r a := by
    ext
    change serreUEAProj A (natToIntRootDeg β) (r • (a : SerreUEA A)) =
      r • serreUEAProj A (natToIntRootDeg β) (a : SerreUEA A)
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul]

/-- Coercion of `posKostantExclProj`. -/
@[simp]
theorem coe_posKostantExclProj (i : B) (β : B →₀ ℕ) (x : posKostantExclSubring A i) :
    ((posKostantExclProj A i β x : posKostantExclDeg A i β) : SerreUEA A) =
      serreUEAProj A (natToIntRootDeg β) (x : SerreUEA A) := by
  rw [posKostantExclProj]
  rfl

/-- `posKostantExclProj A i β` fixes elements of `posKostantExclDeg A i β`. -/
@[simp]
theorem posKostantExclProj_of_mem (i : B) {β : B →₀ ℕ} {x : posKostantExclSubring A i}
    (hx : x ∈ posKostantExclDeg A i β) :
    (posKostantExclProj A i β x : posKostantExclSubring A i) = x := by
  ext
  rw [coe_posKostantExclProj]
  exact serreUEAProj_of_mem A ((mem_posKostantExclDeg_iff A i β x).mp hx)

/-- `posKostantExclProj A i β` vanishes on `posKostantExclDeg A i δ` when `δ ≠ β`. -/
theorem posKostantExclProj_of_mem_ne (i : B) {β δ : B →₀ ℕ} {x : posKostantExclSubring A i}
    (hx : x ∈ posKostantExclDeg A i δ) (hne : δ ≠ β) :
    posKostantExclProj A i β x = 0 := by
  ext
  rw [coe_posKostantExclProj, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  exact serreUEAProj_of_mem_ne A ((mem_posKostantExclDeg_iff A i δ x).mp hx)
    (fun h ↦ hne (natToIntRootDeg_injective h))

/-- High-priority local `ℤ`-module instance on tensor products over `ℤ` to prevent competing
`AddCommGroup.toIntModule` instance mismatches. -/
noncomputable local instance (priority := high) instModuleIntTensorProduct (M N : Type*)
    [AddCommMonoid M] [AddCommMonoid N] [Module ℤ M] [Module ℤ N] : Module ℤ (M ⊗[ℤ] N) :=
  TensorProduct.instModule

/-- Graded comultiplication component
`posKostantDeg A (β₁ + β₂) →ₗ[ℤ] posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂`. -/
noncomputable def posKostantComulComponent (β₁ β₂ : B →₀ ℕ) :
    posKostantDeg A (β₁ + β₂) →ₗ[ℤ] posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂ :=
  (TensorProduct.map (posKostantProj A β₁) (posKostantProj A β₂)).comp
    ((posKostantComul A).comp (posKostantDeg A (β₁ + β₂)).subtype)

/-- Graded comultiplication component on `posKostantExclDeg A i`. -/
noncomputable def posKostantExclComulComponent (i : B) (β₁ β₂ : B →₀ ℕ) :
    posKostantExclDeg A i (β₁ + β₂) →ₗ[ℤ]
      posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂ :=
  (TensorProduct.map (posKostantExclProj A i β₁) (posKostantExclProj A i β₂)).comp
    ((posKostantExclComul A i).comp (posKostantExclDeg A i (β₁ + β₂)).subtype)

/-- Graded multiplication component
`posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂ →ₗ[ℤ] posKostantDeg A (β₁ + β₂)`. -/
noncomputable def posKostantMulComponent (β₁ β₂ : B →₀ ℕ) :
    posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂ →ₗ[ℤ] posKostantDeg A (β₁ + β₂) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩
          map_add' := fun _ _ ↦ by ext; simp [mul_add]
          map_smul' := fun r y ↦ by
            ext; change (x : SerreUEA A) * (r • (y : SerreUEA A)) =
              r • ((x : SerreUEA A) * (y : SerreUEA A))
            rw [← Int.cast_smul_eq_zsmul ℚ, mul_smul_comm, Int.cast_smul_eq_zsmul] }
      map_add' := fun _ _ ↦ by ext y; simp [add_mul]
      map_smul' := fun r x ↦ by
        ext y; change (r • (x : SerreUEA A)) * (y : SerreUEA A) =
          r • ((x : SerreUEA A) * (y : SerreUEA A))
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, Int.cast_smul_eq_zsmul] }

/-- Evaluation of `posKostantMulComponent` on a pure tensor. -/
@[simp]
theorem posKostantMulComponent_tmul (β₁ β₂ : B →₀ ℕ) (x : posKostantDeg A β₁)
    (y : posKostantDeg A β₂) :
    ((posKostantMulComponent A β₁ β₂ (x ⊗ₜ[ℤ] y) : posKostantDeg A (β₁ + β₂)) : SerreUEA A) =
      (x : SerreUEA A) * (y : SerreUEA A) := by rw [posKostantMulComponent]; rfl

/-- Graded multiplication component on `posKostantExclDeg A i`. -/
noncomputable def posKostantExclMulComponent (i : B) (β₁ β₂ : B →₀ ℕ) :
    posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂ →ₗ[ℤ]
      posKostantExclDeg A i (β₁ + β₂) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩
          map_add' := fun _ _ ↦ by ext; simp [mul_add]
          map_smul' := fun r y ↦ by
            ext; change (x : SerreUEA A) * (r • (y : SerreUEA A)) =
              r • ((x : SerreUEA A) * (y : SerreUEA A))
            rw [← Int.cast_smul_eq_zsmul ℚ, mul_smul_comm, Int.cast_smul_eq_zsmul] }
      map_add' := fun _ _ ↦ by ext y; simp [add_mul]
      map_smul' := fun r x ↦ by
        ext y; change (r • (x : SerreUEA A)) * (y : SerreUEA A) =
          r • ((x : SerreUEA A) * (y : SerreUEA A))
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, Int.cast_smul_eq_zsmul] }

/-- Evaluation of `posKostantExclMulComponent` on a pure tensor. -/
@[simp]
theorem posKostantExclMulComponent_tmul (i : B) (β₁ β₂ : B →₀ ℕ)
    (x : posKostantExclDeg A i β₁) (y : posKostantExclDeg A i β₂) :
    ((posKostantExclMulComponent A i β₁ β₂ (x ⊗ₜ[ℤ] y) :
        posKostantExclDeg A i (β₁ + β₂)) : SerreUEA A) =
      (x : SerreUEA A) * (y : SerreUEA A) := by rw [posKostantExclMulComponent]; rfl

/-- Graded antipode component on `posKostantDeg A β`. -/
noncomputable def posKostantAntipodeComponent (β : B →₀ ℕ) :
    posKostantDeg A β →ₗ[ℤ] posKostantDeg A β where
  toFun x := ⟨⟨HopfAlgebra.antipode ℚ (x : SerreUEA A), antipode_mem_posKostantSubring A x.1.2⟩,
    (mem_posKostantDeg_iff A β _).mpr
      (antipode_mem_serreUEADeg A ((mem_posKostantDeg_iff A β x.1).mp x.2))⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' r a := by
    ext; change HopfAlgebra.antipode ℚ (r • (a : SerreUEA A)) =
      r • HopfAlgebra.antipode ℚ (a : SerreUEA A)
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul]

/-- Coercion of `posKostantAntipodeComponent`. -/
@[simp]
theorem coe_posKostantAntipodeComponent (β : B →₀ ℕ) (x : posKostantDeg A β) :
    ((posKostantAntipodeComponent A β x : posKostantDeg A β) : SerreUEA A) =
      HopfAlgebra.antipode ℚ (x : SerreUEA A) := by rw [posKostantAntipodeComponent]; rfl

/-- Graded antipode component on `posKostantExclDeg A i β`. -/
noncomputable def posKostantExclAntipodeComponent (i : B) (β : B →₀ ℕ) :
    posKostantExclDeg A i β →ₗ[ℤ] posKostantExclDeg A i β where
  toFun x :=
    ⟨⟨HopfAlgebra.antipode ℚ (x : SerreUEA A), antipode_mem_posKostantExclSubring A i x.1.2⟩,
      (mem_posKostantExclDeg_iff A i β _).mpr
        (antipode_mem_serreUEADeg A ((mem_posKostantExclDeg_iff A i β x.1).mp x.2))⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' r a := by
    ext; change HopfAlgebra.antipode ℚ (r • (a : SerreUEA A)) =
      r • HopfAlgebra.antipode ℚ (a : SerreUEA A)
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, Int.cast_smul_eq_zsmul]

/-- Coercion of `posKostantExclAntipodeComponent`. -/
@[simp]
theorem coe_posKostantExclAntipodeComponent (i : B) (β : B →₀ ℕ)
    (x : posKostantExclDeg A i β) :
    ((posKostantExclAntipodeComponent A i β x : posKostantExclDeg A i β) : SerreUEA A) =
      HopfAlgebra.antipode ℚ (x : SerreUEA A) := by rw [posKostantExclAntipodeComponent]; rfl

/-- Ambient embedding of `posKostantDeg A β` into `SerreUEA A`. -/
noncomputable def posKostantDegVal (β : B →₀ ℕ) : posKostantDeg A β →ₗ[ℤ] SerreUEA A :=
  (posKostantSubring A).subtype.toAddMonoidHom.toIntLinearMap.comp (posKostantDeg A β).subtype

@[simp]
theorem posKostantDegVal_apply (β : B →₀ ℕ) (x : posKostantDeg A β) :
    posKostantDegVal A β x = (x : SerreUEA A) := by rw [posKostantDegVal]; rfl

/-- `posKostantDegVal A β` is injective. -/
theorem posKostantDegVal_injective (β : B →₀ ℕ) : Function.Injective (posKostantDegVal A β) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

/-- Ambient embedding of `posKostantExclDeg A i β` into `SerreUEA A`. -/
noncomputable def posKostantExclDegVal (i : B) (β : B →₀ ℕ) :
    posKostantExclDeg A i β →ₗ[ℤ] SerreUEA A :=
  (posKostantExclSubring A i).subtype.toAddMonoidHom.toIntLinearMap.comp
    (posKostantExclDeg A i β).subtype

@[simp]
theorem posKostantExclDegVal_apply (i : B) (β : B →₀ ℕ) (x : posKostantExclDeg A i β) :
    posKostantExclDegVal A i β x = (x : SerreUEA A) := by rw [posKostantExclDegVal]; rfl

/-- `posKostantExclDegVal A i β` is injective. -/
theorem posKostantExclDegVal_injective (i : B) (β : B →₀ ℕ) :
    Function.Injective (posKostantExclDegVal A i β) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

/-- Canonical `ℤ`-linear embedding of `posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂` into
`SerreUEA A ⊗[ℚ] SerreUEA A`. -/
noncomputable def posKostantDegTensorMap (β₁ β₂ : B →₀ ℕ) :
    posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂ →ₗ[ℤ] SerreUEA A ⊗[ℚ] SerreUEA A :=
  (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A) (SerreUEA A)).symm.toLinearMap.comp
    (TensorProduct.map (posKostantDegVal A β₁) (posKostantDegVal A β₂))

@[simp]
theorem posKostantDegTensorMap_tmul (β₁ β₂ : B →₀ ℕ) (x : posKostantDeg A β₁)
    (y : posKostantDeg A β₂) :
    posKostantDegTensorMap A β₁ β₂ (x ⊗ₜ[ℤ] y) = (x : SerreUEA A) ⊗ₜ[ℚ] (y : SerreUEA A) := by
  rw [posKostantDegTensorMap]; rfl

/-- `posKostantDegTensorMap A β₁ β₂` is injective. -/
theorem posKostantDegTensorMap_injective (β₁ β₂ : B →₀ ℕ) :
    Function.Injective (posKostantDegTensorMap A β₁ β₂) := by
  have : HasUniqueDiv (SerreUEA A) := .of_module_rat (SerreUEA A)
  have : HasUniqueDiv (posKostantDeg A β₁) :=
    Function.Injective.hasUniqueDiv (posKostantDegVal A β₁).toAddMonoidHom
      (posKostantDegVal_injective A β₁)
  have : HasUniqueDiv (posKostantDeg A β₂) :=
    Function.Injective.hasUniqueDiv (posKostantDegVal A β₂).toAddMonoidHom
      (posKostantDegVal_injective A β₂)
  refine (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A) (SerreUEA A)).symm.injective.comp
    ?_
  exact TensorProduct.map_injective_of_flat_flat' (posKostantDegVal A β₁) (posKostantDegVal A β₂)
    (posKostantDegVal_injective A β₁) (posKostantDegVal_injective A β₂)

/-- Canonical `ℤ`-linear embedding of `posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂`
into `SerreUEA A ⊗[ℚ] SerreUEA A`. -/
noncomputable def posKostantExclDegTensorMap (i : B) (β₁ β₂ : B →₀ ℕ) :
    posKostantExclDeg A i β₁ ⊗[ℤ] posKostantExclDeg A i β₂ →ₗ[ℤ] SerreUEA A ⊗[ℚ] SerreUEA A :=
  (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A) (SerreUEA A)).symm.toLinearMap.comp
    (TensorProduct.map (posKostantExclDegVal A i β₁) (posKostantExclDegVal A i β₂))

@[simp]
theorem posKostantExclDegTensorMap_tmul (i : B) (β₁ β₂ : B →₀ ℕ) (x : posKostantExclDeg A i β₁)
    (y : posKostantExclDeg A i β₂) :
    posKostantExclDegTensorMap A i β₁ β₂ (x ⊗ₜ[ℤ] y) =
      (x : SerreUEA A) ⊗ₜ[ℚ] (y : SerreUEA A) := by
  rw [posKostantExclDegTensorMap]; rfl

/-- `posKostantExclDegTensorMap A i β₁ β₂` is injective. -/
theorem posKostantExclDegTensorMap_injective (i : B) (β₁ β₂ : B →₀ ℕ) :
    Function.Injective (posKostantExclDegTensorMap A i β₁ β₂) := by
  have : HasUniqueDiv (SerreUEA A) := .of_module_rat (SerreUEA A)
  have : HasUniqueDiv (posKostantExclDeg A i β₁) :=
    Function.Injective.hasUniqueDiv (posKostantExclDegVal A i β₁).toAddMonoidHom
      (posKostantExclDegVal_injective A i β₁)
  have : HasUniqueDiv (posKostantExclDeg A i β₂) :=
    Function.Injective.hasUniqueDiv (posKostantExclDegVal A i β₂).toAddMonoidHom
      (posKostantExclDegVal_injective A i β₂)
  refine (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A) (SerreUEA A)).symm.injective.comp
    ?_
  exact TensorProduct.map_injective_of_flat_flat' (posKostantExclDegVal A i β₁)
    (posKostantExclDegVal A i β₂) (posKostantExclDegVal_injective A i β₁)
    (posKostantExclDegVal_injective A i β₂)

/-- Compatibility of `posKostantComulComponent` with the ambient rational comultiplication. -/
theorem posKostantDegTensorMap_comulComponent (β₁ β₂ : B →₀ ℕ)
    (x : posKostantDeg A (β₁ + β₂)) :
    posKostantDegTensorMap A β₁ β₂ (posKostantComulComponent A β₁ β₂ x) =
      (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
        (serreUEAProj A (natToIntRootDeg β₂))) (Coalgebra.comul (R := ℚ) (x : SerreUEA A)) := by
  have hcomm : ∀ t : posKostantSubring A ⊗[ℤ] posKostantSubring A,
      posKostantDegTensorMap A β₁ β₂
          ((TensorProduct.map (posKostantProj A β₁) (posKostantProj A β₂)) t) =
        (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
          (serreUEAProj A (natToIntRootDeg β₂))) (posKostantTensorMap A t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  rw [posKostantComulComponent]
  change posKostantDegTensorMap A β₁ β₂
      ((TensorProduct.map (posKostantProj A β₁) (posKostantProj A β₂)) (posKostantComul A x.1)) = _
  rw [hcomm, posKostantTensorMap_posKostantComul]

/-- Compatibility of `posKostantExclComulComponent` with the ambient rational comultiplication. -/
theorem posKostantExclDegTensorMap_comulComponent (i : B) (β₁ β₂ : B →₀ ℕ)
    (x : posKostantExclDeg A i (β₁ + β₂)) :
    posKostantExclDegTensorMap A i β₁ β₂ (posKostantExclComulComponent A i β₁ β₂ x) =
      (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
        (serreUEAProj A (natToIntRootDeg β₂))) (Coalgebra.comul (R := ℚ) (x : SerreUEA A)) := by
  have hcomm : ∀ t : posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i,
      posKostantExclDegTensorMap A i β₁ β₂
          ((TensorProduct.map (posKostantExclProj A i β₁) (posKostantExclProj A i β₂)) t) =
        (TensorProduct.map (serreUEAProj A (natToIntRootDeg β₁))
          (serreUEAProj A (natToIntRootDeg β₂))) (posKostantExclTensorMap A i t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b => simp
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
  rw [posKostantExclComulComponent]
  change posKostantExclDegTensorMap A i β₁ β₂
      ((TensorProduct.map (posKostantExclProj A i β₁) (posKostantExclProj A i β₂))
        (posKostantExclComul A i x.1)) = _
  rw [hcomm, posKostantExclTensorMap_posKostantExclComul]

private theorem comul_prod_mem_span_serreUEADeg (l : List (Σ δ : B →₀ ℤ, serreLieDeg A δ)) :
    Coalgebra.comul (R := ℚ)
        (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : Matrix.ToLieAlgebra ℚ A)).prod ∈
      Submodule.span ℚ {t : SerreUEA A ⊗[ℚ] SerreUEA A | ∃ δ₁ δ₂ : B →₀ ℤ,
        δ₁ + δ₂ = (l.map Sigma.fst).sum ∧ ∃ a ∈ serreUEADeg A δ₁, ∃ b ∈ serreUEADeg A δ₂,
          t = a ⊗ₜ[ℚ] b} := by
  induction l with
  | nil =>
    have h1 : Coalgebra.comul (R := ℚ) (1 : SerreUEA A) = 1 ⊗ₜ[ℚ] 1 := by
      rw [← Bialgebra.comulAlgHom_apply (R := ℚ), map_one]; rfl
    simp only [List.map_nil, List.prod_nil, List.sum_nil, h1]
    exact Submodule.subset_span ⟨0, 0, add_zero 0, 1, SetLike.one_mem_graded _,
      1, SetLike.one_mem_graded _, rfl⟩
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Bialgebra.comul_mul,
      TauCeti.UniversalEnvelopingAlgebra.comul_ι]
    set S := Submodule.span ℚ {t : SerreUEA A ⊗[ℚ] SerreUEA A | ∃ δ₁ δ₂ : B →₀ ℤ,
      δ₁ + δ₂ = (l.map Sigma.fst).sum ∧ ∃ a ∈ serreUEADeg A δ₁, ∃ b ∈ serreUEADeg A δ₂,
        t = a ⊗ₜ[ℚ] b}
    have hleft : ∀ t ∈ S, (UniversalEnvelopingAlgebra.ι ℚ (a.2 : Matrix.ToLieAlgebra ℚ A) ⊗ₜ[ℚ] 1 +
        1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ (a.2 : Matrix.ToLieAlgebra ℚ A)) * t ∈
      Submodule.span ℚ {t : SerreUEA A ⊗[ℚ] SerreUEA A | ∃ δ₁ δ₂ : B →₀ ℤ,
        δ₁ + δ₂ = a.1 + (l.map Sigma.fst).sum ∧
          ∃ u ∈ serreUEADeg A δ₁, ∃ v ∈ serreUEADeg A δ₂, t = u ⊗ₜ[ℚ] v} := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem _ ht =>
        obtain ⟨δ₁, δ₂, hsum, u, hu, v, hv, rfl⟩ := ht
        rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul]
        refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
        · exact ⟨a.1 + δ₁, δ₂, by rw [add_assoc, hsum], _,
            SetLike.mul_mem_graded (ι_mem_serreUEADeg A a.2.property) hu, v, hv, rfl⟩
        · exact ⟨δ₁, a.1 + δ₂, by rw [← hsum]; abel, u, hu, _,
            SetLike.mul_mem_graded (ι_mem_serreUEADeg A a.2.property) hv, rfl⟩
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul r _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h1
    exact hleft _ ih

private theorem proj_comul_eq_zero_of_ne {δ δ₁ δ₂ : B →₀ ℤ} {u : SerreUEA A}
    (hu : u ∈ serreUEADeg A δ) (hne : δ₁ + δ₂ ≠ δ) :
    (TensorProduct.map (serreUEAProj A δ₁) (serreUEAProj A δ₂))
        (Coalgebra.comul (R := ℚ) u) = 0 := by
  let p : Submodule ℚ (SerreUEA A) :=
    { carrier := {v | (TensorProduct.map (serreUEAProj A δ₁) (serreUEAProj A δ₂))
        (Coalgebra.comul (R := ℚ) v) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_smul, map_smul, ha, smul_zero] }
  refine (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff (serreLieDeg A) δ p).mpr
    ?_ hu
  intro l hl
  have hmem := comul_prod_mem_span_serreUEADeg A l
  rw [hl] at hmem
  change (TensorProduct.map (serreUEAProj A δ₁) (serreUEAProj A δ₂)) _ = 0
  have hzero : ∀ t ∈ Submodule.span ℚ {t : SerreUEA A ⊗[ℚ] SerreUEA A | ∃ γ₁ γ₂ : B →₀ ℤ,
      γ₁ + γ₂ = δ ∧ ∃ a ∈ serreUEADeg A γ₁, ∃ b ∈ serreUEADeg A γ₂, t = a ⊗ₜ[ℚ] b},
      (TensorProduct.map (serreUEAProj A δ₁) (serreUEAProj A δ₂)) t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem _ ht =>
      obtain ⟨γ₁, γ₂, hsum, a, ha, b, hb, rfl⟩ := ht
      rw [TensorProduct.map_tmul]
      by_cases h1 : γ₁ = δ₁
      · subst h1
        have h2 : γ₂ ≠ δ₂ := fun h ↦ hne (by rw [← hsum, h])
        rw [serreUEAProj_of_mem_ne A hb h2, TensorProduct.tmul_zero]
      · rw [serreUEAProj_of_mem_ne A ha h1, TensorProduct.zero_tmul]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul r _ _ h1 => rw [map_smul, h1, smul_zero]
  exact hzero _ hmem

private theorem tensor_graded_decompose {M : Type*} [AddCommGroup M] (D : (B →₀ ℕ) → Submodule ℤ M)
    (hD : DirectSum.IsInternal D) (P : (B →₀ ℕ) → (M →ₗ[ℤ] M))
    (hP_same : ∀ β {x}, x ∈ D β → P β x = x)
    (hP_ne : ∀ β δ {x}, x ∈ D δ → δ ≠ β → P β x = 0)
    (t : M ⊗[ℤ] M) :
    ∃ s : Finset (B →₀ ℕ), ∀ s' : Finset (B →₀ ℕ), s ⊆ s' →
      t = ∑ β₁ ∈ s', ∑ β₂ ∈ s',
        TensorProduct.map (P β₁) (P β₂) t := by
  classical
  let _ : DirectSum.Decomposition D := hD.chooseDecomposition
  have hmem_decomp : ∀ (a : M) (s' : Finset (B →₀ ℕ)),
      (DirectSum.decompose D a).support ⊆ s' →
      a = ∑ β ∈ s', P β a := by
    intro a s' hs'
    have ha0 : a = ∑ β ∈ s', ((DirectSum.decompose D a β : D β) : M) := by
      rw [← Finset.sum_subset hs' (fun β _ hnot ↦ by
        simp [DFinsupp.notMem_support_iff.mp hnot])]
      exact (DirectSum.sum_support_decompose D a).symm
    conv_lhs => rw [ha0]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hsum_a : a = ∑ δ ∈ (DirectSum.decompose D a).support, (DirectSum.decompose D a δ : M) :=
      (DirectSum.sum_support_decompose D a).symm
    conv_rhs => rw [hsum_a, map_sum]
    by_cases hmem : β ∈ (DirectSum.decompose D a).support
    · rw [Finset.sum_eq_single β]
      · exact (hP_same β (DirectSum.decompose D a β).2).symm
      · intro δ _ hδ; exact hP_ne β δ (DirectSum.decompose D a δ).2 hδ
      · intro habs; exact absurd hmem habs
    · rw [Finset.sum_eq_zero, DFinsupp.notMem_support_iff.mp hmem]
      · rfl
      · intro δ hδ; exact hP_ne β δ (DirectSum.decompose D a δ).2 (fun h ↦ hmem (h ▸ hδ))
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨(DirectSum.decompose D a).support ∪ (DirectSum.decompose D b).support, fun s' hs' ↦ ?_⟩
    have ha := hmem_decomp a s' (Finset.subset_union_left.trans hs')
    have hb := hmem_decomp b s' (Finset.subset_union_right.trans hs')
    conv_lhs => rw [ha, hb, TensorProduct.sum_tmul]
    simp_rw [TensorProduct.tmul_sum, TensorProduct.map_tmul]
  | add t₁ t₂ ht₁ ht₂ =>
    obtain ⟨s₁, hs₁⟩ := ht₁
    obtain ⟨s₂, hs₂⟩ := ht₂
    refine ⟨s₁ ∪ s₂, fun s' hs' ↦ ?_⟩
    conv_lhs => rw [hs₁ s' (Finset.subset_union_left.trans hs'),
      hs₂ s' (Finset.subset_union_right.trans hs')]
    simp only [map_add, Finset.sum_add_distrib]

/-- Graded antidiagonal decomposition of `posKostantComul A x` for `x ∈ posKostantDeg A γ`. -/
theorem posKostantComul_eq_sum_antidiagonal (γ : B →₀ ℕ) (x : posKostantDeg A γ) :
    posKostantComul A x.1 =
      ∑ p ∈ Finset.antidiagonal γ,
        (TensorProduct.map (posKostantDeg A p.1).subtype (posKostantDeg A p.2).subtype)
          ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2))
            (posKostantComul A x.1)) := by
  classical
  let P : (B →₀ ℕ) → (posKostantSubring A →ₗ[ℤ] posKostantSubring A) :=
    fun β ↦ (posKostantDeg A β).subtype.comp (posKostantProj A β)
  obtain ⟨s, hs⟩ := tensor_graded_decompose (posKostantDeg A) (isInternal_posKostantDeg A) P
    (fun β _ hx ↦ by simp [P, posKostantProj_of_mem A hx])
    (fun β δ _ hx hne ↦ by simp [P, posKostantProj_of_mem_ne A hx hne])
    (posKostantComul A x.1)
  let s' := s ∪ (Finset.antidiagonal γ).image Prod.fst ∪ (Finset.antidiagonal γ).image Prod.snd
  have hs'_eq := hs s' (Finset.subset_union_left.trans Finset.subset_union_left)
  have hsub : Finset.antidiagonal γ ⊆ s' ×ˢ s' := fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  conv_lhs => rw [hs'_eq, ← Finset.sum_product']
  have hP_eq : ∀ p : (B →₀ ℕ) × (B →₀ ℕ),
      TensorProduct.map (P p.1) (P p.2) =
        (TensorProduct.map (posKostantDeg A p.1).subtype (posKostantDeg A p.2).subtype).comp
          (TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2)) := fun p ↦ by
    apply TensorProduct.ext'; intro a b; rfl
  simp_rw [hP_eq, LinearMap.comp_apply]
  symm
  refine Finset.sum_subset hsub fun p _ hp_not ↦ ?_
  have hne : p.1 + p.2 ≠ γ := fun h ↦ hp_not (Finset.mem_antidiagonal.mpr h)
  have hzero_rat :
      posKostantDegTensorMap A p.1 p.2
          ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2))
            (posKostantComul A x.1)) = 0 := by
    have hcomm : ∀ t : posKostantSubring A ⊗[ℤ] posKostantSubring A,
        posKostantDegTensorMap A p.1 p.2
            ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2)) t) =
          (TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
            (serreUEAProj A (natToIntRootDeg p.2)))
            (posKostantTensorMap A t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
    rw [hcomm, posKostantTensorMap_posKostantComul]
    exact proj_comul_eq_zero_of_ne A ((mem_posKostantDeg_iff A γ _).mp x.2) (by
      intro hadd; apply hne; apply natToIntRootDeg_injective
      rw [natToIntRootDeg_add]; exact hadd)
  have hzero := (posKostantDegTensorMap_injective A p.1 p.2)
    (hzero_rat.trans (map_zero _).symm)
  rw [hzero, map_zero]

/-- Graded antidiagonal decomposition of `posKostantExclComul A i x` for
`x ∈ posKostantExclDeg A i γ`. -/
theorem posKostantExclComul_eq_sum_antidiagonal (i : B) (γ : B →₀ ℕ)
    (x : posKostantExclDeg A i γ) :
    posKostantExclComul A i x.1 =
      ∑ p ∈ Finset.antidiagonal γ,
        (TensorProduct.map (posKostantExclDeg A i p.1).subtype
            (posKostantExclDeg A i p.2).subtype)
          ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2))
            (posKostantExclComul A i x.1)) := by
  classical
  let P : (B →₀ ℕ) → (posKostantExclSubring A i →ₗ[ℤ] posKostantExclSubring A i) :=
    fun β ↦ (posKostantExclDeg A i β).subtype.comp (posKostantExclProj A i β)
  obtain ⟨s, hs⟩ := tensor_graded_decompose (posKostantExclDeg A i)
    (isInternal_posKostantExclDeg A i) P
    (fun β _ hx ↦ by simp [P, posKostantExclProj_of_mem A i hx])
    (fun β δ _ hx hne ↦ by simp [P, posKostantExclProj_of_mem_ne A i hx hne])
    (posKostantExclComul A i x.1)
  let s' := s ∪ (Finset.antidiagonal γ).image Prod.fst ∪ (Finset.antidiagonal γ).image Prod.snd
  have hs'_eq := hs s' (Finset.subset_union_left.trans Finset.subset_union_left)
  have hsub : Finset.antidiagonal γ ⊆ s' ×ˢ s' := fun p hp ↦ Finset.mem_product.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  conv_lhs => rw [hs'_eq, ← Finset.sum_product']
  have hP_eq : ∀ p : (B →₀ ℕ) × (B →₀ ℕ),
      TensorProduct.map (P p.1) (P p.2) =
        (TensorProduct.map (posKostantExclDeg A i p.1).subtype
            (posKostantExclDeg A i p.2).subtype).comp
          (TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2)) :=
    fun p ↦ by apply TensorProduct.ext'; intro a b; rfl
  simp_rw [hP_eq, LinearMap.comp_apply]
  symm
  refine Finset.sum_subset hsub fun p _ hp_not ↦ ?_
  have hne : p.1 + p.2 ≠ γ := fun h ↦ hp_not (Finset.mem_antidiagonal.mpr h)
  have hzero_rat :
      posKostantExclDegTensorMap A i p.1 p.2
          ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2))
            (posKostantExclComul A i x.1)) = 0 := by
    have hcomm : ∀ t : posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i,
        posKostantExclDegTensorMap A i p.1 p.2
            ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2)) t) =
          (TensorProduct.map (serreUEAProj A (natToIntRootDeg p.1))
            (serreUEAProj A (natToIntRootDeg p.2)))
            (posKostantExclTensorMap A i t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b => simp
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
    rw [hcomm, posKostantExclTensorMap_posKostantExclComul]
    exact proj_comul_eq_zero_of_ne A ((mem_posKostantExclDeg_iff A i γ _).mp x.2) (by
      intro hadd; apply hne; apply natToIntRootDeg_injective
      rw [natToIntRootDeg_add]; exact hadd)
  have hzero := (posKostantExclDegTensorMap_injective A i p.1 p.2)
    (hzero_rat.trans (map_zero _).symm)
  rw [hzero, map_zero]

/-- Rational counit vanishes on nonzero homogeneous degrees of `SerreUEA A`. -/
theorem counit_eq_zero_of_mem_serreUEADeg_ne_zero {γ : B →₀ ℤ} (hγ : γ ≠ 0) {u : SerreUEA A}
    (hu : u ∈ serreUEADeg A γ) :
    Coalgebra.counit (R := ℚ) u = 0 := by
  let p : Submodule ℚ (SerreUEA A) :=
    { carrier := {v | Coalgebra.counit (R := ℚ) v = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_smul, ha, smul_zero] }
  refine (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff (serreLieDeg A) γ p).mpr
    ?_ hu
  intro l hl
  change Coalgebra.counit (R := ℚ) _ = 0
  cases l with
  | nil => simp at hl; exact absurd hl.symm hγ
  | cons a l =>
    simp only [List.map_cons, List.prod_cons, Bialgebra.counit_mul,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul]

private theorem posKostantDegTensorMap_proj_eq (p : (B →₀ ℕ) × (B →₀ ℕ))
    (t : posKostantSubring A ⊗[ℤ] posKostantSubring A) :
    posKostantDegTensorMap A p.1 p.2
        ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2)) t) =
      posKostantTensorMap A
        ((TensorProduct.map (posKostantDeg A p.1).subtype (posKostantDeg A p.2).subtype)
          ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2)) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, posKostantDegTensorMap_tmul,
      posKostantTensorMap_tmul]; rfl
  | add _ _ h1 h2 => simp only [map_add, h1, h2]

private theorem posKostantExclDegTensorMap_proj_eq (i : B) (p : (B →₀ ℕ) × (B →₀ ℕ))
    (t : posKostantExclSubring A i ⊗[ℤ] posKostantExclSubring A i) :
    posKostantExclDegTensorMap A i p.1 p.2
        ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2)) t) =
      posKostantExclTensorMap A i
        ((TensorProduct.map (posKostantExclDeg A i p.1).subtype
            (posKostantExclDeg A i p.2).subtype)
          ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2)) t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, posKostantExclDegTensorMap_tmul,
      posKostantExclTensorMap_tmul]; rfl
  | add _ _ h1 h2 => simp only [map_add, h1, h2]

/-- Graded left antipode identity in `posKostantSubring A`:
`∑_{p ∈ antidiagonal γ} S(x_{(1)}) * x_{(2)} = 0` for `γ ≠ 0`. -/
theorem posKostantAntipode_sum_left {γ : B →₀ ℕ} (hγ : γ ≠ 0) (x : posKostantDeg A γ) :
    ∑ p ∈ Finset.antidiagonal γ,
      ((posKostantMulComponent A p.1 p.2
        ((TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id)
          ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2))
            (posKostantComul A x.1))) : posKostantDeg A (p.1 + p.2)) :
          posKostantSubring A) = 0 := by
  apply Subtype.ext
  change ((posKostantSubring A).subtype.toAddMonoidHom (∑ p ∈ Finset.antidiagonal γ, _) :
    SerreUEA A) = 0
  rw [map_sum]
  have hmul : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ)) (t : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2),
      (((posKostantMulComponent A p.1 p.2
          ((TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id) t) :
          posKostantDeg A (p.1 + p.2)) : posKostantSubring A) : SerreUEA A) =
        LinearMap.mul' ℚ (SerreUEA A) ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).rTensor
          (SerreUEA A) (posKostantDegTensorMap A p.1 p.2 t)) := fun p t ↦ by
    have hlm : (posKostantDegVal A (p.1 + p.2)).comp
        ((posKostantMulComponent A p.1 p.2).comp
          (TensorProduct.map (posKostantAntipodeComponent A p.1) LinearMap.id)) =
        (((LinearMap.mul' ℚ (SerreUEA A)).comp
          ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).rTensor (SerreUEA A))).restrictScalars
            ℤ).comp (posKostantDegTensorMap A p.1 p.2) := by
      apply TensorProduct.ext'; intro a b; simp
    exact LinearMap.congr_fun hlm t
  simp_rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Subring.coe_subtype,
    hmul, posKostantDegTensorMap_proj_eq, ← map_sum,
    ← posKostantComul_eq_sum_antidiagonal A γ x, posKostantTensorMap_posKostantComul]
  rw [HopfAlgebra.mul_antipode_rTensor_comul_apply,
    counit_eq_zero_of_mem_serreUEADeg_ne_zero A
      (fun h ↦ hγ (natToIntRootDeg_injective (h.trans (natToIntRootDeg_zero).symm)))
      ((mem_posKostantDeg_iff A γ _).mp x.2), map_zero]

/-- Graded right antipode identity in `posKostantSubring A`:
`∑_{p ∈ antidiagonal γ} x_{(1)} * S(x_{(2)}) = 0` for `γ ≠ 0`. -/
theorem posKostantAntipode_sum_right {γ : B →₀ ℕ} (hγ : γ ≠ 0) (x : posKostantDeg A γ) :
    ∑ p ∈ Finset.antidiagonal γ,
      ((posKostantMulComponent A p.1 p.2
        ((TensorProduct.map LinearMap.id (posKostantAntipodeComponent A p.2))
          ((TensorProduct.map (posKostantProj A p.1) (posKostantProj A p.2))
            (posKostantComul A x.1))) : posKostantDeg A (p.1 + p.2)) :
          posKostantSubring A) = 0 := by
  apply Subtype.ext
  change ((posKostantSubring A).subtype.toAddMonoidHom (∑ p ∈ Finset.antidiagonal γ, _) :
    SerreUEA A) = 0
  rw [map_sum]
  have hmul : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ)) (t : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2),
      (((posKostantMulComponent A p.1 p.2
          ((TensorProduct.map LinearMap.id (posKostantAntipodeComponent A p.2)) t) :
          posKostantDeg A (p.1 + p.2)) : posKostantSubring A) : SerreUEA A) =
        LinearMap.mul' ℚ (SerreUEA A) ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).lTensor
          (SerreUEA A) (posKostantDegTensorMap A p.1 p.2 t)) := fun p t ↦ by
    have hlm : (posKostantDegVal A (p.1 + p.2)).comp
        ((posKostantMulComponent A p.1 p.2).comp
          (TensorProduct.map LinearMap.id (posKostantAntipodeComponent A p.2))) =
        (((LinearMap.mul' ℚ (SerreUEA A)).comp
          ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).lTensor (SerreUEA A))).restrictScalars
            ℤ).comp (posKostantDegTensorMap A p.1 p.2) := by
      apply TensorProduct.ext'; intro a b; simp
    exact LinearMap.congr_fun hlm t
  simp_rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Subring.coe_subtype,
    hmul, posKostantDegTensorMap_proj_eq, ← map_sum,
    ← posKostantComul_eq_sum_antidiagonal A γ x, posKostantTensorMap_posKostantComul]
  rw [HopfAlgebra.mul_antipode_lTensor_comul_apply,
    counit_eq_zero_of_mem_serreUEADeg_ne_zero A
      (fun h ↦ hγ (natToIntRootDeg_injective (h.trans (natToIntRootDeg_zero).symm)))
      ((mem_posKostantDeg_iff A γ _).mp x.2), map_zero]

/-- Graded left antipode identity in `posKostantExclSubring A i`:
`∑_{p ∈ antidiagonal γ} S(x_{(1)}) * x_{(2)} = 0` for `γ ≠ 0`. -/
theorem posKostantExclAntipode_sum_left (i : B) {γ : B →₀ ℕ} (hγ : γ ≠ 0)
    (x : posKostantExclDeg A i γ) :
    ∑ p ∈ Finset.antidiagonal γ,
      ((posKostantExclMulComponent A i p.1 p.2
        ((TensorProduct.map (posKostantExclAntipodeComponent A i p.1) LinearMap.id)
          ((TensorProduct.map (posKostantExclProj A i p.1) (posKostantExclProj A i p.2))
            (posKostantExclComul A i x.1))) : posKostantExclDeg A i (p.1 + p.2)) :
          posKostantExclSubring A i) = 0 := by
  apply Subtype.ext
  change ((posKostantExclSubring A i).subtype.toAddMonoidHom (∑ p ∈ Finset.antidiagonal γ, _) :
    SerreUEA A) = 0
  rw [map_sum]
  have hmul : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ))
      (t : posKostantExclDeg A i p.1 ⊗[ℤ] posKostantExclDeg A i p.2),
      (((posKostantExclMulComponent A i p.1 p.2
          ((TensorProduct.map (posKostantExclAntipodeComponent A i p.1) LinearMap.id) t) :
          posKostantExclDeg A i (p.1 + p.2)) : posKostantExclSubring A i) : SerreUEA A) =
        LinearMap.mul' ℚ (SerreUEA A) ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).rTensor
          (SerreUEA A) (posKostantExclDegTensorMap A i p.1 p.2 t)) := fun p t ↦ by
    have hlm : (posKostantExclDegVal A i (p.1 + p.2)).comp
        ((posKostantExclMulComponent A i p.1 p.2).comp
          (TensorProduct.map (posKostantExclAntipodeComponent A i p.1) LinearMap.id)) =
        (((LinearMap.mul' ℚ (SerreUEA A)).comp
          ((HopfAlgebra.antipode ℚ (A := SerreUEA A)).rTensor (SerreUEA A))).restrictScalars
            ℤ).comp (posKostantExclDegTensorMap A i p.1 p.2) := by
      apply TensorProduct.ext'; intro a b; simp
    exact LinearMap.congr_fun hlm t
  simp_rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Subring.coe_subtype,
    hmul, posKostantExclDegTensorMap_proj_eq, ← map_sum,
    ← posKostantExclComul_eq_sum_antidiagonal A i γ x,
    posKostantExclTensorMap_posKostantExclComul]
  rw [HopfAlgebra.mul_antipode_rTensor_comul_apply,
    counit_eq_zero_of_mem_serreUEADeg_ne_zero A
      (fun h ↦ hγ (natToIntRootDeg_injective (h.trans (natToIntRootDeg_zero).symm)))
      ((mem_posKostantExclDeg_iff A i γ _).mp x.2), map_zero]

/-- Integral counit map on `posKostantDeg A 0`. -/
noncomputable def posKostantCounit : posKostantDeg A 0 →ₗ[ℤ] ℤ where
  toFun x := TauCeti.UniversalEnvelopingAlgebra.kostantFormCounit
    (TauCeti.serreRootGenerator A) (serreH ℚ A)
    ⟨(x : SerreUEA A), TauCeti.serreKostantForm_def A ▸
      ((mem_posKostantSubring_iff A).mp x.1.2).1⟩
  map_add' a b := by
    have ha : (⟨((a + b : posKostantDeg A 0) : SerreUEA A),
        TauCeti.serreKostantForm_def A ▸
          ((mem_posKostantSubring_iff A).mp (a + b).1.2).1⟩ :
        kostantForm (TauCeti.serreRootGenerator A) (serreH ℚ A)) =
        ⟨(a : SerreUEA A), TauCeti.serreKostantForm_def A ▸
          ((mem_posKostantSubring_iff A).mp a.1.2).1⟩ +
          ⟨(b : SerreUEA A), TauCeti.serreKostantForm_def A ▸
            ((mem_posKostantSubring_iff A).mp b.1.2).1⟩ := rfl
    change TauCeti.UniversalEnvelopingAlgebra.kostantFormCounit _ _ _ = _ + _
    rw [ha, map_add]
  map_smul' r a := by
    have ha : (⟨((r • a : posKostantDeg A 0) : SerreUEA A),
        TauCeti.serreKostantForm_def A ▸
          ((mem_posKostantSubring_iff A).mp (r • a).1.2).1⟩ :
        kostantForm (TauCeti.serreRootGenerator A) (serreH ℚ A)) =
        r • ⟨(a : SerreUEA A), TauCeti.serreKostantForm_def A ▸
          ((mem_posKostantSubring_iff A).mp a.1.2).1⟩ := by
      apply Subtype.ext; simp only [zsmul_eq_mul, Subring.coe_mul]; rfl
    change TauCeti.UniversalEnvelopingAlgebra.kostantFormCounit _ _ _ = _
    rw [ha, map_zsmul]; rfl

@[simp]
theorem intCast_posKostantCounit (x : posKostantDeg A 0) :
    ((posKostantCounit A x : ℤ) : ℚ) = Coalgebra.counit (R := ℚ) (x : SerreUEA A) := by
  rw [posKostantCounit]
  exact TauCeti.UniversalEnvelopingAlgebra.intCast_kostantFormCounit_apply _ _ _

private theorem posKostantDegVal_lid_counit_rTensor (β : B →₀ ℕ)
    (t : posKostantDeg A 0 ⊗[ℤ] posKostantDeg A β) :
    posKostantDegVal A β
        (TensorProduct.lid ℤ (posKostantDeg A β)
          ((posKostantCounit A).rTensor (posKostantDeg A β) t)) =
      TensorProduct.lid ℚ (SerreUEA A)
        ((Coalgebra.counit (R := ℚ)).rTensor (SerreUEA A)
          (posKostantDegTensorMap A 0 β t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, posKostantDegTensorMap_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, posKostantDegVal_apply]
    change ((posKostantCounit A a : ℤ) : ℚ) • (b : SerreUEA A) =
      Coalgebra.counit (R := ℚ) (a : SerreUEA A) • (b : SerreUEA A)
    rw [intCast_posKostantCounit]
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearEquiv.map_add, map_add, hx, hy]
    have hR : posKostantDegTensorMap A 0 β (x + y) =
        posKostantDegTensorMap A 0 β x + posKostantDegTensorMap A 0 β y := map_add _ x y
    rw [hR, LinearMap.map_add, LinearEquiv.map_add]

private theorem posKostantDegVal_rid_counit_lTensor (β : B →₀ ℕ)
    (t : posKostantDeg A β ⊗[ℤ] posKostantDeg A 0) :
    posKostantDegVal A β
        (TensorProduct.rid ℤ (posKostantDeg A β)
          ((posKostantCounit A).lTensor (posKostantDeg A β) t)) =
      TensorProduct.rid ℚ (SerreUEA A)
        ((Coalgebra.counit (R := ℚ)).lTensor (SerreUEA A)
          (posKostantDegTensorMap A β 0 t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, posKostantDegTensorMap_tmul,
      LinearMap.lTensor_tmul, TensorProduct.rid_tmul, posKostantDegVal_apply]
    change ((posKostantCounit A b : ℤ) : ℚ) • (a : SerreUEA A) =
      Coalgebra.counit (R := ℚ) (b : SerreUEA A) • (a : SerreUEA A)
    rw [intCast_posKostantCounit]
  | add x y hx hy =>
    rw [LinearMap.map_add, LinearEquiv.map_add, map_add, hx, hy]
    have hR : posKostantDegTensorMap A β 0 (x + y) =
        posKostantDegTensorMap A β 0 x + posKostantDegTensorMap A β 0 y := map_add _ x y
    rw [hR, LinearMap.map_add, LinearEquiv.map_add]

/-- Left counit identity on `posKostantComulComponent A 0 β`. -/
theorem posKostantComulComponent_counit_left (β : B →₀ ℕ) (x : posKostantDeg A β) :
    TensorProduct.lid ℤ (posKostantDeg A β)
        ((posKostantCounit A).rTensor (posKostantDeg A β)
          (posKostantComulComponent A 0 β ⟨x.1, by simp [x.2]⟩)) = x := by
  apply posKostantDegVal_injective A β
  rw [posKostantDegVal_lid_counit_rTensor, posKostantDegTensorMap_comulComponent,
    posKostantDegVal_apply]
  have hkill : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ)), p.1 ≠ 0 →
      ∀ t : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2,
        (Coalgebra.counit (R := ℚ)).rTensor (SerreUEA A)
          (posKostantDegTensorMap A p.1 p.2 t) = 0 := fun p hp1 t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [posKostantDegTensorMap_tmul, LinearMap.rTensor_tmul,
        counit_eq_zero_of_mem_serreUEADeg_ne_zero A
          (fun h ↦ hp1 (natToIntRootDeg_injective (h.trans (natToIntRootDeg_zero).symm)))
          ((mem_posKostantDeg_iff A p.1 _).mp a.2), TensorProduct.zero_tmul]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hlid : TensorProduct.lid ℚ (SerreUEA A)
      ((Coalgebra.counit (R := ℚ)).rTensor (SerreUEA A)
        (Coalgebra.comul (R := ℚ) (x : SerreUEA A))) = (x : SerreUEA A) := by simp
  conv_rhs => rw [← hlid, ← posKostantTensorMap_posKostantComul A x.1]
  rw [posKostantComul_eq_sum_antidiagonal A β x, map_sum, map_sum, map_sum]
  rw [Finset.sum_eq_single ((0 : B →₀ ℕ), β)]
  · rw [← posKostantDegTensorMap_proj_eq A ((0 : B →₀ ℕ), β) (posKostantComul A x.1)]
    change TensorProduct.lid ℚ (SerreUEA A) ((Coalgebra.counit (R := ℚ)).rTensor (SerreUEA A)
      ((TensorProduct.map (serreUEAProj A (natToIntRootDeg 0))
        (serreUEAProj A (natToIntRootDeg β))) (Coalgebra.comul (R := ℚ) (x : SerreUEA A)))) =
      TensorProduct.lid ℚ (SerreUEA A) ((Coalgebra.counit (R := ℚ)).rTensor (SerreUEA A)
        (posKostantDegTensorMap A 0 β (posKostantComulComponent A 0 β ⟨x.1, by simp [x.2]⟩)))
    rw [posKostantDegTensorMap_comulComponent]
  · intro p hp_mem hp
    rw [← posKostantDegTensorMap_proj_eq A p (posKostantComul A x.1)]
    have hp1 : p.1 ≠ 0 := fun hp0 ↦ hp (by
      have hp_sum := Finset.mem_antidiagonal.mp hp_mem
      rw [hp0, zero_add] at hp_sum; exact Prod.ext hp0 hp_sum)
    rw [hkill p hp1 _, map_zero]
  · intro habs; exact absurd (Finset.mem_antidiagonal.mpr (zero_add β)) habs

/-- Right counit identity on `posKostantComulComponent A β 0`. -/
theorem posKostantComulComponent_counit_right (β : B →₀ ℕ) (x : posKostantDeg A β) :
    TensorProduct.rid ℤ (posKostantDeg A β)
        ((posKostantCounit A).lTensor (posKostantDeg A β)
          (posKostantComulComponent A β 0 ⟨x.1, by simp [x.2]⟩)) = x := by
  apply posKostantDegVal_injective A β
  rw [posKostantDegVal_rid_counit_lTensor, posKostantDegTensorMap_comulComponent,
    posKostantDegVal_apply]
  have hkill : ∀ (p : (B →₀ ℕ) × (B →₀ ℕ)), p.2 ≠ 0 →
      ∀ t : posKostantDeg A p.1 ⊗[ℤ] posKostantDeg A p.2,
        (Coalgebra.counit (R := ℚ)).lTensor (SerreUEA A)
          (posKostantDegTensorMap A p.1 p.2 t) = 0 := fun p hp2 t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [posKostantDegTensorMap_tmul, LinearMap.lTensor_tmul,
        counit_eq_zero_of_mem_serreUEADeg_ne_zero A
          (fun h ↦ hp2 (natToIntRootDeg_injective (h.trans (natToIntRootDeg_zero).symm)))
          ((mem_posKostantDeg_iff A p.2 _).mp b.2), TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have hrid : TensorProduct.rid ℚ (SerreUEA A)
      ((Coalgebra.counit (R := ℚ)).lTensor (SerreUEA A)
        (Coalgebra.comul (R := ℚ) (x : SerreUEA A))) = (x : SerreUEA A) := by simp
  conv_rhs => rw [← hrid, ← posKostantTensorMap_posKostantComul A x.1]
  rw [posKostantComul_eq_sum_antidiagonal A β x, map_sum, map_sum, map_sum]
  rw [Finset.sum_eq_single (β, (0 : B →₀ ℕ))]
  · rw [← posKostantDegTensorMap_proj_eq A (β, (0 : B →₀ ℕ)) (posKostantComul A x.1)]
    change TensorProduct.rid ℚ (SerreUEA A) ((Coalgebra.counit (R := ℚ)).lTensor (SerreUEA A)
      ((TensorProduct.map (serreUEAProj A (natToIntRootDeg β))
        (serreUEAProj A (natToIntRootDeg 0))) (Coalgebra.comul (R := ℚ) (x : SerreUEA A)))) =
      TensorProduct.rid ℚ (SerreUEA A) ((Coalgebra.counit (R := ℚ)).lTensor (SerreUEA A)
        (posKostantDegTensorMap A β 0 (posKostantComulComponent A β 0 ⟨x.1, by simp [x.2]⟩)))
    rw [posKostantDegTensorMap_comulComponent]
  · intro p hp_mem hp
    rw [← posKostantDegTensorMap_proj_eq A p (posKostantComul A x.1)]
    have hp2 : p.2 ≠ 0 := fun hp0 ↦ hp (by
      have hp_sum := Finset.mem_antidiagonal.mp hp_mem
      rw [hp0, add_zero] at hp_sum; exact Prod.ext hp_sum hp0)
    rw [hkill p hp2 _, map_zero]
  · intro habs; exact absurd (Finset.mem_antidiagonal.mpr (add_zero β)) habs

/-- Canonical `ℤ`-linear embedding of a triple tensor product of graded pieces into
`SerreUEA A ⊗[ℚ] (SerreUEA A ⊗[ℚ] SerreUEA A)`. -/
noncomputable def posKostantDegTripleMap (β₁ β₂ β₃ : B →₀ ℕ) :
    posKostantDeg A β₁ ⊗[ℤ] (posKostantDeg A β₂ ⊗[ℤ] posKostantDeg A β₃) →ₗ[ℤ]
      SerreUEA A ⊗[ℚ] (SerreUEA A ⊗[ℚ] SerreUEA A) :=
  (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A)
      (SerreUEA A ⊗[ℚ] SerreUEA A)).symm.toLinearMap.comp
    (TensorProduct.map (posKostantDegVal A β₁) (posKostantDegTensorMap A β₂ β₃))

/-- `posKostantDegTripleMap A β₁ β₂ β₃` is injective. -/
theorem posKostantDegTripleMap_injective (β₁ β₂ β₃ : B →₀ ℕ) :
    Function.Injective (posKostantDegTripleMap A β₁ β₂ β₃) := by
  have : HasUniqueDiv (SerreUEA A) := .of_module_rat (SerreUEA A)
  have : HasUniqueDiv (SerreUEA A ⊗[ℚ] SerreUEA A) := .of_module_rat _
  have : HasUniqueDiv (posKostantDeg A β₁) :=
    Function.Injective.hasUniqueDiv (posKostantDegVal A β₁).toAddMonoidHom
      (posKostantDegVal_injective A β₁)
  have : HasUniqueDiv (posKostantDeg A β₂ ⊗[ℤ] posKostantDeg A β₃) :=
    Function.Injective.hasUniqueDiv (posKostantDegTensorMap A β₂ β₃).toAddMonoidHom
      (posKostantDegTensorMap_injective A β₂ β₃)
  refine (TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ (SerreUEA A)
      (SerreUEA A ⊗[ℚ] SerreUEA A)).symm.injective.comp ?_
  exact TensorProduct.map_injective_of_flat_flat' (posKostantDegVal A β₁)
    (posKostantDegTensorMap A β₂ β₃) (posKostantDegVal_injective A β₁)
    (posKostantDegTensorMap_injective A β₂ β₃)

private theorem proj_tensor_proj_comul_proj (δ₁ δ₂ : B →₀ ℤ) (u : SerreUEA A) :
    (TensorProduct.map (serreUEAProj A δ₁) (serreUEAProj A δ₂))
        (Coalgebra.comul (R := ℚ) (serreUEAProj A (δ₁ + δ₂) u)) =
      (TensorProduct.map (serreUEAProj A δ₁) (serreUEAProj A δ₂))
        (Coalgebra.comul (R := ℚ) u) := by
  classical
  symm
  conv_lhs => rw [← DirectSum.sum_support_decompose (serreUEADeg A) u, map_sum, map_sum]
  by_cases hmem : δ₁ + δ₂ ∈ (DirectSum.decompose (serreUEADeg A) u).support
  · rw [Finset.sum_eq_single (δ₁ + δ₂)]
    · simp only [serreUEAProj_apply]
    · intro δ _ hδ
      exact proj_comul_eq_zero_of_ne A (DirectSum.decompose (serreUEADeg A) u δ).property hδ.symm
    · intro habs; exact absurd hmem habs
  · rw [Finset.sum_eq_zero]
    · have h0 : serreUEAProj A (δ₁ + δ₂) u = 0 := by
        rw [serreUEAProj_apply]; simp [DFinsupp.notMem_support_iff.mp hmem]
      rw [h0, map_zero, map_zero]
    · intro δ hδ
      exact proj_comul_eq_zero_of_ne A (DirectSum.decompose (serreUEADeg A) u δ).property
        (fun h ↦ hmem (h ▸ hδ))

private theorem posKostantDegTripleMap_assoc_apply (β₁ β₂ β₃ : B →₀ ℕ)
    (ab : posKostantDeg A β₁ ⊗[ℤ] posKostantDeg A β₂) (c : posKostantDeg A β₃) :
    posKostantDegTripleMap A β₁ β₂ β₃
        (TensorProduct.assoc ℤ (posKostantDeg A β₁) (posKostantDeg A β₂)
          (posKostantDeg A β₃) (ab ⊗ₜ[ℤ] c)) =
      TensorProduct.assoc ℚ (SerreUEA A) (SerreUEA A) (SerreUEA A)
        (posKostantDegTensorMap A β₁ β₂ ab ⊗ₜ[ℚ] (c : SerreUEA A)) := by
  induction ab using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add u v hu hv =>
    have hadd : (u + v) ⊗ₜ[ℤ] c = u ⊗ₜ[ℤ] c + v ⊗ₜ[ℤ] c := TensorProduct.add_tmul u v c
    rw [hadd, (TensorProduct.assoc ℤ _ _ _).map_add, (posKostantDegTripleMap A β₁ β₂ β₃).map_add,
      hu, hv, (posKostantDegTensorMap A β₁ β₂).map_add, TensorProduct.add_tmul,
      (TensorProduct.assoc ℚ _ _ _).map_add]

/-- Graded coassociativity for `posKostantComulComponent`. -/
theorem posKostantComulComponent_coassoc (β₁ β₂ β₃ : B →₀ ℕ)
    (x : posKostantDeg A (β₁ + β₂ + β₃)) :
    TensorProduct.assoc ℤ (posKostantDeg A β₁) (posKostantDeg A β₂) (posKostantDeg A β₃)
        ((TensorProduct.map (posKostantComulComponent A β₁ β₂) LinearMap.id)
          (posKostantComulComponent A (β₁ + β₂) β₃ x)) =
      (TensorProduct.map LinearMap.id (posKostantComulComponent A β₂ β₃))
        (posKostantComulComponent A β₁ (β₂ + β₃) ⟨x.1, by simpa [add_assoc] using x.2⟩) := by
  apply posKostantDegTripleMap_injective A β₁ β₂ β₃
  let P₁ := serreUEAProj A (natToIntRootDeg β₁)
  let P₂ := serreUEAProj A (natToIntRootDeg β₂)
  let P₃ := serreUEAProj A (natToIntRootDeg β₃)
  let P₁₂ := serreUEAProj A (natToIntRootDeg (β₁ + β₂))
  let P₂₃ := serreUEAProj A (natToIntRootDeg (β₂ + β₃))
  let assocQ := TensorProduct.assoc ℚ (SerreUEA A) (SerreUEA A) (SerreUEA A)
  have hstep1L_lm : (posKostantDegTripleMap A β₁ β₂ β₃).comp
        ((TensorProduct.assoc ℤ (posKostantDeg A β₁) (posKostantDeg A β₂)
            (posKostantDeg A β₃)).toLinearMap.comp
          (TensorProduct.map (posKostantComulComponent A β₁ β₂) LinearMap.id)) =
      (((TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
        (assocQ.toLinearMap.comp ((Coalgebra.comul (R := ℚ)).rTensor (SerreUEA A)))).restrictScalars
          ℤ).comp (posKostantDegTensorMap A (β₁ + β₂) β₃) := by
    apply TensorProduct.ext'; intro ab c
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars]
    rw [TensorProduct.map_tmul, LinearMap.id_apply, posKostantDegTensorMap_tmul,
      LinearMap.rTensor_tmul, posKostantDegTripleMap_assoc_apply,
      posKostantDegTensorMap_comulComponent]
    have hc_eq : P₃ (c : SerreUEA A) = (c : SerreUEA A) :=
      serreUEAProj_of_mem A ((mem_posKostantDeg_iff A β₃ _).mp c.2)
    have hcomm : assocQ.toLinearMap.comp
        (((TensorProduct.mk ℚ _ _).flip (c : SerreUEA A)).comp (TensorProduct.map P₁ P₂)) =
        (TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
          (assocQ.toLinearMap.comp ((TensorProduct.mk ℚ _ _).flip (c : SerreUEA A))) := by
      apply TensorProduct.ext'; intro a b; simp [assocQ, TensorProduct.map_tmul, hc_eq]
    exact LinearMap.congr_fun hcomm (Coalgebra.comul (R := ℚ) (ab : SerreUEA A))
  have hkill_ab_lm : (TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
      ((assocQ.toLinearMap.comp ((Coalgebra.comul (R := ℚ)).rTensor (SerreUEA A))).comp
        (TensorProduct.map P₁₂ P₃)) =
      (TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
        (assocQ.toLinearMap.comp ((Coalgebra.comul (R := ℚ)).rTensor (SerreUEA A))) := by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      LinearMap.rTensor_tmul]
    have hproj_u : (TensorProduct.map P₁ P₂) (Coalgebra.comul (R := ℚ) (P₁₂ u)) =
        (TensorProduct.map P₁ P₂) (Coalgebra.comul (R := ℚ) u) := by
      simpa [P₁₂, P₁, P₂, natToIntRootDeg_add] using
        proj_tensor_proj_comul_proj A (natToIntRootDeg β₁) (natToIntRootDeg β₂) u
    have hpush : ∀ (v' : SerreUEA A) (z : SerreUEA A ⊗[ℚ] SerreUEA A),
        TensorProduct.map P₁ (TensorProduct.map P₂ P₃) (assocQ (z ⊗ₜ[ℚ] v')) =
          assocQ ((TensorProduct.map P₁ P₂ z) ⊗ₜ[ℚ] P₃ v') := fun v' z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    rw [hpush (P₃ v), hpush v, serreUEAProj_of_mem A (serreUEAProj_mem A v), hproj_u]
  have hstep1R_lm : (posKostantDegTripleMap A β₁ β₂ β₃).comp
      (TensorProduct.map LinearMap.id (posKostantComulComponent A β₂ β₃)) =
      (((TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
        ((Coalgebra.comul (R := ℚ)).lTensor (SerreUEA A))).restrictScalars ℤ).comp
        (posKostantDegTensorMap A β₁ (β₂ + β₃)) := by
    apply TensorProduct.ext'; intro a bc
    dsimp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars]
    rw [TensorProduct.map_tmul, LinearMap.id_apply, posKostantDegTensorMap_tmul,
      LinearMap.lTensor_tmul]
    change (a : SerreUEA A) ⊗ₜ[ℚ]
        posKostantDegTensorMap A β₂ β₃ (posKostantComulComponent A β₂ β₃ bc) =
      TensorProduct.map P₁ (TensorProduct.map P₂ P₃)
        ((a : SerreUEA A) ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) (bc : SerreUEA A))
    rw [posKostantDegTensorMap_comulComponent, TensorProduct.map_tmul,
      serreUEAProj_of_mem A ((mem_posKostantDeg_iff A β₁ _).mp a.2)]
  have hkill_bc_lm : (TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
      (((Coalgebra.comul (R := ℚ)).lTensor (SerreUEA A)).comp (TensorProduct.map P₁ P₂₃)) =
      (TensorProduct.map P₁ (TensorProduct.map P₂ P₃)).comp
        ((Coalgebra.comul (R := ℚ)).lTensor (SerreUEA A)) := by
    apply TensorProduct.ext'; intro u v
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul]
    have hproj_v : (TensorProduct.map P₂ P₃) (Coalgebra.comul (R := ℚ) (P₂₃ v)) =
        (TensorProduct.map P₂ P₃) (Coalgebra.comul (R := ℚ) v) := by
      simpa [P₂₃, P₂, P₃, natToIntRootDeg_add] using
        proj_tensor_proj_comul_proj A (natToIntRootDeg β₂) (natToIntRootDeg β₃) v
    rw [hproj_v, serreUEAProj_of_mem A (serreUEAProj_mem A u)]
  have hs1L := LinearMap.congr_fun hstep1L_lm (posKostantComulComponent A (β₁ + β₂) β₃ x)
  have hs1R := LinearMap.congr_fun hstep1R_lm
    (posKostantComulComponent A β₁ (β₂ + β₃) ⟨x.1, by simpa [add_assoc] using x.2⟩)
  have hkL := LinearMap.congr_fun hkill_ab_lm (Coalgebra.comul (R := ℚ) (x : SerreUEA A))
  have hkR := LinearMap.congr_fun hkill_bc_lm (Coalgebra.comul (R := ℚ) (x : SerreUEA A))
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_restrictScalars]
    at hs1L hs1R hkL hkR
  rw [hs1L, posKostantDegTensorMap_comulComponent]
  change (TensorProduct.map P₁ (TensorProduct.map P₂ P₃))
      (assocQ ((Coalgebra.comul (R := ℚ)).rTensor (SerreUEA A)
        ((TensorProduct.map P₁₂ P₃) (Coalgebra.comul (R := ℚ) (x : SerreUEA A))))) = _
  rw [hkL, hs1R, posKostantDegTensorMap_comulComponent]
  change _ = (TensorProduct.map P₁ (TensorProduct.map P₂ P₃))
      ((Coalgebra.comul (R := ℚ)).lTensor (SerreUEA A)
        ((TensorProduct.map P₁ P₂₃) (Coalgebra.comul (R := ℚ) (x : SerreUEA A))))
  rw [hkR]
  have hco := LinearMap.congr_fun (Coalgebra.coassoc (R := ℚ) (A := SerreUEA A)) (x : SerreUEA A)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hco
  exact congrArg (TensorProduct.map P₁ (TensorProduct.map P₂ P₃)) hco

end GradedHopf

end AlgebraicGeometry.Parahoric
