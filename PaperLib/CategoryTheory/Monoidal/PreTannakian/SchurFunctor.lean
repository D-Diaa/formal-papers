/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.PreTannakian.SymmetricTrace
public import PaperLib.RepresentationTheory.SymmetricGroup.SpechtSymmetrizerInterop.YoungIdempotentHook

import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
import PaperLib.RepresentationTheory.Symmetric.JucysCenter
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

/-!
# Symmetric Powers, Schur Functors, and the Hook–Content Categorical Dimension Formula

Over a field `k` of characteristic zero, let `C` be an abelian, `k`-linear, symmetric monoidal
category with `k`-bilinear tensor product. Using the symmetric-group algebra action
`tensorPowAlgHom k X n : k[S_n] →ₐ[k] End (TauCeti.tensorPow X n)` and the normalized Young
idempotents `normalizedYoungIdempotent k μ` and central Specht idempotents
`TauCeti.spechtCentralIdempotent k μ`, this module develops:

1. **Normalized symmetrizers and categorical symmetric powers** (`symmetrizerLinear`,
   `symmetricPowerObj`, `symmetricPowerFunctor`, `exteriorPowerFunctor`): split idempotence,
   functoriality, braided monoidal functor preservation, and the partial-trace recursion
   `leftPartialTrace_symmetrizerLinear`.
2. **Schur functors `S_μ(X)` and isotypic components `X^{\otimes n}[μ]`** (`youngIdempotentHom`,
   `schurObj`, `schurFunctor`, `spechtCentralIdempotentHom`, `schurIsotypicObj`): idempotence,
   orthogonality, isotypic direct-sum decomposition `tensorPowIsoBiproductSchurIsotypic`,
   identifications `schurObjIndiscreteIso` (`S_{(n)}(X) ≅ Sym^n(X)`) and `schurObjOnesIso`
   (`S_{(1^n)}(X) ≅ Λ^n(X)`), braided monoidal functor preservation `mapSchurObjIso`, and
   column-length vanishing `isZero_schurObj_of_isZero_exteriorPowerObj`.
3. **Hook–content identity and universal categorical dimension formulas**
   (`sum_coeff_normalizedYoungIdempotent_mul_pow_orbitCount`, `scalarDim_schurObj`,
   `scalarDim_schurIsotypicObj`, `scalarDim_exteriorPowerObj`, `scalarDim_symmetricPowerObj`):
   for every object `X` with scalar dimension `d = scalarDim hbij X` and every partition `μ ⊢ n`,
   $$\dim_k(S_\mu(X)) = \prod_{(i, j) \in D(\mu)} \frac{d + j - i}{h_{D(\mu)}(i, j)},$$
   specializing to $\dim_k(\Lambda^n X) = \frac{1}{n!} \prod_{i < n} (d - i)$ and
   $\dim_k(\mathrm{Sym}^n X) = \frac{1}{n!} \prod_{i < n} (d + i)$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions (in `namespace PaperLib.CategoryTheory.Monoidal.PreTannakian`)

* `symmetrizerLinear`, `symmetricPowerObj`, `symmetricPowerFunctor`, `exteriorPowerFunctor`:
  normalized symmetrizers, symmetric powers, and exterior/symmetric power endofunctors.
* `youngIdempotentHom`, `schurObj`, `schurFunctor`: Schur objects and Schur functors via normalized
  Young idempotents.
* `spechtCentralIdempotentHom`, `schurIsotypicObj`: central Specht projectors and isotypic
  components of `TauCeti.tensorPow X n`.

## Main results

* `tensorPowIsoBiproductSchurIsotypic`: canonical biproduct decomposition
  `TauCeti.tensorPow X n ≅ ⨁ μ : n.Partition, schurIsotypicObj k X μ`.
* `schurObjIndiscreteIso`, `schurObjOnesIso`, `mapSchurObjIso`,
  `isZero_schurObj_of_isZero_exteriorPowerObj`: specializations to symmetric/exterior powers,
  braided monoidal functor preservation, and column-length vanishing.
* `sum_coeff_normalizedYoungIdempotent_mul_pow_orbitCount`, `scalarDim_schurObj`,
  `scalarDim_exteriorPowerObj`, `scalarDim_symmetricPowerObj`, `scalarDim_schurIsotypicObj`:
  group-algebra hook–content identity and universal Schur, exterior, symmetric, and isotypic
  categorical dimension formulas.

## References

* P. Deligne, *Catégories tannakiennes*, in: The Grothendieck Festschrift, Vol. II, Progr. Math.
  87, Birkhäuser Boston (1990), Section 7, pp. 111–195, DOI `10.1007/978-0-8176-4575-5_3`.
* P. Deligne, *Catégories tensorielles*, Mosc. Math. J. 2 (2002), no. 2, Section 1, pp. 227–248,
  DOI `10.17323/1609-4514-2002-2-2-227-248`.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Grad. Texts in Math. 129,
  Springer (2004), Lecture 4, DOI `10.1007/978-1-4612-0979-9`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open PaperLib.RepresentationTheory.SymmetricGroup
open scoped BigOperators ZeroObject

namespace PaperLib.CategoryTheory.Monoidal.PreTannakian

universe u v w v₂ u₂

private theorem end_sum_asHom {C : Type v} [Category.{w} C] [Preadditive C] {X : C} {ι : Type*}
    (s : Finset ι) (g : ι → End X) :
    (∑ i ∈ s, g i).asHom = ∑ i ∈ s, (g i).asHom := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private theorem isZero_image_of_idem {C : Type v} [Category.{w} C] [Abelian C] {X : C}
    {e : X ⟶ X} (he : e ≫ e = e) : IsZero (Limits.image e) ↔ e = 0 := by
  have hpi : Limits.factorThruImage e ≫ Limits.image.ι e = e := Limits.image.fac e
  have hip : Limits.image.ι e ≫ Limits.factorThruImage e = 𝟙 (Limits.image e) := by
    rw [← cancel_mono (Limits.image.ι e), ← cancel_epi (Limits.factorThruImage e)]
    simp [Category.assoc, hpi, he]
  refine ⟨fun h ↦ by rw [← hpi, h.eq_of_tgt (Limits.factorThruImage e) 0, zero_comp], fun h ↦ ?_⟩
  have hid : 𝟙 (Limits.image e) = 0 := by
    rw [← hip, ← Category.id_comp (Limits.image.ι e), ← hip, Category.assoc, Category.assoc,
      ← Category.assoc (Limits.factorThruImage e), hpi, h, zero_comp, comp_zero]
  exact ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.id_comp f, hid, zero_comp]⟩⟩,
    fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ by change f = 0; rw [← Category.comp_id f, hid, comp_zero]⟩⟩⟩

private theorem coeff_sum_apply {R M ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simp [MonoidAlgebra.coeff_sum]

/-! ### 1. Normalized Symmetrizers and Categorical Symmetric Powers -/

section SymmetrizerLinear

variable (k : Type u) [Field k] [CharZero k]
variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- The normalized symmetrizer projector
`(n.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm X n σ` on
`TauCeti.tensorPow X n` over a characteristic-zero field `k`. -/
noncomputable def symmetrizerLinear (X : C) (n : ℕ) :
    TauCeti.tensorPow X n ⟶ TauCeti.tensorPow X n :=
  (((Units.mk0 (n.factorial : k) (Nat.cast_ne_zero.mpr n.factorial_ne_zero))⁻¹ : kˣ) : k) •
    ∑ σ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm X n σ

/-- Unfolding formula for `symmetrizerLinear`. -/
theorem symmetrizerLinear_def (X : C) (n : ℕ) :
    symmetrizerLinear k X n =
      (n.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm X n σ := by
  simp [symmetrizerLinear]

/-- In degree `0`, `symmetrizerLinear k X 0 = 𝟙 (𝟙_ C)`. -/
@[simp, grind =]
theorem symmetrizerLinear_zero (X : C) : symmetrizerLinear k X 0 = 𝟙 (𝟙_ C) := by
  simp [symmetrizerLinear_def]

/-- In degree `1`, `symmetrizerLinear k X 1 = 𝟙 (TauCeti.tensorPow X 1)`. -/
@[simp, grind =]
theorem symmetrizerLinear_one (X : C) :
    symmetrizerLinear k X 1 = 𝟙 (TauCeti.tensorPow X 1) := by
  simp [symmetrizerLinear_def, Finset.univ_unique]

/-- Left permutation absorption for `symmetrizerLinear`. -/
@[reassoc (attr := simp)]
theorem tensorPowPerm_comp_symmetrizerLinear (X : C) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    TauCeti.tensorPowPerm X n τ ≫ symmetrizerLinear k X n = symmetrizerLinear k X n := by
  rw [symmetrizerLinear_def, Linear.comp_smul, Preadditive.comp_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Equiv.coe_mulRight, ← TauCeti.tensorPowPerm_mul, inv_mul_cancel_right]

/-- Right permutation absorption for `symmetrizerLinear`. -/
@[reassoc (attr := simp)]
theorem symmetrizerLinear_comp_tensorPowPerm (X : C) (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    symmetrizerLinear k X n ≫ TauCeti.tensorPowPerm X n τ = symmetrizerLinear k X n := by
  rw [symmetrizerLinear_def, Linear.smul_comp, Preadditive.sum_comp]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Equiv.coe_mulLeft, ← TauCeti.tensorPowPerm_mul, mul_inv_cancel_left]

/-- Idempotence of `symmetrizerLinear`. -/
@[reassoc (attr := simp)]
theorem symmetrizerLinear_idem (X : C) (n : ℕ) :
    symmetrizerLinear k X n ≫ symmetrizerLinear k X n = symmetrizerLinear k X n := by
  conv_lhs => lhs; rw [symmetrizerLinear_def]
  rw [Linear.smul_comp, Preadditive.sum_comp]
  simp_rw [tensorPowPerm_comp_symmetrizerLinear]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- Naturality of `symmetrizerLinear` along any morphism `f : X ⟶ Y`. -/
@[reassoc]
theorem tensorPowMap_comp_symmetrizerLinear {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    TauCeti.tensorPowMap f n ≫ symmetrizerLinear k Y n =
      symmetrizerLinear k X n ≫ TauCeti.tensorPowMap f n := by
  rw [symmetrizerLinear_def, symmetrizerLinear_def, Linear.comp_smul, Linear.smul_comp,
    Preadditive.comp_sum, Preadditive.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ TauCeti.tensorPowMap_comp_tensorPowPerm f n σ

/-- Any `k`-linear braided strong monoidal functor intertwines `symmetrizerLinear`. -/
@[reassoc]
theorem map_symmetrizerLinear_comp_mapTensorPowIso_hom
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (X : C) (n : ℕ) :
    F.map (symmetrizerLinear k X n) ≫ (Functor.Monoidal.mapTensorPowIso F X n).hom =
      (Functor.Monoidal.mapTensorPowIso F X n).hom ≫ symmetrizerLinear k (F.obj X) n := by
  rw [symmetrizerLinear_def, symmetrizerLinear_def, F.map_smul, F.map_sum, Linear.smul_comp,
    Linear.comp_smul, Preadditive.sum_comp, Preadditive.comp_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦
    Functor.Monoidal.map_tensorPowPerm_comp_mapTensorPowIso_hom F X n σ

/-- **Partial-trace recursion for normalized symmetrizers**: over a characteristic-zero field `k`,
`leftPartialTrace X (symmetrizerLinear k X (n + 1)) = ((scalarDim X + n) / (n + 1)) • s_{X, n}`.
-/
theorem leftPartialTrace_symmetrizerLinear [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) (n : ℕ) :
    leftPartialTrace X (symmetrizerLinear k X (n + 1)) =
      ((scalarDim hbij X + (n : k)) / ((n + 1 : ℕ) : k)) • symmetrizerLinear k X n := by
  rw [symmetrizerLinear_def, symmetrizerLinear_def, leftPartialTrace_smul, leftPartialTrace_sum]
  have hdec : ∀ (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
      Equiv.Perm.decomposeFin.symm (p, τ) = Equiv.swap 0 p * TauCeti.permShiftSucc τ := by
    intro p τ; ext x
    cases x using Fin.cases with
    | zero => simp
    | succ i => simp [Equiv.Perm.decomposeFin_symm_apply_succ]
  have hsum :
      (∑ σ : Equiv.Perm (Fin (n + 1)), leftPartialTrace X (TauCeti.tensorPowPerm X (n + 1) σ)) =
        (scalarDim hbij X + (n : k)) • ∑ τ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm X n τ := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have h0 : (∑ τ : Equiv.Perm (Fin n),
        leftPartialTrace X (TauCeti.tensorPowPerm X (n + 1)
          (Equiv.Perm.decomposeFin.symm (0, τ)))) =
        scalarDim hbij X • ∑ τ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm X n τ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hone : Equiv.Perm.decomposeFin.symm (0, τ) = TauCeti.permShiftSucc τ := by
        rw [hdec, Equiv.swap_self]; exact one_mul _
      rw [hone, leftPartialTrace_tensorPowPerm_permShiftSucc hbij]
    have hsucc : (∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n),
        leftPartialTrace X (TauCeti.tensorPowPerm X (n + 1)
          (Equiv.Perm.decomposeFin.symm (j.succ, τ)))) =
        (n : k) • ∑ τ : Equiv.Perm (Fin n), TauCeti.tensorPowPerm X n τ := by
      have hterm : ∀ (j : Fin n) (τ : Equiv.Perm (Fin n)),
          leftPartialTrace X (TauCeti.tensorPowPerm X (n + 1)
            (Equiv.Perm.decomposeFin.symm (j.succ, τ))) = TauCeti.tensorPowPerm X n τ := by
        intro j τ; rw [hdec, leftPartialTrace_tensorPowPerm_swap_succ]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [h0, hsucc, add_smul]
  rw [hsum, smul_smul, smul_smul]
  congr 1
  have hfac : ((n + 1).factorial : k) = ((n + 1 : ℕ) : k) * (n.factorial : k) := by
    exact_mod_cast Nat.factorial_succ n
  rw [hfac, mul_inv, div_eq_mul_inv]; ring

end SymmetrizerLinear

section SymmetricPowerObj

variable (k : Type u) [Field k] [CharZero k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- The `n`-th categorical symmetric power `Sym^n X` of `X` in an abelian `k`-linear symmetric
monoidal category over a characteristic-zero field `k`, defined as
`Limits.image (symmetrizerLinear k X n)`. -/
@[expose] noncomputable def symmetricPowerObj (X : C) (n : ℕ) : C :=
  Limits.image (symmetrizerLinear k X n)

/-- Unfolding formula for `symmetricPowerObj`. -/
theorem symmetricPowerObj_def (X : C) (n : ℕ) :
    symmetricPowerObj k X n = Limits.image (symmetrizerLinear k X n) :=
  (rfl)

/-- Canonical split monomorphism `symmetricPowerObj k X n ⟶ TauCeti.tensorPow X n`. -/
@[expose] noncomputable def symmetricPowerObjι (X : C) (n : ℕ) :
    symmetricPowerObj k X n ⟶ TauCeti.tensorPow X n :=
  Limits.image.ι (symmetrizerLinear k X n)

instance (X : C) (n : ℕ) : Mono (symmetricPowerObjι k X n) :=
  inferInstanceAs (Mono (Limits.image.ι (symmetrizerLinear k X n)))

/-- Canonical split epimorphism `TauCeti.tensorPow X n ⟶ symmetricPowerObj k X n`. -/
@[expose] noncomputable def symmetricPowerObjπ (X : C) (n : ℕ) :
    TauCeti.tensorPow X n ⟶ symmetricPowerObj k X n :=
  Limits.factorThruImage (symmetrizerLinear k X n)

instance (X : C) (n : ℕ) : Epi (symmetricPowerObjπ k X n) :=
  inferInstanceAs (Epi (Limits.factorThruImage (symmetrizerLinear k X n)))

@[reassoc (attr := simp)]
theorem symmetricPowerObjπ_comp_ι (X : C) (n : ℕ) :
    symmetricPowerObjπ k X n ≫ symmetricPowerObjι k X n = symmetrizerLinear k X n :=
  Limits.image.fac (symmetrizerLinear k X n)

@[reassoc (attr := simp)]
theorem symmetricPowerObjι_comp_π (X : C) (n : ℕ) :
    symmetricPowerObjι k X n ≫ symmetricPowerObjπ k X n = 𝟙 (symmetricPowerObj k X n) := by
  rw [← cancel_mono (symmetricPowerObjι k X n), ← cancel_epi (symmetricPowerObjπ k X n)]
  simp [symmetricPowerObjπ_comp_ι_assoc]

/-- `IsZero (symmetricPowerObj k X n) ↔ symmetrizerLinear k X n = 0`. -/
theorem isZero_symmetricPowerObj_iff (X : C) (n : ℕ) :
    IsZero (symmetricPowerObj k X n) ↔ symmetrizerLinear k X n = 0 :=
  isZero_image_of_idem (symmetrizerLinear_idem k X n)

/-- Canonical isomorphism `Sym^0 X ≅ 𝟙_ C`. -/
noncomputable def symmetricPowerObjZeroIso (X : C) : symmetricPowerObj k X 0 ≅ 𝟙_ C where
  hom := symmetricPowerObjι k X 0
  inv := symmetricPowerObjπ k X 0
  hom_inv_id := symmetricPowerObjι_comp_π k X 0
  inv_hom_id := by rw [symmetricPowerObjπ_comp_ι, symmetrizerLinear_zero]

/-- Canonical isomorphism `Sym^1 X ≅ X`. -/
noncomputable def symmetricPowerObjOneIso (X : C) : symmetricPowerObj k X 1 ≅ X :=
  { hom := symmetricPowerObjι k X 1
    inv := symmetricPowerObjπ k X 1
    hom_inv_id := symmetricPowerObjι_comp_π k X 1
    inv_hom_id := by rw [symmetricPowerObjπ_comp_ι, symmetrizerLinear_one] } ≪≫ ρ_ X

/-- Functorial action `Sym^n f : Sym^n X ⟶ Sym^n Y`. -/
noncomputable def symmetricPowerObjMap {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    symmetricPowerObj k X n ⟶ symmetricPowerObj k Y n :=
  symmetricPowerObjι k X n ≫ TauCeti.tensorPowMap f n ≫ symmetricPowerObjπ k Y n

@[simp, grind =]
theorem symmetricPowerObjMap_id (X : C) (n : ℕ) :
    symmetricPowerObjMap k (𝟙 X) n = 𝟙 (symmetricPowerObj k X n) := by
  simp [symmetricPowerObjMap]

@[reassoc, simp]
theorem symmetricPowerObjMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    symmetricPowerObjMap k (f ≫ g) n =
      symmetricPowerObjMap k f n ≫ symmetricPowerObjMap k g n := by
  simp only [symmetricPowerObjMap, Category.assoc, symmetricPowerObjπ_comp_ι_assoc,
    ← tensorPowMap_comp_symmetrizerLinear_assoc, TauCeti.tensorPowMap_comp]
  rw [← symmetricPowerObjπ_comp_ι_assoc, symmetricPowerObjι_comp_π, Category.comp_id]

/-- The `n`-th categorical symmetric power endofunctor `Sym^n : C ⥤ C`. -/
noncomputable def symmetricPowerFunctor (n : ℕ) : C ⥤ C where
  obj X := symmetricPowerObj k X n
  map f := symmetricPowerObjMap k f n
  map_id X := symmetricPowerObjMap_id k X n
  map_comp f g := symmetricPowerObjMap_comp k f g n

/-- The `n`-th categorical exterior power endofunctor `Λ^n : C ⥤ C`. -/
noncomputable def exteriorPowerFunctor (n : ℕ) : C ⥤ C where
  obj X := CategoryTheory.exteriorPowerObj k X n
  map f := CategoryTheory.exteriorPowerObjMap k f n
  map_id X := CategoryTheory.exteriorPowerObjMap_id k X n
  map_comp f g := CategoryTheory.exteriorPowerObjMap_comp k f g n

@[simp, grind =]
theorem symmetricPowerFunctor_obj (n : ℕ) (X : C) :
    (symmetricPowerFunctor k n).obj X = symmetricPowerObj k X n := (rfl)

@[simp, grind =]
theorem exteriorPowerFunctor_obj (n : ℕ) (X : C) :
    (exteriorPowerFunctor k n).obj X = CategoryTheory.exteriorPowerObj k X n := (rfl)

/-- Any `k`-linear braided strong monoidal functor preserves categorical symmetric powers. -/
noncomputable def mapSymmetricPowerObjIso
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (X : C) (n : ℕ) :
    F.obj (symmetricPowerObj k X n) ≅ symmetricPowerObj k (F.obj X) n where
  hom := F.map (symmetricPowerObjι k X n) ≫ (Functor.Monoidal.mapTensorPowIso F X n).hom ≫
    symmetricPowerObjπ k (F.obj X) n
  inv := symmetricPowerObjι k (F.obj X) n ≫ (Functor.Monoidal.mapTensorPowIso F X n).inv ≫
    F.map (symmetricPowerObjπ k X n)
  hom_inv_id := by
    simp only [Category.assoc]
    rw [symmetricPowerObjπ_comp_ι_assoc, ← map_symmetrizerLinear_comp_mapTensorPowIso_hom_assoc,
      Iso.hom_inv_id_assoc, ← F.map_comp, ← F.map_comp, ← symmetricPowerObjπ_comp_ι_assoc,
      symmetricPowerObjι_comp_π_assoc, symmetricPowerObjι_comp_π, F.map_id]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, symmetricPowerObjπ_comp_ι,
      map_symmetrizerLinear_comp_mapTensorPowIso_hom_assoc, Iso.inv_hom_id_assoc,
      ← symmetricPowerObjπ_comp_ι_assoc, symmetricPowerObjι_comp_π_assoc,
      symmetricPowerObjι_comp_π]

end SymmetricPowerObj

/-! ### 2. Schur Functors and Isotypic Tensor-Power Decomposition -/

section SchurFunctors

variable (k : Type u) [Field k] [CharZero k]
variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C]

/-- The normalized Young idempotent endomorphism `e_{μ, X}` on `TauCeti.tensorPow X n`. -/
noncomputable def youngIdempotentHom (X : C) {n : ℕ} (μ : n.Partition) :
    TauCeti.tensorPow X n ⟶ TauCeti.tensorPow X n :=
  (tensorPowAlgHom k X n (normalizedYoungIdempotent k μ)).asHom

/-- Unfolding formula for `youngIdempotentHom`. -/
theorem youngIdempotentHom_def (X : C) {n : ℕ} (μ : n.Partition) :
    youngIdempotentHom k X μ =
      (tensorPowAlgHom k X n (normalizedYoungIdempotent k μ)).asHom :=
  (rfl)

/-- Idempotence of `youngIdempotentHom`. -/
@[reassoc (attr := simp)]
theorem youngIdempotentHom_idem (X : C) {n : ℕ} (μ : n.Partition) :
    youngIdempotentHom k X μ ≫ youngIdempotentHom k X μ = youngIdempotentHom k X μ := by
  rw [youngIdempotentHom_def, ← End.mul_asHom, ← map_mul, normalizedYoungIdempotent_mul_self]

/-- Orthogonality of `youngIdempotentHom` for distinct partitions `μ ≠ ν`. -/
@[reassoc]
theorem youngIdempotentHom_comp_of_ne (X : C) {n : ℕ} {μ ν : n.Partition} (h : μ ≠ ν) :
    youngIdempotentHom k X μ ≫ youngIdempotentHom k X ν = 0 := by
  rw [youngIdempotentHom_def, youngIdempotentHom_def, ← End.mul_asHom, ← map_mul,
    normalizedYoungIdempotent_mul_of_ne k h.symm, map_zero]
  rfl

/-- Central Specht idempotent endomorphism `z_{μ, X}` on `TauCeti.tensorPow X n`. -/
noncomputable def spechtCentralIdempotentHom (X : C) {n : ℕ} (μ : n.Partition) :
    TauCeti.tensorPow X n ⟶ TauCeti.tensorPow X n :=
  (tensorPowAlgHom k X n (TauCeti.spechtCentralIdempotent k μ)).asHom

/-- Unfolding formula for `spechtCentralIdempotentHom`. -/
theorem spechtCentralIdempotentHom_def (X : C) {n : ℕ} (μ : n.Partition) :
    spechtCentralIdempotentHom k X μ =
      (tensorPowAlgHom k X n (TauCeti.spechtCentralIdempotent k μ)).asHom :=
  (rfl)

@[reassoc (attr := simp)]
theorem spechtCentralIdempotentHom_idem (X : C) {n : ℕ} (μ : n.Partition) :
    spechtCentralIdempotentHom k X μ ≫ spechtCentralIdempotentHom k X μ =
      spechtCentralIdempotentHom k X μ := by
  simp [spechtCentralIdempotentHom_def, ← End.mul_asHom, ← map_mul,
    TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent]

@[reassoc]
theorem spechtCentralIdempotentHom_comp_of_ne (X : C) {n : ℕ} {μ ν : n.Partition} (h : μ ≠ ν) :
    spechtCentralIdempotentHom k X μ ≫ spechtCentralIdempotentHom k X ν = 0 := by
  rw [spechtCentralIdempotentHom_def, spechtCentralIdempotentHom_def, ← End.mul_asHom, ← map_mul,
    TauCeti.spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_right_iff.mpr (fun heq ↦
      (h heq.symm).elim), map_zero]
  rfl

/-- Completeness of central Specht projections: `∑ μ, z_{μ, X} = 𝟙 (TauCeti.tensorPow X n)`. -/
theorem sum_spechtCentralIdempotentHom (X : C) (n : ℕ) :
    ∑ μ : n.Partition, spechtCentralIdempotentHom k X μ = 𝟙 (TauCeti.tensorPow X n) := by
  simp only [spechtCentralIdempotentHom_def]
  rw [← end_sum_asHom, ← map_sum, TauCeti.sum_spechtCentralIdempotent, map_one]
  rfl

private theorem normalizedYoungIdempotent_eq_central_of_rank_one_sum {n : ℕ} (μ : n.Partition)
    (χ : Equiv.Perm (Fin n) →* kˣ)
    (hfin : Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) = 1)
    (hz : TauCeti.spechtCentralIdempotent k μ =
      algebraMap ℚ k (1 / (n.factorial : ℚ)) •
        ∑ τ : Equiv.Perm (Fin n), (χ τ : k) • MonoidAlgebra.single τ 1) :
    normalizedYoungIdempotent k μ = TauCeti.spechtCentralIdempotent k μ := by
  let s : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    ∑ ρ : Equiv.Perm (Fin n), (χ ρ : k) • MonoidAlgebra.single ρ (1 : k)
  have hsmul : ∀ τ : Equiv.Perm (Fin n),
      s * MonoidAlgebra.single τ (1 : k) = ((χ τ : k)⁻¹) • s := by
    intro τ
    simp only [s, Finset.sum_mul, Finset.smul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [Equiv.coe_mulRight, smul_mul_assoc, MonoidAlgebra.single_mul_single, mul_one,
      inv_mul_cancel_right, smul_smul, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [mul_comm]
  have htr : ∀ a : MonoidAlgebra k (Equiv.Perm (Fin n)),
      s * a = (∑ ρ : Equiv.Perm (Fin n), a.coeff ρ * (χ ρ : k)⁻¹) • s := by
    intro a
    have ha : a = ∑ ρ : Equiv.Perm (Fin n), MonoidAlgebra.single ρ (a.coeff ρ) := by
      ext ρ; simp [MonoidAlgebra.coeff_sum]
    conv_lhs => rw [ha]
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have h1' : MonoidAlgebra.single ρ (a.coeff ρ) = a.coeff ρ • MonoidAlgebra.single ρ (1 : k) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1', mul_smul_comm, hsmul, smul_smul]
  have hmul := spechtCentralIdempotent_mul_youngSymmetrizer k μ μ
  simp only [ite_true] at hmul
  have hkey : μ.youngSymmetrizer k =
      (algebraMap ℚ k (1 / (n.factorial : ℚ)) *
        ∑ ρ : Equiv.Perm (Fin n), (μ.youngSymmetrizer k).coeff ρ * (χ ρ : k)⁻¹) • s := by
    conv_lhs => rw [← hmul, hz, smul_mul_assoc, htr, smul_smul]
  have hc1 : (μ.youngSymmetrizer k).coeff 1 = 1 := by
    have h := normalizedYoungIdempotent_coeff_one k μ
    rw [normalizedYoungIdempotent_def, hfin, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
    have hne : algebraMap ℚ k ((1 : ℚ) / (n.factorial : ℚ)) ≠ 0 := by simp [Nat.factorial_ne_zero]
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact h)
  have hcoeff := congrArg (fun a ↦ a.coeff 1) hkey
  have hs1 : s.coeff 1 = 1 := by simp [s, Finsupp.single_apply]
  rw [hc1, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, hs1, mul_one] at hcoeff
  have hc : μ.youngSymmetrizer k = (n.factorial : k) • TauCeti.spechtCentralIdempotent k μ := by
    rw [hkey, ← hcoeff, one_smul, hz, smul_smul]
    have hfac : algebraMap ℚ k (1 / (n.factorial : ℚ)) = (n.factorial : k)⁻¹ := by simp
    rw [hfac, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
  rw [normalizedYoungIdempotent_def, hfin, hc, smul_smul]
  have hfac : algebraMap ℚ k ((1 : ℚ) / (n.factorial : ℚ)) = (n.factorial : k)⁻¹ := by simp
  rw [Nat.cast_one, hfac,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : k) ≠ 0),
    one_smul]

/-- For the trivial partition `(n)`, `youngIdempotentHom` equals `symmetrizerLinear`. -/
@[simp]
theorem youngIdempotentHom_indiscrete (X : C) (n : ℕ) :
    youngIdempotentHom k X (Nat.Partition.indiscrete n) = symmetrizerLinear k X n := by
  have hcases := (spechtModule_trivial_sign_hookCases k n).1
  have heq := normalizedYoungIdempotent_eq_central_of_rank_one_sum k (Nat.Partition.indiscrete n)
    1 hcases.1 (by simpa using hcases.2.2.2)
  rw [youngIdempotentHom_def, heq, hcases.2.2.2, map_smul, map_sum]
  change algebraMap ℚ k (1 / (n.factorial : ℚ)) •
      (∑ σ : Equiv.Perm (Fin n), tensorPowAlgHom k X n (MonoidAlgebra.single σ 1)).asHom = _
  rw [end_sum_asHom, symmetrizerLinear_def]
  simp [tensorPowAlgHom_single]

/-- For the sign partition `(1^n)`, `youngIdempotentHom` equals `antisymmetrizerLinear`. -/
@[simp]
theorem youngIdempotentHom_ones (X : C) (n : ℕ) :
    youngIdempotentHom k X (TauCeti.Nat.Partition.ones n) =
      CategoryTheory.antisymmetrizerLinear k X n := by
  have hcases := (spechtModule_trivial_sign_hookCases k n).2.1
  let χ : Equiv.Perm (Fin n) →* kˣ :=
    (Units.map (Int.castRingHom k).toMonoidHom).comp Equiv.Perm.sign
  have heq := normalizedYoungIdempotent_eq_central_of_rank_one_sum k
    (TauCeti.Nat.Partition.ones n) χ hcases.1 (by simpa [χ, Units.coe_map] using hcases.2.2.2)
  rw [youngIdempotentHom_def, heq, hcases.2.2.2, map_smul, map_sum]
  change algebraMap ℚ k (1 / (n.factorial : ℚ)) •
      (∑ σ : Equiv.Perm (Fin n),
        tensorPowAlgHom k X n
          (((Equiv.Perm.sign σ : ℤ) : k) • MonoidAlgebra.single σ 1)).asHom = _
  rw [end_sum_asHom, CategoryTheory.antisymmetrizerLinear_def]
  simp [tensorPowAlgHom_single, Int.cast_smul_eq_zsmul]

/-- The **Schur object** `S_μ(X)` attached to a partition `μ ⊢ n`, defined as the categorical image
of the normalized Young idempotent endomorphism `youngIdempotentHom k X μ`. -/
@[expose] noncomputable def schurObj (X : C) {n : ℕ} (μ : n.Partition) : C :=
  Limits.image (youngIdempotentHom k X μ)

/-- Unfolding formula for `schurObj`. -/
theorem schurObj_def (X : C) {n : ℕ} (μ : n.Partition) :
    schurObj k X μ = Limits.image (youngIdempotentHom k X μ) :=
  (rfl)

/-- Canonical split monomorphism `schurObj k X μ ⟶ TauCeti.tensorPow X n`. -/
@[expose] noncomputable def schurObjι (X : C) {n : ℕ} (μ : n.Partition) :
    schurObj k X μ ⟶ TauCeti.tensorPow X n :=
  Limits.image.ι (youngIdempotentHom k X μ)

instance (X : C) {n : ℕ} (μ : n.Partition) : Mono (schurObjι k X μ) :=
  inferInstanceAs (Mono (Limits.image.ι (youngIdempotentHom k X μ)))

/-- Canonical split epimorphism `TauCeti.tensorPow X n ⟶ schurObj k X μ`. -/
@[expose] noncomputable def schurObjπ (X : C) {n : ℕ} (μ : n.Partition) :
    TauCeti.tensorPow X n ⟶ schurObj k X μ :=
  Limits.factorThruImage (youngIdempotentHom k X μ)

instance (X : C) {n : ℕ} (μ : n.Partition) : Epi (schurObjπ k X μ) :=
  inferInstanceAs (Epi (Limits.factorThruImage (youngIdempotentHom k X μ)))

@[reassoc (attr := simp)]
theorem schurObjπ_comp_ι (X : C) {n : ℕ} (μ : n.Partition) :
    schurObjπ k X μ ≫ schurObjι k X μ = youngIdempotentHom k X μ :=
  Limits.image.fac (youngIdempotentHom k X μ)

@[reassoc (attr := simp)]
theorem schurObjι_comp_π (X : C) {n : ℕ} (μ : n.Partition) :
    schurObjι k X μ ≫ schurObjπ k X μ = 𝟙 (schurObj k X μ) := by
  rw [← cancel_mono (schurObjι k X μ), ← cancel_epi (schurObjπ k X μ)]
  simp [schurObjπ_comp_ι_assoc]

/-- `IsZero (schurObj k X μ) ↔ youngIdempotentHom k X μ = 0`. -/
theorem isZero_schurObj_iff (X : C) {n : ℕ} (μ : n.Partition) :
    IsZero (schurObj k X μ) ↔ youngIdempotentHom k X μ = 0 :=
  isZero_image_of_idem (youngIdempotentHom_idem k X μ)

/-- Functorial action `S_μ(f) : S_μ(X) ⟶ S_μ(Y)` on Schur objects. -/
noncomputable def schurObjMap {X Y : C} (f : X ⟶ Y) {n : ℕ} (μ : n.Partition) :
    schurObj k X μ ⟶ schurObj k Y μ :=
  schurObjι k X μ ≫ TauCeti.tensorPowMap f n ≫ schurObjπ k Y μ

@[simp, grind =]
theorem schurObjMap_id (X : C) {n : ℕ} (μ : n.Partition) :
    schurObjMap k (𝟙 X) μ = 𝟙 (schurObj k X μ) := by
  simp [schurObjMap]

@[reassoc, simp]
theorem schurObjMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) {n : ℕ} (μ : n.Partition) :
    schurObjMap k (f ≫ g) μ = schurObjMap k f μ ≫ schurObjMap k g μ := by
  simp only [schurObjMap, Category.assoc, schurObjπ_comp_ι_assoc, youngIdempotentHom_def,
    ← tensorPowMap_comp_tensorPowAlgHom_assoc, TauCeti.tensorPowMap_comp]
  rw [← youngIdempotentHom_def, ← schurObjπ_comp_ι_assoc, schurObjι_comp_π, Category.comp_id]

/-- The **Schur functor** `S_μ : C ⥤ C` attached to a partition `μ ⊢ n`. -/
noncomputable def schurFunctor {n : ℕ} (μ : n.Partition) : C ⥤ C where
  obj X := schurObj k X μ
  map f := schurObjMap k f μ
  map_id X := schurObjMap_id k X μ
  map_comp f g := schurObjMap_comp k f g μ

@[simp, grind =]
theorem schurFunctor_obj {n : ℕ} (μ : n.Partition) (X : C) :
    (schurFunctor k μ).obj X = schurObj k X μ := (rfl)

/-- Canonical isomorphism `S_{(n)}(X) ≅ Sym^n(X)`. -/
noncomputable def schurObjIndiscreteIso (X : C) (n : ℕ) :
    schurObj k X (Nat.Partition.indiscrete n) ≅ symmetricPowerObj k X n where
  hom := schurObjι k X (Nat.Partition.indiscrete n) ≫ symmetricPowerObjπ k X n
  inv := symmetricPowerObjι k X n ≫ schurObjπ k X (Nat.Partition.indiscrete n)
  hom_inv_id := by
    rw [Category.assoc, symmetricPowerObjπ_comp_ι_assoc, ← youngIdempotentHom_indiscrete,
      ← schurObjπ_comp_ι_assoc, schurObjι_comp_π_assoc, schurObjι_comp_π]
  inv_hom_id := by
    rw [Category.assoc, schurObjπ_comp_ι_assoc, youngIdempotentHom_indiscrete,
      ← symmetricPowerObjπ_comp_ι_assoc, symmetricPowerObjι_comp_π_assoc,
      symmetricPowerObjι_comp_π]

/-- Canonical isomorphism `S_{(1^n)}(X) ≅ Λ^n(X)`. -/
noncomputable def schurObjOnesIso (X : C) (n : ℕ) :
    schurObj k X (TauCeti.Nat.Partition.ones n) ≅ CategoryTheory.exteriorPowerObj k X n where
  hom := schurObjι k X (TauCeti.Nat.Partition.ones n) ≫ CategoryTheory.exteriorPowerObjπ k X n
  inv := CategoryTheory.exteriorPowerObjι k X n ≫ schurObjπ k X (TauCeti.Nat.Partition.ones n)
  hom_inv_id := by
    rw [Category.assoc, CategoryTheory.exteriorPowerObjπ_comp_ι_assoc, ← youngIdempotentHom_ones,
      ← schurObjπ_comp_ι_assoc, schurObjι_comp_π_assoc, schurObjι_comp_π]
  inv_hom_id := by
    rw [Category.assoc, schurObjπ_comp_ι_assoc, youngIdempotentHom_ones,
      ← CategoryTheory.exteriorPowerObjπ_comp_ι_assoc,
      CategoryTheory.exteriorPowerObjι_comp_π_assoc, CategoryTheory.exteriorPowerObjι_comp_π]

/-- Any `k`-linear braided strong monoidal functor preserves Schur objects:
`F.obj (schurObj k X μ) ≅ schurObj k (F.obj X) μ`. -/
noncomputable def mapSchurObjIso
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Braided] (X : C) {n : ℕ} (μ : n.Partition) :
    F.obj (schurObj k X μ) ≅ schurObj k (F.obj X) μ where
  hom := F.map (schurObjι k X μ) ≫ (Functor.Monoidal.mapTensorPowIso F X n).hom ≫
    schurObjπ k (F.obj X) μ
  inv := schurObjι k (F.obj X) μ ≫ (Functor.Monoidal.mapTensorPowIso F X n).inv ≫
    F.map (schurObjπ k X μ)
  hom_inv_id := by
    simp only [Category.assoc]
    rw [schurObjπ_comp_ι_assoc, youngIdempotentHom_def,
      ← map_tensorPowAlgHom_comp_mapTensorPowIso_hom_assoc, Iso.hom_inv_id_assoc,
      ← F.map_comp, ← F.map_comp, ← youngIdempotentHom_def, ← schurObjπ_comp_ι_assoc,
      schurObjι_comp_π_assoc, schurObjι_comp_π, F.map_id]
  inv_hom_id := by
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, schurObjπ_comp_ι, youngIdempotentHom_def,
      map_tensorPowAlgHom_comp_mapTensorPowIso_hom_assoc, Iso.inv_hom_id_assoc,
      ← youngIdempotentHom_def, ← schurObjπ_comp_ι_assoc, schurObjι_comp_π_assoc,
      schurObjι_comp_π]

/-- The `μ`-isotypic component `X^{\otimes n}[μ]` of `TauCeti.tensorPow X n`, defined as the
categorical image of the central Specht projection `spechtCentralIdempotentHom k X μ`. -/
@[expose] noncomputable def schurIsotypicObj (X : C) {n : ℕ} (μ : n.Partition) : C :=
  Limits.image (spechtCentralIdempotentHom k X μ)

/-- Canonical split monomorphism `schurIsotypicObj k X μ ⟶ TauCeti.tensorPow X n`. -/
@[expose] noncomputable def schurIsotypicObjι (X : C) {n : ℕ} (μ : n.Partition) :
    schurIsotypicObj k X μ ⟶ TauCeti.tensorPow X n :=
  Limits.image.ι (spechtCentralIdempotentHom k X μ)

instance (X : C) {n : ℕ} (μ : n.Partition) : Mono (schurIsotypicObjι k X μ) :=
  inferInstanceAs (Mono (Limits.image.ι (spechtCentralIdempotentHom k X μ)))

/-- Canonical split epimorphism `TauCeti.tensorPow X n ⟶ schurIsotypicObj k X μ`. -/
@[expose] noncomputable def schurIsotypicObjπ (X : C) {n : ℕ} (μ : n.Partition) :
    TauCeti.tensorPow X n ⟶ schurIsotypicObj k X μ :=
  Limits.factorThruImage (spechtCentralIdempotentHom k X μ)

instance (X : C) {n : ℕ} (μ : n.Partition) : Epi (schurIsotypicObjπ k X μ) :=
  inferInstanceAs (Epi (Limits.factorThruImage (spechtCentralIdempotentHom k X μ)))

@[reassoc (attr := simp)]
theorem schurIsotypicObjπ_comp_ι (X : C) {n : ℕ} (μ : n.Partition) :
    schurIsotypicObjπ k X μ ≫ schurIsotypicObjι k X μ = spechtCentralIdempotentHom k X μ :=
  Limits.image.fac (spechtCentralIdempotentHom k X μ)

@[reassoc (attr := simp)]
theorem schurIsotypicObjι_comp_π (X : C) {n : ℕ} (μ : n.Partition) :
    schurIsotypicObjι k X μ ≫ schurIsotypicObjπ k X μ = 𝟙 (schurIsotypicObj k X μ) := by
  rw [← cancel_mono (schurIsotypicObjι k X μ), ← cancel_epi (schurIsotypicObjπ k X μ)]
  simp [schurIsotypicObjπ_comp_ι_assoc]

/-- `IsZero (schurIsotypicObj k X μ) ↔ spechtCentralIdempotentHom k X μ = 0`. -/
theorem isZero_schurIsotypicObj_iff (X : C) {n : ℕ} (μ : n.Partition) :
    IsZero (schurIsotypicObj k X μ) ↔ spechtCentralIdempotentHom k X μ = 0 :=
  isZero_image_of_idem (spechtCentralIdempotentHom_idem k X μ)

/-- **Isotypic direct-sum decomposition of `X^{\otimes n}`**: in any abelian `k`-linear symmetric
monoidal category over a characteristic-zero field `k`, `TauCeti.tensorPow X n` decomposes
canonically as the biproduct of its Specht isotypic components. -/
noncomputable def tensorPowIsoBiproductSchurIsotypic [HasFiniteBiproducts C] (X : C) (n : ℕ) :
    TauCeti.tensorPow X n ≅ ⨁ (fun μ : n.Partition ↦ schurIsotypicObj k X μ) where
  hom := biproduct.lift fun μ ↦ schurIsotypicObjπ k X μ
  inv := biproduct.desc fun μ ↦ schurIsotypicObjι k X μ
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp_rw [schurIsotypicObjπ_comp_ι]
    exact sum_spechtCentralIdempotentHom k X n
  inv_hom_id := by
    ext ν μ
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    by_cases h : μ = ν
    · subst h; simp
    · rw [dite_eq_right_iff.mpr (fun heq ↦ (h heq).elim),
        ← cancel_mono (schurIsotypicObjι k X ν), ← cancel_epi (schurIsotypicObjπ k X μ)]
      simp only [Category.assoc, schurIsotypicObjπ_comp_ι_assoc, schurIsotypicObjπ_comp_ι,
        zero_comp, comp_zero]
      exact spechtCentralIdempotentHom_comp_of_ne k X h

/-- `S_μ(X)` vanishes if and only if the `μ`-isotypic component `X^{\otimes n}[μ]` vanishes. -/
theorem isZero_schurObj_iff_isZero_schurIsotypicObj (X : C) {n : ℕ} (μ : n.Partition) :
    IsZero (schurObj k X μ) ↔ IsZero (schurIsotypicObj k X μ) := by
  rw [isZero_schurObj_iff, isZero_schurIsotypicObj_iff]
  constructor
  · intro h
    have heq := spechtCentralIdempotent_eq_conj_sum_youngSymmetrizer k μ
    have hc : (tensorPowAlgHom k X n (μ.youngSymmetrizer k)).asHom = 0 := by
      have hne : algebraMap ℚ k
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) ≠ 0 := by
        have hcast := (youngSymmetrizer_quasiIdempotent_scalar
          (TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
          ℚ μ).1.2.1
        rw [YoungDiagram.card_ofPartition μ] at hcast
        have hne_fin : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ) ≠ 0 := by
          rw [TauCeti.finrank_spechtModule μ]
          intro hz
          rw [hz, div_zero] at hcast
          have hprod : (∏ c ∈ (YoungDiagram.ofPartition μ).cells,
              ((YoungDiagram.ofPartition μ).hookLength c : ℚ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun c _ ↦
              Nat.cast_ne_zero.mpr (YoungDiagram.hookLength_pos _ c).ne'
          exact hprod hcast.symm
        exact (map_ne_zero _).mpr (div_ne_zero hne_fin
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      rw [youngIdempotentHom_def, normalizedYoungIdempotent_def, map_smul] at h
      exact (smul_eq_zero.mp h).resolve_left hne
    rw [spechtCentralIdempotentHom_def, heq, map_smul, map_sum]
    change _ •
      (∑ σ : Equiv.Perm (Fin n),
        tensorPowAlgHom k X n
          (MonoidAlgebra.single σ 1 * μ.youngSymmetrizer k *
            MonoidAlgebra.single σ⁻¹ 1)).asHom = 0
    rw [end_sum_asHom]
    have hzero : ∀ σ : Equiv.Perm (Fin n),
        (tensorPowAlgHom k X n
          (MonoidAlgebra.single σ 1 * μ.youngSymmetrizer k *
            MonoidAlgebra.single σ⁻¹ 1)).asHom = 0 := fun σ ↦ by
      rw [map_mul, map_mul, End.mul_asHom, End.mul_asHom, hc, zero_comp, comp_zero]
    rw [Finset.sum_eq_zero fun σ _ ↦ hzero σ, smul_zero]
  · intro h
    have habs := spechtCentralIdempotent_mul_normalizedYoungIdempotent k μ μ
    simp only [ite_true] at habs
    rw [youngIdempotentHom_def, ← habs, map_mul, End.mul_asHom, ← spechtCentralIdempotentHom_def,
      h, comp_zero]

/-! ### 3. Column-Length Vanishing Criterion for Schur Functors -/

section ColumnVanishing

private def permShiftIter : ∀ (a r : ℕ), Equiv.Perm (Fin r) →* Equiv.Perm (Fin (a + r))
  | 0, r => (finCongr (Nat.zero_add r).symm).permCongrHom.toMonoidHom
  | a + 1, r =>
      (finCongr (Nat.succ_add a r).symm).permCongrHom.toMonoidHom.comp
        (TauCeti.permShiftSucc.comp (permShiftIter a r))

private theorem permShiftIter_apply_lt : ∀ (a r : ℕ) (τ : Equiv.Perm (Fin r))
    (x : Fin (a + r)), x.val < a → permShiftIter a r τ x = x
  | 0, _, _, _, hx => absurd hx (Nat.not_lt_zero _)
  | a + 1, r, τ, x, hx => by
    set y : Fin ((a + r) + 1) := finCongr (Nat.succ_add a r) x
    have hyval : y.val = x.val := rfl
    change finCongr (Nat.succ_add a r).symm
      (TauCeti.permShiftSucc (permShiftIter a r τ) y) = x
    cases hy : y using Fin.cases with
    | zero =>
      rw [TauCeti.permShiftSucc_apply_zero, ← hy]
      exact (finCongr (Nat.succ_add a r)).symm_apply_apply x
    | succ i =>
      have hi : i.val < a := by
        have : i.val + 1 = x.val := by rw [← Fin.val_succ, ← hy, hyval]
        omega
      rw [TauCeti.permShiftSucc_apply_succ, permShiftIter_apply_lt a r τ i hi, ← hy]
      exact (finCongr (Nat.succ_add a r)).symm_apply_apply x

private theorem permShiftIter_apply_add : ∀ (a r : ℕ) (τ : Equiv.Perm (Fin r)) (i : Fin r),
    permShiftIter a r τ ⟨a + i.val, by omega⟩ = ⟨a + (τ i).val, by omega⟩
  | 0, r, τ, i => by ext; simp [permShiftIter]
  | a + 1, r, τ, i => by
    change finCongr (Nat.succ_add a r).symm
      (TauCeti.permShiftSucc (permShiftIter a r τ)
        (finCongr (Nat.succ_add a r) ⟨a + 1 + i.val, by omega⟩)) = _
    have hs : finCongr (Nat.succ_add a r) ⟨a + 1 + i.val, by omega⟩ =
        (⟨a + i.val, by omega⟩ : Fin (a + r)).succ := by ext; simp; omega
    rw [hs, TauCeti.permShiftSucc_apply_succ, permShiftIter_apply_add a r τ i]
    ext; simp; omega

private theorem sign_permShiftIter : ∀ (a r : ℕ) (τ : Equiv.Perm (Fin r)),
    Equiv.Perm.sign (permShiftIter a r τ) = Equiv.Perm.sign τ
  | 0, r, τ => by
    change Equiv.Perm.sign ((finCongr (Nat.zero_add r).symm).permCongr τ) = _
    rw [Equiv.Perm.sign_permCongr]
  | a + 1, r, τ => by
    change Equiv.Perm.sign ((finCongr (Nat.succ_add a r).symm).permCongr
      (TauCeti.permShiftSucc (permShiftIter a r τ))) = _
    rw [Equiv.Perm.sign_permCongr, TauCeti.sign_permShiftSucc]
    exact sign_permShiftIter a r τ

omit [CharZero k] in
private theorem tensorPowAlgHom_sum_sign_single (X : C) {r m : ℕ}
    (f : Equiv.Perm (Fin r) → Equiv.Perm (Fin m)) :
    (tensorPowAlgHom k X m
      (∑ τ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign τ : ℤ) : k) • MonoidAlgebra.single (f τ) 1)).asHom =
      ∑ τ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign τ : ℤ) : k) • TauCeti.tensorPowPerm X m (f τ) := by
  rw [map_sum, end_sum_asHom]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_smul]; change _ • (tensorPowAlgHom k X m (MonoidAlgebra.single (f τ) 1)).asHom = _
  rw [tensorPowAlgHom_single, one_smul]

omit [CharZero k] in
private theorem tensorPowAlgHom_domCongr_eq_zero (X : C) {m n : ℕ} (h : m = n)
    (x : MonoidAlgebra k (Equiv.Perm (Fin m)))
    (hx : (tensorPowAlgHom k X m x).asHom = 0) :
    (tensorPowAlgHom k X n (MonoidAlgebra.domCongr k k (finCongr h).permCongrHom x)).asHom = 0 := by
  subst h
  have hdom : MonoidAlgebra.domCongr k k (finCongr rfl).permCongrHom x = x := by
    ext σ
    have h1 : (Equiv.refl (Fin m) : Equiv.Perm (Fin m)) = 1 := rfl
    have h2 : Equiv.symm (1 : Equiv.Perm (Fin m)) = 1 := rfl
    simp [h1, h2]
  rw [hdom]; exact hx

omit [Abelian C] in
private theorem tensorPowPerm_finCongr (X : C) {p q : ℕ} (h : p = q) (ρ : Equiv.Perm (Fin p)) :
    TauCeti.tensorPowPerm X q ((finCongr h).permCongr ρ) =
      eqToHom (congrArg (TauCeti.tensorPow X) h.symm) ≫
        TauCeti.tensorPowPerm X p ρ ≫ eqToHom (congrArg (TauCeti.tensorPow X) h) := by
  subst h; have h1 : (Equiv.refl (Fin p) : Equiv.Perm (Fin p)) = 1 := rfl; simp [h1]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

private theorem antisymmetrizer_permShiftIter_eq_zero (X : C) {r : ℕ}
    (hr : CategoryTheory.antisymmetrizerLinear k X r = 0) :
    ∀ a : ℕ,
      (tensorPowAlgHom k X (a + r)
        (∑ τ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign τ : ℤ) : k) •
            MonoidAlgebra.single (permShiftIter a r τ) 1)).asHom = 0
  | 0 => by
    rw [tensorPowAlgHom_sum_sign_single]
    have hstep :
        (∑ τ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign τ : ℤ) : k) • TauCeti.tensorPowPerm X (0 + r) (permShiftIter 0 r τ)) =
        eqToHom (congrArg (TauCeti.tensorPow X) (Nat.zero_add r)) ≫
          ((r.factorial : k) • CategoryTheory.antisymmetrizerLinear k X r) ≫
          eqToHom (congrArg (TauCeti.tensorPow X) (Nat.zero_add r).symm) := by
      rw [CategoryTheory.antisymmetrizerLinear_def, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_smul,
        Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change _ • TauCeti.tensorPowPerm X (0 + r) ((finCongr (Nat.zero_add r).symm).permCongr τ) = _
      rw [tensorPowPerm_finCongr X (Nat.zero_add r).symm, Int.cast_smul_eq_zsmul,
        Linear.smul_comp, Linear.comp_smul]
    rw [hstep, hr, smul_zero, zero_comp, comp_zero]
  | a + 1 => by
    have ih := antisymmetrizer_permShiftIter_eq_zero X hr a
    rw [tensorPowAlgHom_sum_sign_single] at ih ⊢
    have hwhisk : ∀ (s : Finset (Equiv.Perm (Fin r)))
        (g : Equiv.Perm (Fin r) → (TauCeti.tensorPow X (a + r) ⟶ TauCeti.tensorPow X (a + r))),
        X ◁ ∑ τ ∈ s, g τ = ∑ τ ∈ s, X ◁ g τ := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ihs =>
        rw [Finset.sum_insert hx, MonoidalPreadditive.whiskerLeft_add, ihs, Finset.sum_insert hx]
    have hstep :
        (∑ τ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign τ : ℤ) : k) •
            TauCeti.tensorPowPerm X (a + 1 + r) (permShiftIter (a + 1) r τ)) =
        eqToHom (congrArg (TauCeti.tensorPow X) (Nat.succ_add a r)) ≫
          (X ◁ ∑ τ : Equiv.Perm (Fin r),
            ((Equiv.Perm.sign τ : ℤ) : k) •
              TauCeti.tensorPowPerm X (a + r) (permShiftIter a r τ)) ≫
          eqToHom (congrArg (TauCeti.tensorPow X) (Nat.succ_add a r).symm) := by
      rw [hwhisk, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      change _ • TauCeti.tensorPowPerm X (a + 1 + r)
          ((finCongr (Nat.succ_add a r).symm).permCongr
            (TauCeti.permShiftSucc (permShiftIter a r τ))) = _
      rw [tensorPowPerm_finCongr X (Nat.succ_add a r).symm, TauCeti.tensorPowPerm_permShiftSucc,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    rw [hstep, ih, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

/-- **Column-length vanishing criterion**: in an abelian `k`-linear symmetric monoidal category
with `k`-bilinear tensor product over a characteristic-zero field `k`, if
`IsZero (exteriorPowerObj k X m)` and the first column of `YoungDiagram.ofPartition μ` has length
at least `m`, then `IsZero (schurObj k X μ)`. -/
theorem isZero_schurObj_of_isZero_exteriorPowerObj
    {X : C} {m n : ℕ} {μ : n.Partition}
    (hm : IsZero (CategoryTheory.exteriorPowerObj k X m))
    (hcol : m ≤ (YoungDiagram.ofPartition μ).colLen 0) :
    IsZero (schurObj k X μ) := by
  classical
  let D : YoungDiagram := YoungDiagram.ofPartition μ
  let t : TauCeti.YoungTableau D := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let r : ℕ := D.colLen 0
  have hr_zero : CategoryTheory.antisymmetrizerLinear k X r = 0 :=
    CategoryTheory.antisymmetrizerLinear_eq_zero_of_le k hcol
      ((CategoryTheory.isZero_exteriorPowerObj_iff k X m).mp hm)
  have hcard : D.card = n := YoungDiagram.card_ofPartition μ
  let s0 : Finset (Fin D.card) := Finset.univ.filter (fun i ↦ t.colIndex i = 0)
  have hs0_card : s0.card = r := by
    have heq : s0 = Finset.univ.image
        (fun i : Fin r ↦ t ⟨(i.val, 0), D.mem_iff_lt_colLen.mpr i.isLt⟩) := by
      ext x
      simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        have hcol0 : (t.symm x).1.2 = 0 := by rw [← TauCeti.YoungTableau.colIndex_def, hx]
        have hmem0 : ((t.symm x).1.1, 0) ∈ D := by
          have : (t.symm x).1 ∈ D := by simp
          rwa [← hcol0]
        have hlt : (t.symm x).1.1 < r := D.mem_iff_lt_colLen.mp hmem0
        refine ⟨⟨(t.symm x).1.1, hlt⟩, ?_⟩
        have hpair : (⟨((t.symm x).1.1, 0), D.mem_iff_lt_colLen.mpr hlt⟩ : D.cells) = t.symm x :=
          Subtype.ext (Prod.ext rfl hcol0.symm)
        rw [hpair, Equiv.apply_symm_apply]
      · rintro ⟨i, rfl⟩
        rw [TauCeti.YoungTableau.colIndex_def, Equiv.symm_apply_apply]
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro i j hij; exact Fin.ext (congrArg (fun c : D.cells ↦ c.1.1) (t.injective hij))
  have hr_le : r ≤ n := by rw [← hs0_card, ← hcard]; simpa using Finset.card_le_univ s0
  let a : ℕ := n - r
  have har : a + r = n := Nat.sub_add_cancel hr_le
  let H : Subgroup (Equiv.Perm (Fin D.card)) :=
    { carrier := { q | ∀ i, t.colIndex i ≠ 0 → q i = i }
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun {p q} hp hq i hi ↦ by rw [Equiv.Perm.mul_apply, hq i hi, hp i hi]
      inv_mem' := fun {q} hq i hi ↦ q.injective (by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hq i hi]) }
  let K : Subgroup (Equiv.Perm (Fin D.card)) :=
    { carrier := { q | q ∈ t.colSubgroup ∧ ∀ i, t.colIndex i = 0 → q i = i }
      one_mem' := ⟨t.colSubgroup.one_mem, fun _ _ ↦ rfl⟩
      mul_mem' := fun {p q} hp hq ↦
        ⟨t.colSubgroup.mul_mem hp.1 hq.1, fun i hi ↦ by
          rw [Equiv.Perm.mul_apply, hq.2 i hi, hp.2 i hi]⟩
      inv_mem' := fun {q} hq ↦
        ⟨t.colSubgroup.inv_mem hq.1, fun i hi ↦ q.injective (by
          rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hq.2 i hi])⟩ }
  have hH_sub : ∀ q : H, (q : Equiv.Perm (Fin D.card)) ∈ t.colSubgroup := by
    intro ⟨q, hq⟩; rw [TauCeti.YoungTableau.mem_colSubgroup]; intro i
    by_cases hi : t.colIndex i = 0
    · by_contra hne
      have hne0 : t.colIndex (q i) ≠ 0 := by rwa [hi] at hne
      exact hne0 (by rw [q.injective (hq (q i) hne0), hi])
    · rw [hq i hi]
  let prodEquiv : ↥K × ↥H ≃ ↥t.colSubgroup :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1, t.colSubgroup.mul_mem p.1.2.1 (hH_sub p.2)⟩
      invFun := fun q ↦
        let hcol_q : ∀ i, t.colIndex (q.1 i) = t.colIndex i :=
          TauCeti.YoungTableau.mem_colSubgroup.mp q.2
        let hcol_qi : ∀ i, t.colIndex (q.1⁻¹ i) = t.colIndex i :=
          TauCeti.YoungTableau.mem_colSubgroup.mp (t.colSubgroup.inv_mem q.2)
        let qH : Equiv.Perm (Fin D.card) :=
          { toFun := fun i ↦ if t.colIndex i = 0 then q.1 i else i
            invFun := fun i ↦ if t.colIndex i = 0 then q.1⁻¹ i else i
            left_inv := fun i ↦ by by_cases hi : t.colIndex i = 0 <;> simp [hi, hcol_q]
            right_inv := fun i ↦ by
              by_cases hi : t.colIndex i = 0
              · have hqi : t.colIndex (q.1.symm i) = 0 := by
                  change t.colIndex (q.1⁻¹ i) = 0; rw [hcol_qi, hi]
                simp [hi, hqi]
              · simp [hi] }
        let qK : Equiv.Perm (Fin D.card) :=
          { toFun := fun i ↦ if t.colIndex i = 0 then i else q.1 i
            invFun := fun i ↦ if t.colIndex i = 0 then i else q.1⁻¹ i
            left_inv := fun i ↦ by by_cases hi : t.colIndex i = 0 <;> simp [hi, hcol_q]
            right_inv := fun i ↦ by
              by_cases hi : t.colIndex i = 0
              · simp [hi]
              · have hqi : t.colIndex (q.1.symm i) ≠ 0 := by
                  change t.colIndex (q.1⁻¹ i) ≠ 0; rw [hcol_qi]; exact hi
                simp [hi, hqi] }
        (⟨qK, ⟨TauCeti.YoungTableau.mem_colSubgroup.mpr fun i ↦ by
            by_cases hi : t.colIndex i = 0 <;> simp [qK, hi, hcol_q],
          fun i hi ↦ by simp [qK, hi]⟩⟩, ⟨qH, fun i hi ↦ by simp [qH, hi]⟩)
      left_inv := fun ⟨⟨qK, hK⟩, ⟨qH, hH⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext (Equiv.Perm.ext fun i ↦ ?_))
          (Subtype.ext (Equiv.Perm.ext fun i ↦ ?_))
        · simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
          by_cases hi : t.colIndex i = 0
          · simp [hi, hK.2 i hi]
          · simp [hi, hH i hi]
        · simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
          by_cases hi : t.colIndex i = 0
          · have hqi : t.colIndex (qH i) = 0 := by
              rw [(TauCeti.YoungTableau.mem_colSubgroup.mp (hH_sub ⟨qH, hH⟩)) i, hi]
            simp [hi, hK.2 (qH i) hqi]
          · simp [hi, hH i hi]
      right_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext; apply Equiv.Perm.ext; intro i
        simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        by_cases hi : t.colIndex i = 0
        · have hqi : t.colIndex (q i) = 0 := by
            rw [(TauCeti.YoungTableau.mem_colSubgroup.mp hq) i, hi]
          simp [hi, hqi]
        · simp [hi] }
  let bK : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)) :=
    ∑ q : ↥K, ((Equiv.Perm.sign q.1 : ℤ) : ℚ) • MonoidAlgebra.single q.1 (1 : ℚ)
  let bH : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)) :=
    ∑ q : ↥H, ((Equiv.Perm.sign q.1 : ℤ) : ℚ) • MonoidAlgebra.single q.1 (1 : ℚ)
  have hcol_fac : t.columnAntisymmetrizer (R := ℚ) = bK * bH := by
    rw [TauCeti.YoungTableau.columnAntisymmetrizer_def, ← Equiv.sum_comp prodEquiv,
      Fintype.sum_prod_type]
    simp only [bK, bH]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun qK _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun qH _ ↦ ?_
    simp only [prodEquiv, Equiv.coe_fn_mk, MonoidAlgebra.of_apply, map_mul, Units.val_mul,
      Int.cast_mul, smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one,
      smul_smul, Int.cast_smul_eq_zsmul]
    rw [mul_comm, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
  have hs0c_card : s0ᶜ.card = a := by
    have := Finset.card_compl_add_card s0; rw [hs0_card, Fintype.card_fin] at this; omega
  let eCompl : Fin a ≃ ↥(s0ᶜ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hs0c_card])
  let eCol0 : Fin r ≃ ↥s0 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hs0_card])
  let πSum : Fin a ⊕ Fin r ≃ Fin D.card :=
    (eCompl.sumCongr eCol0).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i ↦ if h : i ∈ s0 then Sum.inr ⟨i, h⟩ else Sum.inl ⟨i, by simpa using h⟩
        left_inv := fun x ↦ by
          cases x with
          | inl u => have hu : u.1 ∉ s0 := Finset.mem_compl.mp u.2; simp [hu]
          | inr v => simp [v.2]
        right_inv := fun i ↦ by by_cases h : i ∈ s0 <;> simp [h] }
  let π : Fin (a + r) ≃ Fin D.card := finSumFinEquiv.symm.trans πSum
  have hπ_lt : ∀ x : Fin (a + r), x.val < a → t.colIndex (π x) ≠ 0 := by
    intro x hx
    have hfin : finSumFinEquiv.symm x = Sum.inl ⟨x.val, hx⟩ :=
      finSumFinEquiv.injective (by simp [finSumFinEquiv_apply_left])
    have hmem : π x ∈ s0ᶜ := by
      change πSum (finSumFinEquiv.symm x) ∈ s0ᶜ; rw [hfin]; exact (eCompl ⟨x.val, hx⟩).2
    simpa [s0] using hmem
  have hπ_ge : ∀ i : Fin r, t.colIndex (π ⟨a + i.val, by omega⟩) = 0 := by
    intro i
    have hfin : finSumFinEquiv.symm (⟨a + i.val, by omega⟩ : Fin (a + r)) = Sum.inr i := by
      apply finSumFinEquiv.injective; ext; simp [finSumFinEquiv_apply_right]
    have hmem : π ⟨a + i.val, by omega⟩ ∈ s0 := by
      change πSum (finSumFinEquiv.symm ⟨a + i.val, by omega⟩) ∈ s0; rw [hfin]; exact (eCol0 i).2
    simpa [s0] using hmem
  have hH_ge : ∀ (q : ↥H) (i : Fin r), a ≤ (π.symm (q.1 (π ⟨a + i.val, by omega⟩))).val := by
    intro q i; by_contra hlt; push Not at hlt
    have hneq := hπ_lt (π.symm (q.1 (π ⟨a + i.val, by omega⟩))) hlt
    rw [Equiv.apply_symm_apply] at hneq
    exact hneq (by rw [(TauCeti.YoungTableau.mem_colSubgroup.mp (hH_sub q)) _]; exact hπ_ge i)
  let restrictH (q : ↥H) (i : Fin r) : Fin r :=
    ⟨(π.symm (q.1 (π ⟨a + i.val, by omega⟩))).val - a, by
      have := hH_ge q i; have := (π.symm (q.1 (π ⟨a + i.val, by omega⟩))).isLt; omega⟩
  have hrestrict_mk : ∀ (q : ↥H) (i : Fin r),
      (⟨a + (restrictH q i).val, by omega⟩ : Fin (a + r)) =
        π.symm (q.1 (π ⟨a + i.val, by omega⟩)) := by
    intro q i; have := hH_ge q i; ext; simp [restrictH]; omega
  let hEquiv : Equiv.Perm (Fin r) ≃ ↥H :=
    { toFun := fun τ ↦ ⟨π.permCongr (permShiftIter a r τ), by
        intro i hi; change π (permShiftIter a r τ (π.symm i)) = i
        have hlt : (π.symm i).val < a := by
          by_contra hge; push Not at hge
          have hj : π.symm i = ⟨a + ((π.symm i).val - a), by omega⟩ := by ext; simp; omega
          have h0 := hπ_ge ⟨(π.symm i).val - a, by omega⟩
          rw [← hj, Equiv.apply_symm_apply] at h0; exact hi h0
        rw [permShiftIter_apply_lt a r τ (π.symm i) hlt, Equiv.apply_symm_apply]⟩
      invFun := fun q ↦
        { toFun := restrictH q
          invFun := restrictH q⁻¹
          left_inv := fun i ↦ by
            ext; change (π.symm (q.1⁻¹ (π ⟨a + (restrictH q i).val, _⟩))).val - a = i.val
            rw [hrestrict_mk q i, Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply,
              inv_mul_cancel, Equiv.Perm.one_apply, Equiv.symm_apply_apply]
            simp
          right_inv := fun i ↦ by
            ext; change (π.symm (q.1 (π ⟨a + (restrictH q⁻¹ i).val, _⟩))).val - a = i.val
            rw [hrestrict_mk q⁻¹ i, Equiv.apply_symm_apply]
            change (π.symm (q.1 (q.1⁻¹ (π ⟨a + i.val, _⟩)))).val - a = i.val
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
              Equiv.symm_apply_apply]
            simp }
      left_inv := fun τ ↦ by
        ext i
        change (π.symm (π (permShiftIter a r τ (π.symm (π ⟨a + i.val, _⟩))))).val - a = (τ i).val
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, permShiftIter_apply_add]; simp
      right_inv := fun q ↦ by
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        change π (permShiftIter a r _ (π.symm x)) = q.1 x
        by_cases hlt : (π.symm x).val < a
        · rw [permShiftIter_apply_lt a r _ (π.symm x) hlt, Equiv.apply_symm_apply]
          have hne := hπ_lt (π.symm x) hlt; rw [Equiv.apply_symm_apply] at hne
          exact (q.2 x hne).symm
        · push Not at hlt
          let i : Fin r := ⟨(π.symm x).val - a, by omega⟩
          have hxi : π.symm x = ⟨a + i.val, by omega⟩ := by ext; simp [i]; omega
          rw [hxi, permShiftIter_apply_add]
          change π ⟨a + (restrictH q i).val, _⟩ = q.1 x
          rw [hrestrict_mk q i, Equiv.apply_symm_apply, ← hxi, Equiv.apply_symm_apply] }
  let φ : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)) →+* MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    (MonoidAlgebra.domCongr k k (finCongr hcard).permCongrHom).toRingHom.comp
      (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin D.card)) (Algebra.ofId ℚ k)).toRingHom
  have hy_eq : μ.youngSymmetrizer k = φ t.rowSymmetrizer * φ bK * φ bH := by
    rw [Nat.Partition.youngSymmetrizer_def, TauCeti.YoungTableau.youngSymmetrizerOver_def]
    change φ t.youngSymmetrizer = _
    rw [TauCeti.YoungTableau.youngSymmetrizer_def, hcol_fac, map_mul, map_mul, mul_assoc]
  let σπ : Equiv.Perm (Fin n) := (finCongr har).symm.trans (π.trans (finCongr hcard))
  have hbH_conj :
      φ bH =
        MonoidAlgebra.single σπ (1 : k) *
          MonoidAlgebra.domCongr k k (finCongr har).permCongrHom
            (∑ τ : Equiv.Perm (Fin r),
              ((Equiv.Perm.sign τ : ℤ) : k) •
                MonoidAlgebra.single (permShiftIter a r τ) (1 : k)) *
          MonoidAlgebra.single σπ⁻¹ (1 : k) := by
    simp only [bH, φ, RingHom.comp_apply, map_sum,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      MonoidAlgebra.mapAlgHom_single, MonoidAlgebra.domCongr_single,
      Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]
    rw [← Equiv.sum_comp hEquiv]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [hEquiv, Equiv.coe_fn_mk, Equiv.Perm.sign_permCongr, sign_permShiftIter, map_intCast]
    change MonoidAlgebra.domCongr k k (finCongr hcard).permCongrHom _ = _
    rw [MonoidAlgebra.domCongr_single]
    refine congrArg (fun ρ ↦ MonoidAlgebra.single ρ ((Equiv.Perm.sign τ : ℤ) : k)) ?_
    ext x
    simp [σπ]
  have hbH_zero : (tensorPowAlgHom k X n (φ bH)).asHom = 0 := by
    rw [hbH_conj, map_mul, map_mul, End.mul_asHom, End.mul_asHom]
    have hinner := tensorPowAlgHom_domCongr_eq_zero k X har _
      (antisymmetrizer_permShiftIter_eq_zero k X hr_zero a)
    rw [hinner, zero_comp, comp_zero]
  rw [isZero_schurObj_iff, youngIdempotentHom_def, normalizedYoungIdempotent_def, hy_eq,
    map_smul, map_mul, map_mul]
  change _ • ((tensorPowAlgHom k X n (φ t.rowSymmetrizer) *
      tensorPowAlgHom k X n (φ bK) * tensorPowAlgHom k X n (φ bH)).asHom) = 0
  rw [End.mul_asHom, End.mul_asHom, hbH_zero, zero_comp, smul_zero]

end ColumnVanishing

end SchurFunctors

/-! ### 4. Hook–Content Identity and Universal Schur Functor Dimension Formula -/

section HookContentAndDimension

variable (k : Type u) [Field k] [CharZero k]

private theorem leftRegular_asAlgebraHom_apply_one {n : ℕ}
    (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) :
    (Representation.leftRegular ℚ (Equiv.Perm (Fin n))).asAlgebraHom x 1 = x := by
  have hx : x = ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ (x.coeff σ) := by
    ext σ; simp [MonoidAlgebra.coeff_sum]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h1 : MonoidAlgebra.single σ (x.coeff σ) = x.coeff σ • MonoidAlgebra.single σ (1 : ℚ) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one]
  change x.coeff σ • (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) σ)
      (MonoidAlgebra.single 1 1) = _
  rw [Representation.ofMulAction_single, smul_eq_mul, mul_one]

private theorem eq_zero_of_asAlgebraHom_spechtModule_eq_zero {n : ℕ}
    (x : MonoidAlgebra ℚ (Equiv.Perm (Fin n)))
    (hx : ∀ ν : n.Partition,
      Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) ν).ρ x = 0) :
    x = 0 := by
  let ρ := Representation.leftRegular ℚ (Equiv.Perm (Fin n))
  have hne : NeZero (n.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)⟩
  have hiso : ∀ ν : n.Partition, ∀ v ∈ (TauCeti.spechtIsotypicComponent ρ ν).toSubmodule,
      ρ.asAlgebraHom x v = 0 := by
    intro ν
    obtain ⟨S, hS, hScopy⟩ := TauCeti.exists_isInternal_spechtIsotypicComponent_copies ρ ν
    have hSzero : ∀ i, ∀ v : ↥(TauCeti.spechtIsotypicComponent ρ ν).toSubmodule,
        v ∈ (S i).toSubmodule → ρ.asAlgebraHom x v.1 = 0 := by
      intro i v hv
      obtain ⟨e⟩ := (hScopy i).2
      have hsub : (S i).toRepresentation.asAlgebraHom x ⟨v, hv⟩ = 0 := by
        apply e.toLinearEquiv.injective
        have hcomm : e.toLinearEquiv ((S i).toRepresentation.asAlgebraHom x ⟨v, hv⟩) =
            Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) ν).ρ x
              (e.toLinearEquiv ⟨v, hv⟩) := by
          have ha : x = ∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.single σ (x.coeff σ) := by
            ext σ; simp [MonoidAlgebra.coeff_sum]
          conv_lhs => rw [ha]
          conv_rhs => rw [ha]
          rw [map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
          change e.toLinearEquiv.toLinearMap _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have h1 : MonoidAlgebra.single σ (x.coeff σ) =
              x.coeff σ • MonoidAlgebra.single σ (1 : ℚ) := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [h1, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
            map_smul, Representation.asAlgebraHom_single_one,
            Representation.asAlgebraHom_single_one]
          congr 1; exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' σ) ⟨v, hv⟩
        rw [hcomm, hx ν, LinearMap.zero_apply, e.toLinearEquiv.map_zero]
      exact by simpa using congrArg (fun w ↦ w.1.1) hsub
    have hkerS : (⨆ i, (S i).toSubmodule) ≤
        LinearMap.ker ((ρ.asAlgebraHom x).comp
          (TauCeti.spechtIsotypicComponent ρ ν).toSubmodule.subtype) :=
      iSup_le fun i v hv ↦ hSzero i v hv
    rw [hS.submodule_iSup_eq_top] at hkerS
    intro v hv
    exact hkerS (by trivial : (⟨v, hv⟩ : ↥(TauCeti.spechtIsotypicComponent ρ ν).toSubmodule) ∈ ⊤)
  have hker : (⨆ ν : n.Partition, (TauCeti.spechtIsotypicComponent ρ ν).toSubmodule) ≤
      LinearMap.ker (ρ.asAlgebraHom x) := iSup_le fun ν v hv ↦ hiso ν v hv
  rw [(TauCeti.isInternal_spechtIsotypicComponent ρ).submodule_iSup_eq_top] at hker
  have h1 : ρ.asAlgebraHom x 1 = 0 := hker (by trivial)
  rwa [leftRegular_asAlgebraHom_apply_one] at h1

private theorem jucysMurphyEval_mul_spechtCentralIdempotent_rat {n : ℕ} (μ : n.Partition)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsSymmetric)
    (e : Fin n ≃ ↥(YoungDiagram.ofPartition μ).cells) :
    TauCeti.jucysMurphyEval ℚ n P * TauCeti.spechtCentralIdempotent ℚ μ =
      MvPolynomial.eval (fun i ↦ (YoungDiagram.cellContent (e i).1 : ℚ)) P •
        TauCeti.spechtCentralIdempotent ℚ μ := by
  rw [← sub_eq_zero]
  apply eq_zero_of_asAlgebraHom_spechtModule_eq_zero
  intro ν
  rw [map_sub, map_mul, map_smul, TauCeti.asAlgebraHom_spechtCentralIdempotent_spechtModule]
  by_cases h : μ = ν
  · subst h; simp only [ite_true]
    rw [Nat.Partition.asAlgebraHom_jucysMurphyEval_spechtModule μ hP e]; ext v; simp
  · simp [h]

/-- **Group-algebra hook–content identity** (Deligne 1990 §7; Deligne 2002 §1.7): over any
characteristic-zero field `k`, for every partition `μ ⊢ n` and scalar `d : k`,
`∑ σ : Perm (Fin n), (normalizedYoungIdempotent k μ).coeff σ * d ^ (orbitCount σ)` equals
`∏ c ∈ D(μ), (d + c.2 - c.1) / h(c)`. -/
theorem sum_coeff_normalizedYoungIdempotent_mul_pow_orbitCount
    {n : ℕ} (μ : n.Partition) (d : k) :
    ∑ σ : Equiv.Perm (Fin n),
        (normalizedYoungIdempotent k μ).coeff σ * d ^ (TauCeti.orbitCount σ) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
        ((d + (c.2 : k) - (c.1 : k)) / ((YoungDiagram.ofPartition μ).hookLength c : k)) := by
  let e : Fin n ≃ ↥(YoungDiagram.ofPartition μ).cells :=
    (Fin.castOrderIso (YoungDiagram.card_ofPartition μ).symm).toEquiv.trans
      (YoungDiagram.ofPartition μ).cells.equivFin.symm
  let cQ : Fin n → ℚ := fun i ↦ (YoungDiagram.cellContent (e i).1 : ℚ)
  let w : MonoidAlgebra k (Equiv.Perm (Fin n)) :=
    ∑ σ : Equiv.Perm (Fin n), d ^ (TauCeti.orbitCount σ) • MonoidAlgebra.single σ (1 : k)
  have hw_esymm : w = ∑ r ∈ Finset.range (n + 1),
      d ^ (n - r) • TauCeti.jucysMurphyEval k n (MvPolynomial.esymm (Fin n) k r) := by
    have hpart :
        (∑ r ∈ Finset.range (n + 1),
            d ^ (n - r) •
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
                  TauCeti.orbitCount σ + r = n),
                MonoidAlgebra.single σ (1 : k)) = w := by
      simp_rw [Finset.smul_sum]
      have hrew : ∀ r ∈ Finset.range (n + 1),
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
              TauCeti.orbitCount σ + r = n),
            d ^ (n - r) • MonoidAlgebra.single σ (1 : k)) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
              n - TauCeti.orbitCount σ = r),
            d ^ (TauCeti.orbitCount σ) • MonoidAlgebra.single σ (1 : k) := by
        intro r _
        have hfeq : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
              TauCeti.orbitCount σ + r = n) =
            Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ n - TauCeti.orbitCount σ = r) := by
          ext σ
          have hle : TauCeti.orbitCount σ ≤ n := by
            simpa [Nat.card_fin] using Equiv.Perm.orbitCount_le_card σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfeq]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hle : TauCeti.orbitCount σ ≤ n := by
          simpa [Nat.card_fin] using Equiv.Perm.orbitCount_le_card σ
        rw [← (Finset.mem_filter.mp hσ).2, Nat.sub_sub_self hle]
      rw [Finset.sum_congr rfl hrew]
      exact Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin n) ↦ n - TauCeti.orbitCount σ)
        (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n _))) _
    rw [← hpart]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Equiv.Perm.jucysMurphyEval_esymm_eq_sum_orbitCount]
  have hw_mul_z :
      w * TauCeti.spechtCentralIdempotent k μ =
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (d + (c.2 : k) - (c.1 : k))) •
          TauCeti.spechtCentralIdempotent k μ := by
    rw [hw_esymm, Finset.sum_mul]
    have hterm : ∀ r ∈ Finset.range (n + 1),
        (d ^ (n - r) • TauCeti.jucysMurphyEval k n (MvPolynomial.esymm (Fin n) k r)) *
          TauCeti.spechtCentralIdempotent k μ =
        (d ^ (n - r) *
            algebraMap ℚ k (MvPolynomial.eval cQ (MvPolynomial.esymm (Fin n) ℚ r))) •
          TauCeti.spechtCentralIdempotent k μ := by
      intro r _
      have hrat := jucysMurphyEval_mul_spechtCentralIdempotent_rat μ
        (MvPolynomial.esymm_isSymmetric (σ := Fin n) (R := ℚ) r) e
      have hmap := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ k)) hrat
      simp only [map_mul, map_smul, TauCeti.map_spechtCentralIdempotent] at hmap
      have hj : MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ k)
          (TauCeti.jucysMurphyEval ℚ n (MvPolynomial.esymm (Fin n) ℚ r)) =
          TauCeti.jucysMurphyEval k n (MvPolynomial.esymm (Fin n) k r) := by
        rw [Equiv.Perm.jucysMurphyEval_esymm_eq_sum_orbitCount,
          Equiv.Perm.jucysMurphyEval_esymm_eq_sum_orbitCount, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hj, ← algebraMap_smul k] at hmap
      rw [smul_mul_assoc, hmap, smul_smul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    congr 1
    have hvieta :
        (∑ r ∈ Finset.range (n + 1),
            d ^ (n - r) *
              algebraMap ℚ k (MvPolynomial.eval cQ (MvPolynomial.esymm (Fin n) ℚ r))) =
          ∏ i : Fin n, (d + algebraMap ℚ k (cQ i)) := by
      have hprod : ∏ i : Fin n, (d + algebraMap ℚ k (cQ i)) =
          ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
            d ^ (n - t.card) * ∏ i ∈ t, algebraMap ℚ k (cQ i) := by
        simp_rw [add_comm d]
        rw [Finset.prod_add (f := fun i : Fin n ↦ algebraMap ℚ k (cQ i)) (g := fun _ ↦ d)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,
          Fintype.card_fin, mul_comm]
      rw [hprod]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)).powerset)
        (t := Finset.range (n + 1)) (g := Finset.card)]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MvPolynomial.esymm_eq_sum_subtype, map_sum, map_sum, Finset.mul_sum]
        have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun t ↦ t.card = r) =
            Finset.powersetCard r Finset.univ := by ext t; simp [Finset.mem_powersetCard]
        rw [hfilt, Finset.sum_subtype (Finset.powersetCard r Finset.univ)
          (p := fun t : Finset (Fin n) ↦ t.card = r) (by simp)]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [map_prod, t.2]
      · intro t _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa [Fintype.card_fin] using Finset.card_le_univ t))
    rw [hvieta, ← Finset.prod_coe_sort (YoungDiagram.ofPartition μ).cells,
      ← Equiv.prod_comp e
        (fun c : ↥(YoungDiagram.ofPartition μ).cells ↦ d + (c.1.2 : k) - (c.1.1 : k))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [cQ, YoungDiagram.cellContent_def, Int.cast_sub, Int.cast_natCast, map_sub,
      map_natCast, add_sub_assoc]
  have hw_mul_e :
      w * normalizedYoungIdempotent k μ =
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (d + (c.2 : k) - (c.1 : k))) •
          normalizedYoungIdempotent k μ := by
    have habs := spechtCentralIdempotent_mul_normalizedYoungIdempotent k μ μ
    simp only [ite_true] at habs
    calc
      w * normalizedYoungIdempotent k μ
          = (w * TauCeti.spechtCentralIdempotent k μ) * normalizedYoungIdempotent k μ := by
            rw [mul_assoc, habs]
      _ = (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (d + (c.2 : k) - (c.1 : k))) •
            normalizedYoungIdempotent k μ := by rw [hw_mul_z, smul_mul_assoc, habs]
  have hcoeff1 := congrArg (fun a ↦ a.coeff 1) hw_mul_e
  have hlhs : (w * normalizedYoungIdempotent k μ).coeff 1 =
      ∑ σ : Equiv.Perm (Fin n),
        (normalizedYoungIdempotent k μ).coeff σ * d ^ (TauCeti.orbitCount σ) := by
    simp only [w, Finset.sum_mul, coeff_sum_apply, smul_mul_assoc]
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    have hmul1 : (MonoidAlgebra.single σ⁻¹ (1 : k) * normalizedYoungIdempotent k μ).coeff 1 =
        (normalizedYoungIdempotent k μ).coeff σ := by
      have ha : normalizedYoungIdempotent k μ =
          ∑ ρ : Equiv.Perm (Fin n),
            MonoidAlgebra.single ρ ((normalizedYoungIdempotent k μ).coeff ρ) := by
        ext ρ; simp [MonoidAlgebra.coeff_sum]
      conv_lhs => rw [ha]
      rw [Finset.mul_sum, coeff_sum_apply, Finset.sum_eq_single σ]
      · simp [MonoidAlgebra.single_mul_single]
      · intro ρ _ hne
        rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
          Finsupp.single_apply, ite_eq_right_iff]
        intro h1
        exact (hne (by calc ρ = σ * (σ⁻¹ * ρ) := by group
          _ = σ := by rw [h1, mul_one])).elim
      · intro h; exact (h (Finset.mem_univ σ)).elim
    rw [Equiv.inv_apply, Equiv.Perm.orbitCount_inv, hmul1, mul_comm]
  have hrhs : ((∏ c ∈ (YoungDiagram.ofPartition μ).cells, (d + (c.2 : k) - (c.1 : k))) •
        normalizedYoungIdempotent k μ).coeff 1 =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
        ((d + (c.2 : k) - (c.1 : k)) / ((YoungDiagram.ofPartition μ).hookLength c : k)) := by
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, normalizedYoungIdempotent_coeff_one]
    have hcast := (youngSymmetrizer_quasiIdempotent_scalar
      (TauCeti.StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
      ℚ μ).1.2.1
    rw [YoungDiagram.card_ofPartition μ] at hcast
    have hprod : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ) / (n.factorial : ℚ)) =
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells,
          ((YoungDiagram.ofPartition μ).hookLength c : ℚ))⁻¹ := by
      rw [TauCeti.finrank_spechtModule μ, ← hcast, inv_div]
    rw [hprod, map_inv₀, map_prod, Finset.prod_div_distrib, div_eq_mul_inv]; simp only [map_natCast]
  rw [← hlhs, hcoeff1, hrhs]

section CategoricalDimensionFormulas

variable {C : Type v} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [SymmetricCategory C] [RigidCategory C]

/-- **Universal Hook–Content categorical dimension formula for Schur functors**
(Deligne 1990 §7; Deligne 2002 §1.7): in any abelian `k`-linear rigid symmetric monoidal category
over a characteristic-zero field `k` with `End (𝟙_ C) ≅ k`,
`scalarDim hbij (schurObj k X μ) = ∏ c ∈ D(μ), (scalarDim hbij X + c.2 - c.1) / h(c)`. -/
theorem scalarDim_schurObj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) {n : ℕ} (μ : n.Partition) :
    scalarDim hbij (schurObj k X μ) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
        ((scalarDim hbij X + (c.2 : k) - (c.1 : k)) /
          ((YoungDiagram.ofPartition μ).hookLength c : k)) := by
  rw [schurObj_def, scalarDim_image_idempotent hbij (youngIdempotentHom_idem k X μ),
    youngIdempotentHom_def, scalarTrace_tensorPowAlgHom,
    sum_coeff_normalizedYoungIdempotent_mul_pow_orbitCount]

/-- Categorical dimension of the `μ`-isotypic component `schurIsotypicObj k X μ` equals
`finrank ℚ (spechtModule μ) * scalarDim hbij (schurObj k X μ)`. -/
theorem scalarDim_schurIsotypicObj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) {n : ℕ} (μ : n.Partition) :
    scalarDim hbij (schurIsotypicObj k X μ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : k) *
        scalarDim hbij (schurObj k X μ) := by
  rw [schurIsotypicObj, scalarDim_image_idempotent hbij (spechtCentralIdempotentHom_idem k X μ),
    spechtCentralIdempotentHom_def, spechtCentralIdempotent_eq_conj_sum_youngSymmetrizer k μ,
    map_smul, map_sum]
  change scalarTrace hbij (_ • (∑ σ : Equiv.Perm (Fin n), tensorPowAlgHom k X n
    (MonoidAlgebra.single σ 1 * μ.youngSymmetrizer k * MonoidAlgebra.single σ⁻¹ 1)).asHom) = _
  rw [scalarTrace_smul, end_sum_asHom, scalarTrace_sum]
  have hconj : ∀ σ : Equiv.Perm (Fin n),
      scalarTrace hbij (tensorPowAlgHom k X n
        (MonoidAlgebra.single σ 1 * μ.youngSymmetrizer k * MonoidAlgebra.single σ⁻¹ 1)).asHom =
      scalarTrace hbij (tensorPowAlgHom k X n (μ.youngSymmetrizer k)).asHom := fun σ ↦ by
    rw [map_mul, map_mul, End.mul_asHom, End.mul_asHom, tensorPowAlgHom_single,
      tensorPowAlgHom_single, one_smul, one_smul, ← Category.assoc, scalarTrace_comp,
      ← Category.assoc, TauCeti.tensorPowPerm_comp_inv, Category.id_comp]
  simp_rw [hconj, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [schurObj_def, scalarDim_image_idempotent hbij (youngIdempotentHom_idem k X μ),
    youngIdempotentHom_def, normalizedYoungIdempotent_def, map_smul]
  change _ = _ * scalarTrace hbij (_ • (tensorPowAlgHom k X n (μ.youngSymmetrizer k)).asHom)
  rw [scalarTrace_smul]; simp only [map_pow, map_div₀, map_natCast]
  have hne : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne]

/-- **Categorical dimension formula for exterior powers** (Deligne 1990 §7; Deligne 2002 §1.7):
`scalarDim hbij (exteriorPowerObj k X n)` equals
`(n! : k)⁻¹ * ∏ i ∈ Finset.range n, (scalarDim hbij X - i)`. -/
theorem scalarDim_exteriorPowerObj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    ∀ n : ℕ, scalarDim hbij (CategoryTheory.exteriorPowerObj k X n) =
        (n.factorial : k)⁻¹ * ∏ i ∈ Finset.range n, (scalarDim hbij X - (i : k))
  | 0 => by rw [scalarDim_eq_of_iso hbij (CategoryTheory.exteriorPowerObjZeroIso k X)]; simp
  | n + 1 => by
    rw [CategoryTheory.exteriorPowerObj_def,
      scalarDim_image_idempotent hbij (CategoryTheory.antisymmetrizerLinear_idem k X (n + 1)),
      ← scalarTrace_leftPartialTrace hbij X (TauCeti.tensorPow X n),
      leftPartialTrace_antisymmetrizerLinear hbij, scalarTrace_smul,
      ← scalarDim_image_idempotent hbij (CategoryTheory.antisymmetrizerLinear_idem k X n),
      ← CategoryTheory.exteriorPowerObj_def, scalarDim_exteriorPowerObj hbij X n,
      Finset.prod_range_succ]
    have hfac : ((n + 1).factorial : k) = ((n + 1 : ℕ) : k) * (n.factorial : k) := by
      exact_mod_cast Nat.factorial_succ n
    rw [hfac, mul_inv, div_eq_mul_inv]; ring

/-- **Categorical dimension formula for symmetric powers** (Deligne 1990 §7; Deligne 2002 §1.7):
`scalarDim hbij (symmetricPowerObj k X n)` equals
`(n! : k)⁻¹ * ∏ i ∈ Finset.range n, (scalarDim hbij X + i)`. -/
theorem scalarDim_symmetricPowerObj
    (hbij : Function.Bijective (algebraMap k (End (𝟙_ C)))) (X : C) :
    ∀ n : ℕ, scalarDim hbij (symmetricPowerObj k X n) =
        (n.factorial : k)⁻¹ * ∏ i ∈ Finset.range n, (scalarDim hbij X + (i : k))
  | 0 => by rw [scalarDim_eq_of_iso hbij (symmetricPowerObjZeroIso k X)]; simp
  | n + 1 => by
    rw [symmetricPowerObj_def,
      scalarDim_image_idempotent hbij (symmetrizerLinear_idem k X (n + 1)),
      ← scalarTrace_leftPartialTrace hbij X (TauCeti.tensorPow X n),
      leftPartialTrace_symmetrizerLinear k hbij, scalarTrace_smul,
      ← scalarDim_image_idempotent hbij (symmetrizerLinear_idem k X n),
      ← symmetricPowerObj_def, scalarDim_symmetricPowerObj hbij X n, Finset.prod_range_succ]
    have hfac : ((n + 1).factorial : k) = ((n + 1 : ℕ) : k) * (n.factorial : k) := by
      exact_mod_cast Nat.factorial_succ n
    rw [hfac, mul_inv, div_eq_mul_inv]; ring

end CategoricalDimensionFormulas

end HookContentAndDimension

end PaperLib.CategoryTheory.Monoidal.PreTannakian
