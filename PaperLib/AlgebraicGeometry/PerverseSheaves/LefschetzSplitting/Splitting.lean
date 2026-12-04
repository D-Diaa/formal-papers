/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.LefschetzSplitting.Basic

/-!
# Deligne's Categorical Hard Lefschetz Splitting Theorem

This module proves Deligne's homological / perverse Hard Lefschetz Splitting Theorem
(Deligne 1968, *Publ. Math. IHÉS* 35, Thm. 1.5) in an arbitrary triangulated category equipped
with a `t`-structure `t` and finite biproducts:
* `TStructure.isFormallySplit_of_hardLefschetz`: if `E : C ⥤ C` is an additive `t`-exact
  autoequivalence commuting with shifts, `K ∈ C^{[-r, r]}`, and `L : K ⟶ (E.obj K)⟦2⟧`
  satisfies `t.SatisfiesHardLefschetz E K L`, then `t.IsFormallySplit K`.
* `TStructure.isFormallySplit_of_hardLefschetz_id`: the untwisted specialization `E = 𝟭 C`.
* `TStructure.isFormallySplit_of_hardLefschetz_bounded`: the bounded specialization for
  arbitrary integer amplitude bounds `a, b : ℤ`.

## Main declarations

* `CategoryTheory.Triangulated.TStructure.isFormallySplit_of_hardLefschetz`
* `CategoryTheory.Triangulated.TStructure.isFormallySplit_of_hardLefschetz_id`
* `CategoryTheory.Triangulated.TStructure.isFormallySplit_of_hardLefschetz_bounded`
-/

public section
universe u v

namespace CategoryTheory.Triangulated.TStructure
open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive

section AlgebraicHelpers
variable {C : Type u} [Category.{v} C]

private abbrev twF [HasShift C ℤ] (E : C ⥤ C) : C ⥤ C := E ⋙ shiftFunctor C (2 : ℤ)

private def iterHom {G : C ⥤ C} {K : C} (L : K ⟶ G.obj K) : ∀ m : ℕ, K ⟶ (functorPow G m).obj K
  | 0 => 𝟙 K | m + 1 => iterHom L m ≫ (functorPow G m).map L

private noncomputable def powLefIso [HasShift C ℤ] (E : C ⥤ C) [E.CommShift ℤ] :
    ∀ i : ℕ, functorPow (twF E) i ≅ functorPow E i ⋙ shiftFunctor C (2 * (i : ℤ))
  | 0 => (shiftFunctorZero' C (2 * ((0 : ℕ) : ℤ)) (by lia)).symm ≪≫ (Functor.leftUnitor _).symm
  | i + 1 => Functor.isoWhiskerLeft (twF E) (powLefIso E i) ≪≫
      Functor.associator E (shiftFunctor C 2) _ ≪≫ Functor.isoWhiskerLeft E
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ((functorPow E i).commShiftIso 2) _ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (functorPow E i)
            (shiftFunctorAdd' C 2 (2 * (i : ℤ)) (2 * ((i + 1 : ℕ) : ℤ)) (by lia)).symm) ≪≫
      (Functor.associator E (functorPow E i) _).symm

private lemma iterHom_powLefIso [HasShift C ℤ] (E : C ⥤ C) [E.CommShift ℤ] {K : C}
    (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) :
    ∀ i : ℕ, iterHom (G := twF E) L i ≫ (powLefIso E i).hom.app K = iteratedLefschetz E L i
  | 0 => by simp [iterHom, powLefIso, iteratedLefschetz_zero]
  | i + 1 => by
    have hnat := (powLefIso E i).hom.naturality L
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    have hstep : (powLefIso E (i + 1)).hom.app K = (powLefIso E i).hom.app ((E.obj K)⟦(2 : ℤ)⟧) ≫
        (((functorPow E i).commShiftIso 2).hom.app (E.obj K))⟦2 * (i : ℤ)⟧' ≫
        (shiftFunctorAdd' C 2 (2 * (i : ℤ)) (2 * ((i + 1 : ℕ) : ℤ)) (by lia)).inv.app
          ((functorPow E (i + 1)).obj K) := by simp [powLefIso]
    change (iterHom (G := twF E) L i ≫ (functorPow (twF E) i).map L) ≫ _ = _
    rw [iteratedLefschetz_succ, hstep, assoc, reassoc_of% hnat, ← assoc (iterHom (G := twF E) L i),
      iterHom_powLefIso E L i]

private def endPow {S : C} (N : S ⟶ S) : ℕ → (S ⟶ S)
  | 0 => 𝟙 S | m + 1 => N ≫ endPow N m

private lemma endPow_comm {S : C} (N : S ⟶ S) : ∀ m : ℕ, endPow N m ≫ N = N ≫ endPow N m
  | 0 => by simp [endPow] | m + 1 => by simp only [endPow, assoc, endPow_comm N m]

private noncomputable def unipInv [Preadditive C] {S : C} (N : S ⟶ S) : ℕ → (S ⟶ S)
  | 0 => 𝟙 S | d + 1 => unipInv N d + ((-1 : ℤ) ^ (d + 1)) • endPow N (d + 1)

private lemma unipInv_comm [Preadditive C] {S : C} (N : S ⟶ S) :
    ∀ d : ℕ, unipInv N d ≫ N = N ≫ unipInv N d
  | 0 => by simp [unipInv]
  | d + 1 => by simp only [unipInv, add_comp, comp_add, zsmul_comp, comp_zsmul, unipInv_comm N d,
      endPow_comm N (d + 1)]

private lemma id_add_unipInv [Preadditive C] {S : C} (N : S ⟶ S) :
    ∀ d : ℕ, (𝟙 S + N) ≫ unipInv N d = 𝟙 S + ((-1 : ℤ) ^ d) • endPow N (d + 1)
  | 0 => by simp [unipInv, endPow]
  | d + 1 => by
    rw [unipInv, comp_add, id_add_unipInv N d, add_comp, id_comp, comp_zsmul]
    change 𝟙 S + ((-1 : ℤ) ^ d) • endPow N (d + 1) +
      (((-1 : ℤ) ^ (d + 1)) • endPow N (d + 1) + ((-1 : ℤ) ^ (d + 1)) • endPow N (d + 2)) = _
    rw [← add_assoc, add_assoc (𝟙 S), ← add_zsmul, pow_succ, mul_neg_one, add_neg_cancel,
      zero_zsmul, add_zero]

private lemma map_unipInv_zero {D : Type*} [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {S : C} (N : S ⟶ S) (hN : F.map N = 0) : ∀ d : ℕ, F.map (unipInv N d) = 𝟙 (F.obj S)
  | 0 => F.map_id S
  | d + 1 => by rw [unipInv, F.map_add, map_unipInv_zero F N hN d, F.map_zsmul, endPow, F.map_comp,
      hN, zero_comp, smul_zero, add_zero]

private lemma endPow_lower_zero [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C] {R : ℕ}
    {A : Fin (R + 1) → C} (N : (⨁ A) ⟶ ⨁ A)
    (hlow : ∀ j k : Fin (R + 1), j.1 ≤ k.1 → biproduct.ι A j ≫ N ≫ biproduct.π A k = 0) :
    ∀ (m : ℕ) (j k : Fin (R + 1)),
      j.1 < k.1 + m → biproduct.ι A j ≫ endPow N m ≫ biproduct.π A k = 0
  | 0, j, k, hjk => by rw [endPow, id_comp, biproduct.ι_π_ne A (fun e ↦ by subst e; lia)]
  | m + 1, j, k, hjk => by
    classical
    have htot : N ≫ endPow N m =
        ∑ l : Fin (R + 1), (N ≫ biproduct.π A l) ≫ (biproduct.ι A l ≫ endPow N m) := by
      conv_lhs => rw [← id_comp (endPow N m), ← biproduct.total (f := A)]
      simp only [sum_comp, comp_sum, assoc]
    change biproduct.ι A j ≫ (N ≫ endPow N m) ≫ biproduct.π A k = 0
    rw [htot, sum_comp, comp_sum]; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp only [assoc]
    by_cases hjl : j.1 ≤ l.1
    · rw [← assoc (biproduct.ι A j), ← assoc (biproduct.ι A j ≫ N), assoc (biproduct.ι A j),
        hlow j l hjl, zero_comp]
    · rw [endPow_lower_zero N hlow m l k (by lia), comp_zero, comp_zero, comp_zero]

private noncomputable def unipLowerIso [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C]
    {R : ℕ} {A : Fin (R + 1) → C} (M : (⨁ A) ⟶ ⨁ A)
    (hdiag : ∀ j : Fin (R + 1), biproduct.ι A j ≫ M ≫ biproduct.π A j = 𝟙 (A j))
    (hlow : ∀ j k : Fin (R + 1), j.1 < k.1 → biproduct.ι A j ≫ M ≫ biproduct.π A k = 0) :
    (⨁ A) ≅ ⨁ A := by
  let N : (⨁ A) ⟶ ⨁ A := M - 𝟙 (⨁ A); have hM : 𝟙 (⨁ A) + N = M := add_sub_cancel _ M
  have hNlow : ∀ j k : Fin (R + 1), j.1 ≤ k.1 → biproduct.ι A j ≫ N ≫ biproduct.π A k = 0 := by
    intro j k hjk; dsimp only [N]; rw [sub_comp, comp_sub, id_comp]
    rcases eq_or_lt_of_le hjk with heq | hlt
    · cases Fin.ext heq; rw [hdiag j, biproduct.ι_π_self, sub_self]
    · rw [hlow j k hlt, biproduct.ι_π_ne A (Fin.ne_of_lt hlt), sub_zero]
  have hpow0 : endPow N (R + 1) = 0 := biproduct.hom_ext' _ _ fun j ↦ biproduct.hom_ext _ _
    fun k ↦ by rw [assoc, comp_zero, zero_comp]; exact endPow_lower_zero N hNlow _ j k (by lia)
  have hl : (𝟙 (⨁ A) + N) ≫ unipInv N R = 𝟙 (⨁ A) := by
    rw [id_add_unipInv N R, hpow0, smul_zero, add_zero]
  exact { hom := M, inv := unipInv N R, hom_inv_id := by rwa [← hM]
          inv_hom_id := by rw [← hM, comp_add, comp_id, unipInv_comm, ← hl, add_comp, id_comp] }
end AlgebraicHelpers

section RetractHelpers
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma exists_splitRetr {S K : C} (Φ : S ⟶ K) (Ψ : K ⟶ S) (hretr : Φ ≫ Ψ = 𝟙 S) :
    ∃ (K' : C) (ι' : K' ⟶ K) (p' : K ⟶ K'),
      ι' ≫ p' = 𝟙 K' ∧ ι' ≫ Ψ = 0 ∧ Φ ≫ p' = 0 ∧ p' ≫ ι' + Ψ ≫ Φ = 𝟙 K := by
  obtain ⟨K', ι', δ, hT⟩ := distinguished_cocone_triangle₁ Ψ
  have hΨδ : Ψ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ (Triangle.mk ι' Ψ δ) hT
  have hδ : δ = 0 := by rw [← id_comp δ, ← hretr, assoc, hΨδ, comp_zero]
  obtain ⟨p', hp'⟩ := (Triangle.mk ι' Ψ δ).coyoneda_exact₂ hT (𝟙 K - Ψ ≫ Φ)
    (by dsimp; rw [sub_comp, id_comp, assoc, hretr, comp_id, sub_self])
  have htot : p' ≫ ι' + Ψ ≫ Φ = 𝟙 K := by dsimp at hp'; rw [← hp', sub_add_cancel]
  let bd := binaryBiproductData (Triangle.mk ι' Ψ δ) hT hδ Φ hretr p' htot
  exact ⟨K', ι', p', bd.bicone.inl_fst, bd.bicone.inl_snd, bd.bicone.inr_fst, htot⟩

private lemma isLE_of_retract (t : TStructure C) {K' K : C} (i : K' ⟶ K) (r : K ⟶ K')
    (hir : i ≫ r = 𝟙 K') (b : ℤ) [t.IsLE K b] : t.IsLE K' b := by
  rw [t.isLE_iff_orthogonal b (b + 1) rfl]; intro Y f _
  rw [← id_comp f, ← hir, assoc, t.zero (r ≫ f) b (b + 1) (by lia), comp_zero]

private lemma isGE_of_retract (t : TStructure C) {K' K : C} (i : K' ⟶ K) (r : K ⟶ K')
    (hir : i ≫ r = 𝟙 K') (a : ℤ) [t.IsGE K a] : t.IsGE K' a := by
  rw [t.isGE_iff_orthogonal (a - 1) a (by lia)]; intro Y f _
  rw [← comp_id f, ← hir, ← assoc, t.zero (f ≫ i) (a - 1) a (by lia), zero_comp]

private lemma mem_heart_shift_iff (t : TStructure C) (X : C) (d : ℤ) :
    t.heart (X⟦d⟧) ↔ t.IsGE X d ∧ t.IsLE X d := by
  rw [t.mem_heart_iff]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨t.isGE_of_shift X d d 0 (add_zero d), t.isLE_of_shift X d d 0 (add_zero d)⟩,
    fun ⟨_, _⟩ ↦ ⟨t.isLE_shift X d d 0 (add_zero d), t.isGE_shift X d d 0 (add_zero d)⟩⟩
end RetractHelpers

section TwistExact
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : TStructure C) (E : C ⥤ C) [E.CommShift ℤ]

private lemma isLE_map_exact (hLE : ∀ X, t.IsLE X 0 → t.IsLE (E.obj X) 0) (n : ℤ) (X : C)
    [t.IsLE X n] : t.IsLE (E.obj X) n :=
  have := t.isLE_shift X n n 0 (add_zero n)
  have : t.IsLE ((shiftFunctor C n ⋙ E).obj X) 0 := hLE (X⟦n⟧) inferInstance
  have : t.IsLE ((E.obj X)⟦n⟧) 0 := t.isLE_of_iso ((E.commShiftIso n).app X) 0
  t.isLE_of_shift (E.obj X) n n 0 (add_zero n)

private lemma isGE_map_exact (hGE : ∀ X, t.IsGE X 0 → t.IsGE (E.obj X) 0) (n : ℤ) (X : C)
    [t.IsGE X n] : t.IsGE (E.obj X) n :=
  have := t.isGE_shift X n n 0 (add_zero n)
  have : t.IsGE ((shiftFunctor C n ⋙ E).obj X) 0 := hGE (X⟦n⟧) inferInstance
  have : t.IsGE ((E.obj X)⟦n⟧) 0 := t.isGE_of_iso ((E.commShiftIso n).app X) 0
  t.isGE_of_shift (E.obj X) n n 0 (add_zero n)

variable [E.IsEquivalence]

private lemma isLE_inv_exact (hGE : ∀ X, t.IsGE X 0 → t.IsGE (E.obj X) 0) (n : ℤ) (X : C)
    [t.IsLE X n] : t.IsLE (E.asEquivalence.inverse.obj X) n := by
  rw [t.isLE_iff_orthogonal n (n + 1) rfl]; intro Y f _
  have : t.IsLE ((𝟭 C).obj X) n := inferInstanceAs (t.IsLE X n)
  have : t.IsLE (E.obj (E.asEquivalence.inverse.obj X)) n :=
    t.isLE_of_iso (E.asEquivalence.counitIso.app X).symm n
  have := isGE_map_exact t E hGE (n + 1) Y
  have := E.asEquivalence.functor.preservesZeroMorphisms_of_isLeftAdjoint
  exact E.map_injective ((t.zero (E.map f) n (n + 1) (by lia)).trans (by simp))

private lemma isGE_inv_exact (hLE : ∀ X, t.IsLE X 0 → t.IsLE (E.obj X) 0) (n : ℤ) (X : C)
    [t.IsGE X n] : t.IsGE (E.asEquivalence.inverse.obj X) n := by
  rw [t.isGE_iff_orthogonal (n - 1) n (by lia)]; intro Y f _
  have : t.IsGE ((𝟭 C).obj X) n := inferInstanceAs (t.IsGE X n)
  have : t.IsGE (E.obj (E.asEquivalence.inverse.obj X)) n :=
    t.isGE_of_iso (E.asEquivalence.counitIso.app X).symm n
  have := isLE_map_exact t E hLE (n - 1) Y
  have := E.asEquivalence.functor.preservesZeroMorphisms_of_isLeftAdjoint
  exact E.map_injective ((t.zero (E.map f) (n - 1) n (by lia)).trans (by simp))

variable (hLE : ∀ X, t.IsLE X 0 → t.IsLE (E.obj X) 0) (hGE : ∀ X, t.IsGE X 0 → t.IsGE (E.obj X) 0)

private noncomputable def heartEquivOfExact : t.heart.FullSubcategory ≌ t.heart.FullSubcategory :=
  Equivalence.mk
    (t.heart.lift (t.heart.ι ⋙ E) fun A ↦ by
      obtain ⟨_, _⟩ := (t.mem_heart_iff A.obj).1 A.2
      exact (t.mem_heart_iff _).2 ⟨hLE A.obj inferInstance, hGE A.obj inferInstance⟩)
    (t.heart.lift (t.heart.ι ⋙ E.asEquivalence.inverse) fun A ↦ by
      obtain ⟨_, _⟩ := (t.mem_heart_iff A.obj).1 A.2
      exact (t.mem_heart_iff _).2 ⟨isLE_inv_exact t E hGE 0 A.obj, isGE_inv_exact t E hLE 0 A.obj⟩)
    (NatIso.ofComponents (fun A ↦ t.heart.isoMk (E.asEquivalence.unitIso.app A.obj))
      fun f ↦ ObjectProperty.hom_ext _ (E.asEquivalence.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents (fun A ↦ t.heart.isoMk (E.asEquivalence.counitIso.app A.obj))
      fun f ↦ ObjectProperty.hom_ext _ (E.asEquivalence.counitIso.hom.naturality f.hom))

private lemma add_heartEquiv [E.Additive] : (heartEquivOfExact t E hLE hGE).functor.Additive :=
  ⟨fun {_ _ f g} ↦ ObjectProperty.hom_ext _ (E.map_add (f := f.hom) (g := g.hom))⟩

private noncomputable def truncLEZeroNatIso : t.truncLE 0 ⋙ E ≅ E ⋙ t.truncLE 0 :=
  let adj' : E.asEquivalence.inverse ⊣ E := E.asEquivalence.symm.toAdjunction
  have h1 : ∀ X, t.IsLE (E.obj ((t.truncLE 0).obj X)) 0 := fun X ↦ hLE _ inferInstance
  have h2 : ∀ X, t.IsLE (E.asEquivalence.inverse.obj ((t.truncLE 0).obj (E.obj X))) 0 :=
    fun X ↦ isLE_inv_exact t E hGE 0 _
  let u X := have := h1 X; t.liftTruncLE (E.map ((t.truncLEι 0).app X)) 0
  let w X := have := h2 X
    (adj'.homEquiv _ _) (t.liftTruncLE ((adj'.homEquiv _ _).symm ((t.truncLEι 0).app (E.obj X))) 0)
  have hu : ∀ X, u X ≫ (t.truncLEι 0).app (E.obj X) = E.map ((t.truncLEι 0).app X) :=
    fun X ↦ have := h1 X; t.liftTruncLE_ι _ 0
  have hw : ∀ X, w X ≫ E.map ((t.truncLEι 0).app X) = (t.truncLEι 0).app (E.obj X) := fun X ↦ by
    have := h2 X; dsimp only [w]; rw [← Adjunction.homEquiv_naturality_right, t.liftTruncLE_ι]
    dsimp only [Functor.id_obj]; exact Equiv.apply_symm_apply _ _
  NatIso.ofComponents (fun X ↦
    { hom := u X, inv := w X
      hom_inv_id := by
        have := h1 X; have := isLE_inv_exact t E hGE 0 (E.obj ((t.truncLE 0).obj X))
        dsimp only [Functor.comp_obj]; apply (adj'.homEquiv _ _).symm.injective
        apply t.to_truncLE_obj_ext; apply (adj'.homEquiv _ _).injective
        rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, assoc, hw X, hu X, id_comp]
      inv_hom_id := by
        have : t.IsLE ((E ⋙ t.truncLE 0).obj X) 0 :=
          inferInstanceAs (t.IsLE ((t.truncLE 0).obj (E.obj X)) 0)
        apply t.to_truncLE_obj_ext; dsimp only [Functor.comp_obj]
        rw [assoc, hu X, hw X, id_comp] }) fun {X Y} f ↦ by
      have := h1 X; dsimp only [Functor.comp_obj, Functor.comp_map]; apply t.to_truncLE_obj_ext
      rw [assoc, hu Y, ← E.map_comp, (t.truncLEι 0).naturality f, E.map_comp, assoc,
        (t.truncLEι 0).naturality (E.map f), ← assoc, hu X]; rfl

private noncomputable def truncGEZeroNatIso : E ⋙ t.truncGE 0 ≅ t.truncGE 0 ⋙ E :=
  let adj : E ⊣ E.asEquivalence.inverse := E.asEquivalence.toAdjunction
  have h1 : ∀ X, t.IsGE (E.obj ((t.truncGE 0).obj X)) 0 := fun X ↦ hGE _ inferInstance
  have h2 : ∀ X, t.IsGE (E.asEquivalence.inverse.obj ((t.truncGE 0).obj (E.obj X))) 0 :=
    fun X ↦ isGE_inv_exact t E hLE 0 _
  let v X := have := h1 X; t.descTruncGE (E.map ((t.truncGEπ 0).app X)) 0
  let w X := have := h2 X
    (adj.homEquiv _ _).symm (t.descTruncGE ((adj.homEquiv _ _) ((t.truncGEπ 0).app (E.obj X))) 0)
  have hv : ∀ X, (t.truncGEπ 0).app (E.obj X) ≫ v X = E.map ((t.truncGEπ 0).app X) :=
    fun X ↦ have := h1 X; t.π_descTruncGE _ 0
  have hw : ∀ X, E.map ((t.truncGEπ 0).app X) ≫ w X = (t.truncGEπ 0).app (E.obj X) := fun X ↦ by
    have := h2 X; dsimp only [w]; rw [← Adjunction.homEquiv_naturality_left_symm, t.π_descTruncGE]
    dsimp only [Functor.id_obj]; exact Equiv.symm_apply_apply _ _
  NatIso.ofComponents (fun X ↦
    { hom := v X, inv := w X
      hom_inv_id := by
        have : t.IsGE ((E ⋙ t.truncGE 0).obj X) 0 :=
          inferInstanceAs (t.IsGE ((t.truncGE 0).obj (E.obj X)) 0)
        apply t.from_truncGE_obj_ext; dsimp only [Functor.comp_obj]
        rw [← assoc, hv X, hw X, comp_id]
      inv_hom_id := by
        have := h1 X; have := isGE_inv_exact t E hLE 0 (E.obj ((t.truncGE 0).obj X))
        dsimp only [Functor.comp_obj]; apply (adj.homEquiv _ _).injective
        apply t.from_truncGE_obj_ext; apply (adj.homEquiv _ _).symm.injective
        rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← assoc, hw X, hv X, comp_id] })
    fun {X Y} f ↦ by
      have := h1 Y; dsimp only [Functor.comp_obj, Functor.comp_map]; apply t.from_truncGE_obj_ext
      rw [← assoc, ← (t.truncGEπ 0).naturality (E.map f), assoc, hv Y]
      have hnat := (t.truncGEπ 0).naturality f; dsimp only [Functor.id_map] at hnat ⊢
      rw [← E.map_comp, hnat, E.map_comp, ← hv X, assoc]
end TwistExact

section TwistChain
variable {C : Type u} [Category.{v} C] [HasShift C ℤ] (E : C ⥤ C) [E.IsEquivalence]

private noncomputable abbrev twistShift : C ≌ C :=
  let G := E.asEquivalence.trans (shiftEquiv C (2 : ℤ))
  { functor := twF E, inverse := shiftFunctor C (-2 : ℤ) ⋙ E.asEquivalence.inverse
    unitIso := G.unitIso, counitIso := G.counitIso, functor_unitIso_comp := G.functor_unitIso_comp }

variable (A₀ : C)

private noncomputable abbrev auxObj : ℕ → C
  | 0 => A₀ | j + 1 => (twistShift E).inverse.obj (auxObj j)

private noncomputable def auxPowIso : ∀ j : ℕ, (functorPow (twF E) j).obj (auxObj E A₀ j) ≅ A₀
  | 0 => Iso.refl A₀
  | j + 1 => (functorPow (twF E) j).mapIso ((twistShift E).counitIso.app (auxObj E A₀ j)) ≪≫
      auxPowIso j

variable {K : C} (α : A₀ ⟶ K) (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧)

private noncomputable def auxHom : ∀ j : ℕ, auxObj E A₀ j ⟶ K
  | 0 => α
  | j + 1 => (twistShift E).inverse.map (auxHom j ≫ L) ≫ (twistShift E).unitInv.app K

private lemma auxHom_comm (j : ℕ) : auxHom E A₀ α L j ≫ L =
    (twistShift E).counitInv.app (auxObj E A₀ j) ≫ (twF E).map (auxHom E A₀ α L (j + 1)) := by
  let G := twistShift E
  change auxHom E A₀ α L j ≫ L =
    G.counitInv.app _ ≫ G.functor.map (G.inverse.map (auxHom E A₀ α L j ≫ L) ≫ G.unitInv.app K)
  rw [G.functor.map_comp, G.fun_inv_map_assoc, Iso.inv_hom_id_app_assoc, assoc]
  change _ = _ ≫ _ ≫ G.counitInv.app (G.functor.obj K) ≫ G.functor.map (G.unitInv.app K)
  rw [G.counitInv_functor_comp]; exact (congrArg (auxHom E A₀ α L j ≫ ·) (comp_id L)).symm

private lemma auxHom_powMap : ∀ j : ℕ, (functorPow (twF E) j).map (auxHom E A₀ α L j) =
    (auxPowIso E A₀ j).hom ≫ α ≫ iterHom (G := twF E) L j
  | 0 => by change α = 𝟙 A₀ ≫ α ≫ 𝟙 K; rw [id_comp, comp_id]
  | j + 1 => by
    have hflip : (twF E).map (auxHom E A₀ α L (j + 1)) =
        (twistShift E).counit.app (auxObj E A₀ j) ≫ auxHom E A₀ α L j ≫ L := by
      simpa only [← assoc, Iso.hom_inv_id_app, id_comp] using
        (congrArg ((twistShift E).counit.app (auxObj E A₀ j) ≫ ·) (auxHom_comm E A₀ α L j)).symm
    change (functorPow (twF E) j).map ((twF E).map (auxHom E A₀ α L (j + 1))) = _
    rw [hflip, Functor.map_comp, Functor.map_comp, auxHom_powMap j]
    change _ = ((functorPow (twF E) j).map ((twistShift E).counit.app (auxObj E A₀ j)) ≫
      (auxPowIso E A₀ j).hom) ≫ α ≫ iterHom (G := twF E) L j ≫ _; simp only [assoc]

private noncomputable def psiDiff {R : ℕ} (ψR : K ⟶ auxObj E A₀ R) :
    ∀ (d k : ℕ), k + d = R → (K ⟶ auxObj E A₀ k)
  | 0, k, hk => ψR ≫ eqToHom (by rw [Nat.add_zero] at hk; subst hk; rfl)
  | d + 1, k, hk => L ≫ (twF E).map (psiDiff ψR d (k + 1) (by lia)) ≫
      (twistShift E).counit.app (auxObj E A₀ k)

private lemma phi_comp_psiDiff {R : ℕ} (ψR : K ⟶ auxObj E A₀ R)
    (hR : auxHom E A₀ α L R ≫ ψR = 𝟙 _) :
    ∀ (d k : ℕ) (hk : k + d = R), auxHom E A₀ α L k ≫ psiDiff E A₀ L ψR d k hk = 𝟙 _
  | 0, k, hk => by
    rw [Nat.add_zero] at hk; subst hk; dsimp only [psiDiff]; rw [eqToHom_refl, comp_id, hR]
  | d + 1, k, hk => by
    dsimp only [psiDiff]
    rw [← assoc, auxHom_comm E A₀ α L k, assoc, ← assoc ((twF E).map _), ← (twF E).map_comp,
      phi_comp_psiDiff ψR hR d (k + 1) (by lia), (twF E).map_id, id_comp]
    exact Iso.inv_hom_id_app (twistShift E).counitIso _

private lemma psiDiff_step {R : ℕ} (ψR : K ⟶ auxObj E A₀ R) {d k : ℕ} (hk : (k + 1) + d = R) :
    L ≫ (twF E).map (psiDiff E A₀ L ψR d (k + 1) hk) =
      psiDiff E A₀ L ψR (d + 1) k (by lia) ≫ (twistShift E).counitInv.app (auxObj E A₀ k) := by
  dsimp only [psiDiff]; rw [assoc, assoc, Iso.hom_inv_id_app (twistShift E).counitIso _]
  exact (congrArg (L ≫ ·) (comp_id _)).symm

private lemma psiDiff_irrel {R : ℕ} (ψR : K ⟶ auxObj E A₀ R) {k m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (h₁ : k + m₁ = R) (h₂ : k + m₂ = R) :
    psiDiff E A₀ L ψR m₁ k h₁ = psiDiff E A₀ L ψR m₂ k h₂ := by subst hm; rfl
end TwistChain

section TwistCohomology
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) (E : C ⥤ C) [E.CommShift ℤ] [E.IsEquivalence]
  (hLE : ∀ X, t.IsLE X 0 → t.IsLE (E.obj X) 0) (hGE : ∀ X, t.IsGE X 0 → t.IsGE (E.obj X) 0)

private noncomputable abbrev ehF : t.heart.FullSubcategory ⥤ t.heart.FullSubcategory :=
  (heartEquivOfExact t E hLE hGE).functor

omit [IsTriangulated C] in include hLE hGE in
private lemma auxObj_heart (A₀ : C) (R : ℕ) (hA₀ : t.heart (A₀⟦-(R : ℤ)⟧)) :
    ∀ j : ℕ, t.heart ((auxObj E A₀ j)⟦2 * (j : ℤ) - (R : ℤ)⟧)
  | 0 => by simpa [auxObj] using hA₀
  | j + 1 => by
    obtain ⟨_, _⟩ := (t.mem_heart_shift_iff (auxObj E A₀ j) _).1 (auxObj_heart A₀ R hA₀ j)
    have := t.isGE_shift (auxObj E A₀ j) (2 * (j : ℤ) - R) (-2) (2 * ((j + 1 : ℕ) : ℤ) - R) (by lia)
    have := t.isLE_shift (auxObj E A₀ j) (2 * (j : ℤ) - R) (-2) (2 * ((j + 1 : ℕ) : ℤ) - R) (by lia)
    exact (t.mem_heart_shift_iff (E.asEquivalence.inverse.obj ((auxObj E A₀ j)⟦(-2 : ℤ)⟧)) _).2
      ⟨isGE_inv_exact t E hLE _ _, isLE_inv_exact t E hGE _ _⟩

private noncomputable def coh0NatIso :
    E ⋙ t.heartCohomology₀ ≅ t.heartCohomology₀ ⋙ ehF t E hLE hGE :=
  (t.heart.fullyFaithfulι.whiskeringRight C).preimageIso <|
    (Functor.associator E t.heartCohomology₀ t.heart.ι ≪≫
      Functor.isoWhiskerLeft E t.heartCohomology₀CompιIso) ≪≫
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (truncLEZeroNatIso t E hLE hGE).symm (t.truncGE 0) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (t.truncLE 0) (truncGEZeroNatIso t E hLE hGE) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator t.heartCohomology₀ _ t.heart.ι ≪≫
      Functor.isoWhiskerLeft t.heartCohomology₀ (t.heart.liftCompιIso (t.heart.ι ⋙ E) _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight t.heartCohomology₀CompιIso E).symm

private noncomputable def cohGNatIso (n : ℤ) :
    twF E ⋙ t.heartCohomology n ≅ t.heartCohomology (n + 2) ⋙ ehF t E hLE hGE :=
  Functor.associator E (shiftFunctor C 2) (shiftFunctor C n ⋙ t.heartCohomology₀) ≪≫
    Functor.isoWhiskerLeft E ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shiftFunctorAdd' C 2 n (n + 2) (by lia)).symm t.heartCohomology₀) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (E.commShiftIso (n + 2)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (coh0NatIso t E hLE hGE) ≪≫
    (Functor.associator _ _ _).symm

private noncomputable def cohEqIso {a b : ℤ} (hab : a = b) :
    t.heartCohomology a ≅ t.heartCohomology b := eqToIso (congrArg t.heartCohomology hab)

private noncomputable def cohGPowIso : ∀ (m : ℕ) (n : ℤ), functorPow (twF E) m ⋙ t.heartCohomology n
    ≅ t.heartCohomology (n + 2 * (m : ℤ)) ⋙ functorPow (ehF t E hLE hGE) m
  | 0, n => Functor.leftUnitor _ ≪≫ cohEqIso t (by lia) ≪≫ (Functor.rightUnitor _).symm
  | m + 1, n => Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (twF E) (cohGPowIso m n) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (cohGNatIso t E hLE hGE _) _ ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight (cohEqIso t
        (by lia : n + 2 * (m : ℤ) + 2 = n + 2 * ((m + 1 : ℕ) : ℤ))) _) _ ≪≫ Functor.associator _ _ _

private noncomputable def heartL {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) (n : ℤ) :
    (t.heartCohomology n).obj K ⟶ (ehF t E hLE hGE).obj ((t.heartCohomology (n + 2)).obj K) :=
  (t.heartCohomology n).map L ≫ (cohGNatIso t E hLE hGE n).hom.app K

private noncomputable def iterHL {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) :
    ∀ (m : ℕ) (n : ℤ), (t.heartCohomology n).obj K ⟶
      (functorPow (ehF t E hLE hGE) m).obj ((t.heartCohomology (n + 2 * (m : ℤ))).obj K)
  | 0, n => (cohEqIso t (by lia)).hom.app K
  | m + 1, n => iterHL L m n ≫ (functorPow (ehF t E hLE hGE) m).map (heartL t E hLE hGE L _) ≫
      (functorPow (ehF t E hLE hGE) (m + 1)).map ((cohEqIso t
        (by lia : n + 2 * (m : ℤ) + 2 = n + 2 * ((m + 1 : ℕ) : ℤ))).hom.app K)

private lemma coh_iterHom_eq_iterHL {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) :
    ∀ (m : ℕ) (n : ℤ), (t.heartCohomology n).map (iterHom (G := twF E) L m) ≫
      (cohGPowIso t E hLE hGE m n).hom.app K = iterHL t E hLE hGE L m n
  | 0, n => by
    change (t.heartCohomology n).map (𝟙 K) ≫
      (𝟙 ((t.heartCohomology n).obj K) ≫ (cohEqIso t (by lia)).hom.app K ≫ 𝟙 _) = _
    rw [Functor.map_id, id_comp, id_comp, comp_id]; rfl
  | m + 1, n => by
    have hnat := (cohGPowIso t E hLE hGE m n).hom.naturality L
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    have hsucc : (cohGPowIso t E hLE hGE (m + 1) n).hom.app K =
        (cohGPowIso t E hLE hGE m n).hom.app (E.obj K⟦(2 : ℤ)⟧) ≫
          (functorPow (ehF t E hLE hGE) m).map ((cohGNatIso t E hLE hGE _).hom.app K) ≫
          (functorPow (ehF t E hLE hGE) (m + 1)).map ((cohEqIso t
            (by lia : n + 2 * (m : ℤ) + 2 = n + 2 * ((m + 1 : ℕ) : ℤ))).hom.app K) := by
      simp [cohGPowIso, ehF]
    change (t.heartCohomology n).map (iterHom (G := twF E) L m ≫ (functorPow (twF E) m).map L) ≫
      _ = _; rw [Functor.map_comp, hsucc]
    change ((t.heartCohomology n).map (iterHom (G := twF E) L m) ≫
        (t.heartCohomology n).map ((functorPow (twF E) m).map L)) ≫
      (cohGPowIso t E hLE hGE m n).hom.app (E.obj K⟦(2 : ℤ)⟧) ≫ _ = _
    rw [assoc, reassoc_of% hnat, ← assoc ((t.heartCohomology n).map (iterHom (G := twF E) L m)),
      coh_iterHom_eq_iterHL L m n]
    simp only [iterHL, heartL, Functor.map_comp, functorPow_succ, Functor.comp_map, ehF, assoc]

private lemma isIso_iterLefHeart_iff {K : C} (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) (i : ℕ) :
    IsIso (t.iteratedLefschetzHeartMap E L i) ↔ IsIso (iterHL t E hLE hGE L i (-(i : ℤ))) := by
  let e1 : (t.heartCohomology (-(i : ℤ))).obj (((functorPow E i).obj K)⟦2 * (i : ℤ)⟧) ≅
      (t.heartCohomology (i : ℤ)).obj ((functorPow E i).obj K) :=
    t.heartCohomology₀.mapIso ((shiftFunctorAdd' C (2 * (i : ℤ)) (-(i : ℤ)) i (by lia)).symm.app _)
  let e2 := (t.heartCohomology (-(i : ℤ))).mapIso ((powLefIso E i).app K)
  let e3 := (cohGPowIso t E hLE hGE i (-(i : ℤ))).app K
  suffices t.iteratedLefschetzHeartMap E L i =
      iterHL t E hLE hGE L i (-(i : ℤ)) ≫ (e3.symm ≪≫ e2 ≪≫ e1).hom by
    rw [this]; exact isIso_comp_right_iff _ (e3.symm ≪≫ e2 ≪≫ e1).hom
  rw [← coh_iterHom_eq_iterHL t E hLE hGE L i (-(i : ℤ))]
  change (t.heartCohomology (-(i : ℤ))).map (iteratedLefschetz E L i) ≫ e1.hom =
    ((t.heartCohomology (-(i : ℤ))).map (iterHom (G := twF E) L i) ≫ e3.hom) ≫
      e3.inv ≫ e2.hom ≫ e1.hom
  rw [assoc, e3.hom_inv_id_assoc]
  change _ = (t.heartCohomology (-(i : ℤ))).map (iterHom (G := twF E) L i) ≫
    (t.heartCohomology (-(i : ℤ))).map ((powLefIso E i).hom.app K) ≫ e1.hom
  rw [← assoc, ← Functor.map_comp, iterHom_powLefIso E L i]

private lemma iterHL_intertwine {X Y : C} (LX : X ⟶ (E.obj X)⟦(2 : ℤ)⟧)
    (LY : Y ⟶ (E.obj Y)⟦(2 : ℤ)⟧) (f : X ⟶ Y)
    (hstep : ∀ n : ℤ, (t.heartCohomology n).map f ≫ heartL t E hLE hGE LY n =
      heartL t E hLE hGE LX n ≫ (ehF t E hLE hGE).map ((t.heartCohomology (n + 2)).map f)) :
    ∀ (m : ℕ) (n : ℤ), (t.heartCohomology n).map f ≫ iterHL t E hLE hGE LY m n =
      iterHL t E hLE hGE LX m n ≫
        (functorPow (ehF t E hLE hGE) m).map ((t.heartCohomology (n + 2 * (m : ℤ))).map f)
  | 0, n => (cohEqIso t (by lia : n = n + 2 * ((0 : ℕ) : ℤ))).hom.naturality f
  | m + 1, n => by
    let EH := ehF t E hLE hGE
    have heq := (cohEqIso t
      (by lia : n + 2 * (m : ℤ) + 2 = n + 2 * ((m + 1 : ℕ) : ℤ))).hom.naturality f
    dsimp only [iterHL, functorPow_succ, Functor.comp_map]
    rw [← assoc ((t.heartCohomology n).map f), iterHL_intertwine LX LY f hstep m n, assoc,
      ← assoc ((functorPow EH m).map _), ← (functorPow EH m).map_comp, hstep (n + 2 * (m : ℤ)),
      (functorPow EH m).map_comp, assoc, ← (functorPow EH m).map_comp, ← EH.map_comp, heq,
      EH.map_comp, (functorPow EH m).map_comp, assoc, assoc]

private lemma retract_step_HL [E.Additive] {S K K' : C}
    (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) (hHL : t.SatisfiesHardLefschetz E K L)
    (Φ : S ⟶ K) (Ψt : K ⟶ S) (ι' : K' ⟶ K) (p' : K ⟶ K') (hιp : ι' ≫ p' = 𝟙 K')
    (htot : p' ≫ ι' + Ψt ≫ Φ = 𝟙 K)
    (hoff1 : ∀ n : ℤ, (t.heartCohomology n).map Φ ≫ heartL t E hLE hGE L n ≫
      (ehF t E hLE hGE).map ((t.heartCohomology (n + 2)).map p') = 0)
    (hoff2 : ∀ n : ℤ, (t.heartCohomology n).map ι' ≫ heartL t E hLE hGE L n ≫
      (ehF t E hLE hGE).map ((t.heartCohomology (n + 2)).map Ψt) = 0) :
    t.SatisfiesHardLefschetz E K' (ι' ≫ L ≫ (twF E).map p') := by
  let H := t.heartCohomology; let EH := ehF t E hLE hGE
  have : EH.Additive := add_heartEquiv t E hLE hGE
  let L' : K' ⟶ (E.obj K')⟦(2 : ℤ)⟧ := ι' ≫ L ≫ (twF E).map p'
  have hL' : ∀ n : ℤ, heartL t E hLE hGE L' n =
      (H n).map ι' ≫ heartL t E hLE hGE L n ≫ EH.map ((H (n + 2)).map p') := fun n ↦ by
    have hnat := (cohGNatIso t E hLE hGE n).hom.naturality p'
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat; dsimp only [heartL, L']
    rw [Functor.map_comp, Functor.map_comp, assoc, assoc]
    change _ ≫ _ ≫ (H n).map (E.map p'⟦(2 : ℤ)⟧') ≫ _ = _; rw [hnat, ← assoc ((H n).map L)]
  have hpι : p' ≫ ι' = 𝟙 K - Ψt ≫ Φ := eq_sub_of_add_eq htot
  have hstep_inl : ∀ n : ℤ, (H n).map ι' ≫ heartL t E hLE hGE L n =
      heartL t E hLE hGE L' n ≫ EH.map ((H (n + 2)).map ι') := fun n ↦ by
    rw [hL' n, assoc, assoc, ← EH.map_comp, ← Functor.map_comp, hpι, Functor.map_sub,
      Functor.map_id, Functor.map_comp, EH.map_sub, EH.map_id, EH.map_comp, comp_sub, comp_sub,
      comp_id, ← assoc (heartL t E hLE hGE L n), ← assoc ((H n).map ι'), hoff2 n, zero_comp,
      sub_zero]
  have hstep_fst : ∀ n : ℤ, (H n).map p' ≫ heartL t E hLE hGE L' n =
      heartL t E hLE hGE L n ≫ EH.map ((H (n + 2)).map p') := fun n ↦ by
    rw [hL' n, ← assoc ((H n).map p'), ← Functor.map_comp, hpι, Functor.map_sub, Functor.map_id,
      Functor.map_comp, sub_comp, id_comp, assoc ((H n).map Ψt), hoff1 n, comp_zero, sub_zero]
  intro i; rw [isIso_iterLefHeart_iff t E hLE hGE L' i]
  have := (isIso_iterLefHeart_iff t E hLE hGE L i).1 (hHL i)
  refine ⟨⟨(functorPow EH i).map ((H (-(i : ℤ) + 2 * (i : ℤ))).map ι') ≫
      inv (iterHL t E hLE hGE L i (-(i : ℤ))) ≫ (H (-(i : ℤ))).map p',
    by rw [← assoc, ← iterHL_intertwine t E hLE hGE L' L ι' hstep_inl i (-(i : ℤ)), assoc,
        IsIso.hom_inv_id_assoc, ← Functor.map_comp, hιp, Functor.map_id],
    by rw [assoc, assoc, iterHL_intertwine t E hLE hGE L L' p' hstep_fst i (-(i : ℤ)),
        IsIso.inv_hom_id_assoc, ← (functorPow EH i).map_comp, ← Functor.map_comp, hιp,
        Functor.map_id, Functor.map_id]⟩⟩

private lemma coh_map_unip_eq [HasFiniteBiproducts C] {R : ℕ} {Af : Fin (R + 1) → C}
    (hA : ∀ j : Fin (R + 1), t.heart ((Af j)⟦2 * (j.1 : ℤ) - R⟧)) (M : (⨁ Af) ⟶ ⨁ Af)
    (hd : ∀ j : Fin (R + 1), biproduct.ι Af j ≫ M ≫ biproduct.π Af j = 𝟙 (Af j))
    (hl : ∀ j k : Fin (R + 1), j.1 < k.1 → biproduct.ι Af j ≫ M ≫ biproduct.π Af k = 0) (n : ℤ) :
    (t.heartCohomology n).map (unipLowerIso M hd hl).inv = 𝟙 _ := by
  refine map_unipInv_zero (t.heartCohomology n) _ ?_ R
  classical
  let N : (⨁ Af) ⟶ ⨁ Af := M - 𝟙 (⨁ Af)
  have htotN : N = ∑ j : Fin (R + 1), ∑ k : Fin (R + 1),
      biproduct.π Af j ≫ (biproduct.ι Af j ≫ N ≫ biproduct.π Af k) ≫ biproduct.ι Af k := by
    conv_lhs => rw [← id_comp N, ← comp_id (𝟙 _ ≫ N), ← biproduct.total (f := Af)]
    simp only [sum_comp, comp_sum, assoc]; exact Finset.sum_comm
  change (t.heartCohomology n).map N = 0; rw [htotN, Functor.map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [Functor.map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Functor.map_comp, Functor.map_comp]
  by_cases hjk : j = k
  · subst hjk; rw [show biproduct.ι Af j ≫ N ≫ biproduct.π Af j = 0 by
      dsimp only [N]; rw [sub_comp, comp_sub, id_comp, hd j, biproduct.ι_π_self, sub_self],
      Functor.map_zero, zero_comp, comp_zero]
  · by_cases hnj : n = 2 * (j.1 : ℤ) - (R : ℤ)
    · rw [(isZero_heartCohomology_of_heart_shift_ne t (n := n) (hA k)
        (fun e ↦ hjk (Fin.ext (by lia)))).eq_of_src
        ((t.heartCohomology n).map (biproduct.ι Af k)) 0, comp_zero, comp_zero]
    · rw [(isZero_heartCohomology_of_heart_shift_ne t (n := n) (hA j) hnj).eq_of_tgt
        ((t.heartCohomology n).map (biproduct.π Af j)) 0, zero_comp]

private lemma step_offdiag_vanish [E.Additive] [HasFiniteBiproducts C] {R : ℕ} {A₀ K K' : C}
    (α : A₀ ⟶ K) (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) (ψR : K ⟶ auxObj E A₀ R)
    (hch : ∀ j : ℕ, t.heart ((auxObj E A₀ j)⟦2 * (j : ℤ) - (R : ℤ)⟧)) (ι' : K' ⟶ K) (p' : K ⟶ K')
    [t.IsGE K' (-(R : ℤ))] [t.IsLE K' (R : ℤ)]
    (Ψt : K ⟶ ⨁ fun j : Fin (R + 1) ↦ auxObj E A₀ j.1) (hιΨ : ι' ≫ Ψt = 0)
    (hΦp : biproduct.desc (fun j : Fin (R + 1) ↦ auxHom E A₀ α L j.1) ≫ p' = 0)
    (hΨH : ∀ n : ℤ, (t.heartCohomology n).map Ψt = (t.heartCohomology n).map
      (biproduct.lift fun k : Fin (R + 1) ↦ psiDiff E A₀ L ψR (R - k.1) k.1 (by lia))) :
    (∀ n : ℤ, (t.heartCohomology n).map (biproduct.desc fun j : Fin (R + 1) ↦ auxHom E A₀ α L j.1)
      ≫ heartL t E hLE hGE L n ≫ (ehF t E hLE hGE).map ((t.heartCohomology (n + 2)).map p') = 0) ∧
    (∀ n : ℤ, (t.heartCohomology n).map ι' ≫ heartL t E hLE hGE L n ≫
      (ehF t E hLE hGE).map ((t.heartCohomology (n + 2)).map Ψt) = 0) := by
  let H := t.heartCohomology; let Af : Fin (R + 1) → C := fun j ↦ auxObj E A₀ j.1
  let ψf : ∀ k : Fin (R + 1), K ⟶ Af k := fun k ↦ psiDiff E A₀ L ψR (R - k.1) k.1 (by lia)
  let Φ : (⨁ Af) ⟶ K := biproduct.desc fun j ↦ auxHom E A₀ α L j.1
  let Ψ : K ⟶ ⨁ Af := biproduct.lift ψf; let EH := ehF t E hLE hGE
  have : EH.Additive := add_heartEquiv t E hLE hGE; constructor
  · intro n; classical
    have htotΦ : Φ = ∑ j : Fin (R + 1), biproduct.π Af j ≫ auxHom E A₀ α L j.1 := by
      rw [← id_comp Φ, ← biproduct.total (f := Af)]
      simp only [sum_comp, assoc, Φ, biproduct.ι_desc]
    change (H n).map Φ ≫ _ = 0; rw [htotΦ, Functor.map_sum, sum_comp]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [Functor.map_comp, assoc]
    by_cases hjR : j.1 < R
    · let j' : Fin (R + 1) := ⟨j.1 + 1, by lia⟩
      have hnat := (cohGNatIso t E hLE hGE n).hom.naturality (auxHom E A₀ α L j'.1)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      have h0 : auxHom E A₀ α L j'.1 ≫ p' = 0 := by
        simpa only [Φ, biproduct.ι_desc_assoc] using
          show biproduct.ι Af j' ≫ Φ ≫ p' = 0 by rw [hΦp, comp_zero]
      rw [heartL, ← assoc ((H n).map (auxHom E A₀ α L j.1)),
        ← assoc ((H n).map (auxHom E A₀ α L j.1)), ← Functor.map_comp, auxHom_comm E A₀ α L j.1,
        Functor.map_comp, assoc, assoc]
      change _ ≫ _ ≫ (H n).map (E.map (auxHom E A₀ α L j'.1)⟦(2 : ℤ)⟧') ≫
        (t.cohGNatIso E hLE hGE n).hom.app K ≫ _ = 0
      rw [reassoc_of% hnat, ← EH.map_comp, ← Functor.map_comp, h0, Functor.map_zero,
        Functor.map_zero, comp_zero, comp_zero, comp_zero]
    · by_cases hnR : n = (R : ℤ)
      · subst hnR; have := t.isLE_shift K' (R : ℤ) ((R : ℤ) + 2) (-2) (by lia)
        have := t.isLE_of_le (K'⟦(R : ℤ) + 2⟧) (-2) (-1) (by lia)
        exact (EH.map_isZero (t.isZero_heartCohomology₀_obj_of_isLE _)).eq_of_tgt _ 0
      · rw [(isZero_heartCohomology_of_heart_shift_ne t (n := n) (hch j.1) (by lia)).eq_of_src
          ((H n).map (auxHom E A₀ α L j.1) ≫ _) 0, comp_zero]
  · intro n; classical
    rw [hΨH (n + 2)]
    have htotΨ : Ψ = ∑ k : Fin (R + 1), ψf k ≫ biproduct.ι Af k := by
      rw [← comp_id Ψ, ← biproduct.total (f := Af)]
      simp only [comp_sum, ← assoc, Ψ, biproduct.lift_π]
    change _ ≫ _ ≫ EH.map ((H (n + 2)).map Ψ) = 0
    rw [htotΨ, Functor.map_sum, Functor.map_sum, comp_sum, comp_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Functor.map_comp, Functor.map_comp, ← assoc (heartL t E hLE hGE L n),
      ← assoc ((H n).map ι')]
    rcases k with ⟨_ | k₀, hk_lt⟩
    · by_cases hnR : n + 2 = -(R : ℤ)
      · have := t.isGE_shift K' (-(R : ℤ)) n (-(R : ℤ) - n) (by lia)
        have := t.isGE_of_ge (K'⟦n⟧) 1 (-(R : ℤ) - n) (by lia)
        exact (t.isZero_heartCohomology₀_obj_of_isGE (K'⟦n⟧)).eq_of_src _ 0
      · rw [(EH.map_isZero
          (isZero_heartCohomology_of_heart_shift_ne t (n := n + 2) (hch 0) (by lia))).eq_of_tgt
          ((H n).map ι' ≫ _) 0, zero_comp]
    · let kp : Fin (R + 1) := ⟨k₀, by lia⟩
      have hrel : L ≫ (twF E).map (ψf ⟨k₀ + 1, hk_lt⟩) =
          ψf kp ≫ (twistShift E).counitInv.app (auxObj E A₀ k₀) :=
        (psiDiff_step E A₀ L ψR (d := R - (k₀ + 1)) (k := k₀) (by lia)).trans
          (congrArg (· ≫ _) (psiDiff_irrel E A₀ L ψR (by lia) _ _))
      have hnat := (cohGNatIso t E hLE hGE n).hom.naturality (ψf ⟨k₀ + 1, hk_lt⟩)
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      have hιp : (H n).map (ι' ≫ ψf kp) = 0 := by
        simpa only [← Functor.map_comp, assoc, Ψ, biproduct.lift_π] using
          (show (H n).map ι' ≫ (H n).map Ψ ≫ (H n).map (biproduct.π Af kp) = 0 by
            rw [← hΨH n, ← assoc, ← Functor.map_comp, hιΨ, Functor.map_zero, zero_comp])
      rw [heartL, assoc ((H n).map L), ← hnat, ← assoc ((H n).map L)]
      change ((H n).map ι' ≫ ((H n).map L ≫ (H n).map ((twF E).map (ψf ⟨k₀ + 1, hk_lt⟩))) ≫ _) ≫
        _ = 0
      rw [← Functor.map_comp, hrel, ← assoc ((H n).map ι'), ← Functor.map_comp, ← assoc ι',
        Functor.map_comp, hιp, zero_comp, zero_comp, zero_comp]

include hLE hGE in
private lemma exists_step_split [E.Additive] [HasFiniteBiproducts C] (r : ℕ) {K : C}
    [t.IsGE K (-((r + 1 : ℕ) : ℤ))] [t.IsLE K ((r + 1 : ℕ) : ℤ)] (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧)
    (hHL : t.SatisfiesHardLefschetz E K L) :
    ∃ (K' : C) (L' : K' ⟶ (E.obj K')⟦(2 : ℤ)⟧) (Af : Fin (r + 2) → C),
      t.IsGE K' (-(r : ℤ)) ∧ t.IsLE K' (r : ℤ) ∧ t.SatisfiesHardLefschetz E K' L' ∧
      (∀ j : Fin (r + 2), t.heart ((Af j)⟦2 * (j.1 : ℤ) - ((r + 1 : ℕ) : ℤ)⟧)) ∧
      Nonempty (K ≅ K' ⊞ ⨁ Af) := by
  let R : ℕ := r + 1; let H := t.heartCohomology; let EH := ehF t E hLE hGE
  let A₀ := (t.truncLE (-(R : ℤ))).obj K; let α := (t.truncLEι (-(R : ℤ))).app K
  let Bt := (t.truncGE (R : ℤ)).obj K; let β := (t.truncGEπ (R : ℤ)).app K
  have hA₀ : t.heart (A₀⟦-(R : ℤ)⟧) := (t.mem_heart_shift_iff A₀ _).2 ⟨inferInstance, inferInstance⟩
  have hBt : t.heart (Bt⟦(R : ℤ)⟧) := (t.mem_heart_shift_iff Bt _).2 ⟨inferInstance, inferInstance⟩
  have := isIso_heartCohomology_truncLEι t (-(R : ℤ)) K
  have := isIso_heartCohomology_truncGEπ t (R : ℤ) K
  have hch := auxObj_heart t E hLE hGE A₀ R hA₀
  have : IsIso ((H (R : ℤ)).map (auxHom E A₀ α L R)) := by
    have := (isIso_iterLefHeart_iff t E hLE hGE L R).1 (hHL R)
    have : IsIso ((H (-(R : ℤ))).map (iterHom (G := twF E) L R)) := by
      rw [← isIso_comp_right_iff _ ((cohGPowIso t E hLE hGE R (-(R : ℤ))).hom.app K),
        coh_iterHom_eq_iterHL]; infer_instance
    have hpow : IsIso ((functorPow (twF E) R ⋙ H (-(R : ℤ))).map (auxHom E A₀ α L R)) := by
      dsimp only [Functor.comp_map]; rw [auxHom_powMap, Functor.map_comp, Functor.map_comp]
      exact IsIso.comp_isIso
    have hER := (NatIso.isIso_map_iff (cohGPowIso t E hLE hGE R (-(R : ℤ))) _).1 hpow
    have : (functorPow EH R).IsEquivalence := instIsEquivalenceFunctorPow EH R
    exact (NatIso.isIso_map_iff (cohEqIso t (by lia : -(R : ℤ) + 2 * (R : ℤ) = R)) _).1
      (@isIso_of_reflects_iso _ _ _ _ _ _ _ (functorPow EH R) hER _)
  let Γ : auxObj E A₀ R ⟶ Bt := auxHom E A₀ α L R ≫ β
  have : IsIso Γ := isIso_of_isIso_heartCohomology_of_heart_shift t
    (by simpa [show 2 * (R : ℤ) - (R : ℤ) = R by lia] using hch R) hBt
    (by dsimp only [Γ]; rw [Functor.map_comp]; exact IsIso.comp_isIso)
  let Af : Fin (R + 1) → C := fun j ↦ auxObj E A₀ j.1; let ψR : K ⟶ auxObj E A₀ R := β ≫ inv Γ
  have hψR : auxHom E A₀ α L R ≫ ψR = 𝟙 _ := by
    dsimp only [ψR]; rw [← assoc]; exact IsIso.hom_inv_id Γ
  let ψf : ∀ k : Fin (R + 1), K ⟶ Af k := fun k ↦ psiDiff E A₀ L ψR (R - k.1) k.1 (by lia)
  let Φ : (⨁ Af) ⟶ K := biproduct.desc fun j ↦ auxHom E A₀ α L j.1
  let Ψ : K ⟶ ⨁ Af := biproduct.lift ψf; let M : (⨁ Af) ⟶ ⨁ Af := Φ ≫ Ψ
  have hd : ∀ j : Fin (R + 1), biproduct.ι Af j ≫ M ≫ biproduct.π Af j = 𝟙 (Af j) := fun j ↦ by
    dsimp only [M, Φ, Ψ, ψf]; rw [← assoc, ← assoc, biproduct.ι_desc, assoc, biproduct.lift_π]
    exact phi_comp_psiDiff E A₀ α L ψR hψR (R - j.1) j.1 (by lia)
  have hl : ∀ j k : Fin (R + 1), j.1 < k.1 → biproduct.ι Af j ≫ M ≫ biproduct.π Af k = 0 :=
    fun j k hlt ↦ by
      obtain ⟨_, _⟩ := (t.mem_heart_shift_iff (Af j) _).1 (hch j.1)
      obtain ⟨_, _⟩ := (t.mem_heart_shift_iff (Af k) _).1 (hch k.1)
      exact t.zero _ (2 * (j.1 : ℤ) - R) (2 * (k.1 : ℤ) - R) (by lia)
  let eM := unipLowerIso M hd hl; let Ψt : K ⟶ ⨁ Af := Ψ ≫ eM.inv
  have hretr : Φ ≫ Ψt = 𝟙 (⨁ Af) := by dsimp only [Ψt]; rw [← assoc]; exact eM.hom_inv_id
  obtain ⟨K', ι', p', hιp, hιΨ, hΦp, htotK⟩ := exists_splitRetr Φ Ψt hretr
  have := isGE_of_retract t ι' p' hιp (-(R : ℤ)); have := isLE_of_retract t ι' p' hιp (R : ℤ)
  have hΨH : ∀ n : ℤ, (H n).map Ψt = (H n).map Ψ := fun n ↦ by
    rw [Functor.map_comp, coh_map_unip_eq t (fun j ↦ hch j.1) M hd hl n, comp_id]
  obtain ⟨h1, h2⟩ := step_offdiag_vanish t E hLE hGE α L ψR hch ι' p' Ψt hιΨ hΦp hΨH
  have hzL : IsZero ((H (-(R : ℤ))).obj K') := by
    have hcomp : α ≫ p' = 0 := by
      have h0 : biproduct.ι Af ⟨0, by lia⟩ ≫ Φ = α :=
        biproduct.ι_desc (fun j : Fin (R + 1) ↦ auxHom E A₀ α L j.1) ⟨0, by lia⟩
      rw [← h0, assoc, hΦp, comp_zero]
    have hp0 : (H (-(R : ℤ))).map p' = 0 := (cancel_epi ((H (-(R : ℤ))).map α)).1
      (by rw [← Functor.map_comp, hcomp, Functor.map_zero, comp_zero])
    rw [IsZero.iff_id_eq_zero, ← Functor.map_id, ← hιp, Functor.map_comp, hp0, comp_zero]
  have hzR : IsZero ((H (R : ℤ)).obj K') := by
    let top : Fin (R + 1) := ⟨R, Nat.lt_succ_self R⟩
    have : IsIso ((H (R : ℤ)).map (ψf top)) := by
      rw [show ψf top = β ≫ inv Γ by
        dsimp only [ψf, top]; rw [psiDiff_irrel E A₀ L ψR (Nat.sub_self R) _ (Nat.add_zero R)]
        dsimp only [psiDiff]; rw [eqToHom_refl, comp_id], Functor.map_comp]; exact IsIso.comp_isIso
    have hι0 : (H (R : ℤ)).map ι' = 0 := (cancel_mono ((H (R : ℤ)).map (ψf top))).1 <| by
      rw [zero_comp]; simpa only [← Functor.map_comp, assoc, Ψ, biproduct.lift_π] using
        (show (H (R : ℤ)).map ι' ≫ (H (R : ℤ)).map Ψ ≫ (H (R : ℤ)).map (biproduct.π Af top) = 0 by
          rw [← hΨH (R : ℤ), ← assoc, ← Functor.map_comp, hιΨ, Functor.map_zero, zero_comp])
    rw [IsZero.iff_id_eq_zero, ← Functor.map_id, ← hιp, Functor.map_comp, hι0, zero_comp]
  refine ⟨K', ι' ≫ L ≫ (twF E).map p', Af,
    by simpa [show -(R : ℤ) + 1 = -(r : ℤ) by lia] using
      isGE_add_one_of_isZero_heartCohomology t (-(R : ℤ)) hzL,
    by simpa [show (R : ℤ) - 1 = (r : ℤ) by lia] using
      isLE_sub_one_of_isZero_heartCohomology t (R : ℤ) hzR,
    retract_step_HL t E hLE hGE L hHL Φ Ψt ι' p' hιp htotK h1 h2, fun j ↦ hch j.1, ⟨
      { hom := biprod.lift p' Ψt, inv := biprod.desc ι' Φ
        hom_inv_id := by rw [biprod.lift_desc]; exact htotK
        inv_hom_id := by ext <;> simp [hιp, hιΨ, hΦp, hretr] }⟩⟩
end TwistCohomology

section HardLefschetzMain
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- **Deligne's Homological / Perverse Hard Lefschetz Splitting Theorem**: if `E : C ⥤ C` is an
additive `t`-exact autoequivalence commuting with shifts, `K ∈ C^{[-r, r]}`, and `L` satisfies
`t.SatisfiesHardLefschetz E K L`, then `t.IsFormallySplit K`. -/
theorem isFormallySplit_of_hardLefschetz (t : TStructure C)
    (E : C ⥤ C) [E.Additive] [E.CommShift ℤ] [E.IsEquivalence]
    (hLE : ∀ X : C, t.IsLE X 0 → t.IsLE (E.obj X) 0)
    (hGE : ∀ X : C, t.IsGE X 0 → t.IsGE (E.obj X) 0) :
    ∀ (r : ℕ) (K : C) [t.IsGE K (-(r : ℤ))] [t.IsLE K (r : ℤ)]
      (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧), t.SatisfiesHardLefschetz E K L → t.IsFormallySplit K
  | 0, K, hge, hle, _, _ =>
    t.isFormallySplit_of_mem_heart ((t.mem_heart_iff K).2 ⟨by simpa using hle, by simpa using hge⟩)
  | r + 1, K, _, _, L, hHL => by
    obtain ⟨K', L', Af, hK'ge, hK'le, hHL', hA, ⟨eSplit⟩⟩ := exists_step_split t E hLE hGE r L hHL
    refine (IsFormallySplit.biprod t (t.isFormallySplit_of_hardLefschetz E hLE hGE r K' L' hHL')
      (isFormallySplit_biproduct_fin t Af fun j ↦ ?_)).of_iso t eSplit.symm
    exact (t.isFormallySplit_shift_of_mem_heart (hA j)
      (2 * (j.1 : ℤ) - ((r + 1 : ℕ) : ℤ))).of_iso t ((shiftFunctorCompIsoId C _ _ (by lia)).app _)

/-- **Untwisted Hard Lefschetz Splitting (`E = 𝟭 C`)**: if `K : C` satisfies `t.IsGE K (-(r : ℤ))`
and `t.IsLE K (r : ℤ)` for `r : ℕ`, and `L : K ⟶ K⟦(2 : ℤ)⟧` satisfies
`t.SatisfiesHardLefschetz (𝟭 C) K L`, then `t.IsFormallySplit K`. -/
theorem isFormallySplit_of_hardLefschetz_id (t : TStructure C) (r : ℕ) (K : C)
    [t.IsGE K (-(r : ℤ))] [t.IsLE K (r : ℤ)] (L : K ⟶ K⟦(2 : ℤ)⟧)
    (hHL : t.SatisfiesHardLefschetz (𝟭 C) K L) : t.IsFormallySplit K :=
  t.isFormallySplit_of_hardLefschetz (𝟭 C) (fun _ h ↦ h) (fun _ h ↦ h) r K L hHL

/-- **Bounded Hard Lefschetz Splitting**: if `E : C ⥤ C` is an additive `t`-exact autoequivalence
commuting with `ℤ`-shifts (`hLE`, `hGE`), `K : C` satisfies `t.IsGE K a` and `t.IsLE K b` for
`a b : ℤ`, and `L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧` satisfies `t.SatisfiesHardLefschetz E K L`, then
`t.IsFormallySplit K`. -/
theorem isFormallySplit_of_hardLefschetz_bounded (t : TStructure C)
    (E : C ⥤ C) [E.Additive] [E.CommShift ℤ] [E.IsEquivalence]
    (hLE : ∀ X : C, t.IsLE X 0 → t.IsLE (E.obj X) 0)
    (hGE : ∀ X : C, t.IsGE X 0 → t.IsGE (E.obj X) 0) (a b : ℤ) (K : C) [t.IsGE K a] [t.IsLE K b]
    (L : K ⟶ (E.obj K)⟦(2 : ℤ)⟧) (hHL : t.SatisfiesHardLefschetz E K L) : t.IsFormallySplit K :=
  let r : ℕ := max a.natAbs b.natAbs
  have := t.isGE_of_ge K (-(r : ℤ)) a (by lia); have := t.isLE_of_le K b (r : ℤ) (by lia)
  t.isFormallySplit_of_hardLefschetz E hLE hGE r K L hHL
end HardLefschetzMain
end CategoryTheory.Triangulated.TStructure
