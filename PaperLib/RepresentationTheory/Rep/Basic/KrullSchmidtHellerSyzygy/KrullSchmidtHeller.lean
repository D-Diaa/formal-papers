module

public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Projective.MinimalResolution.Uniqueness
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Stable.Triangulated
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect

import PaperLib.RingTheory.QuasiFrobenius.BassPapp
import PaperLib.RingTheory.QuasiFrobenius.FaithWalker
import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import PaperLib.RingTheory.Semisimple.Homological
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Category.FGModuleCat.End
import TauCeti.Algebra.Category.FGModuleCat.Frobenius
import TauCeti.Algebra.Category.FGModuleCat.Injective
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Category.FGModuleCat.Projective
import TauCeti.Algebra.Category.FGModuleCat.SelfInjective
import TauCeti.Algebra.Category.ModuleCat.Frobenius
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Algebra.Module.Submodule.Essential
import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Idempotents.Simple.Basic
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Krull--Schmidt--Azumaya, Projective Covers, Minimal Resolutions, and Heller Triangulation

Develops four pillars of representation theory under standard Lean axioms:
1. Krull--Schmidt--Remak--Azumaya cancellation, uniqueness, retract classification, and Krause's
   criterion (`krullSchmidtAzumaya_localEnd_unique`, `krullSchmidtAzumaya_biproduct_iso_unique`,
   `krullSchmidt_indecomposable_iff_isLocalRing_end`, `krause_isKrullSchmidt_iff`).
2. Projective covers, Bass splitting, and minimal projective resolutions over semiperfect
   Noetherian rings (`IsMinimalProjectiveResolution`, `isMinimalProjectiveResolution_unique`).
3. Frobenius exact categories, Schanuel's lemma, and Happel's triangulation
   (`fgModuleCat_abelian_isFrobenius_of_isNoetherian_selfInjective`,
   `hellerSyzygy_stableCategory_triangulated`).
4. Concrete non-vacuity witnesses (`ZMod 4 ⧸ Ideal.span {2}` vs. `ℤ`).
-/

public section

namespace PaperLib.RepresentationTheory.FrobeniusAlmostSplit

open CategoryTheory CategoryTheory.Limits

/-! ### Part 1: Krull--Schmidt--Remak--Azumaya, local cancellation, and Krause's criterion -/

section KrullSchmidtAzumaya

universe w w' v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section BinaryCancellation

variable [HasBinaryBiproducts C]

private theorem biprod_cancel_of_isIso_snd {M N A : C} (e : M ⊞ A ≅ N ⊞ A)
    (h : IsIso (biprod.inr ≫ e.hom ≫ biprod.snd)) : Nonempty (M ≅ N) := by
  let e' : A ⊞ M ≅ A ⊞ N := (biprod.braiding M A).symm ≪≫ e ≪≫ biprod.braiding N A
  have h11 : biprod.inl ≫ e'.hom ≫ biprod.fst = biprod.inr ≫ e.hom ≫ biprod.snd := by
    simp only [e', Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [show (biprod.braiding N A).hom ≫ biprod.fst = biprod.snd by simp, ← Category.assoc,
      show biprod.inl ≫ (biprod.braiding M A).inv = biprod.inr by apply biprod.hom_ext <;> simp]
  exact have : IsIso (biprod.inl ≫ e'.hom ≫ biprod.fst) := h11 ▸ h; ⟨Biprod.isoElim e'⟩

private theorem biprod_cancel_matrix_half {M N A : C} (e : M ⊞ A ≅ N ⊞ A)
    [IsIso (𝟙 A - biprod.inr ≫ e.hom ≫ biprod.snd)]
    [IsIso (𝟙 A - biprod.inr ≫ e.inv ≫ biprod.snd)] :
    (biprod.inl ≫ e.hom ≫ biprod.fst + (biprod.inl ≫ e.hom ≫ biprod.snd) ≫
        inv (𝟙 A - biprod.inr ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.hom ≫ biprod.fst)) ≫
      (biprod.inl ≫ e.inv ≫ biprod.fst + (biprod.inl ≫ e.inv ≫ biprod.snd) ≫
        inv (𝟙 A - biprod.inr ≫ e.inv ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ biprod.fst)) =
      𝟙 M := by
  set f₁₁ := biprod.inl ≫ e.hom ≫ biprod.fst; set f₁₂ := biprod.inl ≫ e.hom ≫ biprod.snd
  set f₂₁ := biprod.inr ≫ e.hom ≫ biprod.fst; set f₂₂ := biprod.inr ≫ e.hom ≫ biprod.snd
  set g₁₁ := biprod.inl ≫ e.inv ≫ biprod.fst; set g₁₂ := biprod.inl ≫ e.inv ≫ biprod.snd
  set g₂₁ := biprod.inr ≫ e.inv ≫ biprod.fst; set g₂₂ := biprod.inr ≫ e.inv ≫ biprod.snd
  let c := inv (𝟙 A - f₂₂); let d := inv (𝟙 A - g₂₂)
  have hcL : 𝟙 A + c ≫ f₂₂ = c := (sub_eq_iff_eq_add.mp (by
    simpa [Preadditive.comp_sub] using IsIso.inv_hom_id (𝟙 A - f₂₂))).symm
  have hmid : -𝟙 A - g₂₂ ≫ d - c ≫ f₂₂ + c ≫ (𝟙 A - f₂₂ ≫ g₂₂) ≫ d = 0 := by
    have h1 : (c - (𝟙 A + c ≫ f₂₂) ≫ g₂₂) ≫ d = c := by
      rw [hcL, show (c - c ≫ g₂₂) ≫ d = c ≫ ((𝟙 A - g₂₂) ≫ d) by
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, Category.assoc],
        IsIso.hom_inv_id, Category.comp_id]
    rw [show -𝟙 A - g₂₂ ≫ d - c ≫ f₂₂ + c ≫ (𝟙 A - f₂₂ ≫ g₂₂) ≫ d =
        -(𝟙 A + c ≫ f₂₂) + (c - (𝟙 A + c ≫ f₂₂) ≫ g₂₂) ≫ d by
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp,
        Category.id_comp, Category.assoc]; abel, h1, hcL, neg_add_cancel]
  have hblk {W X : C} {i : W ⟶ M ⊞ A} {j : M ⊞ A ⟶ X} {r : W ⟶ X} (hr : i ≫ j = r) :
      (i ≫ e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv ≫ j) +
        (i ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ j) = r := by
    rw [show (i ≫ e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv ≫ j) +
          (i ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ j) =
        i ≫ e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv ≫ j by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc],
      biprod.total, Category.id_comp, Iso.hom_inv_id_assoc, hr]
  calc (f₁₁ + f₁₂ ≫ c ≫ f₂₁) ≫ (g₁₁ + g₁₂ ≫ d ≫ g₂₁)
    _ = f₁₁ ≫ g₁₁ + (f₁₁ ≫ g₁₂) ≫ d ≫ g₂₁ + f₁₂ ≫ c ≫ (f₂₁ ≫ g₁₁) +
        f₁₂ ≫ c ≫ (f₂₁ ≫ g₁₂) ≫ d ≫ g₂₁ := by
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]; abel
    _ = 𝟙 M + f₁₂ ≫ (-𝟙 A - g₂₂ ≫ d - c ≫ f₂₂ + c ≫ (𝟙 A - f₂₂ ≫ g₂₂) ≫ d) ≫ g₂₁ := by
      have h11 : f₁₁ ≫ g₁₁ = 𝟙 M - f₁₂ ≫ g₂₁ := eq_sub_of_add_eq (hblk biprod.inl_fst)
      have h12 : f₁₁ ≫ g₁₂ = -(f₁₂ ≫ g₂₂) := eq_neg_of_add_eq_zero_left (hblk biprod.inl_snd)
      have h21 : f₂₁ ≫ g₁₁ = -(f₂₂ ≫ g₂₁) := eq_neg_of_add_eq_zero_left (hblk biprod.inr_fst)
      have h22 : f₂₁ ≫ g₁₂ = 𝟙 A - f₂₂ ≫ g₂₂ := eq_sub_of_add_eq (hblk biprod.inr_snd)
      rw [h11, h12, h21, h22]
      simp only [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_add,
        Preadditive.add_comp, Preadditive.comp_sub, Preadditive.sub_comp,
        Category.id_comp, Category.assoc]; abel
    _ = 𝟙 M := by rw [hmid, zero_comp, comp_zero, add_zero]

/-- **Local-endomorphism right cancellation**: local `End A` cancels `A` from `M ⊞ A ≅ N ⊞ A`. -/
theorem biprod_cancel_right_of_isLocalRing_end {M N A : C} [IsLocalRing (End A)]
    (e : M ⊞ A ≅ N ⊞ A) : Nonempty (M ≅ N) := by
  by_cases hf : IsUnit (End.of (biprod.inr ≫ e.hom ≫ biprod.snd))
  · exact biprod_cancel_of_isIso_snd e ((isUnit_iff_isIso _).1 hf)
  · by_cases hg : IsUnit (End.of (biprod.inr ≫ e.inv ≫ biprod.snd))
    · exact ⟨(biprod_cancel_of_isIso_snd e.symm ((isUnit_iff_isIso _).1 hg)).some.symm⟩
    · have hIsoF : IsIso (𝟙 A - biprod.inr ≫ e.hom ≫ biprod.snd) := (isUnit_iff_isIso (End.of _)).1
        ((IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of _)).resolve_left hf)
      have hIsoG : IsIso (𝟙 A - biprod.inr ≫ e.inv ≫ biprod.snd) := (isUnit_iff_isIso (End.of _)).1
        ((IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of _)).resolve_left hg)
      exact ⟨⟨biprod.inl ≫ e.hom ≫ biprod.fst + (biprod.inl ≫ e.hom ≫ biprod.snd) ≫
          inv (𝟙 A - biprod.inr ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.hom ≫ biprod.fst),
        biprod.inl ≫ e.inv ≫ biprod.fst + (biprod.inl ≫ e.inv ≫ biprod.snd) ≫
          inv (𝟙 A - biprod.inr ≫ e.inv ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ biprod.fst),
        biprod_cancel_matrix_half e, by
          have _ : IsIso (𝟙 A - biprod.inr ≫ e.symm.hom ≫ biprod.snd) := hIsoG
          have _ : IsIso (𝟙 A - biprod.inr ≫ e.symm.inv ≫ biprod.snd) := hIsoF
          exact biprod_cancel_matrix_half e.symm⟩⟩

/-- **Local-endomorphism left cancellation**: `A` cancels from `A ⊞ M ≅ A ⊞ N`. -/
theorem biprod_cancel_left_of_isLocalRing_end {M N A : C} [IsLocalRing (End A)]
    (e : A ⊞ M ≅ A ⊞ N) : Nonempty (M ≅ N) :=
  biprod_cancel_right_of_isLocalRing_end (biprod.braiding M A ≪≫ e ≪≫ (biprod.braiding N A).symm)

end BinaryCancellation

section FiniteBiproducts

variable [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private theorem biproduct_cancel_aux (n : ℕ) :
    ∀ {ι : Type w} [Fintype ι] {M N : C} (P : ι → C), Fintype.card ι = n →
      (∀ i, IsLocalRing (End (P i))) → (M ⊞ ⨁ P ≅ N ⊞ ⨁ P) → Nonempty (M ≅ N) := by
  classical
  induction n with
  | zero =>
    intro ι _ M N P hn _ e
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
    have hz : IsZero (⨁ P) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun i ↦ isEmptyElim i)
    let isoX (X : C) : X ≅ X ⊞ ⨁ P := ⟨biprod.inl, biprod.fst, biprod.inl_fst, by
      simpa [hz.eq_of_src biprod.inr 0] using biprod.total (X := X) (Y := ⨁ P)⟩
    exact ⟨isoX M ≪≫ e ≪≫ (isoX N).symm⟩
  | succ n ih =>
    intro ι _ M N P hn hP e; obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by lia)
    have := hP i₀; let P' := Subtype.restrict (· ≠ i₀) P
    let step {X : C} : (X ⊞ ⨁ P') ⊞ P i₀ ≅ X ⊞ ⨁ P := biprod.associator X (⨁ P') (P i₀) ≪≫
      biprod.mapIso (Iso.refl X) (biprod.braiding _ _ ≪≫ (TauCeti.biproductSubtypeNeIso P i₀).symm)
    obtain ⟨e'⟩ := biprod_cancel_right_of_isLocalRing_end (step ≪≫ e ≪≫ step.symm)
    exact ih P' (by simp [Fintype.card_subtype_compl, hn]) (fun i ↦ hP i.1) e'

/-- **Finite direct-sum cancellation for local-endomorphism summands**. -/
theorem biproduct_cancel_right_of_isLocalRing_end {ι : Type w} [Finite ι] {M N : C}
    (P : ι → C) (hP : ∀ i, IsLocalRing (End (P i))) (e : M ⊞ ⨁ P ≅ N ⊞ ⨁ P) :
    Nonempty (M ≅ N) :=
  have := Fintype.ofFinite ι; biproduct_cancel_aux (Fintype.card ι) P rfl hP e

/-- **Krull--Schmidt--Remak--Azumaya**: local-endomorphism decompositions are unique up to equiv. -/
theorem krullSchmidtAzumaya_localEnd_unique {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    {X : C} {P : ι → C} {Q : κ → C} (eX : X ≅ ⨁ P) (eY : X ≅ ⨁ Q)
    (hP : ∀ i, IsLocalRing (End (P i))) (hQ : ∀ j, IsLocalRing (End (Q j))) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (P i ≅ Q (σ i)) :=
  TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing P Q hP hQ (eX.symm ≪≫ eY)

/-- **Biproduct-isomorphism form of Krull--Schmidt--Remak--Azumaya**. -/
theorem krullSchmidtAzumaya_biproduct_iso_unique {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    {P : ι → C} {Q : κ → C} (hP : ∀ i, IsLocalRing (End (P i)))
    (hQ : ∀ j, IsLocalRing (End (Q j))) (e : ⨁ P ≅ ⨁ Q) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (P i ≅ Q (σ i)) :=
  TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing P Q hP hQ e

/-- Two decompositions of `X` into objects with local endomorphism rings have equal cardinality. -/
theorem krullSchmidtAzumaya_card_eq {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    {X : C} {P : ι → C} {Q : κ → C} (eX : X ≅ ⨁ P) (eY : X ≅ ⨁ Q)
    (hP : ∀ i, IsLocalRing (End (P i))) (hQ : ∀ j, IsLocalRing (End (Q j))) :
    Nat.card ι = Nat.card κ :=
  let ⟨σ, _⟩ := krullSchmidtAzumaya_localEnd_unique eX eY hP hQ
  Nat.card_eq_of_bijective σ σ.bijective

/-- Summand multiplicity is invariant across local-endomorphism decompositions. -/
theorem krullSchmidtAzumaya_multiplicity_eq {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ]
    {X : C} {P : ι → C} {Q : κ → C} (eX : X ≅ ⨁ P) (eY : X ≅ ⨁ Q)
    (hP : ∀ i, IsLocalRing (End (P i))) (hQ : ∀ j, IsLocalRing (End (Q j))) (R : C) :
    Nat.card {i : ι // Nonempty (P i ≅ R)} = Nat.card {j : κ // Nonempty (Q j ≅ R)} := by
  obtain ⟨σ, hσ⟩ := krullSchmidtAzumaya_localEnd_unique eX eY hP hQ
  exact Nat.card_congr (Equiv.subtypeEquiv σ fun i ↦
    ⟨fun h ↦ ⟨(hσ i).some.symm ≪≫ h.some⟩, fun h ↦ ⟨(hσ i).some ≪≫ h.some⟩⟩)

/-- **Local retract classification**: local-endomorphism retract of `⨁ Q` is iso to some `Q j`. -/
theorem localEnd_retract_exists_iso {κ : Type w} [Finite κ] (Q : κ → C)
    (hQ : ∀ j, IsLocalRing (End (Q j))) {A : C} [IsLocalRing (End A)]
    (h : Retract A (⨁ Q)) : ∃ j, IsIso (h.i ≫ biproduct.π Q j) ∧ Nonempty (A ≅ Q j) :=
  let ⟨j, hj⟩ := TauCeti.exists_isIso_comp_π_of_retract Q hQ h
  ⟨j, hj, ⟨asIso (h.i ≫ biproduct.π Q j)⟩⟩

/-- **Retract classification**: every retract of `⨁ Q` is isomorphic to a sub-biproduct of `Q`. -/
theorem krullSchmidt_retract_exists_iso_biproduct [TauCeti.IsKrullSchmidt C] {κ : Type w}
    [Finite κ] (Q : κ → C) (hQ : ∀ j, IsLocalRing (End (Q j))) {A : C}
    (h : Retract A (⨁ Q)) :
    ∃ (n : ℕ) (f : Fin n → κ), Function.Injective f ∧ Nonempty (A ≅ ⨁ fun i ↦ Q (f i)) := by
  classical
  have _ := Fintype.ofFinite κ
  obtain ⟨B, iB, rB, hirB, hriB⟩ := IsIdempotentComplete.idempotents_split (⨁ Q)
    (𝟙 _ - h.r ≫ h.i) (by simp [Preadditive.sub_comp, Preadditive.comp_sub,
      Category.assoc, reassoc_of% h.retract])
  let isoAB : (⨁ Q) ≅ A ⊞ B :=
    TauCeti.isoBiprodOfRetracts h.i h.r iB rB h.retract hirB (by rw [hriB]; abel)
  obtain ⟨n, PA, hPA, ⟨eA⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct A
  obtain ⟨m, PB, hPB, ⟨eB⟩⟩ := TauCeti.IsKrullSchmidt.exists_iso_biproduct B
  obtain ⟨σ, hσ⟩ := krullSchmidtAzumaya_biproduct_iso_unique (Sum.rec hPA hPB) hQ
    (TauCeti.biproductSumIso PA PB ≪≫ biprod.mapIso eA.symm eB.symm ≪≫ isoAB.symm)
  exact ⟨n, fun i ↦ σ (Sum.inl i), fun _ _ heq ↦ Sum.inl.inj (σ.injective heq),
    ⟨eA ≪≫ biproduct.mapIso fun i ↦ (hσ (Sum.inl i)).some⟩⟩

/-- **Krause--Azumaya criterion**. -/
theorem krause_isKrullSchmidt_iff :
    TauCeti.IsKrullSchmidt C ↔
      IsIdempotentComplete C ∧ ∀ X : C, TauCeti.IsSemiperfectRing (End X) :=
  TauCeti.isKrullSchmidt_iff_isIdempotentComplete_and_isSemiperfectRing_end

/-- In a Krull--Schmidt category, indecomposability is equivalent to a local endomorphism ring. -/
theorem krullSchmidt_indecomposable_iff_isLocalRing_end [TauCeti.IsKrullSchmidt C] (X : C) :
    Indecomposable X ↔ IsLocalRing (End X) :=
  TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end X

end FiniteBiproducts

section FGModuleCatKrullSchmidt

/-- Over any left Artinian ring `A`, `FGModuleCat.{w} A` is a Krull--Schmidt category. -/
theorem fgModuleCat_isKrullSchmidt_of_isArtinianRing {A : Type u} [Ring A] [IsArtinianRing A] :
    TauCeti.IsKrullSchmidt (FGModuleCat.{w} A) :=
  FGModuleCat.isKrullSchmidt_of_isArtinianRing

/-- Over a ring `A` finite over a left Artinian ring `K`, `FGModuleCat.{w} A` is Krull--Schmidt. -/
theorem fgModuleCat_isKrullSchmidt_of_module_finite {K : Type u} [Ring K] [IsArtinianRing K]
    {A : Type v} [Ring A] [Module K A] [IsScalarTower K A A] [Module.Finite K A] :
    TauCeti.IsKrullSchmidt (FGModuleCat.{w} A) :=
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  FGModuleCat.isKrullSchmidt_of_isArtinianRing

/-- Over a left Artinian ring `A`, every f.g. module has semiperfect endomorphism ring. -/
theorem fgModuleCat_isSemiperfectRing_end_of_isArtinianRing {A : Type u} [Ring A] [IsArtinianRing A]
    (X : FGModuleCat.{w} A) : TauCeti.IsSemiperfectRing (End X) :=
  have : TauCeti.IsKrullSchmidt (FGModuleCat.{w} A) := fgModuleCat_isKrullSchmidt_of_isArtinianRing
  inferInstance

/-- Over a left Artinian ring `A`, a f.g. module is indecomposable iff `End X` is local. -/
theorem fgModuleCat_indecomposable_iff_isLocalRing_end {A : Type u} [Ring A] [IsArtinianRing A]
    (X : FGModuleCat.{w} A) : Indecomposable X ↔ IsLocalRing (End X) :=
  have : TauCeti.IsKrullSchmidt (FGModuleCat.{w} A) := fgModuleCat_isKrullSchmidt_of_isArtinianRing
  TauCeti.IsKrullSchmidt.indecomposable_iff_isLocalRing_end X

/-- **Krull--Schmidt uniqueness in `FGModuleCat A`** over a left Artinian ring `A`. -/
theorem fgModuleCat_krullSchmidt_unique {A : Type u} [Ring A] [IsArtinianRing A]
    {ι : Type w} {κ : Type w'} [Finite ι] [Finite κ] {X : FGModuleCat.{v} A}
    {P : ι → FGModuleCat.{v} A} {Q : κ → FGModuleCat.{v} A} (eX : X ≅ ⨁ P) (eY : X ≅ ⨁ Q)
    (hP : ∀ i, Indecomposable (P i)) (hQ : ∀ j, Indecomposable (Q j)) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (P i ≅ Q (σ i)) :=
  krullSchmidtAzumaya_localEnd_unique eX eY
    (fun i ↦ (fgModuleCat_indecomposable_iff_isLocalRing_end (P i)).mp (hP i))
    (fun j ↦ (fgModuleCat_indecomposable_iff_isLocalRing_end (Q j)).mp (hQ j))

end FGModuleCatKrullSchmidt

end KrullSchmidtAzumaya

/-! ### Part 2: Projective covers, Bass splitting, and minimal projective resolutions -/

section ProjectiveCoversAndResolutions

universe u v w

section Covers

variable {A : Type u} [Ring A]

private theorem isProjectiveCover_comp_linearEquiv {P P' M : Type*} [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A P'] [AddCommGroup M] [Module A M] {f : P →ₗ[A] M}
    (hf : TauCeti.IsProjectiveCover f) (e : P' ≃ₗ[A] P) :
    TauCeti.IsProjectiveCover (f ∘ₗ e.toLinearMap) := by
  have _ := hf.projective
  refine ⟨Module.Projective.of_equiv' e.symm, hf.surjective.comp e.surjective, ?_⟩
  rw [show LinearMap.ker (f ∘ₗ e.toLinearMap) = Submodule.map e.symm.toLinearMap (LinearMap.ker f)
    from Submodule.ext fun x ↦ ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩]
  exact hf.isSuperfluous_ker.map _

/-- **Binary direct-sum compatibility of projective covers**. -/
theorem isProjectiveCover_prodMap {P₁ P₂ M₁ M₂ : Type*} [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup P₂] [Module A P₂] [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    {f₁ : P₁ →ₗ[A] M₁} {f₂ : P₂ →ₗ[A] M₂} (hf₁ : TauCeti.IsProjectiveCover f₁)
    (hf₂ : TauCeti.IsProjectiveCover f₂) : TauCeti.IsProjectiveCover (f₁.prodMap f₂) := by
  have _ := hf₁.projective; have _ := hf₂.projective
  refine ⟨inferInstance, fun ⟨y₁, y₂⟩ ↦ let ⟨x₁, hx₁⟩ := hf₁.surjective y₁
      let ⟨x₂, hx₂⟩ := hf₂.surjective y₂; ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩,
    ((hf₁.isSuperfluous_ker.map (LinearMap.inl A P₁ P₂)).sup
      (hf₂.isSuperfluous_ker.map (LinearMap.inr A P₁ P₂))).mono fun ⟨x₁, x₂⟩ hx ↦ by
      simp only [LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero] at hx
      exact (show (x₁, x₂) = (x₁, (0 : P₂)) + ((0 : P₁), x₂) by simp) ▸
        Submodule.add_mem_sup ⟨x₁, hx.1, rfl⟩ ⟨x₂, hx.2, rfl⟩⟩

/-- **Finite product compatibility of projective covers**. -/
theorem isProjectiveCover_pi {ι : Type*} [Finite ι] {P M : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] {f : ∀ i, P i →ₗ[A] M i} (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    TauCeti.IsProjectiveCover (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) := by
  classical
  let _ := Fintype.ofFinite ι; have (i : ι) : Module.Projective A (P i) := (hf i).projective
  refine ⟨Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype A ι P), fun y ↦
    ⟨fun i ↦ ((hf i).surjective (y i)).choose,
      funext fun i ↦ ((hf i).surjective (y i)).choose_spec⟩, ?_⟩
  have hsup (s : Finset ι) : TauCeti.IsSuperfluous (s.sup fun i ↦
      Submodule.map (LinearMap.single A P i) (LinearMap.ker (f i))) :=
    Finset.induction_on s (by simp) fun a s _ ih ↦ by
      rw [Finset.sup_insert]; exact ((hf a).isSuperfluous_ker.map _).sup ih
  refine (hsup Finset.univ).mono fun x hx ↦ (Finset.univ_sum_single x) ▸ Submodule.sum_mem _
    fun i _ ↦ (Finset.le_sup (f := fun j : ι ↦ Submodule.map (LinearMap.single A P j)
      (LinearMap.ker (f j))) (Finset.mem_univ i)) ⟨x i, congrFun hx i, rfl⟩

/-- **Finite direct-sum compatibility of projective covers**. -/
theorem isProjectiveCover_directSumMap {ι : Type*} [Finite ι] {P M : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] {f : ∀ i, P i →ₗ[A] M i} (hf : ∀ i, TauCeti.IsProjectiveCover (f i)) :
    TauCeti.IsProjectiveCover (DirectSum.lmap f) := by
  classical
  let _ := Fintype.ofFinite ι
  let eP := DirectSum.linearEquivFunOnFintype A ι P
  let eM := DirectSum.linearEquivFunOnFintype A ι M
  have hcomp : DirectSum.lmap f =
      (eM.symm.toLinearMap ∘ₗ (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i)) ∘ₗ
        eP.toLinearMap := by
    refine DirectSum.linearMap_ext A fun i ↦ LinearMap.ext fun x ↦ eM.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, DirectSum.lmap_lof,
      LinearEquiv.apply_symm_apply]
    ext j; simp only [eP, eM, DirectSum.linearEquivFunOnFintype_apply, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  exact hcomp ▸ isProjectiveCover_comp_linearEquiv
    ((isProjectiveCover_pi hf).comp eM.symm.surjective
      (by rw [eM.symm.ker]; exact TauCeti.isSuperfluous_bot)) eP

/-- Over any semiperfect ring `A`, every f.g. left `A`-module admits a projective cover in `u`. -/
theorem exists_isProjectiveCover_of_isSemiperfectRing_finite [TauCeti.IsSemiperfectRing A]
    (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (f : P →ₗ[A] M),
      TauCeti.IsProjectiveCover f := by
  set J := Ring.jacobson A
  have : IsSemisimpleModule A (M ⧸ J • (⊤ : Submodule A M)) :=
    TauCeti.isSemisimpleModule_quotient_smul_top A J M
  obtain ⟨n, m, hm, ⟨e⟩⟩ :=
    IsSemisimpleModule.exists_linearEquiv_pi_quotient (R := A) (M ⧸ J • (⊤ : Submodule A M))
  obtain ⟨k, c, hc, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := A)
  have hcov_simple (i : Fin n) : ∃ (j : Fin k)
      (g : (Ideal.span {c j} : Ideal A) →ₗ[A] A ⧸ m i), TauCeti.IsProjectiveCover g := by
    have : IsSimpleModule A (A ⧸ m i) := isSimpleModule_iff_isCoatom.mpr (hm i).out
    have := IsSimpleModule.nontrivial A (A ⧸ m i)
    obtain ⟨j, g, hg⟩ := hc.exists_surjective_of_isSimpleModule (A ⧸ m i)
    have := hloc j; have := (hc.idem j).isLocalRing_end_of_isLocalRing_corner
    have := (hc.idem j).projective_span_singleton
    have : Module.Finite A (Ideal.span {c j} : Ideal A) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton (c j))
    have : IsSimpleModule A ((Ideal.span {c j} : Ideal A) ⧸
        Ring.jacobson A • (⊤ : Submodule A (Ideal.span {c j} : Ideal A))) :=
      TauCeti.isSimpleModule_quotient_jacobson_smul_top_of_isLocalRing_end
    exact ⟨j, g, TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top hg⟩
  choose idx g hg using hcov_simple
  let piMap := e.symm.toLinearMap ∘ₗ LinearMap.pi fun i ↦ g i ∘ₗ LinearMap.proj i
  have hf₀ : TauCeti.IsProjectiveCover piMap := (isProjectiveCover_pi hg).comp
    e.symm.surjective (by rw [e.symm.ker]; exact TauCeti.isSuperfluous_bot)
  have hJsuper : TauCeti.IsSuperfluous (LinearMap.ker (J • (⊤ : Submodule A M)).mkQ) :=
    (Submodule.ker_mkQ (J • (⊤ : Submodule A M))).symm ▸
      TauCeti.isSuperfluous_of_le_jacobson (Ring.jacobson_smul_top_le A M)
  have := hf₀.projective
  obtain ⟨f, hgf⟩ := Module.projective_lifting_property (J • (⊤ : Submodule A M)).mkQ piMap
    (Submodule.mkQ_surjective _)
  exact ⟨∀ i : Fin n, (Ideal.span {c (idx i)} : Ideal A), inferInstance, inferInstance, f, ‹_›,
    hJsuper.surjective_of_surjective_comp (by rw [hgf]; exact hf₀.surjective),
    hf₀.isSuperfluous_ker.mono (hgf ▸ LinearMap.ker_le_ker_comp f _)⟩

/-- Over a `v`-small semiperfect ring `A`, f.g. modules in `Type v` have f.g. covers in `v`. -/
theorem exists_isProjectiveCover_sameUniv_of_isSemiperfectRing_finite
    [TauCeti.IsSemiperfectRing A] [Small.{v} A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    ∃ (P : Type v) (_ : AddCommGroup P) (_ : Module A P) (f : P →ₗ[A] M),
      TauCeti.IsProjectiveCover f ∧ Module.Finite A P := by
  obtain ⟨P₀, _, _, f₀, hf₀⟩ := exists_isProjectiveCover_of_isSemiperfectRing_finite (A := A) M
  have : Module.Finite A P₀ := hf₀.finite; have : Small.{v} P₀ := Module.Finite.small A P₀
  let e : Shrink.{v} P₀ ≃ₗ[A] P₀ := Shrink.linearEquiv.{v} A P₀
  exact ⟨Shrink.{v} P₀, inferInstance, inferInstance, f₀ ∘ₗ e.toLinearMap,
    isProjectiveCover_comp_linearEquiv hf₀ e, Module.Finite.equiv e.symm⟩

/-- Over any semiprimary ring `A`, every left `A`-module admits a projective cover. -/
theorem exists_isProjectiveCover_of_isSemiprimaryRing [IsSemiprimaryRing A]
    (M : Type v) [AddCommGroup M] [Module A M] :
    ∃ P : Submodule A (M →₀ A),
      TauCeti.IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype) :=
  TauCeti.exists_isProjectiveCover A M

/-- Over any left Artinian ring `A`, every left `A`-module admits a projective cover. -/
theorem exists_isProjectiveCover_of_isArtinianRing [IsArtinianRing A]
    (M : Type v) [AddCommGroup M] [Module A M] :
    ∃ P : Submodule A (M →₀ A),
      TauCeti.IsProjectiveCover (Finsupp.linearCombination A id ∘ₗ P.subtype) :=
  TauCeti.exists_isProjectiveCover A M

/-- Essential uniqueness of projective covers over `M`. -/
theorem isProjectiveCover_exists_linearEquiv {M P P' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] {f : P →ₗ[A] M}
    {f' : P' →ₗ[A] M} (hf : TauCeti.IsProjectiveCover f) (hf' : TauCeti.IsProjectiveCover f') :
    ∃ e : P ≃ₗ[A] P', f' ∘ₗ (e : P →ₗ[A] P') = f :=
  hf.exists_linearEquiv hf'

/-- Essential uniqueness of syzygies of projective covers. -/
theorem isProjectiveCover_nonempty_linearEquiv_ker {M P P' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] {f : P →ₗ[A] M}
    {f' : P' →ₗ[A] M} (hf : TauCeti.IsProjectiveCover f) (hf' : TauCeti.IsProjectiveCover f') :
    Nonempty (LinearMap.ker f ≃ₗ[A] LinearMap.ker f') :=
  hf.nonempty_linearEquiv_ker hf'

/-- **Bass splitting of projective surjections**: `P ≃ₗ[A] Q × K` with `K ≤ ker p` projective. -/
theorem bass_splitting_of_isProjectiveCover {P Q M : Type*} [AddCommGroup P] [Module A P]
    [Module.Projective A P] [AddCommGroup Q] [Module A Q] [AddCommGroup M] [Module A M]
    {f : Q →ₗ[A] M} (hf : TauCeti.IsProjectiveCover f) {p : P →ₗ[A] M}
    (hp : Function.Surjective p) :
    ∃ (K : Submodule A P) (e : P ≃ₗ[A] Q × K),
      Module.Projective A K ∧ K ≤ LinearMap.ker p ∧ ∀ q k, p (e.symm (q, k)) = f q := by
  obtain ⟨h, hfh, hsurj⟩ := hf.exists_surjective hp; have := hf.projective
  obtain ⟨s, hs⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hhs (q : Q) : h (s q) = q := LinearMap.congr_fun hs q
  let K : Submodule A P := LinearMap.ker h
  let e : P ≃ₗ[A] Q × K :=
    { toFun := fun x ↦ (h x, ⟨x - s (h x), by rw [LinearMap.mem_ker, map_sub, hhs, sub_self]⟩)
      invFun := fun y ↦ s y.1 + y.2.1, left_inv := fun _ ↦ by simp
      right_inv := fun ⟨q, ⟨k, hk⟩⟩ ↦ by ext <;> simp [hhs q, LinearMap.mem_ker.mp hk]
      map_add' := fun _ _ ↦ by ext <;> [exact map_add h _ _; simp [sub_add_sub_comm]]
      map_smul' := fun _ _ ↦ by ext <;> simp [smul_sub] }
  refine ⟨K, e, Module.Projective.of_split K.subtype (LinearMap.snd A Q K ∘ₗ e.toLinearMap)
      (LinearMap.ext fun k ↦ Subtype.ext (by simp [e, LinearMap.mem_ker.mp k.2])),
    fun x hx ↦ by rw [LinearMap.mem_ker, ← hfh, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hx, map_zero],
    fun q k ↦ by change p (s q + k.1) = f q; rw [map_add, ← hfh, LinearMap.comp_apply,
      LinearMap.comp_apply, hhs q, LinearMap.mem_ker.mp k.2, map_zero, add_zero]⟩

/-- **Submodule Bass splitting**: `P = Q' ⊕ K` with `Q' ≃ₗ[A] Q` and `ker p ≃ₗ[A] ker f × K`. -/
theorem bass_splitting_submodules_of_isProjectiveCover {P Q M : Type*} [AddCommGroup P] [Module A P]
    [Module.Projective A P] [AddCommGroup Q] [Module A Q] [AddCommGroup M] [Module A M]
    {f : Q →ₗ[A] M} (hf : TauCeti.IsProjectiveCover f) {p : P →ₗ[A] M}
    (hp : Function.Surjective p) :
    ∃ (Q' K : Submodule A P) (e : Q' ≃ₗ[A] Q),
      IsCompl Q' K ∧ Module.Projective A K ∧ K ≤ LinearMap.ker p ∧
        f ∘ₗ e.toLinearMap = p ∘ₗ Q'.subtype ∧ TauCeti.IsProjectiveCover (p ∘ₗ Q'.subtype) ∧
        Nonempty (LinearMap.ker p ≃ₗ[A] LinearMap.ker f × K) := by
  obtain ⟨K₀, e, _, _, hpe⟩ := bass_splitting_of_isProjectiveCover hf hp
  let sQ := e.symm.toLinearMap ∘ₗ LinearMap.inl A Q K₀
  let sK := e.symm.toLinearMap ∘ₗ LinearMap.inr A Q K₀
  let Q' := LinearMap.range sQ; let K := LinearMap.range sK
  let eQ := LinearEquiv.ofInjective sQ (e.symm.injective.comp fun _ _ h ↦ (Prod.ext_iff.mp h).1)
  let eK := LinearEquiv.ofInjective sK (e.symm.injective.comp fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  have hcomp : f ∘ₗ eQ.symm.toLinearMap = p ∘ₗ Q'.subtype := by
    ext ⟨_, q, rfl⟩; change f (eQ.symm (eQ q)) = p (sQ q)
    rw [eQ.symm_apply_apply]; exact (hpe q 0).symm
  have hpx (x : P) : p x = f (e x).1 := by simpa using hpe (e x).1 (e x).2
  exact ⟨Q', K, eQ.symm, isCompl_iff.mpr
    ⟨disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun _ ⟨⟨q, hq⟩, ⟨k, hqk⟩⟩ ↦ by
      have h0 : q = 0 := ((Prod.ext_iff.mp (e.symm.injective (hqk.trans hq.symm))).1).symm
      rw [← hq, h0, map_zero]),
     codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦
      (show e.symm ((e x).1, 0) + e.symm (0, (e x).2) = x by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, e.symm_apply_apply]) ▸
        Submodule.add_mem_sup ⟨(e x).1, rfl⟩ ⟨(e x).2, rfl⟩)⟩,
    Module.Projective.of_equiv' eK,
    by rintro x ⟨k, rfl⟩; exact LinearMap.mem_ker.mpr ((hpe 0 k).trans (map_zero f)),
    hcomp, hcomp ▸ isProjectiveCover_comp_linearEquiv hf eQ.symm,
    ⟨{ toFun := fun x ↦ (⟨(e x.1).1, by rw [LinearMap.mem_ker, ← hpx x.1]; exact x.2⟩, eK (e x.1).2)
       invFun := fun y ↦ ⟨e.symm (y.1.1, eK.symm y.2), by rw [LinearMap.mem_ker, hpe]; exact y.1.2⟩
       left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
       right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
       map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp)) (by simp)
       map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp)) (by simp) }⟩⟩

end Covers

section MinimalResolutions

variable {A : Type u} [Ring A]

/-- Minimal projective resolution: `P.π.f 0` covers `M` and `d (n + 1) n` enters `J • ⊤`. -/
@[expose]
def IsMinimalProjectiveResolution {M : ModuleCat.{v} A}
    (P : CategoryTheory.ProjectiveResolution M) : Prop :=
  TauCeti.IsProjectiveCover (P.π.f 0).hom ∧
    ∀ n : ℕ, LinearMap.range (P.complex.d (n + 1) n).hom ≤
      Ring.jacobson A • (⊤ : Submodule A (P.complex.X n))

/-- Unapplied definitional unfolding of `IsMinimalProjectiveResolution`. -/
theorem isMinimalProjectiveResolution_def {M : ModuleCat.{v} A}
    (P : CategoryTheory.ProjectiveResolution M) :
    IsMinimalProjectiveResolution P = (TauCeti.IsProjectiveCover (P.π.f 0).hom ∧
      ∀ n : ℕ, LinearMap.range (P.complex.d (n + 1) n).hom ≤
        Ring.jacobson A • (⊤ : Submodule A (P.complex.X n))) := rfl

/-- Characterization of minimal projective resolutions over arbitrary rings. -/
theorem isMinimalProjectiveResolution_iff {M : ModuleCat.{v} A}
    (P : CategoryTheory.ProjectiveResolution M) :
    IsMinimalProjectiveResolution P ↔ TauCeti.IsProjectiveCover (P.π.f 0).hom ∧
      ∀ n : ℕ, LinearMap.range (P.complex.d (n + 1) n).hom ≤
        Ring.jacobson A • (⊤ : Submodule A (P.complex.X n)) := Iff.rfl

/-- For any projective module `P`, `Module.jacobson A P = Ring.jacobson A • ⊤`. -/
theorem module_jacobson_eq_ring_jacobson_smul_top {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Projective A P] : Module.jacobson A P = Ring.jacobson A • (⊤ : Submodule A P) := by
  refine le_antisymm ?_ (Ring.jacobson_smul_top_le A P)
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective A P›; intro x hx
  rw [(LinearMap.id_apply x).symm.trans (LinearMap.congr_fun hs x).symm, LinearMap.comp_apply,
    Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem_smul ?_ trivial
  simpa using Module.map_jacobson_le (Finsupp.lapply p ∘ₗ s) (Submodule.mem_map_of_mem hx)

/-- Minimality for resolutions with f.g. terms is `P.π.f 0` cover plus superfluous images. -/
theorem isMinimalProjectiveResolution_iff_isSuperfluous [Small.{v} A] {M : ModuleCat.{v} A}
    (P : CategoryTheory.ProjectiveResolution M) [∀ n, Module.Finite A (P.complex.X n)] :
    IsMinimalProjectiveResolution P ↔ TauCeti.IsProjectiveCover (P.π.f 0).hom ∧
      ∀ n : ℕ, TauCeti.IsSuperfluous (LinearMap.range (P.complex.d (n + 1) n).hom) := by
  refine ⟨fun ⟨h0, hd⟩ ↦ ⟨h0, fun n ↦ TauCeti.isSuperfluous_of_le_jacobson
      ((hd n).trans (Ring.jacobson_smul_top_le A _))⟩, fun ⟨h0, hd⟩ ↦ ⟨h0, fun n ↦ ?_⟩⟩
  have := P.projective n; have _ : Module.Projective A (P.complex.X n) := inferInstance
  rw [← module_jacobson_eq_ring_jacobson_smul_top (A := A) (P := P.complex.X n)]
  exact (hd n).le_jacobson

/-- Over a commutative ring, a minimal projective resolution has minimal underlying complex. -/
theorem IsMinimalProjectiveResolution.isMinimal {R : Type u} [CommRing R] {M : ModuleCat.{v} R}
    {P : CategoryTheory.ProjectiveResolution M} (hP : IsMinimalProjectiveResolution P) :
    P.complex.IsMinimal :=
  ChainComplex.isMinimal_iff_range_d_succ_le.mpr hP.2

/-- Over commutative `v`-small `R`, f.g. `X 0` equates minimality with `P.complex.IsMinimal`. -/
theorem isMinimalProjectiveResolution_iff_isMinimal {R : Type u} [CommRing R] [Small.{v} R]
    {M : ModuleCat.{v} R} (P : CategoryTheory.ProjectiveResolution M)
    [Module.Finite R (P.complex.X 0)] :
    IsMinimalProjectiveResolution P ↔ P.complex.IsMinimal := by
  refine ⟨IsMinimalProjectiveResolution.isMinimal, fun hmin ↦ ?_⟩
  have hd := ChainComplex.isMinimal_iff_range_d_succ_le.mp hmin; have := P.projective 0
  have hker : LinearMap.ker (P.π.f 0).hom = LinearMap.range (P.complex.d 1 0).hom :=
    (CategoryTheory.ProjectiveResolution.exact₀ P).moduleCat_range_eq_ker.symm
  exact ⟨⟨inferInstance, (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance,
    hker ▸ TauCeti.isSuperfluous_of_le_jacobson ((hd 0).trans (Ring.jacobson_smul_top_le R _))⟩, hd⟩

private structure MinChainNode where
  (tgt P : ModuleCat.{v} A) (finP : Module.Finite A P) (projP : Module.Projective A P)
  (f : P ⟶ tgt) (cover : TauCeti.IsProjectiveCover f.hom)
  (finK : Module.Finite A (LinearMap.ker f.hom))

private noncomputable def mkMinChainNode [TauCeti.IsSemiperfectRing A] [IsNoetherianRing A]
    [Small.{v} A] (tgt : ModuleCat.{v} A) [Module.Finite A tgt] : MinChainNode (A := A) :=
  let cov := exists_isProjectiveCover_sameUniv_of_isSemiperfectRing_finite (A := A) tgt
  let _ : AddCommGroup cov.choose := cov.choose_spec.choose
  let _ : Module A cov.choose := cov.choose_spec.choose_spec.choose
  let hf := cov.choose_spec.choose_spec.choose_spec.choose_spec
  have _ : Module.Finite A (ModuleCat.of A cov.choose) := hf.2
  let f : ModuleCat.of A cov.choose ⟶ tgt :=
    ModuleCat.ofHom cov.choose_spec.choose_spec.choose_spec.choose
  { tgt, P := ModuleCat.of A cov.choose, finP := hf.2, projP := hf.1.projective, f, cover := hf.1,
    finK := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.ker f.hom)) }

/-- **Existence of minimal projective resolutions** over `v`-small semiperfect Noetherian rings. -/
theorem exists_isMinimalProjectiveResolution_of_isSemiperfectRing_of_isNoetherianRing
    [TauCeti.IsSemiperfectRing A] [IsNoetherianRing A] [Small.{v} A] (M : ModuleCat.{v} A)
    [Module.Finite A M] :
    ∃ P : CategoryTheory.ProjectiveResolution M,
      IsMinimalProjectiveResolution P ∧ ∀ n : ℕ, Module.Finite A (P.complex.X n) := by
  let p : ℕ → MinChainNode (A := A) := Nat.rec (mkMinChainNode M) fun _ acc ↦
    have _ := acc.finK; mkMinChainNode (ModuleCat.of A (LinearMap.ker acc.f.hom))
  let X : ℕ → ModuleCat.{v} A := fun n ↦ (p n).P
  let d : (n : ℕ) → X (n + 1) ⟶ X n := fun n ↦
    ModuleCat.homEquiv.symm ((LinearMap.ker (p n).f.hom).subtype ∘ₗ (p (n + 1)).f.hom)
  have hd_comp (n : ℕ) : d (n + 1) ≫ d n = 0 := by
    ext x; exact (congrArg (LinearMap.ker (p n).f.hom).subtype
      (LinearMap.mem_ker.mp ((p (n + 2)).f.hom x).2)).trans (map_zero _)
  let K := ChainComplex.of X d hd_comp; let f₀ : X 0 ⟶ M := (p 0).f
  have hfd₀ : d 0 ≫ f₀ = 0 := by ext x; exact ((p 1).f.hom x).2
  let π := (ChainComplex.toSingle₀Equiv K M).symm ⟨f₀, hfd₀⟩
  have hrange (n : ℕ) : LinearMap.range (d n).hom = LinearMap.ker (p n).f.hom :=
    Submodule.ext fun y ↦ ⟨by rintro ⟨x, rfl⟩; exact Subtype.prop _, fun hy ↦
      let ⟨x, hx⟩ := (p (n + 1)).cover.surjective ⟨y, hy⟩; ⟨x, congrArg Subtype.val hx⟩⟩
  have hproj (n : ℕ) : Projective (K.X n) :=
    have _ := (p n).projP; ModuleCat.projective_of_categoryTheory_projective (X n)
  have _ : Epi f₀ := (ModuleCat.epi_iff_surjective f₀).mpr (p 0).cover.surjective
  have hqi : QuasiIso π := ChainComplex.quasiIso_toSingle₀Equiv_symm K f₀
    (by rw [show K.d 1 0 = d 0 from ChainComplex.of_d X d 0]; exact hfd₀)
    (ChainComplex.of_exact_d_one_zero X d hd_comp f₀ hfd₀
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (hrange 0)))
    (fun n ↦ ChainComplex.of_exactAt_succ X d hd_comp n
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
        ((hrange (n + 1)).trans (by ext x; exact ZeroMemClass.coe_eq_zero.symm))))
  let P : CategoryTheory.ProjectiveResolution M := ⟨K, hproj, π, hqi⟩
  refine ⟨P, ⟨congrArg ModuleCat.Hom.hom (ChainComplex.toSingle₀Equiv_symm_apply_f_zero
      (C := K) (X := M) f₀ hfd₀) ▸ (p 0).cover, fun n ↦ ?_⟩, fun n ↦ (p n).finP⟩
  rw [show (P.complex.d (n + 1) n).hom = (d n).hom from
      congrArg ModuleCat.Hom.hom (ChainComplex.of_d X d n),
    hrange n, ← module_jacobson_eq_ring_jacobson_smul_top (A := A) (P := (p n).P)]
  exact (p n).cover.isSuperfluous_ker.le_jacobson

/-- Over any `v`-small left Artinian ring `A`, f.g. modules admit f.g. minimal resolutions. -/
theorem exists_isMinimalProjectiveResolution_of_isArtinianRing [IsArtinianRing A] [Small.{v} A]
    (M : ModuleCat.{v} A) [Module.Finite A M] :
    ∃ P : CategoryTheory.ProjectiveResolution M,
      IsMinimalProjectiveResolution P ∧ ∀ n : ℕ, Module.Finite A (P.complex.X n) :=
  exists_isMinimalProjectiveResolution_of_isSemiperfectRing_of_isNoetherianRing M

/-- Over `v`-small `A` finite over left Artinian `K`, f.g. modules have minimal resolutions. -/
theorem exists_isMinimalProjectiveResolution_of_module_finite {K : Type*} [Ring K]
    [IsArtinianRing K] [Module K A] [IsScalarTower K A A] [Module.Finite K A] [Small.{v} A]
    (M : ModuleCat.{v} A) [Module.Finite A M] :
    ∃ P : CategoryTheory.ProjectiveResolution M,
      IsMinimalProjectiveResolution P ∧ ∀ n : ℕ, Module.Finite A (P.complex.X n) :=
  have _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  exists_isMinimalProjectiveResolution_of_isArtinianRing M

private theorem chainComplex_sub_mem_of_homotopy {M N : ModuleCat.{v} A}
    {P : CategoryTheory.ProjectiveResolution M} {Q : CategoryTheory.ProjectiveResolution N}
    (hP : IsMinimalProjectiveResolution P) (hQ : IsMinimalProjectiveResolution Q)
    {f g : P.complex ⟶ Q.complex} (h : Homotopy f g) (i : ℕ) (x : P.complex.X i) :
    (f.f i).hom x - (g.f i).hom x ∈ Ring.jacobson A • (⊤ : Submodule A (Q.complex.X i)) := by
  let c := ComplexShape.down ℕ
  have hle {M' : ModuleCat.{v} A} {R : CategoryTheory.ProjectiveResolution M'}
      (hR : IsMinimalProjectiveResolution R) (a b : ℕ) :
      LinearMap.range (R.complex.d a b).hom ≤ Ring.jacobson A • (⊤ : Submodule A (R.complex.X b)) :=
    if hab : c.Rel a b then by obtain rfl := hab; exact hR.2 b
    else by rw [R.complex.shape a b hab]; simp
  have he := congrArg (fun a : P.complex.X i ⟶ Q.complex.X i ↦ a.hom x) (h.comm i)
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, ModuleCat.hom_add,
    ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at he
  rw [he, add_sub_cancel_right]
  exact Submodule.add_mem _ (Submodule.smul_top_le_comap_smul_top (Ring.jacobson A)
      (h.hom (c.next i) i).hom (hle hP i (c.next i) (LinearMap.mem_range_self _ x)))
    (hle hQ (c.prev i) i (LinearMap.mem_range_self _ _))

/-- **Noncommutative rigidity**: over left Noetherian `A`, a f.g. self-map ~ `𝟙` is an iso. -/
theorem isMinimalProjectiveResolution_isIso_of_homotopy_id [IsNoetherianRing A]
    {M : ModuleCat.{v} A} {P : CategoryTheory.ProjectiveResolution M}
    (hP : IsMinimalProjectiveResolution P) [∀ n : ℕ, Module.Finite A (P.complex.X n)]
    {f : P.complex ⟶ P.complex} (h : Homotopy f (𝟙 P.complex)) : IsIso f := by
  have hsurj (i : ℕ) : Function.Surjective (f.f i).hom := by
    let J := Ring.jacobson A • (⊤ : Submodule A (P.complex.X i))
    have hJ : TauCeti.IsSuperfluous J.mkQ.ker := by
      rw [Submodule.ker_mkQ]
      exact TauCeti.isSuperfluous_of_le_jacobson (Ring.jacobson_smul_top_le A _)
    refine hJ.surjective_of_surjective_comp fun y ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J y
    exact ⟨x, (Submodule.Quotient.eq _).2
      (by simpa using chainComplex_sub_mem_of_homotopy hP hP h i x)⟩
  have (i : ℕ) : IsIso (f.f i) := (ConcreteCategory.isIso_iff_bijective _).2
    (IsNoetherian.bijective_of_surjective_endomorphism (f.f i).hom (hsurj i))
  exact HomologicalComplex.Hom.isIso_of_components f

/-- **Essential uniqueness of minimal projective resolutions** over any left Noetherian ring `A`. -/
theorem isMinimalProjectiveResolution_unique [IsNoetherianRing A] {M : ModuleCat.{v} A}
    (P Q : CategoryTheory.ProjectiveResolution M) (hP : IsMinimalProjectiveResolution P)
    (hQ : IsMinimalProjectiveResolution Q) [∀ n : ℕ, Module.Finite A (P.complex.X n)]
    [∀ n : ℕ, Module.Finite A (Q.complex.X n)] :
    ∃ e : P.complex ≅ Q.complex, e.hom = (P.homotopyEquiv Q).hom ∧ e.inv ≫ P.π = Q.π := by
  let he := P.homotopyEquiv Q
  have _ := isMinimalProjectiveResolution_isIso_of_homotopy_id hP he.homotopyHomInvId
  have _ := isMinimalProjectiveResolution_isIso_of_homotopy_id hQ he.homotopyInvHomId
  have _ : Mono he.hom := mono_of_mono he.hom he.inv
  have _ : IsSplitEpi he.hom :=
    IsSplitEpi.mk' { section_ := inv (he.inv ≫ he.hom) ≫ he.inv, id := by simp }
  have _ : IsIso he.hom := isIso_of_mono_of_isSplitEpi he.hom
  exact ⟨asIso he.hom, rfl,
    by rw [asIso_inv, IsIso.inv_comp_eq]; exact (P.homotopyEquiv_hom_π Q).symm⟩

end MinimalResolutions

end ProjectiveCoversAndResolutions

/-! ### Part 3: Frobenius exact categories, Schanuel's lemma, and Heller triangulation -/

section FrobeniusAndHeller

universe u v w w₁ w₂

section FrobeniusCategories

private theorem isQuasiFrobenius_of_isNoetherianRing_of_isLeftSelfInjective {R : Type u} [Ring R]
    [IsNoetherianRing R] [Ring.IsLeftSelfInjective R] : Ring.IsQuasiFrobenius R := by
  let IsEss (I : Ideal R) : Prop := ∀ J : Ideal R, Disjoint I J → J = ⊥
  let lAnn (x : R) : Ideal R := Ring.leftAnnihilator ({x} : Set R)
  have hbaer_sec (I : Ideal R) (x : R) (hd : Disjoint (lAnn x) I) :
      ∃ y : R, ∀ b ∈ I, (b * x) * y = b := by
    let e := LinearEquiv.ofInjective ((LinearMap.mulRight R x).domRestrict I)
      ((injective_iff_map_eq_zero _).2 fun b hb ↦ Subtype.ext (Ideal.mem_bot.mp
        (disjoint_iff.mp hd ▸ (⟨Ring.mem_leftAnnihilator.mpr fun _ h ↦ h ▸ hb, b.2⟩ :
          (b : R) ∈ lAnn x ⊓ I))))
    obtain ⟨h, hh⟩ := Ring.IsLeftSelfInjective.baer_self
      (LinearMap.range ((LinearMap.mulRight R x).domRestrict I)) (I.subtype ∘ₗ e.symm.toLinearMap)
    refine ⟨h 1, fun b hb ↦ ?_⟩
    have hh0 := hh (b * x) ⟨⟨b, hb⟩, rfl⟩
    rw [← show e ⟨b, hb⟩ = ⟨b * x, ⟨⟨b, hb⟩, rfl⟩⟩ from rfl, LinearMap.comp_apply,
      LinearEquiv.coe_coe, e.symm_apply_apply] at hh0
    rw [← smul_eq_mul, ← h.map_smul, smul_eq_mul, mul_one]; exact hh0
  have hbaer (a : R) : ∃ y : R, IsEss (lAnn (a - a * y * a)) := by
    let A := lAnn a
    obtain ⟨B, hBS, hBmax⟩ := zorn_le₀ {B : Ideal R | Disjoint A B} fun c hcS hch ↦ by
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨⊥, disjoint_bot_right, fun _ h ↦ h.elim⟩
      · refine ⟨sSup c, disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxA, hxc⟩ ↦ ?_),
          fun _ ↦ le_sSup⟩
        obtain ⟨K, hKc, hxK⟩ := (Submodule.mem_sSup_of_directed hne hch.directedOn).mp hxc
        exact Ideal.mem_bot.mp (disjoint_iff.mp (hcS hKc) ▸ (⟨hxA, hxK⟩ : x ∈ A ⊓ K))
    have hAB_ess : IsEss (A ⊔ B) := fun J hJ ↦ by
      have hdisj : Disjoint A (B ⊔ J) := disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x
        ⟨hxA, hxbj⟩ ↦ by
        obtain ⟨b, hb, j, hj, rfl⟩ := Submodule.mem_sup.mp hxbj
        have hj0 : j = 0 := Ideal.mem_bot.mp (disjoint_iff.mp hJ ▸ ⟨by
          simpa using Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb),
          hj⟩)
        subst hj0; rw [add_zero] at hxA ⊢
        exact Ideal.mem_bot.mp (disjoint_iff.mp hBS ▸ (⟨hxA, hb⟩ : b ∈ A ⊓ B)))
      exact le_bot_iff.mp (disjoint_iff.mp hJ ▸ le_inf
        ((le_sup_right.trans (hBmax hdisj le_sup_left)).trans le_sup_right) le_rfl)
    obtain ⟨y, hy⟩ := hbaer_sec B a hBS
    refine ⟨y, fun J hJ ↦ hAB_ess J (hJ.mono_left (sup_le ?_ ?_))⟩
    · intro c hc; rw [Ring.mem_leftAnnihilator] at hc ⊢; rintro _ rfl
      rw [show c * (a - a * y * a) = c * a - (c * a) * y * a by noncomm_ring, hc a rfl]; simp
    · intro b hb; rw [Ring.mem_leftAnnihilator]; rintro _ rfl
      rw [show b * (a - a * y * a) = b * a - (b * a * y) * a by noncomm_ring, hy b hb, sub_self]
  have hEss_jac {z : R} (hz : IsEss (lAnn z)) : z ∈ Ring.jacobson R := by
    have hrinv (r : R) : ∃ v : R, (1 + z * r) * v = 1 := by
      obtain ⟨y, hy⟩ := hbaer_sec ⊤ (1 + z * r) (disjoint_top.mpr (hz _ (disjoint_iff.mpr
        ((Submodule.eq_bot_iff _).mpr fun u ⟨hu1, hu2⟩ ↦ by
          rw [show u = u * (1 + z * r) - u * z * r by noncomm_ring,
            Ring.mem_leftAnnihilator.mp hu2 _ rfl, Ring.mem_leftAnnihilator.mp hu1 _ rfl]; simp))))
      exact ⟨y, by simpa using hy 1 trivial⟩
    refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mpr fun r ↦ ?_
    obtain ⟨v, hv⟩ := hrinv r; obtain ⟨w, hw⟩ := hrinv (-r * v)
    rw [show 1 + z * (-r * v) = v by
      rw [show 1 + z * (-r * v) = 1 - (1 + z * r) * v + v by noncomm_ring, hv, sub_self, zero_add]]
      at hw
    exact ⟨⟨1 + z * r, v, hv, (show w = 1 + z * r by
      rw [show w = ((1 + z * r) * v) * w by rw [hv, one_mul], mul_assoc, hw, mul_one]) ▸ hw⟩, rfl⟩
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
    rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_isNoetherianRing]
    refine ⟨Ring.isVonNeumannRegular_iff.mpr fun x ↦ ?_,
      isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨y, hy⟩ := hbaer a
    have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hEss_jac hy)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0; exact ⟨Ideal.Quotient.mk _ y, h0.symm⟩
  have hJ_ess {z : R} (hz : z ∈ Ring.jacobson R) : IsEss (lAnn z) := by
    obtain ⟨y, hy⟩ := hbaer z
    obtain ⟨u, hu⟩ := TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hz (-y)
    refine (show lAnn (z - z * y * z) = lAnn z from Submodule.ext fun r ↦ ?_) ▸ hy
    simp only [lAnn, Ring.mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq]
    refine ⟨fun hr ↦ ?_, fun hr ↦ by rw [show r * (z - z * y * z) = r * z * (1 - y * z) by
      noncomm_ring, hr, zero_mul]⟩
    simpa using congrArg (· * ((u⁻¹ : Rˣ) : R)) (show r * z * (u : R) = 0 by
      rw [hu, show r * z * (1 + -y * z) = r * (z - z * y * z) by noncomm_ring]; exact hr)
  let J := Ring.jacobson R
  let L : ℕ →o Ideal R := ⟨fun k ↦ Ring.leftAnnihilator ((J ^ k : Ideal R) : Set R),
    fun _ _ hmn ↦ Ring.leftAnnihilator_anti (Ideal.pow_le_pow_right hmn)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance L; let m := n + 1
  have hnil : J ^ m = ⊥ := by
    by_contra hne; obtain ⟨z, hz, _⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨_, ⟨y, ⟨z₀, hz₀, hyz₀⟩, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
      {I | ∃ y : R, (∃ z ∈ J ^ m, y * z ≠ 0) ∧ I = lAnn y} ⟨_, 1, ⟨z, hz, by simpa⟩, rfl⟩
    have hyJ : ∀ a ∈ J, ∀ w ∈ J ^ m, (y * a) * w = 0 := fun a ha w hw ↦ by
      have hndisj : ¬ Disjoint (lAnn a) (Ideal.span ({y} : Set R)) := fun hd ↦
        ((Submodule.ne_bot_iff _).mpr ⟨y, Ideal.mem_span_singleton_self y, fun h ↦ by simp_all⟩)
          (hJ_ess ha _ hd)
      rw [disjoint_iff, Submodule.eq_bot_iff] at hndisj; push Not at hndisj
      obtain ⟨_, ⟨hxa, hxy⟩, hx0⟩ := hndisj; obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hxy
      have hrmem : r ∈ lAnn (y * a) := Ring.mem_leftAnnihilator.mpr
        fun _ h ↦ h ▸ by rw [← mul_assoc]; exact Ring.mem_leftAnnihilator.mp hxa a rfl
      have hlt : lAnn y < lAnn (y * a) := lt_of_le_of_ne
        (fun s hs ↦ Ring.mem_leftAnnihilator.mpr fun _ h ↦ h ▸ by
          rw [← mul_assoc, Ring.mem_leftAnnihilator.mp hs y rfl, zero_mul])
        fun heq ↦ hx0 (Ring.mem_leftAnnihilator.mp (heq ▸ hrmem) y rfl)
      by_contra hnw; exact hmax _ ⟨y * a, ⟨w, hw, hnw⟩, rfl⟩ hlt
    have hyL : y ∈ L (m + 1) := by
      change y ∈ Ring.leftAnnihilator ((J ^ (m + 1) : Ideal R) : Set R)
      rw [Ring.mem_leftAnnihilator]; intro t ht; change t ∈ (J : Submodule R R) ^ (m + 1) at ht
      rw [Submodule.pow_succ' (J : Submodule R R) (Nat.succ_ne_zero n)] at ht
      exact Submodule.mul_induction_on ht (fun a ha w hw ↦ by simpa [mul_assoc] using hyJ a ha w hw)
        (fun _ _ ha hb ↦ by rw [mul_add, ha, hb, add_zero])
    exact hyz₀ (Ring.mem_leftAnnihilator.mp (((hn m (Nat.le_succ n)).symm.trans
      (hn (m + 1) (Nat.le_succ_of_le (Nat.le_succ n)))).symm ▸ hyL : y ∈ L m) z₀ hz₀)
  have _ : IsSemiprimaryRing R := ⟨hss, ⟨m, hnil⟩⟩
  have _ : IsArtinianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp inferInstance
  exact Ring.IsQuasiFrobenius.of_isArtinianRing_of_isLeftSelfInjective

private theorem fgModuleCat_exists_mono_free {A : Type u} [Ring A] [Ring.IsQuasiFrobenius A]
    [Small.{v} A] (X : FGModuleCat.{v} A) :
    ∃ (F : FGModuleCat.{v} A) (ι : X ⟶ F), Module.Free A F ∧ Mono ι := by
  have : Module.Finite A X.obj := (ModuleCat.isFG_iff X.obj).mp X.property
  obtain ⟨n, f, hf⟩ := Ring.exists_injective_linearMap_fin_pi (R := A) X.obj
  let e := Shrink.linearEquiv.{v} A (Fin n → A)
  exact ⟨FGModuleCat.of A (Shrink.{v} (Fin n → A)), FGModuleCat.ofHom (e.symm.toLinearMap ∘ₗ f),
    .of_equiv e.symm, ConcreteCategory.mono_of_injective _ (e.symm.injective.comp hf)⟩

/-- Over any quasi-Frobenius ring `A` (`v`-small), `FGModuleCat.{v} A` has enough injectives. -/
theorem fgModuleCat_enoughInjectives_of_isQuasiFrobenius {A : Type u} [Ring A]
    [Ring.IsQuasiFrobenius A] [Small.{v} A] : EnoughInjectives (FGModuleCat.{v} A) where
  presentation X := by
    obtain ⟨F, ι, _, _⟩ := fgModuleCat_exists_mono_free X
    have _ := FGModuleCat.projective_of_free A F
    exact ⟨⟨F, FGModuleCat.injective_of_projective_of_moduleInjective_self
      Ring.IsLeftSelfInjective.moduleInjective_self F, ι, inferInstance⟩⟩

/-- Over any quasi-Frobenius ring `A`, projective and injective match in `FGModuleCat.{v} A`. -/
theorem fgModuleCat_projective_iff_injective_of_isQuasiFrobenius {A : Type u} [Ring A]
    [Ring.IsQuasiFrobenius A] [Small.{v} A] (X : FGModuleCat.{v} A) :
    Projective X ↔ Injective X := by
  refine ⟨fun _ ↦ FGModuleCat.injective_of_projective_of_moduleInjective_self
    Ring.IsLeftSelfInjective.moduleInjective_self X, fun _ ↦ ?_⟩
  obtain ⟨F, ι, _, _⟩ := fgModuleCat_exists_mono_free X
  have _ := FGModuleCat.projective_of_free A F
  exact Retract.projective ⟨ι, Injective.factorThru (𝟙 X) ι, Injective.comp_factorThru _ _⟩

/-- Over any quasi-Frobenius ring `A`, `FGModuleCat.{v} A` is a Frobenius exact category. -/
theorem fgModuleCat_abelian_isFrobenius_of_isQuasiFrobenius {A : Type u} [Ring A]
    [Ring.IsQuasiFrobenius A] [Small.{v} A] :
    (TauCeti.ExactStructure.abelian (FGModuleCat.{v} A)).IsFrobenius :=
  have _ : EnoughInjectives (FGModuleCat.{v} A) := fgModuleCat_enoughInjectives_of_isQuasiFrobenius
  { enoughProjectives := TauCeti.ExactStructure.abelian_enoughProjectives
    enoughInjectives := TauCeti.ExactStructure.abelian_enoughInjectives
    projective_iff_injective := fun X ↦ by
      rw [TauCeti.ExactStructure.abelian_isProjective_iff,
        TauCeti.ExactStructure.abelian_isInjective_iff]
      exact fgModuleCat_projective_iff_injective_of_isQuasiFrobenius X }

/-- Over any left Noetherian left self-injective ring `A`, `FGModuleCat.{v} A` is Frobenius. -/
theorem fgModuleCat_abelian_isFrobenius_of_isNoetherian_selfInjective {A : Type u} [Ring A]
    [IsNoetherianRing A] [Ring.IsLeftSelfInjective A] [Small.{v} A] :
    (TauCeti.ExactStructure.abelian (FGModuleCat.{v} A)).IsFrobenius :=
  have _ := isQuasiFrobenius_of_isNoetherianRing_of_isLeftSelfInjective (R := A)
  fgModuleCat_abelian_isFrobenius_of_isQuasiFrobenius

/-- Over a finite-dimensional self-injective algebra `A`, `FGModuleCat.{v} A` is Frobenius. -/
theorem fgModuleCat_abelian_isFrobenius_of_finiteDimensional {k : Type w} [Field k] {A : Type u}
    [Ring A] [Algebra k A] [FiniteDimensional k A] [IsNoetherianRing A] [Small.{v} A]
    (hl : Module.Injective A A) (hr : Module.Injective Aᵐᵒᵖ A) :
    (TauCeti.ExactStructure.abelian (FGModuleCat.{v} A)).IsFrobenius :=
  FGModuleCat.abelian_isFrobenius k hl hr

/-- Over any quasi-Frobenius ring `A` (`v`-small), `ModuleCat.{v} A` is Frobenius. -/
theorem moduleCat_abelian_isFrobenius_of_isQuasiFrobenius {A : Type u} [Ring A]
    [Ring.IsQuasiFrobenius A] [Small.{v} A] :
    (TauCeti.ExactStructure.abelian (ModuleCat.{v} A)).IsFrobenius :=
  ModuleCat.abelian_isFrobenius_of_isQuasiFrobenius A

/-- Over any left Noetherian left self-injective ring `A`, `ModuleCat.{v} A` is Frobenius. -/
theorem moduleCat_abelian_isFrobenius_of_isNoetherian_selfInjective {A : Type u} [Ring A]
    [IsNoetherianRing A] [Ring.IsLeftSelfInjective A] [Small.{v} A] :
    (TauCeti.ExactStructure.abelian (ModuleCat.{v} A)).IsFrobenius :=
  have _ := isQuasiFrobenius_of_isNoetherianRing_of_isLeftSelfInjective (R := A)
  moduleCat_abelian_isFrobenius_of_isQuasiFrobenius

/-- Over any finite-dimensional Frobenius algebra `A` over `k`, `ModuleCat.{v} A` is Frobenius. -/
theorem moduleCat_abelian_isFrobenius_of_isFrobeniusFunctional {k : Type w} [Field k] {A : Type u}
    [Ring A] [Algebra k A] [FiniteDimensional k A] [Small.{v} A] {φ : A →ₗ[k] k}
    (hφ : φ.IsFrobeniusFunctional) :
    (TauCeti.ExactStructure.abelian (ModuleCat.{v} A)).IsFrobenius :=
  have _ := hφ.isQuasiFrobenius; moduleCat_abelian_isFrobenius_of_isQuasiFrobenius

end FrobeniusCategories

section StableCategoryCharacterization

/-- **Characterization of the projective stable category** of a Frobenius exact category. -/
theorem frobenius_projectiveStableCategory_characterization {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) {X Y : C} (f : X ⟶ Y) :
    (E.projectiveStableFunctor.map f = 0 ↔ E.isProjective.FactorsThrough f) ∧
      (E.projectiveStableFunctor.map f = 0 ↔ E.isInjective.FactorsThrough f) ∧
      (E.projectiveStableFunctor.map f = 0 ↔ E.projectiveInjective.FactorsThrough f) ∧
      (IsZero (E.projectiveStableFunctor.obj X) ↔ E.isProjective X) ∧
      (IsZero (E.projectiveStableFunctor.obj X) ↔ E.isInjective X) ∧
      (IsZero (E.projectiveStableFunctor.obj X) ↔ E.projectiveInjective X) := by
  have hpi : E.projectiveStableFunctor.map f = 0 ↔ E.projectiveInjective.FactorsThrough f :=
    hE.projectiveStableFunctor_map_eq_zero_iff
  exact ⟨E.projectiveStableFunctor_map_eq_zero_iff,
    by simpa [hE.projectiveInjective_eq_isInjective] using hpi, hpi,
    E.isZero_projectiveStableFunctor_obj_iff X,
    hE.isZero_projectiveStableFunctor_obj_iff_isInjective X,
    hE.isZero_projectiveStableFunctor_obj_iff X⟩

/-- **Abelian Frobenius stable category characterization**. -/
theorem abelian_frobenius_projectiveStableCategory_characterization {C : Type u} [Category.{v} C]
    [Abelian C] (hE : (TauCeti.ExactStructure.abelian C).IsFrobenius) {X Y : C} (f : X ⟶ Y) :
    let E := TauCeti.ExactStructure.abelian C
    (E.projectiveStableFunctor.map f = 0 ↔
        ∃ (P : C) (_ : Projective P) (a : X ⟶ P) (b : P ⟶ Y), a ≫ b = f) ∧
      (E.projectiveStableFunctor.map f = 0 ↔
        ∃ (I : C) (_ : Injective I) (a : X ⟶ I) (b : I ⟶ Y), a ≫ b = f) ∧
      (IsZero (E.projectiveStableFunctor.obj X) ↔ Projective X) ∧
      (IsZero (E.projectiveStableFunctor.obj X) ↔ Injective X) := by
  intro E; obtain ⟨hp, hi, _, hzp, hzi, _⟩ :=
    frobenius_projectiveStableCategory_characterization hE f
  refine ⟨hp.trans ?_, hi.trans ?_, hzp.trans (TauCeti.ExactStructure.abelian_isProjective_iff X),
    hzi.trans (TauCeti.ExactStructure.abelian_isInjective_iff X)⟩ <;>
    simp only [ObjectProperty.factorsThrough_iff, TauCeti.ExactStructure.abelian_isProjective_iff,
      TauCeti.ExactStructure.abelian_isInjective_iff] <;>
    exact ⟨fun ⟨Q, hQ, a, b, hab⟩ ↦ ⟨Q, hQ, a, b, hab.symm⟩,
      fun ⟨Q, hQ, a, b, hab⟩ ↦ ⟨Q, hQ, a, b, hab.symm⟩⟩

end StableCategoryCharacterization

section SchanuelAndDualSchanuel

/-- **Primal Schanuel's lemma (module form)**: `(ker f × Q) ≃ₗ[R] (P × ker g)`. -/
theorem schanuel_linearEquiv_of_surjective {R : Type u} [Ring R] {M P Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Projective R P] [Module.Projective R Q] {f : P →ₗ[R] M} {g : Q →ₗ[R] M}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Nonempty ((LinearMap.ker f × Q) ≃ₗ[R] (P × LinearMap.ker g)) := by
  obtain ⟨e, he⟩ := TauCeti.exists_linearEquiv_comp_fst_eq_comp_snd_comp (a := f) (b := g)
    ((LinearMap.range_eq_top.mpr hf).trans (LinearMap.range_eq_top.mpr hg).symm)
  let K₁ := LinearMap.ker (f ∘ₗ LinearMap.fst R P Q)
  let K₂ := LinearMap.ker (g ∘ₗ LinearMap.snd R P Q)
  have hmap : K₁.map e.toLinearMap = K₂ := Submodule.ext fun ⟨p', q'⟩ ↦ by
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, K₁, K₂]
    exact ⟨by rintro ⟨⟨p, q⟩, hp, hpq⟩; simpa [hpq] using
        (LinearMap.congr_fun he (p, q)).symm.trans hp,
      fun hq' ↦ ⟨e.symm (p', q'), (LinearMap.congr_fun he (e.symm (p', q'))).trans
        (by simpa using hq'), e.apply_symm_apply _⟩⟩
  let e₁ : K₁ ≃ₗ[R] (LinearMap.ker f × Q) :=
    { toFun := fun x ↦ (⟨x.1.1, x.2⟩, x.1.2), invFun := fun y ↦ ⟨(y.1.1, y.2), y.1.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e₂ : K₂ ≃ₗ[R] (P × LinearMap.ker g) :=
    { toFun := fun x ↦ (x.1.1, ⟨x.1.2, x.2⟩), invFun := fun y ↦ ⟨(y.1, y.2.1), y.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨e₁.symm.trans ((e.ofSubmodules K₁ K₂ hmap).trans e₂)⟩

/-- **Dual Schanuel's lemma (module form)**: `((I ⧸ range i) × J) ≃ₗ[R] (I × (J ⧸ range j))`. -/
theorem dual_schanuel_linearEquiv_of_injective {R : Type u} [Ring R] {M : Type*} {I : Type w₁}
    {J : Type w₂} [Small.{w₁} R] [Small.{w₂} R] [AddCommGroup M] [Module R M] [AddCommGroup I]
    [Module R I] [AddCommGroup J] [Module R J] [Module.Injective R I] [Module.Injective R J]
    {i : M →ₗ[R] I} {j : M →ₗ[R] J} (hi : Function.Injective i) (hj : Function.Injective j) :
    Nonempty (((I ⧸ LinearMap.range i) × J) ≃ₗ[R] (I × (J ⧸ LinearMap.range j))) := by
  obtain ⟨α, hα⟩ := Module.Injective.extension_property R J M I i hi j
  obtain ⟨β, hβ⟩ := Module.Injective.extension_property R I M J j hj i
  have ha (m : M) : α (i m) = j m := LinearMap.congr_fun hα m
  have hb (m : M) : β (j m) = i m := LinearMap.congr_fun hβ m
  let fwdL := (LinearMap.range i).liftQ
    (LinearMap.prod (LinearMap.id - β ∘ₗ α) ((LinearMap.range j).mkQ ∘ₗ α)) fun _ ⟨m, hm⟩ ↦ by
      subst hm; exact Prod.ext (by simp [ha m, hb m])
        ((Submodule.Quotient.mk_eq_zero _).mpr ⟨m, (ha m).symm⟩)
  let bwdR := (LinearMap.range j).liftQ
    (LinearMap.prod ((LinearMap.range i).mkQ ∘ₗ β) (LinearMap.id - α ∘ₗ β)) fun _ ⟨m, hm⟩ ↦ by
      subst hm; exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨m, (hb m).symm⟩)
        (by simp [hb m, ha m])
  let fwd := fwdL.coprod (LinearMap.prod (-β) (LinearMap.range j).mkQ)
  let bwd := (LinearMap.prod (LinearMap.range i).mkQ (-α)).coprod bwdR
  refine ⟨LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun ⟨u, v⟩ ↦ by
    obtain ⟨w, rfl⟩ := (LinearMap.range j).mkQ_surjective v
    ext <;> simp [fwd, fwdL, bwd, bwdR] <;> abel) (LinearMap.ext fun ⟨x, y⟩ ↦ by
    obtain ⟨z, rfl⟩ := (LinearMap.range i).mkQ_surjective x
    ext <;> simp [fwd, fwdL, bwd, bwdR] <;> abel)⟩

/-- **Primal and dual categorical Schanuel's lemmas** in a Frobenius exact category. -/
theorem frobenius_schanuel_of_conflation {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {E : TauCeti.ExactStructure C} (hE : E.IsFrobenius)
    {X : C} :
    (∀ {K₁ P₁ K₂ P₂ : C} {i₁ : K₁ ⟶ P₁} {p₁ : P₁ ⟶ X} {w₁ : i₁ ≫ p₁ = 0}
        {i₂ : K₂ ⟶ P₂} {p₂ : P₂ ⟶ X} {w₂ : i₂ ≫ p₂ = 0},
        E.Conflation (ShortComplex.mk i₁ p₁ w₁) → E.isProjective P₁ →
        E.Conflation (ShortComplex.mk i₂ p₂ w₂) → E.isProjective P₂ →
        Nonempty (K₁ ⊞ P₂ ≅ K₂ ⊞ P₁) ∧
          Nonempty (E.projectiveStableFunctor.obj K₁ ≅ E.projectiveStableFunctor.obj K₂)) ∧
      (∀ {I₁ C₁ I₂ C₂ : C} {i₁ : X ⟶ I₁} {p₁ : I₁ ⟶ C₁} {w₁ : i₁ ≫ p₁ = 0}
        {i₂ : X ⟶ I₂} {p₂ : I₂ ⟶ C₂} {w₂ : i₂ ≫ p₂ = 0},
        E.Conflation (ShortComplex.mk i₁ p₁ w₁) → E.isInjective I₁ →
        E.Conflation (ShortComplex.mk i₂ p₂ w₂) → E.isInjective I₂ →
        Nonempty (C₁ ⊞ I₂ ≅ C₂ ⊞ I₁) ∧
          Nonempty (E.projectiveStableFunctor.obj C₁ ≅ E.projectiveStableFunctor.obj C₂)) := by
  refine ⟨fun hc₁ hP₁ hc₂ hP₂ ↦ ?_, fun {I₁ C₁ I₂ C₂ i₁ p₁ w₁ i₂ p₂ w₂} hc₁ hI₁ hc₂ hI₂ ↦ ?_⟩
  · obtain ⟨iso⟩ := E.nonempty_iso_biprod_of_projective hc₁ hP₁ hc₂ hP₂
    exact ⟨⟨iso⟩, ⟨E.projectiveStableIsoBiprod hP₂ _ ≪≫ E.projectiveStableFunctor.mapIso
      (biprod.braiding _ _ ≪≫ iso ≪≫ biprod.braiding _ _) ≪≫
      (E.projectiveStableIsoBiprod hP₁ _).symm⟩⟩
  · obtain ⟨iso⟩ := E.op.nonempty_iso_biprod_of_projective
      ((E.op_conflation_op_iff (ShortComplex.mk i₁ p₁ w₁)).mpr hc₁)
      ((E.isInjective_iff_isProjective_op I₁).mp hI₁)
      ((E.op_conflation_op_iff (ShortComplex.mk i₂ p₂ w₂)).mpr hc₂)
      ((E.isInjective_iff_isProjective_op I₂).mp hI₂)
    have iso' : C₁ ⊞ I₂ ≅ C₂ ⊞ I₁ :=
      ((biprod.opIso C₁ I₂).trans iso |>.trans (biprod.opIso C₂ I₁).symm).unop.symm
    exact ⟨⟨iso'⟩, ⟨E.projectiveStableIsoBiprod ((hE.projective_iff_injective I₂).mpr hI₂) _ ≪≫
      E.projectiveStableFunctor.mapIso (biprod.braiding _ _ ≪≫ iso' ≪≫ biprod.braiding _ _) ≪≫
      (E.projectiveStableIsoBiprod ((hE.projective_iff_injective I₁).mpr hI₁) _).symm⟩⟩

end SchanuelAndDualSchanuel

section HellerTriangulation

/-- **Heller syzygy and cosyzygy**: `Ω⁻¹` and `Ω` are mutual quasi-inverse autoequivalences. -/
theorem hellerSyzygy_quasiInverse_autoequivalences {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) :
    hE.stableSuspensionEquivalence.functor = hE.stableSuspension ∧
      hE.stableSuspensionEquivalence.inverse = hE.enoughProjectives.stableLoop ∧
      hE.stableSuspension.IsEquivalence ∧ hE.enoughProjectives.stableLoop.IsEquivalence ∧
      Nonempty (hE.enoughProjectives.stableLoop ⋙ hE.stableSuspension ≅
        𝟭 E.ProjectiveStableCategory) ∧
      Nonempty (hE.stableSuspension ⋙ hE.enoughProjectives.stableLoop ≅
        𝟭 E.ProjectiveStableCategory) ∧
      (∀ {K P X : C} {i : K ⟶ P} {p : P ⟶ X} {w : i ≫ p = 0},
        E.Conflation (ShortComplex.mk i p w) → E.isProjective P →
        Nonempty (hE.enoughProjectives.stableLoop.obj (E.projectiveStableFunctor.obj X) ≅
          E.projectiveStableFunctor.obj K)) ∧
      (∀ {X I C' : C} {i : X ⟶ I} {p : I ⟶ C'} {w : i ≫ p = 0},
        E.Conflation (ShortComplex.mk i p w) → E.isInjective I →
        Nonempty (hE.stableSuspension.obj (E.projectiveStableFunctor.obj X) ≅
          E.projectiveStableFunctor.obj C')) :=
  ⟨hE.stableSuspensionEquivalence_functor, hE.stableSuspensionEquivalence_inverse,
    hE.isEquivalence_stableSuspension, hE.isEquivalence_stableLoop,
    ⟨hE.stableLoopCompStableSuspensionIso⟩, ⟨hE.stableSuspensionCompStableLoopIso⟩,
    fun hS hP ↦ ⟨hE.enoughProjectives.stableLoopObjIso ⟨_, _, _, _, _, hS, hP⟩⟩,
    fun hS hI ↦ ⟨eqToIso (hE.stableSuspension_obj_projectiveStableFunctor_obj _) ≪≫
      (hE.projectiveStableIsoSuspensionObj ⟨_, _, _, _, _, hS, hI⟩).symm⟩⟩

/-- **Happel's triangulation theorem for Frobenius exact categories**. -/
theorem frobenius_stableCategory_triangulated {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] {E : TauCeti.ExactStructure C}
    (hE : E.IsFrobenius) :
    let _ := hE.stableHasShift
    let _ : ∀ n : ℤ, (shiftFunctor _ n).Additive := hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    IsTriangulated E.ProjectiveStableCategory ∧
      Nonempty (shiftFunctor E.ProjectiveStableCategory (1 : ℤ) ≅ hE.stableSuspension) ∧
      Nonempty (shiftFunctor E.ProjectiveStableCategory (-1 : ℤ) ≅
        hE.enoughProjectives.stableLoop) ∧
      ∀ (S : ShortComplex C) (hS : E.Conflation S),
        Pretriangulated.Triangle.mk (E.projectiveStableFunctor.map S.f)
          (E.projectiveStableFunctor.map S.g)
          (E.projectiveStableFunctor.map (hE.connectingMap hS) ≫
            (hE.stableSuspensionObjIsoShift S.X₁).hom) ∈
          distTriang E.ProjectiveStableCategory := by
  intro _ _ _; exact ⟨hE.stableIsTriangulated, ⟨hE.stableShiftFunctorOneIso⟩,
    ⟨hE.stableShiftFunctorNegOneIso⟩, fun _ hS ↦ hE.mk_distinguished_of_conflation hS rfl⟩

/-- **Happel's triangulation theorem for `FGModuleCat A`**. -/
theorem hellerSyzygy_stableCategory_triangulated {A : Type u} [Ring A] [IsNoetherianRing A]
    [Ring.IsLeftSelfInjective A] [Small.{v} A] :
    let E := TauCeti.ExactStructure.abelian (FGModuleCat.{v} A)
    let hE := fgModuleCat_abelian_isFrobenius_of_isNoetherian_selfInjective (A := A)
    let _ := hE.stableHasShift; let _ := hE.stablePretriangulated
    let _ : ∀ n : ℤ, (shiftFunctor E.ProjectiveStableCategory n).Additive :=
      hE.stableShiftFunctor_additive
    IsTriangulated E.ProjectiveStableCategory ∧ Nonempty (shiftFunctor _ (1 : ℤ) ≅
      hE.stableSuspension) ∧ Nonempty (shiftFunctor _ (-1 : ℤ) ≅ hE.enoughProjectives.stableLoop) ∧
      ∀ (S : ShortComplex (FGModuleCat.{v} A)) (hS : S.ShortExact),
        Pretriangulated.Triangle.mk (E.projectiveStableFunctor.map S.f)
          (E.projectiveStableFunctor.map S.g)
          (E.projectiveStableFunctor.map
            (hE.connectingMap ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)) ≫
            (hE.stableSuspensionObjIsoShift S.X₁).hom) ∈
          distTriang E.ProjectiveStableCategory := by
  intro _ hE _ _ _; obtain ⟨hT, h1, hm1, hdist⟩ := frobenius_stableCategory_triangulated hE
  exact ⟨hT, h1, hm1, fun S hS ↦ hdist S ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)⟩

/-- **Happel's triangulation theorem for `ModuleCat A` over a Frobenius algebra**. -/
theorem hellerSyzygy_moduleCat_stableCategory_triangulated_of_isFrobeniusFunctional {k : Type w}
    [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A] [Small.{v} A]
    {φ : A →ₗ[k] k} (hφ : φ.IsFrobeniusFunctional) :
    let E := TauCeti.ExactStructure.abelian (ModuleCat.{v} A)
    let hE := moduleCat_abelian_isFrobenius_of_isFrobeniusFunctional hφ
    let _ := hE.stableHasShift
    let _ : ∀ n : ℤ, (shiftFunctor E.ProjectiveStableCategory n).Additive :=
      hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    IsTriangulated E.ProjectiveStableCategory ∧ Nonempty
        (shiftFunctor E.ProjectiveStableCategory (1 : ℤ) ≅ hE.stableSuspension) ∧
      Nonempty (shiftFunctor E.ProjectiveStableCategory (-1 : ℤ) ≅
        hE.enoughProjectives.stableLoop) ∧
      ∀ (S : ShortComplex (ModuleCat.{v} A)) (hS : S.ShortExact),
        Pretriangulated.Triangle.mk (E.projectiveStableFunctor.map S.f)
          (E.projectiveStableFunctor.map S.g)
          (E.projectiveStableFunctor.map
            (hE.connectingMap ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)) ≫
            (hE.stableSuspensionObjIsoShift S.X₁).hom) ∈
          distTriang E.ProjectiveStableCategory := by
  intro _ hE _ _ _; obtain ⟨hT, h1, hm1, hdist⟩ := frobenius_stableCategory_triangulated hE
  exact ⟨hT, h1, hm1, fun S hS ↦ hdist S ((TauCeti.ExactStructure.abelian_conflation S).mpr hS)⟩

end HellerTriangulation

end FrobeniusAndHeller

/-! ### Part 4: Concrete non-vacuity witnesses (`ZMod 4` vs. `ℤ`) -/

section NonVacuityWitnesses

/-- **Concrete `ZMod 4` witness**: `ZMod 4 ⧸ {2}` is simple, non-projective, `1`-periodic. -/
theorem zmod_four_simple_nonprojective_cover_and_periodic_resolution :
    let I₂ : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    let M := ZMod 4 ⧸ I₂
    IsSimpleModule (ZMod 4) M ∧ Nat.card M = 2 ∧ ¬ Module.Projective (ZMod 4) M ∧
      TauCeti.IsProjectiveCover I₂.mkQ ∧ LinearMap.ker I₂.mkQ ≠ ⊥ ∧
      ∃ (P : CategoryTheory.ProjectiveResolution (ModuleCat.of (ZMod 4) M))
        (hX : ∀ n : ℕ, P.complex.X n = ModuleCat.of (ZMod 4) (ZMod 4)),
        IsMinimalProjectiveResolution P ∧
        (∀ n : ℕ, Module.Finite (ZMod 4) (P.complex.X n)) ∧
        (∀ n : ℕ, P.complex.d (n + 1) n = eqToHom (hX (n + 1)) ≫
          ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) ≫ eqToHom (hX n).symm) := by
  intro I₂ M; have hcoat : IsCoatom I₂ := Ideal.isMaximal_def.mp Ring.isAtom_span_two_zmod_four.2
  have hcard : Nat.card M = 2 := by
    let cast := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hcast (x : ZMod 4) : cast (x * 2) = 0 := by dsimp [cast]; revert x; decide
    let e : M ≃ ZMod 2 :=
      { toFun := Quotient.lift cast fun a b hab ↦ by
          obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp ((Submodule.quotientRel_def I₂).mp hab)
          obtain rfl : a = k * 2 + b := sub_eq_iff_eq_add.mp hk.symm
          rw [map_add, hcast k, zero_add]
        invFun := fun y ↦ I₂.mkQ (y.val : ZMod 4)
        left_inv := Quotient.ind fun a ↦ (Submodule.Quotient.eq I₂).mpr
          (Ideal.mem_span_singleton'.mpr (by
            change ∃ k : ZMod 4, k * 2 = (cast a).val - a; revert a; decide))
        right_inv := fun y ↦ match y with
          | ⟨0, _⟩ => by change cast 0 = 0; decide
          | ⟨1, _⟩ => by change cast 1 = 1; decide }
    simpa [Nat.card_zmod] using Nat.card_congr e
  have hnotProj : ¬ Module.Projective (ZMod 4) M := fun _ ↦ by
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I₂.mkQ LinearMap.id I₂.mkQ_surjective
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp
      ((Submodule.Quotient.eq I₂).mp (LinearMap.congr_fun hs (I₂.mkQ 1)))
    have h0 : (2 : ZMod 4) • I₂.mkQ 1 = 0 :=
      (Submodule.Quotient.mk_eq_zero I₂).mpr (Ideal.mem_span_singleton'.mpr ⟨1, by decide⟩)
    have h2 : (2 : ZMod 4) * s (I₂.mkQ 1) = 0 := by rw [← smul_eq_mul, ← s.map_smul, h0, map_zero]
    revert hk h2; generalize s (I₂.mkQ 1) = x; revert x k; decide
  have hnilI₂ : IsNilpotent I₂ := ⟨2, le_antisymm (by
    rw [sq, Ideal.mul_le]; rintro _ ha _ hb; obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨l, rfl⟩ := Ideal.mem_span_singleton'.mp hb; clear ha hb
    rw [show k * 2 * (l * 2) = 0 by revert k l; decide]; exact Submodule.zero_mem _) bot_le⟩
  have hcov : TauCeti.IsProjectiveCover I₂.mkQ := by
    simpa [I₂, smul_eq_mul, Ideal.mul_top] using
      TauCeti.isProjectiveCover_mkQ_smul_top_of_isNilpotent (P := ZMod 4) hnilI₂
  let X : ℕ → ModuleCat.{0} (ZMod 4) := fun _ ↦ ModuleCat.of (ZMod 4) (ZMod 4)
  let d : (n : ℕ) → X (n + 1) ⟶ X n :=
    fun _ ↦ ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4))
  have hd_comp (n : ℕ) : d (n + 1) ≫ d n = 0 := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    change (2 : ZMod 4) * (2 * x) = 0; revert x; decide)
  let K := ChainComplex.of X d hd_comp
  let f₀ : X 0 ⟶ ModuleCat.of (ZMod 4) M := ModuleCat.ofHom I₂.mkQ
  have hfd₀ : d 0 ≫ f₀ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; change I₂.mkQ ((2 : ZMod 4) * x) = 0
    exact (Submodule.Quotient.mk_eq_zero I₂).mpr (Ideal.mem_span_singleton'.mpr ⟨x, by ring⟩)
  let π := (ChainComplex.toSingle₀Equiv K (ModuleCat.of (ZMod 4) M)).symm ⟨f₀, hfd₀⟩
  have hrange : LinearMap.range (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) = I₂ :=
    Submodule.ext fun y ↦ by
      simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, I₂, Ideal.mem_span_singleton']
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [mul_comm] using hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, by simpa [mul_comm] using hx⟩⟩
  have hker : LinearMap.ker (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) = I₂ :=
    Submodule.ext fun x ↦ by
      simp only [LinearMap.mem_ker, LinearMap.mulLeft_apply, I₂, Ideal.mem_span_singleton']
      exact ⟨by revert x; decide, fun ⟨k, hk⟩ ↦ by subst hk; revert k; decide⟩
  have _ : Epi f₀ := (ModuleCat.epi_iff_surjective f₀).mpr I₂.mkQ_surjective
  have hqi : QuasiIso π := ChainComplex.quasiIso_toSingle₀Equiv_symm K f₀
    (by rw [show K.d 1 0 = d 0 from ChainComplex.of_d X d 0]; exact hfd₀)
    (ChainComplex.of_exact_d_one_zero X d hd_comp f₀ hfd₀
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
        (by rw [show f₀.hom = I₂.mkQ from rfl, Submodule.ker_mkQ]; exact hrange)))
    (fun n ↦ ChainComplex.of_exactAt_succ X d hd_comp n
      ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
        (by simpa [d] using hrange.trans hker.symm)))
  let P : CategoryTheory.ProjectiveResolution (ModuleCat.of (ZMod 4) M) :=
    ⟨K, fun n ↦ ModuleCat.projective_of_categoryTheory_projective (X n), π, hqi⟩
  have h2J : (2 : ZMod 4) ∈ Ring.jacobson (ZMod 4) :=
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun r ↦ ⟨2, by revert r; decide⟩
  refine ⟨isSimpleModule_iff_isCoatom.mpr hcoat, hcard, hnotProj, hcov,
    (Submodule.ker_mkQ I₂).symm ▸
      (Submodule.ne_bot_iff _).mpr ⟨2, Ideal.mem_span_singleton_self 2, by decide⟩,
    P, fun _ ↦ rfl, ⟨congrArg ModuleCat.Hom.hom (ChainComplex.toSingle₀Equiv_symm_apply_f_zero
        (C := K) (X := ModuleCat.of (ZMod 4) M) f₀ hfd₀) ▸ hcov, fun n ↦ ?_⟩,
    fun _ ↦ inferInstance, fun n ↦ by simp [P, K, d]⟩
  rw [show (P.complex.d (n + 1) n).hom = LinearMap.mulLeft (ZMod 4) (2 : ZMod 4) from
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d X d n), hrange, Ideal.span_singleton_le_iff_mem]
  simpa [smul_eq_mul] using Submodule.smul_mem_smul h2J (Submodule.mem_top : (1 : ZMod 4) ∈ ⊤)

/-- **Concrete `ZMod 4` witness**: `0 → M → ZMod 4 → M → 0` gives `M → 0 → M → M[1]`. -/
theorem zmod_four_stable_nontrivial_distinguished_triangle :
    let E := TauCeti.ExactStructure.abelian (FGModuleCat.{0} (ZMod 4))
    let hE : E.IsFrobenius := fgModuleCat_abelian_isFrobenius_of_isQuasiFrobenius (A := ZMod 4)
    let _ := hE.stableHasShift
    let _ : ∀ n : ℤ, (shiftFunctor E.ProjectiveStableCategory n).Additive :=
      hE.stableShiftFunctor_additive
    let _ := hE.stablePretriangulated
    let I₂ : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    let M := FGModuleCat.of (ZMod 4) (ZMod 4 ⧸ I₂)
    ∃ T ∈ distTriang E.ProjectiveStableCategory,
      T.obj₁ = E.projectiveStableFunctor.obj M ∧ IsZero T.obj₂ ∧
      T.obj₃ = E.projectiveStableFunctor.obj M ∧ ¬ IsZero T.obj₁ ∧ ¬ IsZero T.obj₃ ∧
      T.mor₃ ≠ 0 := by
  intro E hE _ _ _ I₂ M; let A_fg := FGModuleCat.of (ZMod 4) (ZMod 4)
  have h2k (k : ZMod 4) : (2 : ZMod 4) * (k * 2) = 0 := by revert k; decide
  let ι_hom : (ZMod 4 ⧸ I₂) →ₗ[ZMod 4] ZMod 4 :=
    I₂.liftQ (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) fun _ hx ↦ by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hx; exact h2k k
  let ι : M ⟶ A_fg := FGModuleCat.ofHom ι_hom; let π : A_fg ⟶ M := FGModuleCat.ofHom I₂.mkQ
  let S : ShortComplex (FGModuleCat.{0} (ZMod 4)) := ShortComplex.mk ι π (by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro z; obtain ⟨x, rfl⟩ := I₂.mkQ_surjective z
    change I₂.mkQ ((2 : ZMod 4) * x) = 0
    exact (Submodule.Quotient.mk_eq_zero I₂).mpr (Ideal.mem_span_singleton'.mpr ⟨x, by ring⟩))
  have hι_inj : Function.Injective ι_hom := (injective_iff_map_eq_zero ι_hom).2 fun z hz ↦ by
    obtain ⟨x, rfl⟩ := I₂.mkQ_surjective z
    dsimp only [ι_hom] at hz
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.mulLeft_apply] at hz
    exact (Submodule.Quotient.mk_eq_zero I₂).mpr
      (Ideal.mem_span_singleton'.mpr (by revert x hz; decide))
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ (ConcreteCategory.mono_of_injective ι hι_inj)
      (ConcreteCategory.epi_of_surjective π I₂.mkQ_surjective)
    rw [← ShortComplex.exact_map_iff_of_faithful _
        (forget₂ (FGModuleCat.{0} (ZMod 4)) (ModuleCat.{0} (ZMod 4))),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    refine Submodule.ext fun x ↦ ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := I₂.mkQ_surjective z
      exact (Submodule.Quotient.mk_eq_zero I₂).mpr (Ideal.mem_span_singleton'.mpr
        ⟨k, by rw [mul_comm]; exact (Submodule.liftQ_apply _ _ _).symm.trans hz⟩)
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero I₂).mp hx)
      exact ⟨I₂.mkQ k, (Submodule.liftQ_apply _ _ _).trans
        (by rw [LinearMap.mulLeft_apply, mul_comm, hk])⟩
  have hSc : E.Conflation S := (TauCeti.ExactStructure.abelian_conflation S).mpr hS
  have hProjA : Projective A_fg := FGModuleCat.projective_of_free (ZMod 4) A_fg
  have hInjA : E.isInjective A_fg := (TauCeti.ExactStructure.abelian_isInjective_iff A_fg).mpr
    ((fgModuleCat_projective_iff_injective_of_isQuasiFrobenius A_fg).mp hProjA)
  have hnotZeroM : ¬ IsZero (E.projectiveStableFunctor.obj M) := fun h ↦ by
    rw [E.isZero_projectiveStableFunctor_obj_iff M,
      TauCeti.ExactStructure.abelian_isProjective_iff] at h
    exact zmod_four_simple_nonprojective_cover_and_periodic_resolution.2.2.1
      (FGModuleCat.moduleProjective_of_projective M)
  have hconn := hE.projectiveStableFunctor_map_eq_connectingMap_comp hSc
    ⟨A_fg, M, S.f, S.g, S.zero, hSc, hInjA⟩ (𝟙 A_fg) (𝟙 M) (by simp [S]) (by simp [S])
  have hmor3 : E.projectiveStableFunctor.map (hE.connectingMap hSc) ≫
      (hE.stableSuspensionObjIsoShift M).hom ≠ 0 := fun h0 ↦ by
    rw [E.projectiveStableFunctor.map_id M,
      show E.projectiveStableFunctor.map (hE.connectingMap hSc) = 0 by
        simpa using congrArg (· ≫ (hE.stableSuspensionObjIsoShift M).inv) h0, zero_comp] at hconn
    exact hnotZeroM ((IsZero.iff_id_eq_zero _).mpr hconn)
  exact ⟨_, hE.mk_distinguished_of_conflation hSc rfl, rfl,
    (E.isZero_projectiveStableFunctor_obj_iff A_fg).mpr
      ((TauCeti.ExactStructure.abelian_isProjective_iff A_fg).mpr hProjA),
    rfl, hnotZeroM, hnotZeroM, hmor3⟩

/-- **Contrast witness over `ℤ`**: non-semiperfect, no projective cover, non-Frobenius. -/
private theorem int_not_semiperfect_and_not_krullSchmidt_witness :
    Ring.jacobson ℤ = ⊥ ∧ ¬ IsSemisimpleRing (ℤ ⧸ Ring.jacobson ℤ) ∧
      ¬ TauCeti.IsSemiperfectRing ℤ ∧ ¬ TauCeti.IsSuperfluous (Ideal.span {(2 : ℤ)}) ∧
      ¬ TauCeti.IsProjectiveCover (Ideal.span {(2 : ℤ)}).mkQ ∧
      ¬ (∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℤ P)
          (f : P →ₗ[ℤ] ℤ ⧸ Ideal.span {(2 : ℤ)}), TauCeti.IsProjectiveCover f) ∧
      ¬ TauCeti.IsKrullSchmidt (FGModuleCat.{0} ℤ) ∧
      ¬ (TauCeti.ExactStructure.abelian (ModuleCat.{0} ℤ)).IsFrobenius := by
  have hJ : Ring.jacobson ℤ = ⊥ := eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (by
    rcases Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 1) with h | h <;>
      rcases Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx (-1)) with h' | h' <;> omega)
  have hnotSSZ : ¬ IsSemisimpleRing ℤ := fun _ ↦ by
    obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(2 : ℤ)})
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Ideal.mem_span_singleton_self 2)
    rcases mul_eq_zero.mp (show e * (e - 1) = 0 by linear_combination he.eq) with rfl | h1
    · rw [mul_zero] at hc; omega
    · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hspan.symm ▸ (Ideal.mem_span_singleton'.mpr
        ⟨1, by simp [sub_eq_zero.mp h1]⟩ : (1 : ℤ) ∈ Ideal.span {e})); omega
  have hnotSS : ¬ IsSemisimpleRing (ℤ ⧸ Ring.jacobson ℤ) := fun h ↦ by
    rw [hJ] at h; exact hnotSSZ (RingEquiv.quotientBot ℤ).isSemisimpleRing
  have hnotSup : ¬ TauCeti.IsSuperfluous (Ideal.span {(2 : ℤ)}) := fun hsup ↦ by
    have h3 : Ideal.span {(2 : ℤ)} ⊔ Ideal.span {(3 : ℤ)} = ⊤ := (Ideal.eq_top_iff_one _).mpr
      (Submodule.mem_sup.mpr ⟨-2, Ideal.mem_span_singleton'.mpr ⟨-1, rfl⟩,
        3, Ideal.mem_span_singleton'.mpr ⟨1, rfl⟩, rfl⟩)
    obtain ⟨k, hk⟩ :=
      Ideal.mem_span_singleton'.mp (hsup.eq_top_of_sup_eq_top h3 ▸ Submodule.mem_top)
    have : k * 3 = 1 := hk; omega
  have hnotAnyCov : ¬ ∃ (P : Type) (_ : AddCommGroup P) (_ : Module ℤ P)
      (f : P →ₗ[ℤ] ℤ ⧸ Ideal.span {(2 : ℤ)}), TauCeti.IsProjectiveCover f := by
    rintro ⟨P, _, _, f, hf⟩; let I₂ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    obtain ⟨h, hfh, hsurj⟩ := hf.exists_surjective I₂.mkQ_surjective; have := hf.projective
    obtain ⟨s, hs⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
    have hidem : s (h 1) * s (h 1) = s (h 1) := by
      have hs1 : s (h (s (h 1))) = s (h 1) := congrArg s (LinearMap.congr_fun hs (h 1))
      simpa [mul_comm] using (by simpa [smul_eq_mul] using ((s ∘ₗ h).map_smul (s (h 1)) (1 : ℤ)) :
        (s ∘ₗ h) (s (h 1)) = s (h 1) • (s ∘ₗ h) 1).symm.trans hs1
    rcases mul_eq_zero.mp (show s (h 1) * (s (h 1) - 1) = 0 by linear_combination hidem) with
        h0 | h1
    · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero I₂).mp
        (show I₂.mkQ 1 = 0 by
          rw [← hfh, LinearMap.comp_apply,
            (by simpa [h0] using (LinearMap.congr_fun hs (h 1)).symm : h 1 = 0), map_zero]))
      have : k * 2 = 1 := hk; omega
    · have hs_id (x : ℤ) : s (h x) = x := by
        simpa [sub_eq_zero.mp h1] using (s ∘ₗ h).map_smul x (1 : ℤ)
      let e : ℤ ≃ₗ[ℤ] P := LinearEquiv.ofBijective h
        ⟨fun x y hxy ↦ by rw [← hs_id x, ← hs_id y, hxy], hsurj⟩
      have hker : I₂ = Submodule.comap e.toLinearMap (LinearMap.ker f) := Submodule.ext fun x ↦ by
        change x ∈ I₂ ↔ f (h x) = 0
        rw [← LinearMap.comp_apply f h, hfh, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hmap : Submodule.map e.toLinearMap (I₂ : Submodule ℤ ℤ) = LinearMap.ker f := by
        rw [hker, Submodule.map_comap_eq_of_surjective e.surjective]
      exact hnotSup ((TauCeti.isSuperfluous_map_equiv_iff e).mp (hmap ▸ hf.isSuperfluous_ker))
  have hnotKS : ¬ TauCeti.IsKrullSchmidt (FGModuleCat.{0} ℤ) := fun h ↦ by
    have hsp := (krause_isKrullSchmidt_iff.mp h).2 (FGModuleCat.of ℤ ℤ)
    let eEnd : End (FGModuleCat.of ℤ ℤ) ≃+* ℤ :=
      ((FGModuleCat.endRingEquiv (FGModuleCat.of ℤ ℤ)).trans
        (RingEquiv.moduleEndSelf ℤ).symm).trans (RingEquiv.toOpposite ℤ).symm
    have hJend : Ring.jacobson (End (FGModuleCat.of ℤ ℤ)) = ⊥ := eq_bot_iff.mpr fun x hx ↦
      eEnd.injective (by
        have hxZ : eEnd x ∈ Ring.jacobson ℤ :=
          TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ by
            simpa [map_add, map_mul] using (MulEquiv.isUnit_map eEnd.toMulEquiv).mpr
              (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx (eEnd.symm y))
        rw [hJ] at hxZ; simpa using hxZ)
    have _ : IsSemisimpleRing (End (FGModuleCat.of ℤ ℤ)) :=
      (isSemisimpleRing_iff_isSemiperfectRing_and_jacobson_eq_bot _).mpr ⟨hsp, hJend⟩
    exact hnotSSZ eEnd.isSemisimpleRing
  exact ⟨hJ, hnotSS, fun h ↦ hnotSS h.isSemisimpleRing, hnotSup,
    fun hc ↦ hnotSup (TauCeti.isProjectiveCover_mkQ_iff.mp hc), hnotAnyCov, hnotKS,
    Ring.moduleInjective_finsupp_int_rat_and_not_isFrobenius_int.2.2.2.2⟩

/-- **Negative witness for `IsMinimalProjectiveResolution`**: `ℤ ⧸ (2)` admits a projective
resolution over `ℤ`, yet no projective resolution of `ℤ ⧸ (2)` is minimal. -/
theorem int_zmod_two_not_isMinimalProjectiveResolution :
    ∃ Q : CategoryTheory.ProjectiveResolution
        (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})),
      ¬ IsMinimalProjectiveResolution Q := by
  refine ⟨CategoryTheory.ProjectiveResolution.of
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})), fun hmin ↦ ?_⟩
  exact int_not_semiperfect_and_not_krullSchmidt_witness.2.2.2.2.2.1
    ⟨_, _, _, _, hmin.1⟩

end NonVacuityWitnesses

end PaperLib.RepresentationTheory.FrobeniusAlmostSplit
