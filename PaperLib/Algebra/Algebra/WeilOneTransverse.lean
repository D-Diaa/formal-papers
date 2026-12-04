/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.WeilOneMonoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Transverse Squares and Pullbacks in `WeilOne`

This module formalizes type-level pullback squares in `Algebra.WeilOne`, establishes pullback
preservation under whiskering via `sliceLeft`/`assembleLeft` fiber decomposition, defines the
inductive class `Algebra.WeilOne.IsTransverseSquare`, and proves that every transverse square is a
pullback in both `WeilOne` and `CommSemiRingCat.{0}`.

## Main declarations

* `Algebra.WeilOne.TypesPullback`,
  `Algebra.WeilOne.isPullback_commSemiRingCat_of_typesPullback`,
  `Algebra.WeilOne.isPullback_of_typesPullback`: elementwise pullback criterion and lifting to
  `CommSemiRingCat` and `WeilOne`.
* `Algebra.WeilOne.sliceLeft`, `Algebra.WeilOne.assembleLeft`,
  `Algebra.WeilOne.sliceLeft_whiskerLeft`, `Algebra.WeilOne.typesPullback_whiskerLeft`,
  `Algebra.WeilOne.typesPullback_whiskerRight`: fiber decomposition and whiskering stability.
* `Algebra.WeilOne.typesPullback_wAdd`, `Algebra.WeilOne.typesPullback_mu`: base transverse
  pullbacks for generator sums and `mu`.
* `Algebra.WeilOne.IsTransverseSquare`, `Algebra.WeilOne.IsTransverseSquare.isPullback`,
  `Algebra.WeilOne.IsTransverseSquare.isPullback_commSemiRingCat`,
  `Algebra.WeilOne.isPullback_wAdd`, `Algebra.WeilOne.isPullback_wTwo`,
  `Algebra.WeilOne.isPullback_mu`: inductive transverse squares and categorical pullback theorems.
-/

public section

namespace Algebra

namespace WeilOne

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

/-- Type-level pullback condition on a square of morphisms in `WeilOne`. -/
def TypesPullback {P X Y Z : WeilOne} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Prop :=
  ∀ (x : Carrier X) (y : Carrier Y), toRingHom f x = toRingHom g y →
    ∃! p : Carrier P, toRingHom fst p = x ∧ toRingHom snd p = y

/-- Characterization of `TypesPullback`. -/
theorem typesPullback_def {P X Y Z : WeilOne} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    TypesPullback fst snd f g ↔
      ∀ (x : Carrier X) (y : Carrier Y), toRingHom f x = toRingHom g y →
        ∃! p : Carrier P, toRingHom fst p = x ∧ toRingHom snd p = y := by rfl

private lemma embeddingFunctor_map_hom_apply {X Y : WeilOne} (f : X ⟶ Y)
    (x : embeddingFunctor.obj X) : (embeddingFunctor.map f).hom x = toRingHom f x := by
  rw [embeddingFunctor_map]; rfl

/-- A commutative square satisfying `TypesPullback` maps to a pullback in `CommSemiRingCat`. -/
theorem isPullback_commSemiRingCat_of_typesPullback {P X Y Z : WeilOne} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (hcomm : CommSq fst snd f g)
    (htp : TypesPullback fst snd f g) :
    IsPullback (embeddingFunctor.map fst) (embeddingFunctor.map snd) (embeddingFunctor.map f)
      (embeddingFunctor.map g) := by
  have hsq := embeddingFunctor.map_commSq hcomm
  have hhk (s : Limits.PullbackCone (embeddingFunctor.map f) (embeddingFunctor.map g))
      (q : s.pt) : toRingHom f (s.fst.hom q) = toRingHom g (s.snd.hom q) := by
    have hc := ConcreteCategory.congr_hom s.condition q
    change (s.fst ≫ embeddingFunctor.map f).hom q = (s.snd ≫ embeddingFunctor.map g).hom q at hc
    rwa [CommSemiRingCat.hom_comp, CommSemiRingCat.hom_comp, RingHom.comp_apply,
      RingHom.comp_apply, embeddingFunctor_map_hom_apply, embeddingFunctor_map_hom_apply] at hc
  let lfun (s : Limits.PullbackCone (embeddingFunctor.map f) (embeddingFunctor.map g))
      (q : s.pt) : Carrier P :=
    (htp (s.fst.hom q) (s.snd.hom q) (hhk s q)).choose
  have hl_spec (s) (q) : toRingHom fst (lfun s q) = s.fst.hom q ∧
      toRingHom snd (lfun s q) = s.snd.hom q :=
    (htp (s.fst.hom q) (s.snd.hom q) (hhk s q)).choose_spec.1
  have hl_uniq (s) (q) (r) (h1 : toRingHom fst r = s.fst.hom q)
      (h2 : toRingHom snd r = s.snd.hom q) : r = lfun s q :=
    (htp (s.fst.hom q) (s.snd.hom q) (hhk s q)).choose_spec.2 r ⟨h1, h2⟩
  let lhom (s : Limits.PullbackCone (embeddingFunctor.map f) (embeddingFunctor.map g)) :
      s.pt ⟶ embeddingFunctor.obj P :=
    CommSemiRingCat.ofHom
      { toFun := lfun s
        map_one' := (hl_uniq s 1 1 (by simp; rfl) (by simp; rfl)).symm
        map_zero' := (hl_uniq s 0 0 (by simp; rfl) (by simp; rfl)).symm
        map_add' := fun a b ↦ (hl_uniq s (a + b) (lfun s a + lfun s b)
          (by simp [(hl_spec s a).1, (hl_spec s b).1]; rfl)
          (by simp [(hl_spec s a).2, (hl_spec s b).2]; rfl)).symm
        map_mul' := fun a b ↦ (hl_uniq s (a * b) (lfun s a * lfun s b)
          (by simp [(hl_spec s a).1, (hl_spec s b).1]; rfl)
          (by simp [(hl_spec s a).2, (hl_spec s b).2]; rfl)).symm }
  refine IsPullback.of_isLimit' hsq (Limits.PullbackCone.IsLimit.mk hsq.w lhom
    (fun s ↦ CommSemiRingCat.hom_ext (RingHom.ext fun q ↦ by
      rw [CommSemiRingCat.hom_comp, RingHom.comp_apply, embeddingFunctor_map_hom_apply]
      exact (hl_spec s q).1))
    (fun s ↦ CommSemiRingCat.hom_ext (RingHom.ext fun q ↦ by
      rw [CommSemiRingCat.hom_comp, RingHom.comp_apply, embeddingFunctor_map_hom_apply]
      exact (hl_spec s q).2))
    (fun s m hm₁ hm₂ ↦ CommSemiRingCat.hom_ext (RingHom.ext fun q ↦ by
      have h1 := ConcreteCategory.congr_hom hm₁ q
      have h2 := ConcreteCategory.congr_hom hm₂ q
      change (m ≫ embeddingFunctor.map fst).hom q = s.fst.hom q at h1
      change (m ≫ embeddingFunctor.map snd).hom q = s.snd.hom q at h2
      rw [CommSemiRingCat.hom_comp, RingHom.comp_apply, embeddingFunctor_map_hom_apply]
        at h1 h2
      exact hl_uniq s q (m.hom q) h1 h2)))

/-- A commutative square satisfying `TypesPullback` is a pullback in `WeilOne`. -/
theorem isPullback_of_typesPullback {P X Y Z : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hcomm : CommSq fst snd f g) (htp : TypesPullback fst snd f g) :
    IsPullback fst snd f g := by
  have hlim := (isPullback_commSemiRingCat_of_typesPullback hcomm htp).isLimit
  let toCone (s : Limits.PullbackCone f g) :
      Limits.PullbackCone (embeddingFunctor.map f) (embeddingFunctor.map g) :=
    Limits.PullbackCone.mk (embeddingFunctor.map s.fst) (embeddingFunctor.map s.snd)
      (by rw [← embeddingFunctor.map_comp, ← embeddingFunctor.map_comp, s.condition])
  refine IsPullback.of_isLimit' hcomm (Limits.PullbackCone.IsLimit.mk hcomm.w
    (fun s ↦ InducedCategory.homMk (hlim.lift (toCone s)))
    (fun s ↦ InducedCategory.hom_ext (hlim.fac (toCone s) .left))
    (fun s ↦ InducedCategory.hom_ext (hlim.fac (toCone s) .right))
    (fun s m hm₁ hm₂ ↦ InducedCategory.hom_ext (hlim.uniq (toCone s) (embeddingFunctor.map m)
      fun j ↦ match j with
        | none => by
          change embeddingFunctor.map m ≫
            (embeddingFunctor.map fst ≫ embeddingFunctor.map f) =
            embeddingFunctor.map s.fst ≫ embeddingFunctor.map f
          rw [← Category.assoc, ← embeddingFunctor.map_comp, hm₁]
        | some .left => congrArg InducedCategory.Hom.hom hm₁
        | some .right => congrArg InducedCategory.Hom.hom hm₂)))

/-- Extract the `Carrier Y` fiber of `a : Carrier (Z ⊗ Y)` over monomial `m₁ : Monomial Z`. -/
noncomputable def sliceLeft {Z Y : WeilOne} (a : Carrier (Z ⊗ Y)) (m₁ : Monomial Z) :
    Carrier Y :=
  ⟨Finsupp.equivFunOnFinite.symm fun m₂ ↦ coeff (Z ⊗ Y) a (Monomial.pair m₁ m₂)⟩

/-- Definitional unfolding of `sliceLeft`. -/
theorem sliceLeft_def {Z Y : WeilOne} (a : Carrier (Z ⊗ Y)) (m₁ : Monomial Z) :
    sliceLeft a m₁ =
      ⟨Finsupp.equivFunOnFinite.symm fun m₂ ↦ coeff (Z ⊗ Y) a (Monomial.pair m₁ m₂)⟩ := by rfl

/-- Reassemble a `Monomial Z`-indexed family in `Carrier Y` into `Carrier (Z ⊗ Y)`. -/
noncomputable def assembleLeft {Z Y : WeilOne} (s : Monomial Z → Carrier Y) :
    Carrier (Z ⊗ Y) :=
  ⟨Finsupp.equivFunOnFinite.symm fun m ↦ coeff Y (s (Monomial.fst m)) (Monomial.snd m)⟩

/-- Definitional unfolding of `assembleLeft`. -/
theorem assembleLeft_def {Z Y : WeilOne} (s : Monomial Z → Carrier Y) :
    assembleLeft s =
      ⟨Finsupp.equivFunOnFinite.symm
        fun m ↦ coeff Y (s (Monomial.fst m)) (Monomial.snd m)⟩ := by rfl

/-- Coefficients of `sliceLeft a m₁` extract paired coefficients of `a`. -/
@[simp] theorem coeff_sliceLeft {Z Y : WeilOne} (a : Carrier (Z ⊗ Y)) (m₁ : Monomial Z)
    (m₂ : Monomial Y) :
    coeff Y (sliceLeft a m₁) m₂ = coeff (Z ⊗ Y) a (Monomial.pair m₁ m₂) := by
  rw [sliceLeft_def]; exact coeff_equivFunOnFinite_symm _ m₂

/-- Coefficients of `assembleLeft s` match `s (fst m)` at `snd m`. -/
@[simp] theorem coeff_assembleLeft {Z Y : WeilOne} (s : Monomial Z → Carrier Y)
    (m : Monomial (Z ⊗ Y)) :
    coeff (Z ⊗ Y) (assembleLeft s) m = coeff Y (s (Monomial.fst m)) (Monomial.snd m) := by
  rw [assembleLeft_def]; exact coeff_equivFunOnFinite_symm _ m

/-- `sliceLeft` cancels `assembleLeft`. -/
@[simp] theorem sliceLeft_assembleLeft {Z Y : WeilOne} (s : Monomial Z → Carrier Y)
    (m₁ : Monomial Z) : sliceLeft (assembleLeft s) m₁ = s m₁ := by apply carrier_ext; simp

/-- `assembleLeft` cancels `sliceLeft`. -/
@[simp] theorem assembleLeft_sliceLeft {Z Y : WeilOne} (a : Carrier (Z ⊗ Y)) :
    assembleLeft (sliceLeft a) = a := by apply carrier_ext; simp

/-- `sliceLeft` preserves `0`. -/
@[simp] theorem sliceLeft_zero {Z Y : WeilOne} (m₁ : Monomial Z) :
    sliceLeft (0 : Carrier (Z ⊗ Y)) m₁ = 0 := by apply carrier_ext; simp

/-- `sliceLeft` is additive. -/
@[simp] theorem sliceLeft_add {Z Y : WeilOne} (a b : Carrier (Z ⊗ Y)) (m₁ : Monomial Z) :
    sliceLeft (a + b) m₁ = sliceLeft a m₁ + sliceLeft b m₁ := by apply carrier_ext; simp

/-- `sliceLeft` on a single paired monomial term. -/
@[simp] theorem sliceLeft_single_pair {Z Y : WeilOne} (m₁ m₁' : Monomial Z) (m₂ : Monomial Y)
    (c : ℕ) :
    sliceLeft (single (Z ⊗ Y) (Monomial.pair m₁ m₂) c) m₁' =
      if m₁ = m₁' then single Y m₂ c else 0 := by
  apply carrier_ext; intro m₂'
  have hiff : Monomial.pair m₁ m₂ = Monomial.pair m₁' m₂' ↔ m₁ = m₁' ∧ m₂ = m₂' :=
    ⟨fun h ↦ ⟨by simpa using congrArg Monomial.fst h, by simpa using congrArg Monomial.snd h⟩,
     by rintro ⟨rfl, rfl⟩; rfl⟩
  simp only [coeff_sliceLeft, coeff_single, hiff]; split_ifs with h1 <;> simp_all

private lemma prod_append_pair {Z X : WeilOne} (m₁ : Monomial Z) (m₂ : Monomial X) :
    single (Z ⊗ X) (Monomial.pair m₁ m₂) 1 =
      (∏ i : Fin Z.dims.length, match m₁ i with
        | none => (1 : Carrier (Z ⊗ X))
        | some j => var (Z ⊗ X)
            ⟨i.1, by rw [tensorObj_dims, List.length_append]; omega⟩
            (Fin.cast (congrArg PNat.val (List.getElem_append_left i.isLt).symm) j)) *
      (∏ k : Fin X.dims.length, match m₂ k with
        | none => (1 : Carrier (Z ⊗ X))
        | some j => var (Z ⊗ X) ⟨Z.dims.length + k.1, by
            rw [tensorObj_dims, List.length_append]; omega⟩
            (Fin.cast (congrArg PNat.val (by
              change X.dims[k.1] = (Z.dims ++ X.dims)[Z.dims.length + k.1]; simp)) j)) := by
  rw [single_eq_prod_var]
  let e : Fin (Z ⊗ X).dims.length ≃ Fin (Z.dims.length + X.dims.length) :=
    finCongr (by rw [tensorObj_dims, List.length_append])
  let val : Fin (Z ⊗ X).dims.length → Carrier (Z ⊗ X) := fun k ↦
    match (Monomial.pair m₁ m₂) k with | none => 1 | some j => var (Z ⊗ X) k j
  let g : Fin (Z.dims.length + X.dims.length) → Carrier (Z ⊗ X) := fun k ↦ val (e.symm k)
  trans ∏ k, val k
  · exact Finset.prod_congr rfl fun k _ ↦ by
      dsimp only [val]; cases (Monomial.pair m₁ m₂) k <;> rfl
  trans ∏ k, g k
  · exact Fintype.prod_equiv e val g fun k ↦ (congrArg val (e.symm_apply_apply k)).symm
  rw [Fin.prod_univ_add g]
  congr 1 <;> refine Finset.prod_congr rfl fun idx _ ↦ ?_
  · have heL : e.symm (Fin.castAdd X.dims.length idx) =
        ⟨idx.1, by rw [tensorObj_dims, List.length_append]; omega⟩ := Fin.ext rfl
    dsimp only [g, val]; rw [heL, Monomial.pair_apply_left _ _ idx.isLt]
    cases hm : m₁ idx with | none => simp | some j => simp only [Option.map_some]
  · have hnot : ¬ (Z.dims.length + idx.1 < Z.dims.length) := by omega
    have heR : e.symm (Fin.natAdd Z.dims.length idx) =
        ⟨Z.dims.length + idx.1, by rw [tensorObj_dims, List.length_append]; omega⟩ := Fin.ext rfl
    have hm_eq : m₂ ⟨Z.dims.length + idx.1 - Z.dims.length, by have := idx.isLt; omega⟩ =
        (m₂ idx).map (Fin.cast (by simp)) :=
      (Monomial.option_map_cast (m := m₂) (Nat.add_sub_cancel_left _ _).symm
        (hc := by simp)).symm
    dsimp only [g, val]; rw [heR, Monomial.pair_apply_right _ _ hnot, hm_eq,
      Monomial.option_cast_comp]
    cases hm : m₂ idx <;> simp

private lemma toRingHom_inl_single_one (Z X : WeilOne) (m₁ : Monomial Z) :
    toRingHom (inl Z X) (single Z m₁ 1) =
      single (Z ⊗ X) (Monomial.pair m₁ (Monomial.one X)) 1 := by
  rw [single_eq_prod_var, map_prod, prod_append_pair m₁ (Monomial.one X)]
  simp_rw [Monomial.one_apply]; rw [Finset.prod_const_one, mul_one]
  exact Finset.prod_congr rfl fun i _ ↦ by cases m₁ i <;> simp

private lemma toRingHom_inr_single (Z X : WeilOne) (m₂ : Monomial X) (c : ℕ) :
    toRingHom (inr Z X) (single X m₂ c) =
      single (Z ⊗ X) (Monomial.pair (Monomial.one Z) m₂) c := by
  rw [single_eq_natCast_mul m₂ c,
    single_eq_natCast_mul (X := Z ⊗ X) (Monomial.pair (Monomial.one Z) m₂) c,
    map_mul, map_natCast]; congr 1
  rw [single_eq_prod_var, map_prod, prod_append_pair (Monomial.one Z) m₂]
  simp_rw [Monomial.one_apply]; rw [Finset.prod_const_one, one_mul]
  exact Finset.prod_congr rfl fun k _ ↦ by cases m₂ k <;> simp

private lemma sliceLeft_mul_inr {Z Y : WeilOne} (m₁' : Monomial Z) (b : Carrier Y)
    (m₁ : Monomial Z) :
    sliceLeft (single (Z ⊗ Y) (Monomial.pair m₁' (Monomial.one Y)) 1 * toRingHom (inr Z Y) b)
      m₁ = if m₁' = m₁ then b else 0 := by
  induction b using carrier_induction with
  | zero => simp
  | add_single n d b' ih =>
    rw [map_add, mul_add, sliceLeft_add, ih, toRingHom_inr_single, single_mul_single,
      Monomial.mul?_pair, Monomial.mul?_one, Monomial.one_mul?, Option.elim_some, one_mul,
      sliceLeft_single_pair]
    split_ifs <;> simp

/-- Left slicing commutes with left whiskering `Z ◁ f`. -/
@[simp]
theorem sliceLeft_whiskerLeft {Z X Y : WeilOne} (f : X ⟶ Y) (a : Carrier (Z ⊗ X))
    (m₁ : Monomial Z) : sliceLeft (toRingHom (Z ◁ f) a) m₁ = toRingHom f (sliceLeft a m₁) := by
  induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [map_add, sliceLeft_add, sliceLeft_add, map_add, ih]; congr 1
    rw [← Monomial.pair_fst_snd m]
    have hsplit : single (Z ⊗ X) (Monomial.pair (Monomial.fst m) (Monomial.snd m)) c =
        toRingHom (inl Z X) (single Z (Monomial.fst m) 1) *
          toRingHom (inr Z X) (single X (Monomial.snd m) c) := by
      rw [toRingHom_inl_single_one, toRingHom_inr_single, single_mul_single, Monomial.mul?_pair,
        Monomial.mul?_one, Monomial.one_mul?, Option.elim_some, one_mul]
    have hl : toRingHom (Z ◁ f) (toRingHom (inl Z X) (single Z (Monomial.fst m) 1)) =
        single (Z ⊗ Y) (Monomial.pair (Monomial.fst m) (Monomial.one Y)) 1 := by
      have hc :=
        congrArg (fun φ ↦ toRingHom φ (single Z (Monomial.fst m) 1)) (inl_whiskerLeft Z f)
      rw [toRingHom_comp, RingHom.comp_apply] at hc; rw [hc, toRingHom_inl_single_one]
    have hr : toRingHom (Z ◁ f) (toRingHom (inr Z X) (single X (Monomial.snd m) c)) =
        toRingHom (inr Z Y) (toRingHom f (single X (Monomial.snd m) c)) := by
      have hc :=
        congrArg (fun φ ↦ toRingHom φ (single X (Monomial.snd m) c)) (inr_whiskerLeft Z f)
      rwa [toRingHom_comp, RingHom.comp_apply, toRingHom_comp, RingHom.comp_apply] at hc
    conv_lhs => rw [hsplit, map_mul, hl, hr, sliceLeft_mul_inr]
    rw [sliceLeft_single_pair]; split_ifs <;> simp

private lemma eq_of_sliceLeft_eq {Z Y : WeilOne} {a b : Carrier (Z ⊗ Y)}
    (h : ∀ m₁, sliceLeft a m₁ = sliceLeft b m₁) : a = b := by
  rw [← assembleLeft_sliceLeft a, ← assembleLeft_sliceLeft b, funext h]

/-- `TypesPullback` is stable under left whiskering `Z ◁ -`. -/
theorem typesPullback_whiskerLeft {Z P X Y W : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ W} {g : Y ⟶ W} (htp : TypesPullback fst snd f g) :
    TypesPullback (Z ◁ fst) (Z ◁ snd) (Z ◁ f) (Z ◁ g) := by
  intro x y hxy
  have hslice (m₁ : Monomial Z) :
      toRingHom f (sliceLeft x m₁) = toRingHom g (sliceLeft y m₁) := by
    have hc := congrArg (fun a ↦ sliceLeft a m₁) hxy; simpa [sliceLeft_whiskerLeft] using hc
  refine ⟨assembleLeft fun m₁ ↦ (htp (sliceLeft x m₁) (sliceLeft y m₁) (hslice m₁)).choose,
    ⟨?_, ?_⟩, fun p' ⟨hp1, hp2⟩ ↦ ?_⟩
  · refine eq_of_sliceLeft_eq fun m₁ ↦ ?_; rw [sliceLeft_whiskerLeft, sliceLeft_assembleLeft]
    exact (htp (sliceLeft x m₁) (sliceLeft y m₁) (hslice m₁)).choose_spec.1.1
  · refine eq_of_sliceLeft_eq fun m₁ ↦ ?_; rw [sliceLeft_whiskerLeft, sliceLeft_assembleLeft]
    exact (htp (sliceLeft x m₁) (sliceLeft y m₁) (hslice m₁)).choose_spec.1.2
  · refine eq_of_sliceLeft_eq fun m₁ ↦ ?_; rw [sliceLeft_assembleLeft]
    exact (htp (sliceLeft x m₁) (sliceLeft y m₁) (hslice m₁)).choose_spec.2 _
      ⟨by simpa [sliceLeft_whiskerLeft] using congrArg (fun a ↦ sliceLeft a m₁) hp1,
       by simpa [sliceLeft_whiskerLeft] using congrArg (fun a ↦ sliceLeft a m₁) hp2⟩

/-- `TypesPullback` is stable under right whiskering `- ▷ Z`. -/
theorem typesPullback_whiskerRight {Z P X Y W : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ W} {g : Y ⟶ W} (htp : TypesPullback fst snd f g) :
    TypesPullback (fst ▷ Z) (snd ▷ Z) (f ▷ Z) (g ▷ Z) := by
  intro x y hxy
  have hbr {A B : WeilOne} (h : A ⟶ B) (a : Carrier (A ⊗ Z)) :
      toRingHom (h ▷ Z) a =
        toRingHom (β_ Z B).hom (toRingHom (Z ◁ h) (toRingHom (β_ A Z).hom a)) := by
    have hb : h ▷ Z = (β_ A Z).hom ≫ (Z ◁ h) ≫ (β_ Z B).hom := by
      rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
        SymmetricCategory.symmetry, Category.comp_id]
    simpa only [toRingHom_comp, RingHom.comp_apply] using congrArg (fun φ ↦ toRingHom φ a) hb
  have hinv (A B : WeilOne) (u : Carrier (A ⊗ B)) :
      toRingHom (β_ B A).hom (toRingHom (β_ A B).hom u) = u := by
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using
      congrArg (fun φ ↦ toRingHom φ u) (SymmetricCategory.symmetry A B)
  have hxy' : toRingHom (Z ◁ f) (toRingHom (β_ X Z).hom x) =
      toRingHom (Z ◁ g) (toRingHom (β_ Y Z).hom y) := by
    have h1 := congrArg (toRingHom (β_ W Z).hom) hxy
    rw [hbr f x, hbr g y] at h1; simpa [hinv] using h1
  obtain ⟨p₀, ⟨hp1, hp2⟩, hpuniq⟩ := typesPullback_whiskerLeft (Z := Z) htp _ _ hxy'
  refine ⟨toRingHom (β_ Z P).hom p₀, ⟨by rw [hbr fst, hinv, hp1, hinv],
    by rw [hbr snd, hinv, hp2, hinv]⟩, fun p' ⟨h1, h2⟩ ↦ ?_⟩
  have h1' : toRingHom (Z ◁ fst) (toRingHom (β_ P Z).hom p') = toRingHom (β_ X Z).hom x := by
    have hc := congrArg (toRingHom (β_ X Z).hom) h1; rw [hbr fst p'] at hc; simpa [hinv] using hc
  have h2' : toRingHom (Z ◁ snd) (toRingHom (β_ P Z).hom p') = toRingHom (β_ Y Z).hom y := by
    have hc := congrArg (toRingHom (β_ Y Z).hom) h2; rw [hbr snd p'] at hc
    simpa [hinv] using hc
  simpa [hinv] using congrArg (toRingHom (β_ Z P).hom) (hpuniq _ ⟨h1', h2'⟩)

private lemma wn_monomial_cases {k : ℕ} (m : Monomial (Wₙ k)) :
    m = Monomial.one (Wₙ k) ∨ ∃ j : Fin k, m = Monomial.wnVar j := by
  cases k with
  | zero => exact Or.inl (DFunLike.ext _ _ fun i ↦ Fin.elim0 i)
  | succ k' =>
    have h0 : ∀ i : Fin (Wₙ (k' + 1)).dims.length, i = ⟨0, Nat.zero_lt_one⟩ :=
      fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt)
    cases hm : m ⟨0, Nat.zero_lt_one⟩ with
    | none => exact Or.inl (DFunLike.ext _ _ fun i ↦ by rw [h0 i, hm, Monomial.one_apply])
    | some j => exact Or.inr ⟨⟨j.1, j.isLt⟩, DFunLike.ext _ _ fun i ↦ by
        rw [h0 i, hm, Monomial.wnVar_succ, Monomial.var_apply_self]⟩

private lemma wnVar_ne_one {k : ℕ} (j : Fin k) : Monomial.wnVar j ≠ Monomial.one (Wₙ k) := by
  cases k with | zero => exact Fin.elim0 j | succ _ =>
    intro h; have := congrArg (fun m ↦ m ⟨0, Nat.zero_lt_one⟩) h
    simp [Monomial.wnVar_succ] at this

private lemma wnVar_inj {k : ℕ} {j₁ j₂ : Fin k}
    (h : Monomial.wnVar j₁ = Monomial.wnVar j₂) : j₁ = j₂ := by
  cases k with | zero => exact Fin.elim0 j₁ | succ _ =>
    have := congrArg (fun m ↦ m ⟨0, Nat.zero_lt_one⟩) h
    simp only [Monomial.wnVar_succ, Monomial.var_apply_self, Option.some.injEq,
      Fin.ext_iff] at this
    exact Fin.ext this

private noncomputable def coeffAddHom (X : WeilOne) (m : Monomial X) : Carrier X →+ ℕ where
  toFun a := coeff X a m
  map_zero' := coeff_zero X m
  map_add' a b := coeff_add X a b m

private noncomputable def evalWnCoeffs {k : ℕ} (c₀ : ℕ) (v : Fin k → ℕ) : Carrier (Wₙ k) :=
  (c₀ : Carrier (Wₙ k)) + ∑ j : Fin k, (v j : Carrier (Wₙ k)) * varWn j

private lemma coeff_evalWnCoeffs_one {k : ℕ} (c₀ : ℕ) (v : Fin k → ℕ) :
    coeff (Wₙ k) (evalWnCoeffs c₀ v) (Monomial.one (Wₙ k)) = c₀ := by
  have hs : coeff (Wₙ k) (∑ j : Fin k, (v j : Carrier (Wₙ k)) * varWn j)
      (Monomial.one (Wₙ k)) = 0 := by
    change coeffAddHom (Wₙ k) (Monomial.one (Wₙ k)) _ = 0
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
      change coeff (Wₙ k) ((v j : Carrier (Wₙ k)) * varWn j) (Monomial.one (Wₙ k)) = 0
      rw [varWn_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (wnVar_ne_one j))]
  rw [evalWnCoeffs, coeff_add, coeff_natCast, hs, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    add_zero]

private lemma coeff_evalWnCoeffs_wnVar {k : ℕ} (c₀ : ℕ) (v : Fin k → ℕ) (i : Fin k) :
    coeff (Wₙ k) (evalWnCoeffs c₀ v) (Monomial.wnVar i) = v i := by
  have hs : coeff (Wₙ k) (∑ j : Fin k, (v j : Carrier (Wₙ k)) * varWn j)
      (Monomial.wnVar i) = v i := by
    change coeffAddHom (Wₙ k) (Monomial.wnVar i) _ = v i
    rw [map_sum]
    refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ i)).elim)).trans ?_
    · change coeff (Wₙ k) ((v j : Carrier (Wₙ k)) * varWn j) (Monomial.wnVar i) = 0
      rw [varWn_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_right_iff.mpr (fun h ↦ absurd (wnVar_inj h) hji)]
    · change coeff (Wₙ k) ((v i : Carrier (Wₙ k)) * varWn i) (Monomial.wnVar i) = v i
      rw [varWn_def, ← single_eq_natCast_mul, coeff_single,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  rw [evalWnCoeffs, coeff_add, coeff_natCast, hs,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (wnVar_ne_one i)), zero_add]

private lemma wn_decomp {k : ℕ} (p : Carrier (Wₙ k)) :
    p = evalWnCoeffs (coeff (Wₙ k) p (Monomial.one (Wₙ k)))
      (fun j ↦ coeff (Wₙ k) p (Monomial.wnVar j)) := by
  apply carrier_ext; intro mon
  rcases wn_monomial_cases mon with rfl | ⟨i, rfl⟩ <;>
    simp [coeff_evalWnCoeffs_one, coeff_evalWnCoeffs_wnVar]

private lemma coeff_terminalFrom_w0 (X : WeilOne) (a : Carrier X) :
    coeff W₀ (toRingHom (terminalFrom X) a) (Monomial.one W₀) = coeff X a (Monomial.one X) := by
  induction a using carrier_induction with
  | zero => simp
  | add_single m c a' ih =>
    rw [map_add, coeff_add, coeff_add, ih, toRingHom_terminalFrom_single, coeff_single]
    congr 1; by_cases hm : m = Monomial.one X <;> simp [hm]

/-- `W_{n+m}` satisfies `TypesPullback` over `W₀` along `projLeft n m` and `projRight n m`. -/
theorem typesPullback_wAdd (n m : ℕ) :
    TypesPullback (projLeft n m) (projRight n m) (terminalFrom (Wₙ n)) (terminalFrom (Wₙ m)) := by
  intro x y hxy
  have hc_eq : coeff (Wₙ n) x (Monomial.one (Wₙ n)) = coeff (Wₙ m) y (Monomial.one (Wₙ m)) := by
    have := congrArg (fun a ↦ coeff W₀ a (Monomial.one W₀)) hxy
    rwa [coeff_terminalFrom_w0, coeff_terminalFrom_w0] at this
  have hL (c₀) (v : Fin (n + m) → ℕ) : toRingHom (projLeft n m) (evalWnCoeffs c₀ v) =
      evalWnCoeffs c₀ (fun i : Fin n ↦ v ⟨i.1, by omega⟩) := by
    simp only [evalWnCoeffs, map_add, map_natCast, map_sum, map_mul, toRingHom_projLeft_varWn]
    congr 1; rw [Fin.sum_univ_add]
    have hz : (∑ j : Fin m, (v (Fin.natAdd n j) : Carrier (Wₙ n)) *
        if h : (Fin.natAdd n j).1 < n then (varWn (k := n) ⟨(Fin.natAdd n j).1, h⟩)
        else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with h; · exact absurd h (by simp [Fin.val_natAdd])
      · exact mul_zero _
    rw [hz, add_zero]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h; · rfl
    · exact absurd (by rw [Fin.val_castAdd]; exact i.isLt) h
  have hR (c₀) (v : Fin (n + m) → ℕ) : toRingHom (projRight n m) (evalWnCoeffs c₀ v) =
      evalWnCoeffs c₀ (fun i : Fin m ↦ v ⟨n + i.1, by omega⟩) := by
    simp only [evalWnCoeffs, map_add, map_natCast, map_sum, map_mul, toRingHom_projRight_varWn]
    congr 1; rw [Fin.sum_univ_add]
    have hz : (∑ j : Fin n, (v (Fin.castAdd m j) : Carrier (Wₙ m)) *
        if h : n ≤ (Fin.castAdd m j).1 then
          (varWn (k := m) ⟨(Fin.castAdd m j).1 - n, by omega⟩)
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h; · exact absurd h (by simp [Fin.val_castAdd])
        · exact mul_zero _
    rw [hz, zero_add]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · congr 1; congr 1; exact Fin.ext (by simp [Fin.val_natAdd])
    · exact absurd (by rw [Fin.val_natAdd]; omega) h
  let v : Fin (n + m) → ℕ := fun j ↦
    if hj : j.1 < n then coeff (Wₙ n) x (Monomial.wnVar ⟨j.1, hj⟩)
    else coeff (Wₙ m) y (Monomial.wnVar ⟨j.1 - n, by omega⟩)
  refine ⟨evalWnCoeffs (coeff (Wₙ n) x (Monomial.one (Wₙ n))) v,
    ⟨by rw [hL]; (conv_rhs => rw [wn_decomp x]); congr 1; ext i; simp [v, i.isLt],
     by rw [hR, hc_eq]; (conv_rhs => rw [wn_decomp y]); congr 1; ext i; simp [v]⟩,
    fun p' ⟨h1, h2⟩ ↦ ?_⟩
  rw [wn_decomp p']; congr 1
  · have h0 : coeff (Wₙ n) (toRingHom (projLeft n m) p') (Monomial.one (Wₙ n)) =
        coeff (Wₙ (n + m)) p' (Monomial.one (Wₙ (n + m))) := by
      conv_lhs => rw [wn_decomp p', hL, coeff_evalWnCoeffs_one]
    rw [← h0, h1]
  · ext j; by_cases hj : j.1 < n
    · have hev : coeff (Wₙ n) (toRingHom (projLeft n m) p') (Monomial.wnVar ⟨j.1, hj⟩) =
          coeff (Wₙ (n + m)) p' (Monomial.wnVar j) := by
        conv_lhs => rw [wn_decomp p', hL, coeff_evalWnCoeffs_wnVar]
      rw [← hev, h1]; simp [v, hj]
    · have hev :
          coeff (Wₙ m) (toRingHom (projRight n m) p') (Monomial.wnVar ⟨j.1 - n, by omega⟩) =
            coeff (Wₙ (n + m)) p' (Monomial.wnVar j) := by
        conv_lhs => rw [wn_decomp p', hR, coeff_evalWnCoeffs_wnVar]
        have hidx : (⟨n + (j.1 - n), by omega⟩ : Fin (n + m)) = j := Fin.ext (by dsimp; omega)
        rw [hidx]
      rw [← hev, h2]; simp [v, hj]

private noncomputable def evalW2 (c₀₀ c₁₀ c₀₁ c₁₁ : ℕ) : Carrier (W ⊗ W) :=
  (c₀₀ : Carrier (W ⊗ W)) + (c₁₀ : Carrier (W ⊗ W)) * var (W ⊗ W) 0 0 +
    (c₀₁ : Carrier (W ⊗ W)) * var (W ⊗ W) 1 0 +
    (c₁₁ : Carrier (W ⊗ W)) * (var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0)

/-- The comparison morphism `mu` satisfies `TypesPullback`. -/
theorem typesPullback_mu :
    TypesPullback mu (terminalFrom (Wₙ 2)) ((proj ▷ W) ≫ (λ_ W).hom) zero := by
  intro x y hxy
  let i0 : Fin (W ⊗ W).dims.length := ⟨0, by decide⟩
  let i1 : Fin (W ⊗ W).dims.length := ⟨1, by decide⟩
  let m₀₀ : Monomial (W ⊗ W) := Monomial.one (W ⊗ W)
  let m₁₀ : Monomial (W ⊗ W) := Monomial.var (W ⊗ W) 0 0
  let m₀₁ : Monomial (W ⊗ W) := Monomial.var (W ⊗ W) 1 0
  let m₁₁ : Monomial (W ⊗ W) := ⟨fun _ ↦ some 0⟩
  have hm11_eq : single (W ⊗ W) m₁₁ 1 = var (W ⊗ W) 0 0 * var (W ⊗ W) 1 0 := by
    rw [var_def, var_def, single_mul_single]
    have hmul : Monomial.mul? m₁₀ m₀₁ = some m₁₁ := Monomial.mul?_eq_some_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [m₁₀, m₀₁],
       fun i ↦ by fin_cases i <;> simp [m₁₀, m₀₁, m₁₁] <;> rfl⟩
    rw [hmul, Option.elim_some, mul_one]
  have h01 : m₀₀ ≠ m₁₀ := fun h ↦ by
    have := congrArg (fun m ↦ m i0) h; simp [m₀₀, m₁₀, i0] at this
  have h02 : m₀₀ ≠ m₀₁ := fun h ↦ by
    have := congrArg (fun m ↦ m i1) h; simp [m₀₀, m₀₁, i1] at this
  have h03 : m₀₀ ≠ m₁₁ := fun h ↦ by
    have := congrArg (fun m ↦ m i0) h; simp [m₀₀, m₁₁, i0] at this
  have h12 : m₁₀ ≠ m₀₁ := fun h ↦ by
    have := congrArg (fun m ↦ m i0) h; simp [m₁₀, m₀₁, i0] at this
  have h13 : m₁₀ ≠ m₁₁ := fun h ↦ by
    have := congrArg (fun m ↦ m i1) h; simp [m₁₀, m₁₁, i1] at this
  have h23 : m₀₁ ≠ m₁₁ := fun h ↦ by
    have := congrArg (fun m ↦ m i0) h; simp [m₀₁, m₁₁, i0] at this
  have hm_cases (mon : Monomial (W ⊗ W)) :
      mon = m₀₀ ∨ mon = m₁₀ ∨ mon = m₀₁ ∨ mon = m₁₁ := by
    cases h0 : mon i0 <;> cases h1 : mon i1
    · refine Or.inl (DFunLike.ext _ _ fun i ↦ ?_)
      fin_cases i
      · exact h0.trans (Monomial.one_apply i0).symm
      · exact h1.trans (Monomial.one_apply i1).symm
    · rename_i j; obtain rfl := Fin.eq_zero j
      refine Or.inr (Or.inr (Or.inl (DFunLike.ext _ _ fun i ↦ ?_)))
      fin_cases i
      · exact h0.trans (Monomial.var_apply_ne (by decide) (0 : Fin (W ⊗ W).dims[i1])).symm
      · exact h1.trans (Monomial.var_apply_self i1 0).symm
    · rename_i j; obtain rfl := Fin.eq_zero j
      refine Or.inr (Or.inl (DFunLike.ext _ _ fun i ↦ ?_))
      fin_cases i
      · exact h0.trans (Monomial.var_apply_self i0 0).symm
      · exact h1.trans (Monomial.var_apply_ne (by decide) (0 : Fin (W ⊗ W).dims[i0])).symm
    · rename_i j₁ j₂; obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      refine Or.inr (Or.inr (Or.inr (DFunLike.ext _ _ fun i ↦ ?_)))
      fin_cases i
      · exact h0
      · exact h1
  have hcoeff_evalW2 (c₀₀ c₁₀ c₀₁ c₁₁ : ℕ) :
      coeff (W ⊗ W) (evalW2 c₀₀ c₁₀ c₀₁ c₁₁) m₀₀ = c₀₀ ∧
      coeff (W ⊗ W) (evalW2 c₀₀ c₁₀ c₀₁ c₁₁) m₁₀ = c₁₀ ∧
      coeff (W ⊗ W) (evalW2 c₀₀ c₁₀ c₀₁ c₁₁) m₀₁ = c₀₁ ∧
      coeff (W ⊗ W) (evalW2 c₀₀ c₁₀ c₀₁ c₁₁) m₁₁ = c₁₁ := by
    rw [evalW2, ← hm11_eq, var_def (W ⊗ W) 0 0, var_def (W ⊗ W) 1 0]
    simp only [coeff_add, coeff_natCast, ← single_eq_natCast_mul, coeff_single]
    dsimp only [m₀₀, m₁₀, m₀₁] at h01 h02 h03 h12 h13 h23 ⊢
    simp [h01, h01.symm, h02, h02.symm, h03, h03.symm, h12, h12.symm, h13, h13.symm,
      h23, h23.symm]
  have hx_decomp (a : Carrier (W ⊗ W)) :
      a = evalW2 (coeff (W ⊗ W) a m₀₀) (coeff (W ⊗ W) a m₁₀)
        (coeff (W ⊗ W) a m₀₁) (coeff (W ⊗ W) a m₁₁) := by
    apply carrier_ext; intro mon
    have h := hcoeff_evalW2 (coeff (W ⊗ W) a m₀₀) (coeff (W ⊗ W) a m₁₀)
      (coeff (W ⊗ W) a m₀₁) (coeff (W ⊗ W) a m₁₁)
    rcases hm_cases mon with rfl | rfl | rfl | rfl <;> simp [h]
  have hpi_eval (c₀₀ c₁₀ c₀₁ c₁₁ : ℕ) :
      toRingHom ((proj ▷ W) ≫ (λ_ W).hom) (evalW2 c₀₀ c₁₀ c₀₁ c₁₁) =
        (c₀₀ : Carrier W) + (c₀₁ : Carrier W) * var W 0 0 := by
    have hm00 : toRingHom ((proj ▷ W) ≫ (λ_ W).hom) (var (W ⊗ W) 0 0) = 0 := by
      simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_proj_whiskerRight_0, map_zero]
    have hm01 : toRingHom ((proj ▷ W) ≫ (λ_ W).hom) (var (W ⊗ W) 1 0) = var W 0 0 := by
      have hvar : var (W ⊗ W) 1 0 = toRingHom (inr W W) (var W 0 0) := by
        rw [toRingHom_inr_var]; exact var_congr (Fin.ext (by decide)) rfl
      have hinr : inr W₀ W = 𝟙 W := inr_unit_left W
      rw [hvar, ← RingHom.comp_apply, ← toRingHom_comp, inr_whiskerRight_assoc,
        leftUnitor_hom_eq, hinr]
      change (toRingHom (𝟙 W ≫ 𝟙 W)) (var W 0 0) = var W 0 0; simp
    rw [evalW2]
    simp only [map_add, map_natCast, map_mul, hm00, hm01, mul_zero, zero_mul, add_zero]
  have hc_eq :
      coeff (W ⊗ W) x m₀₀ = coeff W₀ y (Monomial.one W₀) ∧ coeff (W ⊗ W) x m₀₁ = 0 := by
    have hx' := congrArg (toRingHom ((proj ▷ W) ≫ (λ_ W).hom)) (hx_decomp x)
    rw [hpi_eval, hxy, carrier_w0_eq_nat y, map_natCast] at hx'
    have hne : Monomial.one W ≠ Monomial.var W (0 : Fin W.dims.length) 0 := fun h ↦ by
      have hm := congrArg (fun m ↦ m (0 : Fin W.dims.length)) h
      rw [Monomial.one_apply, Monomial.var_apply_self] at hm; cases hm
    have h0 := congrArg (fun u ↦ coeff W u (Monomial.one W)) hx'
    have h1 := congrArg (fun u ↦ coeff W u (Monomial.var W 0 0)) hx'
    rw [coeff_add, coeff_natCast, var_def, ← single_eq_natCast_mul, coeff_single, coeff_natCast]
      at h0 h1
    simp [hne, hne.symm] at h0 h1; exact ⟨h0.symm, h1.symm⟩
  have hmu_eval (a₀) (v : Fin 2 → ℕ) :
      toRingHom mu (evalWnCoeffs a₀ v) = evalW2 a₀ (v 0) 0 (v 1) := by
    simp [evalWnCoeffs, evalW2, Fin.sum_univ_two, add_assoc]
  let p := evalWnCoeffs (coeff (W ⊗ W) x m₀₀)
    (fun j : Fin 2 ↦ if j.1 = 0 then coeff (W ⊗ W) x m₁₀ else coeff (W ⊗ W) x m₁₁)
  refine ⟨p,
    ⟨by
      rw [hmu_eval]; simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      conv_rhs => rw [hx_decomp x, hc_eq.2],
     by
      rw [carrier_w0_eq_nat (toRingHom (terminalFrom (Wₙ 2)) p), coeff_terminalFrom_w0]
      rw [coeff_evalWnCoeffs_one, hc_eq.1, ← carrier_w0_eq_nat]⟩,
    fun p' ⟨h1, _⟩ ↦ ?_⟩
  rw [wn_decomp p']; dsimp only [p]
  have h0 := hmu_eval (coeff (Wₙ 2) p' (Monomial.one (Wₙ 2)))
    (fun j ↦ coeff (Wₙ 2) p' (Monomial.wnVar j))
  rw [← wn_decomp p', h1] at h0; congr 1
  · rw [h0, (hcoeff_evalW2 _ _ _ _).1]
  · ext j; fin_cases j <;> simp [h0, hcoeff_evalW2]

/-- Inductive class of transverse commutative squares in `WeilOne`, closed under whiskering
and transposition. -/
inductive IsTransverseSquare :
    {P X Y Z : WeilOne} → (P ⟶ X) → (P ⟶ Y) → (X ⟶ Z) → (Y ⟶ Z) → Prop where
  | id (X : WeilOne) : IsTransverseSquare (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X)
  | wAdd (n m : ℕ) :
      IsTransverseSquare (projLeft n m) (projRight n m)
        (terminalFrom (Wₙ n)) (terminalFrom (Wₙ m))
  | muLift :
      IsTransverseSquare mu (terminalFrom (Wₙ 2)) ((proj ▷ W) ≫ (λ_ W).hom) zero
  | whiskerLeft (Z : WeilOne) {P X Y W : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y}
      {f : X ⟶ W} {g : Y ⟶ W} : IsTransverseSquare fst snd f g →
        IsTransverseSquare (Z ◁ fst) (Z ◁ snd) (Z ◁ f) (Z ◁ g)
  | whiskerRight (Z : WeilOne) {P X Y W : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y}
      {f : X ⟶ W} {g : Y ⟶ W} : IsTransverseSquare fst snd f g →
        IsTransverseSquare (fst ▷ Z) (snd ▷ Z) (f ▷ Z) (g ▷ Z)
  | transpose {P X Y Z : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} :
      IsTransverseSquare fst snd f g → IsTransverseSquare snd fst g f

namespace IsTransverseSquare

/-- Every transverse square commutes in `WeilOne`. -/
theorem commSq {P X Y Z : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsTransverseSquare fst snd f g) : CommSq fst snd f g := by
  induction h with
  | id _ => exact ⟨rfl⟩
  | wAdd _ _ => exact ⟨isTerminalUnit.hom_ext _ _⟩
  | muLift => exact ⟨mu_whiskerRight_proj⟩
  | whiskerLeft _ _ ih =>
    exact ⟨by
      rw [← MonoidalCategory.whiskerLeft_comp, ih.w, MonoidalCategory.whiskerLeft_comp]⟩
  | whiskerRight _ _ ih =>
    exact ⟨by
      rw [← MonoidalCategory.comp_whiskerRight, ih.w, MonoidalCategory.comp_whiskerRight]⟩
  | transpose _ ih => exact ⟨ih.w.symm⟩

/-- Every transverse square satisfies `TypesPullback`. -/
theorem typesPullback {P X Y Z : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsTransverseSquare fst snd f g) : TypesPullback fst snd f g := by
  induction h with
  | id _ =>
    intro x y hxy
    simp only [toRingHom_id, RingHom.id_apply] at hxy
    exact ⟨x, ⟨by simp, by simpa using hxy⟩, fun p ⟨hp1, _⟩ ↦ by simpa using hp1⟩
  | wAdd n m => exact typesPullback_wAdd n m
  | muLift => exact typesPullback_mu
  | whiskerLeft _ _ ih => exact typesPullback_whiskerLeft ih
  | whiskerRight _ _ ih => exact typesPullback_whiskerRight ih
  | transpose _ ih =>
    intro y x hyx; obtain ⟨p, ⟨hp1, hp2⟩, huniq⟩ := ih x y hyx.symm
    exact ⟨p, ⟨hp2, hp1⟩, fun q ⟨hq1, hq2⟩ ↦ huniq q ⟨hq2, hq1⟩⟩

/-- Every transverse square is a pullback in `WeilOne`. -/
theorem isPullback {P X Y Z : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsTransverseSquare fst snd f g) : IsPullback fst snd f g :=
  isPullback_of_typesPullback h.commSq h.typesPullback

/-- Every transverse square maps to a pullback in `CommSemiRingCat`. -/
theorem isPullback_commSemiRingCat {P X Y Z : WeilOne} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsTransverseSquare fst snd f g) :
    IsPullback (embeddingFunctor.map fst) (embeddingFunctor.map snd)
      (embeddingFunctor.map f) (embeddingFunctor.map g) :=
  isPullback_commSemiRingCat_of_typesPullback h.commSq h.typesPullback

end IsTransverseSquare

/-- `W_{n+m}` is the pullback of `W_n` and `W_m` over `W₀`. -/
theorem isPullback_wAdd (n m : ℕ) :
    IsPullback (projLeft n m) (projRight n m)
      (terminalFrom (Wₙ n)) (terminalFrom (Wₙ m)) :=
  (IsTransverseSquare.wAdd n m).isPullback

/-- `W₂` is the pullback of `W` and `W` over `W₀`. -/
theorem isPullback_wTwo : IsPullback pi₀ pi₁ proj proj := by
  rw [pi₀_def, pi₁_def, proj_def]
  exact isPullback_wAdd 1 1

/-- `mu` exhibits `W₂` as the pullback of `(proj ▷ W) ≫ (λ_ W).hom` and `zero`. -/
theorem isPullback_mu :
    IsPullback mu (terminalFrom (Wₙ 2)) ((proj ▷ W) ≫ (λ_ W).hom) zero :=
  IsTransverseSquare.muLift.isPullback

end WeilOne

end Algebra
