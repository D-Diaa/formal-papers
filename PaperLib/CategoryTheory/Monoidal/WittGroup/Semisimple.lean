/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.WittGroup.SimpleScalars

/-!
# Classification of Quadratic Objects and the Witt Group of a Braided Fusion Category

This module classifies non-singular symmetric quadratic objects and computes the Witt group of a
braided fusion category `C` over an algebraically closed field `k` with `2` invertible:

* Every non-singular symmetric quadratic object `Q : QuadraticObj C` decomposes up to isometry as
  an orthogonal sum `H(L) ⊥ orthSumList S` of a hyperbolic object `H(L)` and a duplicate-free
  orthogonal sum of symmetric simple classes `S` (`QuadraticObj.exists_iso_hyperbolic_orthSumList`).
* Every non-symmetric self-dual simple class (in particular every symplectic class `d_s = -1`)
  occurs with even multiplicity
  (`QuadraticObj.even_simpleMultiplicities_of_not_isSymmetricSimpleClass`), and the underlying
  object `Q.obj` determines `Q` up to isometry (`QuadraticObj.nonempty_iso_of_obj_iso`).
* The classes `WittGroup.mk s.quadraticObj` for `s : SymmetricSimpleClasses C` form a
  `ZMod 2`-basis of `WittGroup C` (`wittGroupBasis`), inducing an explicit `ZMod 2`-linear
  equivalence `wittGroupEquivSymmSimple` with `SymmetricSimpleClasses C → ZMod 2` and
  `Nat.card (WittGroup C) = 2 ^ Nat.card (SymmetricSimpleClasses C)`.

## Main declarations

* `orthSumList`, `QuadraticObj.orthSumSelfIsoHyperbolic`,
  `QuadraticObj.exists_iso_hyperbolic_orthSumList`, `QuadraticObj.simpleMultiplicities_dual`,
  `QuadraticObj.even_simpleMultiplicities_of_not_isSymmetricSimpleClass`,
  `QuadraticObj.nonempty_iso_of_obj_iso`.
* `CategoryTheory.MonoidalCategory.wittGroupToSymmSimpleFinsupp`,
  `CategoryTheory.MonoidalCategory.symmSimpleFinsuppToWittGroup`,
  `CategoryTheory.MonoidalCategory.wittGroupAddEquivSymmSimpleFinsupp`,
  `CategoryTheory.MonoidalCategory.wittGroupBasis`,
  `CategoryTheory.MonoidalCategory.wittGroupAddEquivSymmSimple`,
  `CategoryTheory.MonoidalCategory.wittGroupEquivSymmSimple`,
  `CategoryTheory.MonoidalCategory.natCard_wittGroup`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped ZeroObject

namespace CategoryTheory.MonoidalCategory

universe w v u

/-! ### Classification and isometry uniqueness of quadratic objects -/

section Classification

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C]

/-- Orthogonal sum of the canonical symmetric simple quadratic objects listed in `L`. -/
noncomputable def orthSumList : List (SymmetricSimpleClasses C) → QuadraticObj C
  | [] => QuadraticObj.zero
  | s :: t => s.quadraticObj.orthSum (orthSumList t)

@[simp]
theorem orthSumList_nil : orthSumList (C := C) [] = QuadraticObj.zero :=
  rfl

@[simp]
theorem orthSumList_cons (s : SymmetricSimpleClasses C) (t : List (SymmetricSimpleClasses C)) :
    orthSumList (s :: t) = s.quadraticObj.orthSum (orthSumList t) :=
  rfl

/-- Permuting a list of symmetric simple classes preserves `orthSumList` up to isometry. -/
theorem orthSumList_iso_of_perm {L₁ L₂ : List (SymmetricSimpleClasses C)} (h : L₁.Perm L₂) :
    Nonempty ((orthSumList L₁).Iso (orthSumList L₂)) := by
  induction h with
  | nil => exact ⟨QuadraticObj.Iso.refl _⟩
  | cons x _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(QuadraticObj.Iso.refl x.quadraticObj).orthSum e⟩
  | swap x y l =>
    exact ⟨(QuadraticObj.orthSumAssocIso y.quadraticObj x.quadraticObj (orthSumList l)).symm.trans
      (((QuadraticObj.orthSumCommIso y.quadraticObj x.quadraticObj).orthSum
        (QuadraticObj.Iso.refl (orthSumList l))).trans
        (QuadraticObj.orthSumAssocIso x.quadraticObj y.quadraticObj (orthSumList l)))⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁.trans e₂⟩

@[simp]
theorem WittGroup.mk_orthSumList (L : List (SymmetricSimpleClasses C)) :
    WittGroup.mk (orthSumList L) = (L.map fun s ↦ WittGroup.mk s.quadraticObj).sum := by
  induction L with
  | nil => simp
  | cons s t ih => simp [ih]

/-- Simple multiplicities of `orthSumList L`. -/
theorem simpleMultiplicities_orthSumList [IsFiniteSemisimpleCategory C]
    (L : List (SymmetricSimpleClasses C)) :
    simpleMultiplicities (orthSumList L).obj =
      (L.map fun s ↦ (Finsupp.single s.1 1 : SimpleClasses C →₀ ℕ)).sum := by
  induction L with
  | nil => simp
  | cons s t ih => simp [ih]

/-- A non-symmetric simple class has multiplicity `0` in `orthSumList L`. -/
theorem simpleMultiplicities_orthSumList_of_not_isSymmetric [IsFiniteSemisimpleCategory C]
    (L : List (SymmetricSimpleClasses C)) {s : SimpleClasses C}
    (hns : ¬ IsSymmetricSimpleClass s) :
    simpleMultiplicities (orthSumList L).obj s = 0 := by
  classical
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [orthSumList_cons, QuadraticObj.orthSum_obj, simpleMultiplicities_biprod,
      Finsupp.add_apply, SymmetricSimpleClasses.quadraticObj_obj, simpleMultiplicities_simple,
      SimpleClasses.classOf_repr, Finsupp.single_apply,
      ite_eq_right (fun h : a.1 = s ↦ hns (h ▸ a.2)), zero_add, ih]

/-- For a duplicate-free list `L` of symmetric simple classes, the multiplicity of `t.1` in
`orthSumList L` is `1` if `t ∈ L` and `0` otherwise. -/
theorem simpleMultiplicities_orthSumList_of_nodup [IsFiniteSemisimpleCategory C]
    [DecidableEq (SymmetricSimpleClasses C)]
    {L : List (SymmetricSimpleClasses C)} (hL : L.Nodup) (t : SymmetricSimpleClasses C) :
    simpleMultiplicities (orthSumList L).obj t.1 = if t ∈ L then 1 else 0 := by
  classical
  induction L with
  | nil => simp
  | cons s l ih =>
    rcases List.nodup_cons.1 hL with ⟨hsl, hl⟩
    rw [orthSumList_cons, QuadraticObj.orthSum_obj, simpleMultiplicities_biprod,
      Finsupp.add_apply, SymmetricSimpleClasses.quadraticObj_obj, simpleMultiplicities_simple,
      SimpleClasses.classOf_repr, Finsupp.single_apply, ih hl]
    by_cases hst : s = t
    · subst hst
      have hnot : s ∉ l := hsl
      simp [hnot]
    · have hst1 : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
      have hts : t ≠ s := Ne.symm hst
      simp [hst1, hts]

/-- When `2` is invertible in `k` and `k` is algebraically closed, every quadratic object
satisfies `Q ⊥ Q ≅ H(Q.obj)`. -/
noncomputable def QuadraticObj.orthSumSelfIsoHyperbolic (k : Type w) [Field k] [IsAlgClosed k]
    [Invertible (2 : k)] [Linear k C] [MonoidalLinear k C] (Q : QuadraticObj C) :
    (Q.orthSum Q).Iso (QuadraticObj.hyperbolic Q.obj Q.isWeaklySymmetric) := by
  let i : k := (IsAlgClosed.isSquare (-1 : k)).choose
  have hi : (-1 : k) = i * i := (IsAlgClosed.isSquare (-1 : k)).choose_spec
  have hisq : i ^ 2 = -1 := by rw [sq, ← hi]
  let f : Q.obj ≅ Q.obj :=
    { hom := i • 𝟙 Q.obj
      inv := (-i) • 𝟙 Q.obj
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_neg,
          ← sq, hisq, _root_.neg_neg, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, neg_mul,
          ← sq, hisq, _root_.neg_neg, one_smul] }
  have hiso : Q.Iso Q.neg :=
    { iso := f
      map_form := by
        change (i • 𝟙 Q.obj ⊗ₘ i • 𝟙 Q.obj) ≫ (-Q.form) = Q.form
        rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
          id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
          Linear.smul_comp, Linear.smul_comp, smul_smul, ← sq, hisq, Preadditive.comp_neg,
          Category.id_comp, neg_one_smul, _root_.neg_neg] }
  exact ((QuadraticObj.Iso.refl Q).orthSum hiso).trans (Q.orthSumNegIsoHyperbolic k)

section SemisimpleClassification

variable (k : Type w) [Field k] [IsAlgClosed k] [Invertible (2 : k)]
variable [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]

include k in
omit [Simple (𝟙_ C)] in
/-- **Classification of quadratic objects**: every non-singular quadratic object `Q` is isometric
to `H(L) ⊥ orthSumList S` for some weakly symmetric object `L` and a duplicate-free list `S` of
symmetric simple classes. -/
theorem QuadraticObj.exists_iso_hyperbolic_orthSumList (Q : QuadraticObj C) :
    ∃ (L : C) (hL : IsWeaklySymmetricObj L) (S : List (SymmetricSimpleClasses C)),
      S.Nodup ∧ Nonempty (Q.Iso ((QuadraticObj.hyperbolic L hL).orthSum (orthSumList S))) := by
  classical
  suffices ∀ (n : ℕ) (Q : QuadraticObj C), (simpleMultiplicities Q.obj).degree = n →
      ∃ (L : C) (hL : IsWeaklySymmetricObj L) (S : List (SymmetricSimpleClasses C)),
        S.Nodup ∧ Nonempty (Q.Iso ((QuadraticObj.hyperbolic L hL).orthSum (orthSumList S))) from
    this _ Q rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro Q hn
  by_cases h0 : IsZero Q.obj
  · refine ⟨0, isWeaklySymmetricObj_zero, [], List.nodup_nil, ⟨?_⟩⟩
    have hq0 : Q.Iso QuadraticObj.zero :=
      ⟨h0.isoZero, (Functor.map_isZero (tensorLeft Q.obj) h0).eq_of_src _ _⟩
    exact hq0.trans ((QuadraticObj.hyperbolicZeroIso (C := C)).symm.trans
      (QuadraticObj.orthSumZeroIso _).symm)
  by_cases hdiag : ∃ (s : SimpleClasses C) (ι : s.repr ⟶ Q.obj), (ι ⊗ₘ ι) ≫ Q.form ≠ 0
  · -- Case 1: some simple subobject carries a nonzero (hence non-singular symmetric) form.
    obtain ⟨s, ι, hι⟩ := hdiag
    let b_s : s.repr ⊗ s.repr ⟶ 𝟙_ C := (ι ⊗ₘ ι) ≫ Q.form
    have hsym : IsSymmetricForm b_s := Q.symm.pullback ι
    have hns : IsNonsingularForm b_s := by
      rw [isNonsingularForm_def]
      have hne : formToRightDual b_s ≠ 0 := fun h ↦ hι <| by
        change b_s = 0
        rw [← formToRightDual_whiskerRight_comp_evaluation b_s, h,
          MonoidalPreadditive.zero_whiskerRight, zero_comp]
      exact isIso_of_hom_simple hne
    let s' : SymmetricSimpleClasses C := ⟨s, ⟨b_s, hsym, hns⟩⟩
    obtain ⟨Q_K, ⟨eSplit⟩⟩ := Q.orthSplitIso ι hns
    have hdeg : (simpleMultiplicities Q_K.obj).degree < n := by
      have hm := simpleMultiplicities_eq_of_iso eSplit.iso
      rw [QuadraticObj.orthSum_obj, simpleMultiplicities_biprod] at hm
      have hd := congrArg Finsupp.degree hm
      rw [map_add, hn, show simpleMultiplicities s.repr = Finsupp.single s 1 from by
        rw [simpleMultiplicities_simple, SimpleClasses.classOf_repr],
        Finsupp.degree_single] at hd
      omega
    obtain ⟨L, hL, S, hSnodup, ⟨eK⟩⟩ := ih _ hdeg Q_K rfl
    obtain ⟨es⟩ := QuadraticObj.nonempty_iso_symmetricSimple_of_iso k
      (s := s') ⟨s.repr, b_s, hsym, hns⟩ (CategoryTheory.Iso.refl s.repr)
    have e1 : Q.Iso (s'.quadraticObj.orthSum
        ((QuadraticObj.hyperbolic L hL).orthSum (orthSumList S))) :=
      eSplit.trans (es.orthSum eK)
    by_cases hmem : s' ∈ S
    · -- Cancel the duplicate copy of `s'` into `H(s'.1.repr)`.
      have hperm : S.Perm (s' :: S.erase s') := (List.perm_cons_erase hmem)
      obtain ⟨ePerm⟩ := orthSumList_iso_of_perm hperm
      have hnodup' : (S.erase s').Nodup := hSnodup.erase s'
      refine ⟨L ⊞ s'.1.repr, hL.biprod s'.quadraticObj.isWeaklySymmetric, S.erase s', hnodup',
        ⟨?_⟩⟩
      let Qs := s'.quadraticObj
      let HL := QuadraticObj.hyperbolic L hL
      let OS' := orthSumList (S.erase s')
      have e2 : (Qs.orthSum (HL.orthSum (orthSumList S))).Iso
          ((HL.orthSum (Qs.orthSum Qs)).orthSum OS') :=
        ((QuadraticObj.Iso.refl Qs).orthSum ((QuadraticObj.Iso.refl HL).orthSum ePerm)).trans <|
          (QuadraticObj.orthSumAssocIso Qs HL (Qs.orthSum OS')).symm.trans <|
            ((QuadraticObj.orthSumCommIso Qs HL).orthSum (QuadraticObj.Iso.refl _)).trans <|
              (QuadraticObj.orthSumAssocIso HL Qs (Qs.orthSum OS')).trans <|
                ((QuadraticObj.Iso.refl HL).orthSum
                  (QuadraticObj.orthSumAssocIso Qs Qs OS').symm).trans <|
                  (QuadraticObj.orthSumAssocIso HL (Qs.orthSum Qs) OS').symm
      have e3 : (HL.orthSum (Qs.orthSum Qs)).Iso
          (QuadraticObj.hyperbolic (L ⊞ s'.1.repr) (hL.biprod Qs.isWeaklySymmetric)) :=
        ((QuadraticObj.Iso.refl HL).orthSum (Qs.orthSumSelfIsoHyperbolic k)).trans
          (QuadraticObj.hyperbolicBiprodIso L s'.1.repr hL Qs.isWeaklySymmetric).symm
      exact e1.trans (e2.trans (e3.orthSum (QuadraticObj.Iso.refl OS')))
    · refine ⟨L, hL, s' :: S, List.nodup_cons.2 ⟨hmem, hSnodup⟩, ⟨?_⟩⟩
      exact e1.trans <|
        (QuadraticObj.orthSumAssocIso s'.quadraticObj _ _).symm.trans <|
          ((QuadraticObj.orthSumCommIso s'.quadraticObj _).orthSum
            (QuadraticObj.Iso.refl _)).trans
            (QuadraticObj.orthSumAssocIso _ s'.quadraticObj _)
  · -- Case 2: every simple subobject is isotropic; pair two simple subobjects into `H(X)`.
    push Not at hdiag
    obtain ⟨S₀, hS₀, f₁, hf₁⟩ := exists_simple_hom_ne_zero h0
    let s₁ : SimpleClasses C := SimpleClasses.classOf S₀
    let ι₁ : s₁.repr ⟶ Q.obj := (SimpleClasses.classOfReprIso S₀).hom ≫ f₁
    have hι₁ : ι₁ ≠ 0 := fun h ↦ hf₁ ((cancel_epi (SimpleClasses.classOfReprIso S₀).hom).1
      (by simpa [ι₁] using h))
    have hex₂ : ∃ (s₂ : SimpleClasses C) (ι₂ : s₂.repr ⟶ Q.obj), (ι₂ ⊗ₘ ι₁) ≫ Q.form ≠ 0 := by
      by_contra hno
      push Not at hno
      have hzero : Q.obj ◁ ι₁ ≫ Q.form = 0 := by
        refine (tensorRight s₁.repr).hom_ext_of_simple fun T _ g ↦ ?_
        rw [comp_zero]
        have hg : ((SimpleClasses.classOfReprIso T).hom ≫ g ⊗ₘ ι₁) ≫ Q.form = 0 :=
          hno (SimpleClasses.classOf T) ((SimpleClasses.classOfReprIso T).hom ≫ g)
        have h1 := congrArg ((SimpleClasses.classOfReprIso T).inv ▷ s₁.repr ≫ ·) hg
        rw [comp_zero, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
          Iso.inv_hom_id_assoc] at h1
        exact h1
      have hmate : (formToRightDual Q.form ≫ ι₁ᘁ) ▷ s₁.repr ≫ ε_ s₁.repr s₁.reprᘁ = 0 := by
        rw [comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, formToRightDual_whiskerRight_comp_evaluation, hzero]
      have hfm : formToRightDual Q.form ≫ ι₁ᘁ = 0 :=
        ExactPairing.rightHom_ext (X := s₁.repr) (by simpa using hmate)
      have : IsIso (formToRightDual Q.form) := Q.nonsingular
      have hι₁m : ι₁ᘁ = 0 := (cancel_epi (formToRightDual Q.form)).1 (by simpa using hfm)
      exact hι₁ (CategoryTheory.rightAdjointMate_injective
        (hι₁m.trans TauCeti.rightAdjointMate_zero.symm))
    obtain ⟨s₂, ι₂, hι₂⟩ := hex₂
    let p : s₂.repr ⊗ s₁.repr ⟶ 𝟙_ C := (ι₂ ⊗ₘ ι₁) ≫ Q.form
    let φ : s₂.repr ⟶ s₁.reprᘁ :=
      tensorRightHomEquiv s₂.repr s₁.repr s₁.reprᘁ (𝟙_ C) p ≫ (λ_ s₁.reprᘁ).hom
    have hφev : φ ▷ s₁.repr ≫ ε_ s₁.repr s₁.reprᘁ = p := by
      have h := (tensorRightHomEquiv s₂.repr s₁.repr s₁.reprᘁ (𝟙_ C)).symm_apply_apply p
      simpa [φ, tensorRightHomEquiv, unitors_inv_equal] using h
    have hφ0 : φ ≠ 0 := fun h ↦ hι₂ <| by
      change p = 0
      rw [← hφev, h, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    have : IsIso φ := isIso_of_hom_simple hφ0
    let ι₂' : s₁.reprᘁ ⟶ Q.obj := inv φ ≫ ι₂
    have h11 : (ι₁ ⊗ₘ ι₁) ≫ Q.form = 0 := hdiag s₁ ι₁
    have h22 : (ι₂' ⊗ₘ ι₂') ≫ Q.form = 0 := by
      dsimp only [ι₂']
      rw [← tensorHom_comp_tensorHom_assoc, hdiag s₂ ι₂, comp_zero]
    have h21 : (ι₂' ⊗ₘ ι₁) ≫ Q.form = ε_ s₁.repr s₁.reprᘁ := by
      have hsplit : (inv φ ≫ ι₂) ⊗ₘ ι₁ = inv φ ▷ s₁.repr ≫ (ι₂ ⊗ₘ ι₁) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      change ((inv φ ≫ ι₂) ⊗ₘ ι₁) ≫ Q.form = ε_ s₁.repr s₁.reprᘁ
      rw [hsplit, Category.assoc]
      change inv φ ▷ s₁.repr ≫ p = ε_ s₁.repr s₁.reprᘁ
      rw [← hφev, ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
    have h12 : (ι₁ ⊗ₘ ι₂') ≫ Q.form = (β_ s₁.repr s₁.reprᘁ).hom ≫ ε_ s₁.repr s₁.reprᘁ := by
      rw [← Q.symm, braiding_naturality_assoc, h21]
    have hws : IsWeaklySymmetricObj s₁.repr := by
      rw [isWeaklySymmetricObj_def, ← h12, ← braiding_naturality_assoc, Q.symm, h21]
    let u : s₁.repr ⊞ s₁.reprᘁ ⟶ Q.obj := biprod.desc ι₁ ι₂'
    have hu_eq : u = biprod.fst ≫ ι₁ + biprod.snd ≫ ι₂' := by
      apply biprod.hom_ext' <;> simp [u]
    have huf : (u ⊗ₘ u) ≫ Q.form = hyperbolicForm s₁.repr := by
      rw [hu_eq, MonoidalPreadditive.add_tensor, MonoidalPreadditive.tensor_add,
        MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.add_comp,
        Preadditive.add_comp]
      have ha : (biprod.fst (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₁ ⊗ₘ
          biprod.fst (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₁) ≫ Q.form = 0 := by
        rw [← tensorHom_comp_tensorHom_assoc, h11, comp_zero]
      have hb : (biprod.snd (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₂' ⊗ₘ
          biprod.snd (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₂') ≫ Q.form = 0 := by
        rw [← tensorHom_comp_tensorHom_assoc, h22, comp_zero]
      have hab : (biprod.fst (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₁ ⊗ₘ
          biprod.snd (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₂') ≫ Q.form =
          (biprod.fst ⊗ₘ biprod.snd) ≫ (β_ s₁.repr s₁.reprᘁ).hom ≫ ε_ s₁.repr s₁.reprᘁ := by
        rw [← tensorHom_comp_tensorHom_assoc, h12]
      have hba : (biprod.snd (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₂' ⊗ₘ
          biprod.fst (X := s₁.repr) (Y := s₁.reprᘁ) ≫ ι₁) ≫ Q.form =
          (biprod.snd ⊗ₘ biprod.fst) ≫ ε_ s₁.repr s₁.reprᘁ := by
        rw [← tensorHom_comp_tensorHom_assoc, h21]
      rw [ha, hb, hab, hba, zero_add, add_zero, hyperbolicForm_def, add_comm]
    have hns : IsNonsingularForm ((u ⊗ₘ u) ≫ Q.form) := by
      rw [huf]
      exact (QuadraticObj.hyperbolic s₁.repr hws).nonsingular
    obtain ⟨Q_K, ⟨eSplit⟩⟩ := Q.orthSplitIso u hns
    have hdeg : (simpleMultiplicities Q_K.obj).degree < n := by
      have hm := simpleMultiplicities_eq_of_iso eSplit.iso
      rw [QuadraticObj.orthSum_obj, simpleMultiplicities_biprod] at hm
      have hd := congrArg Finsupp.degree hm
      rw [map_add, hn, simpleMultiplicities_biprod, map_add,
        simpleMultiplicities_simple, simpleMultiplicities_simple,
        Finsupp.degree_single, Finsupp.degree_single] at hd
      omega
    obtain ⟨L, hL, S, hSnodup, ⟨eK⟩⟩ := ih _ hdeg Q_K rfl
    have eHyp : ({ obj := s₁.repr ⊞ s₁.reprᘁ
                   form := (u ⊗ₘ u) ≫ Q.form
                   symm := Q.symm.pullback u
                   nonsingular := hns } : QuadraticObj C).Iso
        (QuadraticObj.hyperbolic s₁.repr hws) :=
      ⟨CategoryTheory.Iso.refl _, by
        change (𝟙 (s₁.repr ⊞ s₁.reprᘁ) ⊗ₘ 𝟙 (s₁.repr ⊞ s₁.reprᘁ)) ≫ hyperbolicForm s₁.repr =
          (u ⊗ₘ u) ≫ Q.form
        rw [id_tensorHom_id, Category.id_comp]
        exact huf.symm⟩
    refine ⟨s₁.repr ⊞ L, hws.biprod hL, S, hSnodup, ⟨?_⟩⟩
    exact eSplit.trans <|
      (eHyp.orthSum eK).trans <|
        (QuadraticObj.orthSumAssocIso _ _ _).symm.trans
          ((QuadraticObj.hyperbolicBiprodIso s₁.repr L hws hL).symm.orthSum
            (QuadraticObj.Iso.refl _))

omit [Field k] [IsAlgClosed k] [Invertible (2 : k)] [Linear k C] [MonoidalLinear k C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] in
/-- The simple multiplicities of a non-singular quadratic object are invariant under duality. -/
theorem QuadraticObj.simpleMultiplicities_dual (Q : QuadraticObj C) (s : SimpleClasses C) :
    simpleMultiplicities Q.obj s.dual = simpleMultiplicities Q.obj s := by
  rw [← simpleMultiplicities_rightDual, ← simpleMultiplicities_eq_of_iso Q.formIso]

include k in
/-- Every non-symmetric self-dual simple class occurs with even multiplicity in any non-singular
quadratic object. In particular, symplectic (`d_s = -1`) simple classes occur with even
multiplicity. -/
theorem QuadraticObj.even_simpleMultiplicities_of_not_isSymmetricSimpleClass
    (Q : QuadraticObj C) {s : SimpleClasses C} (hs : IsSelfDualClass s)
    (hns : ¬ IsSymmetricSimpleClass s) :
    Even (simpleMultiplicities Q.obj s) := by
  obtain ⟨L, hL, S, _, ⟨e⟩⟩ := Q.exists_iso_hyperbolic_orthSumList k
  have hm := congrArg (fun f : SimpleClasses C →₀ ℕ ↦ f s) (simpleMultiplicities_eq_of_iso e.iso)
  rw [QuadraticObj.orthSum_obj, simpleMultiplicities_biprod, Finsupp.add_apply,
    QuadraticObj.hyperbolic_obj, simpleMultiplicities_biprod, Finsupp.add_apply,
    simpleMultiplicities_rightDual, (isSelfDualClass_def s).1 hs,
    simpleMultiplicities_orthSumList_of_not_isSymmetric S hns, add_zero] at hm
  exact ⟨simpleMultiplicities L s, hm⟩

private theorem exists_hyperbolic_iso_normalized (r : SimpleClasses C → SimpleClasses C → Prop)
    (htotal : ∀ s t, r s t ∨ r t s) (M : C) (hM : IsWeaklySymmetricObj M) :
    ∃ (M' : C) (hM' : IsWeaklySymmetricObj M'),
      (∀ s : SimpleClasses C, simpleMultiplicities M' s ≠ 0 → r s s.dual) ∧
      Nonempty ((QuadraticObj.hyperbolic M hM).Iso (QuadraticObj.hyperbolic M' hM')) := by
  classical
  suffices ∀ (n : ℕ) (M : C) (hM : IsWeaklySymmetricObj M),
      (simpleMultiplicities M).degree = n →
      ∃ (M' : C) (hM' : IsWeaklySymmetricObj M'),
        (∀ s : SimpleClasses C, simpleMultiplicities M' s ≠ 0 → r s s.dual) ∧
        Nonempty ((QuadraticObj.hyperbolic M hM).Iso (QuadraticObj.hyperbolic M' hM')) from
    this _ M hM rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro M hM hn
  by_cases h0 : IsZero M
  · refine ⟨0, isWeaklySymmetricObj_zero, by simp, ⟨?_⟩⟩
    exact QuadraticObj.hyperbolicIsoOfIso h0.isoZero hM isWeaklySymmetricObj_zero
  obtain ⟨S₀, _, f, hf⟩ := exists_simple_hom_ne_zero h0
  let s := SimpleClasses.classOf S₀
  let ι : s.repr ⟶ M := (SimpleClasses.classOfReprIso S₀).hom ≫ f
  have hι : ι ≠ 0 := fun h ↦ hf ((cancel_epi (SimpleClasses.classOfReprIso S₀).hom).1
    (by simpa [ι] using h))
  have := isSplitMono_of_nonzero_from_simple hι
  let π : M ⟶ s.repr := retraction ι
  have hιπ : ι ≫ π = 𝟙 s.repr := IsSplitMono.id ι
  let K := kernel π
  let κ := kernel.ι π
  let ρ : M ⟶ K :=
    kernel.lift π (𝟙 M - π ≫ ι) (by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hιπ, Category.comp_id, sub_self])
  have hρκ : ρ ≫ κ = 𝟙 M - π ≫ ι := kernel.lift_ι π _ _
  have hιρ : ι ≫ ρ = 0 := by
    rw [← cancel_mono κ, Category.assoc, hρκ, zero_comp, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hιπ, Category.id_comp, sub_self]
  have hκρ : κ ≫ ρ = 𝟙 K := by
    rw [← cancel_mono κ, Category.assoc, hρκ, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, ← Category.assoc, kernel.condition, zero_comp, sub_zero]
  let eSplit : M ≅ s.repr ⊞ K :=
    { hom := biprod.lift π ρ
      inv := biprod.desc ι κ
      hom_inv_id := by rw [biprod.lift_desc, hρκ, add_sub_cancel]
      inv_hom_id := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext <;> simp [hιπ, hιρ]
        · apply biprod.hom_ext <;> simp [κ, hκρ] }
  have hwsSplit : IsWeaklySymmetricObj (s.repr ⊞ K) := hM.of_iso eSplit
  have hwsS : IsWeaklySymmetricObj s.repr := hwsSplit.of_biprod_left
  have hwsK : IsWeaklySymmetricObj K := hwsSplit.of_biprod_right
  have hdegK : (simpleMultiplicities K).degree < n := by
    have hm := congrArg Finsupp.degree (simpleMultiplicities_eq_of_iso eSplit)
    rw [hn, simpleMultiplicities_biprod, map_add, simpleMultiplicities_simple,
      SimpleClasses.classOf_repr, Finsupp.degree_single] at hm
    omega
  obtain ⟨K', hK', hK'r, ⟨eK⟩⟩ := ih _ hdegK K hwsK rfl
  rcases htotal s s.dual with hrs | hrsd
  · refine ⟨s.repr ⊞ K', hwsS.biprod hK', ?_, ⟨?_⟩⟩
    · intro t ht
      rw [simpleMultiplicities_biprod, Finsupp.add_apply, simpleMultiplicities_simple,
        SimpleClasses.classOf_repr, Finsupp.single_apply] at ht
      by_cases hst : s = t
      · exact hst ▸ hrs
      · rw [ite_eq_right hst, zero_add] at ht
        exact hK'r t ht
    · exact (QuadraticObj.hyperbolicIsoOfIso eSplit hM hwsSplit).trans <|
        (QuadraticObj.hyperbolicBiprodIso s.repr K hwsS hwsK).trans <|
          ((QuadraticObj.Iso.refl _).orthSum eK).trans
            (QuadraticObj.hyperbolicBiprodIso s.repr K' hwsS hK').symm
  · have hwsSd : IsWeaklySymmetricObj s.dual.repr :=
      ((isWeaklySymmetricObj_rightDual_iff s.repr).2 hwsS).of_iso s.dualReprIso.symm
    have eSd : (QuadraticObj.hyperbolic s.repr hwsS).Iso
        (QuadraticObj.hyperbolic s.dual.repr hwsSd) :=
      (QuadraticObj.hyperbolicRightDualIso s.repr hwsS).trans
        (QuadraticObj.hyperbolicIsoOfIso s.dualReprIso.symm _ hwsSd)
    refine ⟨s.dual.repr ⊞ K', hwsSd.biprod hK', ?_, ⟨?_⟩⟩
    · intro t ht
      rw [simpleMultiplicities_biprod, Finsupp.add_apply, simpleMultiplicities_simple,
        SimpleClasses.classOf_repr, Finsupp.single_apply] at ht
      by_cases hst : s.dual = t
      · rw [← hst, SimpleClasses.dual_dual]
        exact hrsd
      · rw [ite_eq_right hst, zero_add] at ht
        exact hK'r t ht
    · exact (QuadraticObj.hyperbolicIsoOfIso eSplit hM hwsSplit).trans <|
        (QuadraticObj.hyperbolicBiprodIso s.repr K hwsS hwsK).trans <|
          (eSd.orthSum eK).trans
            (QuadraticObj.hyperbolicBiprodIso s.dual.repr K' hwsSd hK').symm

include k in
/-- **Uniqueness up to isometry from the underlying object**: in a braided fusion category over
an algebraically closed field with `2` invertible, two non-singular quadratic objects with
isomorphic underlying objects are isometric. -/
theorem QuadraticObj.nonempty_iso_of_obj_iso {Q₁ Q₂ : QuadraticObj C} (e : Q₁.obj ≅ Q₂.obj) :
    Nonempty (Q₁.Iso Q₂) := by
  classical
  obtain ⟨L₁, hL₁, S₁, hS₁, ⟨e₁⟩⟩ := Q₁.exists_iso_hyperbolic_orthSumList k
  obtain ⟨L₂, hL₂, S₂, hS₂, ⟨e₂⟩⟩ := Q₂.exists_iso_hyperbolic_orthSumList k
  have hm_eq : simpleMultiplicities Q₁.obj = simpleMultiplicities Q₂.obj :=
    simpleMultiplicities_eq_of_iso e
  have hperm : S₁.Perm S₂ := by
    rw [List.perm_ext_iff_of_nodup hS₁ hS₂]
    intro t
    have h1 := congrArg (fun f : SimpleClasses C →₀ ℕ ↦ f t.1)
      (simpleMultiplicities_eq_of_iso e₁.iso)
    have h2 := congrArg (fun f : SimpleClasses C →₀ ℕ ↦ f t.1)
      (simpleMultiplicities_eq_of_iso e₂.iso)
    rw [QuadraticObj.orthSum_obj, simpleMultiplicities_biprod, Finsupp.add_apply,
      QuadraticObj.hyperbolic_obj, simpleMultiplicities_biprod, Finsupp.add_apply,
      simpleMultiplicities_rightDual, (isSelfDualClass_def t.1).1 t.isSelfDual,
      ← two_mul, simpleMultiplicities_orthSumList_of_nodup hS₁ t] at h1
    rw [QuadraticObj.orthSum_obj, simpleMultiplicities_biprod, Finsupp.add_apply,
      QuadraticObj.hyperbolic_obj, simpleMultiplicities_biprod, Finsupp.add_apply,
      simpleMultiplicities_rightDual, (isSelfDualClass_def t.1).1 t.isSelfDual,
      ← two_mul, simpleMultiplicities_orthSumList_of_nodup hS₂ t] at h2
    have h12 : simpleMultiplicities Q₁.obj t.1 = simpleMultiplicities Q₂.obj t.1 :=
      congrFun (congrArg DFunLike.coe hm_eq) t.1
    rw [h1, h2] at h12
    by_cases ht1 : t ∈ S₁ <;> by_cases ht2 : t ∈ S₂ <;> simp_all <;> omega
  obtain ⟨eS⟩ := orthSumList_iso_of_perm hperm
  have hhyp_mult : simpleMultiplicities (L₁ ⊞ L₁ᘁ) = simpleMultiplicities (L₂ ⊞ L₂ᘁ) := by
    have h1 : simpleMultiplicities Q₁.obj =
        simpleMultiplicities (L₁ ⊞ L₁ᘁ) + simpleMultiplicities (orthSumList S₁).obj := by
      simpa [QuadraticObj.orthSum_obj, QuadraticObj.hyperbolic_obj] using
        simpleMultiplicities_eq_of_iso e₁.iso
    have h2 : simpleMultiplicities Q₂.obj =
        simpleMultiplicities (L₂ ⊞ L₂ᘁ) + simpleMultiplicities (orthSumList S₂).obj := by
      simpa [QuadraticObj.orthSum_obj, QuadraticObj.hyperbolic_obj] using
        simpleMultiplicities_eq_of_iso e₂.iso
    have hS_mult : simpleMultiplicities (orthSumList S₁).obj =
        simpleMultiplicities (orthSumList S₂).obj :=
      simpleMultiplicities_eq_of_iso eS.iso
    rw [hm_eq, h2, ← hS_mult] at h1
    exact add_right_cancel h1.symm
  let _ : LinearOrder (SimpleClasses C) := linearOrderOfSTO WellOrderingRel
  obtain ⟨L₁', hL₁', hnorm₁, ⟨eL₁⟩⟩ :=
    exists_hyperbolic_iso_normalized (· ≤ ·) le_total L₁ hL₁
  obtain ⟨L₂', hL₂', hnorm₂, ⟨eL₂⟩⟩ :=
    exists_hyperbolic_iso_normalized (· ≤ ·) le_total L₂ hL₂
  have hhyp_mult' : simpleMultiplicities (L₁' ⊞ L₁'ᘁ) = simpleMultiplicities (L₂' ⊞ L₂'ᘁ) := by
    calc simpleMultiplicities (L₁' ⊞ L₁'ᘁ)
        = simpleMultiplicities (L₁ ⊞ L₁ᘁ) := (simpleMultiplicities_eq_of_iso eL₁.iso).symm
      _ = simpleMultiplicities (L₂ ⊞ L₂ᘁ) := hhyp_mult
      _ = simpleMultiplicities (L₂' ⊞ L₂'ᘁ) := simpleMultiplicities_eq_of_iso eL₂.iso
  have hL'_mult : simpleMultiplicities L₁' = simpleMultiplicities L₂' := by
    ext s
    have hs := congrArg (fun f : SimpleClasses C →₀ ℕ ↦ f s) hhyp_mult'
    simp only [simpleMultiplicities_biprod, Finsupp.add_apply,
      simpleMultiplicities_rightDual] at hs
    rcases lt_trichotomy s s.dual with hlt | heq | hgt
    · have h1d : simpleMultiplicities L₁' s.dual = 0 := by
        by_contra hne
        have := hnorm₁ s.dual hne
        rw [SimpleClasses.dual_dual] at this
        exact not_le_of_gt hlt this
      have h2d : simpleMultiplicities L₂' s.dual = 0 := by
        by_contra hne
        have := hnorm₂ s.dual hne
        rw [SimpleClasses.dual_dual] at this
        exact not_le_of_gt hlt this
      omega
    · rw [← heq] at hs
      omega
    · have h1 : simpleMultiplicities L₁' s = 0 := by
        by_contra hne
        exact not_le_of_gt hgt (hnorm₁ s hne)
      have h2 : simpleMultiplicities L₂' s = 0 := by
        by_contra hne
        exact not_le_of_gt hgt (hnorm₂ s hne)
      rw [h1, h2]
  obtain ⟨eL'⟩ := (nonempty_iso_iff_simpleMultiplicities_eq L₁' L₂').2 hL'_mult
  have eHyp : (QuadraticObj.hyperbolic L₁ hL₁).Iso (QuadraticObj.hyperbolic L₂ hL₂) :=
    eL₁.trans ((QuadraticObj.hyperbolicIsoOfIso eL' hL₁' hL₂').trans eL₂.symm)
  exact ⟨e₁.trans ((eHyp.orthSum eS).trans e₂.symm)⟩

end SemisimpleClassification

end Classification

/-! ### `ZMod 2`-basis and cardinality of `WittGroup C` -/

section WittGroupBasis

variable (k : Type w) [Field k] [IsAlgClosed k] [Invertible (2 : k)]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]

/-- The multiplicity-mod-2 coordinate map `WittGroup C →+ (SymmetricSimpleClasses C →₀ ZMod 2)`,
sending `WittGroup.mk Q` to `s ↦ (simpleMultiplicities Q.obj s.1 : ZMod 2)`. -/
noncomputable def wittGroupToSymmSimpleFinsupp :
    WittGroup C →+ (SymmetricSimpleClasses C →₀ ZMod 2) :=
  WittGroup.lift
    (fun Q ↦ Finsupp.comapDomain Subtype.val
      ((simpleMultiplicities Q.obj).mapRange (fun n : ℕ ↦ (n : ZMod 2)) (Nat.cast_zero))
      Subtype.val_injective.injOn)
    (fun _ _ e ↦ by
      ext s
      simp [simpleMultiplicities_eq_of_iso e.iso])
    (fun Q₁ Q₂ ↦ by
      ext s
      simp)
    (fun M hM ↦ by
      ext s
      simp only [Finsupp.comapDomain_apply, Finsupp.mapRange_apply, QuadraticObj.hyperbolic_obj,
        simpleMultiplicities_biprod, Finsupp.add_apply, simpleMultiplicities_rightDual,
        (isSelfDualClass_def s.1).1 s.isSelfDual, Nat.cast_add, Finsupp.zero_apply]
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul])

@[simp]
theorem wittGroupToSymmSimpleFinsupp_mk (Q : QuadraticObj C) (s : SymmetricSimpleClasses C) :
    wittGroupToSymmSimpleFinsupp (WittGroup.mk Q) s =
      (simpleMultiplicities Q.obj s.1 : ZMod 2) := by
  simp [wittGroupToSymmSimpleFinsupp]

/-- The inverse map `(SymmetricSimpleClasses C →₀ ZMod 2) →+ WittGroup C`, sending
`Finsupp.single s 1` to `WittGroup.mk s.quadraticObj`. -/
noncomputable def symmSimpleFinsuppToWittGroup :
    (SymmetricSimpleClasses C →₀ ZMod 2) →+ WittGroup C :=
  let _ : Module (ZMod 2) (WittGroup C) := WittGroup.zmodTwoModuleOfIsAlgClosed k
  (Finsupp.linearCombination (ZMod 2) fun s : SymmetricSimpleClasses C ↦
    WittGroup.mk s.quadraticObj).toAddMonoidHom

omit [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] in
@[simp]
theorem symmSimpleFinsuppToWittGroup_single (s : SymmetricSimpleClasses C) (a : ZMod 2) :
    symmSimpleFinsuppToWittGroup k (Finsupp.single s a) =
      if a = 0 then 0 else WittGroup.mk s.quadraticObj := by
  let _ : Module (ZMod 2) (WittGroup C) := WittGroup.zmodTwoModuleOfIsAlgClosed k
  change (Finsupp.linearCombination (ZMod 2) fun t : SymmetricSimpleClasses C ↦
    WittGroup.mk t.quadraticObj) (Finsupp.single s a) = _
  rw [Finsupp.linearCombination_single]
  rfl

/-- Additive equivalence `WittGroup C ≃+ (SymmetricSimpleClasses C →₀ ZMod 2)` for any braided
fusion category (without assuming finiteness of `SimpleClasses C`). -/
noncomputable def wittGroupAddEquivSymmSimpleFinsupp :
    WittGroup C ≃+ (SymmetricSimpleClasses C →₀ ZMod 2) :=
  AddMonoidHom.toAddEquiv
    (wittGroupToSymmSimpleFinsupp (C := C))
    (symmSimpleFinsuppToWittGroup k)
    (by
      ext Q
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      classical
      obtain ⟨L, hL, S, _, ⟨e⟩⟩ := Q.exists_iso_hyperbolic_orthSumList k
      rw [WittGroup.mk_eq_of_iso e, WittGroup.mk_orthSum, WittGroup.mk_hyperbolic, zero_add]
      have hcoord : wittGroupToSymmSimpleFinsupp (WittGroup.mk (orthSumList S)) =
          (S.map fun s ↦ Finsupp.single s (1 : ZMod 2)).sum := by
        rw [WittGroup.mk_orthSumList, map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun s _ ↦ ?_
        ext t
        change wittGroupToSymmSimpleFinsupp (WittGroup.mk s.quadraticObj) t =
          Finsupp.single s (1 : ZMod 2) t
        rw [wittGroupToSymmSimpleFinsupp_mk, SymmetricSimpleClasses.quadraticObj_obj,
          simpleMultiplicities_simple, SimpleClasses.classOf_repr, Finsupp.single_apply,
          Finsupp.single_apply]
        by_cases hst : s = t
        · subst hst; simp
        · have hst1 : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
          simp [hst, hst1]
      rw [hcoord, map_list_sum, List.map_map, WittGroup.mk_orthSumList]
      congr 1
      refine List.map_congr_left fun s _ ↦ ?_
      change symmSimpleFinsuppToWittGroup k (Finsupp.single s (1 : ZMod 2)) =
        WittGroup.mk s.quadraticObj
      rw [symmSimpleFinsuppToWittGroup_single, ite_eq_right one_ne_zero])
    (by
      refine Finsupp.addHom_ext fun s a ↦ ?_
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
        symmSimpleFinsuppToWittGroup_single]
      obtain rfl | rfl : a = 0 ∨ a = 1 := by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp
      · rw [ite_eq_right one_ne_zero]
        classical
        ext t
        rw [wittGroupToSymmSimpleFinsupp_mk, SymmetricSimpleClasses.quadraticObj_obj,
          simpleMultiplicities_simple, SimpleClasses.classOf_repr, Finsupp.single_apply,
          Finsupp.single_apply]
        by_cases hst : s = t
        · subst hst; simp
        · have hst1 : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
          simp [hst, hst1])

@[simp]
theorem wittGroupAddEquivSymmSimpleFinsupp_mk (Q : QuadraticObj C) (s : SymmetricSimpleClasses C) :
    wittGroupAddEquivSymmSimpleFinsupp k (WittGroup.mk Q) s =
      (simpleMultiplicities Q.obj s.1 : ZMod 2) := by
  change wittGroupToSymmSimpleFinsupp (WittGroup.mk Q) s = _
  exact wittGroupToSymmSimpleFinsupp_mk Q s

@[simp]
theorem wittGroupAddEquivSymmSimpleFinsupp_symm_single (s : SymmetricSimpleClasses C)
    (a : ZMod 2) :
    (wittGroupAddEquivSymmSimpleFinsupp k).symm (Finsupp.single s a) =
      if a = 0 then 0 else WittGroup.mk s.quadraticObj := by
  change symmSimpleFinsuppToWittGroup k (Finsupp.single s a) = _
  exact symmSimpleFinsuppToWittGroup_single k s a

/-- The classes `WittGroup.mk s.quadraticObj` for `s : SymmetricSimpleClasses C` form a
`ZMod 2`-basis of `WittGroup C`. -/
noncomputable def wittGroupBasis [Module (ZMod 2) (WittGroup C)] :
    Module.Basis (SymmetricSimpleClasses C) (ZMod 2) (WittGroup C) :=
  Module.Basis.ofRepr
    (WittGroup.addEquivToZModTwoLinearEquiv (wittGroupAddEquivSymmSimpleFinsupp k))

@[simp]
theorem wittGroupBasis_apply [Module (ZMod 2) (WittGroup C)] (s : SymmetricSimpleClasses C) :
    wittGroupBasis k s = WittGroup.mk s.quadraticObj := by
  change (wittGroupAddEquivSymmSimpleFinsupp k).symm (Finsupp.single s 1) = _
  rw [wittGroupAddEquivSymmSimpleFinsupp_symm_single, ite_eq_right one_ne_zero]

@[simp]
theorem wittGroupBasis_repr_mk [Module (ZMod 2) (WittGroup C)] (Q : QuadraticObj C)
    (s : SymmetricSimpleClasses C) :
    (wittGroupBasis k).repr (WittGroup.mk Q) s = (simpleMultiplicities Q.obj s.1 : ZMod 2) :=
  wittGroupAddEquivSymmSimpleFinsupp_mk k Q s

section FiniteSimpleClasses

variable [Finite (SimpleClasses C)]

/-- Additive equivalence `WittGroup C ≃+ (SymmetricSimpleClasses C → ZMod 2)` when `C` has
finitely many simple classes. -/
noncomputable def wittGroupAddEquivSymmSimple :
    WittGroup C ≃+ (SymmetricSimpleClasses C → ZMod 2) :=
  (wittGroupAddEquivSymmSimpleFinsupp k).trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (SymmetricSimpleClasses C)).toAddEquiv

@[simp]
theorem wittGroupAddEquivSymmSimple_mk (Q : QuadraticObj C) (s : SymmetricSimpleClasses C) :
    wittGroupAddEquivSymmSimple k (WittGroup.mk Q) s =
      (simpleMultiplicities Q.obj s.1 : ZMod 2) :=
  wittGroupAddEquivSymmSimpleFinsupp_mk k Q s

/-- Explicit `ZMod 2`-linear equivalence between `WittGroup C` and
`SymmetricSimpleClasses C → ZMod 2` for a braided fusion category `C`. -/
noncomputable def wittGroupEquivSymmSimple [Module (ZMod 2) (WittGroup C)] :
    WittGroup C ≃ₗ[ZMod 2] (SymmetricSimpleClasses C → ZMod 2) :=
  WittGroup.addEquivToZModTwoLinearEquiv (wittGroupAddEquivSymmSimple k)

@[simp]
theorem wittGroupEquivSymmSimple_mk [Module (ZMod 2) (WittGroup C)] (Q : QuadraticObj C)
    (s : SymmetricSimpleClasses C) :
    wittGroupEquivSymmSimple k (WittGroup.mk Q) s =
      (simpleMultiplicities Q.obj s.1 : ZMod 2) :=
  wittGroupAddEquivSymmSimple_mk k Q s

/-- Explicit inverse of `wittGroupEquivSymmSimple` on indicator functions. -/
@[simp]
theorem wittGroupEquivSymmSimple_symm_single [Module (ZMod 2) (WittGroup C)]
    [DecidableEq (SymmetricSimpleClasses C)] (s : SymmetricSimpleClasses C) :
    (wittGroupEquivSymmSimple k).symm (Pi.single s 1) = WittGroup.mk s.quadraticObj := by
  apply (wittGroupEquivSymmSimple k).injective
  rw [LinearEquiv.apply_symm_apply]
  classical
  ext t
  rw [wittGroupEquivSymmSimple_mk, SymmetricSimpleClasses.quadraticObj_obj,
    simpleMultiplicities_simple, SimpleClasses.classOf_repr, Finsupp.single_apply,
    Pi.single_apply]
  by_cases hst : s = t
  · subst hst; simp
  · have hst1 : s.1 ≠ t.1 := fun h ↦ hst (Subtype.ext h)
    have hts : t ≠ s := Ne.symm hst
    simp [hst1, hts]

include k in
/-- **Cardinality formula**: `Nat.card (WittGroup C) = 2 ^ Nat.card (SymmetricSimpleClasses C)`. -/
theorem natCard_wittGroup :
    Nat.card (WittGroup C) = 2 ^ Nat.card (SymmetricSimpleClasses C) := by
  have hcard : Nat.card (WittGroup C) = Nat.card (SymmetricSimpleClasses C → ZMod 2) :=
    Nat.card_congr (wittGroupAddEquivSymmSimple k).toEquiv
  rw [hcard, Nat.card_fun, Nat.card_zmod]

end FiniteSimpleClasses

end WittGroupBasis

end CategoryTheory.MonoidalCategory
