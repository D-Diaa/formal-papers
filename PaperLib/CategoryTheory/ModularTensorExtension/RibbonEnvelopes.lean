module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Idempotents.Karoubi
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Ideal
public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Rigid
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Rigid
public import TauCeti.CategoryTheory.Monoidal.Envelope.Quotient.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Biproduct
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
public import TauCeti.CategoryTheory.Quotient.Braided

/-!
# Ribbon Envelopes: `Mat_`, `Karoubi`, and `MonoidalQuotient`

Extends monoidal-linear, braided, pivotal, and spherical structures across the additive envelope
`Mat_ C`, the idempotent completion `Karoubi C`, and the tensor-ideal quotient
`TauCeti.MonoidalQuotient I`.

## Main declarations

- `CategoryTheory.Mat_.instG2MonLin`, `CategoryTheory.Mat_.instG2Braided`,
  `CategoryTheory.Mat_.instG2Pivotal`, `CategoryTheory.Mat_.instG2Spheric`:
  linear, braided, pivotal, and spherical structures on `Mat_ C`.
- `CategoryTheory.Idempotents.Karoubi.instG2MonLin`,
  `CategoryTheory.Idempotents.Karoubi.instG2Braided`,
  `CategoryTheory.Idempotents.Karoubi.instG2Pivotal`,
  `CategoryTheory.Idempotents.Karoubi.instG2Spheric`:
  linear, braided, pivotal, and spherical structures on `Karoubi C`.
- `TauCeti.MonoidalQuotient.instG2Pivotal`,
  `TauCeti.MonoidalQuotient.instG2Spheric`:
  pivotal and spherical descent to `MonoidalQuotient I`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
  MonoidalCategory BraidedCategory ExactPairing TauCeti

universe w v u

/-! ### 1. Monoidal-Linear and Braided Structures on `Mat_ C` -/

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The matrix category of a monoidal `S`-linear category is monoidal `S`-linear. -/
instance instG2MonLin (S : Type w) [Semiring S] [Linear S C] [MonoidalLinear S C] :
    MonoidalLinear S (Mat_ C) where
  whiskerLeft_smul _ _ _ r f := by
    ext p q
    simp only [whiskerLeft_apply, smul_apply, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
  smul_whiskerRight r _ _ f _ := by
    ext p q
    simp only [whiskerRight_apply, smul_apply, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem isoOfEquiv_inv_comp_apply {M N P : Mat_ C} (e : M.ι ≃ N.ι)
    (φ : ∀ i, M.X i ≅ N.X (e i)) (g : M ⟶ P) (j : N.ι) (k : P.ι) :
    ((isoOfEquiv e φ).inv ≫ g) j k =
      eqToHom (congrArg N.X (e.apply_symm_apply j).symm) ≫
        (φ (e.symm j)).inv ≫ g (e.symm j) k := by
  rw [comp_apply, Finset.sum_eq_single (e.symm j)]
  · simp [isoOfEquiv_inv_apply, Category.assoc]
  · intro i _ hi
    have hne : e i ≠ j := fun h ↦ hi (e.injective (h.trans (e.apply_symm_apply j).symm))
    simp [isoOfEquiv_inv_apply, hne]
  · simp

omit [MonoidalPreadditive C] in
private theorem associator_inv_comp_apply (M N P : Mat_ C) {Q : Mat_ C} (g : (M ⊗ N) ⊗ P ⟶ Q)
    (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((α_ M N P).inv ≫ g) p k =
      (α_ (M.X p.1) (N.X p.2.1) (P.X p.2.2)).inv ≫ g ((p.1, p.2.1), p.2.2) k := by
  rcases p with ⟨a, b, c⟩
  have h : ((α_ M N P).hom ≫ (α_ M N P).inv ≫ g) ((a, b), c) k = g ((a, b), c) k :=
    congrFun (congrFun (Iso.hom_inv_id_assoc (α_ M N P) g) ((a, b), c)) k
  rw [associator_hom_comp_apply] at h
  have h' := congrArg ((α_ (M.X a) (N.X b) (P.X c)).inv ≫ ·) h
  simpa only [Iso.inv_hom_id_assoc] using h'

section Braided

variable [BraidedCategory C]

omit [MonoidalPreadditive C] in
private theorem braiding_iso_hom_comp_apply (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
        fun q ↦ β_ (M.X q.1) (N.X q.2)).hom ≫ g) p k =
      (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k :=
  isoOfEquiv_hom_comp_apply (M := M ⊗ N) (N := N ⊗ M) _ _ g p k

omit [MonoidalPreadditive C] in
private theorem comp_braiding_iso_inv_apply (M N : Mat_ C) {Q : Mat_ C} (f : Q ⟶ N ⊗ M)
    (k : Q.ι) (p : (M ⊗ N).ι) :
    (f ≫ (isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
        fun q ↦ β_ (M.X q.1) (N.X q.2)).inv) k p =
      f k (p.2, p.1) ≫ (β_ (M.X p.1) (N.X p.2)).inv :=
  comp_isoOfEquiv_inv_apply (M := M ⊗ N) (N := N ⊗ M) _ _ f k p

private theorem braiding_iso_hom_whiskerRight_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : (N ⊗ M) ⊗ P ⟶ Q) (p : ((M ⊗ N) ⊗ P).ι) (k : Q.ι) :
    ((isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι)
        fun q ↦ β_ (M.X q.1) (N.X q.2)).hom ▷ P ≫ g) p k =
      ((β_ (M.X p.1.1) (N.X p.1.2)).hom ▷ P.X p.2) ≫ g ((p.1.2, p.1.1), p.2) k :=
  isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := M ⊗ N) (M₂ := N ⊗ M) _ _ P g p k

private theorem whiskerLeft_braiding_iso_hom_comp_apply (M N P : Mat_ C) {Q : Mat_ C}
    (g : M ⊗ P ⊗ N ⟶ Q) (p : (M ⊗ N ⊗ P).ι) (k : Q.ι) :
    ((M ◁ (isoOfEquiv (M := N ⊗ P) (N := P ⊗ N) (Equiv.prodComm N.ι P.ι)
        fun q ↦ β_ (N.X q.1) (P.X q.2)).hom) ≫ g) p k =
      (M.X p.1 ◁ (β_ (N.X p.2.1) (P.X p.2.2)).hom) ≫ g (p.1, p.2.2, p.2.1) k :=
  whiskerLeft_isoOfEquiv_hom_comp_apply M (N₁ := N ⊗ P) (N₂ := P ⊗ N) _ _ g p k

/-- The braiding on `Mat_ C` permutes index pairs via `Equiv.prodComm` and applies `β_` entrywise.
-/
instance instG2Braided : BraidedCategory (Mat_ C) where
  braiding M N :=
    isoOfEquiv (M := M ⊗ N) (N := N ⊗ M) (Equiv.prodComm M.ι N.ι) fun p ↦ β_ (M.X p.1) (N.X p.2)
  braiding_naturality_right M N₁ N₂ f := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [braiding_iso_hom_comp_apply, comp_braiding_iso_inv_apply]
    simp
  braiding_naturality_left f N := by
    rw [← Iso.eq_comp_inv, Category.assoc]
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [braiding_iso_hom_comp_apply, comp_braiding_iso_inv_apply]
    simp
  hexagon_forward M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext p q
    simp only [Category.assoc, associator_hom_comp_apply, braiding_iso_hom_comp_apply,
      braiding_iso_hom_whiskerRight_comp_apply, whiskerLeft_braiding_iso_hom_comp_apply]
    simp
  hexagon_reverse M N P := by
    refine (Category.comp_id _).symm.trans (Eq.trans ?_ (Category.comp_id _))
    ext p q
    simp only [Category.assoc, associator_inv_comp_apply, braiding_iso_hom_comp_apply,
      braiding_iso_hom_whiskerRight_comp_apply, whiskerLeft_braiding_iso_hom_comp_apply]
    simp

theorem g2_braid_hom_comp_ap (M N : Mat_ C) {Q : Mat_ C} (g : N ⊗ M ⟶ Q)
    (p : (M ⊗ N).ι) (k : Q.ι) :
    ((β_ M N).hom ≫ g) p k = (β_ (M.X p.1) (N.X p.2)).hom ≫ g (p.2, p.1) k :=
  braiding_iso_hom_comp_apply M N g p k

theorem comp_braiding_inv_apply (M N : Mat_ C) {Q : Mat_ C} (f : Q ⟶ N ⊗ M)
    (k : Q.ι) (p : (M ⊗ N).ι) :
    (f ≫ (β_ M N).inv) k p = f k (p.2, p.1) ≫ (β_ (M.X p.1) (N.X p.2)).inv :=
  comp_braiding_iso_inv_apply M N f k p

/-- The embedding `Mat_.embedding C : C ⥤ Mat_ C` is braided. -/
instance embeddingBraided : (embedding C).Braided where
  braided X Y := by
    ext ⟨a, b⟩ u
    obtain rfl := Subsingleton.elim a default
    obtain rfl := Subsingleton.elim b default
    obtain rfl := Subsingleton.elim u default
    rw [g2_braid_hom_comp_ap]
    simp only [embedding_μ, comp_apply, tensorObj_ι, Fintype.sum_unique,
      embedding_map_apply, embeddingTensorIso_hom_apply]
    dsimp [embedding]
    simp

end Braided

/-! ### 2. Pivotal and Spherical Structures on `Mat_ C` -/

section Pivotal

variable [RigidCategory C]

/-- Entrywise description of `rightDualTensorIso M N : (M ⊗ N)ᘁ ≅ Nᘁ ⊗ Mᘁ` in `Mat_ C`. -/
private theorem rightDualTensorIso_eq (M N : Mat_ C) :
    rightDualTensorIso M N =
      isoOfEquiv (M := (M ⊗ N)ᘁ) (N := Nᘁ ⊗ Mᘁ) (Equiv.prodComm M.ι N.ι)
        fun p ↦ rightDualTensorIso (M.X p.1) (N.X p.2) := by
  classical
  apply Iso.ext
  apply ExactPairing.rightHom_ext (X := M ⊗ N) (Y := Nᘁ ⊗ Mᘁ)
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  ext p u
  refine Eq.trans ?_
    (isoOfEquiv_hom_whiskerRight_comp_apply (M₁ := (M ⊗ N)ᘁ) (M₂ := Nᘁ ⊗ Mᘁ)
      (Equiv.prodComm M.ι N.ι) (fun q ↦ rightDualTensorIso (M.X q.1) (N.X q.2))
      (M ⊗ N) (ε_ (M ⊗ N) (Nᘁ ⊗ Mᘁ)) p u).symm
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hev (p : (Nᘁ ⊗ Mᘁ).ι) (q : (M ⊗ N).ι) :
      (ε_ (M ⊗ N) (Nᘁ ⊗ Mᘁ)) (p, q) u =
        (if p.1 = q.2 ∧ p.2 = q.1 then
          ((𝟙 (Nᘁ : Mat_ C) p.1 q.2 ⊗ₘ 𝟙 (Mᘁ : Mat_ C) p.2 q.1) ▷ (M.X q.1 ⊗ N.X q.2)) ≫
            ε_ (M.X q.1 ⊗ N.X q.2) ((N.X q.2)ᘁ ⊗ (M.X q.1)ᘁ)
        else 0) := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    have hev_eq : ε_ (M ⊗ N) (Nᘁ ⊗ Mᘁ) =
        (α_ Nᘁ Mᘁ (M ⊗ N)).hom ≫ Nᘁ ◁ (α_ Mᘁ M N).inv ≫
          Nᘁ ◁ ε_ M Mᘁ ▷ N ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ := by
      simp [ExactPairing.tensor_evaluation, monoidalComp]
    rw [hev_eq, associator_hom_comp_apply]
    have hα_entry (x : ((Mᘁ ⊗ M) ⊗ N).ι) :
        ((α_ Mᘁ M N).inv : (Mᘁ ⊗ M ⊗ N) ⟶ (Mᘁ ⊗ M) ⊗ N) (p2, (q1, q2)) x =
          (α_ (M.X p2)ᘁ (M.X q1) (N.X q2)).inv ≫
            (𝟙 ((Mᘁ ⊗ M) ⊗ N)) ((p2, q1), q2) x := by
      have h := associator_inv_comp_apply Mᘁ M N (𝟙 ((Mᘁ ⊗ M) ⊗ N)) (p2, (q1, q2)) x
      rw [Category.comp_id] at h
      exact h
    have hstep1 :
        (Nᘁ ◁ (α_ Mᘁ M N).inv ≫ Nᘁ ◁ ε_ M Mᘁ ▷ N ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ)
          (p1, (p2, (q1, q2))) u =
          ((N.X p1)ᘁ ◁ (α_ (M.X p2)ᘁ (M.X q1) (N.X q2)).inv) ≫
            (Nᘁ ◁ ε_ M Mᘁ ▷ N ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ) (p1, ((p2, q1), q2)) u := by
      refine (comp_apply (C := C) _ _ _ _).trans ?_
      refine (Fintype.sum_eq_single (p1, ((p2, q1), q2)) ?_).trans ?_
      · rintro ⟨i, ⟨⟨j, k⟩, l⟩⟩ hne
        by_cases hi : p1 = i
        · subst hi
          have h' : ((p2, q1), q2) ≠ ((j, k), l) := fun h ↦ hne (by rw [h])
          simp [whiskerLeft_apply, hα_entry, id_apply, h']
        · simp [whiskerLeft_apply, hi]
      · simp [whiskerLeft_apply, hα_entry, id_tensorHom]
    have hstep2 :
        (Nᘁ ◁ ε_ M Mᘁ ▷ N ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ) (p1, ((p2, q1), q2)) u =
          ((N.X p1)ᘁ ◁ ((ε_ M Mᘁ) (p2, q1) PUnit.unit ▷ N.X q2)) ≫
            (Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ) (p1, (PUnit.unit, q2)) u := by
      refine (comp_apply (C := C) _ _ _ _).trans ?_
      refine (Fintype.sum_eq_single (p1, (PUnit.unit, q2)) ?_).trans ?_
      · rintro ⟨i, ⟨⟨⟩, j⟩⟩ hne
        by_cases hi : p1 = i
        · subst hi
          have hj : q2 ≠ j := fun hj ↦ hne (by subst hj; rfl)
          simp [whiskerLeft_apply, whiskerRight_apply, hj]
        · simp [whiskerLeft_apply, hi]
      · simp [whiskerLeft_apply, whiskerRight_apply]
    have hstep3 :
        (Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ) (p1, (PUnit.unit, q2)) u =
          ((N.X p1)ᘁ ◁ (λ_ (N.X q2)).hom) ≫ (ε_ N Nᘁ) (p1, q2) u :=
      whiskerLeft_leftUnitor_hom_comp_apply Nᘁ N (ε_ N Nᘁ) (p1, (PUnit.unit, q2)) u
    change (α_ (N.X p1)ᘁ (M.X p2)ᘁ (M.X q1 ⊗ N.X q2)).hom ≫
        (Nᘁ ◁ (α_ Mᘁ M N).inv ≫ Nᘁ ◁ ε_ M Mᘁ ▷ N ≫ Nᘁ ◁ (λ_ N).hom ≫ ε_ N Nᘁ)
          (p1, (p2, (q1, q2))) u = _
    rw [hstep1, hstep2, hstep3, evaluation_rightDual_apply, evaluation_rightDual_apply]
    by_cases h1 : p1 = q2
    · by_cases h2 : p2 = q1
      · subst h1 h2
        simp only [and_self, ↓reduceIte, id_apply_self, id_tensorHom_id, id_whiskerRight,
          Category.id_comp, ExactPairing.tensor_evaluation]
        monoidal
      · simp [h1, h2]
    · simp [h1]
  rw [hev]
  change (ε_ (M ⊗ N) (M ⊗ N)ᘁ) ((a, b), (c, d)) u = _
  rw [evaluation_rightDual_apply]
  by_cases h1 : b = d
  · by_cases h2 : a = c
    · subst h1 h2
      change (𝟙 (M ⊗ N)ᘁ (a, b) (a, b)) ▷ (M.X a ⊗ N.X b) ≫
          ε_ (M.X a ⊗ N.X b) (M.X a ⊗ N.X b)ᘁ =
        (rightDualTensorIso (M.X a) (N.X b)).hom ▷ (M.X a ⊗ N.X b) ≫
          (if b = b ∧ a = a then
            ((𝟙 (Nᘁ : Mat_ C) b b ⊗ₘ 𝟙 (Mᘁ : Mat_ C) a a) ▷ (M.X a ⊗ N.X b)) ≫
              ε_ (M.X a ⊗ N.X b) ((N.X b)ᘁ ⊗ (M.X a)ᘁ)
          else 0)
      simp only [and_self, ↓reduceIte, id_apply_self, id_tensorHom_id, id_whiskerRight,
        Category.id_comp]
      dsimp only [rightDual_X]
      rw [Category.id_comp]
      exact (rightDualTensorIso_hom_whiskerRight_evaluation (M.X a) (N.X b)).symm
    · have hne : (a, b) ≠ (c, d) := by rintro ⟨⟩; exact h2 rfl
      change (𝟙 (M ⊗ N)ᘁ (a, b) (c, d)) ▷ (M.X c ⊗ N.X d) ≫
          ε_ (M.X c ⊗ N.X d) (M.X c ⊗ N.X d)ᘁ =
        (rightDualTensorIso (M.X a) (N.X b)).hom ▷ (M.X c ⊗ N.X d) ≫
          (if b = d ∧ a = c then
            ((𝟙 (Nᘁ : Mat_ C) b d ⊗ₘ 𝟙 (Mᘁ : Mat_ C) a c) ▷ (M.X c ⊗ N.X d)) ≫
              ε_ (M.X c ⊗ N.X d) ((N.X d)ᘁ ⊗ (M.X c)ᘁ)
          else 0)
      simp [hne, h2]
  · have hne : (a, b) ≠ (c, d) := by rintro ⟨⟩; exact h1 rfl
    change (𝟙 (M ⊗ N)ᘁ (a, b) (c, d)) ▷ (M.X c ⊗ N.X d) ≫
        ε_ (M.X c ⊗ N.X d) (M.X c ⊗ N.X d)ᘁ =
      (rightDualTensorIso (M.X a) (N.X b)).hom ▷ (M.X c ⊗ N.X d) ≫
        (if b = d ∧ a = c then
          ((𝟙 (Nᘁ : Mat_ C) b d ⊗ₘ 𝟙 (Mᘁ : Mat_ C) a c) ▷ (M.X c ⊗ N.X d)) ≫
            ε_ (M.X c ⊗ N.X d) ((N.X d)ᘁ ⊗ (M.X c)ᘁ)
        else 0)
    simp [hne, h1]

/-- Entrywise description of the unit comparison of `rightDualFunctor (Mat_ C)`. -/
private theorem rightDualUnitIso_hom_apply (u v : PUnit) :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit).hom u v =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  cases u
  cases v
  let eMat := rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit
  have h := ExactPairing.rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit
  have h0 : (eMat.hom ▷ 𝟙_ (Mat_ C) ≫ (ρ_ (𝟙_ (Mat_ C))).hom) (PUnit.unit, PUnit.unit) PUnit.unit =
      (ε_ (𝟙_ (Mat_ C)) (𝟙_ (Mat_ C))ᘁ) (PUnit.unit, PUnit.unit) PUnit.unit :=
    congrFun (congrFun h (PUnit.unit, PUnit.unit)) PUnit.unit
  have hsum :
      (eMat.hom ▷ 𝟙_ (Mat_ C) ≫ (ρ_ (𝟙_ (Mat_ C))).hom) (PUnit.unit, PUnit.unit) PUnit.unit =
        (eMat.hom PUnit.unit PUnit.unit ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    refine (comp_apply (C := C) _ _ _ _).trans ?_
    refine (Fintype.sum_eq_single (PUnit.unit, PUnit.unit) ?_).trans ?_
    · rintro ⟨⟨⟩, ⟨⟩⟩ hne; exact (hne rfl).elim
    · simp [whiskerRight_apply, rightUnitor_eq, isoOfEquiv_hom_apply]
  rw [hsum, evaluation_rightDual_apply, id_apply_self, id_whiskerRight, Category.id_comp] at h0
  let _ : ExactPairing (𝟙_ C) (𝟙_ C) := exactPairingUnit
  apply ExactPairing.rightHom_ext (X := 𝟙_ C) (Y := 𝟙_ C)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, TauCeti.ExactPairing.unit_evaluation]
  exact h0

/-- Entrywise description of the inverse unit comparison of `rightDualFunctor (Mat_ C)`. -/
private theorem rightDualUnitIso_inv_apply (u v : PUnit) :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit).inv u v =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
  obtain rfl := Subsingleton.elim u default
  obtain rfl := Subsingleton.elim v default
  let eMat := rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit
  let eC := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have hinv := congrFun (congrFun eMat.inv_hom_id PUnit.unit) PUnit.unit
  have hsum : (eMat.inv ≫ eMat.hom) PUnit.unit PUnit.unit =
      eMat.inv PUnit.unit PUnit.unit ≫ eC.hom := by
    refine (comp_apply (C := C) eMat.inv eMat.hom PUnit.unit PUnit.unit).trans ?_
    refine (Fintype.sum_eq_single (PUnit.unit : ((𝟙_ (Mat_ C))ᘁ : Mat_ C).ι)
      (fun r hr ↦ by cases r; exact (hr rfl).elim)).trans ?_
    rw [rightDualUnitIso_hom_apply]
  rw [hsum, id_apply_self] at hinv
  exact (Iso.comp_hom_eq_id eC).1 hinv

/-- Entrywise description of `μ (doubleRightDualFunctor (Mat_ C)) M N`. -/
private theorem doubleRightDualFunctor_μ_apply (M N : Mat_ C) (p q : (M ⊗ N).ι) :
    (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Mat_ C)) M N) p q =
      (isoOfEquiv (M := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
        (N := (((M ⊗ N)ᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl (M.ι × N.ι))
        (fun r ↦ ⟨Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
          Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
          Functor.Monoidal.μ_δ _ _ _, Functor.Monoidal.δ_μ _ _ _⟩)).hom p q := by
  classical
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  have h0 : ((rightDualTensorIso (Nᘁ : Mat_ C) (Mᘁ : Mat_ C)).inv ≫
        (rightDualTensorIso M N).homᘁ) (p1, p2) (q1, q2) =
      (isoOfEquiv (M := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
        (N := (((M ⊗ N)ᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl (M.ι × N.ι))
        (fun r ↦ ⟨Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
          Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
          Functor.Monoidal.μ_δ _ _ _, Functor.Monoidal.δ_μ _ _ _⟩)).hom (p1, p2) (q1, q2) := by
    rw [rightDualTensorIso_eq (Nᘁ : Mat_ C) (Mᘁ : Mat_ C), rightDualTensorIso_eq M N]
    let e := isoOfEquiv (M := (((Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C))ᘁ : Mat_ C))
      (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
      (Equiv.prodComm (Nᘁ : Mat_ C).ι (Mᘁ : Mat_ C).ι)
      (fun r ↦ rightDualTensorIso ((Nᘁ : Mat_ C).X r.1) ((Mᘁ : Mat_ C).X r.2))
    let g := (isoOfEquiv (M := (M ⊗ N)ᘁ) (N := Nᘁ ⊗ Mᘁ) (Equiv.prodComm M.ι N.ι)
      fun r ↦ rightDualTensorIso (M.X r.1) (N.X r.2)).homᘁ
    have h1 := congrFun (congrFun (Iso.hom_inv_id_assoc e g) (p2, p1)) (q1, q2)
    have h1' := (isoOfEquiv_hom_comp_apply (M := (((Nᘁ : Mat_ C) ⊗ (Mᘁ : Mat_ C))ᘁ : Mat_ C))
      (N := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
      (Equiv.prodComm (Nᘁ : Mat_ C).ι (Mᘁ : Mat_ C).ι)
      (fun r ↦ rightDualTensorIso ((Nᘁ : Mat_ C).X r.1) ((Mᘁ : Mat_ C).X r.2))
      (e.inv ≫ g) (p2, p1) (q1, q2)).symm.trans h1
    change (rightDualTensorIso (N.X p2)ᘁ (M.X p1)ᘁ).hom ≫ (e.inv ≫ g) (p1, p2) (q1, q2) =
      g (p2, p1) (q1, q2) at h1'
    have hcomp : (e.inv ≫ g) (p1, p2) (q1, q2) =
        (rightDualTensorIso (N.X p2)ᘁ (M.X p1)ᘁ).inv ≫ g (p2, p1) (q1, q2) := by
      have h2 := congrArg ((rightDualTensorIso (N.X p2)ᘁ (M.X p1)ᘁ).inv ≫ ·) h1'
      rw [Iso.inv_hom_id_assoc] at h2
      exact h2
    refine hcomp.trans ?_
    dsimp only [g]
    rw [rightAdjointMate_apply]
    have hg := congrArg (fun f ↦ rightAdjointMate f) (isoOfEquiv_hom_apply
      (M := (M ⊗ N)ᘁ) (N := Nᘁ ⊗ Mᘁ) (Equiv.prodComm M.ι N.ι)
      (fun r ↦ rightDualTensorIso (M.X r.1) (N.X r.2)) (q1, q2) (p2, p1))
    have hrhs := isoOfEquiv_hom_apply
      (M := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
      (N := (((M ⊗ N)ᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl (M.ι × N.ι))
      (fun r ↦ ⟨Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
        Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
        Functor.Monoidal.μ_δ _ _ _, Functor.Monoidal.δ_μ _ _ _⟩) (p1, p2) (q1, q2)
    refine (congrArg ((rightDualTensorIso (N.X p2)ᘁ (M.X p1)ᘁ).inv ≫ ·) hg).trans
      (Eq.trans ?_ hrhs.symm)
    dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.refl_apply]
    by_cases hpq : (p1, p2) = (q1, q2)
    · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩
      simp [doubleRightDualFunctor_μ]
    · have hne : (q2, q1) ≠ (p2, p1) := by
        intro h
        exact hpq (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
      have hzero : (0 : (M.X q1 ⊗ N.X q2)ᘁ ⟶ (N.X p2)ᘁ ⊗ (M.X p1)ᘁ)ᘁ = 0 := by
        apply ExactPairing.rightHom_ext (X := (M.X q1 ⊗ N.X q2)ᘁ)
        simp [rightAdjointMate_comp_evaluation]
      simp [hpq, hne, hzero]
  exact (congrFun (congrFun (doubleRightDualFunctor_μ (C := Mat_ C) M N) (p1, p2))
    (q1, q2)).trans h0

/-- Entrywise description of `ε (doubleRightDualFunctor (Mat_ C))`. -/
private theorem doubleRightDualFunctor_ε_apply (u v : PUnit) :
    (Functor.LaxMonoidal.ε (doubleRightDualFunctor (Mat_ C))) u v =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor C) := by
  obtain rfl := Subsingleton.elim u default
  obtain rfl := Subsingleton.elim v default
  refine (congrFun (congrFun (doubleRightDualFunctor_ε_eq_rightAdjointMate (C := Mat_ C))
    PUnit.unit) PUnit.unit).trans ?_
  rw [doubleRightDualFunctor_ε_eq_rightAdjointMate]
  let eMat := rightDualIso (RightRigidCategory.rightDual (𝟙_ (Mat_ C))).exact exactPairingUnit
  refine (comp_apply (C := C) eMat.inv
    (@rightAdjointMate (Mat_ C) _ _ _ _ (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual (𝟙_ (Mat_ C))) eMat.hom) PUnit.unit PUnit.unit).trans ?_
  refine (Fintype.sum_eq_single (PUnit.unit : ((𝟙_ (Mat_ C))ᘁ : Mat_ C).ι)
    (fun r hr ↦ by cases r; exact (hr rfl).elim)).trans ?_
  rw [rightDualUnitIso_inv_apply, rightAdjointMate_apply, rightDualUnitIso_hom_apply]

variable [PivotalCategory C]

/-- The matrix category of a pivotal category is pivotal, with diagonal pivotal isomorphism. -/
instance instG2Pivotal : PivotalCategory (Mat_ C) where
  pivotalIso :=
    NatIso.ofComponents
      (fun M ↦ isoOfEquiv (M := M) (N := (doubleRightDualFunctor (Mat_ C)).obj M) (Equiv.refl M.ι)
        fun i ↦ pivotalIsoApp (M.X i))
      fun {M N} f ↦ by
        rw [← Iso.eq_comp_inv, Category.assoc]
        ext i j
        refine Eq.trans ?_
          (isoOfEquiv_hom_comp_apply (M := M) (N := (doubleRightDualFunctor (Mat_ C)).obj M)
            (Equiv.refl M.ι) (fun r ↦ pivotalIsoApp (M.X r))
            ((doubleRightDualFunctor (Mat_ C)).map f ≫
              (isoOfEquiv (M := N) (N := (doubleRightDualFunctor (Mat_ C)).obj N)
                (Equiv.refl N.ι) fun r ↦ pivotalIsoApp (N.X r)).inv) i j).symm
        refine Eq.trans ?_ (congrArg ((pivotalIsoApp (M.X i)).hom ≫ ·)
          (comp_isoOfEquiv_inv_apply (M := N) (N := (doubleRightDualFunctor (Mat_ C)).obj N)
            (Equiv.refl N.ι) (fun r ↦ pivotalIsoApp (N.X r))
            ((doubleRightDualFunctor (Mat_ C)).map f) i j).symm)
        change f i j = (pivotalIsoApp (M.X i)).hom ≫ (fᘁᘁ) i j ≫ (pivotalIsoApp (N.X j)).inv
        rw [rightAdjointMate_apply, rightAdjointMate_apply,
          ← pivotalIsoApp_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp]
        ext u v
        cases u
        cases v
        have h1 : (isoOfEquiv (M := 𝟙_ (Mat_ C))
            (N := (doubleRightDualFunctor (Mat_ C)).obj (𝟙_ (Mat_ C)))
            (Equiv.refl PUnit) fun _ ↦ pivotalIsoApp (𝟙_ C)).hom PUnit.unit PUnit.unit =
            (pivotalIsoApp (𝟙_ C)).hom :=
          isoOfEquiv_hom_apply_self (M := 𝟙_ (Mat_ C))
            (N := (doubleRightDualFunctor (Mat_ C)).obj (𝟙_ (Mat_ C)))
            (Equiv.refl PUnit) (fun _ ↦ pivotalIsoApp (𝟙_ C)) PUnit.unit
        exact h1.trans ((pivotalIsoApp_unit_hom (C := C)).trans
          (doubleRightDualFunctor_ε_apply PUnit.unit PUnit.unit).symm)
      tensor := fun M N ↦ by
        classical
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp]
        ext p q
        let fM := (isoOfEquiv (M := M) (N := (doubleRightDualFunctor (Mat_ C)).obj M)
          (Equiv.refl M.ι) fun i ↦ pivotalIsoApp (M.X i)).hom
        let fN := (isoOfEquiv (M := N) (N := (doubleRightDualFunctor (Mat_ C)).obj N)
          (Equiv.refl N.ι) fun j ↦ pivotalIsoApp (N.X j)).hom
        let fμ (r : M.ι × N.ι) :
            (doubleRightDualFunctor C).obj (M.X r.1) ⊗ (doubleRightDualFunctor C).obj (N.X r.2) ≅
              (doubleRightDualFunctor C).obj (M.X r.1 ⊗ N.X r.2) :=
          ⟨Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
            Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2),
            Functor.Monoidal.μ_δ _ _ _, Functor.Monoidal.δ_μ _ _ _⟩
        have hμ_self (r : (M ⊗ N).ι) :
            (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Mat_ C)) M N) r r =
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) (M.X r.1) (N.X r.2) :=
          (doubleRightDualFunctor_μ_apply M N r r).trans
            (isoOfEquiv_hom_apply_self
              (M := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
              (N := (((M ⊗ N)ᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl (M.ι × N.ι)) fμ r)
        have hμ_ne {r q' : (M ⊗ N).ι} (h : r ≠ q') :
            (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Mat_ C)) M N) r q' = 0 :=
          (doubleRightDualFunctor_μ_apply M N r q').trans
            ((isoOfEquiv_hom_apply
              (M := ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⊗ ((Nᘁ : Mat_ C)ᘁ : Mat_ C))
              (N := (((M ⊗ N)ᘁ : Mat_ C)ᘁ : Mat_ C)) (Equiv.refl (M.ι × N.ι)) fμ r q').trans
              (dite_eq_right_iff.mpr (fun heq ↦ (h heq).elim)))
        have hR : ((fM ⊗ₘ fN) ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor (Mat_ C)) M N) p q =
            ∑ r : (M ⊗ N).ι, (fM p.1 r.1 ⊗ₘ fN p.2 r.2) ≫
              (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Mat_ C)) M N) r q :=
          comp_apply (C := C) (fM ⊗ₘ fN)
            (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Mat_ C)) M N) p q
        refine Eq.trans ?_ hR.symm
        refine Eq.trans ?_ (Fintype.sum_eq_single q (fun r hr ↦ by
          rw [hμ_ne hr, comp_zero])).symm
        rw [hμ_self q]
        by_cases hpq : p = q
        · subst hpq
          have hL : (isoOfEquiv (M := M ⊗ N)
              (N := (doubleRightDualFunctor (Mat_ C)).obj (M ⊗ N))
              (Equiv.refl (M.ι × N.ι)) fun r ↦ pivotalIsoApp (M.X r.1 ⊗ N.X r.2)).hom p p =
              (pivotalIsoApp (M.X p.1 ⊗ N.X p.2)).hom :=
            isoOfEquiv_hom_apply_self (M := M ⊗ N)
              (N := (doubleRightDualFunctor (Mat_ C)).obj (M ⊗ N))
              (Equiv.refl (M.ι × N.ι)) (fun r ↦ pivotalIsoApp (M.X r.1 ⊗ N.X r.2)) p
          have hM : fM p.1 p.1 = (pivotalIsoApp (M.X p.1)).hom :=
            isoOfEquiv_hom_apply_self (M := M)
              (N := (doubleRightDualFunctor (Mat_ C)).obj M)
              (Equiv.refl M.ι) (fun i ↦ pivotalIsoApp (M.X i)) p.1
          have hN : fN p.2 p.2 = (pivotalIsoApp (N.X p.2)).hom :=
            isoOfEquiv_hom_apply_self (M := N)
              (N := (doubleRightDualFunctor (Mat_ C)).obj N)
              (Equiv.refl N.ι) (fun j ↦ pivotalIsoApp (N.X j)) p.2
          exact hL.trans ((pivotalIsoApp_tensor_hom (C := C) (M.X p.1) (N.X p.2)).trans
            (by rw [hM, hN]; rfl))
        · have hL : (isoOfEquiv (M := M ⊗ N)
              (N := (doubleRightDualFunctor (Mat_ C)).obj (M ⊗ N))
              (Equiv.refl (M.ι × N.ι)) fun r ↦ pivotalIsoApp (M.X r.1 ⊗ N.X r.2)).hom p q = 0 :=
            (isoOfEquiv_hom_apply (M := M ⊗ N)
              (N := (doubleRightDualFunctor (Mat_ C)).obj (M ⊗ N))
              (Equiv.refl (M.ι × N.ι)) (fun r ↦ pivotalIsoApp (M.X r.1 ⊗ N.X r.2)) p q).trans
              (dite_eq_right_iff.mpr (fun heq ↦ (hpq heq).elim))
          refine hL.trans ?_
          have hpq' : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
            by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
          rcases hpq' with h1 | h2
          · have hM : fM p.1 q.1 = 0 :=
              (isoOfEquiv_hom_apply (M := M)
                (N := (doubleRightDualFunctor (Mat_ C)).obj M)
                (Equiv.refl M.ι) (fun i ↦ pivotalIsoApp (M.X i)) p.1 q.1).trans
                (dite_eq_right_iff.mpr (fun h ↦ (h1 h).elim))
            rw [hM, tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp]
            exact (zero_comp (f := Functor.LaxMonoidal.μ (doubleRightDualFunctor C)
              (M.X q.1) (N.X q.2))).symm
          · have hN : fN p.2 q.2 = 0 :=
              (isoOfEquiv_hom_apply (M := N)
                (N := (doubleRightDualFunctor (Mat_ C)).obj N)
                (Equiv.refl N.ι) (fun j ↦ pivotalIsoApp (N.X j)) p.2 q.2).trans
                (dite_eq_right_iff.mpr (fun h ↦ (h2 h).elim))
            rw [hN, tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, comp_zero]
            exact (zero_comp (f := Functor.LaxMonoidal.μ (doubleRightDualFunctor C)
              (M.X q.1) (N.X q.2))).symm }

theorem pivotalIsoApp_hom_comp_apply (M : Mat_ C) {Q : Mat_ C}
    (g : ((Mᘁ : Mat_ C)ᘁ : Mat_ C) ⟶ Q) (i : M.ι) (k : Q.ι) :
    ((pivotalIsoApp M).hom ≫ g) i k = (pivotalIsoApp (M.X i)).hom ≫ g i k := by
  rw [← pivotalIso_hom_app]
  exact isoOfEquiv_hom_comp_apply (M := M) (N := (doubleRightDualFunctor (Mat_ C)).obj M)
    (Equiv.refl M.ι) (fun j ↦ pivotalIsoApp (M.X j)) g i k

/-- `Mat_.embedding C` is pivotal. -/
instance embeddingIsPivotal : (embedding C).IsPivotal := by
  refine Functor.IsPivotal.mk' fun X ↦ ?_
  ext u v
  have hδ (Y : C) : ((embedding C).mapRightDualIso Y).hom
      (PUnit.unit : ((embedding C).obj Yᘁ).ι) (PUnit.unit : (((embedding C).obj Y)ᘁ).ι) =
      𝟙 Yᘁ := by
    have h := Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := embedding C) Y
    have h0 := congrFun (congrFun h (PUnit.unit, PUnit.unit)) (PUnit.unit : (𝟙_ (Mat_ C)).ι)
    have hsum :
        (((embedding C).mapRightDualIso Y).hom ▷ (embedding C).obj Y ≫
          ε_ ((embedding C).obj Y) ((embedding C).obj Y)ᘁ)
            (PUnit.unit, PUnit.unit) (PUnit.unit : (𝟙_ (Mat_ C)).ι) =
        (((embedding C).mapRightDualIso Y).hom PUnit.unit PUnit.unit ▷ Y) ≫ ε_ Y Yᘁ := by
      refine (comp_apply (C := C) _ _ _ _).trans ?_
      refine (Fintype.sum_eq_single (PUnit.unit, PUnit.unit) ?_).trans ?_
      · rintro ⟨⟨⟩, ⟨⟩⟩ hne; exact (hne rfl).elim
      · have hw : (((embedding C).mapRightDualIso Y).hom ▷ (embedding C).obj Y)
            (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) =
            ((embedding C).mapRightDualIso Y).hom PUnit.unit PUnit.unit ▷ Y := by
          rw [whiskerRight_apply, id_apply_self, tensorHom_id]; rfl
        have hev : (ε_ ((embedding C).obj Y) ((embedding C).obj Y)ᘁ)
            (PUnit.unit, PUnit.unit) (PUnit.unit : (𝟙_ (Mat_ C)).ι) = ε_ Y Yᘁ := by
          rw [evaluation_rightDual_apply, id_apply_self, id_whiskerRight, Category.id_comp]; rfl
        exact congrArg₂ (· ≫ ·) hw hev
    have hrhs :
        (Functor.LaxMonoidal.μ (embedding C) Yᘁ Y ≫
          (embedding C).map (ε_ Y Yᘁ) ≫ Functor.OplaxMonoidal.η (embedding C))
            (PUnit.unit, PUnit.unit) (PUnit.unit : (𝟙_ (Mat_ C)).ι) = ε_ Y Yᘁ := by
      refine (comp_apply (C := C) _ _ _ _).trans ?_
      refine (Fintype.sum_eq_single (PUnit.unit : ((embedding C).obj (Yᘁ ⊗ Y)).ι) ?_).trans ?_
      · rintro ⟨⟩ hne; exact (hne rfl).elim
      · rw [embedding_μ, embeddingTensorIso_hom_apply Yᘁ Y (PUnit.unit, PUnit.unit) PUnit.unit]
        refine (Category.id_comp _).trans ?_
        refine (comp_apply (C := C) _ _ _ _).trans ?_
        refine (Fintype.sum_eq_single (PUnit.unit : ((embedding C).obj (𝟙_ C)).ι) ?_).trans ?_
        · rintro ⟨⟩ hne; exact (hne rfl).elim
        · have hm : ((embedding C).map (ε_ Y Yᘁ)) PUnit.unit PUnit.unit = ε_ Y Yᘁ :=
            embedding_map_apply (ε_ Y Yᘁ) PUnit.unit PUnit.unit
          have hη : (Functor.OplaxMonoidal.η (embedding C))
              (PUnit.unit : ((embedding C).obj (𝟙_ C)).ι) (PUnit.unit : (𝟙_ (Mat_ C)).ι) =
              𝟙 (𝟙_ C) :=
            (congrFun (congrFun (embedding_η (C := C)) PUnit.unit) PUnit.unit).trans
              (embeddingUnitIso_inv_apply _ _)
          exact (congrArg₂ (· ≫ ·) hm hη).trans (Category.comp_id _)
    rw [hsum, hrhs] at h0
    apply ExactPairing.rightHom_ext (X := Y) (Y := Yᘁ)
    have h1 : 𝟙 Yᘁ ▷ Y ≫ ε_ Y Yᘁ = ε_ Y Yᘁ := by rw [id_whiskerRight, Category.id_comp]
    exact h0.trans h1.symm
  cases u
  cases v
  have hL :
      ((embedding C).map (pivotalIsoApp X).hom ≫ ((embedding C).mapRightDualIso Xᘁ).hom)
        PUnit.unit PUnit.unit = (pivotalIsoApp X).hom := by
    refine (comp_apply (C := C) ((embedding C).map (pivotalIsoApp X).hom)
      ((embedding C).mapRightDualIso Xᘁ).hom PUnit.unit PUnit.unit).trans ?_
    refine (Fintype.sum_eq_single (PUnit.unit : ((embedding C).obj Xᘁᘁ).ι)
      (fun r hr ↦ by cases r; exact (hr rfl).elim)).trans ?_
    change (pivotalIsoApp X).hom ≫ ((embedding C).mapRightDualIso Xᘁ).hom PUnit.unit PUnit.unit =
      (pivotalIsoApp X).hom
    rw [hδ]; exact Category.comp_id _
  have hR :
      ((pivotalIsoApp ((embedding C).obj X)).hom ≫
          rightAdjointMate ((embedding C).mapRightDualIso X).hom)
        PUnit.unit PUnit.unit = (pivotalIsoApp X).hom := by
    refine (pivotalIsoApp_hom_comp_apply ((embedding C).obj X)
      (Q := (((embedding C).obj Xᘁ)ᘁ : Mat_ C))
      (rightAdjointMate ((embedding C).mapRightDualIso X).hom) PUnit.unit PUnit.unit).trans ?_
    have hm : (rightAdjointMate ((embedding C).mapRightDualIso X).hom)
        (PUnit.unit : (((embedding C).obj X)ᘁ : Mat_ C).ι)
        (PUnit.unit : (((embedding C).obj Xᘁ)ᘁ : Mat_ C).ι) = 𝟙 Xᘁᘁ :=
      (rightAdjointMate_apply ((embedding C).mapRightDualIso X).hom PUnit.unit PUnit.unit).trans
        ((congrArg (fun f ↦ rightAdjointMate f) (hδ X)).trans (rightAdjointMate_id (X := Xᘁ)))
    exact (congrArg ((pivotalIsoApp X).hom ≫ ·) hm).trans (Category.comp_id _)
  exact hL.trans hR.symm

/-- The matrix category of a spherical category is spherical. -/
instance instG2Spheric [SphericalCategory C] : SphericalCategory (Mat_ C) where
  leftTrace_eq_rightTrace {M} f := by
    classical
    let e := M.isoBiproductEmbedding
    rw [← leftTrace_conj e f, ← rightTrace_conj e f,
      leftTrace_biproduct, rightTrace_biproduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp :
        biproduct.ι (fun j ↦ (embedding C).obj (M.X j)) i ≫
          (e.inv ≫ f ≫ e.hom) ≫
            biproduct.π (fun j ↦ (embedding C).obj (M.X j)) i =
          (embedding C).map (f i i) := by
      dsimp only [e]
      rw [Mat_.isoBiproductEmbedding_inv, Mat_.isoBiproductEmbedding_hom]
      simp only [Category.assoc]
      have h1 := biproduct.ι_desc_assoc (f := fun j ↦ (embedding C).obj (M.X j))
        (fun j ↦ (fun _ k ↦ if h : j = k then eqToHom (congrArg M.X h) else 0 :
          (embedding C).obj (M.X j) ⟶ M)) i
        (f ≫ biproduct.lift (fun j ↦ (fun k _ ↦ if h : k = j then eqToHom (congrArg M.X h) else 0 :
          M ⟶ (embedding C).obj (M.X j))) ≫ biproduct.π (fun j ↦ (embedding C).obj (M.X j)) i)
      have h2 := biproduct.lift_π (f := fun j ↦ (embedding C).obj (M.X j))
        (fun j ↦ (fun k _ ↦ if h : k = j then eqToHom (congrArg M.X h) else 0 :
          M ⟶ (embedding C).obj (M.X j))) i
      rw [h1, h2]
      funext ⟨⟩ ⟨⟩
      change (∑ k, (if h : i = k then eqToHom (congrArg M.X h) else 0) ≫
        ∑ l, f k l ≫ (if h : l = i then eqToHom (congrArg M.X h) else 0)) = f i i
      simp [dite_comp, comp_dite]
    rw [hcomp, Functor.leftTrace_map, Functor.rightTrace_map,
      SphericalCategory.leftTrace_eq_rightTrace]

end Pivotal

end CategoryTheory.Mat_

/-! ### 3. Monoidal-Linear, Braided, Pivotal, and Spherical Structures on `Karoubi C` -/

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The idempotent completion of a monoidal `S`-linear category is monoidal `S`-linear. -/
instance instG2MonLin [Preadditive C] [MonoidalPreadditive C]
    (S : Type w) [Semiring S] [Linear S C] [MonoidalLinear S C] :
    MonoidalLinear S (Karoubi C) where
  whiskerLeft_smul _ _ _ _ _ := by
    ext
    simp [whiskerLeft_f, smul_f, tensorHom_def]
  smul_whiskerRight _ _ _ _ _ := by
    ext
    simp [whiskerRight_f, smul_f, tensorHom_def]

section Braided

variable [BraidedCategory C]

/-- The idempotent completion of a braided category is braided. -/
instance instG2Braided : BraidedCategory (Karoubi C) where
  braiding P Q :=
    { hom := ⟨(β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p), by
        simp [BraidedCategory.braiding_naturality_assoc]⟩
      inv := ⟨(β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p), by
        simp [BraidedCategory.braiding_inv_naturality_assoc]⟩
      hom_inv_id := by
        ext
        simp [BraidedCategory.braiding_inv_naturality_assoc]
      inv_hom_id := by
        ext
        simp [BraidedCategory.braiding_naturality_assoc] }
  braiding_naturality_right P Q₁ Q₂ f := by
    ext
    simp [BraidedCategory.braiding_naturality_assoc]
  braiding_naturality_left f Q := by
    ext
    simp [BraidedCategory.braiding_naturality_assoc]
  hexagon_forward P Q R := by
    ext
    dsimp
    have h1 : ((β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p)) ⊗ₘ R.p =
        (β_ P.X Q.X).hom ▷ R.X ≫ ((Q.p ⊗ₘ P.p) ⊗ₘ R.p) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : Q.p ⊗ₘ ((β_ P.X R.X).hom ≫ (R.p ⊗ₘ P.p)) =
        Q.X ◁ (β_ P.X R.X).hom ≫ (Q.p ⊗ₘ (R.p ⊗ₘ P.p)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h1]
    simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc,
      associator_naturality_assoc, tensorHom_comp_tensorHom,
      Karoubi.idem, BraidedCategory.hexagon_forward_assoc]
    rw [h2]
  hexagon_reverse P Q R := by
    ext
    dsimp
    have h1 : P.p ⊗ₘ ((β_ Q.X R.X).hom ≫ (R.p ⊗ₘ Q.p)) =
        P.X ◁ (β_ Q.X R.X).hom ≫ (P.p ⊗ₘ (R.p ⊗ₘ Q.p)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have h2 : ((β_ P.X R.X).hom ≫ (R.p ⊗ₘ P.p)) ⊗ₘ Q.p =
        (β_ P.X R.X).hom ▷ Q.X ≫ ((R.p ⊗ₘ P.p) ⊗ₘ Q.p) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h1]
    simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc,
      associator_inv_naturality_assoc, tensorHom_comp_tensorHom,
      Karoubi.idem, BraidedCategory.hexagon_reverse_assoc]
    rw [h2]

@[simp] theorem g2_braid_hom_f (P Q : Karoubi C) :
    (β_ P Q).hom.f = (β_ P.X Q.X).hom ≫ (Q.p ⊗ₘ P.p) := rfl

@[simp] theorem g2_braid_inv_f (P Q : Karoubi C) :
    (β_ P Q).inv.f = (β_ P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p) := rfl

/-- The embedding `toKaroubi C : C ⥤ Karoubi C` is braided. -/
instance toKaroubiBraided : (toKaroubi C).Braided where
  braided X Y := by ext; simp

end Braided

section Pivotal

variable [RigidCategory C]

private theorem rightDualTensorIso_hom_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).hom.f = (rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ) := by
  let h : (P ⊗ Q)ᘁ ⟶ Qᘁ ⊗ Pᘁ :=
    ⟨(rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ), by
      simp [rightDualTensorIso_hom_naturality_assoc, ← comp_rightAdjointMate, P.idem, Q.idem]⟩
  suffices (rightDualTensorIso P Q).hom = h by exact congrArg Hom.f this
  apply ExactPairing.rightHom_ext (X := P ⊗ Q) (Y := Qᘁ ⊗ Pᘁ)
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  ext
  dsimp [h]
  have hP_ev : (P.pᘁ ⊗ₘ P.p) ≫ P.Xᘁ ◁ P.p ≫ ε_ P.X P.Xᘁ = (P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ := by
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, P.idem, Category.assoc]
  have hp_eval : (Q.pᘁ ⊗ₘ P.pᘁ) ▷ (P.X ⊗ Q.X) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) =
      (Q.Xᘁ ⊗ P.Xᘁ) ◁ (P.p ⊗ₘ Q.p) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) := by
    have h1 : (Q.pᘁ ⊗ₘ P.pᘁ) = (rightDualTensorIso P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p)ᘁ ≫
        (rightDualTensorIso P.X Q.X).hom := by
      rw [rightDualTensorIso_hom_naturality, Iso.inv_hom_id_assoc]
    rw [h1, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightDualTensorIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
      ← whisker_exchange_assoc,
      show (rightDualTensorIso P.X Q.X).inv ▷ (P.X ⊗ Q.X) ≫
          ε_ (P.X ⊗ Q.X) ((P.X ⊗ Q.X)ᘁ : C) = ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) by
        rw [← rightDualTensorIso_hom_whiskerRight_evaluation, ← comp_whiskerRight_assoc,
          Iso.inv_hom_id, id_whiskerRight, Category.id_comp]]
  have hev : (ε_ (P ⊗ Q) (Qᘁ ⊗ Pᘁ)).f =
      ((Q.pᘁ ⊗ₘ P.pᘁ) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) := by
    have e1 : ε_ (P ⊗ Q) (Qᘁ ⊗ Pᘁ) = (α_ _ _ _).hom ≫ (Qᘁ : Karoubi C) ◁ (α_ _ _ _).inv ≫
        (Qᘁ : Karoubi C) ◁ ε_ P Pᘁ ▷ Q ≫ (Qᘁ : Karoubi C) ◁ (λ_ Q).hom ≫ ε_ Q Qᘁ := by
      simp [ExactPairing.tensor_evaluation, monoidalComp]
    have e2 : ε_ (P.X ⊗ Q.X) (Q.Xᘁ ⊗ P.Xᘁ) = (α_ _ _ _).hom ≫ (Q.Xᘁ : C) ◁ (α_ _ _ _).inv ≫
        (Q.Xᘁ : C) ◁ ε_ P.X P.Xᘁ ▷ Q.X ≫ (Q.Xᘁ : C) ◁ (λ_ Q.X).hom ≫ ε_ Q.X Q.Xᘁ := by
      simp [ExactPairing.tensor_evaluation, monoidalComp]
    rw [e1, e2]
    simp only [Karoubi.comp_f, Karoubi.associator_hom_f, Karoubi.associator_inv_f,
      Karoubi.whiskerLeft_f, Karoubi.whiskerRight_f, Karoubi.leftUnitor_hom_f,
      Karoubi.exactPairing_evaluation_f, Karoubi.tensorObj_X, Karoubi.tensorObj_p,
      Karoubi.rightDual_X, Karoubi.rightDual_p, Category.assoc]
    rw [associator_naturality_assoc]
    congr 1
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, ← comp_rightAdjointMate,
      Category.comp_id, Q.idem]
    congr 2
    simp only [Category.assoc, Q.idem, id_tensorHom]
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
      P.idem, Q.idem, hP_ev, Q.idem, associator_inv_naturality_assoc]
    congr 1
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hL : ((P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ ⊗ₘ Q.p) ≫ (λ_ Q.X).hom ≫ Q.p =
        ((P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ ⊗ₘ Q.p) ≫ (λ_ Q.X).hom := by
      rw [show ((P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ ⊗ₘ Q.p) =
          (((P.pᘁ ⊗ₘ P.p) ≫ ε_ P.X P.Xᘁ) ▷ Q.X) ≫ (𝟙_ C ◁ Q.p) by rw [tensorHom_def],
        Category.assoc, leftUnitor_naturality_assoc, Q.idem, Category.assoc, leftUnitor_naturality]
    exact hL
  rw [Karoubi.exactPairing_evaluation_f, hev]
  simp only [Karoubi.tensorObj_X, Karoubi.tensorObj_p, Karoubi.rightDual_X,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
    P.idem, Q.idem, Category.assoc]
  rw [tensorHom_def ((rightDualTensorIso P.X Q.X).hom ≫ (Q.pᘁ ⊗ₘ P.pᘁ)) (P.p ⊗ₘ Q.p),
    Category.assoc, ← hp_eval, ← comp_whiskerRight_assoc, Category.assoc,
    tensorHom_comp_tensorHom, ← comp_rightAdjointMate, ← comp_rightAdjointMate, P.idem, Q.idem,
    comp_whiskerRight_assoc, hp_eval, ← whisker_exchange_assoc,
    rightDualTensorIso_hom_whiskerRight_evaluation]

private theorem rightDualTensorIso_inv_f (P Q : Karoubi C) :
    (rightDualTensorIso P Q).inv.f = (rightDualTensorIso P.X Q.X).inv ≫ (P.p ⊗ₘ Q.p)ᘁ := by
  have h1 := congrArg Hom.f (rightDualTensorIso P Q).hom_inv_id
  simp only [comp_f, Karoubi.id_f, rightDual_p, tensorObj_p, rightDualTensorIso_hom_f,
    Category.assoc] at h1
  have h2 : (Q.pᘁ ⊗ₘ P.pᘁ) ≫ (rightDualTensorIso P Q).inv.f =
      (rightDualTensorIso P Q).inv.f := Karoubi.p_comp (rightDualTensorIso P Q).inv
  rw [h2] at h1
  have h3 := congrArg ((rightDualTensorIso P.X Q.X).inv ≫ ·) h1
  simpa only [Iso.inv_hom_id_assoc] using h3

private theorem doubleRightDualFunctor_μ_f (P Q : Karoubi C) :
    (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Karoubi C)) P Q).f =
      Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X ≫ (P.p ⊗ₘ Q.p)ᘁᘁ := by
  rw [doubleRightDualFunctor_μ, doubleRightDualFunctor_μ]
  simp only [comp_f, rightAdjointMate_f, rightDualTensorIso_inv_f, rightDualTensorIso_hom_f,
    rightDual_X, rightDual_p, Category.assoc]
  rw [comp_rightAdjointMate]
  have hidem : (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ = (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ := by
    rw [← comp_rightAdjointMate, tensorHom_comp_tensorHom, ← comp_rightAdjointMate,
      ← comp_rightAdjointMate, Q.idem, P.idem]
  have hidem_a : (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ (rightDualTensorIso P.X Q.X).homᘁ =
      (Q.pᘁ ⊗ₘ P.pᘁ)ᘁ ≫ (rightDualTensorIso P.X Q.X).homᘁ := by
    rw [← Category.assoc, hidem]
  rw [hidem_a, ← comp_rightAdjointMate, ← rightDualTensorIso_hom_naturality, comp_rightAdjointMate]
  exact (Category.assoc _ _ _).symm

private theorem rightDualUnitIso_hom_f :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact exactPairingUnit).hom.f =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  refine ExactPairing.rightHom_ext (X := 𝟙_ C) (Y := 𝟙_ C) ?_
  have h := congrArg Hom.f (ExactPairing.rightDualIso_hom_whiskerRight_evaluation
    (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact exactPairingUnit)
  refine Eq.trans ?_ (ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _).symm
  simpa [exactPairingUnit] using h

private theorem rightDualUnitIso_inv_f :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact exactPairingUnit).inv.f =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
  have h := congrArg Hom.f
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (Karoubi C))).exact
      exactPairingUnit).inv_hom_id
  simp only [comp_f, Karoubi.id_f, tensorUnit_p, rightDualUnitIso_hom_f] at h
  exact (Iso.comp_hom_eq_id _).1 h

private theorem doubleRightDualFunctor_ε_f :
    (Functor.LaxMonoidal.ε (doubleRightDualFunctor (Karoubi C))).f =
      Functor.LaxMonoidal.ε (doubleRightDualFunctor C) := by
  rw [doubleRightDualFunctor_ε_eq_rightAdjointMate, doubleRightDualFunctor_ε_eq_rightAdjointMate,
    comp_f, rightAdjointMate_f, rightDualUnitIso_inv_f, rightDualUnitIso_hom_f]

variable [PivotalCategory C]

/-- The idempotent completion of a pivotal category is pivotal. -/
instance instG2Pivotal : PivotalCategory (Karoubi C) where
  pivotalIso :=
    let j : ∀ P : Karoubi C, P ≅ (doubleRightDualFunctor (Karoubi C)).obj P := fun P ↦
      { hom := ⟨P.p ≫ (pivotalIsoApp P.X).hom, by
          change P.p ≫ (P.p ≫ (pivotalIsoApp P.X).hom) ≫ P.pᘁᘁ = P.p ≫ (pivotalIsoApp P.X).hom
          simp only [Category.assoc]
          rw [← pivotalIsoApp_hom_naturality, P.idem_assoc, P.idem_assoc]⟩
        inv := ⟨(pivotalIsoApp P.X).inv ≫ P.p, by
          change P.pᘁᘁ ≫ ((pivotalIsoApp P.X).inv ≫ P.p) ≫ P.p = (pivotalIsoApp P.X).inv ≫ P.p
          rw [Category.assoc, P.idem, pivotalIsoApp_inv_naturality_assoc, P.idem]⟩
        hom_inv_id := by
          ext
          change (P.p ≫ (pivotalIsoApp P.X).hom) ≫ (pivotalIsoApp P.X).inv ≫ P.p = P.p
          simp [Category.assoc]
        inv_hom_id := by
          ext
          change ((pivotalIsoApp P.X).inv ≫ P.p) ≫ P.p ≫ (pivotalIsoApp P.X).hom = P.pᘁᘁ
          rw [Category.assoc, P.idem_assoc, pivotalIsoApp_hom_naturality, Iso.inv_hom_id_assoc] }
    NatIso.ofComponents j fun {P Q} f ↦ by
      ext
      have h : f.f ≫ Q.p ≫ (pivotalIsoApp Q.X).hom =
          (P.p ≫ (pivotalIsoApp P.X).hom) ≫ f.fᘁᘁ := by
        rw [Karoubi.comp_p_assoc, Category.assoc, ← pivotalIsoApp_hom_naturality,
          Karoubi.p_comp_assoc]
      have hf2 : ((doubleRightDualFunctor (Karoubi C)).map f).f = f.fᘁᘁ := by
        change (fᘁᘁ).f = f.fᘁᘁ
        rw [rightAdjointMate_f, rightAdjointMate_f]
      have hL : (f ≫ (j Q).hom).f = f.f ≫ Q.p ≫ (pivotalIsoApp Q.X).hom := comp_f f (j Q).hom
      have hR : ((j P).hom ≫ (doubleRightDualFunctor (Karoubi C)).map f).f =
          (P.p ≫ (pivotalIsoApp P.X).hom) ≫ ((doubleRightDualFunctor (Karoubi C)).map f).f :=
        comp_f (j P).hom ((doubleRightDualFunctor (Karoubi C)).map f)
      exact hL.trans (h.trans ((congrArg ((P.p ≫ (pivotalIsoApp P.X).hom) ≫ ·) hf2.symm).trans
        hR.symm))
  pivotalIso_isMonoidal :=
    { unit := by
        ext
        change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ (pivotalIsoApp (𝟙_ C)).hom =
          (Functor.LaxMonoidal.ε (doubleRightDualFunctor (Karoubi C))).f
        rw [Category.id_comp, Category.id_comp, doubleRightDualFunctor_ε_f, pivotalIsoApp_unit_hom]
      tensor := fun P Q ↦ by
        ext
        have hnat : (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ) ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X =
            Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X ≫ (P.p ⊗ₘ Q.p)ᘁᘁ :=
          Functor.LaxMonoidal.μ_natural (doubleRightDualFunctor C) P.p Q.p
        have hP : P.p ≫ (pivotalIsoApp P.X).hom = (P.p ≫ (pivotalIsoApp P.X).hom) ≫ P.pᘁᘁ := by
          rw [Category.assoc, ← pivotalIsoApp_hom_naturality, P.idem_assoc]
        have hQ : Q.p ≫ (pivotalIsoApp Q.X).hom = (Q.p ≫ (pivotalIsoApp Q.X).hom) ≫ Q.pᘁᘁ := by
          rw [Category.assoc, ← pivotalIsoApp_hom_naturality, Q.idem_assoc]
        change (P.p ⊗ₘ Q.p) ≫ (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom =
          ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
            (Functor.LaxMonoidal.μ (doubleRightDualFunctor (Karoubi C)) P Q).f
        rw [doubleRightDualFunctor_μ_f]
        have hstep1 : (P.p ⊗ₘ Q.p) ≫ (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom =
            (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom := by
          rw [tensorHom_comp_tensorHom_assoc, P.idem, Q.idem]
        have hstep2 : (P.p ⊗ₘ Q.p) ≫ (pivotalIsoApp (P.X ⊗ Q.X)).hom =
            (P.p ⊗ₘ Q.p) ≫ ((pivotalIsoApp P.X).hom ⊗ₘ (pivotalIsoApp Q.X).hom) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X :=
          congrArg ((P.p ⊗ₘ Q.p) ≫ ·) (pivotalIsoApp_tensor_hom (C := C) P.X Q.X)
        have hstep3 : (P.p ⊗ₘ Q.p) ≫ ((pivotalIsoApp P.X).hom ⊗ₘ (pivotalIsoApp Q.X).hom) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X =
            ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X :=
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (tensorHom_comp_tensorHom P.p Q.p (pivotalIsoApp P.X).hom (pivotalIsoApp Q.X).hom))
        have hstep4 : ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X =
            (((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ)) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X :=
          congrArg (· ≫ Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X)
            (by rw [tensorHom_comp_tensorHom, ← hP, ← hQ])
        have hstep5 : (((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              (P.pᘁᘁ ⊗ₘ Q.pᘁᘁ)) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X =
            ((P.p ≫ (pivotalIsoApp P.X).hom) ⊗ₘ (Q.p ≫ (pivotalIsoApp Q.X).hom)) ≫
              Functor.LaxMonoidal.μ (doubleRightDualFunctor C) P.X Q.X ≫ (P.p ⊗ₘ Q.p)ᘁᘁ :=
          (Category.assoc _ _ _).trans (congrArg _ hnat)
        exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5))) }

@[simp] theorem g2_pivIso_hom_f (P : Karoubi C) :
    (pivotalIsoApp P).hom.f = P.p ≫ (pivotalIsoApp P.X).hom := by
  rw [← pivotalIso_hom_app]; rfl

@[simp] theorem g2_pivIso_inv_f (P : Karoubi C) :
    (pivotalIsoApp P).inv.f = (pivotalIsoApp P.X).inv ≫ P.p := by
  rw [← pivotalIso_inv_app]; rfl

/-- The left trace of a morphism in `Karoubi C` equals the left trace of its underlying morphism. -/
@[simp] theorem g2_lTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (leftTrace f).f = leftTrace f.f := by
  rw [leftTrace_eq_pivotalIsoApp, leftTrace_eq_pivotalIsoApp]
  simp only [comp_f, exactPairing_coevaluation_f, exactPairing_evaluation_f, whiskerLeft_f,
    g2_pivIso_inv_f, rightDual_X, rightDual_p, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← comp_rightAdjointMate, P.idem, Category.assoc,
    Karoubi.p_comp, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    ← comp_rightAdjointMate, P.idem, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightAdjointMate_comp_evaluation]
  simp only [← whiskerLeft_comp_assoc, Category.assoc, Karoubi.comp_p, P.idem]

/-- The right trace of a morphism in `Karoubi C` equals the right trace of its underlying morphism.
-/
@[simp] theorem g2_rTrace_f {P : Karoubi C} (f : P ⟶ P) :
    (rightTrace f).f = rightTrace f.f := by
  rw [rightTrace_eq_pivotalIsoApp, rightTrace_eq_pivotalIsoApp]
  simp only [comp_f, exactPairing_coevaluation_f, exactPairing_evaluation_f, whiskerRight_f,
    g2_pivIso_hom_f, rightDual_X, rightDual_p, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← comp_rightAdjointMate, P.idem, Karoubi.comp_p_assoc,
    tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, Karoubi.p_comp_assoc,
    ← whiskerLeft_comp_assoc, ← comp_rightAdjointMate, P.idem, ← rightAdjointMate_comp_evaluation,
    ← comp_whiskerRight_assoc, Category.assoc, ← pivotalIsoApp_hom_naturality,
    Karoubi.comp_p_assoc, comp_whiskerRight_assoc]

/-- The idempotent completion of a spherical category is spherical. -/
instance instG2Spheric [SphericalCategory C] : SphericalCategory (Karoubi C) where
  leftTrace_eq_rightTrace f := by
    ext
    rw [g2_lTrace_f, g2_rTrace_f, SphericalCategory.leftTrace_eq_rightTrace]

@[simp] theorem g2Tr_f [SphericalCategory C] {P : Karoubi C} (f : P ⟶ P) :
    (trace f).f = trace f.f := by
  rw [trace_eq_leftTrace, trace_eq_leftTrace]
  exact g2_lTrace_f f

end Pivotal

end CategoryTheory.Idempotents.Karoubi

/-! ### 4. Pivotal and Spherical Descent to `MonoidalQuotient I` -/

namespace TauCeti.MonoidalQuotient

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {I : MonoidalIdeal C}

/-- The quotient functor `toMonoidalQuotient I` is braided. -/
instance toMonoidalQuotientBraided [BraidedCategory C] : (toMonoidalQuotient I).Braided :=
  CategoryTheory.Quotient.functorBraided I.rel

section Pivotal

variable [RigidCategory C]

private theorem rightDualTensorIso_hom_eq (X Y : MonoidalQuotient I) :
    (rightDualTensorIso X Y).hom =
      (toMonoidalQuotient I).map (rightDualTensorIso X.as Y.as).hom := by
  apply ExactPairing.rightHom_ext (X := X ⊗ Y) (Y := Yᘁ ⊗ Xᘁ)
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  have e1 : ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) = (α_ _ _ _).hom ≫ (Yᘁ : MonoidalQuotient I) ◁ (α_ _ _ _).inv ≫
      (Yᘁ : MonoidalQuotient I) ◁ ε_ X Xᘁ ▷ Y ≫ (Yᘁ : MonoidalQuotient I) ◁ (λ_ Y).hom ≫
        ε_ Y Yᘁ := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  have e2 : ε_ (X.as ⊗ Y.as) ((Y.asᘁ : C) ⊗ (X.asᘁ : C)) =
      (α_ _ _ _).hom ≫ (Y.asᘁ : C) ◁ (α_ _ _ _).inv ≫
      (Y.asᘁ : C) ◁ ε_ X.as (X.asᘁ : C) ▷ Y.as ≫
      (Y.asᘁ : C) ◁ (λ_ Y.as).hom ≫ ε_ Y.as (Y.asᘁ : C) := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  have h1 := congrArg (toMonoidalQuotient I).map
    (rightDualTensorIso_hom_whiskerRight_evaluation X.as Y.as)
  rw [e2] at h1
  rw [e1, evaluation_rightDual, evaluation_rightDual, evaluation_rightDual]
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  change (toMonoidalQuotient I).map (ε_ (X ⊗ Y) (X ⊗ Y)ᘁ) = _
  rw [← h1]
  simp only [Functor.map_comp]
  rfl

private theorem rightDualUnitIso_hom_eq :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
        exactPairingUnit).hom =
      (toMonoidalQuotient I).map
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  refine ExactPairing.rightHom_ext (X := 𝟙_ (MonoidalQuotient I)) (Y := 𝟙_ (MonoidalQuotient I)) ?_
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation]
  have h1 := congrArg (toMonoidalQuotient I).map
    (ExactPairing.rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit)
  rw [Functor.map_comp] at h1
  exact (evaluation_rightDual _).trans h1.symm

private theorem rightDualUnitIso_inv_eq :
    (rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
        exactPairingUnit).inv =
      (toMonoidalQuotient I).map
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv := by
  let eQ := rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
    exactPairingUnit
  let eC := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have hinv := congrArg (toMonoidalQuotient I).map eC.inv_hom_id
  rw [Functor.map_comp, CategoryTheory.Functor.map_id, ← rightDualUnitIso_hom_eq] at hinv
  exact ((Iso.comp_hom_eq_id eQ).1 hinv).symm

private theorem doubleRightDualFunctor_μ_eq (X Y : MonoidalQuotient I) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor (MonoidalQuotient I)) X Y =
      (toMonoidalQuotient I).map (Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X.as Y.as) := by
  rcases X with ⟨X⟩
  rcases Y with ⟨Y⟩
  have h : (rightDualTensorIso ({ as := Y }ᘁ : MonoidalQuotient I)
        ({ as := X }ᘁ : MonoidalQuotient I)).inv ≫
        (rightDualTensorIso ({ as := X } : MonoidalQuotient I) { as := Y }).homᘁ =
      (toMonoidalQuotient I).map
        ((rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv ≫
          (rightDualTensorIso X Y).homᘁ) := by
    rw [Functor.map_comp, ← rightAdjointMate_map, rightDualTensorIso_hom_eq]
    congr 1
    have hinv := congrArg (toMonoidalQuotient I).map
      (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv_hom_id
    rw [Functor.map_comp, CategoryTheory.Functor.map_id,
      ← rightDualTensorIso_hom_eq ({ as := Yᘁ }) ({ as := Xᘁ })] at hinv
    exact ((Iso.comp_hom_eq_id _).1 hinv).symm
  exact (doubleRightDualFunctor_μ (C := MonoidalQuotient I) { as := X } { as := Y }).trans
    (h.trans (congrArg (toMonoidalQuotient I).map
      (doubleRightDualFunctor_μ (C := C) X Y)).symm)

private theorem doubleRightDualFunctor_ε_eq :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor (MonoidalQuotient I)) =
      (toMonoidalQuotient I).map (Functor.LaxMonoidal.ε (doubleRightDualFunctor C)) := by
  let eQ := rightDualIso (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))).exact
    exactPairingUnit
  let eC := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have hmate :
      @rightAdjointMate (MonoidalQuotient I) _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))) eQ.hom =
      (toMonoidalQuotient I).map
        (@rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual (𝟙_ C)) eC.hom) := by
    have h1 := @rightAdjointMate_map C _ _ _ _ I
      (@HasRightDual.rightDual C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C))) (𝟙_ C)
      (RightRigidCategory.rightDual _) (RightRigidCategory.rightDual (𝟙_ C)) eC.hom
    rw [← rightDualUnitIso_hom_eq (I := I)] at h1
    exact h1
  have h : eQ.inv ≫
        @rightAdjointMate (MonoidalQuotient I) _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual (𝟙_ (MonoidalQuotient I))) eQ.hom =
      (toMonoidalQuotient I).map (eC.inv ≫
        @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual (𝟙_ C)) eC.hom) := by
    rw [Functor.map_comp, rightDualUnitIso_inv_eq, hmate]
  exact (doubleRightDualFunctor_ε_eq_rightAdjointMate (C := MonoidalQuotient I)).trans
    (h.trans (congrArg (toMonoidalQuotient I).map
      (doubleRightDualFunctor_ε_eq_rightAdjointMate (C := C))).symm)

variable [PivotalCategory C]

/-- A pivotal structure descends to `MonoidalQuotient I`. -/
instance instG2Pivotal : PivotalCategory (MonoidalQuotient I) where
  pivotalIso :=
    NatIso.ofComponents
      (fun X ↦ (toMonoidalQuotient I).mapIso (pivotalIsoApp X.as))
      fun {X Y} f ↦ by
        obtain ⟨g, rfl⟩ := (toMonoidalQuotient I).map_surjective f
        change (toMonoidalQuotient I).map g ≫ (toMonoidalQuotient I).map (pivotalIsoApp Y.as).hom =
          (toMonoidalQuotient I).map (pivotalIsoApp X.as).hom ≫ ((toMonoidalQuotient I).map g)ᘁᘁ
        rw [rightAdjointMate_map, rightAdjointMate_map, ← Functor.map_comp, ← Functor.map_comp,
          pivotalIsoApp_hom_naturality]
  pivotalIso_isMonoidal :=
    { unit := by
        change 𝟙 (𝟙_ (MonoidalQuotient I)) ≫ (toMonoidalQuotient I).map (pivotalIsoApp (𝟙_ C)).hom =
          Functor.LaxMonoidal.ε (doubleRightDualFunctor (MonoidalQuotient I))
        rw [Category.id_comp, doubleRightDualFunctor_ε_eq]
        exact congrArg (toMonoidalQuotient I).map (pivotalIsoApp_unit_hom (C := C))
      tensor := fun X Y ↦ by
        have h1 := (congrArg (toMonoidalQuotient I).map
          (pivotalIsoApp_tensor_hom (C := C) X.as Y.as)).trans
            ((toMonoidalQuotient I).map_comp ((pivotalIsoApp X.as).hom ⊗ₘ (pivotalIsoApp Y.as).hom)
              (Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X.as Y.as))
        have h2 : (toMonoidalQuotient I).map
              ((pivotalIsoApp X.as).hom ⊗ₘ (pivotalIsoApp Y.as).hom) =
            (toMonoidalQuotient I).map (pivotalIsoApp X.as).hom ⊗ₘ
              (toMonoidalQuotient I).map (pivotalIsoApp Y.as).hom :=
          (CategoryTheory.Quotient.map_tensorHom_map (r := I.rel) _ _).symm
        change 𝟙 (X ⊗ Y) ≫ (toMonoidalQuotient I).map (pivotalIsoApp (X.as ⊗ Y.as)).hom =
          ((toMonoidalQuotient I).map (pivotalIsoApp X.as).hom ⊗ₘ
            (toMonoidalQuotient I).map (pivotalIsoApp Y.as).hom) ≫
            Functor.LaxMonoidal.μ (doubleRightDualFunctor (MonoidalQuotient I)) X Y
        rw [Category.id_comp]
        exact h1.trans (by
          refine Eq.trans (congrArg (· ≫ _) h2) ?_
          exact congrArg (_ ≫ ·) (doubleRightDualFunctor_μ_eq X Y).symm) }

@[simp] theorem pivotalIsoApp_hom_eq (X : MonoidalQuotient I) :
    (pivotalIsoApp X).hom = (toMonoidalQuotient I).map (pivotalIsoApp X.as).hom := by
  rw [← pivotalIso_hom_app]; rfl

@[simp] theorem pivotalIsoApp_inv_eq (X : MonoidalQuotient I) :
    (pivotalIsoApp X).inv = (toMonoidalQuotient I).map (pivotalIsoApp X.as).inv := by
  rw [← pivotalIso_inv_app]; rfl

/-- The quotient functor `toMonoidalQuotient I` is pivotal. -/
instance toMonoidalQuotientIsPivotal : (toMonoidalQuotient I).IsPivotal := by
  refine Functor.IsPivotal.mk' fun X ↦ ?_
  have hδ (Y : C) : ((toMonoidalQuotient I).mapRightDualIso Y).hom = 𝟙 _ := by
    apply ExactPairing.rightHom_ext (X := (toMonoidalQuotient I).obj Y)
      (Y := ((toMonoidalQuotient I).obj Y)ᘁ)
    rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation]
    simp
  simp only [hδ, rightAdjointMate_id, Category.comp_id]
  exact (pivotalIsoApp_hom_eq ((toMonoidalQuotient I).obj X)).symm.trans (Category.comp_id _).symm

/-- A spherical structure descends to `MonoidalQuotient I`. -/
instance instG2Spheric [SphericalCategory C] :
    SphericalCategory (MonoidalQuotient I) where
  leftTrace_eq_rightTrace {X} f := by
    obtain ⟨g, rfl⟩ := (toMonoidalQuotient I).map_surjective f
    rw [Functor.leftTrace_map, Functor.rightTrace_map, SphericalCategory.leftTrace_eq_rightTrace]

theorem trace_map [SphericalCategory C] {X : C} (f : X ⟶ X) :
    trace ((toMonoidalQuotient I).map f) = (toMonoidalQuotient I).map (trace f) := by
  rw [Functor.trace_map]
  simp

@[simp] theorem quantumDim_obj [SphericalCategory C] (X : C) :
    quantumDim ((toMonoidalQuotient I).obj X) = (toMonoidalQuotient I).map (quantumDim X) := by
  rw [← trace_id, ← trace_id, ← (toMonoidalQuotient I).map_id, trace_map]

theorem balancedTwist_hom_obj [BraidedCategory C] (X : C) :
    (balancedOfBraidedPivotal (MonoidalQuotient I)).twist.hom.app ((toMonoidalQuotient I).obj X) =
      (toMonoidalQuotient I).map ((balancedOfBraidedPivotal C).twist.hom.app X) :=
  (((toMonoidalQuotient I).map_balancedOfBraidedPivotal_twist_iff X).mpr
    ((toMonoidalQuotient I).map_pivotalIsoApp_hom_comp_mapRightDualIso_hom X)).symm

end Pivotal

end TauCeti.MonoidalQuotient
