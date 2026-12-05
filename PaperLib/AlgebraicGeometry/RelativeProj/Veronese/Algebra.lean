module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic

/-!
# Veronese Graded Algebras

For a scheme `X`, an `ℕ`-graded commutative `𝒪_X`-algebra `A`, and `d : ℕ`, this module constructs
the `d`-th Veronese graded algebra `A.veronese d` with components `(A.veronese d).X n = A.X (n * d)`
as endofunctors on `CommMon (GradedObject ℕ X.Modules)` and `GradedQuasicoherentAlgebra X`,
together with the coherence natural isomorphisms `A^{(1)} ≅ A` and `(A^{(d)})^{(e)} ≅ A^{(d * e)}`.

## Main declarations

* `CategoryTheory.CommMon.veronese`, `veroneseMap`, `veroneseFunctor`, `veroneseOneIso`,
  `veroneseMulIso`, `veroneseOneNatIso`, `veroneseMulNatIso`: the `d`-th Veronese graded
  `𝒪_X`-algebra endofunctor and its unit and composition coherence isomorphisms.
* `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.veroneseFunctor`, `veroneseOneNatIso`,
  `veroneseMulNatIso`: restriction of the Veronese endofunctor and coherence isomorphisms to
  graded quasi-coherent `𝒪_X`-algebras.
-/

public section

open CategoryTheory MonoidalCategory MonObj

universe u

namespace CategoryTheory.CommMon
open _root_.AlgebraicGeometry
noncomputable section VeroneseAlgebra
variable {X : Scheme.{u}}
private def commMonHomOfHomogeneous {B A : CommMon (GradedObject ℕ X.Modules)}
    (f : ∀ n, B.toMon.X n ⟶ A.toMon.X n)
    (one_f : B.toMon.one ≫ f 0 = A.toMon.one)
    (mul_f : ∀ i j, (f i ⊗ₘ f j) ≫ A.toMon.mul i j = B.toMon.mul i j ≫ f (i + j)) : B ⟶ A :=
  have hf := GradedObject.isMonHom_of_homogeneous (X := B.toMon.X) (Y := A.toMon.X) f
    (by
      rw [Mon.one_eq, Mon.one_eq] at one_f
      rw [← cancel_epi (GradedObject.Monoidal.tensorUnit₀ (C := X.Modules)).inv]
      exact (Category.assoc _ _ _).symm.trans one_f)
    (fun i j ↦ by
      have h := mul_f i j; rw [Mon.mul_eq, Mon.mul_eq] at h
      exact (Category.assoc _ _ _).symm.trans h.symm)
  CommMon.homMk (Mon.Hom.mk' (M := B.toMon) (N := A.toMon) f hf.one_hom hf.mul_hom)

private theorem eqToHom_comp_hom_apply {B A : CommMon (GradedObject ℕ X.Modules)}
    (φ : B ⟶ A) {a b : ℕ} (h : a = b) :
    eqToHom (congrArg B.toMon.X h) ≫ φ.hom.hom b =
      φ.hom.hom a ≫ eqToHom (congrArg A.toMon.X h) := by subst h; simp

private theorem eqToHom_tensor_mul {A : CommMon (GradedObject ℕ X.Modules)}
    {i i' j j' : ℕ} (hi : i = i') (hj : j = j') :
    (eqToHom (congrArg A.toMon.X hi) ⊗ₘ eqToHom (congrArg A.toMon.X hj)) ≫ A.toMon.mul i' j' =
      A.toMon.mul i j ≫ eqToHom (congrArg A.toMon.X (congrArg₂ (· + ·) hi hj)) := by
  subst hi hj; simp

private theorem veronese_one_mul (A : CommMon (GradedObject ℕ X.Modules)) (d n : ℕ) :
    ((A.toMon.one ≫ eqToHom (congrArg A.toMon.X (Nat.zero_mul d).symm)) ▷ A.toMon.X (n * d)) ≫
        A.toMon.mul (0 * d) (n * d) ≫ eqToHom (congrArg A.toMon.X (Nat.add_mul 0 n d).symm) =
      (λ_ (A.toMon.X (n * d))).hom ≫
        eqToHom (congrArg (fun k ↦ A.toMon.X (k * d)) (Nat.zero_add n).symm) := by
  rw [comp_whiskerRight_assoc]
  have h := eqToHom_tensor_mul (A := A) (Nat.zero_mul d).symm (rfl : n * d = n * d)
  simp only [eqToHom_refl, tensorHom_id] at h
  rw [reassoc_of% h, A.toMon.one_mul_assoc (n * d)]; simp only [eqToHom_trans]

private theorem veronese_mul_one (A : CommMon (GradedObject ℕ X.Modules)) (d n : ℕ) :
    (A.toMon.X (n * d) ◁ (A.toMon.one ≫ eqToHom (congrArg A.toMon.X (Nat.zero_mul d).symm))) ≫
        A.toMon.mul (n * d) (0 * d) ≫ eqToHom (congrArg A.toMon.X (Nat.add_mul n 0 d).symm) =
      (ρ_ (A.toMon.X (n * d))).hom ≫
        eqToHom (congrArg (fun k ↦ A.toMon.X (k * d)) (Nat.add_zero n).symm) := by
  rw [whiskerLeft_comp_assoc]
  have h := eqToHom_tensor_mul (A := A) (rfl : n * d = n * d) (Nat.zero_mul d).symm
  simp only [eqToHom_refl, id_tensorHom] at h
  rw [reassoc_of% h, A.toMon.mul_one_assoc (n * d)]; simp only [eqToHom_trans]

private theorem veronese_mul_assoc (A : CommMon (GradedObject ℕ X.Modules)) (d i j k : ℕ) :
    ((A.toMon.mul (i * d) (j * d) ≫ eqToHom (congrArg A.toMon.X (Nat.add_mul i j d).symm)) ▷
        A.toMon.X (k * d)) ≫
        A.toMon.mul ((i + j) * d) (k * d) ≫
        eqToHom (congrArg A.toMon.X (Nat.add_mul (i + j) k d).symm) =
      (α_ _ _ _).hom ≫
        (A.toMon.X (i * d) ◁ (A.toMon.mul (j * d) (k * d) ≫
          eqToHom (congrArg A.toMon.X (Nat.add_mul j k d).symm))) ≫
        (A.toMon.mul (i * d) ((j + k) * d) ≫
          eqToHom (congrArg A.toMon.X (Nat.add_mul i (j + k) d).symm)) ≫
        eqToHom (congrArg (fun n ↦ A.toMon.X (n * d)) (Nat.add_assoc i j k).symm) := by
  rw [comp_whiskerRight_assoc, whiskerLeft_comp_assoc,
    Category.assoc (A.toMon.mul (i * d) ((j + k) * d))]
  have hl := eqToHom_tensor_mul (A := A) (Nat.add_mul i j d).symm (rfl : k * d = k * d)
  have hr := eqToHom_tensor_mul (A := A) (rfl : i * d = i * d) (Nat.add_mul j k d).symm
  simp only [eqToHom_refl, tensorHom_id, id_tensorHom] at hl hr
  rw [reassoc_of% hl, reassoc_of% hr, A.toMon.mul_assoc_assoc (i * d) (j * d) (k * d)]
  simp only [eqToHom_trans]

private theorem veronese_mul_comm (A : CommMon (GradedObject ℕ X.Modules)) (d i j : ℕ) :
    (β_ (A.toMon.X (i * d)) (A.toMon.X (j * d))).hom ≫
        A.toMon.mul (j * d) (i * d) ≫ eqToHom (congrArg A.toMon.X (Nat.add_mul j i d).symm) =
      (A.toMon.mul (i * d) (j * d) ≫ eqToHom (congrArg A.toMon.X (Nat.add_mul i j d).symm)) ≫
        eqToHom (congrArg (fun n ↦ A.toMon.X (n * d)) (Nat.add_comm i j)) := by
  rw [A.mul_comm_assoc (i * d) (j * d)]; simp only [Category.assoc, eqToHom_trans]

/-- The **`d`-th Veronese graded `𝒪_X`-algebra** `A^{(d)}` of an `ℕ`-graded commutative
`𝒪_X`-algebra `A`, with `(A.veronese d).X n = A.X (n * d)`. -/
def veronese (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) :
    CommMon (GradedObject ℕ X.Modules) :=
  let M : GradedObject ℕ X.Modules := fun n ↦ A.toMon.X (n * d)
  let oneV : 𝟙_ X.Modules ⟶ M 0 :=
    A.toMon.one ≫ eqToHom (congrArg A.toMon.X (Nat.zero_mul d).symm)
  let mulV : ∀ i j, M i ⊗ M j ⟶ M (i + j) := fun i j ↦
    A.toMon.mul (i * d) (j * d) ≫ eqToHom (congrArg A.toMon.X (Nat.add_mul i j d).symm)
  let m : MonObj M := GradedObject.monObjOfHomogeneous M oneV mulV
    (veronese_one_mul A d) (veronese_mul_one A d) (veronese_mul_assoc A d)
  @CommMon.mk (GradedObject ℕ X.Modules) _ _ _ M m
    (GradedObject.isCommMonObj_monObjOfHomogeneous M oneV mulV
      (veronese_one_mul A d) (veronese_mul_one A d) (veronese_mul_assoc A d)
      (veronese_mul_comm A d))

/-- The degree-`n` component of `A.veronese d` is `A.X (n * d)`. -/
theorem veronese_X (A : CommMon (GradedObject ℕ X.Modules)) (d n : ℕ) :
    (A.veronese d).X n = A.X (n * d) := (rfl)

/-- The degree-`n` component of `(A.veronese d).toMon` is `A.toMon.X (n * d)`. -/
theorem veronese_toMon_X (A : CommMon (GradedObject ℕ X.Modules)) (d n : ℕ) :
    (A.veronese d).toMon.X n = A.toMon.X (n * d) := (rfl)

/-- The unit of `A.veronese d` is the unit of `A` transported along `0 = 0 * d`. -/
@[simp] theorem one_veronese (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) :
    (A.veronese d).toMon.one =
      A.toMon.one ≫ eqToHom ((congrArg A.toMon.X (Nat.zero_mul d).symm).trans
        (A.veronese_toMon_X d 0).symm) := by
  rw [Mon.one_eq]
  change (GradedObject.Monoidal.tensorUnit₀ (C := X.Modules)).inv ≫
    GradedObject.Monoidal.oneOfDegreeZero (fun n ↦ A.toMon.X (n * d)) _ 0 = _
  rw [GradedObject.Monoidal.oneOfDegreeZero_zero, Iso.inv_hom_id_assoc]; rfl

/-- The homogeneous multiplication of `A.veronese d` in degrees `(i, j)`. -/
@[simp] theorem mul_veronese (A : CommMon (GradedObject ℕ X.Modules)) (d i j : ℕ) :
    (A.veronese d).toMon.mul i j =
      (eqToHom (A.veronese_toMon_X d i) ⊗ₘ eqToHom (A.veronese_toMon_X d j)) ≫
        A.toMon.mul (i * d) (j * d) ≫
        eqToHom ((congrArg A.toMon.X (Nat.add_mul i j d).symm).trans
          (A.veronese_toMon_X d (i + j)).symm) := by
  rw [Mon.mul_eq]
  change GradedObject.Monoidal.ιTensorObj (fun n ↦ A.toMon.X (n * d))
      (fun n ↦ A.toMon.X (n * d)) i j (i + j) rfl ≫
    GradedObject.Monoidal.mulOfHomogeneous (fun n ↦ A.toMon.X (n * d)) _ (i + j) = _
  rw [GradedObject.Monoidal.ιTensorObj_mulOfHomogeneous]
  change A.toMon.mul (i * d) (j * d) ≫ eqToHom _ ≫ eqToHom rfl =
    (eqToHom rfl ⊗ₘ eqToHom rfl) ≫ A.toMon.mul (i * d) (j * d) ≫ eqToHom _
  simp

/-- Every homogeneous component of `A.veronese d` is quasi-coherent when `A` is. -/
instance isQuasicoherent_veronese (A : CommMon (GradedObject ℕ X.Modules))
    [∀ n, (A.X n).IsQuasicoherent] (d n : ℕ) : ((A.veronese d).X n).IsQuasicoherent :=
  (A.veronese_X d n).symm ▸ inferInstanceAs (A.X (n * d)).IsQuasicoherent

private lemma eqToHom_comp_eqToHom_tensor {M₁ M₂ N₁ N₂ P₁ P₂ : X.Modules}
    (h₁ : M₁ = N₁) (h₂ : M₂ = N₂) (k₁ : N₁ = P₁) (k₂ : N₂ = P₂) :
    eqToHom (h₁.trans k₁) ⊗ₘ eqToHom (h₂.trans k₂) =
      (eqToHom h₁ ⊗ₘ eqToHom h₂) ≫ (eqToHom k₁ ⊗ₘ eqToHom k₂) := by subst h₁ h₂ k₁ k₂; simp

/-- Action of a graded algebra morphism `φ : B ⟶ A` on `d`-th Veronese algebras. -/
def veroneseMap {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) (d : ℕ) :
    B.veronese d ⟶ A.veronese d :=
  commMonHomOfHomogeneous
    (fun n ↦ eqToHom (B.veronese_toMon_X d n) ≫ φ.hom.hom (n * d) ≫
      eqToHom (A.veronese_toMon_X d n).symm)
    (by
      rw [one_veronese, one_veronese, Category.assoc, eqToHom_trans_assoc]
      have h0 : eqToHom ((congrArg B.toMon.X (Nat.zero_mul d).symm).trans
          ((B.veronese_toMon_X d 0).symm.trans (B.veronese_toMon_X d 0))) =
          eqToHom (congrArg B.toMon.X (Nat.zero_mul d).symm) := rfl
      rw [h0, reassoc_of% (eqToHom_comp_hom_apply φ (Nat.zero_mul d).symm),
        Mon.one_map_assoc φ.hom, eqToHom_trans])
    (fun i j ↦ by
      rw [mul_veronese, mul_veronese]
      have hL : ((eqToHom (B.veronese_toMon_X d i) ≫ φ.hom.hom (i * d) ≫
            eqToHom (A.veronese_toMon_X d i).symm) ⊗ₘ
          (eqToHom (B.veronese_toMon_X d j) ≫ φ.hom.hom (j * d) ≫
            eqToHom (A.veronese_toMon_X d j).symm)) ≫
          (eqToHom (A.veronese_toMon_X d i) ⊗ₘ eqToHom (A.veronese_toMon_X d j)) =
          (eqToHom (B.veronese_toMon_X d i) ⊗ₘ eqToHom (B.veronese_toMon_X d j)) ≫
            (φ.hom.hom (i * d) ⊗ₘ φ.hom.hom (j * d)) := by
        simp only [tensorHom_comp_tensorHom, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
      rw [reassoc_of% hL, Mon.map_mul_assoc φ.hom (i * d) (j * d)]
      simp only [Category.assoc, eqToHom_trans_assoc]
      rw [reassoc_of% (eqToHom_comp_hom_apply φ (Nat.add_mul i j d).symm), eqToHom_trans])

/-- Degree-`n` component of `veroneseMap φ d`. -/
@[simp]
theorem veroneseMap_hom_hom {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) (d n : ℕ) :
    (veroneseMap φ d).hom.hom n = eqToHom (B.veronese_toMon_X d n) ≫ φ.hom.hom (n * d) ≫
      eqToHom (A.veronese_toMon_X d n).symm := by rfl

/-- `veroneseMap` preserves identity morphisms. -/
@[simp]
theorem veroneseMap_id (A : CommMon (GradedObject ℕ X.Modules)) (d : ℕ) :
    veroneseMap (𝟙 A) d = 𝟙 (A.veronese d) :=
  CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦ by
    rw [veroneseMap_hom_hom]; change eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = 𝟙 _
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl])

/-- `veroneseMap` preserves composition of graded algebra morphisms. -/
@[simp]
theorem veroneseMap_comp {C B A : CommMon (GradedObject ℕ X.Modules)}
    (φ : C ⟶ B) (ψ : B ⟶ A) (d : ℕ) :
    veroneseMap (φ ≫ ψ) d = veroneseMap φ d ≫ veroneseMap ψ d :=
  CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦ by
    change (veroneseMap (φ ≫ ψ) d).hom.hom n =
      (veroneseMap φ d).hom.hom n ≫ (veroneseMap ψ d).hom.hom n
    simp only [veroneseMap_hom_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]; rfl)

/-- The `d`-th Veronese endofunctor on `ℕ`-graded commutative `𝒪_X`-algebras. -/
@[expose] def veroneseFunctor (d : ℕ) :
    CommMon (GradedObject ℕ X.Modules) ⥤ CommMon (GradedObject ℕ X.Modules) where
  obj A := A.veronese d
  map φ := veroneseMap φ d
  map_id A := veroneseMap_id A d
  map_comp φ ψ := veroneseMap_comp φ ψ d

/-- Object action of `CommMon.veroneseFunctor`. -/
@[simp]
theorem veroneseFunctor_obj (d : ℕ) (A : CommMon (GradedObject ℕ X.Modules)) :
    (veroneseFunctor (X := X) d).obj A = A.veronese d := rfl

/-- Morphism action of `CommMon.veroneseFunctor`. -/
@[simp]
theorem veroneseFunctor_map (d : ℕ) {B A : CommMon (GradedObject ℕ X.Modules)} (φ : B ⟶ A) :
    (veroneseFunctor (X := X) d).map φ = veroneseMap φ d := rfl

/-- Canonical isomorphism `A^{(1)} ≅ A` identifying the `1`-st Veronese algebra with `A`. -/
def veroneseOneIso (A : CommMon (GradedObject ℕ X.Modules)) : A.veronese 1 ≅ A :=
  let h (n : ℕ) : (A.veronese 1).toMon.X n = A.toMon.X n :=
    (A.veronese_toMon_X 1 n).trans (congrArg A.toMon.X (Nat.mul_one n))
  { hom := commMonHomOfHomogeneous (fun n ↦ eqToHom (h n))
      (by rw [one_veronese, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
      (fun i j ↦ by
        rw [mul_veronese, eqToHom_comp_eqToHom_tensor (A.veronese_toMon_X 1 i)
          (A.veronese_toMon_X 1 j) (congrArg A.toMon.X (Nat.mul_one i))
          (congrArg A.toMon.X (Nat.mul_one j)), Category.assoc,
          eqToHom_tensor_mul (A := A) (Nat.mul_one i) (Nat.mul_one j),
          Category.assoc, Category.assoc, eqToHom_trans])
    inv := commMonHomOfHomogeneous (fun n ↦ eqToHom (h n).symm)
      (by rw [one_veronese])
      (fun i j ↦ by
        rw [mul_veronese, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_trans,
          reassoc_of% (eqToHom_tensor_mul (A := A) (Nat.mul_one i).symm (Nat.mul_one j).symm),
          eqToHom_trans])
    hom_inv_id := CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦
      (eqToHom_trans (h n) (h n).symm).trans (eqToHom_refl _ _))
    inv_hom_id := CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦
      (eqToHom_trans (h n).symm (h n)).trans (eqToHom_refl _ _)) }

/-- Degree-`n` forward component of `veroneseOneIso A`. -/
@[simp]
theorem veroneseOneIso_hom_hom_hom (A : CommMon (GradedObject ℕ X.Modules)) (n : ℕ) :
    (veroneseOneIso A).hom.hom.hom n =
      eqToHom ((A.veronese_toMon_X 1 n).trans (congrArg A.toMon.X (Nat.mul_one n))) := by rfl

/-- Degree-`n` inverse component of `veroneseOneIso A`. -/
@[simp]
theorem veroneseOneIso_inv_hom_hom (A : CommMon (GradedObject ℕ X.Modules)) (n : ℕ) :
    (veroneseOneIso A).inv.hom.hom n =
      eqToHom ((A.veronese_toMon_X 1 n).trans (congrArg A.toMon.X (Nat.mul_one n))).symm := by rfl

/-- Canonical natural isomorphism `veroneseFunctor 1 ≅ 𝟭 _`. -/
def veroneseOneNatIso : veroneseFunctor (X := X) 1 ≅ 𝟭 _ :=
  NatIso.ofComponents veroneseOneIso fun {B A} φ ↦
    CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦ by
      change (veroneseMap φ 1).hom.hom n ≫ (veroneseOneIso A).hom.hom.hom n =
        (veroneseOneIso B).hom.hom.hom n ≫ φ.hom.hom n
      rw [veroneseMap_hom_hom, veroneseOneIso_hom_hom_hom, veroneseOneIso_hom_hom_hom,
        Category.assoc, Category.assoc, eqToHom_trans]
      have hA : eqToHom ((A.veronese_toMon_X 1 n).symm.trans
          ((A.veronese_toMon_X 1 n).trans (congrArg A.toMon.X (Nat.mul_one n)))) =
          eqToHom (congrArg A.toMon.X (Nat.mul_one n)) := rfl
      rw [hA, ← eqToHom_comp_hom_apply φ (Nat.mul_one n), eqToHom_trans_assoc])

/-- Forward component of `veroneseOneNatIso` at `A`. -/
@[simp]
theorem veroneseOneNatIso_hom_app (A : CommMon (GradedObject ℕ X.Modules)) :
    (veroneseOneNatIso (X := X)).hom.app A = (veroneseOneIso A).hom := by rfl

/-- Inverse component of `veroneseOneNatIso` at `A`. -/
@[simp]
theorem veroneseOneNatIso_inv_app (A : CommMon (GradedObject ℕ X.Modules)) :
    (veroneseOneNatIso (X := X)).inv.app A = (veroneseOneIso A).inv := by rfl

/-- Canonical isomorphism `(A^{(d)})^{(e)} ≅ A^{(d * e)}` for iterated Veronese algebras. -/
def veroneseMulIso (A : CommMon (GradedObject ℕ X.Modules)) (d e : ℕ) :
    (A.veronese d).veronese e ≅ A.veronese (d * e) :=
  let hd (n : ℕ) : (n * e) * d = n * (d * e) :=
    (Nat.mul_assoc n e d).trans (congrArg (n * ·) (Nat.mul_comm e d))
  let h (n : ℕ) : ((A.veronese d).veronese e).toMon.X n = (A.veronese (d * e)).toMon.X n :=
    (((A.veronese d).veronese_toMon_X e n).trans (A.veronese_toMon_X d (n * e))).trans
      ((congrArg A.toMon.X (hd n)).trans (A.veronese_toMon_X (d * e) n).symm)
  { hom := commMonHomOfHomogeneous (fun n ↦ eqToHom (h n))
      (by rw [one_veronese, one_veronese, one_veronese]; simp only [Category.assoc, eqToHom_trans])
      (fun i j ↦ by
        rw [mul_veronese, mul_veronese, mul_veronese]
        simp only [tensorHom_comp_tensorHom_assoc, eqToHom_trans, Category.assoc]
        have h1 : eqToHom ((h i).trans (A.veronese_toMon_X (d * e) i)) ⊗ₘ
            eqToHom ((h j).trans (A.veronese_toMon_X (d * e) j)) =
            (eqToHom (((A.veronese d).veronese_toMon_X e i).trans (A.veronese_toMon_X d (i * e))) ⊗ₘ
              eqToHom (((A.veronese d).veronese_toMon_X e j).trans
                (A.veronese_toMon_X d (j * e)))) ≫
            (eqToHom (congrArg A.toMon.X (hd i)) ⊗ₘ eqToHom (congrArg A.toMon.X (hd j))) :=
          eqToHom_comp_eqToHom_tensor _ _ _ _
        rw [reassoc_of% h1, reassoc_of% (eqToHom_tensor_mul (A := A) (hd i) (hd j)), eqToHom_trans])
    inv := commMonHomOfHomogeneous (fun n ↦ eqToHom (h n).symm)
      (by rw [one_veronese, one_veronese, one_veronese]; simp only [Category.assoc, eqToHom_trans])
      (fun i j ↦ by
        rw [mul_veronese, mul_veronese, mul_veronese]
        simp only [tensorHom_comp_tensorHom_assoc, eqToHom_trans, Category.assoc]
        have h1 : eqToHom ((h i).symm.trans (((A.veronese d).veronese_toMon_X e i).trans
              (A.veronese_toMon_X d (i * e)))) ⊗ₘ
            eqToHom ((h j).symm.trans (((A.veronese d).veronese_toMon_X e j).trans
              (A.veronese_toMon_X d (j * e)))) =
            (eqToHom (A.veronese_toMon_X (d * e) i) ⊗ₘ eqToHom (A.veronese_toMon_X (d * e) j)) ≫
            (eqToHom (congrArg A.toMon.X (hd i).symm) ⊗ₘ
              eqToHom (congrArg A.toMon.X (hd j).symm)) :=
          eqToHom_comp_eqToHom_tensor _ _ _ _
        rw [reassoc_of% h1, reassoc_of% (eqToHom_tensor_mul (A := A) (hd i).symm (hd j).symm),
          eqToHom_trans])
    hom_inv_id := CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦
      (eqToHom_trans (h n) (h n).symm).trans (eqToHom_refl _ _))
    inv_hom_id := CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦
      (eqToHom_trans (h n).symm (h n)).trans (eqToHom_refl _ _)) }

/-- Degree-`n` forward component of `veroneseMulIso A d e`. -/
@[simp]
theorem veroneseMulIso_hom_hom_hom (A : CommMon (GradedObject ℕ X.Modules)) (d e n : ℕ) :
    (veroneseMulIso A d e).hom.hom.hom n =
      eqToHom ((((A.veronese d).veronese_toMon_X e n).trans (A.veronese_toMon_X d (n * e))).trans
        ((congrArg A.toMon.X
          ((Nat.mul_assoc n e d).trans (congrArg (n * ·) (Nat.mul_comm e d)))).trans
          (A.veronese_toMon_X (d * e) n).symm)) := by rfl

/-- Degree-`n` inverse component of `veroneseMulIso A d e`. -/
@[simp]
theorem veroneseMulIso_inv_hom_hom (A : CommMon (GradedObject ℕ X.Modules)) (d e n : ℕ) :
    (veroneseMulIso A d e).inv.hom.hom n =
      eqToHom ((((A.veronese d).veronese_toMon_X e n).trans (A.veronese_toMon_X d (n * e))).trans
        ((congrArg A.toMon.X
          ((Nat.mul_assoc n e d).trans (congrArg (n * ·) (Nat.mul_comm e d)))).trans
          (A.veronese_toMon_X (d * e) n).symm)).symm := by rfl

/-- Canonical natural isomorphism `veroneseFunctor d ⋙ veroneseFunctor e ≅ veroneseFunctor (d * e)`.
-/
def veroneseMulNatIso (d e : ℕ) :
    veroneseFunctor (X := X) d ⋙ veroneseFunctor e ≅ veroneseFunctor (d * e) :=
  NatIso.ofComponents (fun A ↦ veroneseMulIso A d e) fun {B A} φ ↦
    CommMon.hom_ext _ _ (GradedObject.hom_ext _ _ fun n ↦ by
      change (veroneseMap (veroneseMap φ d) e).hom.hom n ≫ (veroneseMulIso A d e).hom.hom.hom n =
        (veroneseMulIso B d e).hom.hom.hom n ≫ (veroneseMap φ (d * e)).hom.hom n
      have hd : (n * e) * d = n * (d * e) :=
        (Nat.mul_assoc n e d).trans (congrArg (n * ·) (Nat.mul_comm e d))
      simp only [veroneseMap_hom_hom, veroneseMulIso_hom_hom_hom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans]
      have hR : eqToHom ((((B.veronese d).veronese_toMon_X e n).trans
          (B.veronese_toMon_X d (n * e))).trans ((congrArg B.toMon.X hd).trans
          ((B.veronese_toMon_X (d * e) n).symm.trans (B.veronese_toMon_X (d * e) n)))) =
          eqToHom (((B.veronese d).veronese_toMon_X e n).trans (B.veronese_toMon_X d (n * e))) ≫
            eqToHom (congrArg B.toMon.X hd) := (eqToHom_trans _ _).symm
      rw [reassoc_of% hR, reassoc_of% (eqToHom_comp_hom_apply φ hd), eqToHom_trans])

/-- Forward component of `veroneseMulNatIso d e` at `A`. -/
@[simp]
theorem veroneseMulNatIso_hom_app (d e : ℕ) (A : CommMon (GradedObject ℕ X.Modules)) :
    (veroneseMulNatIso (X := X) d e).hom.app A = (veroneseMulIso A d e).hom := by rfl

/-- Inverse component of `veroneseMulNatIso d e` at `A`. -/
@[simp]
theorem veroneseMulNatIso_inv_app (d e : ℕ) (A : CommMon (GradedObject ℕ X.Modules)) :
    (veroneseMulNatIso (X := X) d e).inv.app A = (veroneseMulIso A d e).inv := by rfl

end VeroneseAlgebra
end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open _root_.AlgebraicGeometry

/-- The `d`-th Veronese endofunctor `(-)^{(d)} : GradedQuasicoherentAlgebra X ⥤
GradedQuasicoherentAlgebra X`. -/
@[expose] noncomputable def veroneseFunctor (X : Scheme.{u}) (d : ℕ) :
    GradedQuasicoherentAlgebra X ⥤ GradedQuasicoherentAlgebra X where
  obj A := ⟨A.obj.veronese d, (isGradedQuasicoherentAlgebra_iff _).mpr fun n ↦
    A.obj.isQuasicoherent_veronese d n⟩
  map φ := ⟨CommMon.veroneseMap φ.hom d⟩
  map_id A := ObjectProperty.hom_ext _ (CommMon.veroneseMap_id A.obj d)
  map_comp φ ψ := ObjectProperty.hom_ext _ (CommMon.veroneseMap_comp φ.hom ψ.hom d)

/-- Object action of `GradedQuasicoherentAlgebra.veroneseFunctor`. -/
@[simp]
theorem veroneseFunctor_obj {X : Scheme.{u}} (d : ℕ) (A : GradedQuasicoherentAlgebra X) :
    (veroneseFunctor X d).obj A =
      ⟨A.obj.veronese d, (isGradedQuasicoherentAlgebra_iff _).mpr fun n ↦
        A.obj.isQuasicoherent_veronese d n⟩ := rfl

/-- Underlying graded algebra of `(veroneseFunctor X d).obj A`. -/
theorem veroneseFunctor_obj_obj {X : Scheme.{u}} (d : ℕ) (A : GradedQuasicoherentAlgebra X) :
    ((veroneseFunctor X d).obj A).obj = A.obj.veronese d := rfl

/-- Morphism action of `GradedQuasicoherentAlgebra.veroneseFunctor`. -/
@[simp]
theorem veroneseFunctor_map {X : Scheme.{u}} (d : ℕ) {B A : GradedQuasicoherentAlgebra X}
    (φ : B ⟶ A) : (veroneseFunctor X d).map φ = ⟨CommMon.veroneseMap φ.hom d⟩ := rfl

/-- Underlying graded algebra morphism of `(veroneseFunctor X d).map φ`. -/
theorem veroneseFunctor_map_hom {X : Scheme.{u}} (d : ℕ) {B A : GradedQuasicoherentAlgebra X}
    (φ : B ⟶ A) : ((veroneseFunctor X d).map φ).hom = CommMon.veroneseMap φ.hom d := rfl

/-- Canonical natural isomorphism `veroneseFunctor X 1 ≅ 𝟭 _` on `GradedQuasicoherentAlgebra X`. -/
noncomputable def veroneseOneNatIso (X : Scheme.{u}) :
    veroneseFunctor X 1 ≅ 𝟭 (GradedQuasicoherentAlgebra X) :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (CommMon.veroneseOneIso A.obj))
    (fun φ ↦ ObjectProperty.hom_ext _ ((CommMon.veroneseOneNatIso (X := X)).hom.naturality φ.hom))

/-- Canonical natural isomorphism `veroneseFunctor X d ⋙ veroneseFunctor X e ≅
veroneseFunctor X (d * e)` on `GradedQuasicoherentAlgebra X`. -/
noncomputable def veroneseMulNatIso (X : Scheme.{u}) (d e : ℕ) :
    veroneseFunctor X d ⋙ veroneseFunctor X e ≅ veroneseFunctor X (d * e) :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (CommMon.veroneseMulIso A.obj d e))
    (fun φ ↦ ObjectProperty.hom_ext _
      ((CommMon.veroneseMulNatIso (X := X) d e).hom.naturality φ.hom))

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
