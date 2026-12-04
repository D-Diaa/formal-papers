module

public import PaperLib.CategoryTheory.Monoidal.FreeSymmetricLift
public import PaperLib.CategoryTheory.Operad.Basic

/-!
# Colored Symmetric Operads, Endomorphism Operads, and Colored Set Algebras

This module develops multi-colored symmetric operads (`CategoryTheory.ColoredOperad`), their
categories of color-fixing morphisms, pullback functors along color maps, the Grothendieck-type
total category of colored operads (`CategoryTheory.SigmaColoredOperad`), and set-valued colored
operad algebras together with multi-colored endomorphism operads
(`CategoryTheory.ColoredOperad.endOperad` and `CategoryTheory.ColoredOperad.SetAlgebra`).

## Main declarations

* `CategoryTheory.FreeSymMonCat.ofFn`, `CategoryTheory.FreeSymMonCat.profileTensor`,
  `CategoryTheory.FreeSymMonCat.profilePerm`, `CategoryTheory.FreeSymMonCat.profileTensorHom`,
  `CategoryTheory.FreeSymMonCat.flattenColors`, `CategoryTheory.FreeSymMonCat.flattenProfiles`:
  tuple-indexed input profiles, iterated tensor flattening, block permutations, and nested profile
  flattening in `FreeSymMonCat C`.
* `CategoryTheory.ColoredOperad`, `CategoryTheory.ColoredOperad.Hom`,
  `CategoryTheory.ColoredOperad.comap`, `CategoryTheory.ColoredOperad.comapFunctor`,
  `CategoryTheory.SigmaColoredOperad`: colored symmetric operads, their category `Opd_C`,
  base-change functors `f^*`, and the total category `Opd`.
* `CategoryTheory.ColoredOperad.ProfileProd`, `CategoryTheory.ColoredOperad.endOperad`,
  `CategoryTheory.ColoredOperad.SetAlgebra`, `CategoryTheory.ColoredOperad.SetAlgebra.equivEndHom`:
  profile-indexed products, multi-colored endomorphism operads, set algebras over a colored operad,
  their category of homomorphisms, and the canonical equivalence between algebra structures on `X`
  and operad morphisms `O ⟶ endOperad X`.

## References

* D. Yau, *Colored Operads*, Graduate Studies in Mathematics 170, AMS, 2016.
* T. Leinster, *Higher Operads, Higher Categories*, London Math. Soc. Lecture Note Series 298,
  Cambridge Univ. Press, 2004.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory

universe v w u u₁ u₂ u₃

/-! ### 1. Profile Flattening and Block Permutations in `FreeSymMonCat` -/

namespace FreeSymMonCat

section Profiles

variable {C : Type u}

/-- Tuple-presented object `(v 0, …, v (n - 1))` in `FreeSymMonCat α`. -/
abbrev ofFn {α : Type*} {n : ℕ} (v : Fin n → α) : FreeSymMonCat α := mk (List.ofFn v)
@[simp] theorem ofFn_toList {α : Type*} {n : ℕ} (v : Fin n → α) :
    (ofFn v).toList = List.ofFn v := rfl
theorem ofFn_zero {α : Type*} (v : Fin 0 → α) : ofFn v = 𝟙_ (FreeSymMonCat α) := by
  ext1; simp [tensorUnit_toList]
theorem ofFn_succ {α : Type*} {n : ℕ} (v : Fin (n + 1) → α) :
    ofFn v = of (v 0) ⊗ ofFn (v ∘ Fin.succ) := by
  ext1; simp [ofFn, List.ofFn_succ, of_toList, tensorObj_toList]; rfl
theorem ofFn_one {α : Type*} (v : Fin 1 → α) : ofFn v = of (v 0) := by
  rw [ofFn_succ, ofFn_zero]; exact MonoidalCategory.Strict.tensorObj_tensorUnit (of (v 0))
theorem ofFn_getElem (xs : FreeSymMonCat C) :
    ofFn (fun i : Fin xs.toList.length ↦ xs.toList[i]) = xs := by ext1; simp
theorem ofFn_getElem_eq {α : Type*} {n : ℕ} (v : Fin n → α) (k : Fin (ofFn v).toList.length) :
    (ofFn v).toList[k] = v (Fin.cast List.length_ofFn k) := by
  rw [Fin.getElem_fin]; exact List.getElem_ofFn _
theorem map_get_symm {xs' xs : FreeSymMonCat C} (σ : xs' ⟶ xs) (i : Fin xs.toList.length) :
    xs'.toList[σ.toEquiv.symm i] = xs.toList[i] := by
  simpa only [Fin.getElem_fin, Equiv.apply_symm_apply] using (σ.map_get (σ.toEquiv.symm i)).symm
theorem eqToHom_toEquiv_val {xs₁ xs₂ : FreeSymMonCat C} (h : xs₁ = xs₂)
    (i : Fin xs₁.toList.length) :
    ((eqToHom h).toEquiv i : ℕ) = (i : ℕ) := by
  cases h; rfl
@[simp] theorem toEquiv_symm_eqToHom {xs₁ xs₂ : FreeSymMonCat C} (h : xs₁ = xs₂)
    (i : Fin xs₂.toList.length) :
    (eqToHom h).toEquiv.symm i = Fin.cast (congrArg (fun z ↦ z.toList.length) h.symm) i := by
  cases h; rfl

/-- Morphism `ofFn (v ∘ e) ⟶ ofFn v` in `FreeSymMonCat α` induced by `e : Fin n' ≃ Fin n`. -/
def ofFnPermHom {α : Type*} {n' n : ℕ} (v : Fin n → α) (e : Fin n' ≃ Fin n) :
    ofFn (v ∘ e) ⟶ ofFn v where
  toEquiv := (finCongr List.length_ofFn).trans (e.trans (finCongr List.length_ofFn.symm))
  map_get i := by
    simp only [Fin.getElem_fin, ofFn_toList, List.getElem_ofFn, Equiv.trans_apply, finCongr_apply,
      Fin.val_cast, Function.comp_apply]
    exact congrArg (v ∘ e) (Fin.ext rfl)
@[simp] theorem ofFnPermHom_refl {α : Type*} {n : ℕ} (v : Fin n → α) :
    ofFnPermHom v (Equiv.refl (Fin n)) = 𝟙 (ofFn v) := by
  apply hom_ext; intro i; apply Fin.ext; rfl
theorem ofFnPermHom_trans {α : Type*} {n₁ n₂ n₃ : ℕ} (v : Fin n₃ → α)
    (e₁ : Fin n₁ ≃ Fin n₂) (e₂ : Fin n₂ ≃ Fin n₃) :
    ofFnPermHom v (e₁.trans e₂) = ofFnPermHom (v ∘ e₂) e₁ ≫ ofFnPermHom v e₂ := by
  apply hom_ext; intro i; apply Fin.ext; rfl

/-- Iterated tensor product `ys 0 ⊗ ⋯ ⊗ ys (n - 1)` of a finite tuple of profiles in
`FreeSymMonCat C`. -/
def profileTensor : ∀ {n : ℕ}, (Fin n → FreeSymMonCat C) → FreeSymMonCat C
  | 0, _ => 𝟙_ (FreeSymMonCat C)
  | _ + 1, ys => ys 0 ⊗ profileTensor (ys ∘ Fin.succ)
@[simp] theorem profileTensor_zero (ys : Fin 0 → FreeSymMonCat C) :
    profileTensor ys = 𝟙_ (FreeSymMonCat C) := rfl
@[simp] theorem profileTensor_succ {n : ℕ} (ys : Fin (n + 1) → FreeSymMonCat C) :
    profileTensor ys = ys 0 ⊗ profileTensor (ys ∘ Fin.succ) := rfl
theorem profileTensor_toList : ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat C),
    (profileTensor ys).toList = (List.ofFn ys).flatMap FreeSymMonCat.toList
  | 0, _ => rfl
  | _ + 1, ys => by
    rw [profileTensor_succ, tensorObj_toList, List.ofFn_succ, List.flatMap_cons]
    exact congrArg ((ys 0).toList ++ ·) (profileTensor_toList (ys ∘ Fin.succ))
theorem profileTensor_one (ys : Fin 1 → FreeSymMonCat C) : profileTensor ys = ys 0 :=
  MonoidalCategory.Strict.tensorObj_tensorUnit (ys 0)
theorem profileTensor_of_eq_ofFn : ∀ {n : ℕ} (c : Fin n → C),
    profileTensor (fun i ↦ of (c i)) = ofFn c
  | 0, c => (ofFn_zero c).symm
  | _ + 1, c => by
    rw [profileTensor_succ, ofFn_succ]
    exact congrArg (of (c 0) ⊗ ·) (profileTensor_of_eq_ofFn (c ∘ Fin.succ))

/-- Equivalence splitting a sigma over `Fin (n + 1)` into index `0` and `Fin.succ`. -/
def sigmaFinSuccEquiv {n : ℕ} (P : Fin (n + 1) → Type*) :
    (Σ i : Fin (n + 1), P i) ≃ P 0 ⊕ (Σ i : Fin n, P i.succ) where
  toFun p := Fin.cases (motive := fun i ↦ P i → P 0 ⊕ (Σ j : Fin n, P j.succ))
    Sum.inl (fun j x ↦ Sum.inr ⟨j, x⟩) p.1 p.2
  invFun := Sum.elim (fun x ↦ ⟨0, x⟩) (fun q ↦ ⟨q.1.succ, q.2⟩)
  left_inv := fun ⟨i, x⟩ ↦ Fin.cases
    (motive := fun i ↦ ∀ x : P i,
      Sum.elim (fun y : P 0 ↦ (⟨0, y⟩ : Σ k, P k))
        (fun q : Σ j : Fin n, P j.succ ↦ (⟨q.1.succ, q.2⟩ : Σ k, P k))
        (Fin.cases (motive := fun k ↦ P k → P 0 ⊕ (Σ j : Fin n, P j.succ))
          Sum.inl (fun j z ↦ Sum.inr ⟨j, z⟩) i x) = ⟨i, x⟩)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) i x
  right_inv := fun s ↦ by rcases s with x | ⟨j, x⟩ <;> rfl

/-- Canonical order-preserving bijection between `(Σ i : Fin n, Fin (ys i).toList.length)` and
`Fin (profileTensor ys).toList.length`. -/
def profileSigmaEquiv : ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat C),
    (Σ i : Fin n, Fin (ys i).toList.length) ≃ Fin (profileTensor ys).toList.length
  | 0, _ =>
    { toFun := fun p ↦ p.1.elim0
      invFun := fun k ↦ (Fin.cast tensorUnit_length k).elim0
      left_inv := fun p ↦ p.1.elim0
      right_inv := fun k ↦ (Fin.cast tensorUnit_length k).elim0 }
  | _ + 1, ys =>
    (sigmaFinSuccEquiv (fun i ↦ Fin (ys i).toList.length)).trans <|
      ((Equiv.refl _).sumCongr (profileSigmaEquiv (ys ∘ Fin.succ))).trans <|
        finSumFinEquiv.trans
          (finCongr (tensorObj_length (ys 0) (profileTensor (ys ∘ Fin.succ))).symm)

theorem profileSigmaEquiv_zero_left {n : ℕ} (ys : Fin (n + 1) → FreeSymMonCat C)
    (j : Fin (ys 0).toList.length) : profileSigmaEquiv ys ⟨0, j⟩ =
      Fin.cast (tensorObj_length (ys 0) (profileTensor (ys ∘ Fin.succ))).symm
        (Fin.castAdd (profileTensor (ys ∘ Fin.succ)).toList.length j) := rfl
theorem profileSigmaEquiv_succ_left {n : ℕ} (ys : Fin (n + 1) → FreeSymMonCat C)
    (i : Fin n) (j : Fin (ys i.succ).toList.length) : profileSigmaEquiv ys ⟨i.succ, j⟩ =
      Fin.cast (tensorObj_length (ys 0) (profileTensor (ys ∘ Fin.succ))).symm
        (Fin.natAdd (ys 0).toList.length (profileSigmaEquiv (ys ∘ Fin.succ) ⟨i, j⟩)) := rfl
private lemma getElem_fin_congr {α : Type*} (l : List α) {i₁ i₂ : Fin l.length} (h : i₁ = i₂) :
    l[i₁] = l[i₂] := by subst h; rfl
private lemma getElem_nat_congr {α : Type*} (l : List α) {i₁ i₂ : ℕ} (h : i₁ = i₂)
    {h₁ : i₁ < l.length} {h₂ : i₂ < l.length} : l[i₁]'h₁ = l[i₂]'h₂ := by subst h; rfl

theorem profileSigmaEquiv_getElem : ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat C)
    (p : Σ i : Fin n, Fin (ys i).toList.length),
    (profileTensor ys).toList[profileSigmaEquiv ys p] = (ys p.1).toList[p.2]
  | 0, _, ⟨i, _⟩ => i.elim0
  | _ + 1, ys, ⟨i, j⟩ =>
    Fin.cases
      (motive := fun i ↦ ∀ j : Fin (ys i).toList.length,
        (profileTensor ys).toList[profileSigmaEquiv ys ⟨i, j⟩] = (ys i).toList[j])
      (fun j ↦ by
        refine (getElem_fin_congr _ (profileSigmaEquiv_zero_left ys j)).trans ?_
        simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_castAdd, profileTensor_succ,
          tensorObj_toList]
        exact List.getElem_append_left j.isLt)
      (fun i' j ↦ by
        refine (getElem_fin_congr _ (profileSigmaEquiv_succ_left ys i' j)).trans ?_
        simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_natAdd, profileTensor_succ,
          tensorObj_toList]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        exact (getElem_nat_congr _ (Nat.add_sub_cancel_left _ _)).trans
          (profileSigmaEquiv_getElem (ys ∘ Fin.succ) ⟨i', j⟩))
      i j

/-- Flattened position index in `profileTensor ys` corresponding to block `i` and inner slot `j`. -/
abbrev profileFlattenIdx {n : ℕ} (ys : Fin n → FreeSymMonCat C) (i : Fin n)
    (j : Fin (ys i).toList.length) : Fin (profileTensor ys).toList.length :=
  profileSigmaEquiv ys ⟨i, j⟩
theorem profileFlattenIdx_def {n : ℕ} (ys : Fin n → FreeSymMonCat C) (i : Fin n)
    (j : Fin (ys i).toList.length) : profileFlattenIdx ys i j = profileSigmaEquiv ys ⟨i, j⟩ := rfl

theorem profileFlattenGetElem {n : ℕ} (ys : Fin n → FreeSymMonCat C) (i : Fin n)
    (j : Fin (ys i).toList.length) :
    (profileTensor ys).toList[profileFlattenIdx ys i j] = (ys i).toList[j] :=
  profileSigmaEquiv_getElem ys ⟨i, j⟩

/-- Block-permutation morphism `profileTensor (ys ∘ e) ⟶ profileTensor ys` in `FreeSymMonCat C`
induced by a bijection `e : Fin n' ≃ Fin n`. -/
def profilePerm {n' n : ℕ} (ys : Fin n → FreeSymMonCat C) (e : Fin n' ≃ Fin n) :
    profileTensor (ys ∘ e) ⟶ profileTensor ys where
  toEquiv := (profileSigmaEquiv (ys ∘ e)).symm.trans
    ((Equiv.sigmaCongrLeft e).trans (profileSigmaEquiv ys))
  map_get k := by
    obtain ⟨⟨i', j⟩, rfl⟩ := (profileSigmaEquiv (ys ∘ e)).surjective k
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrLeft_apply]
    exact (profileSigmaEquiv_getElem ys ⟨e i', j⟩).trans
      (profileSigmaEquiv_getElem (ys ∘ e) ⟨i', j⟩).symm

@[simp] theorem profilePerm_toEquiv_flatten {n' n : ℕ} (ys : Fin n → FreeSymMonCat C)
    (e : Fin n' ≃ Fin n) (i' : Fin n') (j : Fin (ys (e i')).toList.length) :
    (profilePerm ys e).toEquiv (profileFlattenIdx (ys ∘ e) i' j) =
      profileFlattenIdx ys (e i') j := by
  simp [profilePerm, profileFlattenIdx]
@[simp] theorem profilePerm_symm_toEquiv_flatten {n' n : ℕ} (ys : Fin n → FreeSymMonCat C)
    (e : Fin n' ≃ Fin n) (i : Fin n) (j : Fin (ys i).toList.length) :
    (profilePerm ys e).toEquiv.symm (profileFlattenIdx ys i j) =
      profileFlattenIdx (ys ∘ e) (e.symm i)
        (Fin.cast (by simp [Function.comp]) j) := by
  apply (profilePerm ys e).toEquiv.injective
  rw [Equiv.apply_symm_apply, profilePerm_toEquiv_flatten]
  congr 1
  · exact (e.apply_symm_apply i).symm
  · exact (Fin.heq_ext_iff (by simp)).mpr rfl
@[simp] theorem profilePerm_refl {n : ℕ} (ys : Fin n → FreeSymMonCat C) :
    profilePerm ys (Equiv.refl (Fin n)) = 𝟙 (profileTensor ys) := by
  apply hom_ext; intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (profileSigmaEquiv ys).surjective k
  exact profilePerm_toEquiv_flatten ys (Equiv.refl (Fin n)) i j
theorem profilePerm_trans {n₁ n₂ n₃ : ℕ} (ys : Fin n₃ → FreeSymMonCat C)
    (e₁ : Fin n₁ ≃ Fin n₂) (e₂ : Fin n₂ ≃ Fin n₃) :
    profilePerm ys (e₁.trans e₂) = profilePerm (ys ∘ e₂) e₁ ≫ profilePerm ys e₂ := by
  apply hom_ext; intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (profileSigmaEquiv (ys ∘ (e₁.trans e₂))).surjective k
  exact (profilePerm_toEquiv_flatten ys (e₁.trans e₂) i j).trans
    ((profilePerm_toEquiv_flatten ys e₂ (e₁ i) j).symm.trans
      (congrArg (profilePerm ys e₂).toEquiv
        (profilePerm_toEquiv_flatten (ys ∘ e₂) e₁ i j).symm))
theorem profileSigmaEquiv_of_val : ∀ {n : ℕ} (c : Fin n → C) (i : Fin n)
    (j : Fin (of (c i)).toList.length),
    (profileSigmaEquiv (fun k ↦ of (c k)) ⟨i, j⟩ : ℕ) = (i : ℕ)
  | 0, _, i, _ => i.elim0
  | _ + 1, c, i, j =>
    Fin.cases
      (motive := fun i ↦ ∀ j : Fin (of (c i)).toList.length,
        (profileSigmaEquiv (fun k ↦ of (c k)) ⟨i, j⟩ : ℕ) = (i : ℕ))
      (fun j ↦ by
        rw [profileSigmaEquiv_zero_left, Fin.val_cast, Fin.val_castAdd]
        exact Nat.lt_one_iff.mp j.2)
      (fun i' j ↦ by
        rw [profileSigmaEquiv_succ_left, Fin.val_cast, Fin.val_natAdd]
        change 1 + (profileSigmaEquiv (fun k ↦ of ((c ∘ Fin.succ) k)) ⟨i', j⟩ : ℕ) = (i'.succ : ℕ)
        rw [profileSigmaEquiv_of_val (c ∘ Fin.succ) i' j]
        exact Nat.add_comm 1 (i' : ℕ))
      i j

theorem ofFnPermHom_eq_profilePerm {n' n : ℕ} (c : Fin n → C) (e : Fin n' ≃ Fin n) :
    ofFnPermHom c e =
      eqToHom (profileTensor_of_eq_ofFn (c ∘ e)).symm ≫
        profilePerm (fun i ↦ of (c i)) e ≫
        eqToHom (profileTensor_of_eq_ofFn c) := by
  apply hom_ext; intro k
  let hL := profileTensor_of_eq_ofFn (c ∘ e)
  obtain ⟨⟨i', j⟩, hk⟩ := (profileSigmaEquiv (fun k' ↦ of ((c ∘ e) k'))).surjective
    (Fin.cast (congrArg (fun z ↦ z.toList.length) hL.symm) k)
  have hk_val : (k : ℕ) = (i' : ℕ) := by
    have h := congrArg Fin.val hk
    rw [profileSigmaEquiv_of_val (c ∘ e) i' j, Fin.val_cast] at h
    exact h.symm
  apply Fin.ext
  change ((ofFnPermHom c e).toEquiv k : ℕ) =
    ((eqToHom (profileTensor_of_eq_ofFn c)).toEquiv
      ((profilePerm (fun i ↦ of (c i)) e).toEquiv
        ((eqToHom hL.symm).toEquiv k)) : ℕ)
  rw [eqToHom_toEquiv_val]
  have h1 : (eqToHom hL.symm).toEquiv k =
      profileFlattenIdx ((fun i ↦ of (c i)) ∘ e) i' j := by
    apply Fin.ext
    rw [eqToHom_toEquiv_val]
    exact (congrArg Fin.val hk).symm
  rw [h1, profilePerm_toEquiv_flatten]
  dsimp only [profileFlattenIdx]
  rw [profileSigmaEquiv_of_val]
  dsimp [ofFnPermHom]
  exact congrArg (fun x : Fin n' ↦ (e x : ℕ)) (Fin.ext hk_val)

/-- Componentwise tensor product of profile morphisms `∀ i, ys' i ⟶ ys i`. -/
def profileTensorHom : ∀ {n : ℕ} {ys' ys : Fin n → FreeSymMonCat C},
    (∀ i : Fin n, ys' i ⟶ ys i) → (profileTensor ys' ⟶ profileTensor ys)
  | 0, _, _, _ => 𝟙 (𝟙_ (FreeSymMonCat C))
  | _ + 1, ys', ys, τ =>
    τ 0 ⊗ₘ profileTensorHom (ys' := ys' ∘ Fin.succ) (ys := ys ∘ Fin.succ) (fun i ↦ τ i.succ)

@[simp]
theorem profileTensorHom_id : ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat C),
    profileTensorHom (fun i ↦ 𝟙 (ys i)) = 𝟙 (profileTensor ys)
  | 0, _ => rfl
  | _ + 1, ys => by
    change 𝟙 (ys 0) ⊗ₘ profileTensorHom (fun i ↦ 𝟙 ((ys ∘ Fin.succ) i)) =
      𝟙 (ys 0 ⊗ profileTensor (ys ∘ Fin.succ))
    rw [profileTensorHom_id (ys ∘ Fin.succ), MonoidalCategory.id_tensorHom_id]

theorem profileTensorHom_comp : ∀ {n : ℕ} {ys₁ ys₂ ys₃ : Fin n → FreeSymMonCat C}
    (τ₁ : ∀ i, ys₁ i ⟶ ys₂ i) (τ₂ : ∀ i, ys₂ i ⟶ ys₃ i),
    profileTensorHom (fun i ↦ τ₁ i ≫ τ₂ i) = profileTensorHom τ₁ ≫ profileTensorHom τ₂
  | 0, _, _, _, _, _ => (Category.id_comp _).symm
  | _ + 1, ys₁, ys₂, ys₃, τ₁, τ₂ => by
    change (τ₁ 0 ≫ τ₂ 0) ⊗ₘ profileTensorHom
        (ys' := ys₁ ∘ Fin.succ) (ys := ys₃ ∘ Fin.succ) (fun i ↦ τ₁ i.succ ≫ τ₂ i.succ) =
      (τ₁ 0 ⊗ₘ profileTensorHom (ys' := ys₁ ∘ Fin.succ) (ys := ys₂ ∘ Fin.succ)
        (fun i ↦ τ₁ i.succ)) ≫
      (τ₂ 0 ⊗ₘ profileTensorHom (ys' := ys₂ ∘ Fin.succ) (ys := ys₃ ∘ Fin.succ)
        (fun i ↦ τ₂ i.succ))
    rw [profileTensorHom_comp (ys₁ := ys₁ ∘ Fin.succ) (ys₂ := ys₂ ∘ Fin.succ)
      (ys₃ := ys₃ ∘ Fin.succ) (fun i ↦ τ₁ i.succ) (fun i ↦ τ₂ i.succ),
      MonoidalCategory.tensorHom_comp_tensorHom]

theorem profileTensorHom_toEquiv_flatten : ∀ {n : ℕ} {ys' ys : Fin n → FreeSymMonCat C}
    (τ : ∀ i, ys' i ⟶ ys i) (i : Fin n) (j : Fin (ys' i).toList.length),
    (profileTensorHom τ).toEquiv (profileFlattenIdx ys' i j) =
      profileFlattenIdx ys i ((τ i).toEquiv j)
  | 0, _, _, _, i, _ => i.elim0
  | _ + 1, ys', ys, τ, i, j =>
    Fin.cases
      (motive := fun i ↦ ∀ j : Fin (ys' i).toList.length,
        (profileTensorHom τ).toEquiv (profileFlattenIdx ys' i j) =
          profileFlattenIdx ys i ((τ i).toEquiv j))
      (fun j ↦ by
        exact toEquiv_tensorHom_castAdd (τ 0)
          (profileTensorHom (ys' := ys' ∘ Fin.succ) (ys := ys ∘ Fin.succ) (fun k ↦ τ k.succ)) j)
      (fun i' j ↦ by
        exact (toEquiv_tensorHom_natAdd (τ 0)
          (profileTensorHom (ys' := ys' ∘ Fin.succ) (ys := ys ∘ Fin.succ) (fun k ↦ τ k.succ))
          (profileSigmaEquiv (ys' ∘ Fin.succ) ⟨i', j⟩)).trans
          (congrArg (fun u ↦ Fin.cast _ (Fin.natAdd (ys 0).toList.length u))
            (profileTensorHom_toEquiv_flatten (ys' := ys' ∘ Fin.succ) (ys := ys ∘ Fin.succ)
              (fun k ↦ τ k.succ) i' j)))
      i j

/-- Ordered sum `m 0 + ⋯ + m (n - 1)` of a tuple of arities. -/
@[reducible]
def finSum : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, m => m 0 + finSum (m ∘ Fin.succ)

/-- Inverse block-and-slot decomposition of a flat index in `Fin (finSum m)`. -/
def splitIdx : ∀ {n : ℕ} (m : Fin n → ℕ), Fin (finSum m) → Σ i : Fin n, Fin (m i)
  | 0, _, p => p.elim0
  | _ + 1, m, p =>
    Fin.addCases
      (motive := fun _ : Fin (m 0 + finSum (m ∘ Fin.succ)) ↦ Σ i : Fin (_ + 1), Fin (m i))
      (fun j ↦ ⟨0, j⟩)
      (fun q ↦ let s := splitIdx (m ∘ Fin.succ) q; ⟨s.1.succ, s.2⟩) p

/-- Join a block index `i : Fin n` and slot `j : Fin (m i)` into `Fin (finSum m)`. -/
def joinIdx : ∀ {n : ℕ} (m : Fin n → ℕ) (i : Fin n), Fin (m i) → Fin (finSum m)
  | 0, _, i, _ => i.elim0
  | _ + 1, m, i, j =>
    Fin.cases (motive := fun i ↦ Fin (m i) → Fin (m 0 + finSum (m ∘ Fin.succ)))
      (fun j₀ ↦ Fin.castAdd (finSum (m ∘ Fin.succ)) j₀)
      (fun i' j' ↦ Fin.natAdd (m 0) (joinIdx (m ∘ Fin.succ) i' j')) i j

@[simp] theorem splitIdx_joinIdx : ∀ {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i)),
    splitIdx m (joinIdx m i j) = ⟨i, j⟩
  | 0, _, i, _ => i.elim0
  | _ + 1, m, i, j =>
    Fin.cases (motive := fun i ↦ ∀ j : Fin (m i), splitIdx m (joinIdx m i j) = ⟨i, j⟩)
      (fun _ ↦ by dsimp only [splitIdx, joinIdx, Fin.cases_zero]; rw [Fin.addCases_left])
      (fun i' j' ↦ by
        dsimp only [splitIdx, joinIdx, Fin.cases_succ]
        rw [Fin.addCases_right, splitIdx_joinIdx (m ∘ Fin.succ) i' j'])
      i j
@[simp] theorem joinIdx_splitIdx : ∀ {n : ℕ} (m : Fin n → ℕ) (p : Fin (finSum m)),
    joinIdx m (splitIdx m p).1 (splitIdx m p).2 = p
  | 0, _, p => p.elim0
  | _ + 1, m, p => by
    induction p using Fin.addCases with
    | left j₀ =>
      dsimp only [splitIdx]
      rw [Fin.addCases_left]
      rfl
    | right q =>
      dsimp only [splitIdx]
      rw [Fin.addCases_right]
      dsimp only [joinIdx, Fin.cases_succ]
      rw [joinIdx_splitIdx (m ∘ Fin.succ) q]

/-- Flattened color tuple `Fin (finSum m) → C` associated to nested color tuples
`b : ∀ i : Fin n, Fin (m i) → C`. -/
abbrev flattenColors {α : Type*} {n : ℕ} {m : Fin n → ℕ} (b : ∀ i : Fin n, Fin (m i) → α) :
    Fin (finSum m) → α :=
  fun p ↦ b (splitIdx m p).1 (splitIdx m p).2
@[simp] theorem splitIdx_castAdd {n : ℕ} (m : Fin (n + 1) → ℕ) (i : Fin (m 0)) :
    splitIdx m (Fin.castAdd (finSum (m ∘ Fin.succ)) i) = ⟨0, i⟩ := by
  dsimp [splitIdx]; exact Fin.addCases_left i
@[simp] theorem splitIdx_natAdd {n : ℕ} (m : Fin (n + 1) → ℕ) (q : Fin (finSum (m ∘ Fin.succ))) :
    splitIdx m (Fin.natAdd (m 0) q) =
      ⟨(splitIdx (m ∘ Fin.succ) q).1.succ, (splitIdx (m ∘ Fin.succ) q).2⟩ := by
  dsimp [splitIdx]; exact Fin.addCases_right q
theorem flattenColors_castAdd {α : Type*} {n : ℕ} {m : Fin (n + 1) → ℕ}
    (b : ∀ i, Fin (m i) → α) (i : Fin (m 0)) :
    flattenColors b (Fin.castAdd (finSum (m ∘ Fin.succ)) i) = b 0 i := by
  dsimp [flattenColors]; rw [splitIdx_castAdd]
theorem flattenColors_natAdd {α : Type*} {n : ℕ} {m : Fin (n + 1) → ℕ}
    (b : ∀ i, Fin (m i) → α) (q : Fin (finSum (m ∘ Fin.succ))) :
    flattenColors b (Fin.natAdd (m 0) q) = flattenColors (fun i' ↦ b i'.succ) q := by
  dsimp [flattenColors]; rw [splitIdx_natAdd]; rfl

/-- Flattened profile tuple `Fin (finSum m) → FreeSymMonCat C` associated to nested profile tuples
`zs : ∀ i : Fin n, Fin (m i) → FreeSymMonCat C`. -/
abbrev flattenProfiles {n : ℕ} {m : Fin n → ℕ} (zs : ∀ i : Fin n, Fin (m i) → FreeSymMonCat C) :
    Fin (finSum m) → FreeSymMonCat C :=
  fun p ↦ zs (splitIdx m p).1 (splitIdx m p).2

theorem list_ofFn_add {α : Type*} {a b : ℕ} (f : Fin (a + b) → α) :
    List.ofFn f = List.ofFn (fun i : Fin a ↦ f (Fin.castAdd b i)) ++
      List.ofFn (fun j : Fin b ↦ f (Fin.natAdd a j)) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp only [List.getElem_ofFn]
    rcases lt_or_ge k a with hlt | hge
    · rw [List.getElem_append_left (by simpa using hlt)]; simp
    · rw [List.getElem_append_right (by simpa using hge)]
      simp [Nat.add_sub_cancel' hge]

theorem ofFn_flattenColors {α : Type*} : ∀ {n : ℕ} {m : Fin n → ℕ}
    (b : ∀ i : Fin n, Fin (m i) → α),
    ofFn (flattenColors b) = profileTensor (fun i ↦ ofFn (b i))
  | 0, _, _ => ofFn_zero _
  | _ + 1, m, b => by
    ext1
    simp only [profileTensor_succ, tensorObj_toList]
    rw [list_ofFn_add (a := m 0) (b := finSum (m ∘ Fin.succ)) (flattenColors b)]
    congr 1
    · refine congrArg List.ofFn (funext fun j ↦ ?_)
      dsimp [flattenColors, splitIdx]
      rw [Fin.addCases_left]
    · have ih := congrArg FreeSymMonCat.toList
        (ofFn_flattenColors (m := m ∘ Fin.succ) (fun i' ↦ b i'.succ))
      refine (congrArg List.ofFn (funext fun q ↦ ?_)).trans ih
      dsimp [flattenColors, splitIdx]
      rw [Fin.addCases_right]

theorem profileTensor_add_split {a b : ℕ} (f : Fin (a + b) → FreeSymMonCat C) :
    profileTensor f = profileTensor (fun i : Fin a ↦ f (Fin.castAdd b i)) ⊗
      profileTensor (fun j : Fin b ↦ f (Fin.natAdd a j)) := by
  ext1
  simp only [profileTensor_toList, tensorObj_toList, list_ofFn_add f, List.flatMap_append]

theorem profileTensor_flattenProfiles : ∀ {n : ℕ} {m : Fin n → ℕ}
    (zs : ∀ i : Fin n, Fin (m i) → FreeSymMonCat C),
    profileTensor (flattenProfiles zs) = profileTensor (fun i ↦ profileTensor (zs i))
  | 0, _, _ => rfl
  | _ + 1, m, zs => by
    rw [profileTensor_add_split (a := m 0) (b := finSum (m ∘ Fin.succ)) (flattenProfiles zs),
      profileTensor_succ]
    congr 1
    · refine congrArg profileTensor (funext fun j ↦ ?_)
      dsimp [flattenProfiles, splitIdx]; rw [Fin.addCases_left]
    · refine (congrArg profileTensor (funext fun q ↦ ?_)).trans
        (profileTensor_flattenProfiles (m := m ∘ Fin.succ) (fun i' ↦ zs i'.succ))
      dsimp [flattenProfiles, splitIdx]; rw [Fin.addCases_right]

theorem map_ofFn {D : Type u₂} (f : C → D) {n : ℕ} (c : Fin n → C) :
    (map f).obj (ofFn c) = ofFn (f ∘ c) := by
  ext1; simp [ofFn, List.map_ofFn]

theorem map_profileTensor {D : Type u₂} (f : C → D) : ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat C),
    (map f).obj (profileTensor ys) = profileTensor (fun i ↦ (map f).obj (ys i))
  | 0, _ => rfl
  | _ + 1, ys => by
    rw [profileTensor_succ, map_tensorObj, map_profileTensor f (ys ∘ Fin.succ)]; rfl

theorem map_profileFlattenIdx_val {D : Type u₂} (f : C → D) :
    ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat C) (i : Fin n) (j : Fin (ys i).toList.length),
      (profileFlattenIdx (fun k ↦ (map f).obj (ys k)) i
        (Fin.cast (by simp) j) : ℕ) = (profileFlattenIdx ys i j : ℕ)
  | 0, _, i, _ => i.elim0
  | _ + 1, ys, i, j =>
    Fin.cases
      (motive := fun i ↦ ∀ j : Fin (ys i).toList.length,
        (profileFlattenIdx (fun k ↦ (map f).obj (ys k)) i
          (Fin.cast (by simp) j) : ℕ) = (profileFlattenIdx ys i j : ℕ))
      (fun _ ↦ rfl)
      (fun i' j ↦ by
        dsimp only [profileFlattenIdx]
        rw [profileSigmaEquiv_succ_left, profileSigmaEquiv_succ_left]
        change ((map f).obj (ys 0)).toList.length +
            (profileFlattenIdx (fun k ↦ (map f).obj ((ys ∘ Fin.succ) k)) i'
              (Fin.cast (by simp) j) : ℕ) =
          (ys 0).toList.length + (profileFlattenIdx (ys ∘ Fin.succ) i' j : ℕ)
        rw [map_obj, List.length_map]
        exact congrArg ((ys 0).toList.length + ·)
          (map_profileFlattenIdx_val f (ys ∘ Fin.succ) i' j))
      i j

theorem map_ofFnPermHom {D : Type u₂} (f : C → D) {n' n : ℕ} (c : Fin n → C)
    (e : Fin n' ≃ Fin n) :
    (map f).map (ofFnPermHom c e) =
      eqToHom (map_ofFn f (c ∘ e)) ≫ ofFnPermHom (f ∘ c) e ≫ eqToHom (map_ofFn f c).symm := by
  apply hom_ext; intro k; apply Fin.ext
  change (((map f).map (ofFnPermHom c e)).toEquiv k : ℕ) =
    ((eqToHom (map_ofFn f c).symm).toEquiv
      ((ofFnPermHom (f ∘ c) e).toEquiv
        ((eqToHom (map_ofFn f (c ∘ e))).toEquiv k)) : ℕ)
  rw [eqToHom_toEquiv_val]
  have h1 : ((eqToHom (map_ofFn f (c ∘ e))).toEquiv k : ℕ) = (k : ℕ) :=
    eqToHom_toEquiv_val _ k
  have hlhs : (((map f).map (ofFnPermHom c e)).toEquiv k : ℕ) =
      (e ⟨k.1, by simpa [map] using k.2⟩ : ℕ) := rfl
  have hrhs : ∀ u : Fin (ofFn ((f ∘ c) ∘ e)).toList.length,
      ((ofFnPermHom (f ∘ c) e).toEquiv u : ℕ) = (e ⟨u.1, by simpa using u.2⟩ : ℕ) :=
    fun _ ↦ rfl
  rw [hlhs, hrhs]
  exact congrArg (fun x : Fin n' ↦ (e x : ℕ)) (Fin.ext h1.symm)

theorem map_profilePerm {D : Type u₂} (f : C → D) {n' n : ℕ} (ys : Fin n → FreeSymMonCat C)
    (e : Fin n' ≃ Fin n) :
    (map f).map (profilePerm ys e) =
      eqToHom (map_profileTensor f (ys ∘ e)) ≫
        profilePerm (fun i ↦ (map f).obj (ys i)) e ≫
        eqToHom (map_profileTensor f ys).symm := by
  apply hom_ext; intro k; apply Fin.ext
  let gMap : Fin n → FreeSymMonCat D := fun i ↦ (map f).obj (ys i)
  let hL : (map f).obj (profileTensor (ys ∘ e)) = profileTensor (gMap ∘ e) :=
    map_profileTensor f (ys ∘ e)
  obtain ⟨⟨i', j'⟩, hk⟩ := (profileSigmaEquiv (gMap ∘ e)).surjective
    (Fin.cast (congrArg (fun z ↦ z.toList.length) hL) k)
  let j : Fin ((ys ∘ e) i').toList.length := Fin.cast (by simp [gMap]) j'
  have hj' : j' = Fin.cast (by simp [gMap]) j := rfl
  have hk_val : (k : ℕ) = (profileFlattenIdx (ys ∘ e) i' j : ℕ) := by
    have h := congrArg Fin.val hk
    dsimp only [Fin.val_cast] at h
    rw [← h, hj', ← map_profileFlattenIdx_val f (ys ∘ e) i' j]
    rfl
  have hk_eq : Fin.cast (by simp) k = profileFlattenIdx (ys ∘ e) i' j := Fin.ext hk_val
  change (((map f).map (profilePerm ys e)).toEquiv k : ℕ) =
    ((eqToHom (map_profileTensor f ys).symm).toEquiv
      ((profilePerm gMap e).toEquiv ((eqToHom hL).toEquiv k)) : ℕ)
  rw [eqToHom_toEquiv_val]
  have hk2 : (eqToHom hL).toEquiv k = profileFlattenIdx (gMap ∘ e) i' j' := by
    apply Fin.ext
    rw [eqToHom_toEquiv_val]
    exact (congrArg Fin.val hk).symm
  have hmap : (((map f).map (profilePerm ys e)).toEquiv k : ℕ) =
      ((profilePerm ys e).toEquiv (Fin.cast (by simp) k) : ℕ) := rfl
  rw [hmap, hk_eq, profilePerm_toEquiv_flatten, hk2, profilePerm_toEquiv_flatten gMap e, hj',
    map_profileFlattenIdx_val f ys (e i') j]

theorem map_profileTensorHom {D : Type u₂} (f : C → D) :
    ∀ {n : ℕ} {ys' ys : Fin n → FreeSymMonCat C} (τ : ∀ i, ys' i ⟶ ys i),
      (map f).map (profileTensorHom τ) =
        eqToHom (map_profileTensor f ys') ≫
          profileTensorHom (fun i ↦ (map f).map (τ i)) ≫
          eqToHom (map_profileTensor f ys).symm
  | 0, _, _, _ => by
    apply hom_ext; intro k; exact (Fin.cast (by simp [profileTensor, tensorUnit_toList]) k).elim0
  | _ + 1, ys', ys, τ => by
    change (map f).map (τ 0 ⊗ₘ profileTensorHom
        (ys' := ys' ∘ Fin.succ) (ys := ys ∘ Fin.succ) (fun i ↦ τ i.succ)) =
      eqToHom (map_profileTensor f ys') ≫
        ((map f).map (τ 0) ⊗ₘ profileTensorHom
          (ys' := (fun i ↦ (map f).obj (ys' i)) ∘ Fin.succ)
          (ys := (fun i ↦ (map f).obj (ys i)) ∘ Fin.succ)
          (fun i ↦ (map f).map (τ i.succ))) ≫
        eqToHom (map_profileTensor f ys).symm
    rw [Functor.StrictMonoidal.map_tensor_eq (map f),
      map_profileTensorHom f (ys' := ys' ∘ Fin.succ) (ys := ys ∘ Fin.succ) (fun i ↦ τ i.succ)]
    have hpull : ∀ {X₀ X₁ Y₀ Y₁ Y₀' Y₁' : FreeSymMonCat D} (g₀ : X₀ ⟶ X₁)
        (p₀ : Y₀ = Y₀') (g₁ : Y₀' ⟶ Y₁') (p₁ : Y₁' = Y₁),
        g₀ ⊗ₘ (eqToHom p₀ ≫ g₁ ≫ eqToHom p₁) =
          eqToHom (congrArg (X₀ ⊗ ·) p₀) ≫ (g₀ ⊗ₘ g₁) ≫ eqToHom (congrArg (X₁ ⊗ ·) p₁) := by
      intro _ _ _ _ _ _ g₀ p₀ g₁ p₁; subst p₀; subst p₁; simp
    rw [hpull ((map f).map (τ 0))]
    simp only [← Category.assoc, eqToHom_trans]
    simp only [Category.assoc, eqToHom_trans]
    rfl

end Profiles

end FreeSymMonCat

/-! ### 2. Colored Symmetric Operads, Morphisms, Pullbacks, and Total Category -/

/-- A `C`-colored symmetric operad in `Type v`, assigning operation types `Op xs d` to input
profiles `xs : FreeSymMonCat C` and output colors `d : C`, equipped with contravariant permutation
reindexing, color identities `idOp`, and simultaneous composition `compOp`. -/
structure ColoredOperad (C : Type u) : Type (max u (v + 1)) where
  /-- Operations from input profile `xs` to output color `d`. -/
  Op : FreeSymMonCat C → C → Type v
  /-- Contravariant reindexing along a profile morphism `σ : xs' ⟶ xs` in `FreeSymMonCat C`. -/
  reindex : ∀ {xs' xs : FreeSymMonCat C} {d : C}, (xs' ⟶ xs) → Op xs d → Op xs' d
  /-- Unary identity operation at color `c`. -/
  idOp : ∀ c : C, Op (FreeSymMonCat.of c) c
  /-- Simultaneous operadic composition of `θ : Op (ofFn c) d` with inner operations
  `φ i : Op (ys i) (c i)`. -/
  compOp : ∀ {n : ℕ} {c : Fin n → C} {d : C},
    Op (FreeSymMonCat.ofFn c) d →
    (ys : Fin n → FreeSymMonCat C) →
    (∀ i : Fin n, Op (ys i) (c i)) →
    Op (FreeSymMonCat.profileTensor ys) d
  /-- Reindexing along the identity profile morphism is the identity. -/
  reindex_id : ∀ {xs : FreeSymMonCat C} {d : C} (θ : Op xs d), reindex (𝟙 xs) θ = θ
  /-- Contravariant functoriality of reindexing under composition in `FreeSymMonCat C`. -/
  reindex_comp : ∀ {xs₁ xs₂ xs₃ : FreeSymMonCat C} {d : C}
    (σ₁ : xs₁ ⟶ xs₂) (σ₂ : xs₂ ⟶ xs₃) (θ : Op xs₃ d),
    reindex (σ₁ ≫ σ₂) θ = reindex σ₁ (reindex σ₂ θ)
  /-- Left unitality of simultaneous composition with `idOp`. -/
  compOp_id_left : ∀ {ys₀ : FreeSymMonCat C} {c : C} (φ : Op ys₀ c),
    reindex (eqToHom (FreeSymMonCat.profileTensor_one (fun _ : Fin 1 ↦ ys₀)).symm)
      (compOp (reindex (eqToHom (FreeSymMonCat.ofFn_one (fun _ : Fin 1 ↦ c))) (idOp c))
        (fun _ ↦ ys₀) (fun _ ↦ φ)) = φ
  /-- Right unitality of simultaneous composition with `idOp`. -/
  compOp_id_right : ∀ {n : ℕ} {c : Fin n → C} {d : C} (θ : Op (FreeSymMonCat.ofFn c) d),
    reindex (eqToHom (FreeSymMonCat.profileTensor_of_eq_ofFn c).symm)
      (compOp θ (fun i ↦ FreeSymMonCat.of (c i)) (fun i ↦ idOp (c i))) = θ
  /-- Associativity of nested simultaneous operadic composition. -/
  compOp_assoc : ∀ {n : ℕ} {c : Fin n → C} {d : C}
    {m : Fin n → ℕ} {b : ∀ i : Fin n, Fin (m i) → C}
    (θ : Op (FreeSymMonCat.ofFn c) d)
    (φ : ∀ i : Fin n, Op (FreeSymMonCat.ofFn (b i)) (c i))
    (zs : ∀ i : Fin n, Fin (m i) → FreeSymMonCat C)
    (ψ : ∀ (i : Fin n) (j : Fin (m i)), Op (zs i j) (b i j)),
    compOp (reindex (eqToHom (FreeSymMonCat.ofFn_flattenColors b))
        (compOp θ (fun i ↦ FreeSymMonCat.ofFn (b i)) φ))
      (FreeSymMonCat.flattenProfiles zs)
      (fun p ↦ ψ (FreeSymMonCat.splitIdx m p).1 (FreeSymMonCat.splitIdx m p).2) =
      reindex (eqToHom (FreeSymMonCat.profileTensor_flattenProfiles zs))
        (compOp θ (fun i ↦ FreeSymMonCat.profileTensor (zs i))
          (fun i ↦ compOp (φ i) (zs i) (ψ i)))
  /-- Inner equivariance of simultaneous composition along componentwise profile morphisms. -/
  compOp_reindex_inner : ∀ {n : ℕ} {c : Fin n → C} {d : C}
    (θ : Op (FreeSymMonCat.ofFn c) d)
    {ys' ys : Fin n → FreeSymMonCat C} (τ : ∀ i : Fin n, ys' i ⟶ ys i)
    (φ : ∀ i : Fin n, Op (ys i) (c i)),
    compOp θ ys' (fun i ↦ reindex (τ i) (φ i)) =
      reindex (FreeSymMonCat.profileTensorHom τ) (compOp θ ys φ)
  /-- Outer equivariance of simultaneous composition along slot bijections `e : Fin n' ≃ Fin n`. -/
  compOp_reindex_outer : ∀ {n' n : ℕ} {c : Fin n → C} {d : C}
    (e : Fin n' ≃ Fin n) (θ : Op (FreeSymMonCat.ofFn c) d)
    (ys : Fin n → FreeSymMonCat C) (φ : ∀ i : Fin n, Op (ys i) (c i)),
    compOp (reindex (FreeSymMonCat.ofFnPermHom c e) θ) (ys ∘ e) (fun i' ↦ φ (e i')) =
      reindex (FreeSymMonCat.profilePerm ys e) (compOp θ ys φ)

attribute [simp] ColoredOperad.reindex_id

namespace ColoredOperad

section Basic

variable {C : Type u}

/-- Simultaneous composition for an arbitrary input profile `xs : FreeSymMonCat C`, transported via
`FreeSymMonCat.ofFn_getElem`. -/
def compOpProfile (O : ColoredOperad.{v, u} C) {xs : FreeSymMonCat C} {d : C}
    (θ : O.Op xs d) (ys : Fin xs.toList.length → FreeSymMonCat C)
    (φ : ∀ i : Fin xs.toList.length, O.Op (ys i) xs.toList[i]) :
    O.Op (FreeSymMonCat.profileTensor ys) d :=
  O.compOp (O.reindex (eqToHom (FreeSymMonCat.ofFn_getElem xs)) θ) ys φ

/-- Color-fixing morphism between `C`-colored operads `O₁` and `O₂`. -/
@[ext]
structure Hom (O₁ O₂ : ColoredOperad.{v, u} C) : Type (max u v) where
  /-- Component maps on operations for each input profile and output color. -/
  app : ∀ {xs : FreeSymMonCat C} {d : C}, O₁.Op xs d → O₂.Op xs d
  /-- Preservation of unary identity operations. -/
  map_idOp : ∀ c : C, app (O₁.idOp c) = O₂.idOp c
  /-- Equivariance with respect to profile morphisms in `FreeSymMonCat C`. -/
  map_reindex : ∀ {xs' xs : FreeSymMonCat C} {d : C} (σ : xs' ⟶ xs) (θ : O₁.Op xs d),
    app (O₁.reindex σ θ) = O₂.reindex σ (app θ)
  /-- Preservation of simultaneous operadic composition. -/
  map_compOp : ∀ {n : ℕ} {c : Fin n → C} {d : C} (θ : O₁.Op (FreeSymMonCat.ofFn c) d)
    (ys : Fin n → FreeSymMonCat C) (φ : ∀ i : Fin n, O₁.Op (ys i) (c i)),
    app (O₁.compOp θ ys φ) = O₂.compOp (app θ) ys (fun i ↦ app (φ i))

attribute [simp] Hom.map_idOp Hom.map_reindex Hom.map_compOp

/-- Category of `C`-colored operads `Opd_C` and color-fixing operad morphisms. -/
@[reducible]
instance instCategory : Category.{max u v} (ColoredOperad.{v, u} C) where
  Hom := Hom
  id _ :=
    { app := fun θ ↦ θ
      map_idOp := fun _ ↦ rfl
      map_reindex := fun _ _ ↦ rfl
      map_compOp := fun _ _ _ ↦ rfl }
  comp f g :=
    { app := fun θ ↦ g.app (f.app θ)
      map_idOp := fun _ ↦ by simp
      map_reindex := fun _ _ ↦ by simp
      map_compOp := fun _ _ _ ↦ by simp }

@[ext]
theorem hom_ext {O₁ O₂ : ColoredOperad.{v, u} C} {f g : O₁ ⟶ O₂}
    (h : ∀ {xs : FreeSymMonCat C} {d : C} (θ : O₁.Op xs d), f.app θ = g.app θ) : f = g :=
  Hom.ext (funext fun _ ↦ funext fun _ ↦ funext fun θ ↦ h θ)

@[simp]
theorem id_app (O : ColoredOperad.{v, u} C) {xs : FreeSymMonCat C} {d : C} (θ : O.Op xs d) :
    Hom.app (𝟙 O) θ = θ := rfl

@[simp]
theorem comp_app {O₁ O₂ O₃ : ColoredOperad.{v, u} C} (f : O₁ ⟶ O₂) (g : O₂ ⟶ O₃)
    {xs : FreeSymMonCat C} {d : C} (θ : O₁.Op xs d) :
    (f ≫ g).app θ = g.app (f.app θ) := rfl

lemma reindex_eqToHom_map {D : Type u₂} (P : ColoredOperad.{v, u₂} D) (f : C → D)
    {xs₁ xs₂ : FreeSymMonCat C} {d : D} (h : xs₁ = xs₂)
    (θ : P.Op ((FreeSymMonCat.map f).obj xs₂) d) :
    P.reindex ((FreeSymMonCat.map f).map (eqToHom h)) θ =
      P.reindex (eqToHom (congrArg (FreeSymMonCat.map f).obj h)) θ := by
  rw [eqToHom_map]

lemma profileTensorHom_eqToHom {D : Type u₂} {n : ℕ} {u₁ v₁ : Fin n → FreeSymMonCat D}
    (h : ∀ i, u₁ i = v₁ i) :
    FreeSymMonCat.profileTensorHom (fun i ↦ eqToHom (h i)) =
      eqToHom (congrArg FreeSymMonCat.profileTensor (funext h)) := by
  have hfun := funext h; subst hfun; simp

/-- Pullback `f^* P` of a `D`-colored operad `P` along a color function `f : C → D`. -/
abbrev comap {D : Type u₂} (f : C → D) (P : ColoredOperad.{v, u₂} D) :
    ColoredOperad.{v, u} C where
  Op xs d := P.Op ((FreeSymMonCat.map f).obj xs) (f d)
  reindex σ θ := P.reindex ((FreeSymMonCat.map f).map σ) θ
  idOp c := P.reindex (eqToHom (FreeSymMonCat.map_of f c)) (P.idOp (f c))
  compOp {n} {c} {d} θ ys φ :=
    P.reindex (eqToHom (FreeSymMonCat.map_profileTensor f ys))
      (P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
        (fun i ↦ (FreeSymMonCat.map f).obj (ys i)) φ)
  reindex_id θ := by rw [(FreeSymMonCat.map f).map_id, P.reindex_id]
  reindex_comp σ₁ σ₂ θ := by rw [(FreeSymMonCat.map f).map_comp, P.reindex_comp]
  compOp_id_left {ys₀} {c} φ := by
    simp only [← P.reindex_comp, eqToHom_map, eqToHom_trans, P.compOp_id_left]
  compOp_id_right {n} {c} {d} θ := by
    rw [P.compOp_reindex_inner, ← P.reindex_comp, ← P.reindex_comp,
      profileTensorHom_eqToHom (fun i ↦ FreeSymMonCat.map_of f (c i)), eqToHom_map]
    have heq :
        (eqToHom (congrArg (FreeSymMonCat.map f).obj
            (FreeSymMonCat.profileTensor_of_eq_ofFn c).symm) ≫
          eqToHom (FreeSymMonCat.map_profileTensor f (fun i ↦ FreeSymMonCat.of (c i)))) ≫
          eqToHom (congrArg FreeSymMonCat.profileTensor
            (funext fun i ↦ FreeSymMonCat.map_of f (c i))) =
        eqToHom (FreeSymMonCat.map_ofFn f c) ≫
          eqToHom (FreeSymMonCat.profileTensor_of_eq_ofFn (f ∘ c)).symm := by
      simp only [eqToHom_trans]
    have hid := P.compOp_id_right (c := f ∘ c)
      (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
    dsimp only [Function.comp_apply] at hid
    rw [heq, P.reindex_comp, hid, ← P.reindex_comp, eqToHom_trans, eqToHom_refl, P.reindex_id]
  compOp_assoc {n} {c} {d} {m} {b} θ φ zs ψ := by
    have hinner :
        P.reindex (eqToHom (FreeSymMonCat.map_ofFn f (FreeSymMonCat.flattenColors b)).symm)
          (P.reindex ((FreeSymMonCat.map f).map
            (eqToHom (FreeSymMonCat.ofFn_flattenColors b)))
            (P.reindex (eqToHom (FreeSymMonCat.map_profileTensor f
              (fun i ↦ FreeSymMonCat.ofFn (b i))))
              (P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
                (fun i ↦ (FreeSymMonCat.map f).obj (FreeSymMonCat.ofFn (b i))) φ))) =
        P.reindex (eqToHom (FreeSymMonCat.ofFn_flattenColors (fun i ↦ f ∘ b i)))
          (P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
            (fun i ↦ FreeSymMonCat.ofFn (f ∘ b i))
            (fun i ↦ P.reindex (eqToHom (FreeSymMonCat.map_ofFn f (b i)).symm) (φ i))) := by
      have hsub := P.compOp_reindex_inner
        (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
        (fun i ↦ eqToHom (FreeSymMonCat.map_ofFn f (b i)).symm) φ
      rw [hsub]
      simp only [← P.reindex_comp, eqToHom_map, profileTensorHom_eqToHom]
      exact congrArg (fun σ ↦ P.reindex σ _) (by simp only [eqToHom_trans])
    rw [hinner]
    have hassoc_step :
        P.reindex (eqToHom (FreeSymMonCat.map_profileTensor f
          (FreeSymMonCat.flattenProfiles zs)))
          (P.compOp
            (P.reindex (eqToHom (FreeSymMonCat.ofFn_flattenColors (fun i ↦ f ∘ b i)))
              (P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
                (fun i ↦ FreeSymMonCat.ofFn (f ∘ b i))
                (fun i ↦ P.reindex (eqToHom (FreeSymMonCat.map_ofFn f (b i)).symm) (φ i))))
            (FreeSymMonCat.flattenProfiles (fun i j ↦ (FreeSymMonCat.map f).obj (zs i j)))
            (fun p ↦ ψ (FreeSymMonCat.splitIdx m p).1 (FreeSymMonCat.splitIdx m p).2)) =
        P.reindex (eqToHom ((FreeSymMonCat.map_profileTensor f
            (FreeSymMonCat.flattenProfiles zs)).trans
            (FreeSymMonCat.profileTensor_flattenProfiles
              (fun i j ↦ (FreeSymMonCat.map f).obj (zs i j)))))
          (P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
            (fun i ↦ FreeSymMonCat.profileTensor (fun j ↦ (FreeSymMonCat.map f).obj (zs i j)))
            (fun i ↦ P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f (b i)).symm) (φ i))
              (fun j ↦ (FreeSymMonCat.map f).obj (zs i j)) (ψ i))) := by
      rw [P.compOp_assoc, ← P.reindex_comp, eqToHom_trans]
    rw [hassoc_step]
    have hrhs := P.compOp_reindex_inner
      (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
      (fun i ↦ eqToHom (FreeSymMonCat.map_profileTensor f (zs i)))
      (fun i ↦ P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f (b i)).symm) (φ i))
        (fun j ↦ (FreeSymMonCat.map f).obj (zs i j)) (ψ i))
    rw [hrhs, ← P.reindex_comp, ← P.reindex_comp, profileTensorHom_eqToHom, eqToHom_map]
    exact congrArg (fun σ ↦ P.reindex σ _) (by simp only [eqToHom_trans])
  compOp_reindex_inner {n} {c} {d} θ {ys' ys} τ φ := by
    rw [P.compOp_reindex_inner, ← P.reindex_comp, ← P.reindex_comp,
      FreeSymMonCat.map_profileTensorHom]
    exact congrArg (fun σ ↦ P.reindex σ _)
      (by simp only [eqToHom_trans, eqToHom_refl, Category.assoc, Category.comp_id])
  compOp_reindex_outer {n' n} {c} {d} e θ ys φ := by
    rw [FreeSymMonCat.map_ofFnPermHom, ← P.reindex_comp, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, P.reindex_comp]
    have hout := P.compOp_reindex_outer e
      (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
      (fun i ↦ (FreeSymMonCat.map f).obj (ys i)) φ
    change P.reindex _ (P.compOp _ ((fun i ↦ (FreeSymMonCat.map f).obj (ys i)) ∘ e) _) = _
    rw [hout, ← P.reindex_comp, ← P.reindex_comp, FreeSymMonCat.map_profilePerm]
    exact congrArg (fun σ ↦ P.reindex σ _)
      (by simp only [eqToHom_trans, eqToHom_refl, Category.assoc, Category.comp_id])

@[simp]
theorem comap_op {D : Type u₂} (f : C → D) (P : ColoredOperad.{v, u₂} D)
    (xs : FreeSymMonCat C) (d : C) :
    (comap f P).Op xs d = P.Op ((FreeSymMonCat.map f).obj xs) (f d) := rfl

@[simp]
theorem comap_idOp {D : Type u₂} (f : C → D) (P : ColoredOperad.{v, u₂} D) (c : C) :
    (comap f P).idOp c =
      P.reindex (eqToHom (FreeSymMonCat.map_of f c)) (P.idOp (f c)) := rfl

@[simp]
theorem comap_reindex {D : Type u₂} (f : C → D) (P : ColoredOperad.{v, u₂} D)
    {xs' xs : FreeSymMonCat C} {d : C} (σ : xs' ⟶ xs) (θ : (comap f P).Op xs d) :
    (comap f P).reindex σ θ = P.reindex ((FreeSymMonCat.map f).map σ) θ := rfl

@[simp]
theorem comap_compOp {D : Type u₂} (f : C → D) (P : ColoredOperad.{v, u₂} D)
    {n : ℕ} {c : Fin n → C} {d : C} (θ : (comap f P).Op (FreeSymMonCat.ofFn c) d)
    (ys : Fin n → FreeSymMonCat C) (φ : ∀ i : Fin n, (comap f P).Op (ys i) (c i)) :
    (comap f P).compOp θ ys φ =
      P.reindex (eqToHom (FreeSymMonCat.map_profileTensor f ys))
        (P.compOp (P.reindex (eqToHom (FreeSymMonCat.map_ofFn f c).symm) θ)
          (fun i ↦ (FreeSymMonCat.map f).obj (ys i)) φ) := rfl

/-- Pullback functor `f^* : ColoredOperad D ⥤ ColoredOperad C` along `f : C → D`. -/
def comapFunctor {D : Type u₂} (f : C → D) :
    ColoredOperad.{v, u₂} D ⥤ ColoredOperad.{v, u} C where
  obj P := comap f P
  map φ :=
    { app := fun θ ↦ φ.app θ
      map_idOp := fun c ↦ by rw [φ.map_reindex, φ.map_idOp]
      map_reindex := fun σ θ ↦ φ.map_reindex ((FreeSymMonCat.map f).map σ) θ
      map_compOp := fun _ _ _ ↦ by rw [φ.map_reindex, φ.map_compOp, φ.map_reindex] }
  map_id _ := rfl
  map_comp _ _ := rfl
end Basic
end ColoredOperad

/-- The Grothendieck-type total category `Opd` of colored symmetric operads, whose objects are pairs
`(Color, operad)` and whose morphisms `(C, O) ⟶ (D, P)` consist of `colorMap : C → D` together with
a morphism `O ⟶ ColoredOperad.comap colorMap P` in `ColoredOperad C`. -/
structure SigmaColoredOperad : Type (max (u + 1) (v + 1)) where
  /-- Underlying type of colors. -/
  Color : Type u
  /-- Colored symmetric operad over `Color`. -/
  operad : ColoredOperad.{v, u} Color

namespace SigmaColoredOperad

/-- Morphism `(C, O) ⟶ (D, P)` in `SigmaColoredOperad`. -/
structure Hom (X Y : SigmaColoredOperad.{v, u}) : Type (max u v) where
  /-- Underlying map on colors. -/
  colorMap : X.Color → Y.Color
  /-- Operad morphism `X.operad ⟶ ColoredOperad.comap colorMap Y.operad` over `X.Color`. -/
  opHom : X.operad ⟶ ColoredOperad.comap colorMap Y.operad

theorem Hom.ext {X Y : SigmaColoredOperad.{v, u}} {F G : Hom X Y}
    (hc : F.colorMap = G.colorMap) (ho : HEq F.opHom G.opHom) : F = G := by
  cases F; cases G; dsimp at hc ho; subst hc; cases ho; rfl

/-- Identity morphism in `SigmaColoredOperad`. -/
abbrev idHom (X : SigmaColoredOperad.{v, u}) : Hom X X where
  colorMap := id
  opHom :=
    { app := fun {xs} {d} θ ↦
        X.operad.reindex (eqToHom (Functor.congr_obj (FreeSymMonCat.map_id X.Color) xs)) θ
      map_idOp := fun c ↦ by rw [ColoredOperad.comap_idOp]; rfl
      map_reindex := fun {xs' xs} {d} σ θ ↦ by
        rw [ColoredOperad.comap_reindex, ← X.operad.reindex_comp, ← X.operad.reindex_comp]
        refine congrArg (fun τ ↦ X.operad.reindex τ θ) ?_
        have h := Functor.congr_hom (FreeSymMonCat.map_id X.Color) σ =≫
          eqToHom (Functor.congr_obj (FreeSymMonCat.map_id X.Color) xs)
        simp only [Functor.id_map, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id] at h
        exact h.symm
      map_compOp := fun {n} {c} {d} θ ys φ ↦ by
        rw [ColoredOperad.comap_compOp, ← X.operad.reindex_comp, eqToHom_trans, eqToHom_refl,
          X.operad.reindex_id, X.operad.compOp_reindex_inner, ← X.operad.reindex_comp,
          ColoredOperad.profileTensorHom_eqToHom]
        exact congrArg (fun τ ↦ X.operad.reindex τ _) (by simp only [eqToHom_trans]) }

/-- Composition of morphisms in `SigmaColoredOperad`. -/
abbrev compHom {X Y Z : SigmaColoredOperad.{v, u}} (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  colorMap := G.colorMap ∘ F.colorMap
  opHom :=
    { app := fun {xs} {d} θ ↦
        Z.operad.reindex
          (eqToHom (Functor.congr_obj (FreeSymMonCat.map_comp F.colorMap G.colorMap) xs))
          (G.opHom.app (F.opHom.app θ))
      map_idOp := fun c ↦ by
        rw [F.opHom.map_idOp, ColoredOperad.comap_idOp, G.opHom.map_reindex,
          ColoredOperad.comap_reindex, G.opHom.map_idOp, ColoredOperad.comap_idOp,
          ColoredOperad.comap_idOp]
        simp only [← Z.operad.reindex_comp, eqToHom_map, eqToHom_trans]; rfl
      map_reindex := fun {xs' xs} {d} σ θ ↦ by
        rw [F.opHom.map_reindex, ColoredOperad.comap_reindex, G.opHom.map_reindex,
          ColoredOperad.comap_reindex, ColoredOperad.comap_reindex,
          ← Z.operad.reindex_comp, ← Z.operad.reindex_comp]
        refine congrArg (fun τ ↦ Z.operad.reindex τ _) ?_
        have h := Functor.congr_hom (FreeSymMonCat.map_comp F.colorMap G.colorMap) σ =≫
          eqToHom (Functor.congr_obj (FreeSymMonCat.map_comp F.colorMap G.colorMap) xs)
        simp only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id] at h
        exact h.symm
      map_compOp := fun {n} {c} {d} θ ys φ ↦ by
        rw [F.opHom.map_compOp, ColoredOperad.comap_compOp, G.opHom.map_reindex,
          ColoredOperad.comap_reindex, G.opHom.map_compOp, ColoredOperad.comap_compOp,
          ColoredOperad.comap_compOp, G.opHom.map_reindex, ColoredOperad.comap_reindex,
          Z.operad.compOp_reindex_inner]
        simp only [← Z.operad.reindex_comp]
        have hinner :
            Z.operad.reindex (eqToHom (FreeSymMonCat.map_ofFn G.colorMap (F.colorMap ∘ c)).symm ≫
              (FreeSymMonCat.map G.colorMap).map
                (eqToHom (FreeSymMonCat.map_ofFn F.colorMap c).symm))
              (G.opHom.app (F.opHom.app θ)) =
            Z.operad.reindex (eqToHom (FreeSymMonCat.map_ofFn (G.colorMap ∘ F.colorMap) c).symm ≫
              eqToHom (Functor.congr_obj
                (FreeSymMonCat.map_comp F.colorMap G.colorMap) (FreeSymMonCat.ofFn c)))
              (G.opHom.app (F.opHom.app θ)) :=
          congrArg (fun τ ↦ Z.operad.reindex τ _) (by rw [eqToHom_map]; simp only [eqToHom_trans])
        rw [hinner, ColoredOperad.profileTensorHom_eqToHom]
        dsimp only [Functor.comp_obj]
        exact congrArg (fun τ ↦ Z.operad.reindex τ _)
          (by rw [eqToHom_map]; simp only [eqToHom_trans]) }

@[simp]
lemma idHom_opHom_app (X : SigmaColoredOperad.{v, u}) {xs : FreeSymMonCat X.Color} {d : X.Color}
    (θ : X.operad.Op xs d) :
    (idHom X).opHom.app θ =
      X.operad.reindex (eqToHom (Functor.congr_obj (FreeSymMonCat.map_id X.Color) xs)) θ := rfl

@[simp]
lemma compHom_opHom_app {X Y Z : SigmaColoredOperad.{v, u}} (F : Hom X Y) (G : Hom Y Z)
    {xs : FreeSymMonCat X.Color} {d : X.Color} (θ : X.operad.Op xs d) :
    (compHom F G).opHom.app θ =
      Z.operad.reindex
        (eqToHom (Functor.congr_obj (FreeSymMonCat.map_comp F.colorMap G.colorMap) xs))
        (G.opHom.app (F.opHom.app θ)) := rfl

@[reducible]
instance instCategory : Category.{max u v} SigmaColoredOperad.{v, u} where
  Hom := Hom
  id := idHom
  comp := compHom
  id_comp {X Y} F := Hom.ext rfl <| heq_of_eq <| ColoredOperad.hom_ext fun θ ↦ by
    rw [compHom_opHom_app, idHom_opHom_app, F.opHom.map_reindex, ColoredOperad.comap_reindex,
      ← Y.operad.reindex_comp, eqToHom_map, eqToHom_trans, eqToHom_refl, Y.operad.reindex_id]
  comp_id {X Y} F := Hom.ext rfl <| heq_of_eq <| ColoredOperad.hom_ext fun θ ↦ by
    rw [compHom_opHom_app, idHom_opHom_app, ← Y.operad.reindex_comp, eqToHom_trans, eqToHom_refl,
      Y.operad.reindex_id]
  assoc {W X Y Z} F G H := Hom.ext rfl <| heq_of_eq <| ColoredOperad.hom_ext fun θ ↦ by
    rw [compHom_opHom_app, compHom_opHom_app, compHom_opHom_app, compHom_opHom_app,
      H.opHom.map_reindex, ColoredOperad.comap_reindex, ← Z.operad.reindex_comp,
      ← Z.operad.reindex_comp, eqToHom_map, eqToHom_trans, eqToHom_trans]

@[simp]
theorem id_colorMap (X : SigmaColoredOperad.{v, u}) :
    Hom.colorMap (𝟙 X) = id := rfl

@[simp]
theorem comp_colorMap {X Y Z : SigmaColoredOperad.{v, u}} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).colorMap = G.colorMap ∘ F.colorMap := rfl

end SigmaColoredOperad

/-! ### 3. Profile Products, Endomorphism Operads, and Colored Set Algebras -/

namespace ColoredOperad

section SetAlgebras

variable {C : Type u}

/-- Profile-indexed Cartesian product `∏_{i < xs.length} X (xs[i])` for a `C`-indexed family of
types `X : C → Type w`. -/
abbrev ProfileProd (X : C → Type w) (xs : FreeSymMonCat C) : Type w :=
  ∀ i : Fin xs.toList.length, X xs.toList[i]

/-- Covariant action of a profile morphism `σ : xs' ⟶ xs` on `ProfileProd X`, transporting tuples
from `xs'` to `xs`. -/
def ProfileProd.reindex {X : C → Type w} {xs' xs : FreeSymMonCat C}
    (σ : xs' ⟶ xs) (x' : ProfileProd X xs') : ProfileProd X xs :=
  fun i ↦ cast (congrArg X (FreeSymMonCat.map_get_symm σ i)) (x' (σ.toEquiv.symm i))

@[simp]
theorem ProfileProd.reindex_id {X : C → Type w} {xs : FreeSymMonCat C}
    (x : ProfileProd X xs) : ProfileProd.reindex (𝟙 xs) x = x :=
  funext fun i ↦ cast_eq _ (x i)

theorem ProfileProd.reindex_comp {X : C → Type w} {xs₁ xs₂ xs₃ : FreeSymMonCat C}
    (σ₁ : xs₁ ⟶ xs₂) (σ₂ : xs₂ ⟶ xs₃) (x : ProfileProd X xs₁) :
    ProfileProd.reindex (σ₁ ≫ σ₂) x =
      ProfileProd.reindex σ₂ (ProfileProd.reindex σ₁ x) := by
  funext i
  dsimp [ProfileProd.reindex]
  exact (cast_cast _ _ _).symm

/-- Extract the `i`-th inner tuple slice in `ProfileProd X (ys i)` from a flattened tuple
`x : ProfileProd X (profileTensor ys)`. -/
def ProfileProd.slice {X : C → Type w} {n : ℕ} (ys : Fin n → FreeSymMonCat C)
    (x : ProfileProd X (FreeSymMonCat.profileTensor ys)) (i : Fin n) :
    ProfileProd X (ys i) :=
  fun j ↦ cast (congrArg X (FreeSymMonCat.profileFlattenGetElem ys i j))
    (x (FreeSymMonCat.profileFlattenIdx ys i j))

/-- Assemble a tuple `∀ i : Fin n, X (c i)` into `ProfileProd X (ofFn c)`. -/
def ProfileProd.ofFnTuple {X : C → Type w} {n : ℕ} (c : Fin n → C)
    (v : ∀ i : Fin n, X (c i)) : ProfileProd X (FreeSymMonCat.ofFn c) :=
  fun k ↦ cast (congrArg X (FreeSymMonCat.ofFn_getElem_eq c k).symm)
    (v (Fin.cast List.length_ofFn k))

/-- Push `ProfileProd X xs` to `ProfileProd Y xs` along a colorwise family of maps
`f : ∀ c, X c → Y c`. -/
def ProfileProd.map {X Y : C → Type w} (f : ∀ c : C, X c → Y c)
    {xs : FreeSymMonCat C} (x : ProfileProd X xs) : ProfileProd Y xs :=
  fun i ↦ f xs.toList[i] (x i)

lemma cast_apply_color {X Y : C → Type w} (f : ∀ c : C, X c → Y c)
    {c₁ c₂ : C} (h : c₁ = c₂) (z : X c₁) :
    f c₂ (cast (congrArg X h) z) = cast (congrArg Y h) (f c₁ z) := by
  subst h; rfl

theorem ProfileProd.map_reindex {X Y : C → Type w} (f : ∀ c : C, X c → Y c)
    {xs' xs : FreeSymMonCat C} (σ : xs' ⟶ xs) (x' : ProfileProd X xs') :
    ProfileProd.map f (ProfileProd.reindex σ x') =
      ProfileProd.reindex σ (ProfileProd.map f x') := by
  funext i
  dsimp [ProfileProd.map, ProfileProd.reindex]
  exact cast_apply_color f (FreeSymMonCat.map_get_symm σ i) (x' (σ.toEquiv.symm i))

theorem ProfileProd.map_slice {X Y : C → Type w} (f : ∀ c : C, X c → Y c)
    {n : ℕ} (ys : Fin n → FreeSymMonCat C)
    (x : ProfileProd X (FreeSymMonCat.profileTensor ys)) (i : Fin n) :
    ProfileProd.map f (ProfileProd.slice ys x i) =
      ProfileProd.slice ys (ProfileProd.map f x) i := by
  funext j
  dsimp [ProfileProd.map, ProfileProd.slice]
  exact cast_apply_color f (FreeSymMonCat.profileFlattenGetElem ys i j)
    (x (FreeSymMonCat.profileFlattenIdx ys i j))

theorem ProfileProd.map_ofFnTuple {X Y : C → Type w} (f : ∀ c : C, X c → Y c)
    {n : ℕ} (c : Fin n → C) (v : ∀ i : Fin n, X (c i)) :
    ProfileProd.map f (ProfileProd.ofFnTuple c v) =
      ProfileProd.ofFnTuple c (fun i ↦ f (c i) (v i)) := by
  funext k
  dsimp [ProfileProd.map, ProfileProd.ofFnTuple]
  exact cast_apply_color f (FreeSymMonCat.ofFn_getElem_eq c k).symm
    (v (Fin.cast List.length_ofFn k))

lemma profileProd_apply_heq {X : C → Type w} {xs : FreeSymMonCat C}
    (x : ProfileProd X xs) {i₁ i₂ : Fin xs.toList.length} (h : i₁ = i₂) :
    HEq (x i₁) (x i₂) := by
  subst h; rfl

/-- Sum of profile lengths of the first `k` entries of a list of profiles. -/
def listPrefix (l : List (FreeSymMonCat C)) (k : ℕ) : ℕ :=
  ((l.take k).map (fun z ↦ z.toList.length)).sum

lemma listPrefix_length (l : List (FreeSymMonCat C)) :
    listPrefix l l.length = (l.flatMap FreeSymMonCat.toList).length := by
  simp [listPrefix, List.length_flatMap]

lemma profileFlattenIdx_eq_listPrefix :
    ∀ {n : ℕ} (f : Fin n → FreeSymMonCat C) (i : Fin n) (j : Fin (f i).toList.length),
      (FreeSymMonCat.profileFlattenIdx f i j : ℕ) =
        listPrefix (List.ofFn f) (i : ℕ) + (j : ℕ)
  | 0, _, i, _ => i.elim0
  | _ + 1, f, i, j =>
    Fin.cases
      (motive := fun i ↦ ∀ j : Fin (f i).toList.length,
        (FreeSymMonCat.profileFlattenIdx f i j : ℕ) =
          listPrefix (List.ofFn f) (i : ℕ) + (j : ℕ))
      (fun j₀ ↦ by
        rw [FreeSymMonCat.profileFlattenIdx, FreeSymMonCat.profileSigmaEquiv_zero_left]
        simp [listPrefix])
      (fun i' j' ↦ by
        rw [FreeSymMonCat.profileFlattenIdx, FreeSymMonCat.profileSigmaEquiv_succ_left,
          Fin.val_cast, Fin.val_natAdd]
        change (f 0).toList.length +
            (FreeSymMonCat.profileFlattenIdx (f ∘ Fin.succ) i' j' : ℕ) = _
        rw [profileFlattenIdx_eq_listPrefix (f ∘ Fin.succ) i' j', List.ofFn_succ]
        simp [listPrefix, Nat.add_assoc]; rfl)
      i j

lemma listPrefix_ofFn_castAdd {a b : ℕ} (f : Fin (a + b) → FreeSymMonCat C) (i₀ : Fin a) :
    listPrefix (List.ofFn f) (Fin.castAdd b i₀ : ℕ) =
      listPrefix (List.ofFn (fun x : Fin a ↦ f (Fin.castAdd b x))) (i₀ : ℕ) := by
  rw [FreeSymMonCat.list_ofFn_add f, Fin.val_castAdd]
  unfold listPrefix
  rw [List.take_append_of_le_length (by rw [List.length_ofFn]; exact Nat.le_of_lt i₀.2)]

lemma listPrefix_ofFn_natAdd {a b : ℕ} (f : Fin (a + b) → FreeSymMonCat C) (q₀ : Fin b) :
    listPrefix (List.ofFn f) (Fin.natAdd a q₀ : ℕ) =
      (FreeSymMonCat.profileTensor (fun x : Fin a ↦ f (Fin.castAdd b x))).toList.length +
        listPrefix (List.ofFn (fun y : Fin b ↦ f (Fin.natAdd a y))) (q₀ : ℕ) := by
  rw [FreeSymMonCat.list_ofFn_add f, Fin.val_natAdd]
  unfold listPrefix
  have htake : ((List.ofFn (fun i ↦ f (Fin.castAdd b i)) ++
      List.ofFn (fun j ↦ f (Fin.natAdd a j))).take (a + (q₀ : ℕ))) =
      List.ofFn (fun i ↦ f (Fin.castAdd b i)) ++
        (List.ofFn (fun j ↦ f (Fin.natAdd a j))).take (q₀ : ℕ) := by
    generalize hL₁ : List.ofFn (fun i ↦ f (Fin.castAdd b i)) = l₁
    generalize List.ofFn (fun j ↦ f (Fin.natAdd a j)) = l₂
    have ha : a = l₁.length := by rw [← hL₁, List.length_ofFn]
    rw [ha, List.take_append]; simp
  rw [htake, List.map_append, List.sum_append, FreeSymMonCat.profileTensor_toList]
  exact congrArg (· + _) (by simp [List.length_flatMap])

lemma profileFlattenIdx_flattenProfiles_val :
    ∀ {n : ℕ} {m : Fin n → ℕ} (zs : ∀ i : Fin n, Fin (m i) → FreeSymMonCat C)
      (i : Fin n) (j : Fin (m i)) (r : Fin (zs i j).toList.length),
      (FreeSymMonCat.profileFlattenIdx (FreeSymMonCat.flattenProfiles zs)
        (FreeSymMonCat.joinIdx m i j)
        (Fin.cast (by dsimp [FreeSymMonCat.flattenProfiles]; rw [FreeSymMonCat.splitIdx_joinIdx])
          r) : ℕ) =
      (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.profileTensor (zs i')) i
        (FreeSymMonCat.profileFlattenIdx (zs i) j r) : ℕ)
  | 0, _, _, i, _, _ => i.elim0
  | _ + 1, m, zs, i, j, r =>
    Fin.cases
      (motive := fun i : Fin (_ + 1) ↦ ∀ (j : Fin (m i)) (r : Fin (zs i j).toList.length),
        (FreeSymMonCat.profileFlattenIdx (FreeSymMonCat.flattenProfiles zs)
          (FreeSymMonCat.joinIdx m i j)
          (Fin.cast (by dsimp [FreeSymMonCat.flattenProfiles]; rw [FreeSymMonCat.splitIdx_joinIdx])
            r) : ℕ) =
        (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.profileTensor (zs i')) i
          (FreeSymMonCat.profileFlattenIdx (zs i) j r) : ℕ))
      (fun j₀ r₀ ↦ by
        rw [profileFlattenIdx_eq_listPrefix, profileFlattenIdx_eq_listPrefix,
          profileFlattenIdx_eq_listPrefix, Fin.val_cast, Fin.val_zero]
        dsimp only [FreeSymMonCat.joinIdx, Fin.cases_zero]
        rw [listPrefix_ofFn_castAdd]
        have h0 : listPrefix (List.ofFn (fun i' ↦ FreeSymMonCat.profileTensor (zs i'))) 0 = 0 :=
          rfl
        rw [h0, Nat.zero_add]
        have hfn : (fun x : Fin (m 0) ↦ FreeSymMonCat.flattenProfiles zs (Fin.castAdd _ x)) =
            zs 0 := by
          funext x; dsimp [FreeSymMonCat.flattenProfiles, FreeSymMonCat.splitIdx]
          rw [Fin.addCases_left]
        rw [hfn])
      (fun i' j' r' ↦ by
        have ih := profileFlattenIdx_flattenProfiles_val
          (m := m ∘ Fin.succ) (fun t ↦ zs t.succ) i' j' r'
        rw [profileFlattenIdx_eq_listPrefix, profileFlattenIdx_eq_listPrefix,
          profileFlattenIdx_eq_listPrefix, Fin.val_cast] at ih ⊢
        dsimp only [FreeSymMonCat.joinIdx, Fin.cases_succ] at ih ⊢
        rw [listPrefix_ofFn_natAdd, Nat.add_assoc]
        have hfn0 : (fun x : Fin (m 0) ↦ FreeSymMonCat.flattenProfiles zs (Fin.castAdd _ x)) =
            zs 0 := by
          funext x; dsimp [FreeSymMonCat.flattenProfiles, FreeSymMonCat.splitIdx]
          rw [Fin.addCases_left]
        have hfn1 : (fun y ↦ FreeSymMonCat.flattenProfiles zs (Fin.natAdd (m 0) y)) =
            FreeSymMonCat.flattenProfiles (m := m ∘ Fin.succ) (fun t ↦ zs t.succ) := by
          funext y; dsimp [FreeSymMonCat.flattenProfiles, FreeSymMonCat.splitIdx]
          rw [Fin.addCases_right]
        have hrhs : listPrefix (List.ofFn (fun i'' ↦ FreeSymMonCat.profileTensor (zs i'')))
            (i'.succ : ℕ) =
            (FreeSymMonCat.profileTensor (zs 0)).toList.length +
              listPrefix
                (List.ofFn (fun t ↦ FreeSymMonCat.profileTensor (zs t.succ))) (i' : ℕ) := by
          rw [List.ofFn_succ]; simp [listPrefix]
        rw [hfn0, hfn1, hrhs, Nat.add_assoc]
        exact congrArg ((FreeSymMonCat.profileTensor (zs 0)).toList.length + ·) ih)
      i j r

lemma profileFlattenIdx_ofFn_val :
    ∀ {n : ℕ} {m : Fin n → ℕ} (b : ∀ i : Fin n, Fin (m i) → C)
      (i : Fin n) (j : Fin (FreeSymMonCat.ofFn (b i)).toList.length),
      (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.ofFn (b i')) i j : ℕ) =
        (FreeSymMonCat.joinIdx m i (Fin.cast List.length_ofFn j) : ℕ)
  | 0, _, _, i, _ => i.elim0
  | _ + 1, m, b, i, j =>
    Fin.cases
      (motive := fun i : Fin (_ + 1) ↦ ∀ j : Fin (FreeSymMonCat.ofFn (b i)).toList.length,
        (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.ofFn (b i')) i j : ℕ) =
          (FreeSymMonCat.joinIdx m i (Fin.cast List.length_ofFn j) : ℕ))
      (fun _ ↦ rfl)
      (fun i' j' ↦ by
        dsimp only [FreeSymMonCat.profileFlattenIdx, FreeSymMonCat.joinIdx, Fin.cases_succ]
        rw [FreeSymMonCat.profileSigmaEquiv_succ_left]
        change (FreeSymMonCat.ofFn (b 0)).toList.length +
            (FreeSymMonCat.profileFlattenIdx (fun t ↦ FreeSymMonCat.ofFn (b t.succ)) i' j' : ℕ) =
          m 0 + (FreeSymMonCat.joinIdx (m ∘ Fin.succ) i' (Fin.cast List.length_ofFn j') : ℕ)
        rw [FreeSymMonCat.ofFn_toList, List.length_ofFn]
        exact congrArg (m 0 + ·)
          (profileFlattenIdx_ofFn_val (m := m ∘ Fin.succ) (fun t ↦ b t.succ) i' j'))
      i j

/-- The multi-colored endomorphism operad `End(X)` of a color-indexed family `X : C → Type v`,
with operations `Op xs d := ProfileProd X xs → X d`. -/
def endOperad (X : C → Type v) : ColoredOperad.{v, u} C where
  Op xs d := ProfileProd X xs → X d
  reindex σ θ x' := θ (ProfileProd.reindex σ x')
  idOp c x := x ⟨0, Nat.zero_lt_one⟩
  compOp {_} {c} {_} θ ys φ x :=
    θ (ProfileProd.ofFnTuple c (fun i ↦ φ i (ProfileProd.slice ys x i)))
  reindex_id θ := funext fun x ↦ congrArg θ (ProfileProd.reindex_id x)
  reindex_comp σ₁ σ₂ θ := funext fun x ↦ congrArg θ (ProfileProd.reindex_comp σ₁ σ₂ x)
  compOp_id_left {ys₀} {c} φ := funext fun x ↦ by
    dsimp only [ProfileProd.reindex, ProfileProd.ofFnTuple]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans (heq_of_eq ?_))
    congr 1; funext j
    dsimp only [ProfileProd.slice, ProfileProd.reindex]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    refine profileProd_apply_heq x ?_
    apply Fin.ext
    rw [FreeSymMonCat.toEquiv_symm_eqToHom, Fin.val_cast]
    have hi0 : ∀ u : Fin 1, u = 0 := fun u ↦ Subsingleton.elim u 0
    rw [hi0 (Fin.cast _ _), profileFlattenIdx_eq_listPrefix]
    simp [listPrefix]
  compOp_id_right {n} {c} {d} θ := funext fun x ↦ congrArg θ <| funext fun k ↦ by
    dsimp only [ProfileProd.ofFnTuple, ProfileProd.slice, ProfileProd.reindex]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
    refine profileProd_apply_heq x ?_
    apply Fin.ext
    rw [FreeSymMonCat.toEquiv_symm_eqToHom, Fin.val_cast,
      FreeSymMonCat.profileFlattenIdx, FreeSymMonCat.profileSigmaEquiv_of_val]
    simp
  compOp_assoc {n} {c} {d} {m} {b} θ φ zs ψ := funext fun x ↦ congrArg θ <| funext fun k ↦ by
    let i := Fin.cast List.length_ofFn k
    dsimp only [ProfileProd.ofFnTuple]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((heq_of_eq ?_).trans (cast_heq _ _).symm)
    congr 1; funext j
    let j₀ := Fin.cast List.length_ofFn j
    dsimp only [ProfileProd.slice, ProfileProd.reindex, ProfileProd.ofFnTuple]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
    refine (?_ : HEq _ (ψ i j₀ _)).trans (cast_heq _ _).symm
    have hp : Fin.cast List.length_ofFn
        ((eqToHom (FreeSymMonCat.ofFn_flattenColors b)).toEquiv.symm
          (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.ofFn (b i')) i j)) =
      FreeSymMonCat.joinIdx m i j₀ := by
      apply Fin.ext
      rw [Fin.val_cast, FreeSymMonCat.toEquiv_symm_eqToHom, Fin.val_cast]
      exact profileFlattenIdx_ofFn_val b i j
    change HEq
      (ψ (FreeSymMonCat.splitIdx m
          (Fin.cast List.length_ofFn
            ((eqToHom (FreeSymMonCat.ofFn_flattenColors b)).toEquiv.symm
              (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.ofFn (b i')) i j)))).1
        (FreeSymMonCat.splitIdx m
          (Fin.cast List.length_ofFn
            ((eqToHom (FreeSymMonCat.ofFn_flattenColors b)).toEquiv.symm
              (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.ofFn (b i')) i j)))).2 _)
      (ψ i j₀ _)
    rw [hp]
    have hs : FreeSymMonCat.splitIdx m (FreeSymMonCat.joinIdx m i j₀) = ⟨i, j₀⟩ :=
      FreeSymMonCat.splitIdx_joinIdx m i j₀
    have hinner : ∀ (s : Σ t, Fin (m t)) (hs' : s = ⟨i, j₀⟩)
        (u : ProfileProd X (zs s.1 s.2)) (v : ProfileProd X (zs i j₀)),
        (∀ r : Fin (zs i j₀).toList.length,
          HEq (u (Fin.cast (by rw [hs']) r)) (v r)) →
        HEq (ψ s.1 s.2 u) (ψ i j₀ v) := by
      intro s hs' u v huv; subst hs'; apply heq_of_eq; congr 1; funext r
      exact eq_of_heq (huv r)
    refine hinner _ hs _ _ fun r ↦ ?_
    dsimp [ProfileProd.slice, ProfileProd.reindex]
    refine (cast_heq _ _).trans (((cast_heq _ _).trans (cast_heq _ _)).trans ?_).symm
    refine (cast_heq _ _).trans ?_
    have hval := profileFlattenIdx_flattenProfiles_val zs i j₀ r
    have hidx : (eqToHom (FreeSymMonCat.profileTensor_flattenProfiles zs)).toEquiv.symm
        (FreeSymMonCat.profileFlattenIdx (fun i' ↦ FreeSymMonCat.profileTensor (zs i')) i
          (FreeSymMonCat.profileFlattenIdx (zs i) j₀ r)) =
      FreeSymMonCat.profileFlattenIdx (FreeSymMonCat.flattenProfiles zs)
        (FreeSymMonCat.joinIdx m i j₀)
        (Fin.cast (by dsimp [FreeSymMonCat.flattenProfiles]; rw [FreeSymMonCat.splitIdx_joinIdx])
          r) := by
      apply Fin.ext
      simp only [FreeSymMonCat.toEquiv_symm_eqToHom, Fin.val_cast]
      exact hval.symm
    exact profileProd_apply_heq x hidx
  compOp_reindex_inner {n} {c} {d} θ {ys' ys} τ φ := funext fun x ↦
    congrArg θ <| funext fun k ↦ by
    dsimp only [ProfileProd.ofFnTuple]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((heq_of_eq ?_).trans (cast_heq _ _).symm)
    congr 1; funext j
    dsimp only [ProfileProd.slice, ProfileProd.reindex]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans
      ((profileProd_apply_heq x ?_).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))
    apply (FreeSymMonCat.profileTensorHom τ).toEquiv.injective
    rw [Equiv.apply_symm_apply, FreeSymMonCat.profileTensorHom_toEquiv_flatten,
      Equiv.apply_symm_apply]
  compOp_reindex_outer {n' n} {c} {d} e θ ys φ := funext fun x ↦ congrArg θ <| funext fun k ↦ by
    let i := Fin.cast List.length_ofFn k
    dsimp only [ProfileProd.reindex, ProfileProd.ofFnTuple]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    have hi_inv : Fin.cast List.length_ofFn
        ((FreeSymMonCat.ofFnPermHom c e).toEquiv.symm k) = e.symm i := by
      apply Fin.ext
      dsimp [FreeSymMonCat.ofFnPermHom, i]; simp
    change HEq
      (φ (e (Fin.cast List.length_ofFn ((FreeSymMonCat.ofFnPermHom c e).toEquiv.symm k)))
        (ProfileProd.slice (ys ∘ e) x
          (Fin.cast List.length_ofFn ((FreeSymMonCat.ofFnPermHom c e).toEquiv.symm k))))
      (cast _ (φ i (ProfileProd.slice ys
        (ProfileProd.reindex (FreeSymMonCat.profilePerm ys e) x) i)))
    rw [hi_inv]
    have hslice : HEq (φ (e (e.symm i)) (ProfileProd.slice (ys ∘ e) x (e.symm i)))
        (φ i (ProfileProd.slice ys
          (ProfileProd.reindex (FreeSymMonCat.profilePerm ys e) x) i)) := by
      have he_i : e (e.symm i) = i := e.apply_symm_apply i
      have harg_eq : ∀ (i₀ : Fin n) (i₁ : Fin n') (hi₁ : e i₁ = i₀),
          HEq (φ (e i₁) (ProfileProd.slice (ys ∘ e) x i₁))
            (φ i₀ (ProfileProd.slice ys
              (ProfileProd.reindex (FreeSymMonCat.profilePerm ys e) x) i₀)) := by
        intro i₀ i₁ hi₁; subst hi₁; apply heq_of_eq; congr 1; funext j
        dsimp [ProfileProd.slice, ProfileProd.reindex]
        apply eq_of_heq
        refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_).symm
        refine (cast_heq _ _).trans ?_
        have hidx : (FreeSymMonCat.profilePerm ys e).toEquiv.symm
            (FreeSymMonCat.profileFlattenIdx ys (e i₁) j) =
          FreeSymMonCat.profileFlattenIdx (ys ∘ e) i₁ j := by
          rw [FreeSymMonCat.profilePerm_symm_toEquiv_flatten]
          congr 1
          · exact e.symm_apply_apply i₁
          · exact (Fin.heq_ext_iff (by simp [e.symm_apply_apply])).mpr rfl
        exact profileProd_apply_heq x hidx
      exact harg_eq i (e.symm i) he_i
    exact hslice.trans (cast_heq _ _).symm

@[simp] theorem endOperad_op (X : C → Type v) (xs : FreeSymMonCat C) (d : C) :
    (endOperad X).Op xs d = (ProfileProd X xs → X d) := rfl
@[simp] theorem endOperad_idOp_apply (X : C → Type v) (c : C)
    (x : ProfileProd X (FreeSymMonCat.of c)) :
    (endOperad X).idOp c x = x ⟨0, Nat.zero_lt_one⟩ := rfl
@[simp] theorem endOperad_reindex_apply (X : C → Type v) {xs' xs : FreeSymMonCat C} {d : C}
    (σ : xs' ⟶ xs) (θ : (endOperad X).Op xs d) (x' : ProfileProd X xs') :
    (endOperad X).reindex σ θ x' = θ (ProfileProd.reindex σ x') := rfl

/-- A set-valued algebra over a `C`-colored operad `O`, consisting of a `C`-indexed carrier family
`carrier : C → Type v` together with evaluation maps `act` respecting identities, profile
permutations, and simultaneous operadic composition. -/
structure SetAlgebra (O : ColoredOperad.{v, u} C) : Type (max u (v + 1)) where
  /-- Color-indexed family of carrier sets. -/
  carrier : C → Type v
  /-- Action of `O`-operations on profile tuples. -/
  act : ∀ {xs : FreeSymMonCat C} {d : C}, O.Op xs d → ProfileProd carrier xs → carrier d
  /-- Unitality of `act` on `O.idOp c`. -/
  act_idOp : ∀ (c : C) (x : ProfileProd carrier (FreeSymMonCat.of c)),
    act (O.idOp c) x = x ⟨0, Nat.zero_lt_one⟩
  /-- Equivariance of `act` under profile morphisms in `FreeSymMonCat C`. -/
  act_reindex : ∀ {xs' xs : FreeSymMonCat C} {d : C} (σ : xs' ⟶ xs) (θ : O.Op xs d)
    (x' : ProfileProd carrier xs'),
    act (O.reindex σ θ) x' = act θ (ProfileProd.reindex σ x')
  /-- Associativity of `act` with respect to simultaneous composition `O.compOp`. -/
  act_compOp : ∀ {n : ℕ} {c : Fin n → C} {d : C} (θ : O.Op (FreeSymMonCat.ofFn c) d)
    (ys : Fin n → FreeSymMonCat C) (φ : ∀ i : Fin n, O.Op (ys i) (c i))
    (x : ProfileProd carrier (FreeSymMonCat.profileTensor ys)),
    act (O.compOp θ ys φ) x =
      act θ (ProfileProd.ofFnTuple c (fun i ↦ act (φ i) (ProfileProd.slice ys x i)))

namespace SetAlgebra

/-- Homomorphism of `O`-algebras `A ⟶ B` in `Type v`. -/
@[ext]
structure Hom {O : ColoredOperad.{v, u} C} (A B : SetAlgebra O) : Type (max u v) where
  /-- Colorwise maps `A.carrier c → B.carrier c`. -/
  map : ∀ c : C, A.carrier c → B.carrier c
  /-- Compatibility with the operad actions. -/
  map_act : ∀ {xs : FreeSymMonCat C} {d : C} (θ : O.Op xs d) (x : ProfileProd A.carrier xs),
    map d (A.act θ x) = B.act θ (ProfileProd.map map x)

instance instCategory {O : ColoredOperad.{v, u} C} : Category.{max u v} (SetAlgebra O) where
  Hom := Hom
  id A :=
    { map := fun _ x ↦ x
      map_act := fun _ _ ↦ rfl }
  comp f g :=
    { map := fun c x ↦ g.map c (f.map c x)
      map_act := fun θ x ↦ by
        rw [f.map_act, g.map_act]
        rfl }

/-- Underlying operad morphism `O ⟶ endOperad A.carrier` associated to `A : SetAlgebra O`. -/
def toEndHom {O : ColoredOperad.{v, u} C} (A : SetAlgebra O) : O ⟶ endOperad A.carrier where
  app θ := A.act θ
  map_idOp c := funext (A.act_idOp c)
  map_reindex σ θ := funext (A.act_reindex σ θ)
  map_compOp θ ys φ := funext (A.act_compOp θ ys φ)

/-- `SetAlgebra O` constructed from an operad morphism `O ⟶ endOperad X`. -/
def ofEndHom {O : ColoredOperad.{v, u} C} {X : C → Type v} (f : O ⟶ endOperad X) :
    SetAlgebra O where
  carrier := X
  act θ := f.app θ
  act_idOp c x := congrFun (f.map_idOp c) x
  act_reindex σ θ x' := congrFun (f.map_reindex σ θ) x'
  act_compOp θ ys φ x := congrFun (f.map_compOp θ ys φ) x

/-- Canonical bijection between `O`-algebra structures on a fixed carrier family `X : C → Type v`
and operad morphisms `O ⟶ endOperad X`. -/
def equivEndHom (O : ColoredOperad.{v, u} C) (X : C → Type v) :
    { A : SetAlgebra O // A.carrier = X } ≃ (O ⟶ endOperad X) where
  toFun A := A.2 ▸ toEndHom A.1
  invFun f := ⟨ofEndHom f, rfl⟩
  left_inv := fun ⟨⟨carrier, act, h1, h2, h3⟩, hX⟩ ↦ by
    dsimp at hX; subst hX; rfl
  right_inv f := by ext; rfl

end SetAlgebra

/-- Concrete non-degeneracy witness: on the `Bool`-colored family `true ↦ ℕ`, `false ↦ Bool`,
there exists a binary operation in `endOperad` not fixed under the symmetry braiding
`β_ (of true) (of true)` in `FreeSymMonCat Bool`. -/
theorem nontrivial_endOperad_bool :
    ∃ θ : (endOperad (fun b : Bool ↦ if b then ℕ else Bool)).Op
        (FreeSymMonCat.of true ⊗ FreeSymMonCat.of true) true,
      (endOperad (fun b : Bool ↦ if b then ℕ else Bool)).reindex
        (β_ (FreeSymMonCat.of true) (FreeSymMonCat.of true)).hom θ ≠ θ := by
  let X : Bool → Type := fun b ↦ if b then ℕ else Bool
  let u : FreeSymMonCat Bool := FreeSymMonCat.of true
  have htrue : ∀ k : Fin (u ⊗ u).toList.length, (u ⊗ u).toList[k] = true := by
    change ∀ k : Fin 2, [true, true][k] = true
    decide
  let readNat (k : Fin (u ⊗ u).toList.length) (x : ProfileProd X (u ⊗ u)) : ℕ :=
    cast (congrArg X (htrue k)) (x k)
  have hread (σ : u ⊗ u ⟶ u ⊗ u) (k : Fin (u ⊗ u).toList.length) (x : ProfileProd X (u ⊗ u)) :
      readNat k (ProfileProd.reindex σ x) = readNat (σ.toEquiv.symm k) x :=
    eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
  let z : Fin u.toList.length := ⟨0, Nat.zero_lt_one⟩
  let i₀ : Fin (u ⊗ u).toList.length :=
    Fin.cast (FreeSymMonCat.tensorObj_length u u).symm (Fin.castAdd u.toList.length z)
  let i₁ : Fin (u ⊗ u).toList.length :=
    Fin.cast (FreeSymMonCat.tensorObj_length u u).symm (Fin.natAdd u.toList.length z)
  refine ⟨fun x ↦ readNat i₀ x - readNat i₁ x, fun h ↦ ?_⟩
  let pair : ProfileProd X (u ⊗ u) := fun k ↦
    cast (congrArg X (htrue k)).symm ((if (k : ℕ) = 0 then 2 else 0 : ℕ))
  have hp (k : Fin (u ⊗ u).toList.length) :
      readNat k pair = if (k : ℕ) = 0 then 2 else 0 := by
    dsimp only [readNat, pair]
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  have hi₀ : (i₀ : ℕ) = 0 := rfl
  have hi₁ : (i₁ : ℕ) = 1 := rfl
  have hs₀ : (β_ u u).hom.toEquiv.symm i₀ = i₁ :=
    (β_ u u).hom.toEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact (FreeSymMonCat.toEquiv_braiding_hom_natAdd u u z).symm)
  have hs₁ : (β_ u u).hom.toEquiv.symm i₁ = i₀ :=
    (β_ u u).hom.toEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact (FreeSymMonCat.toEquiv_braiding_hom_castAdd u u z).symm)
  have hval : readNat i₀ (ProfileProd.reindex (β_ u u).hom pair) -
      readNat i₁ (ProfileProd.reindex (β_ u u).hom pair) =
      readNat i₀ pair - readNat i₁ pair := congrFun h pair
  rw [hread, hread, hs₀, hs₁, hp, hp, hi₀, hi₁] at hval
  simp at hval
end SetAlgebras
end ColoredOperad
end CategoryTheory
