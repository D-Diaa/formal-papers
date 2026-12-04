module

public import PaperLib.CategoryTheory.Operad.ColoredOperad

/-!
# Underlying Colored Operads of Small Strict Symmetric Monoidal Categories

This module bundles small strict symmetric monoidal categories (`CategoryTheory.StrictSymMonCat`)
with braided strict monoidal functors as morphisms, constructs the underlying colored symmetric
operad `CategoryTheory.StrictSymMonCat.toColoredOperad` whose operations from a color profile
`xs : FreeSymMonCat D.Carrier` to `d : D.Carrier` are morphisms `(evalFunctor D).obj xs ⟶ d` in `D`,
and upgrades this assignment to a functor `CategoryTheory.StrictSymMonCat.toSigmaColoredOperad :
StrictSymMonCat ⥤ SigmaColoredOperad`.

## Main declarations

* `CategoryTheory.StrictSymMonCat`, `CategoryTheory.StrictSymMonCat.Hom`,
  `CategoryTheory.StrictSymMonCat.instCategoryStrictSymMonCat`: the category of small strict
  symmetric monoidal categories and braided strict monoidal functors.
* `CategoryTheory.StrictSymMonCat.finTensorObj`, `CategoryTheory.StrictSymMonCat.finTensorHom`,
  `CategoryTheory.StrictSymMonCat.evalFunctor`: iterated finite tensor products and the universal
  strict symmetric monoidal evaluation functor `FreeSymMonCat D.Carrier ⥤ D.Carrier`.
* `CategoryTheory.StrictSymMonCat.toColoredOperad`: underlying `D.Carrier`-colored symmetric operad
  `Op(D)` of a small strict symmetric monoidal category `D`.
* `CategoryTheory.StrictSymMonCat.mapToSigmaColoredOperad`,
  `CategoryTheory.StrictSymMonCat.toSigmaColoredOperad`: functoriality
  `Op : StrictSymMonCat ⥤ SigmaColoredOperad` along braided strict monoidal functors.
* `CategoryTheory.StrictSymMonCat.finiteBijectionBundle`,
  `CategoryTheory.StrictSymMonCat.nontrivial_toColoredOperad_finiteBijection`: concrete
  non-degenerate witness on `TauCeti.FiniteBijection`.

## References

* D. Yau, *Colored Operads*, Graduate Studies in Mathematics 170, AMS, 2016.
* T. Leinster, *Higher Operads, Higher Categories*, London Math. Soc. Lecture Note Series 298,
  Cambridge Univ. Press, 2004.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory

universe v u

/-- Bundled small strict symmetric monoidal category (`Carrier : Type u`, `Category.{v} Carrier`),
whose morphisms in `StrictSymMonCat` are braided strict monoidal functors. -/
structure StrictSymMonCat : Type (max (u + 1) (v + 1)) where
  /-- Underlying type of objects. -/
  Carrier : Type u
  [instCategory : Category.{v} Carrier]
  [instMonoidal : MonoidalCategory.{v} Carrier]
  [instSymmetric : SymmetricCategory.{v} Carrier]
  [instStrict : MonoidalCategory.Strict Carrier]

attribute [instance] StrictSymMonCat.instCategory StrictSymMonCat.instMonoidal
  StrictSymMonCat.instSymmetric StrictSymMonCat.instStrict

namespace StrictSymMonCat

/-! ### 1. Category of Small Strict Symmetric Monoidal Categories -/

section Category

/-- Braided strict monoidal functor `D₁ ⟶ D₂` between small strict symmetric monoidal
categories. -/
structure Hom (D₁ D₂ : StrictSymMonCat.{v, u}) : Type (max u v) where
  /-- Underlying functor. -/
  functor : D₁.Carrier ⥤ D₂.Carrier
  [braided : functor.Braided]
  [strict : functor.StrictMonoidal]

attribute [instance] Hom.braided Hom.strict

@[ext]
theorem hom_ext {D₁ D₂ : StrictSymMonCat.{v, u}} {F G : Hom D₁ D₂}
    (h : F.functor = G.functor) : F = G := by
  cases F; cases G; dsimp at h; subst h
  rename_i f bf sf bg sg
  have hm : bf.toMonoidal = bg.toMonoidal := Functor.StrictMonoidal.ext f sf sg
  cases bf; cases bg; dsimp at hm; subst hm
  cases Subsingleton.elim sf sg
  rfl

@[reducible]
instance instCategoryStrictSymMonCat : Category.{max u v} StrictSymMonCat.{v, u} where
  Hom := Hom
  id D := { functor := 𝟭 D.Carrier }
  comp F G := { functor := F.functor ⋙ G.functor }
  id_comp F := hom_ext (Functor.id_comp F.functor)
  comp_id F := hom_ext (Functor.comp_id F.functor)
  assoc F G H := hom_ext (Functor.assoc F.functor G.functor H.functor)

@[simp]
theorem id_functor (D : StrictSymMonCat.{v, u}) :
    Hom.functor (𝟙 D) = 𝟭 D.Carrier := rfl

@[simp]
theorem comp_functor {D₁ D₂ D₃ : StrictSymMonCat.{v, u}} (F : D₁ ⟶ D₂) (G : D₂ ⟶ D₃) :
    (F ≫ G).functor = F.functor ⋙ G.functor := rfl

end Category

/-! ### 2. Permutation Generator Decomposition on `Fin n` -/

section PermGenerators

/-- Lift a permutation `e : Fin n ≃ Fin n` to `Fin (n + 1) ≃ Fin (n + 1)` fixing `0`. -/
abbrev finConsZeroEquiv {n : ℕ} (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.cases 0 (fun i ↦ (e i).succ)
  invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
  left_inv i := Fin.cases rfl (fun j ↦ by simp) i
  right_inv i := Fin.cases rfl (fun j ↦ by simp) i

@[simp]
theorem finConsZeroEquiv_zero {n : ℕ} (e : Fin n ≃ Fin n) :
    finConsZeroEquiv e 0 = 0 := rfl

@[simp]
theorem finConsZeroEquiv_succ {n : ℕ} (e : Fin n ≃ Fin n) (i : Fin n) :
    finConsZeroEquiv e i.succ = (e i).succ := rfl

/-- Elementary generator presentation of `Equiv.Perm (Fin n)` by identities, composition, lifting
along `Fin.succ` fixing `0`, and adjacent head transpositions `Equiv.swap 0 1`. -/
inductive GenPerm : ∀ {n : ℕ}, (Fin n ≃ Fin n) → Prop
  | refl {n : ℕ} : GenPerm (Equiv.refl (Fin n))
  | trans {n : ℕ} {e₁ e₂ : Fin n ≃ Fin n} : GenPerm e₁ → GenPerm e₂ → GenPerm (e₁.trans e₂)
  | liftZero {n : ℕ} {e : Fin n ≃ Fin n} : GenPerm e → GenPerm (finConsZeroEquiv e)
  | swap01 {r : ℕ} : GenPerm (Equiv.swap (0 : Fin (r + 2)) 1)

/-- Adjacent transposition swapping `m` and `m + 1` in `Fin n` (for `m + 1 < n`). -/
def adjSwap : ∀ {n : ℕ} (m : ℕ), m + 1 < n → (Fin n ≃ Fin n)
  | r + 2, 0, _ => Equiv.swap (0 : Fin (r + 2)) 1
  | _ + 2, m + 1, hm => finConsZeroEquiv (adjSwap m (Nat.lt_of_succ_lt_succ hm))

theorem genPerm_adjSwap : ∀ {n : ℕ} (m : ℕ) (hm : m + 1 < n), GenPerm (adjSwap m hm)
  | _ + 2, 0, _ => GenPerm.swap01
  | _ + 2, m + 1, hm => GenPerm.liftZero (genPerm_adjSwap m (Nat.lt_of_succ_lt_succ hm))

theorem adjSwap_self_trans : ∀ {n : ℕ} (m : ℕ) (hm : m + 1 < n),
    (adjSwap m hm).trans (adjSwap m hm) = Equiv.refl (Fin n)
  | _ + 2, 0, _ => Equiv.ext fun x ↦ Equiv.swap_apply_self 0 1 x
  | _ + 2, m + 1, hm => Equiv.ext fun i ↦ Fin.cases rfl
      (fun j ↦ congrArg Fin.succ (Equiv.congr_fun
        (adjSwap_self_trans m (Nat.lt_of_succ_lt_succ hm)) j)) i

theorem adjSwap_apply_left : ∀ {n : ℕ} (m : ℕ) (hm : m + 1 < n),
    adjSwap m hm ⟨m, Nat.lt_of_succ_lt hm⟩ = ⟨m + 1, hm⟩
  | _ + 2, 0, _ => Equiv.swap_apply_left 0 1
  | _ + 2, m + 1, hm =>
    congrArg Fin.succ (adjSwap_apply_left m (Nat.lt_of_succ_lt_succ hm))

theorem genPerm_of_symm_zero {n : ℕ} (ih_n : ∀ d : Fin n ≃ Fin n, GenPerm d) :
    ∀ (k : ℕ) (e : Fin (n + 1) ≃ Fin (n + 1)), (e.symm 0 : ℕ) = k → GenPerm e
  | 0, e, hk => by
    have he0 : e 0 = 0 := by
      have h : e.symm 0 = 0 := Fin.ext hk
      simpa using congrArg e h.symm
    let sub : {x : Fin (n + 1) // x ≠ 0} ≃ {x : Fin (n + 1) // x ≠ 0} :=
      Equiv.subtypeEquiv e (fun x ↦
        ⟨fun hx h ↦ hx (e.injective (h.trans he0.symm)),
         fun hx h ↦ hx (h ▸ he0)⟩)
    let d : Fin n ≃ Fin n :=
      (finSuccAboveEquiv (0 : Fin (n + 1))).trans
        (sub.trans (finSuccAboveEquiv (0 : Fin (n + 1))).symm)
    have hd : ∀ j : Fin n, (d j).succ = e j.succ := fun j ↦ by
      have hsub := congrArg Subtype.val
        ((finSuccAboveEquiv (0 : Fin (n + 1))).apply_symm_apply
          ⟨e ((0 : Fin (n + 1)).succAbove j),
            fun h ↦ ((0 : Fin (n + 1)).succAbove_ne j)
              (e.injective (h.trans he0.symm))⟩)
      simpa only [d, sub, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
        finSuccAboveEquiv_apply, Fin.succAbove_zero] using hsub
    have he_eq : e = finConsZeroEquiv d := Equiv.ext fun i ↦
      Fin.cases he0 (fun j ↦ (hd j).symm) i
    rw [he_eq]
    exact GenPerm.liftZero (ih_n d)
  | m + 1, e, hk => by
    have hm : m + 1 < n + 1 := hk ▸ (e.symm 0).isLt
    let s := adjSwap m hm
    let e₁ := s.trans e
    have he₁ : (e₁.symm 0 : ℕ) = m := by
      have happ : e₁ ⟨m, Nat.lt_of_succ_lt hm⟩ = 0 := by
        change e (s ⟨m, Nat.lt_of_succ_lt hm⟩) = 0
        rw [adjSwap_apply_left]
        have hsymm : (⟨m + 1, hm⟩ : Fin (n + 1)) = e.symm 0 := Fin.ext hk.symm
        rw [hsymm, e.apply_symm_apply]
      have h0 : e₁.symm 0 = ⟨m, Nat.lt_of_succ_lt hm⟩ :=
        e₁.injective (by rw [e₁.apply_symm_apply, happ])
      exact congrArg Fin.val h0
    have hs_e₁ : s.trans e₁ = e := by
      rw [← Equiv.trans_assoc, adjSwap_self_trans, Equiv.refl_trans]
    rw [← hs_e₁]
    exact GenPerm.trans (genPerm_adjSwap m hm) (genPerm_of_symm_zero ih_n m e₁ he₁)

private lemma swap01_succ_succ {r : ℕ} (k : Fin r) :
    Equiv.swap (0 : Fin (r + 2)) 1 k.succ.succ = k.succ.succ :=
  Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by intro h; simp [Fin.ext_iff] at h)

theorem genPerm_all : ∀ {n : ℕ} (e : Fin n ≃ Fin n), GenPerm e
  | 0, e => by
    have he : e = Equiv.refl (Fin 0) := Equiv.ext fun i ↦ i.elim0
    rw [he]; exact GenPerm.refl
  | _ + 1, e => genPerm_of_symm_zero genPerm_all (e.symm 0 : ℕ) e rfl

end PermGenerators

/-! ### 3. Underlying Colored Operad and Functoriality -/

section UnderlyingOperad

/-- Iterated object tensor `v 0 ⊗ ⋯ ⊗ v (n - 1)` in a monoidal category `D`. -/
abbrev finTensorObj {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] :
    ∀ {n : ℕ}, (Fin n → D) → D
  | 0, _ => 𝟙_ D
  | _ + 1, v => v 0 ⊗ finTensorObj (v ∘ Fin.succ)

/-- Iterated morphism tensor `g 0 ⊗ₘ ⋯ ⊗ₘ g (n - 1)` in a monoidal category `D`. -/
abbrev finTensorHom {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] :
    ∀ {n : ℕ} {u₁ v₁ : Fin n → D}, (∀ i : Fin n, u₁ i ⟶ v₁ i) → (finTensorObj u₁ ⟶ finTensorObj v₁)
  | 0, _, _, _ => 𝟙 (𝟙_ D)
  | _ + 1, _, _, g => g 0 ⊗ₘ finTensorHom (fun i ↦ g i.succ)

@[simp]
theorem finTensorHom_id {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] :
    ∀ {n : ℕ} (v : Fin n → D), finTensorHom (fun i ↦ 𝟙 (v i)) = 𝟙 (finTensorObj v)
  | 0, _ => rfl
  | _ + 1, v => by
    change 𝟙 (v 0) ⊗ₘ finTensorHom (fun i ↦ 𝟙 ((v ∘ Fin.succ) i)) = 𝟙 (v 0 ⊗ _)
    rw [finTensorHom_id (v ∘ Fin.succ), MonoidalCategory.id_tensorHom_id]

theorem finTensorHom_comp {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] :
    ∀ {n : ℕ} {v₁ v₂ v₃ : Fin n → D} (g₁ : ∀ i, v₁ i ⟶ v₂ i) (g₂ : ∀ i, v₂ i ⟶ v₃ i),
      finTensorHom (fun i ↦ g₁ i ≫ g₂ i) = finTensorHom g₁ ≫ finTensorHom g₂
  | 0, _, _, _, _, _ => (Category.id_comp _).symm
  | _ + 1, _, _, _, g₁, g₂ => by
    change (g₁ 0 ≫ g₂ 0) ⊗ₘ finTensorHom (fun i ↦ g₁ i.succ ≫ g₂ i.succ) = _
    rw [finTensorHom_comp (fun i ↦ g₁ i.succ) (fun i ↦ g₂ i.succ),
      MonoidalCategory.tensorHom_comp_tensorHom]

theorem finTensorHom_eqToHom {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    {n : ℕ} {u₁ v₁ : Fin n → D} (h : ∀ i, u₁ i = v₁ i) :
    finTensorHom (fun i ↦ eqToHom (h i)) = eqToHom (congrArg finTensorObj (funext h)) := by
  have hfun := funext h; subst hfun; simp

lemma eqToHom_tensorHom_strict {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    {A A' B B' : D} (hA : A = A') (hB : B = B') :
    eqToHom hA ⊗ₘ eqToHom hB = eqToHom (congrArg₂ (· ⊗ ·) hA hB) := by
  subst hA; subst hB; simp

lemma tensorHom_eqToHom_conj {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : D}
    (p₁ : A₁ = A₂) (f : A₂ ⟶ B₁) (q₁ : B₁ = B₂)
    (p₂ : C₁ = C₂) (g : C₂ ⟶ D₁) (q₂ : D₁ = D₂) :
    (eqToHom p₁ ≫ f ≫ eqToHom q₁) ⊗ₘ (eqToHom p₂ ≫ g ≫ eqToHom q₂) =
      eqToHom (congrArg₂ (· ⊗ ·) p₁ p₂) ≫ (f ⊗ₘ g) ≫
        eqToHom (congrArg₂ (· ⊗ ·) q₁ q₂) := by
  subst p₁; subst q₁; subst p₂; subst q₂; simp

lemma left_tensorHom_eqToHom_conj {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    {A B C₁ C₂ D₁ D₂ : D} (f : A ⟶ B) (p₂ : C₁ = C₂) (g : C₂ ⟶ D₁) (q₂ : D₁ = D₂) :
    f ⊗ₘ (eqToHom p₂ ≫ g ≫ eqToHom q₂) =
      eqToHom (congrArg (A ⊗ ·) p₂) ≫ (f ⊗ₘ g) ≫ eqToHom (congrArg (B ⊗ ·) q₂) := by
  subst p₂; subst q₂; simp

lemma strict_assoc_hom_eq {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] (X Y Z : D) :
    (α_ X Y Z).hom = eqToHom (MonoidalCategory.Strict.tensorObj_assoc X Y Z) :=
  congrArg Iso.hom (MonoidalCategory.Strict.associator_eqToIso X Y Z)

lemma strict_lunit_hom_eq {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] (X : D) :
    (λ_ X).hom = eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj X) :=
  congrArg Iso.hom (MonoidalCategory.Strict.leftUnitor_eqToIso X)

lemma strict_runit_hom_eq {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] (X : D) :
    (ρ_ X).hom = eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit X) :=
  congrArg Iso.hom (MonoidalCategory.Strict.rightUnitor_eqToIso X)

lemma strict_tensorHom_unit_right {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] {X Y : D} (f : X ⟶ Y) :
    f ⊗ₘ 𝟙 (𝟙_ D) = eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit X) ≫ f ≫
      eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit Y).symm := by
  rw [tensorHom_id, ← cancel_mono (eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit Y)),
    Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← strict_runit_hom_eq, ← strict_runit_hom_eq, MonoidalCategory.rightUnitor_naturality]

lemma strict_unit_left_tensorHom {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] {X Y : D} (f : X ⟶ Y) :
    𝟙 (𝟙_ D) ⊗ₘ f = eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj X) ≫ f ≫
      eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj Y).symm := by
  rw [id_tensorHom, ← cancel_mono (eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj Y)),
    Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← strict_lunit_hom_eq, ← strict_lunit_hom_eq, MonoidalCategory.leftUnitor_naturality]

lemma strict_tensorHom_assoc {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] {X₁ Y₁ X₂ Y₂ X₃ Y₃ : D}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    (f₁ ⊗ₘ f₂) ⊗ₘ f₃ = eqToHom (MonoidalCategory.Strict.tensorObj_assoc X₁ X₂ X₃) ≫
      (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ eqToHom (MonoidalCategory.Strict.tensorObj_assoc Y₁ Y₂ Y₃).symm := by
  rw [← cancel_mono (eqToHom (MonoidalCategory.Strict.tensorObj_assoc Y₁ Y₂ Y₃)),
    Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← strict_assoc_hom_eq, ← strict_assoc_hom_eq, MonoidalCategory.associator_naturality]

/-- Canonical evaluation functor `FreeSymMonCat D.Carrier ⥤ D.Carrier` extending `id`. -/
abbrev evalFunctor (D : StrictSymMonCat.{v, u}) : FreeSymMonCat D.Carrier ⥤ D.Carrier :=
  FreeSymMonCat.liftStrict id

theorem evalFunctor_ofFn (D : StrictSymMonCat.{v, u}) :
    ∀ {n : ℕ} (v : Fin n → D.Carrier),
      (evalFunctor D).obj (FreeSymMonCat.ofFn v) = finTensorObj v
  | 0, v => by rw [FreeSymMonCat.ofFn_zero, FreeSymMonCat.liftFunctor_obj_unit]
  | _ + 1, v => by
    rw [FreeSymMonCat.ofFn_succ, FreeSymMonCat.liftFunctor_obj_tensor,
      FreeSymMonCat.liftStrict_obj_of, evalFunctor_ofFn D (v ∘ Fin.succ)]; rfl

theorem evalFunctor_profileTensor (D : StrictSymMonCat.{v, u}) :
    ∀ {n : ℕ} (ys : Fin n → FreeSymMonCat D.Carrier),
      (evalFunctor D).obj (FreeSymMonCat.profileTensor ys) =
        finTensorObj (fun i ↦ (evalFunctor D).obj (ys i))
  | 0, _ => FreeSymMonCat.liftFunctor_obj_unit id
  | _ + 1, ys => by
    rw [FreeSymMonCat.profileTensor_succ, FreeSymMonCat.liftFunctor_obj_tensor,
      evalFunctor_profileTensor D (ys ∘ Fin.succ)]; rfl

theorem evalFunctor_profileTensorHom (D : StrictSymMonCat.{v, u}) :
    ∀ {n : ℕ} {ys' ys : Fin n → FreeSymMonCat D.Carrier} (τ : ∀ i, ys' i ⟶ ys i),
      (evalFunctor D).map (FreeSymMonCat.profileTensorHom τ) =
        eqToHom (evalFunctor_profileTensor D ys') ≫
          finTensorHom (fun i ↦ (evalFunctor D).map (τ i)) ≫
          eqToHom (evalFunctor_profileTensor D ys).symm
  | 0, ys', ys, _ => by
    have h0 : ys' = ys := Subsingleton.elim _ _
    subst h0
    change (evalFunctor D).map (𝟙 _) = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    rw [Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  | _ + 1, ys', ys, τ => by
    change (evalFunctor D).map (τ 0 ⊗ₘ FreeSymMonCat.profileTensorHom (fun i ↦ τ i.succ)) =
      eqToHom _ ≫ ((evalFunctor D).map (τ 0) ⊗ₘ
        finTensorHom (fun i ↦ (evalFunctor D).map (τ i.succ))) ≫ eqToHom _
    rw [Functor.StrictMonoidal.map_tensor_eq (evalFunctor D),
      evalFunctor_profileTensorHom D (fun i ↦ τ i.succ),
      left_tensorHom_eqToHom_conj]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

lemma hom_congr_idx {D : Type u} [Category.{v} D] {α : Type*} {u₁ v₁ : α → D}
    (g : ∀ x, u₁ x ⟶ v₁ x) {x y : α} (h : x = y) :
    g x ≫ eqToHom (congrArg v₁ h) = eqToHom (congrArg u₁ h) ≫ g y := by
  subst h; simp

lemma flatten_hom_congr {D : Type u} [Category.{v} D] {n : ℕ} {m : Fin n → ℕ}
    {u₁ v₁ : ∀ i : Fin n, Fin (m i) → D}
    (g : ∀ (i : Fin n) (j : Fin (m i)), u₁ i j ⟶ v₁ i j)
    {p₁ p₂ : Σ i : Fin n, Fin (m i)} (hp : p₁ = p₂)
    (eu : u₁ p₁.1 p₁.2 = u₁ p₂.1 p₂.2) (ev : v₁ p₁.1 p₁.2 = v₁ p₂.1 p₂.2) :
    g p₁.1 p₁.2 ≫ eqToHom ev = eqToHom eu ≫ g p₂.1 p₂.2 := by
  subst hp; simp

lemma finTensorObj_cast {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (u₁ : Fin n₂ → D) :
    finTensorObj (fun i : Fin n₁ ↦ u₁ (Fin.cast h i)) = finTensorObj u₁ := by
  subst h; rfl

lemma finTensorHom_cast {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) {u₁ v₁ : Fin n₂ → D} (g : ∀ k, u₁ k ⟶ v₁ k) :
    finTensorHom (fun i : Fin n₁ ↦ g (Fin.cast h i)) =
      eqToHom (finTensorObj_cast h u₁) ≫ finTensorHom g ≫
        eqToHom (finTensorObj_cast h v₁).symm := by
  subst h; simp

lemma finTensorHom_congr {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D] :
    ∀ {n : ℕ} {u₁ u₂ v₁ v₂ : Fin n → D} (hu : ∀ i, u₁ i = u₂ i) (hv : ∀ i, v₁ i = v₂ i)
      (g₁ : ∀ i, u₁ i ⟶ v₁ i) (g₂ : ∀ i, u₂ i ⟶ v₂ i)
      (_ : ∀ i, g₁ i ≫ eqToHom (hv i) = eqToHom (hu i) ≫ g₂ i),
      finTensorHom g₁ = eqToHom (congrArg finTensorObj (funext hu)) ≫ finTensorHom g₂ ≫
        eqToHom (congrArg finTensorObj (funext hv)).symm
  | 0, _, _, _, _, _, _, _, _, _ => by
    change 𝟙 (𝟙_ D) = eqToHom _ ≫ 𝟙 (𝟙_ D) ≫ eqToHom _
    simp
  | _ + 1, _, _, _, _, hu, hv, g₁, g₂, hg => by
    have h0 : g₁ 0 = eqToHom (hu 0) ≫ g₂ 0 ≫ eqToHom (hv 0).symm := by
      simpa using hg 0 =≫ eqToHom (hv 0).symm
    change g₁ 0 ⊗ₘ finTensorHom (fun i ↦ g₁ i.succ) = _
    rw [h0, finTensorHom_congr (fun i ↦ hu i.succ) (fun i ↦ hv i.succ)
      (fun i ↦ g₁ i.succ) (fun i ↦ g₂ i.succ) (fun i ↦ hg i.succ),
      tensorHom_eqToHom_conj]

theorem finTensorObj_add_split {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] :
    ∀ {a b : ℕ} (f : Fin (a + b) → D),
      finTensorObj f = finTensorObj (fun i : Fin a ↦ f (Fin.castAdd b i)) ⊗
        finTensorObj (fun j : Fin b ↦ f (Fin.natAdd a j))
  | 0, b, f => by
    change finTensorObj f = 𝟙_ D ⊗ finTensorObj (fun j : Fin b ↦ f (Fin.natAdd 0 j))
    rw [MonoidalCategory.Strict.tensorUnit_tensorObj,
      ← finTensorObj_cast (Nat.zero_add b) (fun j : Fin b ↦ f (Fin.natAdd 0 j))]
    congr 1; funext k; congr 1; ext; simp
  | a + 1, b, f => by
    let h : a + b + 1 = a + 1 + b := (Nat.succ_add a b).symm
    let f' : Fin (a + b + 1) → D := fun k ↦ f (Fin.cast h k)
    have hf : f = fun k ↦ f' (Fin.cast h.symm k) := by funext k; simp [f']
    have hr : (fun j : Fin b ↦ (f' ∘ Fin.succ) (Fin.natAdd a j)) =
        fun j : Fin b ↦ f (Fin.natAdd (a + 1) j) :=
      funext fun j ↦ congrArg f (Fin.ext (by dsimp; omega))
    calc finTensorObj f
        = finTensorObj f' := by conv_lhs => rw [hf]; exact finTensorObj_cast h.symm f'
      _ = f 0 ⊗ finTensorObj (f' ∘ Fin.succ) := rfl
      _ = f 0 ⊗ (finTensorObj (fun i : Fin a ↦ f (Fin.castAdd b i.succ)) ⊗
            finTensorObj (fun j : Fin b ↦ f (Fin.natAdd (a + 1) j))) := by
          rw [finTensorObj_add_split (f' ∘ Fin.succ), hr]; rfl
      _ = (f 0 ⊗ finTensorObj (fun i : Fin a ↦ f (Fin.castAdd b i.succ))) ⊗
            finTensorObj (fun j : Fin b ↦ f (Fin.natAdd (a + 1) j)) :=
          (MonoidalCategory.Strict.tensorObj_assoc _ _ _).symm

theorem finTensorHom_add_split {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] :
    ∀ {a b : ℕ} {u₁ v₁ : Fin (a + b) → D} (g : ∀ k, u₁ k ⟶ v₁ k),
      finTensorHom g = eqToHom (finTensorObj_add_split u₁) ≫
        (finTensorHom (fun i : Fin a ↦ g (Fin.castAdd b i)) ⊗ₘ
          finTensorHom (fun j : Fin b ↦ g (Fin.natAdd a j))) ≫
        eqToHom (finTensorObj_add_split v₁).symm
  | 0, b, u₁, v₁, g => by
    change finTensorHom g = eqToHom _ ≫ (𝟙 (𝟙_ D) ⊗ₘ finTensorHom _) ≫ eqToHom _
    rw [strict_unit_left_tensorHom]
    have hidx : ∀ k : Fin (0 + b), k = Fin.natAdd 0 (Fin.cast (Nat.zero_add b) k) :=
      fun k ↦ Fin.ext (Nat.zero_add k.1).symm
    rw [finTensorHom_congr (fun k ↦ congrArg u₁ (hidx k)) (fun k ↦ congrArg v₁ (hidx k))
        g (fun k ↦ g (Fin.natAdd 0 (Fin.cast (Nat.zero_add b) k)))
        (fun k ↦ hom_congr_idx g (hidx k)),
      finTensorHom_cast (Nat.zero_add b) (fun j : Fin b ↦ g (Fin.natAdd 0 j))]
    simp
  | a + 1, b, u₁, v₁, g => by
    let h : a + b + 1 = a + 1 + b := (Nat.succ_add a b).symm
    let u' : Fin (a + b + 1) → D := fun k ↦ u₁ (Fin.cast h k)
    let v' : Fin (a + b + 1) → D := fun k ↦ v₁ (Fin.cast h k)
    let g' : ∀ k, u' k ⟶ v' k := fun k ↦ g (Fin.cast h k)
    have hcast_k : ∀ k : Fin (a + 1 + b), k = Fin.cast h (Fin.cast h.symm k) :=
      fun k ↦ Fin.ext rfl
    have hg_eq : finTensorHom g =
        eqToHom ((congrArg finTensorObj (funext fun k ↦ congrArg u₁ (hcast_k k))).trans
            (finTensorObj_cast h.symm u')) ≫
          (g' 0 ⊗ₘ finTensorHom (fun k : Fin (a + b) ↦ g' k.succ)) ≫
          eqToHom ((congrArg finTensorObj (funext fun k ↦ congrArg v₁ (hcast_k k))).trans
            (finTensorObj_cast h.symm v')).symm := by
      rw [finTensorHom_congr (fun k ↦ congrArg u₁ (hcast_k k))
        (fun k ↦ congrArg v₁ (hcast_k k)) g (fun k ↦ g' (Fin.cast h.symm k))
        (fun k ↦ hom_congr_idx g (hcast_k k)), finTensorHom_cast h.symm g']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [hg_eq, finTensorHom_add_split (u₁ := u' ∘ Fin.succ) (v₁ := v' ∘ Fin.succ)
      (fun k ↦ g' k.succ)]
    have hidx : ∀ j : Fin b, Fin.cast h (Fin.natAdd a j).succ = Fin.natAdd (a + 1) j :=
      fun j ↦ Fin.ext (by dsimp; omega)
    have h0_idx : Fin.cast h (0 : Fin (a + b + 1)) = Fin.castAdd b (0 : Fin (a + 1)) :=
      Fin.ext rfl
    have h0_eq : g' 0 = eqToHom (congrArg u₁ h0_idx) ≫ g (Fin.castAdd b 0) ≫
        eqToHom (congrArg v₁ h0_idx).symm := by
      have h0 := hom_congr_idx g h0_idx =≫ eqToHom (congrArg v₁ h0_idx).symm
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h0
      exact h0
    rw [finTensorHom_congr (fun j ↦ congrArg u₁ (hidx j)) (fun j ↦ congrArg v₁ (hidx j))
      (fun j ↦ g' (Fin.natAdd a j).succ) (fun j ↦ g (Fin.natAdd (a + 1) j))
      (fun j ↦ hom_congr_idx g (hidx j)),
      left_tensorHom_eqToHom_conj,
      show (fun i : Fin a ↦ g' (Fin.castAdd b i).succ) =
        fun i : Fin a ↦ g (Fin.castAdd b i.succ) from rfl]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [h0_eq, left_tensorHom_eqToHom_conj, tensorHom_eqToHom_conj]
    change _ = eqToHom _ ≫
      ((g (Fin.castAdd b 0) ⊗ₘ finTensorHom (fun i : Fin a ↦ g (Fin.castAdd b i.succ))) ⊗ₘ
        finTensorHom (fun j : Fin b ↦ g (Fin.natAdd (a + 1) j))) ≫ eqToHom _
    rw [strict_tensorHom_assoc]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

theorem finTensorObj_flatten {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] :
    ∀ {n : ℕ} {m : Fin n → ℕ} (u₁ : ∀ i : Fin n, Fin (m i) → D),
      finTensorObj (FreeSymMonCat.flattenColors u₁) =
        finTensorObj (fun i ↦ finTensorObj (u₁ i))
  | 0, _, _ => rfl
  | _ + 1, m, u₁ => by
    rw [finTensorObj_add_split (a := m 0) (b := FreeSymMonCat.finSum (m ∘ Fin.succ))]
    change finTensorObj (fun i : Fin (m 0) ↦ FreeSymMonCat.flattenColors u₁ (Fin.castAdd _ i)) ⊗
        finTensorObj (fun j ↦ FreeSymMonCat.flattenColors u₁ (Fin.natAdd (m 0) j)) =
      finTensorObj (u₁ 0) ⊗ finTensorObj (fun i' ↦ finTensorObj (u₁ i'.succ))
    congr 1
    · congr 1; funext i
      dsimp [FreeSymMonCat.flattenColors, FreeSymMonCat.splitIdx]
      rw [Fin.addCases_left]
    · refine (congrArg finTensorObj ?_).trans
        (finTensorObj_flatten (m := m ∘ Fin.succ) (fun i' ↦ u₁ i'.succ))
      funext q; dsimp [FreeSymMonCat.flattenColors, FreeSymMonCat.splitIdx]
      rw [Fin.addCases_right]

theorem finTensorHom_flatten {D : Type u} [Category.{v} D] [MonoidalCategory.{v} D]
    [MonoidalCategory.Strict D] :
    ∀ {n : ℕ} {m : Fin n → ℕ} {u₁ v₁ : ∀ i : Fin n, Fin (m i) → D}
      (g : ∀ (i : Fin n) (j : Fin (m i)), u₁ i j ⟶ v₁ i j),
      finTensorHom (fun p ↦ g (FreeSymMonCat.splitIdx m p).1 (FreeSymMonCat.splitIdx m p).2) =
        eqToHom (finTensorObj_flatten u₁) ≫
          finTensorHom (fun i ↦ finTensorHom (g i)) ≫
          eqToHom (finTensorObj_flatten v₁).symm
  | 0, _, _, _, _ => by
    change 𝟙 (𝟙_ D) = eqToHom _ ≫ 𝟙 (𝟙_ D) ≫ eqToHom _
    simp
  | _ + 1, m, u₁, v₁, g => by
    let gFlat : ∀ p : Fin (m 0 + FreeSymMonCat.finSum (m ∘ Fin.succ)),
        FreeSymMonCat.flattenColors u₁ p ⟶ FreeSymMonCat.flattenColors v₁ p :=
      fun p ↦ g (FreeSymMonCat.splitIdx m p).1 (FreeSymMonCat.splitIdx m p).2
    change finTensorHom gFlat = _
    rw [finTensorHom_add_split gFlat]
    have hleft_u : ∀ i : Fin (m 0),
        FreeSymMonCat.flattenColors u₁ (Fin.castAdd _ i) = u₁ 0 i :=
      FreeSymMonCat.flattenColors_castAdd u₁
    have hleft_v : ∀ i : Fin (m 0),
        FreeSymMonCat.flattenColors v₁ (Fin.castAdd _ i) = v₁ 0 i :=
      FreeSymMonCat.flattenColors_castAdd v₁
    have hleft : finTensorHom (fun i : Fin (m 0) ↦ gFlat (Fin.castAdd _ i)) =
        eqToHom (congrArg finTensorObj (funext hleft_u)) ≫ finTensorHom (g 0) ≫
          eqToHom (congrArg finTensorObj (funext hleft_v)).symm :=
      finTensorHom_congr hleft_u hleft_v _ _ fun i ↦
        flatten_hom_congr (p₁ := FreeSymMonCat.splitIdx m (Fin.castAdd _ i))
          (p₂ := ⟨0, i⟩) g (FreeSymMonCat.splitIdx_castAdd m i) (hleft_u i) (hleft_v i)
    have hright_u : ∀ q : Fin (FreeSymMonCat.finSum (m ∘ Fin.succ)),
        FreeSymMonCat.flattenColors u₁ (Fin.natAdd (m 0) q) =
          FreeSymMonCat.flattenColors (fun i' ↦ u₁ i'.succ) q :=
      FreeSymMonCat.flattenColors_natAdd u₁
    have hright_v : ∀ q : Fin (FreeSymMonCat.finSum (m ∘ Fin.succ)),
        FreeSymMonCat.flattenColors v₁ (Fin.natAdd (m 0) q) =
          FreeSymMonCat.flattenColors (fun i' ↦ v₁ i'.succ) q :=
      FreeSymMonCat.flattenColors_natAdd v₁
    have hright : finTensorHom (fun q ↦ gFlat (Fin.natAdd (m 0) q)) =
        eqToHom (congrArg finTensorObj (funext hright_u)) ≫
          finTensorHom (fun q ↦
            g (FreeSymMonCat.splitIdx (m ∘ Fin.succ) q).1.succ
              (FreeSymMonCat.splitIdx (m ∘ Fin.succ) q).2) ≫
          eqToHom (congrArg finTensorObj (funext hright_v)).symm :=
      finTensorHom_congr hright_u hright_v _ _ fun q ↦
        flatten_hom_congr (p₁ := FreeSymMonCat.splitIdx m (Fin.natAdd (m 0) q))
          (p₂ := ⟨(FreeSymMonCat.splitIdx (m ∘ Fin.succ) q).1.succ,
            (FreeSymMonCat.splitIdx (m ∘ Fin.succ) q).2⟩)
          g (FreeSymMonCat.splitIdx_natAdd m q) (hright_u q) (hright_v q)
    rw [hleft, hright, finTensorHom_flatten (m := m ∘ Fin.succ) (fun i' ↦ g i'.succ)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [tensorHom_eqToHom_conj]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma profilePerm_finConsZeroEquiv_raw {C : Type u} {n : ℕ}
    (ys : Fin (n + 1) → FreeSymMonCat C) (d : Fin n ≃ Fin n) :
    FreeSymMonCat.profilePerm ys (finConsZeroEquiv d) =
      ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d := by
  apply FreeSymMonCat.hom_ext; intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d)).surjective k
  refine Fin.cases
    (motive := fun i ↦ ∀ j : Fin ((ys ∘ finConsZeroEquiv d) i).toList.length,
      (FreeSymMonCat.profilePerm ys (finConsZeroEquiv d)).toEquiv
        (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨i, j⟩) =
      (ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d).toEquiv
        (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨i, j⟩))
    (fun j ↦ by
      apply Fin.ext
      have h0 : ((FreeSymMonCat.profilePerm ys (finConsZeroEquiv d)).toEquiv
          (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨0, j⟩) : ℕ) = (j : ℕ) := by
        have hfl := congrArg Fin.val
          (FreeSymMonCat.profilePerm_toEquiv_flatten ys (finConsZeroEquiv d) 0 j)
        rw [FreeSymMonCat.profileFlattenIdx_def, FreeSymMonCat.profileFlattenIdx_def] at hfl
        dsimp only [Function.comp, finConsZeroEquiv, Equiv.coe_fn_mk, Fin.cases_zero] at hfl
        exact hfl.trans ((congrArg Fin.val (FreeSymMonCat.profileSigmaEquiv_zero_left ys j)).trans
          rfl)
      let x₀ : Fin (ys 0 ⊗ FreeSymMonCat.profileTensor ((ys ∘ Fin.succ) ∘ d)).toList.length :=
        Fin.cast (FreeSymMonCat.tensorObj_length _ _).symm (Fin.castAdd _ j)
      have hx₀ : FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨0, j⟩ = x₀ := by
        apply Fin.ext
        exact (congrArg Fin.val
          (FreeSymMonCat.profileSigmaEquiv_zero_left (ys ∘ finConsZeroEquiv d) j)).trans rfl
      have hR : ((ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d).toEquiv
          (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨0, j⟩) : ℕ) = (j : ℕ) :=
        (congrArg (fun t ↦ ((ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d).toEquiv t : ℕ))
          hx₀).trans
          ((congrArg Fin.val (FreeSymMonCat.toEquiv_whiskerLeft_castAdd (ys 0)
            (FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d) j)).trans rfl)
      exact h0.trans hR.symm)
    (fun i' j ↦ by
      apply Fin.ext
      have hs : ((FreeSymMonCat.profilePerm ys (finConsZeroEquiv d)).toEquiv
          (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨i'.succ, j⟩) : ℕ) =
          (ys 0).toList.length +
            (FreeSymMonCat.profileSigmaEquiv (ys ∘ Fin.succ) ⟨d i', j⟩ : ℕ) := by
        have hfl := congrArg Fin.val
          (FreeSymMonCat.profilePerm_toEquiv_flatten ys (finConsZeroEquiv d) i'.succ j)
        rw [FreeSymMonCat.profileFlattenIdx_def, FreeSymMonCat.profileFlattenIdx_def] at hfl
        dsimp only [Function.comp, finConsZeroEquiv, Equiv.coe_fn_mk, Fin.cases_succ] at hfl
        exact hfl.trans ((congrArg Fin.val
          (FreeSymMonCat.profileSigmaEquiv_succ_left ys (d i') j)).trans (by simp))
      let q := FreeSymMonCat.profileSigmaEquiv ((ys ∘ Fin.succ) ∘ d) ⟨i', j⟩
      let xₛ : Fin (ys 0 ⊗ FreeSymMonCat.profileTensor ((ys ∘ Fin.succ) ∘ d)).toList.length :=
        Fin.cast (FreeSymMonCat.tensorObj_length _ _).symm (Fin.natAdd (ys 0).toList.length q)
      have hxₛ : FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨i'.succ, j⟩ = xₛ := by
        apply Fin.ext
        exact (congrArg Fin.val
          (FreeSymMonCat.profileSigmaEquiv_succ_left (ys ∘ finConsZeroEquiv d) i' j)).trans
          (by simp [xₛ]; rfl)
      have hR : ((ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d).toEquiv
          (FreeSymMonCat.profileSigmaEquiv (ys ∘ finConsZeroEquiv d) ⟨i'.succ, j⟩) : ℕ) =
          (ys 0).toList.length +
            (FreeSymMonCat.profileSigmaEquiv (ys ∘ Fin.succ) ⟨d i', j⟩ : ℕ) := by
        refine (congrArg (fun t ↦
          ((ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d).toEquiv t : ℕ)) hxₛ).trans ?_
        refine (congrArg Fin.val (FreeSymMonCat.toEquiv_whiskerLeft_natAdd (ys 0)
          (FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d) q)).trans ?_
        simp only [Fin.val_cast, Fin.val_natAdd]
        exact congrArg ((ys 0).toList.length + ·)
          (congrArg Fin.val (FreeSymMonCat.profilePerm_toEquiv_flatten (ys ∘ Fin.succ) d i' j))
      exact hs.trans hR.symm)
    i j

theorem profilePerm_finConsZeroEquiv {C : Type u} {n : ℕ}
    (ys : Fin (n + 1) → FreeSymMonCat C) (d : Fin n ≃ Fin n) :
    FreeSymMonCat.profilePerm ys (finConsZeroEquiv d) =
      eqToHom (FreeSymMonCat.profileTensor_succ (ys ∘ finConsZeroEquiv d)) ≫
        (ys 0 ◁ FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d) ≫
        eqToHom (FreeSymMonCat.profileTensor_succ ys).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact profilePerm_finConsZeroEquiv_raw ys d

lemma profilePerm_swap01_aux {C : Type u} {r : ℕ} (ys : Fin (r + 2) → FreeSymMonCat C) :
    FreeSymMonCat.profileTensor (ys ∘ Equiv.swap (0 : Fin (r + 2)) 1) =
      (ys 1 ⊗ ys 0) ⊗ FreeSymMonCat.profileTensor (fun k : Fin r ↦ ys k.succ.succ) := by
  change (ys ∘ Equiv.swap 0 1) 0 ⊗ ((ys ∘ Equiv.swap 0 1) 1 ⊗
      FreeSymMonCat.profileTensor (fun k : Fin r ↦ (ys ∘ Equiv.swap 0 1) k.succ.succ)) =
    (ys 1 ⊗ ys 0) ⊗ FreeSymMonCat.profileTensor (fun k : Fin r ↦ ys k.succ.succ)
  have htail : (fun k : Fin r ↦ (ys ∘ Equiv.swap 0 1) k.succ.succ) =
      fun k : Fin r ↦ ys k.succ.succ := by
    funext k; dsimp [Function.comp]; rw [swap01_succ_succ]
  rw [show (ys ∘ Equiv.swap 0 1) 0 = ys 1 by simp,
    show (ys ∘ Equiv.swap 0 1) 1 = ys 0 by simp, htail]
  exact (MonoidalCategory.Strict.tensorObj_assoc (ys 1) (ys 0) _).symm

theorem profilePerm_swap01 {C : Type u} {r : ℕ}
    (ys : Fin (r + 2) → FreeSymMonCat C) :
    FreeSymMonCat.profilePerm ys (Equiv.swap (0 : Fin (r + 2)) 1) =
      eqToHom (profilePerm_swap01_aux ys) ≫
        ((β_ (ys 1) (ys 0)).hom ▷
          FreeSymMonCat.profileTensor (fun k : Fin r ↦ ys k.succ.succ)) ≫
        eqToHom (show (ys 0 ⊗ ys 1) ⊗
            FreeSymMonCat.profileTensor (fun k : Fin r ↦ ys k.succ.succ) =
          FreeSymMonCat.profileTensor ys from
          MonoidalCategory.Strict.tensorObj_assoc (ys 0) (ys 1) _) := by
  let e : Fin (r + 2) ≃ Fin (r + 2) := Equiv.swap 0 1
  have htail : (fun k : Fin r ↦ (ys ∘ e) k.succ.succ) = fun k : Fin r ↦ ys k.succ.succ := by
    funext k; dsimp [e, Function.comp]; rw [swap01_succ_succ]
  apply FreeSymMonCat.hom_ext; intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := (FreeSymMonCat.profileSigmaEquiv (ys ∘ e)).surjective k
  apply Fin.ext
  have hLHS : ((FreeSymMonCat.profilePerm ys e).toEquiv
      (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨i, j⟩) : ℕ) =
    (FreeSymMonCat.profileSigmaEquiv ys ⟨e i, j⟩ : ℕ) :=
    congrArg Fin.val (FreeSymMonCat.profilePerm_toEquiv_flatten ys e i j)
  rw [hLHS]
  simp only [FreeSymMonCat.toEquiv_comp, Equiv.trans_apply, FreeSymMonCat.eqToHom_toEquiv_val]
  let W := FreeSymMonCat.profileTensor (fun k : Fin r ↦ ys k.succ.succ)
  let eqL : FreeSymMonCat.profileTensor (ys ∘ e) ⟶ (ys 1 ⊗ ys 0) ⊗ W :=
    eqToHom (profilePerm_swap01_aux ys)
  refine Fin.cases
    (motive := fun i ↦ ∀ j : Fin ((ys ∘ e) i).toList.length,
      (FreeSymMonCat.profileSigmaEquiv ys ⟨e i, j⟩ : ℕ) =
        (((β_ (ys 1) (ys 0)).hom ▷ W).toEquiv
          (eqL.toEquiv (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨i, j⟩)) : ℕ))
    (fun j ↦ by
      have he0 : e 0 = (0 : Fin (r + 1)).succ := Equiv.swap_apply_left 0 1
      let j₁ : Fin (ys 1).toList.length := Fin.cast (by simp [e]) j
      have hL0 : (FreeSymMonCat.profileSigmaEquiv ys ⟨e 0, j⟩ : ℕ) =
          (ys 0).toList.length + (j : ℕ) := by
        let j₁' : Fin (ys (0 : Fin (r + 1)).succ).toList.length := j₁
        have hsig : (⟨e 0, j⟩ : Σ i, Fin (ys i).toList.length) =
            ⟨(0 : Fin (r + 1)).succ, j₁'⟩ :=
          Sigma.ext he0 ((Fin.heq_ext_iff (by simp [e])).mpr rfl)
        rw [congrArg (fun p ↦ (FreeSymMonCat.profileSigmaEquiv ys p : ℕ)) hsig,
          FreeSymMonCat.profileSigmaEquiv_succ_left, Fin.val_cast, Fin.val_natAdd,
          FreeSymMonCat.profileSigmaEquiv_zero_left]
        rfl
      have hcast : eqL.toEquiv (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨0, j⟩) =
        Fin.cast (FreeSymMonCat.tensorObj_length (ys 1 ⊗ ys 0) W).symm
          (Fin.castAdd W.toList.length
            (Fin.cast (FreeSymMonCat.tensorObj_length (ys 1) (ys 0)).symm
              (Fin.castAdd (ys 0).toList.length j₁))) := by
        apply Fin.ext
        rw [FreeSymMonCat.eqToHom_toEquiv_val, FreeSymMonCat.profileSigmaEquiv_zero_left]
        rfl
      rw [hL0, hcast, FreeSymMonCat.toEquiv_whiskerRight_castAdd,
        FreeSymMonCat.toEquiv_braiding_hom_castAdd]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rfl)
    (fun i₁ ↦ Fin.cases
      (motive := fun i₁ ↦ ∀ j : Fin ((ys ∘ e) i₁.succ).toList.length,
        (FreeSymMonCat.profileSigmaEquiv ys ⟨e i₁.succ, j⟩ : ℕ) =
          (((β_ (ys 1) (ys 0)).hom ▷ W).toEquiv
            (eqL.toEquiv (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨i₁.succ, j⟩)) : ℕ))
      (fun j ↦ by
        have he1 : e (0 : Fin (r + 1)).succ = 0 := Equiv.swap_apply_right 0 1
        let j₀ : Fin (ys 0).toList.length := Fin.cast (by simp [e]) j
        have hL1 : (FreeSymMonCat.profileSigmaEquiv ys ⟨e (0 : Fin (r + 1)).succ, j⟩ : ℕ) =
            (j : ℕ) := by
          have hsig : (⟨e (0 : Fin (r + 1)).succ, j⟩ : Σ i, Fin (ys i).toList.length) = ⟨0, j₀⟩ :=
            Sigma.ext he1 ((Fin.heq_ext_iff (by simp [e])).mpr rfl)
          rw [congrArg (fun p ↦ (FreeSymMonCat.profileSigmaEquiv ys p : ℕ)) hsig,
            FreeSymMonCat.profileSigmaEquiv_zero_left]
          rfl
        have hcast :
            eqL.toEquiv (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨(0 : Fin (r + 1)).succ, j⟩) =
          Fin.cast (FreeSymMonCat.tensorObj_length (ys 1 ⊗ ys 0) W).symm
            (Fin.castAdd W.toList.length
              (Fin.cast (FreeSymMonCat.tensorObj_length (ys 1) (ys 0)).symm
                (Fin.natAdd (ys 1).toList.length j₀))) := by
          apply Fin.ext
          rw [FreeSymMonCat.eqToHom_toEquiv_val, FreeSymMonCat.profileSigmaEquiv_succ_left,
            Fin.val_cast, Fin.val_natAdd, FreeSymMonCat.profileSigmaEquiv_zero_left]
          have h0 : ((ys ∘ e) 0).toList.length = (ys 1).toList.length := by simp [e]
          rw [h0]
          simp only [Fin.val_cast]
          rfl
        rw [hL1, hcast, FreeSymMonCat.toEquiv_whiskerRight_castAdd,
          FreeSymMonCat.toEquiv_braiding_hom_natAdd]
        simp only [Fin.val_cast, Fin.val_castAdd]
        rfl)
      (fun k' j ↦ by
        have he2 : e k'.succ.succ = k'.succ.succ := swap01_succ_succ k'
        have hj_ty : (ys (e k'.succ.succ)).toList.length = (ys k'.succ.succ).toList.length := by
          rw [he2]
        let j' : Fin (ys k'.succ.succ).toList.length := Fin.cast hj_ty j
        have hL2 : (FreeSymMonCat.profileSigmaEquiv ys ⟨e k'.succ.succ, j⟩ : ℕ) =
            (FreeSymMonCat.profileSigmaEquiv ys ⟨k'.succ.succ, j'⟩ : ℕ) :=
          congrArg (fun p ↦ (FreeSymMonCat.profileSigmaEquiv ys p : ℕ))
            (Sigma.ext he2 ((Fin.heq_ext_iff hj_ty).mpr rfl))
        rw [hL2]
        let wIdx : Fin W.toList.length :=
          FreeSymMonCat.profileSigmaEquiv (fun t : Fin r ↦ ys t.succ.succ) ⟨k', j'⟩
        have hval_in : (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨k'.succ.succ, j⟩ : ℕ) =
            (ys 1).toList.length + ((ys 0).toList.length + (wIdx : ℕ)) := by
          rw [FreeSymMonCat.profileSigmaEquiv_succ_left, Fin.val_cast, Fin.val_natAdd,
            FreeSymMonCat.profileSigmaEquiv_succ_left, Fin.val_cast, Fin.val_natAdd]
          have h0 : ((ys ∘ e) 0).toList.length = (ys 1).toList.length := by simp [e]
          have h1 : (((ys ∘ e) ∘ Fin.succ) 0).toList.length = (ys 0).toList.length := by simp [e]
          rw [h0, h1]
          congr 2
        have hcast : eqL.toEquiv (FreeSymMonCat.profileSigmaEquiv (ys ∘ e) ⟨k'.succ.succ, j⟩) =
          Fin.cast (FreeSymMonCat.tensorObj_length (ys 1 ⊗ ys 0) W).symm
            (Fin.natAdd (ys 1 ⊗ ys 0).toList.length wIdx) := by
          apply Fin.ext
          rw [FreeSymMonCat.eqToHom_toEquiv_val]
          simp only [Fin.val_cast, Fin.val_natAdd, hval_in, FreeSymMonCat.tensorObj_length,
            Nat.add_assoc]
        rw [hcast, FreeSymMonCat.toEquiv_whiskerRight_natAdd]
        simp only [Fin.val_cast, Fin.val_natAdd, FreeSymMonCat.tensorObj_length,
          FreeSymMonCat.profileSigmaEquiv_succ_left]
        change (ys 0).toList.length + ((ys 1).toList.length + (wIdx : ℕ)) =
          (ys 0).toList.length + (ys 1).toList.length + (wIdx : ℕ)
        exact (Nat.add_assoc _ _ _).symm)
      i₁)
    i j

theorem evalFunctor_profilePerm (D : StrictSymMonCat.{v, u}) :
    ∀ {n' n : ℕ} (e : Fin n' ≃ Fin n) {c : Fin n → D.Carrier}
      (ys : Fin n → FreeSymMonCat D.Carrier)
      (φ : ∀ i : Fin n, (evalFunctor D).obj (ys i) ⟶ c i),
      (evalFunctor D).map (FreeSymMonCat.profilePerm ys e) ≫
          eqToHom (evalFunctor_profileTensor D ys) ≫ finTensorHom φ =
        eqToHom (evalFunctor_profileTensor D (ys ∘ e)) ≫
          finTensorHom (fun i' ↦ φ (e i')) ≫
          eqToHom (evalFunctor_ofFn D (c ∘ e)).symm ≫
          (evalFunctor D).map (FreeSymMonCat.ofFnPermHom c e) ≫
          eqToHom (evalFunctor_ofFn D c) := by
  intro n' n e
  have hn : n' = n := Fin.equiv_iff_eq.mp ⟨e⟩
  subst hn
  intro c ys φ
  have hgen := genPerm_all e
  induction hgen with
  | refl =>
    rw [FreeSymMonCat.profilePerm_refl, FreeSymMonCat.ofFnPermHom_refl]
    erw [(evalFunctor D).map_id, (evalFunctor D).map_id]
    change 𝟙 _ ≫ eqToHom _ ≫ finTensorHom φ =
      eqToHom _ ≫ finTensorHom φ ≫ eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    erw [Category.id_comp, Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
  | trans h₁ h₂ ih₁ ih₂ =>
    rename_i n₀ e₁ e₂
    rw [FreeSymMonCat.profilePerm_trans]
    erw [(evalFunctor D).map_comp]
    rw [Category.assoc, ih₂ (c := c) ys φ]
    simp only [← Category.assoc]
    have step1 := ih₁ (c := c ∘ e₂) (ys ∘ e₂) (fun i ↦ φ (e₂ i))
    simp only [← Category.assoc] at step1
    erw [step1]
    rw [FreeSymMonCat.ofFnPermHom_trans]
    erw [(evalFunctor D).map_comp]
    simp
  | liftZero h ih =>
    rename_i n₀ d
    rw [profilePerm_finConsZeroEquiv, FreeSymMonCat.ofFnPermHom_eq_profilePerm,
      profilePerm_finConsZeroEquiv]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
    erw [(evalFunctor D).map_comp, (evalFunctor D).map_comp]
    rw [eqToHom_map, eqToHom_map]
    erw [Functor.StrictMonoidal.map_whiskerLeft_eq (evalFunctor D),
      Functor.StrictMonoidal.map_whiskerLeft_eq (evalFunctor D)]
    repeat' erw [Category.assoc]
    repeat' erw [eqToHom_trans_assoc]
    have step := ih (c := c ∘ Fin.succ) (ys ∘ Fin.succ) (fun i ↦ φ i.succ)
    change eqToHom _ ≫ ((evalFunctor D).obj (ys 0) ◁
          (evalFunctor D).map (FreeSymMonCat.profilePerm (ys ∘ Fin.succ) d)) ≫
        eqToHom _ ≫ (φ 0 ⊗ₘ finTensorHom (fun i ↦ φ i.succ)) =
      eqToHom _ ≫ (φ 0 ⊗ₘ finTensorHom (fun i ↦ φ (d i).succ)) ≫ _
    have hEqL : ∀ {X A B B' Y C : D.Carrier} (g : A ⟶ B)
        (h : B = B') (f0 : X ⟶ Y) (m : B' ⟶ C),
        (X ◁ g) ≫ eqToHom (congrArg (X ⊗ ·) h) ≫ (f0 ⊗ₘ m) =
          (𝟙 X ⊗ₘ (g ≫ eqToHom h)) ≫ (f0 ⊗ₘ m) := by
      intro X A B B' Y C g h0 f0 m; subst h0; simp [id_tensorHom]
    erw [hEqL _ (evalFunctor_profileTensor D (ys ∘ Fin.succ)) (φ 0) _,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, step]
    have hof0 : (evalFunctor D).obj (FreeSymMonCat.of (c 0)) = c 0 :=
      FreeSymMonCat.liftStrict_obj_of id (c 0)
    have hwhisker_c : ∀ {A B : D.Carrier} (g : A ⟶ B),
        (evalFunctor D).obj (FreeSymMonCat.of (c 0)) ◁ g =
          eqToHom (congrArg (· ⊗ A) hof0) ≫ (c 0 ◁ g) ≫
            eqToHom (congrArg (· ⊗ B) hof0).symm := by
      intro A B g
      generalize (evalFunctor D).obj (FreeSymMonCat.of (c 0)) = z at hof0 ⊢
      subst hof0; simp
    erw [hwhisker_c]
    simp only [← id_tensorHom (c 0)]
    have hsplit : ∀ {X₀ X₁ Y₀ Y₁ Z₁ W₁ : D.Carrier} (f : X₀ ⟶ X₁) (p : Y₀ = Y₁)
        (m : Y₁ ⟶ Z₁) (q : Z₁ ⟶ W₁),
        f ⊗ₘ (eqToHom p ≫ m ≫ q) =
          eqToHom (congrArg (X₀ ⊗ ·) p) ≫ (f ⊗ₘ m) ≫ (𝟙 X₁ ⊗ₘ q) := by
      intro X₀ X₁ Y₀ Y₁ Z₁ W₁ f p m q; subst p
      simp only [eqToHom_refl, Category.id_comp]
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    erw [hsplit (φ 0) (evalFunctor_profileTensor D ((ys ∘ Fin.succ) ∘ d))
      (finTensorHom (fun i ↦ φ (d i).succ)),
      FreeSymMonCat.ofFnPermHom_eq_profilePerm (c ∘ Fin.succ) d,
      Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    (repeat' erw [Category.assoc]); (repeat' erw [eqToHom_trans_assoc])
    repeat' erw [eqToHom_trans]
    have htail2 : ∀ {B₁ B₂ B₃ : D.Carrier} (p₁ : B₁ = B₂) (k : B₂ ⟶ B₃) {B₄ : D.Carrier}
        (p₂ : B₃ = B₄),
        𝟙 (c 0) ⊗ₘ (eqToHom p₁ ≫ (k ≫ eqToHom p₂)) =
          eqToHom (congrArg (c 0 ⊗ ·) p₁) ≫ (𝟙 (c 0) ⊗ₘ k) ≫
            eqToHom (congrArg (c 0 ⊗ ·) p₂) := by
      intro B₁ B₂ B₃ p₁ k B₄ p₂; subst p₁; subst p₂; simp
    erw [htail2]
    rfl
  | swap01 =>
    rename_i r
    let e01 : Fin (r + 2) ≃ Fin (r + 2) := Equiv.swap 0 1
    rw [profilePerm_swap01 ys, FreeSymMonCat.ofFnPermHom_eq_profilePerm c e01,
      profilePerm_swap01 (fun i ↦ FreeSymMonCat.of (c i))]
    simp only [Functor.map_comp, eqToHom_map,
      Functor.StrictMonoidal.map_whiskerRight_eq (evalFunctor D),
      Functor.StrictMonoidal.map_braiding_eq (evalFunctor D)]
    let A₀ := (evalFunctor D).obj (ys 0)
    let A₁ := (evalFunctor D).obj (ys 1)
    let YW := FreeSymMonCat.profileTensor (fun k : Fin r ↦ ys k.succ.succ)
    let AW := (evalFunctor D).obj YW
    let CW := FreeSymMonCat.profileTensor (fun k : Fin r ↦ FreeSymMonCat.of (c k.succ.succ))
    have hwhisker_eqToHom : ∀ {X₁ X₂ X₃ X₄ W₀ : D.Carrier} (p : X₁ = X₂) (g : X₂ ⟶ X₃)
        (p' : X₃ = X₄),
        (eqToHom p ≫ g ≫ eqToHom p') ▷ W₀ =
          eqToHom (congrArg (· ⊗ W₀) p) ≫ (g ▷ W₀) ≫ eqToHom (congrArg (· ⊗ W₀) p') := by
      intro X₁ X₂ X₃ X₄ W₀ p g p'; subst p; subst p'; simp
    rw [hwhisker_eqToHom, hwhisker_eqToHom]
    have hof0 : (evalFunctor D).obj (FreeSymMonCat.of (c 0)) = c 0 :=
      FreeSymMonCat.liftStrict_obj_of id (c 0)
    have hof1 : (evalFunctor D).obj (FreeSymMonCat.of (c 1)) = c 1 :=
      FreeSymMonCat.liftStrict_obj_of id (c 1)
    have hCW : (evalFunctor D).obj CW = finTensorObj (fun k : Fin r ↦ c k.succ.succ) := by
      dsimp [CW]
      rw [FreeSymMonCat.profileTensor_of_eq_ofFn, evalFunctor_ofFn]
    have hbr_c :
        (β_ ((evalFunctor D).obj (FreeSymMonCat.of (c 1)))
          ((evalFunctor D).obj (FreeSymMonCat.of (c 0)))).hom ▷ (evalFunctor D).obj CW =
        eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hof1 hof0) hCW) ≫
          ((β_ (c 1) (c 0)).hom ▷ finTensorObj (fun k : Fin r ↦ c k.succ.succ)) ≫
          eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hof0 hof1) hCW).symm := by
      generalize (evalFunctor D).obj (FreeSymMonCat.of (c 0)) = z0 at hof0 ⊢
      generalize (evalFunctor D).obj (FreeSymMonCat.of (c 1)) = z1 at hof1 ⊢
      generalize (evalFunctor D).obj CW = zw at hCW ⊢
      subst hof0; subst hof1; subst hCW; simp
    rw [hbr_c]
    let M := finTensorHom (fun k : Fin r ↦ φ k.succ.succ)
    have hφ_rhs : finTensorHom (fun i' ↦ φ (e01 i')) =
        eqToHom (by
          change (evalFunctor D).obj (ys (e01 0)) ⊗
              ((evalFunctor D).obj (ys (e01 1)) ⊗
                finTensorObj (fun k : Fin r ↦ (evalFunctor D).obj (ys (e01 k.succ.succ)))) =
            A₁ ⊗ (A₀ ⊗ finTensorObj (fun k : Fin r ↦ (evalFunctor D).obj (ys k.succ.succ)))
          have ht : (fun k : Fin r ↦ (evalFunctor D).obj (ys (e01 k.succ.succ))) =
              fun k : Fin r ↦ (evalFunctor D).obj (ys k.succ.succ) := by
            funext k; dsimp [e01]; rw [swap01_succ_succ]
          rw [show e01 0 = 1 from Equiv.swap_apply_left 0 1,
            show e01 1 = 0 from Equiv.swap_apply_right 0 1, ht]) ≫
          (φ 1 ⊗ₘ (φ 0 ⊗ₘ M)) ≫
          eqToHom (by
            change c 1 ⊗ (c 0 ⊗ finTensorObj (fun k : Fin r ↦ c k.succ.succ)) =
              c (e01 0) ⊗ (c (e01 1) ⊗ finTensorObj (fun k : Fin r ↦ c (e01 k.succ.succ)))
            have ht : (fun k : Fin r ↦ c (e01 k.succ.succ)) =
                fun k : Fin r ↦ c k.succ.succ := by
              funext k; dsimp [e01]; rw [swap01_succ_succ]
            rw [show e01 0 = 1 from Equiv.swap_apply_left 0 1,
              show e01 1 = 0 from Equiv.swap_apply_right 0 1, ht]) := by
      have h0 : e01 0 = 1 := Equiv.swap_apply_left 0 1
      have h1 : e01 1 = 0 := Equiv.swap_apply_right 0 1
      have hk : ∀ k : Fin r, e01 k.succ.succ = k.succ.succ := swap01_succ_succ
      refine finTensorHom_congr
        (u₁ := fun i : Fin (r + 2) ↦ (evalFunctor D).obj (ys (e01 i)))
        (u₂ := Fin.cons A₁ (Fin.cons A₀ (fun k ↦ (evalFunctor D).obj (ys k.succ.succ))))
        (v₁ := fun i : Fin (r + 2) ↦ c (e01 i))
        (v₂ := Fin.cons (c 1) (Fin.cons (c 0) (fun k ↦ c k.succ.succ)))
        (fun i ↦ ?_) (fun i ↦ ?_)
        (fun i ↦ φ (e01 i))
        (Fin.cases (φ 1) (Fin.cases (φ 0) (fun k ↦ φ k.succ.succ)))
        (fun i ↦ ?_)
      · rcases i with ⟨_ | _ | m, hm⟩
        · exact congrArg (fun x ↦ (evalFunctor D).obj (ys x)) h0
        · exact congrArg (fun x ↦ (evalFunctor D).obj (ys x)) h1
        · exact congrArg (fun x ↦ (evalFunctor D).obj (ys x)) (hk ⟨m, by omega⟩)
      · rcases i with ⟨_ | _ | m, hm⟩
        · exact congrArg c h0
        · exact congrArg c h1
        · exact congrArg c (hk ⟨m, by omega⟩)
      · rcases i with ⟨_ | _ | m, hm⟩
        · dsimp; exact hom_congr_idx (u₁ := fun x ↦ (evalFunctor D).obj (ys x)) (v₁ := c) φ h0
        · dsimp; exact hom_congr_idx (u₁ := fun x ↦ (evalFunctor D).obj (ys x)) (v₁ := c) φ h1
        · let k' : Fin r := ⟨m, by omega⟩
          change φ (e01 k'.succ.succ) ≫ _ = _ ≫ φ k'.succ.succ
          exact hom_congr_idx (u₁ := fun x ↦ (evalFunctor D).obj (ys x)) (v₁ := c) φ (hk k')
    rw [hφ_rhs]
    have hassoc0 : φ 0 ⊗ₘ (φ 1 ⊗ₘ M) =
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc A₀ A₁ _).symm ≫
          ((φ 0 ⊗ₘ φ 1) ⊗ₘ M) ≫
          eqToHom (MonoidalCategory.Strict.tensorObj_assoc (c 0) (c 1) _) := by
      rw [strict_tensorHom_assoc]; simp
    have hassoc1 : φ 1 ⊗ₘ (φ 0 ⊗ₘ M) =
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc A₁ A₀ _).symm ≫
          ((φ 1 ⊗ₘ φ 0) ⊗ₘ M) ≫
          eqToHom (MonoidalCategory.Strict.tensorObj_assoc (c 1) (c 0) _) := by
      rw [strict_tensorHom_assoc]; simp
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rw [show finTensorHom φ = φ 0 ⊗ₘ (φ 1 ⊗ₘ M) from rfl, hassoc0, hassoc1]
    have hAW : AW = finTensorObj (fun k : Fin r ↦ (evalFunctor D).obj (ys k.succ.succ)) :=
      evalFunctor_profileTensor D (fun k : Fin r ↦ ys k.succ.succ)
    have hbr_A : (β_ A₁ A₀).hom ▷ AW =
        eqToHom (congrArg ((A₁ ⊗ A₀) ⊗ ·) hAW) ≫
          ((β_ A₁ A₀).hom ⊗ₘ 𝟙 _) ≫
          eqToHom (congrArg ((A₀ ⊗ A₁) ⊗ ·) hAW).symm := by
      generalize AW = zw at hAW ⊢; subst hAW; simp [MonoidalCategory.tensorHom_id]
    rw [hbr_A, show (β_ (c 1) (c 0)).hom ▷ finTensorObj (fun k : Fin r ↦ c k.succ.succ) =
        (β_ (c 1) (c 0)).hom ⊗ₘ 𝟙 _ from (MonoidalCategory.tensorHom_id _ _).symm]
    (repeat' erw [Category.assoc]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_refl]); repeat' erw [Category.id_comp]
    erw [← Category.assoc ((β_ A₁ A₀).hom ⊗ₘ 𝟙 _),
      MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, ← BraidedCategory.braiding_naturality,
      ← Category.assoc ((φ 1 ⊗ₘ φ 0) ⊗ₘ M),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
    rfl

/-- Underlying `D.Carrier`-colored symmetric operad `Op(D)` of a small strict symmetric monoidal
category `D`, with operations `Op xs d := ((evalFunctor D).obj xs ⟶ d)`. -/
abbrev toColoredOperad (D : StrictSymMonCat.{v, u}) : ColoredOperad.{v, u} D.Carrier where
  Op xs d := (evalFunctor D).obj xs ⟶ d
  reindex σ θ := (evalFunctor D).map σ ≫ θ
  idOp c := eqToHom (FreeSymMonCat.liftStrict_obj_of id c)
  compOp {n} {c} {d} θ ys φ :=
    eqToHom (evalFunctor_profileTensor D ys) ≫ finTensorHom φ ≫
      eqToHom (evalFunctor_ofFn D c).symm ≫ θ
  reindex_id θ := by rw [(evalFunctor D).map_id, Category.id_comp]
  reindex_comp σ₁ σ₂ θ := by rw [(evalFunctor D).map_comp, Category.assoc]
  compOp_id_left {ys₀} {c} φ := by
    change (evalFunctor D).map _ ≫ eqToHom _ ≫ (φ ⊗ₘ 𝟙 (𝟙_ D.Carrier)) ≫
      eqToHom _ ≫ (evalFunctor D).map _ ≫ eqToHom _ = φ
    rw [strict_tensorHom_unit_right, eqToHom_map, eqToHom_map]
    (repeat' erw [Category.assoc]); (repeat' erw [eqToHom_trans_assoc])
    (repeat' erw [eqToHom_trans]); (repeat' erw [eqToHom_refl])
    (repeat' erw [Category.id_comp]); repeat' erw [Category.comp_id]
  compOp_id_right {n} {c} {d} θ := by
    change (evalFunctor D).map _ ≫ eqToHom _ ≫
      finTensorHom (fun i ↦ eqToHom (FreeSymMonCat.liftStrict_obj_of id (c i))) ≫
      eqToHom _ ≫ θ = θ
    rw [finTensorHom_eqToHom, eqToHom_map]
    simp
  compOp_assoc {n} {c} {d} {m} {b} θ φ zs ψ := by
    rw [eqToHom_map, finTensorHom_flatten ψ]
    have hinner :
        finTensorHom (fun i ↦
          eqToHom (evalFunctor_profileTensor D (zs i)) ≫ finTensorHom (ψ i) ≫
            eqToHom (evalFunctor_ofFn D (b i)).symm ≫ φ i) =
        eqToHom (congrArg finTensorObj (funext fun i ↦ evalFunctor_profileTensor D (zs i))) ≫
          finTensorHom (fun i ↦ finTensorHom (ψ i)) ≫
          eqToHom (congrArg finTensorObj (funext fun i ↦ (evalFunctor_ofFn D (b i)).symm)) ≫
          finTensorHom φ := by
      rw [finTensorHom_comp, finTensorHom_comp, finTensorHom_comp, finTensorHom_eqToHom,
        finTensorHom_eqToHom]
    rw [eqToHom_map, hinner]
    simp
  compOp_reindex_inner {n} {c} {d} θ {ys' ys} τ φ := by
    rw [finTensorHom_comp, evalFunctor_profileTensorHom D τ]
    simp
  compOp_reindex_outer {n' n} {c} {d} e θ ys φ := by
    have hp := evalFunctor_profilePerm D e ys φ =≫ (eqToHom (evalFunctor_ofFn D c).symm ≫ θ)
    simp only [Category.assoc] at hp
    rw [hp]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[simp]
theorem toColoredOperad_op (D : StrictSymMonCat.{v, u})
    (xs : FreeSymMonCat D.Carrier) (d : D.Carrier) :
    (toColoredOperad D).Op xs d = ((evalFunctor D).obj xs ⟶ d) := rfl

@[simp]
theorem toColoredOperad_reindex (D : StrictSymMonCat.{v, u})
    {xs' xs : FreeSymMonCat D.Carrier} {d : D.Carrier}
    (σ : xs' ⟶ xs) (θ : (toColoredOperad D).Op xs d) :
    (toColoredOperad D).reindex σ θ = (evalFunctor D).map σ ≫ θ := rfl

@[simp]
theorem toColoredOperad_idOp (D : StrictSymMonCat.{v, u}) (c : D.Carrier) :
    (toColoredOperad D).idOp c = eqToHom (FreeSymMonCat.liftStrict_obj_of id c) := rfl

@[simp]
theorem toColoredOperad_compOp (D : StrictSymMonCat.{v, u})
    {n : ℕ} {c : Fin n → D.Carrier} {d : D.Carrier}
    (θ : (toColoredOperad D).Op (FreeSymMonCat.ofFn c) d)
    (ys : Fin n → FreeSymMonCat D.Carrier)
    (φ : ∀ i : Fin n, (toColoredOperad D).Op (ys i) (c i)) :
    (toColoredOperad D).compOp θ ys φ =
      eqToHom (evalFunctor_profileTensor D ys) ≫ finTensorHom φ ≫
        eqToHom (evalFunctor_ofFn D c).symm ≫ θ := rfl

theorem map_evalFunctor_eq {D₁ D₂ : StrictSymMonCat.{v, u}} (G : D₁ ⟶ D₂) :
    evalFunctor D₁ ⋙ G.functor =
      FreeSymMonCat.map G.functor.obj ⋙ evalFunctor D₂ :=
  FreeSymMonCat.strictBraided_ext fun c ↦ by
    rw [Functor.comp_obj, Functor.comp_obj, FreeSymMonCat.map_of,
      FreeSymMonCat.liftStrict_obj_of, FreeSymMonCat.liftStrict_obj_of]
    rfl

theorem functor_finTensorObj {D₁ D₂ : StrictSymMonCat.{v, u}} (G : D₁ ⟶ D₂) :
    ∀ {n : ℕ} (v : Fin n → D₁.Carrier),
      G.functor.obj (finTensorObj v) = finTensorObj (fun i ↦ G.functor.obj (v i))
  | 0, _ => Functor.StrictMonoidal.map_tensorUnit (F := G.functor)
  | _ + 1, v => by
    change G.functor.obj (v 0 ⊗ finTensorObj (v ∘ Fin.succ)) = _
    rw [Functor.StrictMonoidal.map_tensorObj (F := G.functor),
      functor_finTensorObj G (v ∘ Fin.succ)]; rfl

theorem functor_finTensorHom {D₁ D₂ : StrictSymMonCat.{v, u}} (G : D₁ ⟶ D₂) :
    ∀ {n : ℕ} {u₁ v₁ : Fin n → D₁.Carrier} (g : ∀ i, u₁ i ⟶ v₁ i),
      G.functor.map (finTensorHom g) =
        eqToHom (functor_finTensorObj G u₁) ≫
          finTensorHom (fun i ↦ G.functor.map (g i)) ≫
          eqToHom (functor_finTensorObj G v₁).symm
  | 0, _, _, _ => by
    change G.functor.map (𝟙 _) = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
    simp
  | _ + 1, u₁, v₁, g => by
    rw [show finTensorHom g = g 0 ⊗ₘ finTensorHom (fun i ↦ g i.succ) from rfl,
      Functor.StrictMonoidal.map_tensor_eq G.functor,
      functor_finTensorHom G (fun i ↦ g i.succ),
      left_tensorHom_eqToHom_conj]
    simp

/-- Underlying operad morphism `Op(G) : (D₁, Op(D₁)) ⟶ (D₂, Op(D₂))` induced by a braided strict
monoidal functor `G : D₁ ⟶ D₂`. -/
abbrev mapToSigmaColoredOperad {D₁ D₂ : StrictSymMonCat.{v, u}} (G : D₁ ⟶ D₂) :
    (⟨D₁.Carrier, toColoredOperad D₁⟩ : SigmaColoredOperad.{v, u}) ⟶
      ⟨D₂.Carrier, toColoredOperad D₂⟩ where
  colorMap := G.functor.obj
  opHom :=
    { app := fun {xs} {d} θ ↦
        eqToHom (Functor.congr_obj (map_evalFunctor_eq G) xs).symm ≫ G.functor.map θ
      map_idOp := fun c ↦ by
        rw [toColoredOperad_idOp, ColoredOperad.comap_idOp, toColoredOperad_reindex,
          toColoredOperad_idOp, eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
      map_reindex := fun {xs' xs} {d} σ θ ↦ by
        rw [toColoredOperad_reindex, ColoredOperad.comap_reindex, toColoredOperad_reindex,
          G.functor.map_comp]
        have hc := Functor.congr_hom (map_evalFunctor_eq G) σ
        dsimp only [Functor.comp_map] at hc
        rw [hc]
        (repeat' erw [Category.assoc]); (repeat' erw [eqToHom_trans_assoc])
        (repeat' erw [eqToHom_refl]); repeat' erw [Category.id_comp]
      map_compOp := fun {n} {c} {d} θ ys φ ↦ by
        rw [toColoredOperad_compOp, ColoredOperad.comap_compOp, toColoredOperad_reindex,
          toColoredOperad_compOp, toColoredOperad_reindex]
        simp only [G.functor.map_comp, eqToHom_map, functor_finTensorHom G φ]
        rw [finTensorHom_comp, finTensorHom_eqToHom]
        simp only [Category.assoc, eqToHom_trans_assoc] }

@[simp]
lemma mapToSigmaColoredOperad_opHom_app {D₁ D₂ : StrictSymMonCat.{v, u}} (G : D₁ ⟶ D₂)
    {xs : FreeSymMonCat D₁.Carrier} {d : D₁.Carrier}
    (θ : (toColoredOperad D₁).Op xs d) :
    (mapToSigmaColoredOperad G).opHom.app θ =
      eqToHom (Functor.congr_obj (map_evalFunctor_eq G) xs).symm ≫ G.functor.map θ := rfl

/-- Functor `Op : StrictSymMonCat ⥤ SigmaColoredOperad` sending each small strict symmetric
monoidal category to its underlying colored symmetric operad. -/
def toSigmaColoredOperad : StrictSymMonCat.{v, u} ⥤ SigmaColoredOperad.{v, u} where
  obj D := ⟨D.Carrier, toColoredOperad D⟩
  map G := mapToSigmaColoredOperad G
  map_id D := by
    change mapToSigmaColoredOperad (𝟙 D) = SigmaColoredOperad.idHom _
    refine SigmaColoredOperad.Hom.ext rfl (heq_of_eq (ColoredOperad.hom_ext fun θ ↦ ?_))
    rw [mapToSigmaColoredOperad_opHom_app, SigmaColoredOperad.idHom_opHom_app,
      toColoredOperad_reindex, eqToHom_map]
    dsimp only [id_functor, Functor.id_map]
  map_comp F G := by
    change mapToSigmaColoredOperad (F ≫ G) =
      SigmaColoredOperad.compHom (mapToSigmaColoredOperad F) (mapToSigmaColoredOperad G)
    refine SigmaColoredOperad.Hom.ext rfl (heq_of_eq (ColoredOperad.hom_ext fun θ ↦ ?_))
    rw [mapToSigmaColoredOperad_opHom_app, SigmaColoredOperad.compHom_opHom_app,
      mapToSigmaColoredOperad_opHom_app, mapToSigmaColoredOperad_opHom_app,
      toColoredOperad_reindex, eqToHom_map]
    dsimp only [comp_functor, Functor.comp_map]
    rw [G.functor.map_comp, eqToHom_map]
    simp only [eqToHom_trans_assoc]

@[simp]
theorem toSigmaColoredOperad_obj_color (D : StrictSymMonCat.{v, u}) :
    (toSigmaColoredOperad.obj D).Color = D.Carrier := rfl

@[simp]
theorem toSigmaColoredOperad_obj_operad (D : StrictSymMonCat.{v, u}) :
    (toSigmaColoredOperad.obj D).operad = toColoredOperad D := rfl

end UnderlyingOperad

/-! ### 4. Concrete Non-Degenerate Witness -/

section Witnesses

open scoped CategoryTheory.FreeSymMonCat

/-- `TauCeti.FiniteBijection` bundled as an object of `StrictSymMonCat.{0, 0}`. -/
abbrev finiteBijectionBundle : StrictSymMonCat.{0, 0} :=
  ⟨TauCeti.FiniteBijection⟩

/-- Concrete non-degeneracy witness: in `toColoredOperad finiteBijectionBundle`, the binary
profile `(1, 1)` with target `2` has distinct operations separated by the symmetry swap, whereas
the binary profile `(1, 1)` with target `3` has empty operation type. -/
theorem nontrivial_toColoredOperad_finiteBijection :
    (∃ θ₁ θ₂ : (toColoredOperad finiteBijectionBundle).Op
        (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1) ⊗
          FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))
        (TauCeti.FiniteBijection.mk 2), θ₁ ≠ θ₂) ∧
      IsEmpty ((toColoredOperad finiteBijectionBundle).Op
        (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1) ⊗
          FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))
        (TauCeti.FiniteBijection.mk 3)) := by
  have := CategoryTheory.finiteBijection_strict
  have hev : (evalFunctor finiteBijectionBundle).obj
      (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1) ⊗
        FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1)) =
      TauCeti.FiniteBijection.mk 2 := by
    rw [FreeSymMonCat.liftFunctor_obj_tensor, FreeSymMonCat.liftStrict_obj_of]
    exact TauCeti.FiniteBijection.ext rfl
  refine ⟨?_, ⟨fun f ↦ ?_⟩⟩
  · let θ₁ : (toColoredOperad finiteBijectionBundle).Op _ _ := eqToHom hev
    let θ₂ := (toColoredOperad finiteBijectionBundle).reindex
      (β_ (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))
        (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))).hom θ₁
    refine ⟨θ₁, θ₂, fun h ↦ ?_⟩
    have hmap : (evalFunctor finiteBijectionBundle).map
        (β_ (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))
          (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))).hom = 𝟙 _ := by
      dsimp [θ₁, θ₂] at h
      simpa using h.symm =≫ eqToHom hev.symm
    have hbr := Functor.StrictMonoidal.map_braiding_eq (evalFunctor finiteBijectionBundle)
      (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))
      (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1))
    rw [hmap] at hbr
    have h1 : (evalFunctor finiteBijectionBundle).obj
        (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1)) =
        TauCeti.FiniteBijection.mk 1 :=
      FreeSymMonCat.liftStrict_obj_of id (TauCeti.FiniteBijection.mk 1)
    have hbr2 : (β_ ((evalFunctor finiteBijectionBundle).obj
          (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1)))
        ((evalFunctor finiteBijectionBundle).obj
          (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1)))).hom =
      eqToHom (congrArg₂ (· ⊗ ·) h1 h1) ≫
        (β_ (TauCeti.FiniteBijection.mk 1) (TauCeti.FiniteBijection.mk 1)).hom ≫
        eqToHom (congrArg₂ (· ⊗ ·) h1 h1).symm := by
      generalize (evalFunctor finiteBijectionBundle).obj
        (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1)) = z at h1 ⊢
      subst h1; simp
    rw [hbr2] at hbr
    have heq : (β_ (TauCeti.FiniteBijection.mk 1) (TauCeti.FiniteBijection.mk 1)).hom =
        𝟙 (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) := by
      have hlen : (evalFunctor finiteBijectionBundle).obj
          (FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1) ⊗
            FreeSymMonCat.of (TauCeti.FiniteBijection.mk 1)) =
          TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1 := by
        rw [FreeSymMonCat.liftFunctor_obj_tensor, h1]
      simpa using (eqToHom hlen.symm ≫= hbr =≫ eqToHom hlen).symm
    have hval := congrArg (fun g :
        (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) ⟶
          (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) ↦
      (g.toEquiv (Fin.castAdd 1 (0 : Fin 1)) : ℕ)) heq
    rw [TauCeti.FiniteBijection.toEquiv_braiding_hom_castAdd] at hval
    exact absurd hval (by decide)
  · have hlen := congrArg TauCeti.FiniteBijection.len (TauCeti.FiniteBijection.eq_of_hom
      (eqToHom hev.symm ≫ f))
    exact absurd hlen (by decide)

end Witnesses

end StrictSymMonCat

end CategoryTheory
