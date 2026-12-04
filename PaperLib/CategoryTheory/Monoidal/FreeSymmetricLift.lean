module

public import PaperLib.CategoryTheory.Monoidal.FreeSymmetric

/-!
# Universal Property of Free Strict Symmetric Monoidal Categories

Given any type `C` and any symmetric monoidal category `D`, a function `f : C → D` extends along
`FreeSymMonCat.of : C → FreeSymMonCat C` to a canonical functor
`FreeSymMonCat.liftFunctor f : FreeSymMonCat C ⥤ D` sending a word `(c₀, …, cₙ₋₁)` to the
right-associated tensor fold `f c₀ ⊗ (f c₁ ⊗ ⋯ ⊗ 𝟙_ D)` and acting on label-preserving index
bijections via coherence associators and symmetry braidings (proved functorial using the
Yang–Baxter braid relation).

When `D` is a strict symmetric monoidal category (`[MonoidalCategory.Strict D]`),
`FreeSymMonCat.liftFunctor f` (aliased as `FreeSymMonCat.liftStrict f`) carries canonical
`Functor.Monoidal`, `Functor.StrictMonoidal`, and `Functor.Braided` instances, satisfies
`(liftStrict f).obj (of c) = f c`, and is the **unique** braided strict monoidal functor
`FreeSymMonCat C ⥤ D` extending `f` on singleton generators (`FreeSymMonCat.liftStrict_unique`,
`FreeSymMonCat.strictBraided_ext`).

## Main declarations

* `CategoryTheory.FreeSymMonCat.liftFunctor`: canonical extension functor `FreeSymMonCat C ⥤ D`
  associated to `f : C → D` for any symmetric monoidal category `D`.
* `CategoryTheory.FreeSymMonCat.liftStrict`: braided strict monoidal extension functor
  `FreeSymMonCat C ⥤ D` when `[MonoidalCategory.Strict D]`.
* `CategoryTheory.FreeSymMonCat.instMonoidalLiftFunctor`,
  `CategoryTheory.FreeSymMonCat.instStrictMonoidalLiftFunctor`,
  `CategoryTheory.FreeSymMonCat.instBraidedLiftFunctor`: strict monoidal and braided instances on
  `liftFunctor f` / `liftStrict f` for strict symmetric monoidal `D`.
* `CategoryTheory.FreeSymMonCat.liftStrict_obj_of`,
  `CategoryTheory.FreeSymMonCat.strictBraided_ext`,
  `CategoryTheory.FreeSymMonCat.liftStrict_unique`: evaluation on generators and uniqueness of
  braided strict monoidal extensions out of `FreeSymMonCat C`.
* `CategoryTheory.FreeSymMonCat.countTrueLift`,
  `CategoryTheory.FreeSymMonCat.countTrueLift_swapBoolIso_ne_eq`: concrete non-degenerate strict
  symmetric monoidal extension `FreeSymMonCat Bool ⥤ TauCeti.FiniteBijection`.

## References

* S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998, Ch. XI.
* A. Joyal and R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), 20–78.
-/

public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory

universe v₁ v₂ u₁ u₂

namespace FreeSymMonCat

/-! ### 1. Yang–Baxter Permutation Engine and `liftFunctor` -/

section LiftFunctor

variable {C : Type u₁} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  [SymmetricCategory.{v₂} D]
private def liftVec (f : C → D) : ∀ {n : ℕ}, (Fin n → C) → D
  | 0, _ => 𝟙_ D
  | _ + 1, v => f (v 0) ⊗ liftVec f (v ∘ Fin.succ)
omit [SymmetricCategory.{v₂} D] in
private lemma eqToHom_tensorHom {A A' B B' : D} (hA : A = A') (hB : B = B') :
    eqToHom hA ⊗ₘ eqToHom hB = eqToHom (congrArg₂ (· ⊗ ·) hA hB) := by subst hA; subst hB; simp
omit [SymmetricCategory.{v₂} D] in
private lemma eqToHom_whiskerLeft_eq {X Y Y' : D} (h : Y = Y') :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by subst h; simp
omit [SymmetricCategory.{v₂} D] in
private lemma eqToHom_whiskerRight_eq {X X' Y : D} (h : X = X') :
    eqToHom h ▷ Y = eqToHom (congrArg (· ⊗ Y) h) := by subst h; simp
omit [SymmetricCategory.{v₂} D] in
private lemma whiskerLeft_obj_eq {X X' Y₀ Y₁ : D} (hX : X = X') (g : Y₀ ⟶ Y₁) :
    X ◁ g = eqToHom (congrArg (· ⊗ Y₀) hX) ≫ X' ◁ g ≫ eqToHom (congrArg (· ⊗ Y₁) hX.symm) := by
  subst hX; simp
omit [SymmetricCategory.{v₂} D] in
private lemma whiskerLeft_congr_eq {X X' Y₀ Y₀' Y₁ Y₁' : D} (hX : X = X') {h0 : Y₀ = Y₀'}
    {h1 : Y₁' = Y₁} {g : Y₀ ⟶ Y₁} {g' : Y₀' ⟶ Y₁'}
    (hg : g = eqToHom h0 ≫ g' ≫ eqToHom h1) :
    X ◁ g = eqToHom (congrArg₂ (· ⊗ ·) hX h0) ≫ X' ◁ g' ≫
      eqToHom (congrArg₂ (· ⊗ ·) hX.symm h1) := by
  subst hX; subst h0; subst h1; simp [hg]
private lemma eqToHom_swap_right {X X' Y Y' Z Z' : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    eqToHom (congrArg₂ (· ⊗ ·) hX (congrArg₂ (· ⊗ ·) hY hZ)) ≫
      ((α_ X' Y' Z').inv ≫ ((β_ X' Y').hom ▷ Z') ≫ (α_ Y' X' Z').hom) =
    ((α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom) ≫
      eqToHom (congrArg₂ (· ⊗ ·) hY (congrArg₂ (· ⊗ ·) hX hZ)) := by
  subst hX; subst hY; subst hZ; simp
private lemma yang_baxter_swap {X A A' B B' L L' : D} (hA : A = A') (hB : B = B') (hL : L = L') :
    (X ◁ ((α_ B A L).inv ≫ ((β_ B A).hom ▷ L) ≫ (α_ A B L).hom)) ≫
      (X ◁ (eqToHom hA ⊗ₘ (eqToHom hB ⊗ₘ eqToHom hL))) ≫
      (α_ X A' (B' ⊗ L')).inv ≫ ((β_ X A').hom ▷ (B' ⊗ L')) ≫ (α_ A' X (B' ⊗ L')).hom ≫
      (A' ◁ ((α_ X B' L').inv ≫ ((β_ X B').hom ▷ L') ≫ (α_ B' X L').hom)) =
    (α_ X B (A ⊗ L)).inv ≫ ((β_ X B).hom ▷ (A ⊗ L)) ≫ (α_ B X (A ⊗ L)).hom ≫
      (B ◁ ((α_ X A L).inv ≫ ((β_ X A).hom ▷ L) ≫ (α_ A X L).hom)) ≫
      (α_ B A (X ⊗ L)).inv ≫ ((β_ B A).hom ▷ (X ⊗ L)) ≫ (α_ A B (X ⊗ L)).hom ≫
      (eqToHom hA ⊗ₘ (eqToHom hB ⊗ₘ (X ◁ eqToHom hL))) := by
  subst hA; subst hB; subst hL
  simp only [eqToHom_refl, tensorHom_id, whiskerLeft_id]
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ (β_ B A).hom ⊗≫ (β_ X A).hom ▷ B ⊗≫ A ◁ (β_ X B).hom) ▷ L ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (β_ B A).hom ≫ (α_ X A B).inv ≫ (β_ X A).hom ▷ B ≫ (α_ A X B).hom ≫
          A ◁ (β_ X B).hom) ▷ L ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((α_ X B A).inv ≫ (β_ X B).hom ▷ A ≫ (α_ B X A).hom ≫ B ◁ (β_ X A).hom ≫
          (α_ B A X).inv ≫ (β_ B A).hom ▷ X ≫ (α_ A B X).hom) ▷ L ⊗≫ 𝟙 _ := by
      rw [← yang_baxter X B A]
    _ = _ := by monoidal
private lemma assoc_braid_assoc_inv (X Y Z : D) :
    (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
      (α_ Y X Z).inv ≫ ((β_ Y X).hom ▷ Z) ≫ (α_ X Y Z).hom = 𝟙 _ := by
  rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
    id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
private lemma whiskerLeft_tensor_swap {A B B' L L' : D} (hB : B = B') (g : L ⟶ L') :
    (A ◁ (eqToHom hB ⊗ₘ g)) ≫ (α_ A B' L').inv ≫ ((β_ A B').hom ▷ L') ≫ (α_ B' A L').hom =
      (α_ A B L).inv ≫ ((β_ A B).hom ▷ L) ≫ (α_ B A L).hom ≫ (eqToHom hB ⊗ₘ (A ◁ g)) := by
  subst hB; simp only [eqToHom_refl, id_tensorHom]
  rw [← cancel_epi (α_ A B L).hom, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc, associator_naturality_right, Iso.hom_inv_id_assoc]
omit [SymmetricCategory.{v₂} D] in
private lemma tensor_whiskerLeft_eq {A A' B B' E : D} (hA : A = A') (g : B ⟶ B') (h : B' ⟶ E) :
    (eqToHom hA ⊗ₘ g) ≫ (A' ◁ h) = (A ◁ (g ≫ h)) ≫ (eqToHom hA ▷ E) := by
  subst hA; simp
omit [SymmetricCategory.{v₂} D] in
private lemma eqToHom_tensorHom_eq_whiskerLeft {X₁ Y₁ X₂ Y₂ : D} (h : X₁ = Y₁) (g : X₂ ⟶ Y₂) :
    eqToHom h ⊗ₘ g = (X₁ ◁ g) ≫ eqToHom (congrArg (· ⊗ Y₂) h) := by subst h; simp
omit [SymmetricCategory.{v₂} D] in
private lemma eqToHom_tensorHom_eq_whiskerLeft' {X₁ Y₁ X₂ Y₂ : D} (h : X₁ = Y₁) (g : X₂ ⟶ Y₂) :
    eqToHom h ⊗ₘ g = eqToHom (congrArg (· ⊗ X₂) h) ≫ (Y₁ ◁ g) := by subst h; simp
omit [SymmetricCategory.{v₂} D] in
private lemma liftVec_succ {n : ℕ} (f : C → D) (v : Fin (n + 1) → C) :
    liftVec f v = f (v 0) ⊗ liftVec f (v ∘ Fin.succ) := rfl
private lemma swap_cancel_eqToHom {A₁ A₂ B₁ B₂ L₁ L₂ S₂ : D}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hL : L₁ = L₂)
    (hMid : B₁ ⊗ (A₁ ⊗ L₁) = B₂ ⊗ (A₂ ⊗ L₂)) (g : S₂ ⟶ A₁ ⊗ (B₁ ⊗ L₁)) :
    g ≫ (α_ A₁ B₁ L₁).inv ≫ ((β_ A₁ B₁).hom ▷ L₁) ≫ (α_ B₁ A₁ L₁).hom ≫
      eqToHom hMid ≫ (α_ B₂ A₂ L₂).inv ≫ ((β_ B₂ A₂).hom ▷ L₂) ≫ (α_ A₂ B₂ L₂).hom =
      g ≫ eqToHom (congrArg₂ (· ⊗ ·) hA (congrArg₂ (· ⊗ ·) hB hL)) := by
  subst hA; subst hB; subst hL
  simp only [eqToHom_refl, Category.id_comp]
  rw [assoc_braid_assoc_inv, Category.comp_id]
private lemma eqToHom_swap_gen {X X' Y Y' Z Z' S : D} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (hL : S = X' ⊗ (Y' ⊗ Z')) :
    eqToHom hL ≫ (α_ X' Y' Z').inv ≫ ((β_ X' Y').hom ▷ Z') ≫ (α_ Y' X' Z').hom =
      eqToHom (hL.trans (congrArg₂ (· ⊗ ·) hX.symm (congrArg₂ (· ⊗ ·) hY.symm hZ.symm))) ≫
      (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
      eqToHom (congrArg₂ (· ⊗ ·) hY (congrArg₂ (· ⊗ ·) hX hZ)) := by
  subst hX; subst hY; subst hZ; subst hL; simp
private def extractIso (f : C → D) :
    ∀ {n : ℕ} (v : Fin (n + 1) → C) (p : Fin (n + 1)),
      liftVec f v ≅ f (v p) ⊗ liftVec f (v ∘ p.succAbove)
  | n, v, ⟨0, _⟩ => eqToIso (by
      change f (v 0) ⊗ liftVec f (v ∘ Fin.succ) =
        f (v 0) ⊗ liftVec f (v ∘ (0 : Fin (n + 1)).succAbove)
      rw [Fin.succAbove_zero])
  | 0, _, ⟨k + 1, hp⟩ => absurd hp (by omega)
  | n + 1, v, ⟨k + 1, hp⟩ =>
    let q : Fin (n + 1) := ⟨k, Nat.lt_of_succ_lt_succ hp⟩
    eqToIso (liftVec_succ f v) ≪≫
      whiskerLeftIso (f (v 0)) (extractIso f (v ∘ Fin.succ) q) ≪≫
      (α_ (f (v 0)) (f (v q.succ)) (liftVec f (v ∘ Fin.succ ∘ q.succAbove))).symm ≪≫
      whiskerRightIso (β_ (f (v 0)) (f (v q.succ))) (liftVec f (v ∘ Fin.succ ∘ q.succAbove)) ≪≫
      α_ (f (v q.succ)) (f (v 0)) (liftVec f (v ∘ Fin.succ ∘ q.succAbove)) ≪≫
      eqToIso (by
        have h0 : q.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero q
        have hs : Fin.succ ∘ q.succAbove = q.succ.succAbove ∘ Fin.succ :=
          funext fun i ↦ (Fin.succ_succAbove_succ q i).symm
        change f (v q.succ) ⊗ (f (v 0) ⊗ liftVec f (v ∘ (Fin.succ ∘ q.succAbove))) =
          f (v ⟨k + 1, hp⟩) ⊗ (f (v ((⟨k + 1, hp⟩ : Fin (n + 2)).succAbove 0)) ⊗
            liftVec f (v ∘ (⟨k + 1, hp⟩ : Fin (n + 2)).succAbove ∘ Fin.succ))
        have hq : q.succ = ⟨k + 1, hp⟩ := rfl
        rw [hs, show ((⟨k + 1, hp⟩ : Fin (n + 2)).succAbove 0) = 0 from h0, hq])
omit [SymmetricCategory.{v₂} D] in
private lemma liftVec_succ_zero (f : C → D) {n : ℕ} (v : Fin (n + 1) → C) :
    liftVec f v = f (v 0) ⊗ liftVec f (v ∘ (0 : Fin (n + 1)).succAbove) := by
  change f (v 0) ⊗ liftVec f (v ∘ Fin.succ) = _
  rw [Fin.succAbove_zero]
private lemma extractIso_zero (f : C → D) {n : ℕ} (v : Fin (n + 1) → C) :
    (extractIso f v 0).hom = eqToHom (liftVec_succ_zero f v) := by
  cases n <;> rfl
private lemma extractIso_zero_inv (f : C → D) {n : ℕ} (v : Fin (n + 1) → C) :
    (extractIso f v 0).inv = eqToHom (liftVec_succ_zero f v).symm := by
  rw [← cancel_epi (extractIso f v 0).hom, Iso.hom_inv_id, extractIso_zero, eqToHom_trans,
    eqToHom_refl]
omit [SymmetricCategory.{v₂} D] in
private lemma liftVec_succ_succAbove {n : ℕ} (f : C → D) (v : Fin (n + 2) → C)
    (q : Fin (n + 1)) :
    f (v q.succ) ⊗ (f (v 0) ⊗ liftVec f (v ∘ Fin.succ ∘ q.succAbove)) =
      f (v q.succ) ⊗ liftVec f (v ∘ q.succ.succAbove) := by
  have hs : Fin.succ ∘ q.succAbove = q.succ.succAbove ∘ Fin.succ :=
    funext fun i ↦ (Fin.succ_succAbove_succ q i).symm
  change f (v q.succ) ⊗ (f (v 0) ⊗ liftVec f (v ∘ (Fin.succ ∘ q.succAbove))) =
    f (v q.succ) ⊗ (f (v (q.succ.succAbove 0)) ⊗ liftVec f (v ∘ q.succ.succAbove ∘ Fin.succ))
  rw [Fin.succ_succAbove_zero q, hs]
private lemma extractIso_succ (f : C → D) {n : ℕ} (v : Fin (n + 2) → C) (q : Fin (n + 1)) :
    (extractIso f v q.succ).hom =
      eqToHom (liftVec_succ f v) ≫
        f (v 0) ◁ (extractIso f (v ∘ Fin.succ) q).hom ≫
        (α_ (f (v 0)) (f (v q.succ)) (liftVec f (v ∘ Fin.succ ∘ q.succAbove))).inv ≫
        ((β_ (f (v 0)) (f (v q.succ))).hom ▷ liftVec f (v ∘ Fin.succ ∘ q.succAbove)) ≫
        (α_ (f (v q.succ)) (f (v 0)) (liftVec f (v ∘ Fin.succ ∘ q.succAbove))).hom ≫
        eqToHom (liftVec_succ_succAbove f v q) := by
  change (eqToIso (liftVec_succ f v) ≪≫ _).hom = _
  simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
private lemma extractIso_succ' (f : C → D) {n : ℕ} (v : Fin (n + 2) → C) (q : Fin (n + 1)) :
    (extractIso f v q.succ).hom =
      eqToHom (liftVec_succ f v) ≫
        f (v 0) ◁ (extractIso f (v ∘ Fin.succ) q).hom ≫
        (α_ (f (v 0)) (f (v q.succ)) (liftVec f ((v ∘ Fin.succ) ∘ q.succAbove))).inv ≫
        ((β_ (f (v 0)) (f (v q.succ))).hom ▷ liftVec f ((v ∘ Fin.succ) ∘ q.succAbove)) ≫
        (α_ (f (v q.succ)) (f (v 0)) (liftVec f ((v ∘ Fin.succ) ∘ q.succAbove))).hom ≫
        eqToHom (show f (v q.succ) ⊗ (f (v 0) ⊗ liftVec f ((v ∘ Fin.succ) ∘ q.succAbove)) =
          f (v q.succ) ⊗ liftVec f (v ∘ q.succ.succAbove) from liftVec_succ_succAbove f v q) :=
  extractIso_succ f v q
private lemma extractIso_congr (f : C → D) {n : ℕ} {u v : Fin (n + 1) → C} (huv : u = v)
    {p q : Fin (n + 1)} (hpq : p = q) :
    (extractIso f u p).hom =
      eqToHom (congrArg (liftVec f) huv) ≫ (extractIso f v q).hom ≫
        eqToHom (congrArg₂ (· ⊗ ·)
          (congrArg f (congr (congrArg (fun g : Fin (n + 1) → C ↦ g) huv.symm) hpq.symm))
          (congrArg (liftVec f) (congr (congrArg (· ∘ ·) huv.symm)
            (congrArg Fin.succAbove hpq.symm)))) := by
  subst huv; subst hpq; simp
private lemma extractIso_comp_succAbove_succ (f : C → D) {m : ℕ} (v : Fin (m + 3) → C)
    (p : Fin (m + 2)) (q : Fin (m + 1)) :
    (extractIso f (v ∘ p.succ.succAbove) q.succ).hom =
      eqToHom (show liftVec f (v ∘ p.succ.succAbove) =
          f (v 0) ⊗ liftVec f ((v ∘ Fin.succ) ∘ p.succAbove) by
        rw [liftVec_succ]
        exact congrArg₂ (· ⊗ ·) (congrArg (fun x ↦ f (v x)) (Fin.succ_succAbove_zero p))
          (congrArg (liftVec f) (funext fun i ↦ congrArg v (Fin.succ_succAbove_succ p i)))) ≫
        f (v 0) ◁ (extractIso f ((v ∘ Fin.succ) ∘ p.succAbove) q).hom ≫
        (α_ (f (v 0)) (f (((v ∘ Fin.succ) ∘ p.succAbove) q))
          (liftVec f (((v ∘ Fin.succ) ∘ p.succAbove) ∘ q.succAbove))).inv ≫
        ((β_ (f (v 0)) (f (((v ∘ Fin.succ) ∘ p.succAbove) q))).hom ▷
          liftVec f (((v ∘ Fin.succ) ∘ p.succAbove) ∘ q.succAbove)) ≫
        (α_ (f (((v ∘ Fin.succ) ∘ p.succAbove) q)) (f (v 0))
          (liftVec f (((v ∘ Fin.succ) ∘ p.succAbove) ∘ q.succAbove))).hom ≫
        eqToHom (by
          have h0 : p.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero p
          have hs : (v ∘ p.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ p.succAbove :=
            funext fun i ↦ congrArg v (Fin.succ_succAbove_succ p i)
          exact (congrArg₂ (· ⊗ ·)
            (congrArg (fun x ↦ f (v x)) (Fin.succ_succAbove_succ p q).symm)
            (congrArg₂ (· ⊗ ·) (congrArg (fun x ↦ f (v x)) h0.symm)
              (congrArg (liftVec f) (congrArg (· ∘ q.succAbove) hs.symm)))).trans
            (liftVec_succ_succAbove f (v ∘ p.succ.succAbove) q)) := by
  have hp0 : (v ∘ p.succ.succAbove) 0 = v 0 := congrArg v (Fin.succ_succAbove_zero p)
  have hs : (v ∘ p.succ.succAbove) ∘ Fin.succ = (v ∘ Fin.succ) ∘ p.succAbove :=
    funext fun i ↦ congrArg v (Fin.succ_succAbove_succ p i)
  rw [extractIso_succ, whiskerLeft_congr_eq (congrArg f hp0) (extractIso_congr f hs (rfl : q = q))]
  simp only [Category.assoc, eqToHom_trans_assoc]
  slice_lhs 3 6 => rw [eqToHom_swap_gen (congrArg f hp0).symm
    (show f (((v ∘ Fin.succ) ∘ p.succAbove) q) = f ((v ∘ p.succ.succAbove) q.succ) from
      congrArg (fun x ↦ f (v x)) (Fin.succ_succAbove_succ p q).symm)
    (show liftVec f (((v ∘ Fin.succ) ∘ p.succAbove) ∘ q.succAbove) =
        liftVec f ((v ∘ p.succ.succAbove) ∘ Fin.succ ∘ q.succAbove) from
      congrArg (liftVec f) (congrArg (· ∘ q.succAbove) hs.symm)) _]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
private lemma extractIso_swap (f : C → D) :
    ∀ {n : ℕ} (v : Fin (n + 2) → C) (i : Fin (n + 2)) (j : Fin (n + 1)),
      (extractIso f v i).hom ≫ f (v i) ◁ (extractIso f (v ∘ i.succAbove) j).hom =
        (extractIso f v (i.succAbove j)).hom ≫
          f (v (i.succAbove j)) ◁
            (extractIso f (v ∘ (i.succAbove j).succAbove) (j.predAbove i)).hom ≫
          (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
          (eqToHom (congrArg (fun x ↦ f (v x)) (Fin.succAbove_succAbove_predAbove i j)) ⊗ₘ
            (𝟙 (f (v (i.succAbove j))) ⊗ₘ
              eqToHom (congrArg (liftVec f) (congrArg (v ∘ ·)
                (funext (Fin.succAbove_succAbove_succAbove_predAbove i j))))))
  | n, v, i, j => by
    induction i using Fin.cases with
    | zero =>
      have h0j : (0 : Fin (n + 2)).succAbove j = j.succ := rfl
      have hpj : j.predAbove 0 = 0 := Fin.predAbove_right_zero
      have hs0 : v ∘ (0 : Fin (n + 2)).succAbove = v ∘ Fin.succ := by rw [Fin.succAbove_zero]
      have hL := whiskerLeft_congr_eq (rfl : f (v 0) = f (v 0))
        (extractIso_congr f hs0 (rfl : j = j))
      have hR := whiskerLeft_congr_eq (congrArg (fun x ↦ f (v x)) h0j)
        (extractIso_congr f (rfl : v ∘ ((0 : Fin (n + 2)).succAbove j).succAbove = _) hpj)
      rw [extractIso_zero, hL, hR, extractIso_congr f rfl h0j, extractIso_succ, extractIso_zero]
      simp only [eqToHom_whiskerLeft_eq, eqToHom_tensorHom, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, id_tensorHom]
      have hA : f (v 0) = f ((v ∘ (Fin.succAbove 0 j).succAbove) (j.predAbove 0)) := by
        dsimp only [Function.comp]; rw [h0j, hpj, Fin.succ_succAbove_zero]
      have hB : f (v j.succ) = f (v (Fin.succAbove 0 j)) := congrArg (fun x ↦ f (v x)) h0j.symm
      have hL' : liftVec f (v ∘ Fin.succ ∘ j.succAbove) =
          liftVec f ((v ∘ (Fin.succAbove 0 j).succAbove) ∘ (j.predAbove 0).succAbove) :=
        congrArg (liftVec f) (funext fun k ↦ by
          dsimp only [Function.comp]
          rw [h0j, hpj, Fin.succAbove_zero, Fin.succ_succAbove_succ])
      slice_rhs 2 9 =>
        rw [swap_cancel_eqToHom hA hB hL' _ (f (v 0) ◁ (extractIso f (v ∘ Fin.succ) j).hom)]
      simp only [Category.assoc, eqToHom_trans]
    | succ p =>
      induction j using Fin.cases with
      | zero =>
        have hp0 : p.succ.succAbove 0 = 0 := Fin.succ_succAbove_zero p
        have h0p : (0 : Fin (n + 1)).predAbove p.succ = p := Fin.predAbove_zero_succ
        have hs0 : v ∘ (p.succ.succAbove 0).succAbove = v ∘ Fin.succ := by
          rw [hp0, Fin.succAbove_zero]
        have hL : f (v p.succ) ◁ (extractIso f (v ∘ p.succ.succAbove) 0).hom =
            eqToHom (by rw [Fin.succAbove_zero]; rfl) := by
          rw [extractIso_zero, eqToHom_whiskerLeft_eq]
        have hR := whiskerLeft_congr_eq (congrArg (fun x ↦ f (v x)) hp0)
          (extractIso_congr f hs0 h0p)
        rw [extractIso_succ, hL, extractIso_congr f rfl hp0, extractIso_zero, hR]
        simp only [eqToHom_whiskerLeft_eq, eqToHom_tensorHom, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, id_tensorHom]
        have hX : f (v 0) = f (v (p.succ.succAbove 0)) := congrArg (fun x ↦ f (v x)) hp0.symm
        have hY :
            f (v p.succ) =
              f ((v ∘ (p.succ.succAbove 0).succAbove) (Fin.predAbove 0 p.succ)) := by
          rw [hp0, h0p]; rfl
        have hZ :
            liftVec f (v ∘ Fin.succ ∘ p.succAbove) =
              liftVec f
                ((v ∘ (p.succ.succAbove 0).succAbove) ∘ (Fin.predAbove 0 p.succ).succAbove) := by
          rw [hp0, h0p]; rfl
        slice_rhs 3 6 => rw [eqToHom_swap_gen hX hY hZ _]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      | succ q =>
        cases n with
        | zero => exact q.elim0
        | succ m =>
          have ih := extractIso_swap f (v ∘ Fin.succ) p q
          have hpq : p.succ.succAbove q.succ = (p.succAbove q).succ :=
            Fin.succ_succAbove_succ p q
          have hqp : q.succ.predAbove p.succ = (q.predAbove p).succ :=
            Fin.succ_predAbove_succ q p
          have hR := whiskerLeft_congr_eq (congrArg (fun x ↦ f (v x)) hpq)
            (extractIso_congr f
              (congrArg (fun x : Fin (m + 3) ↦ v ∘ x.succAbove) hpq) hqp)
          rw [extractIso_succ' f v p, extractIso_comp_succAbove_succ f v p q]
          rw [extractIso_congr f rfl hpq, extractIso_succ' f v (p.succAbove q), hR,
            extractIso_comp_succAbove_succ f v (p.succAbove q) (q.predAbove p)]
          have hswap : ∀ {X A L₀ L₁ : D} (g : L₀ ⟶ L₁),
              (α_ X A L₀).inv ≫ ((β_ X A).hom ▷ L₀) ≫ (α_ A X L₀).hom ≫ (A ◁ (X ◁ g)) =
                X ◁ (A ◁ g) ≫ (α_ X A L₁).inv ≫ ((β_ X A).hom ▷ L₁) ≫ (α_ A X L₁).hom := by
            intro X A L₀ L₁ g
            rw [← associator_naturality_right, ← whisker_exchange_assoc,
              ← associator_inv_naturality_right_assoc]
          simp only [MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerLeft_eq,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          have ih' : (extractIso f (v ∘ Fin.succ) p).hom ≫
              f (v p.succ) ◁ (extractIso f ((v ∘ Fin.succ) ∘ p.succAbove) q).hom = _ := ih
          slice_lhs 3 6 => rw [hswap _]
          simp only [Category.assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih']
          simp only [MonoidalCategory.whiskerLeft_comp, id_tensorHom, eqToHom_whiskerLeft_eq,
            eqToHom_tensorHom, Category.assoc]
          have hYB := yang_baxter_swap (X := f (v 0))
            (show f (((v ∘ Fin.succ) ∘ (p.succAbove q).succAbove) (q.predAbove p)) =
                f (v p.succ) by
              dsimp only [Function.comp]
              rw [← Fin.succ_succAbove_succ, ← hpq, ← hqp, Fin.succAbove_succAbove_predAbove])
            (show f ((v ∘ Fin.succ) (p.succAbove q)) = f (((v ∘ Fin.succ) ∘ p.succAbove) q) by rfl)
            (show liftVec f (((v ∘ Fin.succ) ∘ (p.succAbove q).succAbove) ∘
                  (q.predAbove p).succAbove) =
                liftVec f (((v ∘ Fin.succ) ∘ p.succAbove) ∘ q.succAbove) from
              congrArg (liftVec f) (funext fun k ↦
                congrArg (v ∘ Fin.succ) (Fin.succAbove_succAbove_succAbove_predAbove p q k)))
          simp only [MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerLeft_eq, eqToHom_tensorHom,
            Category.assoc] at hYB
          slice_lhs 4 13 => rw [hYB]
          slice_rhs 3 6 => rw [hswap _]
          simp only [Category.assoc]
          have hA : f ((v ∘ Fin.succ) (p.succAbove q)) = f (v (p.succ.succAbove q.succ)) :=
            congrArg (fun x ↦ f (v x)) hpq.symm
          have hB : f (((v ∘ Fin.succ) ∘ (p.succAbove q).succAbove) (q.predAbove p)) =
              f ((v ∘ (p.succ.succAbove q.succ).succAbove) (q.succ.predAbove p.succ)) := by
            dsimp only [Function.comp]; rw [hpq, hqp, Fin.succ_succAbove_succ]
          have hL : f (v 0) ⊗ liftVec f (((v ∘ Fin.succ) ∘ (p.succAbove q).succAbove) ∘
                (q.predAbove p).succAbove) =
              liftVec f ((v ∘ (p.succ.succAbove q.succ).succAbove) ∘
                (q.succ.predAbove p.succ).succAbove) := by
            rw [liftVec_succ]
            refine congrArg₂ (· ⊗ ·) ?_ (congrArg (liftVec f) (funext fun k ↦ ?_))
            · dsimp only [Function.comp]
              rw [hpq, hqp, Fin.succ_succAbove_zero, Fin.succ_succAbove_zero]
            · dsimp only [Function.comp]
              rw [hpq, hqp, Fin.succ_succAbove_succ, Fin.succ_succAbove_succ]
          slice_rhs 10 13 => rw [eqToHom_swap_gen hA hB hL _]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          rfl
private def erasePerm {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv r).trans
    ((Equiv.subtypeEquiv e (p := (· ≠ r)) (q := (· ≠ e r))
      (fun _ ↦ e.injective.ne_iff.symm)).trans (finSuccAboveEquiv (e r)).symm)
private lemma erasePerm_succAbove {n : ℕ} (e : Equiv.Perm (Fin (n + 1)))
    (r : Fin (n + 1)) (j : Fin n) :
    (e r).succAbove (erasePerm e r j) = e (r.succAbove j) := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv (e r)).apply_symm_apply
    ⟨e (r.succAbove j), e.injective.ne_iff.mpr (r.succAbove_ne j)⟩)
  simpa only [erasePerm, Equiv.trans_apply, Equiv.subtypeEquiv_apply, finSuccAboveEquiv_apply]
    using h
private lemma erasePerm_zero_succAbove {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (e 0).succAbove (erasePerm e 0 j) = e j.succ :=
  erasePerm_succAbove e 0 j
private lemma succAbove_finSuccAbove_symm {n : ℕ} {r₀ r : Fin (n + 1)} (hne : r₀ ≠ r) :
    r₀.succAbove ((finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩) = r := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv r₀).apply_symm_apply ⟨r, hne.symm⟩)
  simpa only [finSuccAboveEquiv_apply] using h
private lemma predAbove_finSuccAbove_symm {n : ℕ} {r₀ r : Fin (n + 2)} (hne : r₀ ≠ r) :
    ((finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩).predAbove r₀ =
      (finSuccAboveEquiv r).symm ⟨r₀, hne⟩ := by
  have h : r.succAbove (((finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩).predAbove r₀) = r₀ := by
    nth_rw 1 [← succAbove_finSuccAbove_symm hne]
    exact Fin.succAbove_succAbove_predAbove r₀ _
  apply (finSuccAboveEquiv r).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext h
private lemma succAbove_comm_finSuccAbove {n : ℕ} (v : Fin (n + 2) → C) {r₀ r : Fin (n + 2)}
    (hne : r₀ ≠ r) :
    v ∘ r₀.succAbove ∘ ((finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩).succAbove =
      v ∘ r.succAbove ∘ ((finSuccAboveEquiv r).symm ⟨r₀, hne⟩).succAbove := by
  ext k; dsimp only [Function.comp]; congr 1
  set j := (finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩
  have hq : r₀.succAbove j = r := succAbove_finSuccAbove_symm hne
  have hjp : j.predAbove r₀ = (finSuccAboveEquiv r).symm ⟨r₀, hne⟩ :=
    predAbove_finSuccAbove_symm hne
  rw [← hjp]
  have h := Fin.succAbove_succAbove_succAbove_predAbove r₀ j k
  rw [hq] at h
  exact h.symm
private lemma extractIso_inv_hom_ne (f : C → D) {n : ℕ} (v : Fin (n + 2) → C)
    {r₀ r : Fin (n + 2)} (hne : r₀ ≠ r) :
    (extractIso f v r₀).inv ≫ (extractIso f v r).hom =
      f (v r₀) ◁ (extractIso f (v ∘ r₀.succAbove)
          ((finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩)).hom ≫
        (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫
        (eqToHom (congrArg (fun x ↦ f (v x)) (succAbove_finSuccAbove_symm hne)) ⊗ₘ
          (eqToHom (congrArg (fun x ↦ f (v x)) (succAbove_finSuccAbove_symm hne.symm).symm) ⊗ₘ
            eqToHom (congrArg (liftVec f) (succAbove_comm_finSuccAbove v hne)))) ≫
        f (v r) ◁ (extractIso f (v ∘ r.succAbove)
          ((finSuccAboveEquiv r).symm ⟨r₀, hne⟩)).inv := by
  set j := (finSuccAboveEquiv r₀).symm ⟨r, hne.symm⟩
  set j' := (finSuccAboveEquiv r).symm ⟨r₀, hne⟩
  have hr : r₀.succAbove j = r := succAbove_finSuccAbove_symm hne
  have hjp : j.predAbove r₀ = j' := predAbove_finSuccAbove_symm hne
  rw [← Category.comp_id ((extractIso f v r₀).inv ≫ (extractIso f v r).hom),
    ← (whiskerLeftIso (f (v r)) (extractIso f (v ∘ r.succAbove) j')).hom_inv_id,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  rw [Iso.inv_comp_eq]
  slice_rhs 1 2 => rw [extractIso_swap f v r₀ j]
  have hL1 := whiskerLeft_congr_eq (congrArg (fun x ↦ f (v x)) hr)
    (extractIso_congr f (congrArg (fun x : Fin (n + 2) ↦ v ∘ x.succAbove) hr) hjp)
  rw [extractIso_congr f rfl hr, hL1]
  simp only [eqToHom_tensorHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hZ : liftVec f ((v ∘ r₀.succAbove) ∘ j.succAbove) =
      liftVec f ((v ∘ (r₀.succAbove j).succAbove) ∘ (j.predAbove r₀).succAbove) :=
    congrArg (liftVec f) (funext fun k ↦
      congrArg v (Fin.succAbove_succAbove_succAbove_predAbove r₀ j k).symm)
  slice_rhs 3 6 => rw [eqToHom_swap_gen
    (show f ((v ∘ r₀.succAbove) j) = f (v (r₀.succAbove j)) by rfl)
    (show f (v r₀) = f ((v ∘ (r₀.succAbove j).succAbove) (j.predAbove r₀)) from
      congrArg (fun x ↦ f (v x)) (Fin.succAbove_succAbove_predAbove r₀ j).symm) hZ _]
  simp only [id_tensorHom, eqToHom_whiskerLeft_eq, eqToHom_tensorHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  slice_rhs 4 9 => rw [assoc_braid_assoc_inv]
  simp
private def equivIso (f : C → D) :
    ∀ {n : ℕ} (u v : Fin n → C) (e : Equiv.Perm (Fin n)),
      (∀ i, v (e i) = u i) → (liftVec f u ≅ liftVec f v)
  | 0, _, _, _, _ => eqToIso (congrArg (liftVec f) (funext fun i ↦ i.elim0))
  | _ + 1, u, v, e, he =>
    eqToIso (liftVec_succ f u) ≪≫
      (eqToIso (congrArg f (he 0).symm) ⊗ᵢ
        equivIso f (u ∘ Fin.succ) (v ∘ (e 0).succAbove) (erasePerm e 0) fun j ↦
          (congrArg v (erasePerm_zero_succAbove e j)).trans (he j.succ)) ≪≫
      (extractIso f v (e 0)).symm
private lemma equivIso_succ (f : C → D) {n : ℕ} (u v : Fin (n + 1) → C)
    (e : Equiv.Perm (Fin (n + 1))) (he : ∀ i, v (e i) = u i) :
    (equivIso f u v e he).hom =
      eqToHom (liftVec_succ f u) ≫
        (eqToHom (congrArg f (he 0).symm) ⊗ₘ
          (equivIso f (u ∘ Fin.succ) (v ∘ (e 0).succAbove) (erasePerm e 0) fun j ↦
            (congrArg v (erasePerm_zero_succAbove e j)).trans (he j.succ)).hom) ≫
        (extractIso f v (e 0)).inv := by
  change (eqToIso (liftVec_succ f u) ≪≫ _).hom = _
  simp only [Iso.trans_hom, eqToIso.hom, tensorIso_hom, Iso.symm_hom]
private lemma equivIso_congr (f : C → D) {n : ℕ} {u₁ u₂ v₁ v₂ : Fin n → C}
    {e₁ e₂ : Equiv.Perm (Fin n)} {he₁ : ∀ i, v₁ (e₁ i) = u₁ i} {he₂ : ∀ i, v₂ (e₂ i) = u₂ i}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (heq : e₁ = e₂) :
    (equivIso f u₁ v₁ e₁ he₁).hom =
      eqToHom (congrArg (liftVec f) hu) ≫ (equivIso f u₂ v₂ e₂ he₂).hom ≫
        eqToHom (congrArg (liftVec f) hv.symm) := by
  subst hu; subst hv; subst heq; simp
private lemma extractIso_inv_congr_idx (f : C → D) {n : ℕ} (u : Fin (n + 1) → C)
    {p q : Fin (n + 1)} (hpq : p = q) :
    (extractIso f u p).inv =
      eqToHom (congrArg₂ (· ⊗ ·) (congrArg f (congrArg u hpq))
        (congrArg (liftVec f) (congrArg (u ∘ ·) (congrArg Fin.succAbove hpq)))) ≫
        (extractIso f u q).inv := by
  subst hpq; simp
private lemma equivIso_refl (f : C → D) :
    ∀ {n : ℕ} (u : Fin n → C) (h : ∀ i, u (Equiv.refl _ i) = u i),
      (equivIso f u u (Equiv.refl _) h).hom = 𝟙 _
  | 0, u, _ => by simp [equivIso]
  | n + 1, u, h => by
    rw [equivIso_succ]
    have her : erasePerm (Equiv.refl (Fin (n + 1))) 0 = Equiv.refl _ := by
      refine Equiv.ext fun j ↦ Fin.succAbove_right_injective (p := 0) ?_
      simpa using erasePerm_succAbove (Equiv.refl (Fin (n + 1))) 0 j
    have hv : u ∘ ((Equiv.refl (Fin (n + 1))) 0).succAbove = u ∘ Fin.succ := by
      simp [Fin.succAbove_zero]
    rw [equivIso_congr f rfl hv her (he₂ := fun _ ↦ by rfl),
      equivIso_refl f (u ∘ Fin.succ) (fun _ ↦ rfl)]
    simp only [eqToHom_refl, Category.id_comp]
    rw [extractIso_inv_congr_idx f u (Equiv.refl_apply 0), extractIso_zero_inv, eqToHom_tensorHom]
    simp only [eqToHom_trans, eqToHom_refl]
private lemma erasePerm_trans {n : ℕ} (e₁ e₂ : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    erasePerm (e₁.trans e₂) r = (erasePerm e₁ r).trans (erasePerm e₂ (e₁ r)) := by
  refine Equiv.ext fun j ↦ (e₂ (e₁ r)).succAbove_right_injective ?_
  conv_lhs => rw [← Equiv.trans_apply e₁ e₂ r]
  rw [erasePerm_succAbove, Equiv.trans_apply, Equiv.trans_apply, erasePerm_succAbove,
    erasePerm_succAbove]
private lemma erasePerm_comm {n : ℕ} (e : Equiv.Perm (Fin (n + 2))) (q : Fin (n + 1)) :
    erasePerm (erasePerm e 0) q = erasePerm (erasePerm e q.succ) 0 := by
  refine Equiv.ext fun i ↦ ?_
  have hne : e 0 ≠ e q.succ := e.injective.ne (Fin.succ_ne_zero q).symm
  set k := (finSuccAboveEquiv (e 0)).symm ⟨e q.succ, hne.symm⟩
  have hk : erasePerm e 0 q = k := by
    apply (e 0).succAbove_right_injective
    rw [erasePerm_succAbove, Fin.succAbove_zero, succAbove_finSuccAbove_symm hne]
  have hk' : erasePerm e q.succ 0 = k.predAbove (e 0) := by
    apply (e q.succ).succAbove_right_injective
    rw [erasePerm_succAbove, Fin.succ_succAbove_zero, predAbove_finSuccAbove_symm hne]
    exact (succAbove_finSuccAbove_symm hne.symm).symm
  have hk'' : e q.succ = (e 0).succAbove k := (succAbove_finSuccAbove_symm hne).symm
  apply k.succAbove_right_injective
  apply (e 0).succAbove_right_injective
  calc
    (e 0).succAbove (k.succAbove (erasePerm (erasePerm e 0) q i))
      = (e 0).succAbove (erasePerm e 0 (q.succAbove i)) := by rw [← hk, erasePerm_succAbove]
    _ = e (q.succAbove i).succ := by rw [erasePerm_succAbove, Fin.succAbove_zero]
    _ = e (q.succ.succAbove i.succ) := by rw [Fin.succ_succAbove_succ]
    _ = (e q.succ).succAbove (erasePerm e q.succ i.succ) := (erasePerm_succAbove e q.succ _).symm
    _ = (e q.succ).succAbove ((erasePerm e q.succ 0).succAbove
          (erasePerm (erasePerm e q.succ) 0 i)) := by
        rw [erasePerm_zero_succAbove (erasePerm e q.succ) i]
    _ = (e 0).succAbove (k.succAbove (erasePerm (erasePerm e q.succ) 0 i)) := by
        conv_lhs => rw [hk'', hk']
        exact Fin.succAbove_succAbove_succAbove_predAbove (e 0) k
          ((erasePerm (erasePerm e q.succ) 0) i)
private lemma extractIso_equivIso (f : C → D) :
    ∀ {n : ℕ} (u v : Fin (n + 1) → C) (e : Equiv.Perm (Fin (n + 1)))
      (he : ∀ i, v (e i) = u i) (r : Fin (n + 1)),
      (equivIso f u v e he).hom ≫ (extractIso f v (e r)).hom =
        (extractIso f u r).hom ≫
          (eqToHom (congrArg f (he r).symm) ⊗ₘ
            (equivIso f (u ∘ r.succAbove) (v ∘ (e r).succAbove) (erasePerm e r)
              (fun j ↦ (congrArg v (erasePerm_succAbove e r j)).trans (he _))).hom)
  | n, u, v, e, he, r => by
    induction r using Fin.cases with
    | zero =>
      rw [equivIso_succ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        extractIso_zero]
      have hu0 : u ∘ Fin.succ = u ∘ (0 : Fin (n + 1)).succAbove := by rw [Fin.succAbove_zero]
      have he0 :
          ∀ i, (v ∘ (e 0).succAbove) (erasePerm e 0 i) =
            (u ∘ (0 : Fin (n + 1)).succAbove) i :=
        fun j ↦ (congrArg v (erasePerm_succAbove e 0 j)).trans (he _)
      rw [equivIso_congr f hu0 rfl rfl (he₂ := he0)]
      simp only [eqToHom_refl, Category.comp_id]
      rw [← Category.id_comp (eqToHom (congrArg f (he 0).symm)), ← tensorHom_comp_tensorHom,
        ← Category.assoc]
      simp only [id_tensorHom, eqToHom_whiskerLeft_eq, Category.id_comp, Category.assoc,
        eqToHom_trans_assoc]
    | succ q =>
      cases n with
      | zero => exact q.elim0
      | succ m =>
        have ih := extractIso_equivIso f (u ∘ Fin.succ) (v ∘ (e 0).succAbove) (erasePerm e 0)
          (fun j ↦ (congrArg v (erasePerm_zero_succAbove e j)).trans (he j.succ)) q
        have hne : e 0 ≠ e q.succ := e.injective.ne (Fin.succ_ne_zero q).symm
        set p₀ := e 0
        set p₁ := e q.succ
        set k := (finSuccAboveEquiv p₀).symm ⟨p₁, hne.symm⟩
        have hk : erasePerm e 0 q = k := by
          apply p₀.succAbove_right_injective
          rw [erasePerm_succAbove, Fin.succAbove_zero, succAbove_finSuccAbove_symm hne]
        rw [equivIso_succ, Category.assoc, Category.assoc, extractIso_inv_hom_ne f v hne,
          ← Category.assoc _ _ (f (v p₁) ◁ _)]
        slice_lhs 2 3 => rw [tensor_whiskerLeft_eq _ _ (extractIso f (v ∘ p₀.succAbove) k).hom]
        have he' : ∀ j, ((v ∘ p₀.succAbove) ∘ k.succAbove) (erasePerm (erasePerm e 0) q j) =
            ((u ∘ Fin.succ) ∘ q.succAbove) j := by
          intro j; rw [← hk]
          exact (congrArg (v ∘ p₀.succAbove) (erasePerm_succAbove (erasePerm e 0) q j)).trans
            ((congrArg v (erasePerm_zero_succAbove e (q.succAbove j))).trans
              (he (q.succAbove j).succ))
        have ih' : (equivIso f (u ∘ Fin.succ) (v ∘ p₀.succAbove) (erasePerm e 0)
              (fun j ↦ (congrArg v (erasePerm_zero_succAbove e j)).trans (he j.succ))).hom ≫
            (extractIso f (v ∘ p₀.succAbove) k).hom =
              (extractIso f (u ∘ Fin.succ) q).hom ≫
                (eqToHom
                  (congrArg f (by dsimp; rw [← hk, erasePerm_zero_succAbove, he q.succ])) ⊗ₘ
                  (equivIso f ((u ∘ Fin.succ) ∘ q.succAbove) ((v ∘ p₀.succAbove) ∘ k.succAbove)
                    (erasePerm (erasePerm e 0) q) he').hom) := by
          have hexk : ∀ k' (hk' : erasePerm e 0 q = k'),
              (extractIso f (v ∘ p₀.succAbove) k').hom =
                (extractIso f (v ∘ p₀.succAbove) (erasePerm e 0 q)).hom ≫
                  (eqToHom (congrArg (fun x ↦ f ((v ∘ p₀.succAbove) x)) hk') ⊗ₘ
                    eqToHom
                      (congrArg (fun x ↦ liftVec f ((v ∘ p₀.succAbove) ∘ x.succAbove)) hk')) := by
            rintro _ rfl; simp
          rw [hexk k hk, ← Category.assoc, ih, Category.assoc, tensorHom_comp_tensorHom,
            equivIso_congr f (u₂ := (u ∘ Fin.succ) ∘ q.succAbove)
              (v₂ := (v ∘ p₀.succAbove) ∘ k.succAbove) rfl
              (congrArg (fun x ↦ (v ∘ p₀.succAbove) ∘ x.succAbove) hk) rfl (he₂ := he')]
          simp
        slice_lhs 2 2 => rw [ih']
        simp only [MonoidalCategory.whiskerLeft_comp, eqToHom_tensorHom, Category.assoc]
        have hhead : f (u 0) = f (v p₀) := congrArg f (he 0).symm
        slice_lhs 4 7 =>
          rw [eqToHom_whiskerRight_eq hhead, eqToHom_swap_right hhead
            (rfl : f ((v ∘ p₀.succAbove) k) = f ((v ∘ p₀.succAbove) k))
            (rfl : liftVec f ((v ∘ p₀.succAbove) ∘ k.succAbove) =
              liftVec f ((v ∘ p₀.succAbove) ∘ k.succAbove))]
        simp only [Category.assoc, eqToHom_trans_assoc]
        slice_lhs 3 6 => rw [whiskerLeft_tensor_swap]
        rw [extractIso_succ]
        simp only [Category.assoc]
        refine congrArg (eqToHom (liftVec_succ f u) ≫
          f (u 0) ◁ (extractIso f (u ∘ Fin.succ) q).hom ≫
          (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ ·) ?_
        have h2 : erasePerm e q.succ 0 = (finSuccAboveEquiv p₁).symm ⟨p₀, hne⟩ := by
          apply p₁.succAbove_right_injective
          rw [erasePerm_succAbove, Fin.succ_succAbove_zero, succAbove_finSuccAbove_symm hne.symm]
        have hvL : (v ∘ p₀.succAbove) ∘ k.succAbove =
            (v ∘ p₁.succAbove) ∘ (erasePerm e q.succ 0).succAbove := by
          ext i; rw [h2]; exact congrFun (succAbove_comm_finSuccAbove v hne) i
        have he₂L : ∀ j, ((v ∘ p₁.succAbove) ∘ (erasePerm e q.succ 0).succAbove)
              (erasePerm (erasePerm e q.succ) 0 j) = ((u ∘ q.succ.succAbove) ∘ Fin.succ) j :=
          fun j ↦ (congrArg (v ∘ p₁.succAbove)
            (erasePerm_zero_succAbove (erasePerm e q.succ) j)).trans
            ((congrArg v (erasePerm_succAbove e q.succ j.succ)).trans (he _))
        rw [equivIso_congr f (u₂ := (u ∘ q.succ.succAbove) ∘ Fin.succ)
          (v₂ := (v ∘ p₁.succAbove) ∘ (erasePerm e q.succ 0).succAbove)
          (show (u ∘ Fin.succ) ∘ q.succAbove = (u ∘ q.succ.succAbove) ∘ Fin.succ from
            funext fun i ↦ congrArg u (Fin.succ_succAbove_succ q i).symm)
          hvL (erasePerm_comm e q) (he₂ := he₂L),
          equivIso_succ f (u ∘ q.succ.succAbove) (v ∘ p₁.succAbove) (erasePerm e q.succ),
          extractIso_inv_congr_idx f (v ∘ p₁.succAbove) h2,
          eqToHom_tensorHom_eq_whiskerLeft', eqToHom_tensorHom_eq_whiskerLeft',
          eqToHom_tensorHom_eq_whiskerLeft,
          whiskerLeft_obj_eq (show f ((u ∘ q.succ.succAbove) 0) = f (u 0) from
            congrArg (fun x ↦ f (u x)) (Fin.succ_succAbove_zero q)),
          whiskerLeft_obj_eq (show f ((v ∘ p₀.succAbove) k) = f (v p₁) from
            congrArg (fun x ↦ f (v x)) (succAbove_finSuccAbove_symm hne))]
        dsimp only [p₁]
        simp [MonoidalCategory.whiskerLeft_comp]
private lemma equivIso_trans (f : C → D) :
    ∀ {n : ℕ} (u v w : Fin n → C) (e₁ e₂ : Equiv.Perm (Fin n))
      (h₁ : ∀ i, v (e₁ i) = u i) (h₂ : ∀ i, w (e₂ i) = v i)
      (h₁₂ : ∀ i, w ((e₁.trans e₂) i) = u i),
      (equivIso f u v e₁ h₁).hom ≫ (equivIso f v w e₂ h₂).hom =
        (equivIso f u w (e₁.trans e₂) h₁₂).hom
  | 0, _, _, _, _, _, _, _, _ => by simp [equivIso]
  | n + 1, u, v, w, e₁, e₂, h₁, h₂, h₁₂ => by
    rw [equivIso_succ]
    have hex := extractIso_equivIso f v w e₂ h₂ (e₁ 0)
    rw [Category.assoc, Category.assoc,
      (Iso.inv_comp_eq _).mpr (by rw [← Category.assoc, (Iso.comp_inv_eq _).mpr hex.symm])]
    simp only [← Category.assoc, tensorHom_comp_tensorHom]
    rw [equivIso_trans f (u ∘ Fin.succ) (v ∘ (e₁ 0).succAbove) (w ∘ (e₂ (e₁ 0)).succAbove)
      (erasePerm e₁ 0) (erasePerm e₂ (e₁ 0)) _ _ (fun i ↦ by
        simp [Equiv.trans_apply, erasePerm_succAbove, h₁, h₂])]
    have hv : w ∘ (e₂ (e₁ 0)).succAbove = w ∘ ((e₁.trans e₂) 0).succAbove := by
      simp [Equiv.trans_apply]
    have he₂ : ∀ j, (w ∘ ((e₁.trans e₂) 0).succAbove) (erasePerm (e₁.trans e₂) 0 j) =
        (u ∘ Fin.succ) j :=
      fun j ↦ (congrArg w (erasePerm_zero_succAbove (e₁.trans e₂) j)).trans (h₁₂ j.succ)
    rw [equivIso_congr f rfl hv (erasePerm_trans e₁ e₂ 0).symm (he₂ := he₂)]
    simp only [eqToHom_refl, Category.id_comp, Category.assoc]
    rw [← Category.comp_id (eqToHom (congrArg f (h₁ 0).symm)),
      ← Category.comp_id (eqToHom (congrArg f (h₂ (e₁ 0)).symm)),
      ← tensorHom_comp_tensorHom_assoc]
    have hfst : eqToHom (congrArg f (h₁ 0).symm) ≫ eqToHom (congrArg f (h₂ (e₁ 0)).symm) =
        eqToHom (congrArg f (h₁₂ 0).symm) := eqToHom_trans _ _
    rw [equivIso_succ f u w (e₁.trans e₂) h₁₂]
    simp only [Category.assoc, Category.id_comp, tensorHom_comp_tensorHom_assoc,
      Equiv.trans_apply]
    simp [hfst]
omit [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D] in
private abbrev vecOf (xs : FreeSymMonCat C) : Fin xs.toList.length → C :=
  fun i ↦ xs.toList[i]
omit [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D] in
private lemma comp_finCongr_eq {n : ℕ} (u : Fin n → C) (h : n = n) : u ∘ ⇑(finCongr h) = u := by
  cases h; rfl
omit [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D] in
private lemma finCongr_trans_symm_apply {n m : ℕ} (e : Fin n ≃ Fin m) (h : n = m) (i : Fin n) :
    finCongr h ((e.trans (finCongr h.symm)) i) = e i := by
  cases h; dsimp only [Equiv.trans_apply]; rfl
omit [SymmetricCategory.{v₂} D] in
private lemma liftVec_comp_finCongr (f : C → D) {n m : ℕ} (v : Fin m → C) (h : n = m) :
    liftVec f (v ∘ finCongr h) = liftVec f v := by
  cases h; exact congrArg (liftVec f) (comp_finCongr_eq v rfl)
private def mapEquiv (f : C → D) {n m : ℕ} (u : Fin n → C) (v : Fin m → C) (e : Fin n ≃ Fin m)
    (he : ∀ i, v (e i) = u i) : liftVec f u ⟶ liftVec f v :=
  have hnm : n = m := Fin.equiv_iff_eq.mp ⟨e⟩
  (equivIso f u (v ∘ finCongr hnm) (e.trans (finCongr hnm.symm))
    (fun i ↦ (congrArg v (finCongr_trans_symm_apply e hnm i)).trans (he i))).hom ≫
    eqToHom (liftVec_comp_finCongr f v hnm)
private lemma mapEquiv_refl (f : C → D) {n : ℕ} (u : Fin n → C) :
    mapEquiv f u u (Equiv.refl (Fin n)) (fun _ ↦ rfl) = 𝟙 (liftVec f u) := by
  dsimp only [mapEquiv]
  rw [equivIso_congr f (u₂ := u) (v₂ := u) rfl (comp_finCongr_eq u _)
      (show (Equiv.refl (Fin n)).trans (finCongr _) = Equiv.refl (Fin n) by simp)
      (he₂ := fun i ↦ congrArg u (Equiv.refl_apply i)), equivIso_refl]; simp
private lemma mapEquiv_trans (f : C → D) {n m k : ℕ} (u : Fin n → C) (v : Fin m → C)
    (w : Fin k → C) (e₁ : Fin n ≃ Fin m) (e₂ : Fin m ≃ Fin k)
    (h₁ : ∀ i, v (e₁ i) = u i) (h₂ : ∀ j, w (e₂ j) = v j) :
    mapEquiv f u v e₁ h₁ ≫ mapEquiv f v w e₂ h₂ =
      mapEquiv f u w (e₁.trans e₂)
        (fun i ↦ (congrArg w (Equiv.trans_apply e₁ e₂ i)).trans ((h₂ (e₁ i)).trans (h₁ i))) := by
  have hnm : n = m := Fin.equiv_iff_eq.mp ⟨e₁⟩
  have hmk : m = k := Fin.equiv_iff_eq.mp ⟨e₂⟩
  subst hnm; subst hmk; dsimp only [mapEquiv]
  rw [equivIso_congr f (u₂ := u) (v₂ := v) rfl (comp_finCongr_eq v _)
      (show e₁.trans (finCongr _) = e₁ by simp) (he₂ := h₁),
    equivIso_congr f (u₂ := v) (v₂ := w) rfl (comp_finCongr_eq w _)
      (show e₂.trans (finCongr _) = e₂ by simp) (he₂ := h₂),
    equivIso_congr f (u₂ := u) (v₂ := w) rfl (comp_finCongr_eq w _)
      (show (e₁.trans e₂).trans (finCongr _) = e₁.trans e₂ by simp)
      (he₂ := fun i ↦ (congrArg w (Equiv.trans_apply e₁ e₂ i)).trans ((h₂ (e₁ i)).trans (h₁ i)))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [equivIso_trans]
private lemma mapEquiv_eq (f : C → D) {n m : ℕ} (u : Fin n → C) (v : Fin m → C)
    (e : Fin n ≃ Fin m) (he : ∀ i, v (e i) = u i) (h : n = m) :
    mapEquiv f u v e he =
      (equivIso f u (v ∘ finCongr h) (e.trans (finCongr h.symm))
        (fun i ↦ (congrArg v (finCongr_trans_symm_apply e h i)).trans (he i))).hom ≫
      eqToHom (liftVec_comp_finCongr f v h) := rfl

/-- Canonical extension functor `FreeSymMonCat C ⥤ D` associated to `f : C → D`, mapping a word
`(c₀, …, cₙ₋₁)` to the right-associated tensor product `f c₀ ⊗ (f c₁ ⊗ ⋯ ⊗ 𝟙_ D)`. -/
@[implicit_reducible]
def liftFunctor (f : C → D) : FreeSymMonCat C ⥤ D where
  obj xs := liftVec f (vecOf xs)
  map φ := mapEquiv f (vecOf _) (vecOf _) φ.toEquiv φ.map_get
  map_id xs := mapEquiv_refl f (vecOf xs)
  map_comp φ ψ := (mapEquiv_trans f _ _ _ φ.toEquiv ψ.toEquiv φ.map_get ψ.map_get).symm
private lemma liftFunctor_map_def (f : C → D) {xs ys : FreeSymMonCat C} (φ : xs ⟶ ys) :
    (liftFunctor f).map φ = mapEquiv f (vecOf xs) (vecOf ys) φ.toEquiv φ.map_get := rfl

@[simp] theorem liftFunctor_obj_mk_nil (f : C → D) : (liftFunctor f).obj (mk []) = 𝟙_ D :=
  (rfl : 𝟙_ D = (liftFunctor f).obj (mk [])).symm
@[simp] theorem liftFunctor_obj_unit (f : C → D) :
    (liftFunctor f).obj (𝟙_ (FreeSymMonCat C)) = 𝟙_ D := liftFunctor_obj_mk_nil f
theorem liftFunctor_obj_cons (f : C → D) (c : C) (cs : List C) :
    (liftFunctor f).obj (mk (c :: cs)) = f c ⊗ (liftFunctor f).obj (mk cs) := by
  change f c ⊗ liftVec f (vecOf (mk (c :: cs)) ∘ Fin.succ) = f c ⊗ liftVec f (vecOf (mk cs))
  congr 2
end LiftFunctor

/-! ### 2. Strict Symmetric Monoidal Universal Property (`liftStrict`) -/

section StrictHelpers
variable {E : Type*} [Category* E] [MonoidalCategory E] [MonoidalCategory.Strict E]
private lemma strict_associator_hom {X Y Z : E} :
    (α_ X Y Z).hom = eqToHom (MonoidalCategory.Strict.tensorObj_assoc X Y Z) :=
  congrArg Iso.hom (MonoidalCategory.Strict.associator_eqToIso X Y Z)
private lemma strict_associator_inv {X Y Z : E} :
    (α_ X Y Z).inv = eqToHom (MonoidalCategory.Strict.tensorObj_assoc X Y Z).symm := by
  rw [← cancel_epi (α_ X Y Z).hom, Iso.hom_inv_id, strict_associator_hom, eqToHom_trans,
    eqToHom_refl]
private lemma strict_leftUnitor_hom {X : E} :
    (λ_ X).hom = eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj X) :=
  congrArg Iso.hom (MonoidalCategory.Strict.leftUnitor_eqToIso X)
private lemma strict_rightUnitor_hom {X : E} :
    (ρ_ X).hom = eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit X) :=
  congrArg Iso.hom (MonoidalCategory.Strict.rightUnitor_eqToIso X)
private lemma strict_leftUnitor_inv {X : E} :
    (λ_ X).inv = eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj X).symm := by
  rw [← cancel_epi (λ_ X).hom, Iso.hom_inv_id, strict_leftUnitor_hom, eqToHom_trans, eqToHom_refl]
private lemma strict_rightUnitor_inv {X : E} :
    (ρ_ X).inv = eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit X).symm := by
  rw [← cancel_epi (ρ_ X).hom, Iso.hom_inv_id, strict_rightUnitor_hom, eqToHom_trans, eqToHom_refl]
private lemma strict_whiskerLeft_unit {X Y : E} (g : X ⟶ Y) :
    𝟙_ E ◁ g = eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj X) ≫ g ≫
      eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj Y).symm := by
  rw [← cancel_mono (eqToHom (MonoidalCategory.Strict.tensorUnit_tensorObj Y)), Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, ← strict_leftUnitor_hom,
    ← strict_leftUnitor_hom, MonoidalCategory.leftUnitor_naturality]
private lemma strict_whiskerRight_unit {X Y : E} (g : X ⟶ Y) :
    g ▷ 𝟙_ E = eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit X) ≫ g ≫
      eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit Y).symm := by
  rw [whiskerRight_id, strict_rightUnitor_hom, strict_rightUnitor_inv]
private lemma strict_whisker_assoc_left (A B : E) {X Y : E} (g : X ⟶ Y) :
    (A ⊗ B) ◁ g = eqToHom (MonoidalCategory.Strict.tensorObj_assoc A B X) ≫ (A ◁ (B ◁ g)) ≫
      eqToHom (MonoidalCategory.Strict.tensorObj_assoc A B Y).symm := by
  rw [tensor_whiskerLeft, strict_associator_hom, strict_associator_inv]
private lemma strict_braiding_unit_left [BraidedCategory E] (X : E) :
    (β_ (𝟙_ E) X).hom = eqToHom ((MonoidalCategory.Strict.tensorUnit_tensorObj X).trans
      (MonoidalCategory.Strict.tensorObj_tensorUnit X).symm) := by
  rw [braiding_tensorUnit_left, strict_leftUnitor_hom, strict_rightUnitor_inv, eqToHom_trans]
private lemma strict_braiding_unit_right [BraidedCategory E] (X : E) :
    (β_ X (𝟙_ E)).hom = eqToHom ((MonoidalCategory.Strict.tensorObj_tensorUnit X).trans
      (MonoidalCategory.Strict.tensorUnit_tensorObj X).symm) := by
  rw [braiding_tensorUnit_right, strict_rightUnitor_hom, strict_leftUnitor_inv, eqToHom_trans]
omit [MonoidalCategory.Strict E] in
private lemma braiding_whiskerRight_congr [BraidedCategory E] {X X' Y Y' W W' : E}
    (hX : X = X') (hY : Y = Y') (hW : W = W') :
    (β_ X Y).hom ▷ W =
      eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hX hY) hW) ≫
        ((β_ X' Y').hom ▷ W') ≫
        eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hY hX) hW).symm := by
  subst hX; subst hY; subst hW; simp
private lemma strict_braiding_right_whisker [BraidedCategory E] (A B₁ B₂ W : E) :
    (β_ A (B₁ ⊗ B₂)).hom ▷ W =
      eqToHom ((congrArg (· ⊗ W) (MonoidalCategory.Strict.tensorObj_assoc A B₁ B₂).symm).trans
          (MonoidalCategory.Strict.tensorObj_assoc (A ⊗ B₁) B₂ W)) ≫
        ((β_ A B₁).hom ▷ (B₂ ⊗ W)) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc B₁ A (B₂ ⊗ W)) ≫
        (B₁ ◁ (eqToHom (MonoidalCategory.Strict.tensorObj_assoc A B₂ W).symm ≫
          ((β_ A B₂).hom ▷ W) ≫ eqToHom (MonoidalCategory.Strict.tensorObj_assoc B₂ A W))) ≫
        eqToHom ((congrArg (B₁ ⊗ ·) (MonoidalCategory.Strict.tensorObj_assoc B₂ A W).symm).trans
          ((MonoidalCategory.Strict.tensorObj_assoc B₁ (B₂ ⊗ A) W).symm.trans
            (congrArg (· ⊗ W) (MonoidalCategory.Strict.tensorObj_assoc B₁ B₂ A).symm))) := by
  have hw1 : ((β_ A B₁).hom ▷ B₂) ▷ W =
      eqToHom (MonoidalCategory.Strict.tensorObj_assoc (A ⊗ B₁) B₂ W) ≫
        ((β_ A B₁).hom ▷ (B₂ ⊗ W)) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc (B₁ ⊗ A) B₂ W).symm := by
    rw [whiskerRight_tensor_symm, strict_associator_hom, strict_associator_inv]
  have hw2 : (B₁ ◁ (β_ A B₂).hom) ▷ W =
      eqToHom (MonoidalCategory.Strict.tensorObj_assoc B₁ (A ⊗ B₂) W) ≫
        (B₁ ◁ ((β_ A B₂).hom ▷ W)) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc B₁ (B₂ ⊗ A) W).symm := by
    rw [whisker_assoc, strict_associator_hom, strict_associator_inv]
  rw [braiding_tensor_right_hom, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    comp_whiskerRight, strict_associator_inv, strict_associator_hom, strict_associator_inv, hw1,
    hw2]
  simp [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
private lemma strict_braiding_left_whisker [BraidedCategory E] (A₁ A₂ B W : E) :
    (β_ (A₁ ⊗ A₂) B).hom ▷ W =
      eqToHom ((congrArg (· ⊗ W) (MonoidalCategory.Strict.tensorObj_assoc A₁ A₂ B)).trans
          ((MonoidalCategory.Strict.tensorObj_assoc A₁ (A₂ ⊗ B) W).trans
            (congrArg (A₁ ⊗ ·) (MonoidalCategory.Strict.tensorObj_assoc A₂ B W)))) ≫
        (A₁ ◁ (eqToHom (MonoidalCategory.Strict.tensorObj_assoc A₂ B W).symm ≫
          ((β_ A₂ B).hom ▷ W) ≫ eqToHom (MonoidalCategory.Strict.tensorObj_assoc B A₂ W))) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc A₁ B (A₂ ⊗ W)).symm ≫
        ((β_ A₁ B).hom ▷ (A₂ ⊗ W)) ≫
        eqToHom ((MonoidalCategory.Strict.tensorObj_assoc (B ⊗ A₁) A₂ W).symm.trans
          (congrArg (· ⊗ W) (MonoidalCategory.Strict.tensorObj_assoc B A₁ A₂))) := by
  have hw1 : (A₁ ◁ (β_ A₂ B).hom) ▷ W =
      eqToHom (MonoidalCategory.Strict.tensorObj_assoc A₁ (A₂ ⊗ B) W) ≫
        (A₁ ◁ ((β_ A₂ B).hom ▷ W)) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc A₁ (B ⊗ A₂) W).symm := by
    rw [whisker_assoc, strict_associator_hom, strict_associator_inv]
  have hw2 : ((β_ A₁ B).hom ▷ A₂) ▷ W =
      eqToHom (MonoidalCategory.Strict.tensorObj_assoc (A₁ ⊗ B) A₂ W) ≫
        ((β_ A₁ B).hom ▷ (A₂ ⊗ W)) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc (B ⊗ A₁) A₂ W).symm := by
    rw [whiskerRight_tensor_symm, strict_associator_hom, strict_associator_inv]
  rw [braiding_tensor_left_hom, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    comp_whiskerRight, strict_associator_hom, strict_associator_inv, strict_associator_hom, hw1,
    hw2]
  simp [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]

end StrictHelpers

section ListHelpers
variable {C : Type u₁}
private lemma mk_cons_eq_of_tensor (c : C) (cs : List C) : mk (c :: cs) = of c ⊗ mk cs := by
  rw [of_def]; rfl
private lemma toEquiv_comp_val {xs ys zs : FreeSymMonCat C} (g : xs ⟶ ys) (h : ys ⟶ zs)
    (i : Fin xs.toList.length) :
    ((g ≫ h).toEquiv i : ℕ) = (h.toEquiv (g.toEquiv i) : ℕ) := rfl
private lemma toEquiv_eqToHom_val' {xs ys : FreeSymMonCat C} (h : xs = ys)
    (i : Fin xs.toList.length) : ((eqToHom h).toEquiv i : ℕ) = (i : ℕ) := by
  subst h; simp
private lemma of_whiskerLeft_val_zero (c : C) {xs ys : FreeSymMonCat C} (g : xs ⟶ ys)
    (i : Fin (of c ⊗ xs).toList.length) (hi : (i : ℕ) = 0) :
    ((of c ◁ g).toEquiv i : ℕ) = 0 := by
  have h1 : (of c).toList.length = 1 := rfl
  have h : i = Fin.cast (tensorObj_length (of c) xs).symm
      (Fin.castAdd xs.toList.length ⟨0, h1 ▸ Nat.zero_lt_one⟩) := Fin.ext hi
  rw [h, toEquiv_whiskerLeft_castAdd]; rfl
private lemma of_whiskerLeft_val_succ (c : C) {xs ys : FreeSymMonCat C} (g : xs ⟶ ys)
    (i : Fin (of c ⊗ xs).toList.length) (j : Fin xs.toList.length) (hi : (i : ℕ) = (j : ℕ) + 1) :
    ((of c ◁ g).toEquiv i : ℕ) = (g.toEquiv j : ℕ) + 1 := by
  have h : i = Fin.cast (tensorObj_length (of c) xs).symm (Fin.natAdd (of c).toList.length j) :=
    Fin.ext (by simp [of_toList, tensorObj_toList]; omega)
  rw [h, toEquiv_whiskerLeft_natAdd]; simp [of_toList, tensorObj_toList]
private lemma braid_of_whiskerRight_val_0 (c d : C) (ws : FreeSymMonCat C)
    (i : Fin ((of c ⊗ of d) ⊗ ws).toList.length) (hi : (i : ℕ) = 0) :
    (((β_ (of c) (of d)).hom ▷ ws).toEquiv i : ℕ) = 1 := by
  have h1 : (of c).toList.length = 1 := rfl
  have h : i = Fin.cast (tensorObj_length (of c ⊗ of d) ws).symm
      (Fin.castAdd ws.toList.length (Fin.cast (tensorObj_length (of c) (of d)).symm
        (Fin.castAdd (of d).toList.length ⟨0, h1 ▸ Nat.zero_lt_one⟩))) := Fin.ext hi
  rw [h, toEquiv_whiskerRight_castAdd, toEquiv_braiding_hom_castAdd]; rfl
private lemma braid_of_whiskerRight_val_1 (c d : C) (ws : FreeSymMonCat C)
    (i : Fin ((of c ⊗ of d) ⊗ ws).toList.length) (hi : (i : ℕ) = 1) :
    (((β_ (of c) (of d)).hom ▷ ws).toEquiv i : ℕ) = 0 := by
  have h1 : (of d).toList.length = 1 := rfl
  have h : i = Fin.cast (tensorObj_length (of c ⊗ of d) ws).symm
      (Fin.castAdd ws.toList.length (Fin.cast (tensorObj_length (of c) (of d)).symm
        (Fin.natAdd (of c).toList.length ⟨0, h1 ▸ Nat.zero_lt_one⟩))) := Fin.ext hi
  rw [h, toEquiv_whiskerRight_castAdd, toEquiv_braiding_hom_natAdd]; rfl
private lemma braid_of_whiskerRight_val_add2 (c d : C) (ws : FreeSymMonCat C)
    (i : Fin ((of c ⊗ of d) ⊗ ws).toList.length) (k : Fin ws.toList.length)
    (hi : (i : ℕ) = (k : ℕ) + 2) :
    (((β_ (of c) (of d)).hom ▷ ws).toEquiv i : ℕ) = (k : ℕ) + 2 := by
  have h : i = Fin.cast (tensorObj_length (of c ⊗ of d) ws).symm
      (Fin.natAdd (of c ⊗ of d).toList.length k) :=
    Fin.ext (by simp [of_toList, tensorObj_toList]; omega)
  rw [h, toEquiv_whiskerRight_natAdd]; simp [of_toList, tensorObj_toList]
end ListHelpers

section LiftStrict
variable {C : Type u₁} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
  [SymmetricCategory.{v₂} D] [MonoidalCategory.Strict D]
/-- Braided strict monoidal extension functor `FreeSymMonCat C ⥤ D` associated to `f : C → D` when
`D` is a strict symmetric monoidal category. -/
abbrev liftStrict (f : C → D) : FreeSymMonCat C ⥤ D := liftFunctor f
theorem liftFunctor_obj_of (f : C → D) (c : C) : (liftFunctor f).obj (of c) = f c := by
  rw [of_def, liftFunctor_obj_cons, liftFunctor_obj_mk_nil]
  exact MonoidalCategory.Strict.tensorObj_tensorUnit (f c)
@[simp] theorem liftStrict_obj_of (f : C → D) (c : C) : (liftStrict f).obj (of c) = f c :=
  liftFunctor_obj_of f c
theorem liftFunctor_obj_tensor (f : C → D) (xs ys : FreeSymMonCat C) :
    (liftFunctor f).obj (xs ⊗ ys) = (liftFunctor f).obj xs ⊗ (liftFunctor f).obj ys := by
  rcases xs with ⟨l⟩; induction l with
  | nil => exact (MonoidalCategory.Strict.tensorUnit_tensorObj ((liftFunctor f).obj ys)).symm
  | cons c cs ih =>
    change (liftFunctor f).obj (mk (c :: (cs ++ ys.toList))) =
      (liftFunctor f).obj (mk (c :: cs)) ⊗ (liftFunctor f).obj ys
    rw [liftFunctor_obj_cons, liftFunctor_obj_cons, show mk (cs ++ ys.toList) = mk cs ⊗ ys from rfl,
      ih, MonoidalCategory.Strict.tensorObj_assoc]

@[reassoc]
private lemma liftFunctor_whiskerLeft_of (f : C → D) (c : C) {xs ys : FreeSymMonCat C}
    (φ : xs ⟶ ys) :
    (liftFunctor f).obj (of c) ◁ (liftFunctor f).map φ ≫
        eqToHom (liftFunctor_obj_tensor f (of c) ys).symm =
      eqToHom (liftFunctor_obj_tensor f (of c) xs).symm ≫ (liftFunctor f).map (of c ◁ φ) := by
  rcases xs with ⟨lx⟩; rcases ys with ⟨ly⟩
  let hcx := mk_cons_eq_of_tensor c lx
  let hcy := mk_cons_eq_of_tensor c ly
  let φ' : mk (c :: lx) ⟶ mk (c :: ly) := eqToHom hcx ≫ (of c ◁ φ) ≫ eqToHom hcy.symm
  have hφ' : of c ◁ φ = eqToHom hcx.symm ≫ φ' ≫ eqToHom hcy := by simp [φ']
  rw [hφ', Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  have h1 : lx.length = ly.length := Fin.equiv_iff_eq.mp ⟨φ.toEquiv⟩
  have h2 : (c :: lx).length = (c :: ly).length := Fin.equiv_iff_eq.mp ⟨φ'.toEquiv⟩
  rw [liftFunctor_map_def f φ, liftFunctor_map_def f φ',
    mapEquiv_eq f _ _ _ _ h1, mapEquiv_eq f _ _ _ _ h2]
  let e' : Equiv.Perm (Fin (lx.length + 1)) := φ'.toEquiv.trans (finCongr h2.symm)
  have he0 : e' 0 = 0 := Fin.ext <| by
    change (φ'.toEquiv 0 : ℕ) = 0
    dsimp only [φ']
    rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_eqToHom_val']
    exact of_whiskerLeft_val_zero c φ _ (toEquiv_eqToHom_val' hcx 0)
  have her : erasePerm e' 0 = φ.toEquiv.trans (finCongr h1.symm) := by
    refine Equiv.ext fun j ↦ ?_
    apply Fin.succ_injective
    have hj := erasePerm_zero_succAbove e' j
    rw [he0, Fin.succAbove_zero] at hj; rw [hj]; apply Fin.ext
    change (φ'.toEquiv j.succ : ℕ) = (φ.toEquiv j : ℕ) + 1
    dsimp only [φ']
    rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_eqToHom_val']
    exact of_whiskerLeft_val_succ c φ _ j (toEquiv_eqToHom_val' hcx j.succ)
  rw [equivIso_succ]
  have hv : (vecOf (mk (c :: ly)) ∘ finCongr h2) ∘ (e' 0).succAbove =
      vecOf (mk ly) ∘ finCongr h1 := by
    rw [he0, Fin.succAbove_zero]; ext j
    change (c :: ly)[(finCongr h2 j.succ : ℕ)] = ly[(finCongr h1 j : ℕ)]; simp
  rw [equivIso_congr f (u₂ := vecOf (mk lx)) (v₂ := vecOf (mk ly) ∘ finCongr h1)
      (rfl : vecOf (mk (c :: lx)) ∘ Fin.succ = vecOf (mk lx)) hv her
      (he₂ := fun i ↦
        (congrArg (vecOf (mk ly)) (finCongr_trans_symm_apply φ.toEquiv h1 i)).trans (φ.map_get i)),
    extractIso_inv_congr_idx f (vecOf (mk (c :: ly)) ∘ finCongr h2) he0,
    extractIso_zero_inv, whiskerLeft_obj_eq (liftFunctor_obj_of f c),
    eqToHom_tensorHom_eq_whiskerLeft]
  simp only [MonoidalCategory.whiskerLeft_comp, eqToHom_whiskerLeft_eq, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rfl
/-- `FreeSymMonCat.liftFunctor f` commutes with left whiskering up to `liftFunctor_obj_tensor`. -/
theorem liftFunctor_whiskerLeft (f : C → D) {xs ys : FreeSymMonCat C}
    (zs : FreeSymMonCat C) (φ : xs ⟶ ys) :
    (liftFunctor f).obj zs ◁ (liftFunctor f).map φ ≫
        eqToHom (liftFunctor_obj_tensor f zs ys).symm =
      eqToHom (liftFunctor_obj_tensor f zs xs).symm ≫ (liftFunctor f).map (zs ◁ φ) := by
  rcases zs with ⟨lz⟩
  induction lz with
  | nil =>
    have hnil : mk ([] : List C) = 𝟙_ (FreeSymMonCat C) := rfl
    rw [hnil, whiskerLeft_obj_eq (liftFunctor_obj_unit f),
      strict_whiskerLeft_unit, strict_whiskerLeft_unit φ, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map]
    simp
  | cons c cs ih =>
    have hcons := mk_cons_eq_of_tensor c cs
    have hwl := liftFunctor_whiskerLeft_of f c (mk cs ◁ φ)
    have hwl' : (liftFunctor f).map (of c ◁ (mk cs ◁ φ)) =
        eqToHom (liftFunctor_obj_tensor f (of c) _) ≫
          ((liftFunctor f).obj (of c) ◁ (liftFunctor f).map (mk cs ◁ φ)) ≫
          eqToHom (liftFunctor_obj_tensor f (of c) _).symm := by
      rw [← cancel_epi (eqToHom (liftFunctor_obj_tensor f (of c) _).symm), ← hwl]; simp
    have ih' : (liftFunctor f).map (mk cs ◁ φ) =
        eqToHom (liftFunctor_obj_tensor f (mk cs) xs) ≫
          ((liftFunctor f).obj (mk cs) ◁ (liftFunctor f).map φ) ≫
          eqToHom (liftFunctor_obj_tensor f (mk cs) ys).symm := by
      rw [← cancel_epi (eqToHom (liftFunctor_obj_tensor f (mk cs) xs).symm), ← ih]; simp
    rw [hcons, strict_whisker_assoc_left (of c) (mk cs) φ, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map, hwl', ih',
      whiskerLeft_obj_eq (liftFunctor_obj_tensor f (of c) (mk cs)), strict_whisker_assoc_left]
    simp [MonoidalCategory.whiskerLeft_comp]
private lemma liftFunctor_swapHead (f : C → D) (c d : C) (ws : FreeSymMonCat C) :
    (liftFunctor f).map ((β_ (of c) (of d)).hom ▷ ws) =
      eqToHom ((liftFunctor_obj_tensor f (of c ⊗ of d) ws).trans
          (congrArg (· ⊗ (liftFunctor f).obj ws) (liftFunctor_obj_tensor f (of c) (of d)))) ≫
        ((β_ ((liftFunctor f).obj (of c)) ((liftFunctor f).obj (of d))).hom ▷
          (liftFunctor f).obj ws) ≫
        eqToHom ((liftFunctor_obj_tensor f (of d ⊗ of c) ws).trans
          (congrArg (· ⊗ (liftFunctor f).obj ws)
            (liftFunctor_obj_tensor f (of d) (of c)))).symm := by
  rcases ws with ⟨lw⟩
  have hcd : mk (c :: d :: lw) = (of c ⊗ of d) ⊗ mk lw := by rw [of_def, of_def]; rfl
  have hdc : mk (d :: c :: lw) = (of d ⊗ of c) ⊗ mk lw := by rw [of_def, of_def]; rfl
  let φ : (of c ⊗ of d) ⊗ mk lw ⟶ (of d ⊗ of c) ⊗ mk lw := (β_ (of c) (of d)).hom ▷ mk lw
  let φ' : mk (c :: d :: lw) ⟶ mk (d :: c :: lw) := eqToHom hcd ≫ φ ≫ eqToHom hdc.symm
  have hφ : φ = eqToHom hcd.symm ≫ φ' ≫ eqToHom hdc := by simp [φ']
  change (liftFunctor f).map φ = _
  rw [hφ, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  let u := vecOf (mk (c :: d :: lw))
  let v := vecOf (mk (d :: c :: lw))
  rw [liftFunctor_map_def f φ', mapEquiv_eq f u v φ'.toEquiv φ'.map_get rfl]
  let e' : Equiv.Perm (Fin (lw.length + 1 + 1)) := φ'.toEquiv.trans (finCongr rfl)
  have he0 : e' 0 = (0 : Fin (lw.length + 1)).succ := Fin.ext <| by
    change (φ'.toEquiv 0 : ℕ) = 1
    dsimp only [φ', φ]
    rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_eqToHom_val']
    exact braid_of_whiskerRight_val_0 c d (mk lw) _ (toEquiv_eqToHom_val' hcd 0)
  have her : erasePerm e' 0 = Equiv.refl _ := by
    refine Equiv.ext fun j ↦ ((0 : Fin (lw.length + 1)).succ).succAbove_right_injective ?_
    have hj := erasePerm_zero_succAbove e' j
    rw [he0] at hj; rw [hj]
    induction j using Fin.cases with
    | zero =>
      rw [Equiv.refl_apply, Fin.succ_succAbove_zero]; apply Fin.ext
      change (φ'.toEquiv (0 : Fin (lw.length + 1)).succ : ℕ) = 0
      dsimp only [φ', φ]
      rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_eqToHom_val']
      exact braid_of_whiskerRight_val_1 c d (mk lw) _ (toEquiv_eqToHom_val' hcd _)
    | succ k =>
      rw [Equiv.refl_apply, Fin.succ_succAbove_succ, Fin.succAbove_zero]; apply Fin.ext
      change (φ'.toEquiv k.succ.succ : ℕ) = (k : ℕ) + 2
      dsimp only [φ', φ]
      rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_eqToHom_val']
      exact braid_of_whiskerRight_val_add2 c d (mk lw) _ k (toEquiv_eqToHom_val' hcd _)
  rw [equivIso_succ]
  have hv : (v ∘ finCongr rfl) ∘ (e' 0).succAbove = u ∘ Fin.succ := by
    rw [he0]; ext j; induction j using Fin.cases <;> rfl
  rw [equivIso_congr f (u₂ := u ∘ Fin.succ) (v₂ := u ∘ Fin.succ) rfl hv her
      (he₂ := fun i ↦ congrArg (u ∘ Fin.succ) (Equiv.refl_apply i)),
    equivIso_refl, extractIso_inv_congr_idx f (v ∘ finCongr rfl) he0]
  have hexv : ∀ {w : Fin (lw.length + 1 + 1) → C} (hw : w = v),
      (extractIso f w (0 : Fin (lw.length + 1)).succ).inv =
        eqToHom (congrArg₂ (· ⊗ ·)
          (congrArg (fun g : Fin (lw.length + 1 + 1) → C ↦ f (g (0 : Fin (lw.length + 1)).succ)) hw)
          (congrArg (liftVec f) (congrArg (· ∘ (0 : Fin (lw.length + 1)).succ.succAbove) hw))) ≫
          (extractIso f v (0 : Fin (lw.length + 1)).succ).inv ≫
          eqToHom (congrArg (liftVec f) hw.symm) :=
    fun hw ↦ by cases hw; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hex : (extractIso f v (0 : Fin (lw.length + 1)).succ).inv =
      eqToHom (liftVec_succ_succAbove f v 0).symm ≫
        (α_ (f (v (0 : Fin (lw.length + 1)).succ)) (f (v 0))
          (liftVec f ((v ∘ Fin.succ) ∘ (0 : Fin (lw.length + 1)).succAbove))).inv ≫
        ((β_ (f (v (0 : Fin (lw.length + 1)).succ)) (f (v 0))).hom ▷
          liftVec f ((v ∘ Fin.succ) ∘ (0 : Fin (lw.length + 1)).succAbove)) ≫
        (α_ (f (v 0)) (f (v (0 : Fin (lw.length + 1)).succ))
          (liftVec f ((v ∘ Fin.succ) ∘ (0 : Fin (lw.length + 1)).succAbove))).hom ≫
        (f (v 0) ◁ (extractIso f (v ∘ Fin.succ) 0).inv) ≫
        eqToHom (liftVec_succ f v).symm := by
    rw [← cancel_epi (extractIso f v (0 : Fin (lw.length + 1)).succ).hom, Iso.hom_inv_id,
      extractIso_succ' f v 0]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    slice_rhs 3 8 => rw [assoc_braid_assoc_inv]
    dsimp only [Function.comp]
    rw [Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
    simp
  rw [hexv (comp_finCongr_eq v rfl), hex, extractIso_zero_inv, strict_associator_inv,
    strict_associator_hom,
    braiding_whiskerRight_congr
      (show f (v (0 : Fin (lw.length + 1)).succ) = (liftFunctor f).obj (of c) from
        (liftFunctor_obj_of f c).symm)
      (show f (v 0) = (liftFunctor f).obj (of d) from (liftFunctor_obj_of f d).symm)
      (show liftVec f ((v ∘ Fin.succ) ∘ (0 : Fin (lw.length + 1)).succAbove) =
          (liftFunctor f).obj (mk lw) from
        congrArg (liftVec f) (funext fun _ ↦ rfl))]
  simp only [Category.id_comp, eqToHom_whiskerLeft_eq, eqToHom_trans, eqToHom_tensorHom,
    Category.assoc, eqToHom_trans_assoc]
private lemma liftFunctor_braiding_of_whiskerRight (f : C → D) (c : C)
    (ys ws : FreeSymMonCat C) :
    (liftFunctor f).map ((β_ (of c) ys).hom ▷ ws) =
      eqToHom ((liftFunctor_obj_tensor f (of c ⊗ ys) ws).trans
          (congrArg (· ⊗ (liftFunctor f).obj ws) (liftFunctor_obj_tensor f (of c) ys))) ≫
        ((β_ ((liftFunctor f).obj (of c)) ((liftFunctor f).obj ys)).hom ▷
          (liftFunctor f).obj ws) ≫
        eqToHom ((liftFunctor_obj_tensor f (ys ⊗ of c) ws).trans
          (congrArg (· ⊗ (liftFunctor f).obj ws) (liftFunctor_obj_tensor f ys (of c)))).symm := by
  rcases ys with ⟨ly⟩
  induction ly generalizing ws with
  | nil =>
    have hnil : mk ([] : List C) = 𝟙_ (FreeSymMonCat C) := rfl
    rw [hnil, strict_braiding_unit_right, eqToHom_whiskerRight_eq, eqToHom_map,
      braiding_whiskerRight_congr rfl (liftFunctor_obj_unit f) rfl,
      strict_braiding_unit_right, eqToHom_whiskerRight_eq]
    simp
  | cons d ds ih =>
    have hcons := mk_cons_eq_of_tensor d ds
    rw [hcons, strict_braiding_right_whisker (of c) (of d) (mk ds) ws]
    simp only [Functor.map_comp, eqToHom_map]
    rw [liftFunctor_swapHead]
    have hwl := liftFunctor_whiskerLeft_of f d
      (eqToHom (MonoidalCategory.Strict.tensorObj_assoc (of c) (mk ds) ws).symm ≫
        ((β_ (of c) (mk ds)).hom ▷ ws) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc (mk ds) (of c) ws))
    have hwl' : (liftFunctor f).map (of d ◁
        (eqToHom (MonoidalCategory.Strict.tensorObj_assoc (of c) (mk ds) ws).symm ≫
          ((β_ (of c) (mk ds)).hom ▷ ws) ≫
          eqToHom (MonoidalCategory.Strict.tensorObj_assoc (mk ds) (of c) ws))) =
        eqToHom (liftFunctor_obj_tensor f (of d) _) ≫
          ((liftFunctor f).obj (of d) ◁ ((liftFunctor f).map
            (eqToHom (MonoidalCategory.Strict.tensorObj_assoc (of c) (mk ds) ws).symm ≫
              ((β_ (of c) (mk ds)).hom ▷ ws) ≫
              eqToHom (MonoidalCategory.Strict.tensorObj_assoc (mk ds) (of c) ws)))) ≫
          eqToHom (liftFunctor_obj_tensor f (of d) _).symm := by
      rw [← cancel_epi (eqToHom (liftFunctor_obj_tensor f (of d) _).symm), ← hwl]; simp
    rw [hwl']
    simp only [Functor.map_comp, eqToHom_map, ih ws, MonoidalCategory.whiskerLeft_comp,
      eqToHom_whiskerLeft_eq, Category.assoc]
    rw [braiding_whiskerRight_congr rfl (liftFunctor_obj_tensor f (of d) (mk ds)) rfl,
      strict_braiding_right_whisker,
      braiding_whiskerRight_congr rfl rfl (liftFunctor_obj_tensor f (mk ds) ws)]
    simp [MonoidalCategory.whiskerLeft_comp]
private lemma liftFunctor_braiding_whiskerRight (f : C → D) (xs ys ws : FreeSymMonCat C) :
    (liftFunctor f).map ((β_ xs ys).hom ▷ ws) =
      eqToHom ((liftFunctor_obj_tensor f (xs ⊗ ys) ws).trans
          (congrArg (· ⊗ (liftFunctor f).obj ws) (liftFunctor_obj_tensor f xs ys))) ≫
        ((β_ ((liftFunctor f).obj xs) ((liftFunctor f).obj ys)).hom ▷
          (liftFunctor f).obj ws) ≫
        eqToHom ((liftFunctor_obj_tensor f (ys ⊗ xs) ws).trans
          (congrArg (· ⊗ (liftFunctor f).obj ws) (liftFunctor_obj_tensor f ys xs))).symm := by
  rcases xs with ⟨lx⟩
  induction lx generalizing ws with
  | nil =>
    have hnil : mk ([] : List C) = 𝟙_ (FreeSymMonCat C) := rfl
    rw [hnil, strict_braiding_unit_left, eqToHom_whiskerRight_eq, eqToHom_map,
      braiding_whiskerRight_congr (liftFunctor_obj_unit f) rfl rfl,
      strict_braiding_unit_left, eqToHom_whiskerRight_eq]
    simp
  | cons c cs ih =>
    have hcons := mk_cons_eq_of_tensor c cs
    rw [hcons, strict_braiding_left_whisker (of c) (mk cs) ys ws]
    simp only [Functor.map_comp, eqToHom_map]
    have hwl := liftFunctor_whiskerLeft_of f c
      (eqToHom (MonoidalCategory.Strict.tensorObj_assoc (mk cs) ys ws).symm ≫
        ((β_ (mk cs) ys).hom ▷ ws) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_assoc ys (mk cs) ws))
    have hwl' : (liftFunctor f).map (of c ◁
        (eqToHom (MonoidalCategory.Strict.tensorObj_assoc (mk cs) ys ws).symm ≫
          ((β_ (mk cs) ys).hom ▷ ws) ≫
          eqToHom (MonoidalCategory.Strict.tensorObj_assoc ys (mk cs) ws))) =
        eqToHom (liftFunctor_obj_tensor f (of c) _) ≫
          ((liftFunctor f).obj (of c) ◁ ((liftFunctor f).map
            (eqToHom (MonoidalCategory.Strict.tensorObj_assoc (mk cs) ys ws).symm ≫
              ((β_ (mk cs) ys).hom ▷ ws) ≫
              eqToHom (MonoidalCategory.Strict.tensorObj_assoc ys (mk cs) ws)))) ≫
          eqToHom (liftFunctor_obj_tensor f (of c) _).symm := by
      rw [← cancel_epi (eqToHom (liftFunctor_obj_tensor f (of c) _).symm), ← hwl]; simp
    rw [hwl', liftFunctor_braiding_of_whiskerRight]
    simp only [Functor.map_comp, eqToHom_map, ih ws, MonoidalCategory.whiskerLeft_comp,
      eqToHom_whiskerLeft_eq, Category.assoc]
    rw [braiding_whiskerRight_congr (liftFunctor_obj_tensor f (of c) (mk cs)) rfl rfl,
      strict_braiding_left_whisker,
      braiding_whiskerRight_congr rfl rfl (liftFunctor_obj_tensor f (mk cs) ws)]
    simp [MonoidalCategory.whiskerLeft_comp]
private lemma liftFunctor_map_braiding (f : C → D) (xs ys : FreeSymMonCat C) :
    (liftFunctor f).map (β_ xs ys).hom =
      eqToHom (liftFunctor_obj_tensor f xs ys) ≫
        (β_ ((liftFunctor f).obj xs) ((liftFunctor f).obj ys)).hom ≫
        eqToHom (liftFunctor_obj_tensor f ys xs).symm := by
  have h1 : (β_ xs ys).hom =
      eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit (xs ⊗ ys)).symm ≫
        ((β_ xs ys).hom ▷ 𝟙_ (FreeSymMonCat C)) ≫
        eqToHom (MonoidalCategory.Strict.tensorObj_tensorUnit (ys ⊗ xs)) := by
    rw [strict_whiskerRight_unit]; simp
  rw [h1, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    liftFunctor_braiding_whiskerRight,
    braiding_whiskerRight_congr rfl rfl (liftFunctor_obj_unit f), strict_whiskerRight_unit]; simp

/-- `FreeSymMonCat.liftFunctor f` commutes with right whiskering up to `liftFunctor_obj_tensor`. -/
theorem liftFunctor_whiskerRight (f : C → D) {xs ys : FreeSymMonCat C}
    (φ : xs ⟶ ys) (zs : FreeSymMonCat C) :
    (liftFunctor f).map φ ▷ (liftFunctor f).obj zs ≫
        eqToHom (liftFunctor_obj_tensor f ys zs).symm =
      eqToHom (liftFunctor_obj_tensor f xs zs).symm ≫ (liftFunctor f).map (φ ▷ zs) := by
  have hbr : φ ▷ zs = (β_ xs zs).hom ≫ (zs ◁ φ) ≫ (β_ ys zs).inv := by
    rw [← cancel_mono (β_ ys zs).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, BraidedCategory.braiding_naturality_left]
  have hinv : (β_ ys zs).inv = (β_ zs ys).hom :=
    (SymmetricCategory.braiding_swap_eq_inv_braiding ys zs).symm
  rw [hbr, hinv, Functor.map_comp, Functor.map_comp, liftFunctor_map_braiding,
    liftFunctor_map_braiding]
  have hwl := liftFunctor_whiskerLeft f zs φ
  have hwl' : (liftFunctor f).map (zs ◁ φ) = eqToHom (liftFunctor_obj_tensor f zs xs) ≫
      ((liftFunctor f).obj zs ◁ (liftFunctor f).map φ) ≫
      eqToHom (liftFunctor_obj_tensor f zs ys).symm := by
    rw [← cancel_epi (eqToHom (liftFunctor_obj_tensor f zs xs).symm), ← hwl]; simp
  rw [hwl']; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding ((liftFunctor f).obj ys)
    ((liftFunctor f).obj zs), ← BraidedCategory.braiding_naturality_left_assoc,
    Iso.hom_inv_id_assoc]

/-- Strong monoidal structure on `FreeSymMonCat.liftFunctor f` when `D` is strict symmetric
monoidal. -/
instance instMonoidalLiftFunctor (f : C → D) : (liftFunctor f).Monoidal :=
  (Functor.StrictMonoidal.coreMonoidalOfEq (liftFunctor f)
    (liftFunctor_obj_unit f) (liftFunctor_obj_tensor f)
    (liftFunctor_whiskerRight f) (liftFunctor_whiskerLeft f)).toMonoidal

/-- `FreeSymMonCat.liftFunctor f` is strict monoidal when `D` is strict symmetric monoidal. -/
instance instStrictMonoidalLiftFunctor (f : C → D) : (liftFunctor f).StrictMonoidal :=
  ⟨liftFunctor_obj_unit f, liftFunctor_obj_tensor f, rfl, fun _ _ ↦ rfl⟩

/-- `FreeSymMonCat.liftFunctor f` is braided when `D` is strict symmetric monoidal. -/
instance instBraidedLiftFunctor (f : C → D) : (liftFunctor f).Braided where
  braided _ _ := by
    rw [Functor.StrictMonoidal.μ_eqToHom, Functor.StrictMonoidal.μ_eqToHom,
      liftFunctor_map_braiding]; simp
end LiftStrict

/-! ### 3. Uniqueness of Braided Strict Monoidal Extensions -/

section Uniqueness

variable {C : Type u₁}
private def eraseIdxList : ∀ (l : List C), Fin l.length → List C
  | _ :: cs, ⟨0, _⟩ => cs
  | c :: cs, ⟨k + 1, hk⟩ => c :: eraseIdxList cs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
private def pullToFront :
    ∀ (l : List C) (p : Fin l.length), mk l ⟶ of l[p] ⊗ mk (eraseIdxList l p)
  | c :: cs, ⟨0, hk⟩ =>
    eqToHom (show mk (c :: cs) =
      of (c :: cs)[(⟨0, hk⟩ : Fin (c :: cs).length)] ⊗ mk (eraseIdxList (c :: cs) ⟨0, hk⟩) by
        simp [mk_cons_eq_of_tensor, eraseIdxList])
  | c :: d :: cs, ⟨k + 1, hk⟩ =>
    let q : Fin (d :: cs).length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    eqToHom (mk_cons_eq_of_tensor c (d :: cs)) ≫
      (of c ◁ pullToFront (d :: cs) q) ≫
      eqToHom (MonoidalCategory.Strict.tensorObj_assoc (of c) (of (d :: cs)[q])
        (mk (eraseIdxList (d :: cs) q))).symm ≫
      ((β_ (of c) (of (d :: cs)[q])).hom ▷ mk (eraseIdxList (d :: cs) q)) ≫
      eqToHom (show (of (d :: cs)[q] ⊗ of c) ⊗ mk (eraseIdxList (d :: cs) q) =
        of (c :: d :: cs)[(⟨k + 1, hk⟩ : Fin (c :: d :: cs).length)] ⊗
          mk (eraseIdxList (c :: d :: cs) ⟨k + 1, hk⟩) by
        simp [MonoidalCategory.Strict.tensorObj_assoc, mk_cons_eq_of_tensor, eraseIdxList, q])
private lemma pullToFront_apply_self :
    ∀ (l : List C) (p : Fin l.length), ((pullToFront l p).toEquiv p : ℕ) = 0
  | _ :: _, ⟨0, _⟩ => toEquiv_eqToHom_val' _ _
  | c :: d :: cs, ⟨k + 1, hk⟩ => by
    let q : Fin (d :: cs).length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    dsimp only [pullToFront]
    rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_comp_val, toEquiv_comp_val,
      toEquiv_eqToHom_val']
    refine braid_of_whiskerRight_val_1 c (d :: cs)[q] (mk (eraseIdxList (d :: cs) q)) _ ?_
    rw [toEquiv_eqToHom_val']
    have h1 := of_whiskerLeft_val_succ c (pullToFront (d :: cs) q)
      ((eqToHom (mk_cons_eq_of_tensor c (d :: cs))).toEquiv ⟨k + 1, hk⟩) q
      (toEquiv_eqToHom_val' (mk_cons_eq_of_tensor c (d :: cs)) ⟨k + 1, hk⟩)
    rw [pullToFront_apply_self (d :: cs) q] at h1
    exact h1
private def tailHom {c : C} {lx ly : List C} (ψ : mk (c :: lx) ⟶ mk (c :: ly))
    (h0 : ψ.toEquiv 0 = 0) : mk lx ⟶ mk ly := by
  let e : Fin lx.length ≃ Fin ly.length :=
    (finSuccAboveEquiv (0 : Fin (lx.length + 1))).trans
      ((Equiv.subtypeEquiv ψ.toEquiv (p := (· ≠ 0)) (q := (· ≠ 0))
        (fun i ↦ ⟨fun hne h ↦ hne (ψ.toEquiv.injective (h.trans h0.symm)),
          fun hne h ↦ hne (h ▸ h0)⟩)).trans
        (finSuccAboveEquiv (0 : Fin (ly.length + 1))).symm)
  have he : ∀ j : Fin lx.length, (e j).succ = ψ.toEquiv j.succ := fun j ↦ by
    have hsub := congrArg Subtype.val
      ((finSuccAboveEquiv (0 : Fin (ly.length + 1))).apply_symm_apply
        ⟨ψ.toEquiv ((0 : Fin (lx.length + 1)).succAbove j),
          fun h ↦ ((0 : Fin (lx.length + 1)).succAbove_ne j)
            (ψ.toEquiv.injective (h.trans h0.symm))⟩)
    simpa only [e, Equiv.trans_apply, Equiv.subtypeEquiv_apply, finSuccAboveEquiv_apply,
      Fin.succAbove_zero] using hsub
  refine ⟨e, fun j ↦ ?_⟩
  have hget : (c :: ly)[(ψ.toEquiv j.succ : ℕ)] = lx[j] := ψ.map_get j.succ
  have hev : ((e j).succ : ℕ) = (ψ.toEquiv j.succ : ℕ) := congrArg Fin.val (he j)
  simpa [← hev] using hget
private lemma whiskerLeft_tailHom {c : C} {lx ly : List C} (ψ : mk (c :: lx) ⟶ mk (c :: ly))
    (h0 : ψ.toEquiv 0 = 0) :
    eqToHom (mk_cons_eq_of_tensor c lx) ≫ (of c ◁ tailHom ψ h0) ≫
        eqToHom (mk_cons_eq_of_tensor c ly).symm = ψ := by
  apply hom_ext; intro (i : Fin (lx.length + 1)); apply Fin.ext
  rw [toEquiv_comp_val, toEquiv_comp_val, toEquiv_eqToHom_val']
  induction i using Fin.cases with
  | zero =>
    rw [h0]
    exact of_whiskerLeft_val_zero c (tailHom ψ h0) _
      (toEquiv_eqToHom_val' (mk_cons_eq_of_tensor c lx) (0 : Fin (c :: lx).length))
  | succ j =>
    rw [of_whiskerLeft_val_succ c (tailHom ψ h0) _ j
      (toEquiv_eqToHom_val' (mk_cons_eq_of_tensor c lx) (j.succ : Fin (c :: lx).length))]
    have hsub := congrArg Subtype.val
      ((finSuccAboveEquiv (0 : Fin (ly.length + 1))).apply_symm_apply
        ⟨ψ.toEquiv j.succ, fun h ↦ (Fin.succ_ne_zero j) (ψ.toEquiv.injective (h.trans h0.symm))⟩)
    exact congrArg Fin.val (by simpa only [tailHom, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
      finSuccAboveEquiv_apply, Fin.succAbove_zero] using hsub)

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D]

/-- Any two braided strict monoidal functors `G, H : FreeSymMonCat C ⥤ D` into a symmetric monoidal
category `D` that agree on singleton generators `of c` are equal. -/
theorem strictBraided_ext {G H : FreeSymMonCat C ⥤ D}
    [G.Braided] [G.StrictMonoidal] [H.Braided] [H.StrictMonoidal]
    (h_of : ∀ c : C, G.obj (of c) = H.obj (of c)) : G = H := by
  have hobj : ∀ xs : FreeSymMonCat C, G.obj xs = H.obj xs := fun ⟨l⟩ ↦ by
    induction l with
    | nil =>
      exact (Functor.StrictMonoidal.map_tensorUnit (F := G)).trans
        (Functor.StrictMonoidal.map_tensorUnit (F := H)).symm
    | cons c cs ih =>
      rw [mk_cons_eq_of_tensor]
      exact (Functor.StrictMonoidal.map_tensorObj (F := G) (of c) (mk cs)).trans
        ((congrArg₂ (· ⊗ ·) (h_of c) ih).trans
          (Functor.StrictMonoidal.map_tensorObj (F := H) (of c) (mk cs)).symm)
  have hwl_congr : ∀ (c : C) {xs ys : FreeSymMonCat C} (g : xs ⟶ ys),
      G.map g = eqToHom (hobj xs) ≫ H.map g ≫ eqToHom (hobj ys).symm →
      G.map (of c ◁ g) =
        eqToHom (hobj (of c ⊗ xs)) ≫ H.map (of c ◁ g) ≫ eqToHom (hobj (of c ⊗ ys)).symm := by
    intro c xs ys g hg
    rw [Functor.StrictMonoidal.map_whiskerLeft_eq G, Functor.StrictMonoidal.map_whiskerLeft_eq H,
      hg, whiskerLeft_congr_eq (h_of c) rfl]
    simp
  have hswap_congr : ∀ (c b : C) (ws : FreeSymMonCat C),
      G.map ((β_ (of c) (of b)).hom ▷ ws) =
        eqToHom (hobj ((of c ⊗ of b) ⊗ ws)) ≫ H.map ((β_ (of c) (of b)).hom ▷ ws) ≫
          eqToHom (hobj ((of b ⊗ of c) ⊗ ws)).symm := by
    intro c b ws
    rw [Functor.StrictMonoidal.map_whiskerRight_eq G,
      Functor.StrictMonoidal.map_whiskerRight_eq H,
      Functor.StrictMonoidal.map_braiding_eq G,
      Functor.StrictMonoidal.map_braiding_eq H]
    simp only [comp_whiskerRight, eqToHom_whiskerRight_eq, Category.assoc]
    rw [braiding_whiskerRight_congr (h_of c) (h_of b) (hobj ws)]
    simp
  have hptf : ∀ (l : List C) (p : Fin l.length),
      G.map (pullToFront l p) =
        eqToHom (hobj (mk l)) ≫ H.map (pullToFront l p) ≫
          eqToHom (hobj (of l[p] ⊗ mk (eraseIdxList l p))).symm := by
    intro l p
    induction l with
    | nil => exact p.elim0
    | cons c cs ih =>
      rcases p with ⟨_ | k, hk⟩
      · dsimp only [pullToFront]; rw [eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
      · rcases cs with _ | ⟨d, cs'⟩
        · simp at hk
        · let q : Fin (d :: cs').length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          dsimp only [pullToFront]; simp only [Functor.map_comp, eqToHom_map]
          rw [hwl_congr c _ (ih q), hswap_congr]; dsimp only [q]; simp
  have hmap : ∀ (n : ℕ) {xs ys : FreeSymMonCat C} (hx : xs.toList.length = n) (φ : xs ⟶ ys),
      G.map φ = eqToHom (hobj xs) ≫ H.map φ ≫ eqToHom (hobj ys).symm := by
    intro n; induction n with
    | zero =>
      intro ⟨lx⟩ ⟨ly⟩ hx φ
      have hy : ly.length = 0 := (length_eq_of_hom φ).symm.trans hx
      cases lx with
      | nil =>
        cases ly with
        | nil =>
          have hφ : φ = 𝟙 (mk []) := hom_ext fun i ↦ i.elim0
          subst hφ; simp
        | cons _ _ => simp at hy
      | cons _ _ => simp at hx
    | succ m ih =>
      intro ⟨lx⟩ ⟨ly⟩ hx φ
      cases lx with
      | nil => simp at hx
      | cons c cs =>
        have hcs : cs.length = m := Nat.succ.inj hx
        let p : Fin ly.length := φ.toEquiv 0
        have hpc : ly[p] = c := φ.map_get 0
        let σ : mk ly ⟶ of c ⊗ mk (eraseIdxList ly p) :=
          pullToFront ly p ≫ eqToHom (congrArg (· ⊗ mk (eraseIdxList ly p)) (congrArg of hpc))
        let φσ : mk (c :: cs) ⟶ mk (c :: eraseIdxList ly p) :=
          (φ ≫ σ) ≫ eqToHom (mk_cons_eq_of_tensor c (eraseIdxList ly p)).symm
        have hφσ0 : φσ.toEquiv 0 = 0 := Fin.ext <| by
          dsimp only [φσ, σ]
          rw [toEquiv_comp_val, toEquiv_eqToHom_val', toEquiv_comp_val, toEquiv_comp_val,
            toEquiv_eqToHom_val']
          exact pullToFront_apply_self ly p
        let ψ' : mk cs ⟶ mk (eraseIdxList ly p) := tailHom φσ hφσ0
        have hψ : φ ≫ σ = eqToHom (mk_cons_eq_of_tensor c cs) ≫ (of c ◁ ψ') := by
          rw [← cancel_mono (eqToHom (mk_cons_eq_of_tensor c (eraseIdxList ly p)).symm)]
          exact (whiskerLeft_tailHom φσ hφσ0).symm.trans (Category.assoc _ _ _).symm
        have hGσ : G.map σ = eqToHom (hobj (mk ly)) ≫ H.map σ ≫
            eqToHom (hobj (of c ⊗ mk (eraseIdxList ly p))).symm := by
          dsimp only [σ]
          rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hptf ly p]; simp
        have hGψ : G.map (φ ≫ σ) = eqToHom (hobj (mk (c :: cs))) ≫ H.map (φ ≫ σ) ≫
            eqToHom (hobj (of c ⊗ mk (eraseIdxList ly p))).symm := by
          rw [hψ, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
            hwl_congr c ψ' (ih hcs ψ')]; simp
        rw [← cancel_mono (G.map σ), ← Functor.map_comp, hGψ, hGσ, H.map_comp]; simp
  exact Functor.ext hobj (fun xs _ φ ↦ by simpa using hmap xs.toList.length rfl φ)
/-- Universal property of `FreeSymMonCat C`: `liftStrict f` is the unique braided strict monoidal
functor `FreeSymMonCat C ⥤ D` sending `of c` to `f c` for all `c : C`. -/
theorem liftStrict_unique [MonoidalCategory.Strict D] (f : C → D) (G : FreeSymMonCat C ⥤ D)
    [G.Braided] [G.StrictMonoidal] (hG : ∀ c : C, G.obj (of c) = f c) :
    G = liftStrict f :=
  strictBraided_ext fun c ↦ (hG c).trans (liftStrict_obj_of f c).symm
end Uniqueness
/-! ### 4. Concrete Non-Degenerate Witness -/
section Witnesses
/-- Strict symmetric monoidal functor `FreeSymMonCat Bool ⥤ TauCeti.FiniteBijection` counting
`true` entries (`true ↦ mk 1`, `false ↦ mk 0`). -/
abbrev countTrueLift : FreeSymMonCat Bool ⥤ TauCeti.FiniteBijection :=
  liftStrict (fun b ↦ if b then TauCeti.FiniteBijection.mk 1 else TauCeti.FiniteBijection.mk 0)
/-- `countTrueLift` separates `[true, false]` (arity `1`) from `[true, true]` (arity `2`), and maps
the symmetry swap on `[true, true]` to a non-identity bijection on `Fin 2`. -/
theorem countTrueLift_swapBoolIso_ne_eq :
    (countTrueLift.obj (of true ⊗ of false)).len = 1 ∧
      (countTrueLift.obj (of true ⊗ of true)).len = 2 ∧
      countTrueLift.map (β_ (of true) (of true)).hom ≠ 𝟙 _ := by
  have ht : countTrueLift.obj (of true) = TauCeti.FiniteBijection.mk 1 := liftStrict_obj_of _ true
  have hf : countTrueLift.obj (of false) = TauCeti.FiniteBijection.mk 0 := liftStrict_obj_of _ false
  have htf : countTrueLift.obj (of true ⊗ of false) =
      TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 0 := by
    rw [liftFunctor_obj_tensor, ht, hf]
  have htt : countTrueLift.obj (of true ⊗ of true) =
      TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1 := by
    rw [liftFunctor_obj_tensor, ht]
  refine ⟨(congrArg TauCeti.FiniteBijection.len htf).trans rfl,
    (congrArg TauCeti.FiniteBijection.len htt).trans rfl, fun h ↦ ?_⟩
  have hbr := Functor.StrictMonoidal.map_braiding_eq countTrueLift (of true) (of true)
  have hbr2 : (β_ (countTrueLift.obj (of true)) (countTrueLift.obj (of true))).hom =
      eqToHom (congrArg₂ (· ⊗ ·) ht ht) ≫
        (β_ (TauCeti.FiniteBijection.mk 1) (TauCeti.FiniteBijection.mk 1)).hom ≫
        eqToHom (congrArg₂ (· ⊗ ·) ht ht).symm := by
    generalize countTrueLift.obj (of true) = A at ht ⊢; subst ht; simp
  rw [h, hbr2] at hbr
  have heq : (β_ (TauCeti.FiniteBijection.mk 1) (TauCeti.FiniteBijection.mk 1)).hom =
      𝟙 (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) := by
    simpa using (eqToHom htt.symm ≫= hbr =≫ eqToHom htt).symm
  have hval := congrArg (fun g :
      (TauCeti.FiniteBijection.mk 1 ⊗ TauCeti.FiniteBijection.mk 1) ⟶ _ ↦
      (g.toEquiv (Fin.castAdd 1 (0 : Fin 1)) : ℕ)) heq
  rw [TauCeti.FiniteBijection.toEquiv_braiding_hom_castAdd] at hval
  exact absurd hval (by decide)
end Witnesses
end FreeSymMonCat
end CategoryTheory
