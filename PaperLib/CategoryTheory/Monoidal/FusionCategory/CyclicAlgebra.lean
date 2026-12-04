/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Cyclic Bosonic Separable Algebra Objects

Constructs the commutative separable algebra object `A = ⨁_{k : Fin q} g^{⊗ k}` associated with
a transparent bosonic object `g` of order `q > 0` (together with a trivialization
`φ : g^{⊗ q} ≅ 𝟙_ C`) in an abelian braided monoidal category, together with its separability
element (over any commutative ring `R` in which `(q : R)` is invertible) and its cyclic monoid
automorphisms (for any `q`-th root of unity in `R`).

## Main declarations

* `PaperLib.CategoryTheory.gPow`, `PaperLib.CategoryTheory.gPowAddIso`,
  `PaperLib.CategoryTheory.gPowRed`, `PaperLib.CategoryTheory.gPowRed_add`,
  `PaperLib.CategoryTheory.gPow_braiding_eq`, `PaperLib.CategoryTheory.gPow_transparent`,
  `PaperLib.CategoryTheory.gPow_phi_comm`.
* `PaperLib.CategoryTheory.CyclicBosonAlgebra`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.algebra`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.monObj`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.isCommMonObj`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.transparent`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.sepElem`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.sepElem_mul`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.sepElem_proj_zero`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.sepElem_casimir`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.cyclicAut`,
  `PaperLib.CategoryTheory.CyclicBosonAlgebra.isMonHom_cyclicAut`.

## References

* [V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories, I*,
  Selecta Math. (N.S.) 16 (2010), 1–119][DGNO10] (DOI `10.1007/s00029-010-0017-z`).
* [A. Kirillov Jr., V. Ostrik, *On a $q$-analogue of the McKay correspondence and the ADE
  classification of $\mathfrak{sl}_2$ conformal field theories*, Adv. Math. 171 (2002),
  183–227][KO02] (DOI `10.1006/aima.2002.2072`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.MonObj

universe v u

namespace PaperLib.CategoryTheory

/-! ### 1. Tensor Powers of a Bosonic Transparent Object -/

section GPowCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left-nested tensor power `g^{⊗ n}` with `gPow g 0 = 𝟙_ C` and `gPow g (n+1) = gPow g n ⊗ g`. -/
abbrev gPow (g : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => gPow g n ⊗ g

/-- Base case `gPow g 0 = 𝟙_ C`. -/
lemma gPow_zero (g : C) : gPow g 0 = 𝟙_ C := rfl

/-- Step case `gPow g (n + 1) = gPow g n ⊗ g`. -/
lemma gPow_succ (g : C) (n : ℕ) : gPow g (n + 1) = gPow g n ⊗ g := rfl

/-- Canonical multiplication isomorphism `gPow g a ⊗ gPow g b ≅ gPow g (a + b)`. -/
@[expose] def gPowAddIso (g : C) (a : ℕ) : ∀ b : ℕ, gPow g a ⊗ gPow g b ≅ gPow g (a + b)
  | 0 => ρ_ (gPow g a)
  | b + 1 => (α_ (gPow g a) (gPow g b) g).symm ≪≫ tensorIso (gPowAddIso g a b) (Iso.refl g)

@[simp]
lemma gPowAddIso_zero_right (g : C) (a : ℕ) : gPowAddIso g a 0 = ρ_ (gPow g a) := rfl

lemma gPowAddIso_succ_right (g : C) (a b : ℕ) :
    gPowAddIso g a (b + 1) =
      (α_ (gPow g a) (gPow g b) g).symm ≪≫ tensorIso (gPowAddIso g a b) (Iso.refl g) := rfl

private lemma eqToHom_gPow_whiskerRight (g : C) {m n : ℕ} (h : m = n) :
    (eqToHom (congrArg (gPow g) h)) ▷ g = eqToHom (congrArg (gPow g) (congrArg (· + 1) h)) := by
  subst h; simp

@[reassoc]
private lemma gPowAddIso_eqToHom_left (g : C) {a a' : ℕ} (h : a = a') (b : ℕ) :
    (eqToHom (congrArg (gPow g) h)) ▷ gPow g b ≫ (gPowAddIso g a' b).hom =
      (gPowAddIso g a b).hom ≫ eqToHom (congrArg (gPow g) (congrArg (· + b) h)) := by
  subst h; simp

@[reassoc]
private lemma gPowAddIso_eqToHom_right (g : C) (a : ℕ) {b b' : ℕ} (h : b = b') :
    gPow g a ◁ (eqToHom (congrArg (gPow g) h)) ≫ (gPowAddIso g a b').hom =
      (gPowAddIso g a b).hom ≫ eqToHom (congrArg (gPow g) (congrArg (a + ·) h)) := by
  subst h; simp

/-- Left unitality of `gPowAddIso`. -/
theorem gPowAddIso_zero_left (g : C) (b : ℕ) :
    (gPowAddIso g 0 b).hom =
      (λ_ (gPow g b)).hom ≫ eqToHom (congrArg (gPow g) (Nat.zero_add b).symm) := by
  induction b with
  | zero =>
    change (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C)
    rw [Category.comp_id]
    monoidal
  | succ b ih =>
    rw [gPowAddIso_succ_right, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id]
    change (α_ (𝟙_ C) (gPow g b) g).inv ≫ (gPowAddIso g 0 b).hom ▷ g = _
    rw [ih, comp_whiskerRight, eqToHom_gPow_whiskerRight g (Nat.zero_add b).symm, ← Category.assoc]
    congr 1
    monoidal

/-- Associativity pentagon for `gPowAddIso`. -/
theorem gPowAddIso_assoc (g : C) (a b c : ℕ) :
    (gPowAddIso g a b).hom ▷ gPow g c ≫ (gPowAddIso g (a + b) c).hom =
      (α_ (gPow g a) (gPow g b) (gPow g c)).hom ≫ gPow g a ◁ (gPowAddIso g b c).hom ≫
        (gPowAddIso g a (b + c)).hom ≫ eqToHom (congrArg (gPow g) (Nat.add_assoc a b c).symm) := by
  induction c with
  | zero =>
    change (gPowAddIso g a b).hom ▷ 𝟙_ C ≫ (ρ_ (gPow g (a + b))).hom =
      (α_ (gPow g a) (gPow g b) (𝟙_ C)).hom ≫ gPow g a ◁ (ρ_ (gPow g b)).hom ≫
        (gPowAddIso g a b).hom ≫ 𝟙 (gPow g (a + b))
    rw [Category.comp_id, rightUnitor_naturality, ← Category.assoc]
    congr 1
    monoidal
  | succ c ih =>
    simp only [gPowAddIso_succ_right, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id]
    calc (gPowAddIso g a b).hom ▷ (gPow g c ⊗ g) ≫
          (α_ (gPow g (a + b)) (gPow g c) g).inv ≫ (gPowAddIso g (a + b) c).hom ▷ g
        = (α_ (gPow g a ⊗ gPow g b) (gPow g c) g).inv ≫
            ((gPowAddIso g a b).hom ▷ gPow g c ≫ (gPowAddIso g (a + b) c).hom) ▷ g := by
          rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight]
      _ = (α_ (gPow g a ⊗ gPow g b) (gPow g c) g).inv ≫
            ((α_ (gPow g a) (gPow g b) (gPow g c)).hom ≫ gPow g a ◁ (gPowAddIso g b c).hom ≫
              (gPowAddIso g a (b + c)).hom ≫
              eqToHom (congrArg (gPow g) (Nat.add_assoc a b c).symm)) ▷ g := by
          rw [ih]
      _ = (α_ (gPow g a) (gPow g b) (gPow g c ⊗ g)).hom ≫
            gPow g a ◁ ((α_ (gPow g b) (gPow g c) g).inv ≫ (gPowAddIso g b c).hom ▷ g) ≫
            (α_ (gPow g a) (gPow g (b + c)) g).inv ≫ (gPowAddIso g a (b + c)).hom ▷ g ≫
            eqToHom (congrArg (gPow g) (Nat.add_assoc a b (c + 1)).symm) := by
          rw [← eqToHom_gPow_whiskerRight g (Nat.add_assoc a b c).symm]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_middle_assoc]
          simp only [← Category.assoc]
          congr 3
          monoidal
      _ = (α_ (gPow g a) (gPow g b) (gPow g (c + 1))).hom ≫
            gPow g a ◁ ((α_ (gPow g b) (gPow g c) g).inv ≫ (gPowAddIso g b c).hom ▷ g) ≫
            (gPowAddIso g a (b + (c + 1))).hom ≫
            eqToHom (congrArg (gPow g) (Nat.add_assoc a b (c + 1)).symm) := by
          dsimp only [gPowAddIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
          rw [tensorHom_id]
          simp only [Category.assoc]
          rfl

/-- Canonical reduction isomorphism `gPow g n ≅ gPow g (n % q)` induced by `φ : gPow g q ≅ 𝟙_ C`. -/
def gPowRed (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C) :
    ∀ n : ℕ, gPow g n ≅ gPow g (n % q)
  | n =>
    if h : n < q then
      eqToIso (congrArg (gPow g) (Nat.mod_eq_of_lt h).symm)
    else
      have hlt : n - q < n := Nat.sub_lt (by omega) hq
      have hadd : q + (n - q) = n := by omega
      have hmod : (n - q) % q = n % q := by
        conv_rhs => rw [← hadd, Nat.add_mod_left]
      eqToIso (congrArg (gPow g) hadd.symm) ≪≫
        (gPowAddIso g q (n - q)).symm ≪≫
        tensorIso φ (Iso.refl (gPow g (n - q))) ≪≫
        λ_ (gPow g (n - q)) ≪≫
        gPowRed g hq φ (n - q) ≪≫
        eqToIso (congrArg (gPow g) hmod)
termination_by n => n

lemma gPowRed_of_lt (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C) {n : ℕ} (h : n < q) :
    gPowRed g hq φ n = eqToIso (congrArg (gPow g) (Nat.mod_eq_of_lt h).symm) := by
  rw [gPowRed]; simp [h]

@[reassoc]
private lemma gPowRed_eqToHom (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C)
    {m n : ℕ} (h : m = n) :
    eqToHom (congrArg (gPow g) h) ≫ (gPowRed g hq φ n).hom =
      (gPowRed g hq φ m).hom ≫ eqToHom (congrArg (gPow g) (congrArg (· % q) h)) := by
  subst h; simp

private lemma gPowRed_eqToHom_inv (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C)
    {m n : ℕ} (h : m = n) :
    (gPowRed g hq φ m).hom =
      eqToHom (congrArg (gPow g) h) ≫ (gPowRed g hq φ n).hom ≫
        eqToHom (congrArg (gPow g) (congrArg (· % q) h).symm) := by
  subst h; simp

lemma gPowRed_add_q_left (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C) (n : ℕ) :
    (gPowAddIso g q n).inv ≫ φ.hom ▷ gPow g n ≫ (λ_ (gPow g n)).hom ≫
        (gPowRed g hq φ n).hom =
      (gPowRed g hq φ (q + n)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod_left q n)) := by
  have hge : ¬ (q + n < q) := by omega
  conv_rhs => rw [gPowRed]
  simp [hge]

private lemma gPowRed_add_base (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C)
    {a a' b b' : ℕ} (ha : a = a') (hb : b = b') :
    (gPowAddIso g a b).hom ≫ (gPowRed g hq φ (a + b)).hom =
      (eqToHom (congrArg (gPow g) ha) ⊗ₘ eqToHom (congrArg (gPow g) hb)) ≫
        (gPowAddIso g a' b').hom ≫ (gPowRed g hq φ (a' + b')).hom ≫
        eqToHom (congrArg (gPow g) (by subst ha; subst hb; rfl)) := by
  subst ha; subst hb; simp

private lemma gPowRed_add_step_left (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C)
    (a₀ b : ℕ)
    (hstep : (gPowAddIso g a₀ b).hom ≫ (gPowRed g hq φ (a₀ + b)).hom =
      ((gPowRed g hq φ a₀).hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        (gPowAddIso g (a₀ % q) (b % q)).hom ≫
        (gPowRed g hq φ (a₀ % q + b % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a₀ b q).symm)) :
    (gPowAddIso g (q + a₀) b).hom ≫ (gPowRed g hq φ (q + a₀ + b)).hom =
      ((gPowRed g hq φ (q + a₀)).hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        (gPowAddIso g ((q + a₀) % q) (b % q)).hom ≫
        (gPowRed g hq φ ((q + a₀) % q + b % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod (q + a₀) b q).symm) := by
  have hmod_l : (a₀ + b) % q = (q + a₀ + b) % q := by
    rw [Nat.add_assoc, Nat.add_mod_left]
  have hL : (gPowAddIso g (q + a₀) b).hom ≫ (gPowRed g hq φ (q + a₀ + b)).hom =
      (gPowAddIso g (q + a₀) b).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_assoc q a₀ b)) ≫
        (gPowAddIso g q (a₀ + b)).inv ≫
        φ.hom ▷ gPow g (a₀ + b) ≫ (λ_ (gPow g (a₀ + b))).hom ≫
        (gPowRed g hq φ (a₀ + b)).hom ≫
        eqToHom (congrArg (gPow g) hmod_l) := by
    have hl := gPowRed_add_q_left g hq φ (a₀ + b)
    have hinv : (gPowRed g hq φ (q + (a₀ + b))).hom =
        (gPowAddIso g q (a₀ + b)).inv ≫ φ.hom ▷ gPow g (a₀ + b) ≫
          (λ_ (gPow g (a₀ + b))).hom ≫ (gPowRed g hq φ (a₀ + b)).hom ≫
          eqToHom (congrArg (gPow g) (Nat.add_mod_left q (a₀ + b)).symm) := by
      have h := congrArg (· ≫ eqToHom (congrArg (gPow g)
        (Nat.add_mod_left q (a₀ + b)).symm)) hl
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h.symm
    rw [gPowRed_eqToHom_inv g hq φ (Nat.add_assoc q a₀ b), hinv]
    simp only [Category.assoc, eqToHom_trans]
  have hkey : (gPowAddIso g (q + a₀) b).hom ≫
      eqToHom (congrArg (gPow g) (Nat.add_assoc q a₀ b)) ≫
      (gPowAddIso g q (a₀ + b)).inv ≫
      φ.hom ▷ gPow g (a₀ + b) ≫ (λ_ (gPow g (a₀ + b))).hom =
      ((gPowAddIso g q a₀).inv ≫ φ.hom ▷ gPow g a₀ ≫
        (λ_ (gPow g a₀)).hom) ▷ gPow g b ≫ (gPowAddIso g a₀ b).hom := by
    have hass := gPowAddIso_assoc g q a₀ b
    have hass' : (gPowAddIso g (q + a₀) b).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_assoc q a₀ b)) ≫
        (gPowAddIso g q (a₀ + b)).inv =
        (gPowAddIso g q a₀).inv ▷ gPow g b ≫
          (α_ (gPow g q) (gPow g a₀) (gPow g b)).hom ≫
          gPow g q ◁ (gPowAddIso g a₀ b).hom := by
      rw [← cancel_epi ((gPowAddIso g q a₀).hom ▷ gPow g b)]
      simp only [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
      rw [reassoc_of% hass]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id,
        Category.comp_id]
    rw [reassoc_of% hass']
    simp only [Category.assoc, comp_whiskerRight]
    congr 1
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, leftUnitor_naturality]
    congr 1
    monoidal
  rw [hL, reassoc_of% hkey, reassoc_of% hstep]
  have hlA := gPowRed_add_q_left g hq φ a₀
  have hcomp : ((gPowAddIso g q a₀).inv ≫ φ.hom ▷ gPow g a₀ ≫
      (λ_ (gPow g a₀)).hom) ▷ gPow g b ≫
      ((gPowRed g hq φ a₀).hom ⊗ₘ (gPowRed g hq φ b).hom) =
      ((gPowRed g hq φ (q + a₀)).hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod_left q a₀)) ▷ gPow g (b % q) := by
    rw [tensorHom_def', tensorHom_def', ← whisker_exchange_assoc, ← comp_whiskerRight]
    simp only [Category.assoc, hlA, comp_whiskerRight]
  rw [reassoc_of% hcomp,
    gPowAddIso_eqToHom_left_assoc g (Nat.add_mod_left q a₀) (b % q),
    gPowRed_eqToHom_assoc g hq φ (congrArg (· + b % q) (Nat.add_mod_left q a₀))]
  simp only [eqToHom_trans]

private lemma gPowRed_add_congr_right (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C)
    (a : ℕ) {b b' : ℕ} (hb : b = b')
    (h : (gPowAddIso g a b').hom ≫ (gPowRed g hq φ (a + b')).hom =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ b').hom) ≫
        (gPowAddIso g (a % q) (b' % q)).hom ≫
        (gPowRed g hq φ (a % q + b' % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a b' q).symm)) :
    (gPowAddIso g a b).hom ≫ (gPowRed g hq φ (a + b)).hom =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        (gPowAddIso g (a % q) (b % q)).hom ≫
        (gPowRed g hq φ (a % q + b % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a b q).symm) := by
  subst hb; exact h

private lemma gPowRed_add_congr_left (g : C) {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C)
    {a a' : ℕ} (ha : a = a') (b : ℕ)
    (h : (gPowAddIso g a' b).hom ≫ (gPowRed g hq φ (a' + b)).hom =
      ((gPowRed g hq φ a').hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        (gPowAddIso g (a' % q) (b % q)).hom ≫
        (gPowRed g hq φ (a' % q + b % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a' b q).symm)) :
    (gPowAddIso g a b).hom ≫ (gPowRed g hq φ (a + b)).hom =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        (gPowAddIso g (a % q) (b % q)).hom ≫
        (gPowRed g hq φ (a % q + b % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a b q).symm) := by
  subst ha; exact h

section BraidedGPow

variable [BraidedCategory C]

private lemma gPow_braiding_g_right (g : C) (hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g)) (a : ℕ) :
    (β_ (gPow g a) g).hom ≫ (λ_ g).inv ▷ gPow g a ≫ (gPowAddIso g 1 a).hom =
      eqToHom (congrArg (gPow g) (Nat.add_comm a 1)) := by
  induction a with
  | zero =>
    change (β_ (𝟙_ C) g).hom ≫ (λ_ g).inv ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C ⊗ g)).hom = 𝟙 (𝟙_ C ⊗ g)
    rw [rightUnitor_naturality, braiding_rightUnitor_assoc, Iso.hom_inv_id]
  | succ a ih =>
    have hstep : (β_ (gPow g a ⊗ g) g).hom =
        (α_ (gPow g a) g g).hom ≫ gPow g a ◁ (β_ g g).hom ≫ (α_ (gPow g a) g g).inv ≫
          (β_ (gPow g a) g).hom ▷ g ≫ (α_ g (gPow g a) g).hom := by
      rw [braiding_tensor_left_hom]
    rw [gPowAddIso_succ_right, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, hstep, hg_boson, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
    change ((β_ (gPow g a) g).hom ▷ g ≫ (α_ g (gPow g a) g).hom) ≫
        (λ_ g).inv ▷ (gPow g a ⊗ g) ≫
        (α_ (𝟙_ C ⊗ g) (gPow g a) g).inv ≫ (gPowAddIso g 1 a).hom ▷ g =
      eqToHom (congrArg (gPow g) (Nat.add_comm (a + 1) 1))
    rw [Category.assoc, associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight, ← comp_whiskerRight, ih,
      eqToHom_gPow_whiskerRight g (Nat.add_comm a 1)]

/-- Braiding `gPow g a` past `gPow g b` agrees with `gPowAddIso` when `(β_ g g).hom = 𝟙 (g ⊗ g)`. -/
theorem gPow_braiding_eq (g : C) (hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g)) (a b : ℕ) :
    (β_ (gPow g a) (gPow g b)).hom ≫ (gPowAddIso g b a).hom =
      (gPowAddIso g a b).hom ≫ eqToHom (congrArg (gPow g) (Nat.add_comm a b)) := by
  induction b with
  | zero =>
    rw [gPowAddIso_zero_left, gPowAddIso_zero_right]
    change (β_ (gPow g a) (𝟙_ C)).hom ≫ (λ_ (gPow g a)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.zero_add a).symm) =
      (ρ_ (gPow g a)).hom ≫ eqToHom (congrArg (gPow g) (Nat.add_comm a 0))
    rw [braiding_leftUnitor_assoc]
  | succ b ih =>
    have hbr : (β_ (gPow g a) (gPow g b ⊗ g)).hom =
        (α_ (gPow g a) (gPow g b) g).inv ≫ (β_ (gPow g a) (gPow g b)).hom ▷ g ≫
          (α_ (gPow g b) (gPow g a) g).hom ≫ gPow g b ◁ (β_ (gPow g a) g).hom ≫
          (α_ (gPow g b) g (gPow g a)).inv := by
      rw [braiding_tensor_right_hom]
    have h1 : (gPowAddIso g b 1).hom = (α_ (gPow g b) (𝟙_ C) g).inv ≫ (ρ_ (gPow g b)).hom ▷ g := by
      dsimp only [gPowAddIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom]
      rw [tensorHom_id]
    have h1' : (gPow g b ◁ (λ_ g).inv) ≫ (gPowAddIso g b 1).hom = 𝟙 (gPow g b ⊗ g) := by
      rw [h1]
      monoidal
    have hsplit : (gPowAddIso g (b + 1) a).hom =
        ((gPow g b ◁ (λ_ g).inv) ≫ (gPowAddIso g b 1).hom) ▷ gPow g a ≫
          (gPowAddIso g (b + 1) a).hom := by
      rw [h1', id_whiskerRight, Category.id_comp]
    rw [hsplit, comp_whiskerRight_assoc, gPowAddIso_assoc]
    rw [gPowAddIso_succ_right, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, Category.assoc]
    change (β_ (gPow g a) (gPow g b ⊗ g)).hom ≫
        (gPow g b ◁ (λ_ g).inv) ▷ gPow g a ≫
        (α_ (gPow g b) (𝟙_ C ⊗ g) (gPow g a)).hom ≫
        gPow g b ◁ (gPowAddIso g 1 a).hom ≫
        (gPowAddIso g b (1 + a)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_assoc b 1 a).symm) =
      (α_ (gPow g a) (gPow g b) g).inv ≫ (gPowAddIso g a b).hom ▷ g ≫
        eqToHom (congrArg (gPow g) (Nat.add_comm a (b + 1)))
    rw [hbr]
    simp only [Category.assoc]
    have hmid : (α_ (gPow g b) g (gPow g a)).inv ≫ (gPow g b ◁ (λ_ g).inv) ▷ gPow g a ≫
        (α_ (gPow g b) (𝟙_ C ⊗ g) (gPow g a)).hom = gPow g b ◁ ((λ_ g).inv ▷ gPow g a) := by
      rw [associator_naturality_middle, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hmid, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      Category.assoc, gPow_braiding_g_right g hg_boson a,
      gPowAddIso_eqToHom_right_assoc g b (Nat.add_comm a 1)]
    have hassoc_step : (α_ (gPow g b) (gPow g a) g).hom ≫
        (gPowAddIso g b (a + 1)).hom = (gPowAddIso g b a).hom ▷ g := by
      simp [gPowAddIso_succ_right, tensorHom_id]
    have hgoal : (β_ (gPow g a) (gPow g b)).hom ▷ g ≫ (α_ (gPow g b) (gPow g a) g).hom ≫
        (gPowAddIso g b (a + 1)).hom =
        (gPowAddIso g a b).hom ▷ g ≫
          eqToHom (congrArg (fun x ↦ gPow g x ⊗ g) (Nat.add_comm a b)) := by
      rw [hassoc_step, ← comp_whiskerRight, ih, comp_whiskerRight]
      congr 1
      have h := eqToHom_gPow_whiskerRight g (Nat.add_comm a b)
      simpa only [gPow] using h
    have hstep2 : (α_ (gPow g a) (gPow g b) g).inv ≫
        (β_ (gPow g a) (gPow g b)).hom ▷ g ≫
        (α_ (gPow g b) (gPow g a) g).hom ≫
        (gPowAddIso g b (a + 1)).hom ≫
        eqToHom (congrArg (gPow g) (congrArg (b + ·) (Nat.add_comm a 1))) ≫
        eqToHom (congrArg (gPow g) (Nat.add_assoc b 1 a).symm) =
        (α_ (gPow g a) (gPow g b) g).inv ≫ (gPowAddIso g a b).hom ▷ g ≫
          eqToHom (congrArg (gPow g) (Nat.add_comm a (b + 1))) := by
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      slice_lhs 2 4 => rw [hgoal]
      simp only [Category.assoc, eqToHom_trans]
    simpa only [Category.assoc] using hstep2

/-- Every tensor power `gPow g a` of a transparent object `g` is transparent. -/
theorem gPow_transparent (g : C)
    (hg_trans : ∀ Y : C, (β_ g Y).hom ≫ (β_ Y g).hom = 𝟙 (g ⊗ Y)) (a : ℕ) (Y : C) :
    (β_ (gPow g a) Y).hom ≫ (β_ Y (gPow g a)).hom = 𝟙 (gPow g a ⊗ Y) := by
  induction a with
  | zero =>
    change (β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ Y)
    rw [← cancel_mono (λ_ Y).hom, Category.assoc, braiding_leftUnitor, braiding_rightUnitor,
      Category.id_comp]
  | succ a ih =>
    change (β_ (gPow g a ⊗ g) Y).hom ≫ (β_ Y (gPow g a ⊗ g)).hom = 𝟙 ((gPow g a ⊗ g) ⊗ Y)
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc]
    have hinner : (gPow g a ◁ (β_ g Y).hom ≫ (α_ (gPow g a) Y g).inv ≫
        (β_ (gPow g a) Y).hom ▷ g ≫ (α_ Y (gPow g a) g).hom) ≫
        (α_ Y (gPow g a) g).inv ≫ (β_ Y (gPow g a)).hom ▷ g ≫
        (α_ (gPow g a) Y g).hom ≫ gPow g a ◁ (β_ Y g).hom =
        𝟙 (gPow g a ⊗ g ⊗ Y) := by
      simp only [Category.assoc]
      rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ih, id_whiskerRight, Category.id_comp,
        Iso.inv_hom_id_assoc, ← whiskerLeft_comp, hg_trans Y, whiskerLeft_id]
    have hinner' := congrArg ((α_ (gPow g a) g Y).hom ≫ · ≫ (α_ (gPow g a) g Y).inv) hinner
    simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id] using hinner'

/-- For a bosonic object `g` and any isomorphism `φ : gPow g q ≅ 𝟙_ C`, contracting `gPow g q`
on the left agrees with contracting it on the right via `gPowAddIso`. -/
theorem gPow_phi_comm (g : C) (hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g))
    {q : ℕ} (φ : gPow g q ≅ 𝟙_ C) (a : ℕ) :
    (gPowAddIso g q a).inv ≫ φ.hom ▷ gPow g a ≫ (λ_ (gPow g a)).hom =
      eqToHom (congrArg (gPow g) (Nat.add_comm q a)) ≫ (gPowAddIso g a q).inv ≫
        gPow g a ◁ φ.hom ≫ (ρ_ (gPow g a)).hom := by
  have hnat := braiding_naturality_left φ.hom (gPow g a)
  have hbr := gPow_braiding_eq g hg_boson q a
  have hbr' : (β_ (gPow g q) (gPow g a)).hom =
      (gPowAddIso g q a).hom ≫ eqToHom (congrArg (gPow g) (Nat.add_comm q a)) ≫
        (gPowAddIso g a q).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    simpa only [Category.assoc] using hbr
  have h1 := congrArg (· ≫ (ρ_ (gPow g a)).hom) hnat
  simp only [Category.assoc, braiding_rightUnitor] at h1
  rw [hbr', Category.assoc, Category.assoc] at h1
  rw [Iso.inv_comp_eq]
  simpa only [Category.assoc] using h1

lemma gPowRed_add_q_right (g : C) (hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g))
    {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C) (n : ℕ) :
    (gPowAddIso g n q).inv ≫ gPow g n ◁ φ.hom ≫ (ρ_ (gPow g n)).hom ≫
        (gPowRed g hq φ n).hom =
      (gPowRed g hq φ (n + q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod_right n q)) := by
  have hcomm := gPow_phi_comm g hg_boson φ n
  have hleft := gPowRed_add_q_left g hq φ n
  have h1 : eqToHom (congrArg (gPow g) (Nat.add_comm n q)) ≫
      (gPowRed g hq φ (q + n)).hom =
      (gPowRed g hq φ (n + q)).hom ≫
        eqToHom (congrArg (gPow g) (congrArg (· % q) (Nat.add_comm n q))) :=
    gPowRed_eqToHom g hq φ (Nat.add_comm n q)
  have hcomm' : (gPowAddIso g n q).inv ≫ gPow g n ◁ φ.hom ≫ (ρ_ (gPow g n)).hom =
      eqToHom (congrArg (gPow g) (Nat.add_comm n q)) ≫
        (gPowAddIso g q n).inv ≫ φ.hom ▷ gPow g n ≫ (λ_ (gPow g n)).hom := by
    have h := congrArg (eqToHom (congrArg (gPow g) (Nat.add_comm n q)) ≫ ·) hcomm
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h.symm
  calc (gPowAddIso g n q).inv ≫ gPow g n ◁ φ.hom ≫ (ρ_ (gPow g n)).hom ≫ (gPowRed g hq φ n).hom
      = eqToHom (congrArg (gPow g) (Nat.add_comm n q)) ≫
          ((gPowAddIso g q n).inv ≫ φ.hom ▷ gPow g n ≫ (λ_ (gPow g n)).hom) ≫
          (gPowRed g hq φ n).hom := by
        rw [reassoc_of% hcomm']
        simp only [Category.assoc]
    _ = eqToHom (congrArg (gPow g) (Nat.add_comm n q)) ≫
          (gPowRed g hq φ (q + n)).hom ≫
          eqToHom (congrArg (gPow g) (Nat.add_mod_left q n)) := by
        simp only [Category.assoc, hleft]
    _ = (gPowRed g hq φ (n + q)).hom ≫
          eqToHom (congrArg (gPow g) (Nat.add_mod_right n q)) := by
        rw [← Category.assoc, h1, Category.assoc, eqToHom_trans]

private lemma gPowRed_add_step_right (g : C) (hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g))
    {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C) (a b₀ : ℕ)
    (hstep : (gPowAddIso g a b₀).hom ≫ (gPowRed g hq φ (a + b₀)).hom =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ b₀).hom) ≫
        (gPowAddIso g (a % q) (b₀ % q)).hom ≫
        (gPowRed g hq φ (a % q + b₀ % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a b₀ q).symm)) :
    (gPowAddIso g a (b₀ + q)).hom ≫ (gPowRed g hq φ (a + (b₀ + q))).hom =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ (b₀ + q)).hom) ≫
        (gPowAddIso g (a % q) ((b₀ + q) % q)).hom ≫
        (gPowRed g hq φ (a % q + (b₀ + q) % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a (b₀ + q) q).symm) := by
  have hmod_r : (a + b₀) % q = (a + (b₀ + q)) % q := by
    rw [← Nat.add_assoc, Nat.add_mod_right]
  have hL : (gPowAddIso g a (b₀ + q)).hom ≫ (gPowRed g hq φ (a + (b₀ + q))).hom =
      (gPowAddIso g a (b₀ + q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_assoc a b₀ q).symm) ≫
        (gPowAddIso g (a + b₀) q).inv ≫
        gPow g (a + b₀) ◁ φ.hom ≫ (ρ_ (gPow g (a + b₀))).hom ≫
        (gPowRed g hq φ (a + b₀)).hom ≫
        eqToHom (congrArg (gPow g) hmod_r) := by
    have hr := gPowRed_add_q_right g hg_boson hq φ (a + b₀)
    have hinv : (gPowRed g hq φ (a + b₀ + q)).hom =
        (gPowAddIso g (a + b₀) q).inv ≫ gPow g (a + b₀) ◁ φ.hom ≫
          (ρ_ (gPow g (a + b₀))).hom ≫ (gPowRed g hq φ (a + b₀)).hom ≫
          eqToHom (congrArg (gPow g) (Nat.add_mod_right (a + b₀) q).symm) := by
      have h := congrArg (· ≫ eqToHom (congrArg (gPow g)
        (Nat.add_mod_right (a + b₀) q).symm)) hr
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h.symm
    rw [gPowRed_eqToHom_inv g hq φ (Nat.add_assoc a b₀ q).symm, hinv]
    simp only [Category.assoc, eqToHom_trans]
  have hkey : (gPowAddIso g a (b₀ + q)).hom ≫
      eqToHom (congrArg (gPow g) (Nat.add_assoc a b₀ q).symm) ≫
      (gPowAddIso g (a + b₀) q).inv ≫
      gPow g (a + b₀) ◁ φ.hom ≫ (ρ_ (gPow g (a + b₀))).hom =
      gPow g a ◁ ((gPowAddIso g b₀ q).inv ≫ gPow g b₀ ◁ φ.hom ≫
        (ρ_ (gPow g b₀)).hom) ≫ (gPowAddIso g a b₀).hom := by
    have hass := gPowAddIso_assoc g a b₀ q
    have hass' : (gPowAddIso g a (b₀ + q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_assoc a b₀ q).symm) ≫
        (gPowAddIso g (a + b₀) q).inv =
        gPow g a ◁ (gPowAddIso g b₀ q).inv ≫
          (α_ (gPow g a) (gPow g b₀) (gPow g q)).inv ≫
          (gPowAddIso g a b₀).hom ▷ gPow g q := by
      rw [← cancel_epi (gPow g a ◁ (gPowAddIso g b₀ q).hom),
        ← cancel_epi (α_ (gPow g a) (gPow g b₀) (gPow g q)).hom]
      simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc]
      rw [← reassoc_of% hass]
      simp only [Iso.hom_inv_id, Category.comp_id]
    rw [reassoc_of% hass']
    simp only [Category.assoc, whiskerLeft_comp]
    congr 1
    rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
      rightUnitor_naturality]
    congr 1
    monoidal
  rw [hL, reassoc_of% hkey, reassoc_of% hstep]
  have hrB := gPowRed_add_q_right g hg_boson hq φ b₀
  have hcomp : gPow g a ◁ ((gPowAddIso g b₀ q).inv ≫ gPow g b₀ ◁ φ.hom ≫
      (ρ_ (gPow g b₀)).hom) ≫
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ b₀).hom) =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ (b₀ + q)).hom) ≫
        gPow g (a % q) ◁ eqToHom (congrArg (gPow g) (Nat.add_mod_right b₀ q)) := by
    rw [tensorHom_def, tensorHom_def, whisker_exchange_assoc, ← whiskerLeft_comp]
    simp only [Category.assoc, hrB, whiskerLeft_comp]
  rw [reassoc_of% hcomp,
    gPowAddIso_eqToHom_right_assoc g (a % q) (Nat.add_mod_right b₀ q),
    gPowRed_eqToHom_assoc g hq φ (congrArg (a % q + ·) (Nat.add_mod_right b₀ q))]
  simp only [eqToHom_trans]

/-- Reduction commutes with `gPowAddIso` modulo `q`. -/
theorem gPowRed_add (g : C) (hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g))
    {q : ℕ} (hq : 0 < q) (φ : gPow g q ≅ 𝟙_ C) (a b : ℕ) :
    (gPowAddIso g a b).hom ≫ (gPowRed g hq φ (a + b)).hom =
      ((gPowRed g hq φ a).hom ⊗ₘ (gPowRed g hq φ b).hom) ≫
        (gPowAddIso g (a % q) (b % q)).hom ≫
        (gPowRed g hq φ (a % q + b % q)).hom ≫
        eqToHom (congrArg (gPow g) (Nat.add_mod a b q).symm) := by
  induction a using Nat.strong_induction_on with
  | ind a iha =>
    by_cases ha : a < q
    · clear iha
      induction b using Nat.strong_induction_on with
      | ind b ihb =>
        by_cases hb : b < q
        · rw [gPowRed_of_lt g hq φ ha, gPowRed_of_lt g hq φ hb]
          exact gPowRed_add_base g hq φ (Nat.mod_eq_of_lt ha).symm (Nat.mod_eq_of_lt hb).symm
        · have hb' : b - q < b := Nat.sub_lt (by omega) hq
          exact gPowRed_add_congr_right g hq φ a (by omega : b = b - q + q)
            (gPowRed_add_step_right g hg_boson hq φ a (b - q) (ihb (b - q) hb'))
    · have ha' : a - q < a := Nat.sub_lt (by omega) hq
      exact gPowRed_add_congr_left g hq φ (by omega : a = q + (a - q)) b
        (gPowRed_add_step_left g hq φ (a - q) b (iha (a - q) ha'))

end BraidedGPow

end GPowCoherence

/-! ### 2. The Cyclic Bosonic Commutative Separable Algebra -/

section CyclicAlgebraObj

/-- Bundled data for a finite-order transparent bosonic object `g` together with a trivialization
`φ : g^{⊗ q} ≅ 𝟙_ C`. -/
structure CyclicBosonAlgebra (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] where
  /-- The generating transparent bosonic object. -/
  g : C
  /-- The order of `g` (`0 < q`). -/
  q : ℕ
  /-- Positivity of `q`. -/
  hq : 0 < q
  /-- Bosonic self-braiding condition `(β_ g g).hom = 𝟙 (g ⊗ g)`. -/
  hg_boson : (β_ g g).hom = 𝟙 (g ⊗ g)
  /-- Transparency of `g` in the braided category `C`. -/
  hg_trans : ∀ Y : C, (β_ g Y).hom ≫ (β_ Y g).hom = 𝟙 (g ⊗ Y)
  /-- Chosen trivialization of the `q`-th tensor power of `g`. -/
  φ : gPow g q ≅ 𝟙_ C

namespace CyclicBosonAlgebra

section MonoidAlgebra

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The underlying object `A = ⨁_{k : Fin q} g^{⊗ k}` of the cyclic bosonic algebra. -/
abbrev algebra (d : CyclicBosonAlgebra C) : C :=
  ⨁ fun k : Fin d.q ↦ gPow d.g k.1

/-- Modular negation on `Fin d.q`. -/
abbrev negFin (d : CyclicBosonAlgebra C) (k : Fin d.q) : Fin d.q :=
  ⟨(d.q - k.1) % d.q, Nat.mod_lt _ d.hq⟩

omit [Abelian C] [MonoidalPreadditive C] in
/-- Value of modular negation on `Fin d.q`. -/
@[simp]
lemma negFin_val (d : CyclicBosonAlgebra C) (k : Fin d.q) :
    (d.negFin k).1 = (d.q - k.1) % d.q := rfl

/-- Modular addition on `Fin d.q`. -/
abbrev addFin (d : CyclicBosonAlgebra C) (i j : Fin d.q) : Fin d.q :=
  ⟨(i.1 + j.1) % d.q, Nat.mod_lt _ d.hq⟩

/-- Componentwise multiplication isomorphism
`gPow d.g i ⊗ gPow d.g j ≅ gPow d.g ((i + j) % q)`. -/
def mulCompIso (d : CyclicBosonAlgebra C) (i j : Fin d.q) :
    gPow d.g i.1 ⊗ gPow d.g j.1 ≅ gPow d.g (d.addFin i j).1 :=
  gPowAddIso d.g i.1 j.1 ≪≫ gPowRed d.g d.hq d.φ (i.1 + j.1)

/-- Canonical pairing isomorphism `gPow d.g k ⊗ gPow d.g (-k) ≅ 𝟙_ C`. -/
def pairIso (d : CyclicBosonAlgebra C) (k : Fin d.q) :
    gPow d.g k.1 ⊗ gPow d.g (d.negFin k).1 ≅ 𝟙_ C :=
  d.mulCompIso k (d.negFin k) ≪≫ eqToIso (congrArg (gPow d.g)
    (show (d.addFin k (d.negFin k)).1 = 0 by
      change (k.1 + (d.q - k.1) % d.q) % d.q = 0
      by_cases hk : k.1 = 0
      · simp [hk]
      · have hlt : d.q - k.1 < d.q := by omega
        rw [Nat.mod_eq_of_lt hlt, show k.1 + (d.q - k.1) = d.q by omega, Nat.mod_self]))

omit [Abelian C] [MonoidalPreadditive C] in
/-- Explicit formula for `(d.mulCompIso i j).hom`. -/
lemma mulCompIso_hom (d : CyclicBosonAlgebra C) (i j : Fin d.q) :
    (d.mulCompIso i j).hom =
      (gPowAddIso d.g i.1 j.1).hom ≫ (gPowRed d.g d.hq d.φ (i.1 + j.1)).hom := by
  rfl

omit [MonoidalPreadditive C] in
/-- Composing `(d.pairIso k).inv` with `(d.mulCompIso k (d.negFin k)).hom` and the `0`-th
biproduct inclusion yields the `0`-th biproduct inclusion. -/
lemma pairIso_inv_comp_mulCompIso_ι (d : CyclicBosonAlgebra C) (k : Fin d.q) :
    (d.pairIso k).inv ≫ (d.mulCompIso k (d.negFin k)).hom ≫
        biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin k (d.negFin k)) =
      biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ := by
  have hzero : (d.addFin k (d.negFin k)).1 = 0 := by
    change (k.1 + (d.q - k.1) % d.q) % d.q = 0
    by_cases hk : k.1 = 0
    · simp [hk]
    · have hlt : d.q - k.1 < d.q := by omega
      rw [Nat.mod_eq_of_lt hlt, show k.1 + (d.q - k.1) = d.q by omega, Nat.mod_self]
  have hfin : d.addFin k (d.negFin k) = ⟨0, d.hq⟩ := Fin.ext hzero
  have h1 : (d.pairIso k).inv ≫ (d.mulCompIso k (d.negFin k)).hom =
      eqToHom (congrArg (gPow d.g) hzero.symm) := by
    dsimp only [pairIso]
    rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [reassoc_of% h1]
  have h2 : ∀ (m : Fin d.q) (hm : m = ⟨0, d.hq⟩),
      eqToHom (congrArg (fun x : Fin d.q ↦ gPow d.g x.1) hm.symm) ≫
        biproduct.ι (fun x : Fin d.q ↦ gPow d.g x.1) m =
      biproduct.ι (fun x : Fin d.q ↦ gPow d.g x.1) ⟨0, d.hq⟩ := by
    rintro _ rfl; simp
  exact h2 (d.addFin k (d.negFin k)) hfin

/-- The multiplication morphism `μ : A ⊗ A ⟶ A` on `d.algebra`. -/
def mulHom (d : CyclicBosonAlgebra C) : d.algebra ⊗ d.algebra ⟶ d.algebra :=
  ∑ i : Fin d.q, ∑ j : Fin d.q,
    (biproduct.π (fun k : Fin d.q ↦ gPow d.g k.1) i ⊗ₘ
        biproduct.π (fun k : Fin d.q ↦ gPow d.g k.1) j) ≫
      (d.mulCompIso i j).hom ≫
      biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) (d.addFin i j)

/-- The unit morphism `η : 𝟙_ C ⟶ A` on `d.algebra`. -/
def oneHom (d : CyclicBosonAlgebra C) : 𝟙_ C ⟶ d.algebra :=
  biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) ⟨0, d.hq⟩

lemma ι_tensor_ι_mulHom (d : CyclicBosonAlgebra C) (i j : Fin d.q) :
    (biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i ⊗ₘ
        biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j) ≫ d.mulHom =
      (d.mulCompIso i j).hom ≫
        biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) (d.addFin i j) := by
  dsimp only [mulHom]
  rw [Preadditive.comp_sum]
  have h1 : ∀ i' : Fin d.q,
      (biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i ⊗ₘ
        biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j) ≫
      (∑ j' : Fin d.q,
        (biproduct.π (fun k : Fin d.q ↦ gPow d.g k.1) i' ⊗ₘ
          biproduct.π (fun k : Fin d.q ↦ gPow d.g k.1) j') ≫
        (d.mulCompIso i' j').hom ≫
        biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) (d.addFin i' j')) =
      if i = i' then
        (d.mulCompIso i j).hom ≫
          biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) (d.addFin i j)
      else 0 := by
    intro i'
    rw [Preadditive.comp_sum]
    split_ifs with hi
    · subst hi
      rw [Finset.sum_eq_single j]
      · rw [tensorHom_comp_tensorHom_assoc, biproduct.ι_π_self, biproduct.ι_π_self,
          id_tensorHom_id, Category.id_comp]
      · intro j' _ hj'
        rw [tensorHom_comp_tensorHom_assoc, biproduct.ι_π_ne _ hj'.symm,
          tensorHom_def, MonoidalPreadditive.whiskerLeft_zero, comp_zero, zero_comp]
      · intro h; exact absurd (Finset.mem_univ j) h
    · refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [tensorHom_comp_tensorHom_assoc, biproduct.ι_π_ne _ hi,
        tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_comp]
  simp_rw [h1]
  simp

omit [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] in
private lemma eqToHom_biproduct_ι {n : ℕ} {f : Fin n → C} {a b : Fin n} (h : a = b) :
    eqToHom (congrArg f h) ≫ biproduct.ι f b = biproduct.ι f a := by
  subst h; simp

omit [Abelian C] [MonoidalPreadditive C] in
private lemma mulCompIso_eqToHom (d : CyclicBosonAlgebra C) {i i' j j' : Fin d.q}
    (hi : i = i') (hj : j = j') :
    (eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) hi) ⊗ₘ
        eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) hj)) ≫
      (d.mulCompIso i' j').hom =
      (d.mulCompIso i j).hom ≫
        eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) (by rw [hi, hj])) := by
  subst hi; subst hj; simp

omit [BraidedCategory C] in
private lemma sum_tensorHom_local {ι : Type*} (s : Finset ι) {W X Y Z : C}
    (f : ι → (W ⟶ X)) (g : Y ⟶ Z) :
    (∑ i ∈ s, f i) ⊗ₘ g = ∑ i ∈ s, (f i ⊗ₘ g) := by
  simp only [tensorHom_def, sum_whiskerRight, Preadditive.sum_comp]

omit [BraidedCategory C] in
private lemma tensorHom_sum_local {ι : Type*} (s : Finset ι) {W X Y Z : C}
    (f : W ⟶ X) (g : ι → (Y ⟶ Z)) :
    f ⊗ₘ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ⊗ₘ g i) := by
  simp only [tensorHom_def, whiskerLeft_sum, Preadditive.comp_sum]

omit [BraidedCategory C] in
private lemma biproduct_tensor_ext {m n : ℕ}
    {f : Fin m → C} {h : Fin n → C} {Z : C} {φ ψ : (⨁ f) ⊗ (⨁ h) ⟶ Z}
    (hEq : ∀ i j, (biproduct.ι f i ⊗ₘ biproduct.ι h j) ≫ φ =
      (biproduct.ι f i ⊗ₘ biproduct.ι h j) ≫ ψ) : φ = ψ := by
  have hid1 : 𝟙 (⨁ f) = ∑ i : Fin m, biproduct.π f i ≫ biproduct.ι f i := biproduct.total.symm
  have hid2 : 𝟙 (⨁ h) = ∑ j : Fin n, biproduct.π h j ≫ biproduct.ι h j := biproduct.total.symm
  have hid : 𝟙 ((⨁ f) ⊗ (⨁ h)) =
      ∑ i : Fin m, ∑ j : Fin n, (biproduct.π f i ⊗ₘ biproduct.π h j) ≫
        (biproduct.ι f i ⊗ₘ biproduct.ι h j) := by
    rw [← id_tensorHom_id, hid1, hid2, sum_tensorHom_local]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorHom_sum_local]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tensorHom_comp_tensorHom]
  calc φ = 𝟙 ((⨁ f) ⊗ (⨁ h)) ≫ φ := (Category.id_comp _).symm
    _ = ∑ i : Fin m, ∑ j : Fin n, (biproduct.π f i ⊗ₘ biproduct.π h j) ≫
          ((biproduct.ι f i ⊗ₘ biproduct.ι h j) ≫ φ) := by
        rw [hid, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ Category.assoc _ _ _
    _ = ∑ i : Fin m, ∑ j : Fin n, (biproduct.π f i ⊗ₘ biproduct.π h j) ≫
          ((biproduct.ι f i ⊗ₘ biproduct.ι h j) ≫ ψ) := by
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hEq i j]
    _ = 𝟙 ((⨁ f) ⊗ (⨁ h)) ≫ ψ := by
        rw [hid, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ (Category.assoc _ _ _).symm
    _ = ψ := Category.id_comp _

omit [BraidedCategory C] in
private lemma biproduct_tensor3_ext {n : ℕ} {f : Fin n → C} {Z : C}
    {φ ψ : ((⨁ f) ⊗ (⨁ f)) ⊗ (⨁ f) ⟶ Z}
    (hEq : ∀ i j k, ((biproduct.ι f i ⊗ₘ biproduct.ι f j) ⊗ₘ biproduct.ι f k) ≫ φ =
      ((biproduct.ι f i ⊗ₘ biproduct.ι f j) ⊗ₘ biproduct.ι f k) ≫ ψ) : φ = ψ := by
  have hid1 : 𝟙 (⨁ f) = ∑ i : Fin n, biproduct.π f i ≫ biproduct.ι f i := biproduct.total.symm
  have hid2 : 𝟙 ((⨁ f) ⊗ (⨁ f)) =
      ∑ i : Fin n, ∑ j : Fin n, (biproduct.π f i ⊗ₘ biproduct.π f j) ≫
        (biproduct.ι f i ⊗ₘ biproduct.ι f j) := by
    rw [← id_tensorHom_id, hid1, sum_tensorHom_local]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tensorHom_sum_local]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tensorHom_comp_tensorHom]
  have hid3 : 𝟙 (((⨁ f) ⊗ (⨁ f)) ⊗ (⨁ f)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((biproduct.π f i ⊗ₘ biproduct.π f j) ⊗ₘ biproduct.π f k) ≫
        ((biproduct.ι f i ⊗ₘ biproduct.ι f j) ⊗ₘ biproduct.ι f k) := by
    rw [← id_tensorHom_id, hid2, hid1, sum_tensorHom_local]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_tensorHom_local]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tensorHom_sum_local]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← tensorHom_comp_tensorHom]
  calc φ = 𝟙 _ ≫ φ := (Category.id_comp _).symm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((biproduct.π f i ⊗ₘ biproduct.π f j) ⊗ₘ biproduct.π f k) ≫
          (((biproduct.ι f i ⊗ₘ biproduct.ι f j) ⊗ₘ biproduct.ι f k) ≫ φ) := by
        rw [hid3, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun k _ ↦ Category.assoc _ _ _
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          ((biproduct.π f i ⊗ₘ biproduct.π f j) ⊗ₘ biproduct.π f k) ≫
          (((biproduct.ι f i ⊗ₘ biproduct.ι f j) ⊗ₘ biproduct.ι f k) ≫ ψ) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by rw [hEq i j k]
    _ = 𝟙 _ ≫ ψ := by
        rw [hid3, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun k _ ↦ (Category.assoc _ _ _).symm
    _ = ψ := Category.id_comp _

omit [Abelian C] [MonoidalPreadditive C] in
private lemma gPowRed_add_right_lt (d : CyclicBosonAlgebra C) (a : ℕ) {k : ℕ} (hk : k < d.q) :
    (gPowRed d.g d.hq d.φ a).hom ▷ gPow d.g k ≫
        (gPowAddIso d.g (a % d.q) k).hom ≫
        (gPowRed d.g d.hq d.φ (a % d.q + k)).hom =
      (gPowAddIso d.g a k).hom ≫ (gPowRed d.g d.hq d.φ (a + k)).hom ≫
        eqToHom (congrArg (gPow d.g) (by simp [Nat.add_mod])) := by
  have hred := gPowRed_add d.g d.hg_boson d.hq d.φ a k
  have hk_eq : k = k % d.q := (Nat.mod_eq_of_lt hk).symm
  rw [gPowRed_of_lt d.g d.hq d.φ hk] at hred
  have hstep : (gPowRed d.g d.hq d.φ a).hom ▷ gPow d.g k ≫
      (gPowAddIso d.g (a % d.q) k).hom ≫
      (gPowRed d.g d.hq d.φ (a % d.q + k)).hom =
      ((gPowRed d.g d.hq d.φ a).hom ⊗ₘ
        (eqToIso (congrArg (gPow d.g) hk_eq)).hom) ≫
      (gPowAddIso d.g (a % d.q) (k % d.q)).hom ≫
      (gPowRed d.g d.hq d.φ (a % d.q + k % d.q)).hom ≫
      eqToHom (congrArg (gPow d.g) (by simp [← hk_eq])) := by
    rw [tensorHom_def]
    simp only [Category.assoc, eqToIso.hom]
    rw [gPowAddIso_eqToHom_right_assoc d.g (a % d.q) hk_eq,
      gPowRed_eqToHom_assoc d.g d.hq d.φ (congrArg (a % d.q + ·) hk_eq)]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hstep]
  have hEq : eqToHom (congrArg (gPow d.g)
      (by simp [← hk_eq] : (a % d.q + k % d.q) % d.q = (a % d.q + k) % d.q)) =
      eqToHom (congrArg (gPow d.g) (Nat.add_mod a k d.q).symm) ≫
        eqToHom (congrArg (gPow d.g) (by simp [Nat.add_mod])) := by
    rw [eqToHom_trans]
  rw [hEq, ← reassoc_of% hred]

omit [Abelian C] [MonoidalPreadditive C] in
private lemma gPowRed_add_left_lt (d : CyclicBosonAlgebra C) {i : ℕ} (hi : i < d.q) (b : ℕ) :
    gPow d.g i ◁ (gPowRed d.g d.hq d.φ b).hom ≫
        (gPowAddIso d.g i (b % d.q)).hom ≫
        (gPowRed d.g d.hq d.φ (i + b % d.q)).hom =
      (gPowAddIso d.g i b).hom ≫ (gPowRed d.g d.hq d.φ (i + b)).hom ≫
        eqToHom (congrArg (gPow d.g) (by simp [Nat.add_mod])) := by
  have hred := gPowRed_add d.g d.hg_boson d.hq d.φ i b
  have hi_eq : i = i % d.q := (Nat.mod_eq_of_lt hi).symm
  rw [gPowRed_of_lt d.g d.hq d.φ hi] at hred
  have hstep : gPow d.g i ◁ (gPowRed d.g d.hq d.φ b).hom ≫
      (gPowAddIso d.g i (b % d.q)).hom ≫
      (gPowRed d.g d.hq d.φ (i + b % d.q)).hom =
      ((eqToIso (congrArg (gPow d.g) hi_eq)).hom ⊗ₘ
        (gPowRed d.g d.hq d.φ b).hom) ≫
      (gPowAddIso d.g (i % d.q) (b % d.q)).hom ≫
      (gPowRed d.g d.hq d.φ (i % d.q + b % d.q)).hom ≫
      eqToHom (congrArg (gPow d.g) (by simp [← hi_eq])) := by
    rw [tensorHom_def']
    simp only [Category.assoc, eqToIso.hom]
    rw [gPowAddIso_eqToHom_left_assoc d.g hi_eq (b % d.q),
      gPowRed_eqToHom_assoc d.g d.hq d.φ (congrArg (· + b % d.q) hi_eq)]
    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hstep]
  have hEq : eqToHom (congrArg (gPow d.g)
      (by simp [← hi_eq] : (i % d.q + b % d.q) % d.q = (i + b % d.q) % d.q)) =
      eqToHom (congrArg (gPow d.g) (Nat.add_mod i b d.q).symm) ≫
        eqToHom (congrArg (gPow d.g) (by simp [Nat.add_mod])) := by
    rw [eqToHom_trans]
  rw [hEq, ← reassoc_of% hred]

omit [Abelian C] [MonoidalPreadditive C] in
private lemma mulCompIso_assoc (d : CyclicBosonAlgebra C) (i j k : Fin d.q) :
    (d.mulCompIso i j).hom ▷ gPow d.g k.1 ≫ (d.mulCompIso (d.addFin i j) k).hom =
      (α_ (gPow d.g i.1) (gPow d.g j.1) (gPow d.g k.1)).hom ≫
        gPow d.g i.1 ◁ (d.mulCompIso j k).hom ≫
        (d.mulCompIso i (d.addFin j k)).hom ≫
        eqToHom (congrArg (gPow d.g) (by
          change ((i.1 + (j.1 + k.1) % d.q) % d.q) = (((i.1 + j.1) % d.q + k.1) % d.q)
          simp [Nat.add_assoc])) := by
  dsimp only [mulCompIso, Iso.trans_hom, addFin]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [gPowRed_add_right_lt d (i.1 + j.1) k.2, reassoc_of% (gPowRed_add_left_lt d i.2 (j.1 + k.1))]
  rw [reassoc_of% (gPowAddIso_assoc d.g i.1 j.1 k.1)]
  congr 3
  rw [gPowRed_eqToHom_assoc d.g d.hq d.φ (Nat.add_assoc i.1 j.1 k.1).symm]
  simp only [eqToHom_trans]

/-- The monoid object instance on `d.algebra`. -/
@[instance_reducible]
def monObj (d : CyclicBosonAlgebra C) : MonObj d.algebra where
  one := d.oneHom
  mul := d.mulHom
  one_mul := by
    rw [← cancel_epi (λ_ d.algebra).inv, Iso.inv_hom_id]
    apply biproduct.hom_ext'
    intro j
    rw [Category.comp_id]
    calc biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j ≫ (λ_ d.algebra).inv ≫
          d.oneHom ▷ d.algebra ≫ d.mulHom
        = (λ_ (gPow d.g j.1)).inv ≫
            (biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) ⟨0, d.hq⟩ ⊗ₘ
              biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j) ≫ d.mulHom := by
          rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
          rfl
      _ = (λ_ (gPow d.g j.1)).inv ≫ (d.mulCompIso ⟨0, d.hq⟩ j).hom ≫
            biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) (d.addFin ⟨0, d.hq⟩ j) := by
          rw [ι_tensor_ι_mulHom]
      _ = biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j := by
          dsimp only [mulCompIso, Iso.trans_hom]
          rw [gPowAddIso_zero_left, gPowRed_of_lt d.g d.hq d.φ (by simp [j.2])]
          have hadd : j = d.addFin ⟨0, d.hq⟩ j :=
            Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
          simp only [eqToIso.hom, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]
          exact eqToHom_biproduct_ι (f := fun k : Fin d.q ↦ gPow d.g k.1) hadd
  mul_one := by
    rw [← cancel_epi (ρ_ d.algebra).inv, Iso.inv_hom_id]
    apply biproduct.hom_ext'
    intro i
    rw [Category.comp_id]
    calc biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i ≫ (ρ_ d.algebra).inv ≫
          d.algebra ◁ d.oneHom ≫ d.mulHom
        = (ρ_ (gPow d.g i.1)).inv ≫
            (biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i ⊗ₘ
              biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) ⟨0, d.hq⟩) ≫ d.mulHom := by
          rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc]
          rfl
      _ = (ρ_ (gPow d.g i.1)).inv ≫ (d.mulCompIso i ⟨0, d.hq⟩).hom ≫
            biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) (d.addFin i ⟨0, d.hq⟩) := by
          rw [ι_tensor_ι_mulHom]
      _ = biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i := by
          dsimp only [mulCompIso, Iso.trans_hom]
          rw [gPowAddIso_zero_right, gPowRed_of_lt d.g d.hq d.φ (by simp [i.2])]
          have hadd : i = d.addFin i ⟨0, d.hq⟩ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
          simp only [eqToIso.hom, Category.assoc, Iso.inv_hom_id_assoc]
          exact eqToHom_biproduct_ι (f := fun k : Fin d.q ↦ gPow d.g k.1) hadd
  mul_assoc := by
    apply biproduct_tensor3_ext
    intro i j k
    have hL : ((biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j) ⊗ₘ
        biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k) ≫ d.mulHom ▷ d.algebra ≫ d.mulHom =
        (d.mulCompIso i j).hom ▷ gPow d.g k.1 ≫ (d.mulCompIso (d.addFin i j) k).hom ≫
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin (d.addFin i j) k) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, ι_tensor_ι_mulHom, Category.comp_id]
      have h1 : (((d.mulCompIso i j).hom ≫
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin i j)) ⊗ₘ
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k) =
          (d.mulCompIso i j).hom ▷ gPow d.g k.1 ≫
            (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin i j) ⊗ₘ
              biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [h1, Category.assoc, ι_tensor_ι_mulHom]
    have hR : ((biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j) ⊗ₘ
        biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k) ≫
        (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ d.mulHom ≫ d.mulHom =
        (α_ (gPow d.g i.1) (gPow d.g j.1) (gPow d.g k.1)).hom ≫
          gPow d.g i.1 ◁ (d.mulCompIso j k).hom ≫
          (d.mulCompIso i (d.addFin j k)).hom ≫
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin i (d.addFin j k)) := by
      rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, ι_tensor_ι_mulHom]
      have h1 : (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
          ((d.mulCompIso j k).hom ≫ biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin j k))) =
          gPow d.g i.1 ◁ (d.mulCompIso j k).hom ≫
            (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) i ⊗ₘ
              biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.addFin j k)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      rw [h1, Category.assoc, ι_tensor_ι_mulHom]
    rw [hL, hR, ← Category.assoc, mulCompIso_assoc]
    have hfin : d.addFin i (d.addFin j k) = d.addFin (d.addFin i j) k :=
      Fin.ext (by simp [Nat.add_assoc])
    simp only [Category.assoc]
    congr 3
    exact eqToHom_biproduct_ι (f := fun m : Fin d.q ↦ gPow d.g m.1) hfin

/-- `d.algebra` is a commutative monoid object in `C`. -/
theorem isCommMonObj (d : CyclicBosonAlgebra C) :
    let _ := d.monObj
    IsCommMonObj d.algebra := by
  let _ := d.monObj
  refine ⟨?_⟩
  apply biproduct_tensor_ext
  intro i j
  rw [braiding_naturality_assoc]
  change (β_ (gPow d.g i.1) (gPow d.g j.1)).hom ≫
      (biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j ⊗ₘ
        biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i) ≫ d.mulHom =
    (biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) i ⊗ₘ
      biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) j) ≫ d.mulHom
  rw [ι_tensor_ι_mulHom, ι_tensor_ι_mulHom]
  dsimp only [mulCompIso, Iso.trans_hom]
  rw [← Category.assoc, ← Category.assoc, gPow_braiding_eq d.g d.hg_boson i.1 j.1]
  have hfin : d.addFin i j = d.addFin j i := Fin.ext (by simp [Nat.add_comm])
  simp only [Category.assoc]
  rw [gPowRed_eqToHom_assoc d.g d.hq d.φ (Nat.add_comm i.1 j.1)]
  congr 2
  exact eqToHom_biproduct_ι (f := fun m : Fin d.q ↦ gPow d.g m.1) hfin

/-- `d.algebra` is transparent in `C`: its double braiding with any object `Y` is the identity. -/
theorem transparent (d : CyclicBosonAlgebra C) (Y : C) :
    (β_ d.algebra Y).hom ≫ (β_ Y d.algebra).hom = 𝟙 (d.algebra ⊗ Y) := by
  let eB := (MonoidalCategory.tensorRight Y).mapBiproduct (fun k : Fin d.q ↦ gPow d.g k.1)
  rw [← cancel_epi eB.inv]
  apply biproduct.hom_ext'
  intro k
  have hι : biproduct.ι ((MonoidalCategory.tensorRight Y).obj ∘
      fun m : Fin d.q ↦ gPow d.g m.1) k ≫ eB.inv =
      biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ▷ Y := by
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]; rfl
  have h1 : eB.inv ≫ 𝟙 (d.algebra ⊗ Y) = eB.inv := Category.comp_id _
  rw [h1, ← Category.assoc, hι, braiding_naturality_left_assoc, braiding_naturality_right,
    reassoc_of% (gPow_transparent d.g d.hg_trans k.1 Y)]

/-- The unit of `d.monObj` is `d.oneHom`. -/
@[simp] theorem monObj_one (d : CyclicBosonAlgebra C) :
    let _ := d.monObj; η[d.algebra] = d.oneHom := by rfl

/-- The multiplication of `d.monObj` is `d.mulHom`. -/
@[simp] theorem monObj_mul (d : CyclicBosonAlgebra C) :
    let _ := d.monObj; μ[d.algebra] = d.mulHom := by rfl

omit [MonoidalPreadditive C] in
/-- Unfolding of `d.oneHom` as the degree-0 biproduct inclusion. -/
theorem oneHom_eq (d : CyclicBosonAlgebra C) :
    d.oneHom = biproduct.ι (fun k : Fin d.q ↦ gPow d.g k.1) ⟨0, d.hq⟩ := by rfl

end MonoidAlgebra

section LinearAlgebra

universe w

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

section Separability

variable (R : Type w) [CommRing R] [Linear R C]

omit [MonoidalPreadditive C] in
/-- The separability element `e_sep : 𝟙_ C ⟶ A ⊗ A` of `d.algebra` over a commutative ring `R`
in which `(d.q : R)` is invertible. -/
def sepElem (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    𝟙_ C ⟶ d.algebra ⊗ d.algebra :=
  ⅟(d.q : R) • ∑ k : Fin d.q, (d.pairIso k).inv ≫
    (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ⊗ₘ
      biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.negFin k))

/-- `sepElem` splits the multiplication `μ : A ⊗ A ⟶ A` onto the unit `η : 𝟙_ C ⟶ A`. -/
theorem sepElem_mul (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    let _ := d.monObj
    d.sepElem R ≫ μ[d.algebra] = η[d.algebra] := by
  let _ := d.monObj
  change d.sepElem R ≫ d.mulHom = d.oneHom
  dsimp only [sepElem]
  rw [Linear.smul_comp, Preadditive.sum_comp]
  have hterm (k : Fin d.q) :
      ((d.pairIso k).inv ≫
        (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ⊗ₘ
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.negFin k))) ≫ d.mulHom =
      d.oneHom := by
    rw [Category.assoc, ι_tensor_ι_mulHom]
    dsimp only [pairIso, Iso.trans_inv, eqToIso.inv, oneHom]
    have hadd0 : (⟨0, d.hq⟩ : Fin d.q) = d.addFin k (d.negFin k) := Fin.ext (by
      change 0 = (k.1 + (d.q - k.1) % d.q) % d.q
      by_cases hk : k.1 = 0
      · simp [hk]
      · have hlt : d.q - k.1 < d.q := by omega
        rw [Nat.mod_eq_of_lt hlt, show k.1 + (d.q - k.1) = d.q by omega, Nat.mod_self])
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact eqToHom_biproduct_ι (f := fun m : Fin d.q ↦ gPow d.g m.1) hadd0
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    invOf_mul_self, one_smul]

/-- Projecting the first factor of `sepElem` to degree `0` recovers `⅟(q : R) • (1 ⊗ η)`. -/
theorem sepElem_proj_zero (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    let _ := d.monObj
    d.sepElem R ≫ (biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) ⟨0, d.hq⟩ ▷ d.algebra) =
      ⅟(d.q : R) • ((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[d.algebra]) := by
  let _ := d.monObj
  dsimp only [sepElem]
  rw [Linear.smul_comp, Preadditive.sum_comp]
  congr 1
  rw [Finset.sum_eq_single (⟨0, d.hq⟩ : Fin d.q)]
  · rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, biproduct.ι_π_self,
      Category.comp_id]
    have hneg0 : (⟨0, d.hq⟩ : Fin d.q) = d.negFin ⟨0, d.hq⟩ := Fin.ext (by simp)
    have hp0 : (d.pairIso ⟨0, d.hq⟩).inv =
        (λ_ (𝟙_ C)).inv ≫
          𝟙_ C ◁ eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) hneg0) := by
      rw [← cancel_epi (d.pairIso ⟨0, d.hq⟩).hom, Iso.hom_inv_id]
      dsimp only [pairIso, mulCompIso, Iso.trans_hom, eqToIso.hom]
      have h00 : (0 + (d.negFin ⟨0, d.hq⟩).1) < d.q := by simp [d.hq]
      rw [gPowAddIso_zero_left, gPowRed_of_lt d.g d.hq d.φ h00]
      simp only [eqToIso.hom, Category.assoc, eqToHom_trans]
      rw [← leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
      simp only [← whiskerLeft_comp, eqToHom_trans, eqToHom_refl, whiskerLeft_id]
    rw [hp0, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      eqToHom_biproduct_ι (f := fun m : Fin d.q ↦ gPow d.g m.1) hneg0, id_tensorHom]
    rfl
  · intro k _ hk
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, biproduct.ι_π_ne _ hk,
      tensorHom_def, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Casimir (bimodule-centrality) identity for `sepElem`. -/
theorem sepElem_casimir (d : CyclicBosonAlgebra C) [MonoidalLinear R C] [Invertible (d.q : R)] :
    let _ := d.monObj
    (λ_ d.algebra).inv ≫ d.sepElem R ▷ d.algebra ≫
        (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ μ[d.algebra] =
      (ρ_ d.algebra).inv ≫ d.algebra ◁ d.sepElem R ≫
        (α_ d.algebra d.algebra d.algebra).inv ≫ μ[d.algebra] ▷ d.algebra := by
  let _ := d.monObj
  let f : Fin d.q → C := fun m ↦ gPow d.g m.1
  apply biproduct.hom_ext'
  intro j
  change biproduct.ι f j ≫ (λ_ d.algebra).inv ≫ d.sepElem R ▷ d.algebra ≫
      (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ d.mulHom =
    biproduct.ι f j ≫ (ρ_ d.algebra).inv ≫ d.algebra ◁ d.sepElem R ≫
      (α_ d.algebra d.algebra d.algebra).inv ≫ d.mulHom ▷ d.algebra
  -- Expand both sides as `⅟(q : R) • ∑ a : Fin d.q, ...` into `(a, b)` with `a + b = j`.
  dsimp only [sepElem]
  rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul]
  congr 1
  rw [sum_whiskerRight, whiskerLeft_sum]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  -- Reindex the RHS sum via `k' ↦ d.addFin (d.negFin j) a` (a bijection on `Fin d.q`).
  let σ : Fin d.q ≃ Fin d.q :=
    { toFun := fun a ↦ d.addFin (d.negFin j) a
      invFun := fun k ↦ d.addFin j k
      left_inv := fun a ↦ Fin.ext (by
        change (j.1 + ((d.q - j.1) % d.q + a.1) % d.q) % d.q = a.1
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
        by_cases hj : j.1 = 0
        · simp [hj, Nat.mod_eq_of_lt a.2]
        · have hlt : d.q - j.1 < d.q := by omega
          rw [Nat.mod_eq_of_lt hlt, show j.1 + (d.q - j.1) = d.q by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt a.2])
      right_inv := fun k ↦ Fin.ext (by
        change ((d.q - j.1) % d.q + (j.1 + k.1) % d.q) % d.q = k.1
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
        by_cases hj : j.1 = 0
        · simp [hj, Nat.mod_eq_of_lt k.2]
        · rw [show d.q - j.1 + j.1 = d.q by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt k.2]) }
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let b : Fin d.q := d.addFin (d.negFin a) j
  have hσ_a : d.addFin j (σ a) = a := σ.left_inv a
  have hneg_σ : d.negFin (σ a) = b := Fin.ext (by
    change (d.q - ((d.q - j.1) % d.q + a.1) % d.q) % d.q = ((d.q - a.1) % d.q + j.1) % d.q
    have h1 : (((d.q - j.1) % d.q + a.1) % d.q + ((d.q - a.1) % d.q + j.1) % d.q) % d.q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have : (d.q - j.1) % d.q + a.1 + ((d.q - a.1) % d.q + j.1) =
          ((d.q - j.1) % d.q + j.1) + ((d.q - a.1) % d.q + a.1) := by omega
      rw [this, Nat.add_mod]
      have h0 (x : Fin d.q) : ((d.q - x.1) % d.q + x.1) % d.q = 0 := by
        by_cases hx : x.1 = 0
        · simp [hx]
        · rw [Nat.mod_eq_of_lt (by omega : d.q - x.1 < d.q),
            show d.q - x.1 + x.1 = d.q by omega, Nat.mod_self]
      rw [h0 j, h0 a]; simp
    have h2 : (((d.q - j.1) % d.q + a.1) % d.q +
        (d.q - ((d.q - j.1) % d.q + a.1) % d.q) % d.q) % d.q = 0 := by
      set u := ((d.q - j.1) % d.q + a.1) % d.q
      have hu : u < d.q := Nat.mod_lt _ d.hq
      by_cases h0 : u = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : d.q - u < d.q),
          show u + (d.q - u) = d.q by omega, Nat.mod_self]
    set u := ((d.q - j.1) % d.q + a.1) % d.q
    set x := (d.q - u) % d.q
    set y := ((d.q - a.1) % d.q + j.1) % d.q
    have hx : x < d.q := Nat.mod_lt _ d.hq
    have hy : y < d.q := Nat.mod_lt _ d.hq
    have hu : u < d.q := Nat.mod_lt _ d.hq
    by_cases hu0 : u = 0
    · rw [hu0, zero_add, Nat.mod_eq_of_lt hx] at h2
      rw [hu0, zero_add, Nat.mod_eq_of_lt hy] at h1
      omega
    · have hux : u + x = d.q := by
        by_contra hne
        have hlt : u + x < 2 * d.q := by omega
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · rw [Nat.mod_eq_of_lt hlt'] at h2; omega
        · have hsub : (u + x) % d.q = u + x - d.q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h2; omega
      have huy : u + y = d.q := by
        by_contra hne
        have hlt : u + y < 2 * d.q := by omega
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
        · have hsub : (u + y) % d.q = u + y - d.q := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
      omega)
  have hab : d.addFin a b = j := Fin.ext (by
    change (a.1 + ((d.q - a.1) % d.q + j.1) % d.q) % d.q = j.1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
    by_cases ha : a.1 = 0
    · simp [ha, Nat.mod_eq_of_lt j.2]
    · rw [Nat.mod_eq_of_lt (by omega : d.q - a.1 < d.q),
        show a.1 + (d.q - a.1) = d.q by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.2])
  -- Compute LHS term `a`: factors through `ι a ⊗ₘ ι b`.
  let lhsMap : f j ⟶ f a ⊗ f b :=
    (λ_ (f j)).inv ≫ (d.pairIso a).inv ▷ f j ≫
      (α_ (f a) (f (d.negFin a)) (f j)).hom ≫ f a ◁ (d.mulCompIso (d.negFin a) j).hom
  let rhsMap : f j ⟶ f a ⊗ f b :=
    (ρ_ (f j)).inv ≫ f j ◁ (d.pairIso (σ a)).inv ≫
      (α_ (f j) (f (σ a)) (f (d.negFin (σ a)))).inv ≫
      (d.mulCompIso j (σ a)).hom ▷ f (d.negFin (σ a)) ≫
      (eqToHom (congrArg f hσ_a) ⊗ₘ eqToHom (congrArg f hneg_σ))
  have hL_term :
      biproduct.ι f j ≫ (λ_ d.algebra).inv ≫
        ((d.pairIso a).inv ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f (d.negFin a))) ▷ d.algebra ≫
        (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ d.mulHom =
      lhsMap ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
    have h1 : (biproduct.ι f a ⊗ₘ (biproduct.ι f (d.negFin a) ⊗ₘ biproduct.ι f j)) ≫
        d.algebra ◁ d.mulHom =
        (biproduct.ι f a ⊗ₘ ((d.mulCompIso (d.negFin a) j).hom ≫ biproduct.ι f b)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, ι_tensor_ι_mulHom]
    have h2 : (biproduct.ι f a ⊗ₘ ((d.mulCompIso (d.negFin a) j).hom ≫ biproduct.ι f b)) =
        f a ◁ (d.mulCompIso (d.negFin a) j).hom ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hstep1 : ((biproduct.ι f a ⊗ₘ biproduct.ι f (d.negFin a)) ⊗ₘ biproduct.ι f j) ≫
        (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ d.mulHom =
        (α_ (f a) (f (d.negFin a)) (f j)).hom ≫
          f a ◁ (d.mulCompIso (d.negFin a) j).hom ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
      rw [associator_naturality_assoc, h1, h2]
    calc biproduct.ι f j ≫ (λ_ d.algebra).inv ≫
          ((d.pairIso a).inv ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f (d.negFin a))) ▷ d.algebra ≫
          (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ d.mulHom
        = (λ_ (f j)).inv ≫ (d.pairIso a).inv ▷ f j ≫
            ((biproduct.ι f a ⊗ₘ biproduct.ι f (d.negFin a)) ⊗ₘ biproduct.ι f j) ≫
            (α_ d.algebra d.algebra d.algebra).hom ≫ d.algebra ◁ d.mulHom := by
          rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight_assoc,
            whisker_exchange_assoc, whisker_exchange_assoc, ← tensorHom_def_assoc]
      _ = lhsMap ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
          rw [hstep1]; simp only [lhsMap, Category.assoc]
  have hR_term :
      biproduct.ι f j ≫ (ρ_ d.algebra).inv ≫
        d.algebra ◁ ((d.pairIso (σ a)).inv ≫
          (biproduct.ι f (σ a) ⊗ₘ biproduct.ι f (d.negFin (σ a)))) ≫
        (α_ d.algebra d.algebra d.algebra).inv ≫ d.mulHom ▷ d.algebra =
      rhsMap ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
    have h1 : ((biproduct.ι f j ⊗ₘ biproduct.ι f (σ a)) ⊗ₘ biproduct.ι f (d.negFin (σ a))) ≫
        d.mulHom ▷ d.algebra =
        ((d.mulCompIso j (σ a)).hom ≫ biproduct.ι f (d.addFin j (σ a))) ⊗ₘ
          biproduct.ι f (d.negFin (σ a)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ι_tensor_ι_mulHom]
    have h2 : (((d.mulCompIso j (σ a)).hom ≫ biproduct.ι f (d.addFin j (σ a))) ⊗ₘ
          biproduct.ι f (d.negFin (σ a))) =
        (d.mulCompIso j (σ a)).hom ▷ f (d.negFin (σ a)) ≫
          (eqToHom (congrArg f hσ_a) ⊗ₘ eqToHom (congrArg f hneg_σ)) ≫
          (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom,
        eqToHom_biproduct_ι (f := f) hσ_a, eqToHom_biproduct_ι (f := f) hneg_σ,
        tensorHom_comp_tensorHom, Category.id_comp]
    calc biproduct.ι f j ≫ (ρ_ d.algebra).inv ≫
          d.algebra ◁ ((d.pairIso (σ a)).inv ≫
            (biproduct.ι f (σ a) ⊗ₘ biproduct.ι f (d.negFin (σ a)))) ≫
          (α_ d.algebra d.algebra d.algebra).inv ≫ d.mulHom ▷ d.algebra
        = (ρ_ (f j)).inv ≫ f j ◁ (d.pairIso (σ a)).inv ≫
            (biproduct.ι f j ⊗ₘ (biproduct.ι f (σ a) ⊗ₘ biproduct.ι f (d.negFin (σ a)))) ≫
            (α_ d.algebra d.algebra d.algebra).inv ≫ d.mulHom ▷ d.algebra := by
          rw [rightUnitor_inv_naturality_assoc, whiskerLeft_comp_assoc,
            ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← tensorHom_def'_assoc]
      _ = rhsMap ≫ (biproduct.ι f a ⊗ₘ biproduct.ι f b) := by
          rw [associator_inv_naturality_assoc, h1, h2]
          simp only [rhsMap, Category.assoc]
          rfl
  rw [hL_term, hR_term]
  congr 1
  -- Both `lhsMap` and `rhsMap` compose with the iso `(d.mulCompIso a b).hom` to `eqToHom hab.symm`!
  rw [← cancel_mono (d.mulCompIso a b).hom]
  have hL_mul : lhsMap ≫ (d.mulCompIso a b).hom = eqToHom (congrArg f hab.symm) := by
    dsimp only [lhsMap]
    simp only [Category.assoc]
    have hass := mulCompIso_assoc d a (d.negFin a) j
    have hmod : (((a.1 + (d.negFin a).1) % d.q + j.1) % d.q) =
        ((a.1 + ((d.negFin a).1 + j.1) % d.q) % d.q) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_assoc]
    have hL2 : (α_ (f a) (f (d.negFin a)) (f j)).hom ≫
        f a ◁ (d.mulCompIso (d.negFin a) j).hom ≫ (d.mulCompIso a b).hom =
        (d.mulCompIso a (d.negFin a)).hom ▷ f j ≫
          (d.mulCompIso (d.addFin a (d.negFin a)) j).hom ≫
          eqToHom (congrArg (gPow d.g) hmod) := by
      have h' := congrArg (· ≫ eqToHom (congrArg (gPow d.g) hmod)) hass
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
      exact h'.symm
    rw [hL2]
    have hadd0 : (⟨0, d.hq⟩ : Fin d.q) = d.addFin a (d.negFin a) := Fin.ext (by
      change 0 = (a.1 + (d.q - a.1) % d.q) % d.q
      by_cases ha : a.1 = 0
      · simp [ha]
      · rw [Nat.mod_eq_of_lt (by omega : d.q - a.1 < d.q),
          show a.1 + (d.q - a.1) = d.q by omega, Nat.mod_self])
    rw [← comp_whiskerRight_assoc]
    dsimp only [pairIso, Iso.trans_inv, eqToIso.inv]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h0j_eq : (eqToHom (congrArg f hadd0) ▷ f j) ≫
        (d.mulCompIso (d.addFin a (d.negFin a)) j).hom =
        (d.mulCompIso ⟨0, d.hq⟩ j).hom ≫
          eqToHom (congrArg f (by rw [hadd0])) := by
      have h := mulCompIso_eqToHom d hadd0 (rfl : j = j)
      simpa [tensorHom_id] using h
    rw [← Category.assoc (eqToHom _ ▷ f j), h0j_eq]
    have h0j : (d.mulCompIso ⟨0, d.hq⟩ j).hom =
        (λ_ (f j)).hom ≫ eqToHom (congrArg f (Fin.ext (by
          change j.1 = (0 + j.1) % d.q; simp [Nat.mod_eq_of_lt j.2]))) := by
      dsimp only [mulCompIso, Iso.trans_hom]
      rw [gPowAddIso_zero_left, gPowRed_of_lt d.g d.hq d.φ (by simp [j.2])]
      simp only [eqToIso.hom, Category.assoc, eqToHom_trans]
      rfl
    rw [h0j]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans]
  have hR_mul : rhsMap ≫ (d.mulCompIso a b).hom = eqToHom (congrArg f hab.symm) := by
    dsimp only [rhsMap]
    simp only [Category.assoc]
    rw [mulCompIso_eqToHom d hσ_a hneg_σ,
      ← Category.assoc ((d.mulCompIso j (σ a)).hom ▷ _), mulCompIso_assoc]
    have hadd0 : (⟨0, d.hq⟩ : Fin d.q) = d.addFin (σ a) (d.negFin (σ a)) := Fin.ext (by
      change 0 = ((σ a).1 + (d.q - (σ a).1) % d.q) % d.q
      by_cases h0 : (σ a).1 = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : d.q - (σ a).1 < d.q),
          show (σ a).1 + (d.q - (σ a).1) = d.q by omega, Nat.mod_self])
    dsimp only [f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    dsimp only [pairIso, Iso.trans_inv, eqToIso.inv]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hj0_eq : gPow d.g j.1 ◁ eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) hadd0) ≫
        (d.mulCompIso j (d.addFin (σ a) (d.negFin (σ a)))).hom =
        (d.mulCompIso j ⟨0, d.hq⟩).hom ≫
          eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) (by rw [hadd0])) := by
      have h := mulCompIso_eqToHom d (rfl : j = j) hadd0
      simpa [id_tensorHom] using h
    rw [← Category.assoc (gPow d.g j.1 ◁ eqToHom _), hj0_eq]
    have hj0 : (d.mulCompIso j ⟨0, d.hq⟩).hom =
        (ρ_ (gPow d.g j.1)).hom ≫ eqToHom (congrArg (fun m : Fin d.q ↦ gPow d.g m.1) (Fin.ext (by
          change j.1 = (j.1 + 0) % d.q; simp [Nat.mod_eq_of_lt j.2]))) := by
      dsimp only [mulCompIso, Iso.trans_hom]
      rw [gPowAddIso_zero_right, gPowRed_of_lt d.g d.hq d.φ (by simp [j.2])]
      simp only [eqToIso.hom]
    rw [hj0]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans]
  rw [hL_mul, hR_mul]

omit [MonoidalPreadditive C] in
/-- Unfolding of `d.sepElem`. -/
theorem sepElem_eq (d : CyclicBosonAlgebra C) [Invertible (d.q : R)] :
    d.sepElem R =
      ⅟(d.q : R) • ∑ k : Fin d.q, (d.pairIso k).inv ≫
        (biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ⊗ₘ
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) (d.negFin k)) := by rfl

end Separability

section CyclicAut

variable {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
private lemma ι_sum_scale (d : CyclicBosonAlgebra C) (c : Fin d.q → R) (k : Fin d.q) :
    biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ≫
        (∑ j : Fin d.q, (c j) • (biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) j ≫
          biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) j)) =
      (c k) • biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single k]
  · rw [Linear.comp_smul, biproduct.ι_π_self_assoc]
  · intro j _ hj; rw [Linear.comp_smul, biproduct.ι_π_ne_assoc _ hj.symm, zero_comp, smul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The degree-`k` scalar automorphism `σ_ζ : d.algebra ≅ d.algebra` multiplying summand `k` by
`ζ ^ k.1` for a `q`-th root of unity `ζ : R`. -/
def cyclicAut (d : CyclicBosonAlgebra C) (ζ : R) (hζ : ζ ^ d.q = 1) :
    d.algebra ≅ d.algebra where
  hom := ∑ k : Fin d.q, (ζ ^ k.1) • (biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) k ≫
    biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k)
  inv := ∑ k : Fin d.q, ((ζ ^ (d.q - 1)) ^ k.1) •
    (biproduct.π (fun m : Fin d.q ↦ gPow d.g m.1) k ≫
      biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k)
  hom_inv_id := by
    have hinv : ζ * ζ ^ (d.q - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel d.hq, hζ]
    apply biproduct.hom_ext'
    intro k
    rw [Category.comp_id, ← Category.assoc, ι_sum_scale, Linear.smul_comp, ι_sum_scale,
      smul_smul, ← mul_pow, hinv, one_pow, one_smul]
  inv_hom_id := by
    have hinv : ζ ^ (d.q - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel d.hq, hζ]
    apply biproduct.hom_ext'
    intro k
    rw [Category.comp_id, ← Category.assoc, ι_sum_scale, Linear.smul_comp, ι_sum_scale,
      smul_smul, ← mul_pow, hinv, one_pow, one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
lemma ι_cyclicAut_hom (d : CyclicBosonAlgebra C) (ζ : R) (hζ : ζ ^ d.q = 1) (k : Fin d.q) :
    biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ≫ (d.cyclicAut ζ hζ).hom =
      (ζ ^ k.1) • biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k :=
  ι_sum_scale d (fun j ↦ ζ ^ j.1) k

/-- `cyclicAut ζ hζ` is a monoid automorphism of `d.algebra`. -/
theorem isMonHom_cyclicAut (d : CyclicBosonAlgebra C) (ζ : R) (hζ : ζ ^ d.q = 1) :
    let _ := d.monObj
    IsMonHom (d.cyclicAut ζ hζ).hom := by
  let _ := d.monObj
  refine ⟨?_, ?_⟩
  · change d.oneHom ≫ (d.cyclicAut ζ hζ).hom = d.oneHom
    dsimp only [oneHom]
    rw [ι_cyclicAut_hom, pow_zero, one_smul]
  · change d.mulHom ≫ (d.cyclicAut ζ hζ).hom =
      ((d.cyclicAut ζ hζ).hom ⊗ₘ (d.cyclicAut ζ hζ).hom) ≫ d.mulHom
    apply biproduct_tensor_ext
    intro i j
    rw [← Category.assoc, ι_tensor_ι_mulHom, Category.assoc, ι_cyclicAut_hom, Linear.comp_smul]
    rw [tensorHom_comp_tensorHom_assoc, ι_cyclicAut_hom, ι_cyclicAut_hom,
      tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def,
      smul_smul, Linear.smul_comp, ι_tensor_ι_mulHom]
    have hpow : ζ ^ (d.addFin i j).1 = ζ ^ i.1 * ζ ^ j.1 := by
      rw [← pow_add]; change ζ ^ ((i.1 + j.1) % d.q) = ζ ^ (i.1 + j.1)
      calc ζ ^ ((i.1 + j.1) % d.q)
          = (ζ ^ d.q) ^ ((i.1 + j.1) / d.q) * ζ ^ ((i.1 + j.1) % d.q) := by
            rw [hζ, one_pow, _root_.one_mul]
        _ = ζ ^ (d.q * ((i.1 + j.1) / d.q) + (i.1 + j.1) % d.q) := by rw [pow_add, pow_mul]
        _ = ζ ^ (i.1 + j.1) := by rw [Nat.div_add_mod]
    rw [hpow]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
lemma ι_cyclicAut_inv (d : CyclicBosonAlgebra C) (ζ : R) (hζ : ζ ^ d.q = 1) (k : Fin d.q) :
    biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k ≫ (d.cyclicAut ζ hζ).inv =
      ((ζ ^ (d.q - 1)) ^ k.1) • biproduct.ι (fun m : Fin d.q ↦ gPow d.g m.1) k :=
  ι_sum_scale d (fun j ↦ (ζ ^ (d.q - 1)) ^ j.1) k

end CyclicAut

end LinearAlgebra

/-- Canonical `Invertible (d.q : R)` instance over any characteristic-zero division ring `R`. -/
@[instance_reducible]
def invertibleOrder {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (d : CyclicBosonAlgebra C) (R : Type*) [DivisionRing R] [CharZero R] :
    Invertible (d.q : R) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr d.hq.ne')

end CyclicBosonAlgebra
end CyclicAlgebraObj
end PaperLib.CategoryTheory
