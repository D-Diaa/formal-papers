/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SpectralSequence.ExactCouple
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Circle

/-!
# Mayer--Vietoris Cochain Exact Couple Bridge

Two-step bigraded cohomological exact couple attached to any short exact sequence of
`ℕ`-indexed cochain complexes of `R`-modules, its `E₁`-to-`E₂` collapse and `E₂`-page
kernel/cokernel identifications, functoriality, specialization to the simplicial Mayer--Vietoris
cochain short exact sequence, splitting characterizations, and non-degenerate witnesses over `ℤ`
under standard Lean axioms.
-/

public section

universe w v u u'

open CategoryTheory Limits
open scoped ZeroObject

namespace PaperLib.AlgebraicTopology.MayerVietorisCouple

section DegreeHomology

variable {R : Type u} [Ring R]

/-- Integer-graded homology of an `ℕ`-indexed cochain complex of `R`-modules, vanishing in negative
degrees. -/
@[expose] noncomputable def cochainDegreeHomology
    (K : CochainComplex (ModuleCat.{v} R) ℕ) : ℤ → ModuleCat.{v} R
  | .ofNat n => K.homology n | .negSucc _ => (0 : ModuleCat.{v} R)

/-- Definitional unfolding of `cochainDegreeHomology`. -/
theorem cochainDegreeHomology_def (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    cochainDegreeHomology K = fun n ↦ match n with
      | .ofNat m => K.homology m | .negSucc _ => (0 : ModuleCat.{v} R) := rfl

@[simp] theorem cochainDegreeHomology_ofNat (K : CochainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    cochainDegreeHomology K (n : ℤ) = K.homology n := rfl

@[simp] theorem cochainDegreeHomology_natCast_add_one (K : CochainComplex (ModuleCat.{v} R) ℕ)
    (n : ℕ) : cochainDegreeHomology K ((n : ℤ) + 1) = K.homology (n + 1) := by norm_cast

@[simp] theorem cochainDegreeHomology_negSucc (K : CochainComplex (ModuleCat.{v} R) ℕ) (n : ℕ) :
    cochainDegreeHomology K (Int.negSucc n) = (0 : ModuleCat.{v} R) := rfl

/-- For any negative integer `n < 0`, `cochainDegreeHomology K n` is a zero object. -/
theorem isZero_cochainDegreeHomology_of_neg (K : CochainComplex (ModuleCat.{v} R) ℕ)
    {n : ℤ} (hn : n < 0) : IsZero (cochainDegreeHomology K n) := by
  cases n with | ofNat m => change (m : ℤ) < 0 at hn; omega | negSucc _ => exact isZero_zero _

/-- Induced morphism on `cochainDegreeHomology` from a cochain map `f : K ⟶ L`. -/
@[expose] noncomputable def cochainDegreeHomologyMap
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L) :
    ∀ n : ℤ, cochainDegreeHomology K n ⟶ cochainDegreeHomology L n
  | .ofNat m => HomologicalComplex.homologyMap f m | .negSucc _ => 0

/-- Definitional unfolding of `cochainDegreeHomologyMap`. -/
theorem cochainDegreeHomologyMap_def {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L)
    (n : ℤ) : cochainDegreeHomologyMap f n = match n with
      | .ofNat m => HomologicalComplex.homologyMap f m | .negSucc _ => 0 := rfl

@[simp] theorem cochainDegreeHomologyMap_ofNat {K L : CochainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L) (n : ℕ) : cochainDegreeHomologyMap f (n : ℤ) =
    HomologicalComplex.homologyMap f n := rfl

@[simp] theorem cochainDegreeHomologyMap_negSucc {K L : CochainComplex (ModuleCat.{v} R) ℕ}
    (f : K ⟶ L) (n : ℕ) : cochainDegreeHomologyMap f (Int.negSucc n) = 0 := rfl

@[simp] theorem cochainDegreeHomologyMap_id (K : CochainComplex (ModuleCat.{v} R) ℕ) (n : ℤ) :
    cochainDegreeHomologyMap (𝟙 K) n = 𝟙 (cochainDegreeHomology K n) := by
  cases n with
  | ofNat _ => simp
  | negSucc _ => exact (isZero_zero _).eq_of_src _ _

@[reassoc, simp] theorem cochainDegreeHomologyMap_comp
    {K L M : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L) (g : L ⟶ M) (n : ℤ) :
    cochainDegreeHomologyMap (f ≫ g) n =
      cochainDegreeHomologyMap f n ≫ cochainDegreeHomologyMap g n := by
  cases n with
  | ofNat _ => simp [HomologicalComplex.homologyMap_comp]
  | negSucc _ => exact (isZero_zero _).eq_of_src _ _

@[reassoc] theorem cochainDegreeHomologyMap_eqToHom
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L) {m n : ℤ} (h : m = n) :
    cochainDegreeHomologyMap f m ≫ eqToHom (congrArg (cochainDegreeHomology L) h) =
      eqToHom (congrArg (cochainDegreeHomology K) h) ≫ cochainDegreeHomologyMap f n := by
  subst h; simp

end DegreeHomology

section TwoStepCouple

variable {R : Type u} [Ring R]

private lemma function_exact_of_isIso_of_isZero {A B C : ModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ C)
    [IsIso f] (hC : IsZero C) : Function.Exact f.hom g.hom :=
  fun b ↦ ⟨fun _ ↦ ⟨(inv f) b, by rw [← ModuleCat.comp_apply, IsIso.inv_hom_id]; rfl⟩,
    fun _ ↦ by rw [hC.eq_of_tgt g 0, ModuleCat.hom_zero, LinearMap.zero_apply]⟩

private lemma function_exact_of_isZero_left {A B C : ModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ C)
    (hA : IsZero A) [Mono g] : Function.Exact f.hom g.hom :=
  fun b ↦ ⟨fun hb ↦ ⟨0, by rw [((ModuleCat.mono_iff_injective g).mp inferInstance)
    (by rw [hb, map_zero] : g b = g 0), map_zero]⟩, fun ⟨_, ha⟩ ↦ by
    rw [← ha, hA.eq_of_src f 0, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]⟩

private lemma function_exact_of_epi_of_zero {A B C : ModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ C)
    [Epi f] (hg : g = 0) : Function.Exact f.hom g.hom :=
  fun b ↦ ⟨fun _ ↦ ((ModuleCat.epi_iff_surjective f).mp inferInstance) b,
    fun _ ↦ by rw [hg, ModuleCat.hom_zero, LinearMap.zero_apply]⟩

private lemma function_exact_of_isZero_middle {A B C : ModuleCat.{v} R} (f : A ⟶ B) (g : B ⟶ C)
    (hB : IsZero B) : Function.Exact f.hom g.hom :=
  fun b ↦ ⟨fun _ ↦ ⟨0, by rw [map_zero]; simpa using
    (congrArg (fun φ : B ⟶ B ↦ φ b) (hB.eq_of_tgt (𝟙 B) 0)).symm⟩,
    fun _ ↦ by rw [hB.eq_of_src g 0, ModuleCat.hom_zero, LinearMap.zero_apply]⟩

private lemma function_exact_conj {A₀ A B₀ B C₀ C : ModuleCat.{v} R} {eA : A₀ = A} {eB : B₀ = B}
    {eC : C₀ = C} {f₀ : A₀ ⟶ B₀} {g₀ : B₀ ⟶ C₀} {f : A ⟶ B} {g : B ⟶ C}
    (hf : f₀ ≫ eqToHom eB = eqToHom eA ≫ f) (hg : g₀ ≫ eqToHom eC = eqToHom eB ≫ g)
    (h : Function.Exact f.hom g.hom) : Function.Exact f₀.hom g₀.hom := by
  subst eA eB eC; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg
  rw [hf, hg]; exact h

private lemma mono_of_conj {A₁ A₂ B₁ B₂ : ModuleCat.{v} R} {e₁ : A₁ = A₂} {e₂ : B₁ = B₂}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (h : f ≫ eqToHom e₂ = eqToHom e₁ ≫ g) [Mono g] : Mono f := by
  subst e₁ e₂; simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]; infer_instance

variable (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ))

/-- Auxiliary graded object `A(p, q)` of the two-step exact couple of `S`. -/
@[expose] noncomputable def shortExactCoupleA : ℤ × ℤ → ModuleCat.{v} R
  | (.negSucc m, q) => cochainDegreeHomology S.X₂ (.negSucc m + q)
  | (.ofNat 0, q) => cochainDegreeHomology S.X₂ q
  | (.ofNat 1, q) => cochainDegreeHomology S.X₁ (q + 1)
  | (.ofNat (_ + 2), _) => (0 : ModuleCat.{v} R)

/-- Page graded object `E(p, q)` of the two-step exact couple of `S`. -/
@[expose] noncomputable def shortExactCoupleE : ℤ × ℤ → ModuleCat.{v} R
  | (.ofNat 0, q) => cochainDegreeHomology S.X₃ q
  | (.ofNat 1, q) => cochainDegreeHomology S.X₁ (q + 1)
  | (_, _) => (0 : ModuleCat.{v} R)

theorem shortExactCoupleA_def : shortExactCoupleA S = fun pq ↦ match pq with
    | (.negSucc m, q) => cochainDegreeHomology S.X₂ (.negSucc m + q)
    | (.ofNat 0, q) => cochainDegreeHomology S.X₂ q
    | (.ofNat 1, q) => cochainDegreeHomology S.X₁ (q + 1)
    | (.ofNat (_ + 2), _) => (0 : ModuleCat.{v} R) := rfl

theorem shortExactCoupleE_def : shortExactCoupleE S = fun pq ↦ match pq with
    | (.ofNat 0, q) => cochainDegreeHomology S.X₃ q
    | (.ofNat 1, q) => cochainDegreeHomology S.X₁ (q + 1)
    | (_, _) => (0 : ModuleCat.{v} R) := rfl

@[simp] theorem shortExactCoupleA_zero (q : ℤ) :
    shortExactCoupleA S (0, q) = cochainDegreeHomology S.X₂ q := rfl

@[simp] theorem shortExactCoupleA_one (q : ℤ) :
    shortExactCoupleA S (1, q) = cochainDegreeHomology S.X₁ (q + 1) := rfl

@[simp] theorem shortExactCoupleA_negSucc (m : ℕ) (q : ℤ) :
    shortExactCoupleA S (Int.negSucc m, q) = cochainDegreeHomology S.X₂ (Int.negSucc m + q) := rfl

@[simp] theorem shortExactCoupleA_add_two (m : ℕ) (q : ℤ) :
    shortExactCoupleA S ((m : ℤ) + 2, q) = (0 : ModuleCat.{v} R) := rfl

@[simp] theorem shortExactCoupleE_zero (q : ℤ) :
    shortExactCoupleE S (0, q) = cochainDegreeHomology S.X₃ q := rfl

@[simp] theorem shortExactCoupleE_one (q : ℤ) :
    shortExactCoupleE S (1, q) = cochainDegreeHomology S.X₁ (q + 1) := rfl

@[simp] theorem shortExactCoupleE_negSucc (m : ℕ) (q : ℤ) :
    shortExactCoupleE S (Int.negSucc m, q) = (0 : ModuleCat.{v} R) := rfl

@[simp] theorem shortExactCoupleE_add_two (m : ℕ) (q : ℤ) :
    shortExactCoupleE S ((m : ℤ) + 2, q) = (0 : ModuleCat.{v} R) := rfl

theorem isZero_shortExactCoupleA_of_two_le {p q : ℤ} (hp : 2 ≤ p) :
    IsZero (shortExactCoupleA S (p, q)) := by
  rcases p with (_ | _ | _) | _
  · change (0 : ℤ) ≥ 2 at hp; omega
  · change (1 : ℤ) ≥ 2 at hp; omega
  · exact isZero_zero _
  · omega

theorem isZero_shortExactCoupleE_of_ne {p q : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    IsZero (shortExactCoupleE S (p, q)) := by
  rcases p with (_ | _ | _) | _
  · exact False.elim (hp0 rfl)
  · exact False.elim (hp1 rfl)
  · exact isZero_zero _
  · exact isZero_zero _

/-- Map `i(p, q) : A(p, q) ⟶ A(p - 1, q + 1)` of the two-step cohomological exact couple. -/
@[expose] noncomputable def shortExactCoupleI :
    ∀ pq : ℤ × ℤ, shortExactCoupleA S pq ⟶ shortExactCoupleA S (pq + (-1, 1))
  | (.negSucc m, q) => eqToHom (congrArg (cochainDegreeHomology S.X₂) (by
      change Int.negSucc m + q = (Int.negSucc m + (-1 : ℤ)) + (q + 1); lia))
  | (.ofNat 0, q) => eqToHom (congrArg (cochainDegreeHomology S.X₂) (by
      change q = (-1 : ℤ) + (q + 1); lia))
  | (.ofNat 1, q) => cochainDegreeHomologyMap S.f (q + 1)
  | (.ofNat (_ + 2), _) => 0

theorem shortExactCoupleI_def (pq : ℤ × ℤ) : shortExactCoupleI S pq = match pq with
    | (.negSucc m, q) => eqToHom (congrArg (cochainDegreeHomology S.X₂) (by
        change Int.negSucc m + q = (Int.negSucc m + (-1 : ℤ)) + (q + 1); lia))
    | (.ofNat 0, q) => eqToHom (congrArg (cochainDegreeHomology S.X₂) (by
        change q = (-1 : ℤ) + (q + 1); lia))
    | (.ofNat 1, q) => cochainDegreeHomologyMap S.f (q + 1)
    | (.ofNat (_ + 2), _) => 0 := rfl

@[simp] theorem shortExactCoupleI_one (q : ℤ) :
    shortExactCoupleI S (1, q) = cochainDegreeHomologyMap S.f (q + 1) := rfl

@[simp] theorem shortExactCoupleI_add_two (m : ℕ) (q : ℤ) :
    shortExactCoupleI S ((m : ℤ) + 2, q) = 0 := rfl

/-- Map `j(p, q) : A(p, q) ⟶ E(p, q)` of the two-step cohomological exact couple. -/
@[expose] noncomputable def shortExactCoupleJ :
    ∀ pq : ℤ × ℤ, shortExactCoupleA S pq ⟶ shortExactCoupleE S (pq + (0, 0))
  | (.ofNat 0, q) => cochainDegreeHomologyMap S.g q ≫
      eqToHom (congrArg (cochainDegreeHomology S.X₃) (add_zero q).symm)
  | (.ofNat 1, q) => eqToHom (congrArg (cochainDegreeHomology S.X₁) (by simp only [add_zero]))
  | (.negSucc _, _) | (.ofNat (_ + 2), _) => 0

theorem shortExactCoupleJ_def (pq : ℤ × ℤ) : shortExactCoupleJ S pq = match pq with
    | (.ofNat 0, q) => cochainDegreeHomologyMap S.g q ≫
        eqToHom (congrArg (cochainDegreeHomology S.X₃) (add_zero q).symm)
    | (.ofNat 1, q) => eqToHom (congrArg (cochainDegreeHomology S.X₁) (by simp only [add_zero]))
    | (.negSucc _, _) | (.ofNat (_ + 2), _) => 0 := rfl

theorem shortExactCoupleJ_zero_nat_eq (n : ℕ) :
    shortExactCoupleJ S (0, (n : ℤ)) ≫ eqToHom (show shortExactCoupleE S
        ((0, (n : ℤ)) + (0, 0)) = S.X₃.homology n by simp) =
      HomologicalComplex.homologyMap S.g n := by
  change (cochainDegreeHomologyMap S.g (n : ℤ) ≫ eqToHom (congrArg (cochainDegreeHomology S.X₃)
    (add_zero (n : ℤ)).symm)) ≫ eqToHom (show cochainDegreeHomology S.X₃ ((n : ℤ) + 0) =
      S.X₃.homology n by simp) = _
  rw [Category.assoc, eqToHom_trans, cochainDegreeHomologyMap_ofNat]; exact Category.comp_id _

@[simp] theorem shortExactCoupleJ_one (q : ℤ) : shortExactCoupleJ S (1, q) =
    eqToHom (congrArg (cochainDegreeHomology S.X₁) (by simp only [add_zero])) := rfl

/-- Connecting map `k(p, q) : E(p, q) ⟶ A(p + 1, q)` of the two-step cohomological exact
couple. -/
@[expose] noncomputable def shortExactCoupleK (hS : S.ShortExact) :
    ∀ pq : ℤ × ℤ, shortExactCoupleE S pq ⟶ shortExactCoupleA S (pq + (1, 0))
  | (.ofNat 0, .ofNat n) => hS.δ n (n + 1) rfl
  | (.ofNat 0, .negSucc _) | (.ofNat 1, _) | (.negSucc _, _) | (.ofNat (_ + 2), _) => 0

theorem shortExactCoupleK_def (hS : S.ShortExact) (pq : ℤ × ℤ) :
    shortExactCoupleK S hS pq = match pq with
      | (.ofNat 0, .ofNat n) => hS.δ n (n + 1) rfl
      | (.ofNat 0, .negSucc _) | (.ofNat 1, _) | (.negSucc _, _) | (.ofNat (_ + 2), _) => 0 := rfl

@[simp] theorem shortExactCoupleK_zero_ofNat (hS : S.ShortExact) (n : ℕ) :
    shortExactCoupleK S hS (0, (n : ℤ)) = hS.δ n (n + 1) rfl := rfl

@[simp] theorem shortExactCoupleK_zero_negSucc (hS : S.ShortExact) (m : ℕ) :
    shortExactCoupleK S hS (0, Int.negSucc m) = 0 := rfl

@[simp] theorem shortExactCoupleK_one (hS : S.ShortExact) (q : ℤ) :
    shortExactCoupleK S hS (1, q) = 0 := rfl

private lemma shortExactCoupleK_eq_zero (hS : S.ShortExact) {p q : ℤ} (h : p ≠ 0 ∨ q < 0) :
    shortExactCoupleK S hS (p, q) = 0 := by
  rcases p with (_ | _ | _) | _
  · rcases h with hp | hq
    · exact False.elim (hp rfl)
    · rcases q with n | _
      · change (n : ℤ) < 0 at hq; omega
      · rfl
  · rfl
  · rfl
  · rfl

theorem shortExactCoupleK_zero_nat_eq (hS : S.ShortExact) (n : ℕ) :
    shortExactCoupleK S hS (0, (n : ℤ)) ≫ eqToHom (show shortExactCoupleA S
        ((0, (n : ℤ)) + (1, 0)) = S.X₁.homology (n + 1) by simp) = hS.δ n (n + 1) rfl :=
  Category.comp_id _

private lemma shortExactCoupleI_congr {p q : ℤ × ℤ} (h : p = q) :
    shortExactCoupleI S p ≫ eqToHom (congrArg (shortExactCoupleA S) (congrArg (· + (-1, 1)) h)) =
      eqToHom (congrArg (shortExactCoupleA S) h) ≫ shortExactCoupleI S q := by subst h; simp

private lemma shortExactCoupleJ_congr {p q : ℤ × ℤ} (h : p = q) :
    shortExactCoupleJ S p ≫ eqToHom (congrArg (shortExactCoupleE S) (congrArg (· + (0, 0)) h)) =
      eqToHom (congrArg (shortExactCoupleA S) h) ≫ shortExactCoupleJ S q := by subst h; simp

private lemma cochainDegreeHomologyMap_congr
    {K L : CochainComplex (ModuleCat.{v} R) ℕ} (f : K ⟶ L) {m : ℤ} {n : ℕ} (h : m = (n : ℤ)) :
    cochainDegreeHomologyMap f m ≫ eqToHom (by rw [h]; rfl) =
      eqToHom (by rw [h]; rfl) ≫ HomologicalComplex.homologyMap f n := by
  subst h; change HomologicalComplex.homologyMap f n ≫ eqToHom rfl = eqToHom rfl ≫ _; simp

private lemma shortExactCoupleI_of_eq {pq : ℤ × ℤ} {n : ℕ} (hpq : pq = (1, (n : ℤ))) :
    shortExactCoupleI S pq ≫ eqToHom (show shortExactCoupleA S (pq + (-1, 1)) =
        S.X₂.homology (n + 1) by rw [hpq]; simp) = eqToHom (show shortExactCoupleA S pq =
        S.X₁.homology (n + 1) by rw [hpq]; simp) ≫ HomologicalComplex.homologyMap S.f (n + 1) := by
  subst hpq; rw [shortExactCoupleI_one]; exact cochainDegreeHomologyMap_congr S.f (by norm_cast)

private lemma shortExactCoupleJ_of_eq {pq : ℤ × ℤ} {n : ℕ} (hpq : pq = (0, (n : ℤ))) :
    shortExactCoupleJ S pq ≫ eqToHom (show shortExactCoupleE S (pq + (0, 0)) = S.X₃.homology n by
        rw [hpq]; simp) = eqToHom (show shortExactCoupleA S pq = S.X₂.homology n by
        rw [hpq]; simp) ≫ HomologicalComplex.homologyMap S.g n := by
  subst hpq; exact (shortExactCoupleJ_zero_nat_eq S n).trans ((Category.id_comp _).symm.trans
    (congrArg (· ≫ HomologicalComplex.homologyMap S.g n) (eqToHom_refl _ _).symm))

private lemma shortExactCoupleK_of_eq (hS : S.ShortExact) {pq : ℤ × ℤ} {n : ℕ}
    (hpq : pq = (0, (n : ℤ))) : shortExactCoupleK S hS pq ≫ eqToHom (show shortExactCoupleA S
        (pq + (1, 0)) = S.X₁.homology (n + 1) by rw [hpq]; simp) = eqToHom (show
        shortExactCoupleE S pq = S.X₃.homology n by rw [hpq]; simp) ≫ hS.δ n (n + 1) rfl := by
  subst hpq; exact (shortExactCoupleK_zero_nat_eq S hS n).trans ((Category.id_comp _).symm.trans
    (congrArg (· ≫ hS.δ n (n + 1) rfl) (eqToHom_refl _ _).symm))

private lemma isIso_shortExactCoupleI_of_le_zero {p : ℤ} (hp : p ≤ 0) (q : ℤ) :
    IsIso (shortExactCoupleI S (p, q)) := by
  rcases p with (_ | n) | m
  · change IsIso (eqToHom (congrArg (cochainDegreeHomology S.X₂) (by
      change q = (-1 : ℤ) + (q + 1); lia))); infer_instance
  · change ((n + 1 : ℕ) : ℤ) ≤ 0 at hp; omega
  · change IsIso (eqToHom (congrArg (cochainDegreeHomology S.X₂) (by
      change Int.negSucc m + q = (Int.negSucc m + (-1 : ℤ)) + (q + 1); lia))); infer_instance

private lemma isIso_shortExactCoupleJ_one (q : ℤ) : IsIso (shortExactCoupleJ S (1, q)) := by
  change IsIso (eqToHom (congrArg (cochainDegreeHomology S.X₁) (by simp only [add_zero])))
  infer_instance

/-- Exactness of `(i, j)` at all bigraded degrees `(p, q) : ℤ × ℤ`. -/
theorem shortExactCouple_exact_ij (hS : S.ShortExact) (pq : ℤ × ℤ) :
    Function.Exact (shortExactCoupleI S pq).hom (shortExactCoupleJ S (pq + (-1, 1))).hom := by
  rcases pq with ⟨p, q⟩; by_cases hp0 : p ≤ 0
  · have := isIso_shortExactCoupleI_of_le_zero S hp0 q
    exact function_exact_of_isIso_of_isZero _ _
      (isZero_shortExactCoupleE_of_ne S (by simp; omega) (by simp; omega))
  · rcases eq_or_lt_of_le (by omega : 1 ≤ p) with rfl | hp2
    · cases hq : q + 1 with
      | ofNat k =>
        have hpq : (1, q) + (-1, 1) = (0, (k : ℤ)) := by ext <;> simp [hq]
        have hI : shortExactCoupleI S (1, q) ≫ eqToHom (show shortExactCoupleA S
            ((1, q) + (-1, 1)) = S.X₂.homology k by rw [hpq]; simp) = eqToHom (show
              shortExactCoupleA S (1, q) = S.X₁.homology k by
                change cochainDegreeHomology S.X₁ (q + 1) = _; rw [hq]; rfl) ≫
            HomologicalComplex.homologyMap S.f k := cochainDegreeHomologyMap_congr S.f hq
        exact function_exact_conj hI (shortExactCoupleJ_of_eq S hpq)
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ k))
      | negSucc k => exact function_exact_of_isZero_middle _ _ (by
          rw [show (1, q) + (-1, 1) = (0, Int.negSucc k) by ext <;> simp [hq]]
          exact isZero_zero _)
    · by_cases hp2eq : p = 2
      · subst hp2eq; have := isIso_shortExactCoupleJ_one S (q + 1)
        have : Mono (shortExactCoupleJ S ((2, q) + (-1, 1))) := mono_of_conj
          (shortExactCoupleJ_congr S (show (2, q) + (-1, 1) = (1, q + 1) from by ext <;> simp))
        exact function_exact_of_isZero_left _ _ (isZero_zero _)
      · exact function_exact_of_isZero_middle _ _
          (isZero_shortExactCoupleA_of_two_le S (by simp; omega))

/-- Exactness of `(j, k)` at all bigraded degrees `(p, q) : ℤ × ℤ`. -/
theorem shortExactCouple_exact_jk (hS : S.ShortExact) (pq : ℤ × ℤ) :
    Function.Exact (shortExactCoupleJ S pq).hom (shortExactCoupleK S hS (pq + (0, 0))).hom := by
  rcases pq with ⟨p, q⟩; by_cases hp0 : p = 0
  · subst hp0; rcases q with n | k
    · exact function_exact_conj (shortExactCoupleJ_of_eq S rfl)
        (shortExactCoupleK_of_eq S hS (by ext <;> simp))
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
          (hS.homology_exact₃ n (n + 1) rfl))
    · exact function_exact_of_isZero_middle _ _ (by
        rw [show ((0 : ℤ), Int.negSucc k) + (0, 0) = (0, Int.negSucc k) by ext <;> simp]
        exact isZero_zero _)
  · by_cases hp1 : p = 1
    · subst hp1; have := isIso_shortExactCoupleJ_one S q; exact function_exact_of_epi_of_zero _ _
        ((isZero_shortExactCoupleA_of_two_le S (by simp)).eq_of_tgt _ 0)
    · exact function_exact_of_isZero_middle _ _ (isZero_shortExactCoupleE_of_ne S
        (by change p + 0 ≠ 0; omega) (by change p + 0 ≠ 1; omega))

/-- Exactness of `(k, i)` at all bigraded degrees `(p, q) : ℤ × ℤ`. -/
theorem shortExactCouple_exact_ki (hS : S.ShortExact) (pq : ℤ × ℤ) :
    Function.Exact (shortExactCoupleK S hS pq).hom (shortExactCoupleI S (pq + (1, 0))).hom := by
  rcases pq with ⟨p, q⟩; by_cases hp0 : p = 0
  · subst hp0; rcases q with n | _ | k'
    · exact function_exact_conj (shortExactCoupleK_of_eq S hS rfl)
        (shortExactCoupleI_of_eq S (by ext <;> simp))
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
          (hS.homology_exact₁ n (n + 1) rfl))
    · have : Mono (HomologicalComplex.homologyMap S.f 0) := have := hS.mono_f
        HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f 0
          fun i hi ↦ by rw [ComplexShape.up_Rel] at hi; omega
      have : Mono (shortExactCoupleI S (1, -1)) := by
        rw [shortExactCoupleI_one]; exact mono_of_conj (cochainDegreeHomologyMap_congr S.f rfl)
      have : Mono (shortExactCoupleI S ((0, Int.negSucc 0) + (1, 0))) := mono_of_conj
        (shortExactCoupleI_congr S (show ((0 : ℤ), Int.negSucc 0) + (1, 0) = (1, -1) from by
          ext <;> simp))
      exact function_exact_of_isZero_left _ _ (isZero_zero _)
    · exact function_exact_of_isZero_middle _ _ (by
        rw [show ((0 : ℤ), Int.negSucc (k' + 1)) + (1, 0) = (1, Int.negSucc (k' + 1)) by
          ext <;> simp, shortExactCoupleA_one]
        exact isZero_cochainDegreeHomology_of_neg S.X₁ (by omega))
  · by_cases hple : p ≤ -1
    · have : IsIso (shortExactCoupleI S (p + 1, q)) :=
        isIso_shortExactCoupleI_of_le_zero S (p := p + 1) (by omega) q
      have : Mono (shortExactCoupleI S ((p, q) + (1, 0))) := mono_of_conj
        (shortExactCoupleI_congr S (show (p, q) + (1, 0) = (p + 1, q) from by ext <;> simp))
      exact function_exact_of_isZero_left _ _
        (isZero_shortExactCoupleE_of_ne S (by omega) (by omega))
    · exact function_exact_of_isZero_middle _ _
        (isZero_shortExactCoupleA_of_two_le S (by change 2 ≤ p + 1; omega))

/-- **Two-step cohomological exact couple** attached to a short exact sequence `S` of `ℕ`-indexed
cochain complexes of `R`-modules. -/
@[expose] noncomputable def shortExactCohomologicalExactCouple (hS : S.ShortExact) :
    CategoryTheory.ExactCouple.CohomologicalExactCouple.{v} R where
  A := shortExactCoupleA S; E := shortExactCoupleE S; i := shortExactCoupleI S
  j := shortExactCoupleJ S; k := shortExactCoupleK S hS
  exact_ij := shortExactCouple_exact_ij S hS; exact_jk := shortExactCouple_exact_jk S hS
  exact_ki := shortExactCouple_exact_ki S hS

theorem shortExactCohomologicalExactCouple_def (hS : S.ShortExact) :
    shortExactCohomologicalExactCouple S hS =
      { A := shortExactCoupleA S, E := shortExactCoupleE S, i := shortExactCoupleI S,
        j := shortExactCoupleJ S, k := shortExactCoupleK S hS,
        exact_ij := shortExactCouple_exact_ij S hS, exact_jk := shortExactCouple_exact_jk S hS,
        exact_ki := shortExactCouple_exact_ki S hS } := rfl

@[simp] theorem shortExactCohomologicalExactCouple_A (hS : S.ShortExact) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCouple S hS).A pq = shortExactCoupleA S pq := rfl

@[simp] theorem shortExactCohomologicalExactCouple_E (hS : S.ShortExact) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCouple S hS).E pq = shortExactCoupleE S pq := rfl

@[simp] theorem shortExactCohomologicalExactCouple_i (hS : S.ShortExact) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCouple S hS).i pq = shortExactCoupleI S pq := rfl

@[simp] theorem shortExactCohomologicalExactCouple_j (hS : S.ShortExact) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCouple S hS).j pq = shortExactCoupleJ S pq := rfl

@[simp] theorem shortExactCohomologicalExactCouple_k (hS : S.ShortExact) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCouple S hS).k pq = shortExactCoupleK S hS pq := rfl

/-- Canonical isomorphism `E(0, n) ≅ Hⁿ(S.X₃)` for `n : ℕ`. -/
noncomputable def shortExactCoupleEZeroNatIso (hS : S.ShortExact) (n : ℕ) :
    (shortExactCohomologicalExactCouple S hS).E (0, (n : ℤ)) ≅ S.X₃.homology n := Iso.refl _

/-- Canonical isomorphism `E(1, n) ≅ Hⁿ⁺¹(S.X₁)` for `n : ℕ`. -/
noncomputable def shortExactCoupleEOneNatIso (hS : S.ShortExact) (n : ℕ) :
    (shortExactCohomologicalExactCouple S hS).E (1, (n : ℤ)) ≅ S.X₁.homology (n + 1) :=
  eqToIso (by simp)

private lemma shortExactCoupleJ_one_nat_eq {pq : ℤ × ℤ} {n : ℕ} (hpq : pq = (1, (n : ℤ))) :
    shortExactCoupleJ S pq ≫ eqToHom (show shortExactCoupleE S (pq + (0, 0)) =
        S.X₁.homology (n + 1) by rw [hpq]; simp) =
      eqToHom (show shortExactCoupleA S pq = S.X₁.homology (n + 1) by rw [hpq]; simp) := by
  subst hpq; rw [shortExactCoupleJ_one]; exact eqToHom_trans _ _

/-- On `(0, n)` for `n : ℕ`, the couple differential `d` agrees with `hS.δ n (n + 1) rfl`. -/
theorem shortExactCohomologicalExactCouple_d_zero_nat (hS : S.ShortExact) (n : ℕ) :
    (shortExactCohomologicalExactCouple S hS).d (0, (n : ℤ)) ≫ eqToHom (show
        (shortExactCohomologicalExactCouple S hS).E ((0, (n : ℤ)) + ((1, 0) + (0, 0))) =
          S.X₁.homology (n + 1) by simp) = hS.δ n (n + 1) rfl := by
  have h01 : ((0 : ℤ), (n : ℤ)) + (1, 0) = (1, (n : ℤ)) := by ext <;> simp
  rw [ExactCouple.d_def, Category.assoc, Category.assoc, eqToHom_trans]
  change shortExactCoupleK S hS (0, (n : ℤ)) ≫ shortExactCoupleJ S ((0, (n : ℤ)) + (1, 0)) ≫
      eqToHom (show shortExactCoupleE S (((0 : ℤ), (n : ℤ)) + (1, 0) + (0, 0)) =
        S.X₁.homology (n + 1) by simp) = hS.δ n (n + 1) rfl
  have hJ := shortExactCoupleJ_one_nat_eq S h01
  change shortExactCoupleJ S (((0 : ℤ), (n : ℤ)) + (1, 0)) ≫ eqToHom (show shortExactCoupleE S
      (((0 : ℤ), (n : ℤ)) + (1, 0) + (0, 0)) = S.X₁.homology (n + 1) by simp) =
    eqToHom (show shortExactCoupleA S (((0 : ℤ), (n : ℤ)) + (1, 0)) = S.X₁.homology (n + 1) by
      rw [h01]; simp) at hJ
  rw [hJ, shortExactCoupleK_zero_nat_eq S hS n]

@[simp] theorem shortExactCohomologicalExactCouple_d_eq_zero_of_ne (hS : S.ShortExact)
    {p q : ℤ} (hp : p ≠ 0) : (shortExactCohomologicalExactCouple S hS).d (p, q) = 0 := by
  rw [ExactCouple.d_def]; dsimp only [shortExactCohomologicalExactCouple]
  rw [shortExactCoupleK_eq_zero S hS (Or.inl hp), zero_comp]; rfl

@[simp] theorem shortExactCohomologicalExactCouple_d_eq_zero_of_neg (hS : S.ShortExact)
    {p q : ℤ} (hq : q < 0) : (shortExactCohomologicalExactCouple S hS).d (p, q) = 0 := by
  rw [ExactCouple.d_def]; dsimp only [shortExactCohomologicalExactCouple]
  rw [shortExactCoupleK_eq_zero S hS (Or.inr hq), zero_comp]; rfl

end TwoStepCouple

section TwoStepCoupleHom

variable {R : Type u} [Ring R] {S₁ S₂ : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)}

/-- Component `fA` of the morphism of two-step exact couples induced by `φ : S₁ ⟶ S₂`. -/
@[expose] noncomputable def shortExactCoupleMapA (φ : S₁ ⟶ S₂) :
    ∀ pq : ℤ × ℤ, shortExactCoupleA S₁ pq ⟶ shortExactCoupleA S₂ pq
  | (Int.negSucc m, q) => cochainDegreeHomologyMap φ.τ₂ (Int.negSucc m + q)
  | (Int.ofNat 0, q) => cochainDegreeHomologyMap φ.τ₂ q
  | (Int.ofNat 1, q) => cochainDegreeHomologyMap φ.τ₁ (q + 1)
  | (Int.ofNat (_ + 2), _) => 0

/-- Component `fE` of the morphism of two-step exact couples induced by `φ : S₁ ⟶ S₂`. -/
@[expose] noncomputable def shortExactCoupleMapE (φ : S₁ ⟶ S₂) :
    ∀ pq : ℤ × ℤ, shortExactCoupleE S₁ pq ⟶ shortExactCoupleE S₂ pq
  | (Int.ofNat 0, q) => cochainDegreeHomologyMap φ.τ₃ q
  | (Int.ofNat 1, q) => cochainDegreeHomologyMap φ.τ₁ (q + 1)
  | (_, _) => 0

theorem shortExactCoupleMapA_def (φ : S₁ ⟶ S₂) (pq : ℤ × ℤ) :
    shortExactCoupleMapA φ pq = match pq with
      | (Int.negSucc m, q) => cochainDegreeHomologyMap φ.τ₂ (Int.negSucc m + q)
      | (Int.ofNat 0, q) => cochainDegreeHomologyMap φ.τ₂ q
      | (Int.ofNat 1, q) => cochainDegreeHomologyMap φ.τ₁ (q + 1)
      | (Int.ofNat (_ + 2), _) => 0 := rfl

theorem shortExactCoupleMapE_def (φ : S₁ ⟶ S₂) (pq : ℤ × ℤ) :
    shortExactCoupleMapE φ pq = match pq with
      | (Int.ofNat 0, q) => cochainDegreeHomologyMap φ.τ₃ q
      | (Int.ofNat 1, q) => cochainDegreeHomologyMap φ.τ₁ (q + 1)
      | (_, _) => 0 := rfl

@[simp] theorem shortExactCoupleMapA_zero (φ : S₁ ⟶ S₂) (q : ℤ) :
    shortExactCoupleMapA φ (0, q) = cochainDegreeHomologyMap φ.τ₂ q := rfl

@[simp] theorem shortExactCoupleMapA_one (φ : S₁ ⟶ S₂) (q : ℤ) :
    shortExactCoupleMapA φ (1, q) = cochainDegreeHomologyMap φ.τ₁ (q + 1) := rfl

@[simp] theorem shortExactCoupleMapE_zero (φ : S₁ ⟶ S₂) (q : ℤ) :
    shortExactCoupleMapE φ (0, q) = cochainDegreeHomologyMap φ.τ₃ q := rfl

@[simp] theorem shortExactCoupleMapE_one (φ : S₁ ⟶ S₂) (q : ℤ) :
    shortExactCoupleMapE φ (1, q) = cochainDegreeHomologyMap φ.τ₁ (q + 1) := rfl

theorem shortExactCoupleMapA_comm_i (φ : S₁ ⟶ S₂) (pq : ℤ × ℤ) :
    shortExactCoupleI S₁ pq ≫ shortExactCoupleMapA φ (pq + (-1, 1)) =
      shortExactCoupleMapA φ pq ≫ shortExactCoupleI S₂ pq := by
  rcases pq with ⟨p, q⟩; rcases p with (_ | _ | _) | m
  · exact (cochainDegreeHomologyMap_eqToHom φ.τ₂ (by change q = (-1 : ℤ) + (q + 1); lia)).symm
  · change cochainDegreeHomologyMap S₁.f (q + 1) ≫ cochainDegreeHomologyMap φ.τ₂ (q + 1) =
      cochainDegreeHomologyMap φ.τ₁ (q + 1) ≫ cochainDegreeHomologyMap S₂.f (q + 1)
    rw [← cochainDegreeHomologyMap_comp, ← cochainDegreeHomologyMap_comp, φ.comm₁₂]
  · exact (isZero_zero _).eq_of_src _ _
  · exact (cochainDegreeHomologyMap_eqToHom φ.τ₂ (by
      change Int.negSucc m + q = (Int.negSucc m + (-1 : ℤ)) + (q + 1); lia)).symm

theorem shortExactCoupleMap_comm_j (φ : S₁ ⟶ S₂) (pq : ℤ × ℤ) :
    shortExactCoupleJ S₁ pq ≫ shortExactCoupleMapE φ (pq + (0, 0)) =
      shortExactCoupleMapA φ pq ≫ shortExactCoupleJ S₂ pq := by
  rcases pq with ⟨p, q⟩; rcases p with (_ | _ | _) | _
  · dsimp only [shortExactCoupleJ]
    change (cochainDegreeHomologyMap S₁.g q ≫ eqToHom _) ≫ cochainDegreeHomologyMap φ.τ₃
      (q + 0) = cochainDegreeHomologyMap φ.τ₂ q ≫ cochainDegreeHomologyMap S₂.g q ≫ eqToHom _
    rw [Category.assoc, (cochainDegreeHomologyMap_eqToHom φ.τ₃ (add_zero q).symm).symm,
      ← Category.assoc, ← Category.assoc, ← cochainDegreeHomologyMap_comp,
      ← cochainDegreeHomologyMap_comp, φ.comm₂₃]
  · dsimp only [shortExactCoupleJ]
    exact (cochainDegreeHomologyMap_eqToHom φ.τ₁ (by simp only [add_zero])).symm
  · exact (isZero_zero _).eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_tgt _ _

theorem shortExactCoupleMap_comm_k (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    (pq : ℤ × ℤ) : shortExactCoupleK S₁ hS₁ pq ≫ shortExactCoupleMapA φ (pq + (1, 0)) =
      shortExactCoupleMapE φ pq ≫ shortExactCoupleK S₂ hS₂ pq := by
  rcases pq with ⟨p, q⟩; rcases p with (_ | _ | _) | _
  · rcases q with n | _
    · exact HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ n (n + 1) rfl
    · exact (isZero_zero _).eq_of_src _ _
  · exact (isZero_zero _).eq_of_tgt _ _
  · exact (isZero_zero _).eq_of_src _ _
  · exact (isZero_zero _).eq_of_src _ _

/-- Morphism of two-step cohomological exact couples induced by `φ : S₁ ⟶ S₂`. -/
@[expose] noncomputable def shortExactCohomologicalExactCoupleHom
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) :
    shortExactCohomologicalExactCouple S₁ hS₁ ⟶ shortExactCohomologicalExactCouple S₂ hS₂ where
  fA := shortExactCoupleMapA φ; fE := shortExactCoupleMapE φ
  comm_i := shortExactCoupleMapA_comm_i φ; comm_j := shortExactCoupleMap_comm_j φ
  comm_k := shortExactCoupleMap_comm_k hS₁ hS₂ φ

theorem shortExactCohomologicalExactCoupleHom_def
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) :
    shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ =
      { fA := shortExactCoupleMapA φ, fE := shortExactCoupleMapE φ,
        comm_i := shortExactCoupleMapA_comm_i φ, comm_j := shortExactCoupleMap_comm_j φ,
        comm_k := shortExactCoupleMap_comm_k hS₁ hS₂ φ } := rfl

@[simp] theorem shortExactCohomologicalExactCoupleHom_fA
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ).fA pq = shortExactCoupleMapA φ pq := rfl

@[simp] theorem shortExactCohomologicalExactCoupleHom_fE
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ).fE pq = shortExactCoupleMapE φ pq := rfl

@[simp] theorem shortExactCohomologicalExactCoupleHom_id
    (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)) (hS : S.ShortExact) :
    shortExactCohomologicalExactCoupleHom hS hS (𝟙 S) =
      𝟙 (shortExactCohomologicalExactCouple S hS) := by
  refine ExactCouple.hom_ext (fun ⟨p, q⟩ ↦ ?_) (fun ⟨p, q⟩ ↦ ?_) <;>
    rcases p with (_ | _ | _) | m <;>
    first | exact cochainDegreeHomologyMap_id _ _ | exact (isZero_zero _).eq_of_src _ _

@[reassoc, simp] theorem shortExactCohomologicalExactCoupleHom_comp
    {S₃ : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (hS₃ : S₃.ShortExact)
    (φ : S₁ ⟶ S₂) (ψ : S₂ ⟶ S₃) :
    shortExactCohomologicalExactCoupleHom hS₁ hS₃ (φ ≫ ψ) =
      shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ ≫
        shortExactCohomologicalExactCoupleHom hS₂ hS₃ ψ := by
  refine ExactCouple.hom_ext (fun ⟨p, q⟩ ↦ ?_) (fun ⟨p, q⟩ ↦ ?_) <;>
    rcases p with (_ | _ | _) | m <;>
    first | exact cochainDegreeHomologyMap_comp _ _ _ | exact (isZero_zero _).eq_of_src _ _

/-- Compatibility of `shortExactCohomologicalExactCoupleHom.fE_comp_d` at `(0, n)`. -/
theorem shortExactCohomologicalExactCoupleHom_fE_comp_d_zero_nat
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂) (n : ℕ) :
    (shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ).fE (0, (n : ℤ)) ≫
        (shortExactCohomologicalExactCouple S₂ hS₂).d (0, (n : ℤ)) =
      (shortExactCohomologicalExactCouple S₁ hS₁).d (0, (n : ℤ)) ≫
        (shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ).fE
          ((0, (n : ℤ)) + ((1, 0) + (0, 0))) :=
  (shortExactCohomologicalExactCoupleHom hS₁ hS₂ φ).fE_comp_d (0, (n : ℤ))

end TwoStepCoupleHom

section CollapseAndE2

variable {R : Type u} [Ring R] (S : ShortComplex (CochainComplex (ModuleCat.{v} R) ℕ))

/-- Every page `r ≥ 1` vanishes outside columns `p = 0` and `p = 1`. -/
theorem shortExactCohomologicalExactCouple_isZero_page_X (hS : S.ShortExact)
    (r : ℤ) (hr : 1 ≤ r) {p q : ℤ} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    IsZero ((((shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence).page
      r hr).X (p, q)) :=
  SpectralSequence.isZero_page_X_of_le
    (E := (shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence)
    (r := 1) le_rfl (isZero_shortExactCoupleE_of_ne S hp0 hp1) r hr

private lemma derived_k_eq_zero_of_step {C : ExactCouple.CohomologicalExactCouple.{v} R}
    (hk : ∀ p q, p ≠ 0 → C.k (p, q) = 0) (hi : ∀ pq : ℤ × ℤ, 2 ≤ pq.1 → C.i pq = 0)
    (pq : ℤ × ℤ) : C.derived.k pq = 0 := by
  by_cases hp0 : pq.1 = 0
  · have hz : IsZero (C.derived.A (pq + ((1, 0) - (-1, 1)))) := by
      rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; ext x; obtain ⟨_, ha⟩ := x.2
      have hi0 := hi (pq + ((1, 0) - (-1, 1))) (by change 2 ≤ pq.1 + (1 - -1); omega)
      exact Subtype.ext
        (by change x.1 = 0; rw [← ha, hi0, ModuleCat.hom_zero, LinearMap.zero_apply])
    exact hz.eq_of_tgt _ 0
  · rw [ExactCouple.derived_k, ← cancel_epi (C.page.homologyπ pq), ← cancel_mono (C.rangeIncl _),
      Category.assoc, ExactCouple.homologyπ_comp_derivedK_assoc,
      ExactCouple.cyclesToDerivedA_comp_rangeIncl, hk pq.1 pq.2 hp0]; simp

/-- The connecting map `C.derived.k` of the first derived couple vanishes everywhere. -/
theorem shortExactCohomologicalExactCouple_derived_k_eq_zero (hS : S.ShortExact) (pq : ℤ × ℤ) :
    (shortExactCohomologicalExactCouple S hS).derived.k pq = 0 :=
  derived_k_eq_zero_of_step (fun _ _ hp ↦ shortExactCoupleK_eq_zero S hS (Or.inl hp))
    (fun _ hpq ↦ (isZero_shortExactCoupleA_of_two_le S hpq).eq_of_src _ 0) pq

/-- The connecting map `(C.iteratedDerived 1).k` vanishes everywhere. -/
theorem shortExactCohomologicalExactCouple_iteratedDerived_one_k_eq_zero
    (hS : S.ShortExact) (pq : ℤ × ℤ) :
    ((shortExactCohomologicalExactCouple S hS).iteratedDerived 1).k pq = 0 := by
  let C := shortExactCohomologicalExactCouple S hS
  change (C.iteratedDerived 0).derived.k pq ≫ eqToHom _ = 0
  rw [derived_k_eq_zero_of_step (fun p q hp ↦ by
      change shortExactCoupleK S hS (p, q) ≫ eqToHom _ = 0
      rw [shortExactCoupleK_eq_zero S hS (Or.inl hp), zero_comp])
    (fun ⟨p, q⟩ hpq ↦ (isZero_shortExactCoupleA_of_two_le S hpq).eq_of_src _ 0) pq, zero_comp]

/-- **Collapse from `E₂`** for the cohomological spectral sequence of `S`. -/
theorem shortExactCohomologicalExactCouple_isCollapsedFrom_two (hS : S.ShortExact) :
    (shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence.IsCollapsedFrom 2
      (by lia) := by
  intro r hr pq pq'
  let E := (shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq pq'
  · dsimp [ComplexShape.up'] at hrel; have h1 : pq.1 + r = pq'.1 := congrArg (·.1) hrel
    rcases (by omega : (pq.1 ≠ 0 ∧ pq.1 ≠ 1) ∨ (pq'.1 ≠ 0 ∧ pq'.1 ≠ 1)) with ⟨h0, h1'⟩ | ⟨h0, h1'⟩
    · exact E.page_d_eq_zero_of_le le_rfl
        (Or.inl (shortExactCohomologicalExactCouple_isZero_page_X S hS 1 le_rfl h0 h1')) r (by lia)
    · exact E.page_d_eq_zero_of_le le_rfl
        (Or.inr (shortExactCohomologicalExactCouple_isZero_page_X S hS 1 le_rfl h0 h1')) r (by lia)
  · exact (E.page r (by lia)).shape pq pq' hrel

private lemma eq_zero_of_comp_eqToHom_eq_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    {X Y Z : C} {f : X ⟶ Y} {h : Y = Z} (hf : f ≫ eqToHom h = 0) : f = 0 := by
  subst h; simpa using hf

private lemma castDegK_d {κ : Type*} [AddCommGroup κ] {degI degJ degK degK' : κ}
    (C : ExactCouple.{v} R κ degI degJ degK) (h : degK = degK') (p : κ) :
    (C.castDegK h).d p = C.d p ≫ eqToHom (congrArg (fun t ↦ C.E (p + (t + degJ))) h) := by
  subst h; rw [eqToHom_refl, Category.comp_id]; rfl

/-- If `hS.δ n (n + 1) rfl ≠ 0`, then the spectral sequence does not collapse from `E₁`. -/
theorem shortExactCohomologicalExactCouple_not_isCollapsedFrom_one_of_δ_ne_zero
    (hS : S.ShortExact) {n : ℕ} (hδ : hS.δ n (n + 1) rfl ≠ 0) :
    ¬ (shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence.IsCollapsedFrom 1
      le_rfl := by
  intro hcol; let C := shortExactCohomologicalExactCouple S hS
  have hdpage : (C.pageCouple 1 le_rfl).page.d (0, (n : ℤ)) (1, (n : ℤ)) = 0 :=
    (SpectralSequence.isCollapsedFrom_iff.mp hcol) 1 le_rfl (0, (n : ℤ)) (1, (n : ℤ))
  rw [ExactCouple.page_d_eq_of_add_eq _ (by ext <;> simp)] at hdpage
  have hd1 := eq_zero_of_comp_eqToHom_eq_zero hdpage
  change ((C.iteratedDerived 0).castDegK _).d (0, (n : ℤ)) = 0 at hd1; rw [castDegK_d] at hd1
  have hd0 := eq_zero_of_comp_eqToHom_eq_zero hd1
  change (C.castDegK _).d (0, (n : ℤ)) = 0 at hd0; rw [castDegK_d] at hd0
  exact hδ ((shortExactCohomologicalExactCouple_d_zero_nat S hS n).symm.trans
    (by rw [eq_zero_of_comp_eqToHom_eq_zero hd0, zero_comp]; rfl))

/-- **Page stabilization**: `E_r^{p, q} ≅ E_2^{p, q}` for all `r ≥ 2`. -/
noncomputable def shortExactCohomologicalExactCouplePageStabilizeIso (hS : S.ShortExact)
    (pq : ℤ × ℤ) (r : ℤ) (hr : 2 ≤ r) :
    (((shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence).page r
      (by lia)).X pq ≅ (((shortExactCohomologicalExactCouple S
        hS).toCohomologicalSpectralSequence).page 2 (by lia)).X pq :=
  (shortExactCohomologicalExactCouple_isCollapsedFrom_two S hS).pageXIso pq r hr

private noncomputable def kernelIsoOfCompIso {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B B' : C} {f : A ⟶ B} {f' : A ⟶ B'} [HasKernel f'] (e : B ≅ B')
    (h : f ≫ e.hom = f') (c : KernelFork f) (hc : IsLimit c) : c.pt ≅ Limits.kernel f' :=
  let iv := hc.lift (KernelFork.ofι (Limits.kernel.ι f') (by
    rw [← cancel_mono e.hom, Category.assoc, h, Limits.kernel.condition, zero_comp]))
  have hfac : iv ≫ c.ι = Limits.kernel.ι f' := hc.fac _ WalkingParallelPair.zero
  { hom := Limits.kernel.lift f' c.ι (by rw [← h, KernelFork.condition_assoc, zero_comp])
    inv := iv
    hom_inv_id := Fork.IsLimit.hom_ext hc
      (by rw [Category.assoc, hfac, Limits.kernel.lift_ι, Category.id_comp])
    inv_hom_id := by rw [← cancel_mono (Limits.kernel.ι f'), Category.assoc, Limits.kernel.lift_ι,
      hfac, Category.id_comp] }

private noncomputable def cokernelIsoOfCongr {C : Type*} [Category C] [HasZeroMorphisms C]
    {A A' B B' : C} {f : A ⟶ B} {f' : A' ⟶ B'} [HasCokernel f'] (eA : A ≅ A') (eB : B ≅ B')
    (h : f ≫ eB.hom = eA.hom ≫ f') (c : CokernelCofork f) (hc : IsColimit c) :
    c.pt ≅ Limits.cokernel f' :=
  let hm := hc.desc (CokernelCofork.ofπ (eB.hom ≫ Limits.cokernel.π f') (by
    rw [← Category.assoc, h, Category.assoc, Limits.cokernel.condition, comp_zero]))
  have hfac : c.π ≫ hm = eB.hom ≫ Limits.cokernel.π f' := hc.fac _ WalkingParallelPair.one
  { hom := hm
    inv := Limits.cokernel.desc f' (eB.inv ≫ c.π) (by
      calc f' ≫ eB.inv ≫ c.π = eA.inv ≫ (eA.hom ≫ f') ≫ eB.inv ≫ c.π := by simp
        _ = eA.inv ≫ (f ≫ eB.hom) ≫ eB.inv ≫ c.π := by rw [← h]
        _ = 0 := by simp [CokernelCofork.condition])
    hom_inv_id := Cofork.IsColimit.hom_ext hc (by
      rw [← Category.assoc, hfac, Category.assoc, Limits.cokernel.π_desc, Iso.hom_inv_id_assoc,
        Category.comp_id])
    inv_hom_id := by rw [← cancel_epi (Limits.cokernel.π f'), Limits.cokernel.π_desc_assoc,
      Category.assoc, hfac, Iso.inv_hom_id_assoc, Category.comp_id] }

private lemma page_d_zero_nat_eq (hS : S.ShortExact) {p₁ p₂ : ℤ × ℤ} {n : ℕ}
    (hp₁ : p₁ = (0, (n : ℤ))) (hp₂ : p₂ = (1, (n : ℤ))) :
    (shortExactCohomologicalExactCouple S hS).page.d p₁ p₂ ≫ eqToHom (show
        (shortExactCohomologicalExactCouple S hS).E p₂ = S.X₁.homology (n + 1) by
          rw [hp₂]; simp) = eqToHom (show (shortExactCohomologicalExactCouple S hS).E p₁ =
          S.X₃.homology n by rw [hp₁]; rfl) ≫ hS.δ n (n + 1) rfl := by
  subst hp₁ hp₂; rw [(shortExactCohomologicalExactCouple S hS).page_d_eq_of_add_eq
    (by ext <;> simp), Category.assoc, eqToHom_trans]
  exact (shortExactCohomologicalExactCouple_d_zero_nat S hS n).trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ hS.δ n (n + 1) rfl) (eqToHom_refl _ _).symm))

/-- Identification of `E₂^{0, n}` as the kernel of `hS.δ n (n + 1) rfl`. -/
noncomputable def shortExactCohomologicalExactCouplePageTwoZeroNatIso (hS : S.ShortExact)
    (n : ℕ) : (((shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence).page 2
      (by lia)).X (0, (n : ℤ)) ≅ Limits.kernel (hS.δ n (n + 1) rfl) := by
  let C := shortExactCohomologicalExactCouple S hS
  let prev₀ : ℤ × ℤ := (0, (n : ℤ)) - ((1, 0) + (0, 0))
  let next₀ : ℤ × ℤ := (0, (n : ℤ)) + ((1, 0) + (0, 0))
  have hz₀ : IsZero (C.E prev₀) := by
    rw [show prev₀ = (Int.negSucc 0, (n : ℤ)) by ext <;> simp [prev₀]]; exact isZero_zero _
  have hd : C.page.d (0, (n : ℤ)) next₀ ≫ eqToHom (show C.E next₀ = S.X₁.homology (n + 1) by
      simp [C, next₀]) = hS.δ n (n + 1) rfl := by
    rw [C.page_d_self]; exact shortExactCohomologicalExactCouple_d_zero_nat S hS n
  exact C.toCohomologicalSpectralSequencePageXIso 2 (by lia) (0, (n : ℤ)) ≪≫
    C.castDegKHomologyIso (by simp) (0, (n : ℤ)) ≪≫ (C.page.isoHomologyπ prev₀ (0, (n : ℤ))
      ((ComplexShape.up' ((1, 0) + (0, 0) : ℤ × ℤ)).prev_eq' (sub_add_cancel _ _))
      (hz₀.eq_of_src _ _)).symm ≪≫ kernelIsoOfCompIso (eqToIso (show C.E next₀ =
      S.X₁.homology (n + 1) by simp [C, next₀])) hd (KernelFork.ofι (C.page.iCycles (0, (n : ℤ)))
      (C.page.iCycles_d _ _)) (C.page.cyclesIsKernel (0, (n : ℤ)) next₀
      ((ComplexShape.up' ((1, 0) + (0, 0) : ℤ × ℤ)).next_eq' rfl))

/-- Identification of `E₂^{1, n}` as the cokernel of `hS.δ n (n + 1) rfl`. -/
noncomputable def shortExactCohomologicalExactCouplePageTwoOneNatIso (hS : S.ShortExact)
    (n : ℕ) : (((shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence).page 2
      (by lia)).X (1, (n : ℤ)) ≅ Limits.cokernel (hS.δ n (n + 1) rfl) := by
  let C := shortExactCohomologicalExactCouple S hS
  let prev₁ : ℤ × ℤ := (1, (n : ℤ)) - ((1, 0) + (0, 0))
  let next₁ : ℤ × ℤ := (1, (n : ℤ)) + ((1, 0) + (0, 0))
  have hz₁ : IsZero (C.E next₁) := by
    rw [show next₁ = (((0 + 2 : ℕ) : ℤ), (n : ℤ)) by ext <;> simp [next₁]]; exact isZero_zero _
  have hprev : prev₁ = (0, (n : ℤ)) := by ext <;> simp [prev₁]
  exact C.toCohomologicalSpectralSequencePageXIso 2 (by lia) (1, (n : ℤ)) ≪≫
    C.castDegKHomologyIso (by simp) (1, (n : ℤ)) ≪≫ C.page.isoHomologyι (1, (n : ℤ)) next₁
      ((ComplexShape.up' ((1, 0) + (0, 0) : ℤ × ℤ)).next_eq' rfl) (hz₁.eq_of_tgt _ _) ≪≫
    cokernelIsoOfCongr (eqToIso (show C.E prev₁ = S.X₃.homology n by rw [hprev]; rfl))
      (eqToIso (show C.E (1, (n : ℤ)) = S.X₁.homology (n + 1) by simp [C]))
      (page_d_zero_nat_eq S hS hprev rfl) (CokernelCofork.ofπ (C.page.pOpcycles (1, (n : ℤ)))
      (C.page.d_pOpcycles _ _)) (C.page.opcyclesIsCokernel prev₁ (1, (n : ℤ))
        ((ComplexShape.up' ((1, 0) + (0, 0) : ℤ × ℤ)).prev_eq' (sub_add_cancel _ _)))

/-- Identification of `E₂^{1, -1}` as `H⁰(S.X₁)`. -/
noncomputable def shortExactCohomologicalExactCouplePageTwoOneNegOneIso (hS : S.ShortExact) :
    (((shortExactCohomologicalExactCouple S hS).toCohomologicalSpectralSequence).page 2
      (by lia)).X (1, (-1 : ℤ)) ≅ S.X₁.homology 0 := by
  let C := shortExactCohomologicalExactCouple S hS
  let prev₁ : ℤ × ℤ := (1, (-1 : ℤ)) - ((1, 0) + (0, 0))
  let next₁ : ℤ × ℤ := (1, (-1 : ℤ)) + ((1, 0) + (0, 0))
  have hz_prev : IsZero (C.E prev₁) := by
    rw [show prev₁ = (0, (-1 : ℤ)) by ext <;> simp [prev₁],
      shortExactCohomologicalExactCouple_E, shortExactCoupleE_zero]
    exact isZero_cochainDegreeHomology_of_neg S.X₃ (by decide)
  have hz_next : IsZero (C.E next₁) := by
    rw [show next₁ = (((0 + 2 : ℕ) : ℤ), (-1 : ℤ)) by ext <;> simp [next₁]]; exact isZero_zero _
  exact C.toCohomologicalSpectralSequencePageXIso 2 (by lia) (1, (-1 : ℤ)) ≪≫
    C.castDegKHomologyIso (by simp) (1, (-1 : ℤ)) ≪≫ (C.page.isoHomologyπ prev₁ (1, (-1 : ℤ))
      ((ComplexShape.up' ((1, 0) + (0, 0) : ℤ × ℤ)).prev_eq' (sub_add_cancel _ _))
      (hz_prev.eq_of_src _ _)).symm ≪≫ (C.page.iCyclesIso (1, (-1 : ℤ)) next₁
      ((ComplexShape.up' ((1, 0) + (0, 0) : ℤ × ℤ)).next_eq' rfl) (hz_next.eq_of_tgt _ _)) ≪≫
    eqToIso (show C.E (1, (-1 : ℤ)) = S.X₁.homology 0 by
      change cochainDegreeHomology S.X₁ ((-1 : ℤ) + 1) = _; rfl)

end CollapseAndE2

section MayerVietorisCouple

variable {C : Type u} [Category.{v, u} C] [HasCoproducts C] [Abelian C]
  (R : C) (k : Type u') [Ring k] [Linear k C] (M : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- **Simplicial Mayer--Vietoris cohomological exact couple**. -/
@[expose] noncomputable def mayerVietorisExactCouple (sq : IsPushout t l r b) [Mono t] :
    CategoryTheory.ExactCouple.CohomologicalExactCouple.{v} k :=
  shortExactCohomologicalExactCouple (SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq)
    (SSet.shortExact_mayerVietorisCochainShortComplex R k M sq)

theorem mayerVietorisExactCouple_def (sq : IsPushout t l r b) [Mono t] :
    mayerVietorisExactCouple R k M sq =
      shortExactCohomologicalExactCouple (SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq)
        (SSet.shortExact_mayerVietorisCochainShortComplex R k M sq) := rfl

@[simp] theorem mayerVietorisExactCouple_A (sq : IsPushout t l r b) [Mono t] (pq : ℤ × ℤ) :
    (mayerVietorisExactCouple R k M sq).A pq =
      shortExactCoupleA (SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq) pq := rfl

@[simp] theorem mayerVietorisExactCouple_E (sq : IsPushout t l r b) [Mono t] (pq : ℤ × ℤ) :
    (mayerVietorisExactCouple R k M sq).E pq =
      shortExactCoupleE (SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq) pq := rfl

/-- Identification of `A(0, n)` with `Hⁿ(X₂) ⊞ Hⁿ(X₃)` via `homologyBiprodIso`. -/
noncomputable def mayerVietorisExactCoupleAZeroNatIso (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (mayerVietorisExactCouple R k M sq).A (0, (n : ℤ)) ≅
      ((X₂.chainComplex R).linearYonedaObj k M).homology n ⊞
        ((X₃.chainComplex R).linearYonedaObj k M).homology n :=
  HomologicalComplex.homologyBiprodIso
    ((X₂.chainComplex R).linearYonedaObj k M) ((X₃.chainComplex R).linearYonedaObj k M) n

/-- Identification of `E(0, n)` with `Hⁿ(X₁)`. -/
noncomputable def mayerVietorisExactCoupleEZeroNatIso (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (mayerVietorisExactCouple R k M sq).E (0, (n : ℤ)) ≅
      ((X₁.chainComplex R).linearYonedaObj k M).homology n := Iso.refl _

/-- Identification of `E(1, n)` with `Hⁿ⁺¹(X₄)`. -/
noncomputable def mayerVietorisExactCoupleEOneNatIso (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (mayerVietorisExactCouple R k M sq).E (1, (n : ℤ)) ≅
      ((X₄.chainComplex R).linearYonedaObj k M).homology (n + 1) := shortExactCoupleEOneNatIso _ _ n

/-- Compatibility of `i(1, n)` with `SSet.mayerVietorisCochainToBiprod`. -/
theorem mayerVietorisExactCouple_i_one_nat_comp_homologyBiprodIso
    (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    eqToHom (show ((X₄.chainComplex R).linearYonedaObj k M).homology (n + 1) =
        (mayerVietorisExactCouple R k M sq).A (1, (n : ℤ)) by simp) ≫
      (mayerVietorisExactCouple R k M sq).i (1, (n : ℤ)) ≫ eqToHom (show
        (mayerVietorisExactCouple R k M sq).A ((1, (n : ℤ)) + (-1, 1)) =
        (mayerVietorisExactCouple R k M sq).A (0, ((n + 1 : ℕ) : ℤ)) by simp) ≫
      (mayerVietorisExactCoupleAZeroNatIso R k M sq (n + 1)).hom =
      SSet.mayerVietorisCochainToBiprod R k M r b (n + 1) := by
  let S := SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq
  have hI : (mayerVietorisExactCouple R k M sq).i (1, (n : ℤ)) ≫ eqToHom (show
      (mayerVietorisExactCouple R k M sq).A ((1, (n : ℤ)) + (-1, 1)) = S.X₂.homology (n + 1) by
        simp [S]) = eqToHom (show (mayerVietorisExactCouple R k M sq).A (1, (n : ℤ)) =
        S.X₁.homology (n + 1) by simp [S]) ≫ HomologicalComplex.homologyMap S.f (n + 1) := by
    dsimp only [mayerVietorisExactCouple, shortExactCohomologicalExactCouple]
    rw [shortExactCoupleI_one]; exact cochainDegreeHomologyMap_congr S.f (by norm_cast)
  have hL : eqToHom (show ((X₄.chainComplex R).linearYonedaObj k M).homology (n + 1) =
        (mayerVietorisExactCouple R k M sq).A (1, (n : ℤ)) by simp) ≫
      (mayerVietorisExactCouple R k M sq).i (1, (n : ℤ)) ≫ eqToHom (show
        (mayerVietorisExactCouple R k M sq).A ((1, (n : ℤ)) + (-1, 1)) =
        (mayerVietorisExactCouple R k M sq).A (0, ((n + 1 : ℕ) : ℤ)) by simp) =
      HomologicalComplex.homologyMap S.f (n + 1) := by
    change eqToHom (show S.X₁.homology (n + 1) = _ by simp [S]) ≫ _ ≫ eqToHom (show _ =
      S.X₂.homology (n + 1) by simp [S]) = _
    rw [hI, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hcomp := congrArg (· ≫ (mayerVietorisExactCoupleAZeroNatIso R k M sq (n + 1)).hom) hL
  rw [Category.assoc, Category.assoc] at hcomp; refine hcomp.trans ?_
  change HomologicalComplex.homologyMap
      (biprod.lift (SSet.cochainComplexMap r) (SSet.cochainComplexMap b)) (n + 1) ≫
      (HomologicalComplex.homologyBiprodIso _ _ (n + 1)).hom =
    SSet.mayerVietorisCochainToBiprod R k M r b (n + 1)
  rw [HomologicalComplex.homologyMap_biprod_lift_comp_homologyBiprodIso_hom]
  apply biprod.hom_ext <;>
    simp [SSet.mayerVietorisCochainToBiprod_fst, SSet.mayerVietorisCochainToBiprod_snd]

/-- Compatibility of `j(0, n)` with `SSet.mayerVietorisCochainFromBiprod`. -/
theorem mayerVietorisExactCouple_homologyBiprodIso_inv_comp_j_zero_nat
    (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (mayerVietorisExactCoupleAZeroNatIso R k M sq n).inv ≫
      (mayerVietorisExactCouple R k M sq).j (0, (n : ℤ)) ≫ eqToHom (show
        (mayerVietorisExactCouple R k M sq).E ((0, (n : ℤ)) + (0, 0)) =
        ((X₁.chainComplex R).linearYonedaObj k M).homology n by simp) =
      SSet.mayerVietorisCochainFromBiprod R k M t l n := by
  rw [Iso.inv_comp_eq]; dsimp only [mayerVietorisExactCoupleAZeroNatIso, mayerVietorisExactCouple,
    shortExactCohomologicalExactCouple]
  rw [shortExactCoupleJ_zero_nat_eq (SSet.mayerVietorisCochainShortComplex R k M sq.toCommSq) n]
  change HomologicalComplex.homologyMap
      (biprod.desc (SSet.cochainComplexMap t) (-SSet.cochainComplexMap l)) n =
    (HomologicalComplex.homologyBiprodIso _ _ n).hom ≫
      SSet.mayerVietorisCochainFromBiprod R k M t l n
  rw [← HomologicalComplex.homologyBiprodIso_hom_comp_biprod_desc_homologyMap]
  congr 1; apply biprod.hom_ext'
  · rw [biprod.inl_desc, SSet.inl_mayerVietorisCochainFromBiprod]
  · rw [biprod.inr_desc, SSet.inr_mayerVietorisCochainFromBiprod,
    HomologicalComplex.homologyMap_neg]

/-- On `(0, n)`, the Mayer--Vietoris exact couple differential equals
`SSet.mayerVietorisCochainδ`. -/
theorem mayerVietorisExactCouple_d_zero_nat (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (mayerVietorisExactCouple R k M sq).d (0, (n : ℤ)) ≫ eqToHom (show
        (mayerVietorisExactCouple R k M sq).E ((0, (n : ℤ)) + ((1, 0) + (0, 0))) =
          ((X₄.chainComplex R).linearYonedaObj k M).homology (n + 1) by simp) =
      SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl :=
  (shortExactCohomologicalExactCouple_d_zero_nat _ _ n).trans
    (SSet.mayerVietorisCochainδ_def R k M sq n (n + 1) rfl).symm

/-- Collapse of the simplicial Mayer--Vietoris cohomological spectral sequence from `E₂`. -/
theorem mayerVietorisExactCouple_isCollapsedFrom_two (sq : IsPushout t l r b) [Mono t] :
    (mayerVietorisExactCouple R k M sq).toCohomologicalSpectralSequence.IsCollapsedFrom 2
      (by lia) := shortExactCohomologicalExactCouple_isCollapsedFrom_two _ _

/-- Page stabilization `E_r^{p, q} ≅ E_2^{p, q}` (`r ≥ 2`) for the Mayer--Vietoris couple. -/
noncomputable def mayerVietorisExactCouplePageStabilizeIso
    (sq : IsPushout t l r b) [Mono t] (pq : ℤ × ℤ) (r : ℤ) (hr : 2 ≤ r) :
    (((mayerVietorisExactCouple R k M sq).toCohomologicalSpectralSequence).page r
      (by lia)).X pq ≅ (((mayerVietorisExactCouple R k M sq).toCohomologicalSpectralSequence).page 2
        (by lia)).X pq := shortExactCohomologicalExactCouplePageStabilizeIso _ _ pq r hr

/-- Identification of `E₂^{0, n}` as the kernel of `SSet.mayerVietorisCochainδ`. -/
noncomputable def mayerVietorisExactCouplePageTwoZeroNatIso
    (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (((mayerVietorisExactCouple R k M sq).toCohomologicalSpectralSequence).page 2
      (by lia)).X (0, (n : ℤ)) ≅
      Limits.kernel (SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl) :=
  shortExactCohomologicalExactCouplePageTwoZeroNatIso _ _ n ≪≫ Limits.kernelIsoOfEq
    (g := SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl)
      (SSet.mayerVietorisCochainδ_def R k M sq n (n + 1) rfl).symm

/-- Identification of `E₂^{1, n}` as the cokernel of `SSet.mayerVietorisCochainδ`. -/
noncomputable def mayerVietorisExactCouplePageTwoOneNatIso
    (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (((mayerVietorisExactCouple R k M sq).toCohomologicalSpectralSequence).page 2
      (by lia)).X (1, (n : ℤ)) ≅
      Limits.cokernel (SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl) :=
  shortExactCohomologicalExactCouplePageTwoOneNatIso _ _ n ≪≫ Limits.cokernelIsoOfEq
    (g := SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl)
      (SSet.mayerVietorisCochainδ_def R k M sq n (n + 1) rfl).symm

section Functoriality
variable {Y₁ Y₂ Y₃ Y₄ : SSet.{w}} {t' : Y₁ ⟶ Y₂} {l' : Y₁ ⟶ Y₃} {r' : Y₂ ⟶ Y₄} {b' : Y₃ ⟶ Y₄}

/-- Contravariant morphism of simplicial Mayer--Vietoris cochain short complexes. -/
@[expose] noncomputable def mayerVietorisCochainShortComplexMap
    (sq : CommSq t l r b) (sq' : CommSq t' l' r' b') (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄) (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l')
    (hr : r ≫ φ₄ = φ₂ ≫ r') (hb : b ≫ φ₄ = φ₃ ≫ b') :
    SSet.mayerVietorisCochainShortComplex R k M sq' ⟶
      SSet.mayerVietorisCochainShortComplex R k M sq where
  τ₁ := SSet.cochainComplexMap φ₄; τ₃ := SSet.cochainComplexMap φ₁
  τ₂ := biprod.map (SSet.cochainComplexMap φ₂) (SSet.cochainComplexMap φ₃)
  comm₁₂ := by apply biprod.hom_ext <;> simp [← SSet.cochainComplexMap_comp, hr, hb]
  comm₂₃ := by apply biprod.hom_ext' <;> simp [← SSet.cochainComplexMap_comp, ht, hl]

section MapAPI
variable {sq : CommSq t l r b} {sq' : CommSq t' l' r' b'} {φ₁ : X₁ ⟶ Y₁} {φ₂ : X₂ ⟶ Y₂}
  {φ₃ : X₃ ⟶ Y₃} {φ₄ : X₄ ⟶ Y₄} {ht : t ≫ φ₂ = φ₁ ≫ t'} {hl : l ≫ φ₃ = φ₁ ≫ l'}
  {hr : r ≫ φ₄ = φ₂ ≫ r'} {hb : b ≫ φ₄ = φ₃ ≫ b'}
theorem mayerVietorisCochainShortComplexMap_def :
    mayerVietorisCochainShortComplexMap R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb =
      { τ₁ := SSet.cochainComplexMap φ₄, τ₃ := SSet.cochainComplexMap φ₁
        τ₂ := biprod.map (SSet.cochainComplexMap φ₂) (SSet.cochainComplexMap φ₃)
        comm₁₂ := by apply biprod.hom_ext <;> simp [← SSet.cochainComplexMap_comp, hr, hb]
        comm₂₃ := by apply biprod.hom_ext' <;> simp [← SSet.cochainComplexMap_comp, ht, hl] } := rfl

@[simp] theorem mayerVietorisCochainShortComplexMap_τ₁ :
    (mayerVietorisCochainShortComplexMap R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).τ₁ =
      SSet.cochainComplexMap φ₄ := rfl

@[simp] theorem mayerVietorisCochainShortComplexMap_τ₂ :
    (mayerVietorisCochainShortComplexMap R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).τ₂ =
      biprod.map (SSet.cochainComplexMap φ₂) (SSet.cochainComplexMap φ₃) := rfl

@[simp] theorem mayerVietorisCochainShortComplexMap_τ₃ :
    (mayerVietorisCochainShortComplexMap R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).τ₃ =
      SSet.cochainComplexMap φ₁ := rfl
end MapAPI

@[simp] theorem mayerVietorisCochainShortComplexMap_id (sq : CommSq t l r b) :
    mayerVietorisCochainShortComplexMap R k M sq sq (𝟙 X₁) (𝟙 X₂) (𝟙 X₃) (𝟙 X₄)
      (by simp) (by simp) (by simp) (by simp) =
      𝟙 (SSet.mayerVietorisCochainShortComplex R k M sq) := by
  apply ShortComplex.hom_ext <;> first
    | exact SSet.cochainComplexMap_id _
    | (apply biprod.hom_ext <;> simp [SSet.cochainComplexMap_id])

@[reassoc] theorem mayerVietorisCochainShortComplexMap_comp
    {Z₁ Z₂ Z₃ Z₄ : SSet.{w}} {t'' : Z₁ ⟶ Z₂} {l'' : Z₁ ⟶ Z₃} {r'' : Z₂ ⟶ Z₄} {b'' : Z₃ ⟶ Z₄}
    (sq₁ : CommSq t l r b) (sq₂ : CommSq t' l' r' b') (sq₃ : CommSq t'' l'' r'' b'')
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄)
    (ψ₁ : Y₁ ⟶ Z₁) (ψ₂ : Y₂ ⟶ Z₂) (ψ₃ : Y₃ ⟶ Z₃) (ψ₄ : Y₄ ⟶ Z₄)
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l')
    (hr : r ≫ φ₄ = φ₂ ≫ r') (hb : b ≫ φ₄ = φ₃ ≫ b')
    (ht' : t' ≫ ψ₂ = ψ₁ ≫ t'') (hl' : l' ≫ ψ₃ = ψ₁ ≫ l'')
    (hr' : r' ≫ ψ₄ = ψ₂ ≫ r'') (hb' : b' ≫ ψ₄ = ψ₃ ≫ b'') :
    mayerVietorisCochainShortComplexMap R k M sq₁ sq₃ (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂) (φ₃ ≫ ψ₃) (φ₄ ≫ ψ₄)
      (by rw [← Category.assoc, ht, Category.assoc, ht', Category.assoc])
      (by rw [← Category.assoc, hl, Category.assoc, hl', Category.assoc])
      (by rw [← Category.assoc, hr, Category.assoc, hr', Category.assoc])
      (by rw [← Category.assoc, hb, Category.assoc, hb', Category.assoc]) =
      mayerVietorisCochainShortComplexMap R k M sq₂ sq₃ ψ₁ ψ₂ ψ₃ ψ₄ ht' hl' hr' hb' ≫
        mayerVietorisCochainShortComplexMap R k M sq₁ sq₂ φ₁ φ₂ φ₃ φ₄ ht hl hr hb := by
  apply ShortComplex.hom_ext <;> first
    | exact SSet.cochainComplexMap_comp _ _
    | (apply biprod.hom_ext <;> simp [SSet.cochainComplexMap_comp])

/-- Induced contravariant morphism of Mayer--Vietoris cohomological exact couples. -/
@[expose] noncomputable def mayerVietorisExactCoupleHom
    (sq : IsPushout t l r b) [Mono t] (sq' : IsPushout t' l' r' b') [Mono t']
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄)
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l')
    (hr : r ≫ φ₄ = φ₂ ≫ r') (hb : b ≫ φ₄ = φ₃ ≫ b') :
    mayerVietorisExactCouple R k M sq' ⟶ mayerVietorisExactCouple R k M sq :=
  shortExactCohomologicalExactCoupleHom _ _
    (mayerVietorisCochainShortComplexMap R k M sq.toCommSq sq'.toCommSq φ₁ φ₂ φ₃ φ₄ ht hl hr hb)

section HomAPI
variable {sq : IsPushout t l r b} [Mono t] {sq' : IsPushout t' l' r' b'} [Mono t']
  {φ₁ : X₁ ⟶ Y₁} {φ₂ : X₂ ⟶ Y₂} {φ₃ : X₃ ⟶ Y₃} {φ₄ : X₄ ⟶ Y₄} {ht : t ≫ φ₂ = φ₁ ≫ t'}
  {hl : l ≫ φ₃ = φ₁ ≫ l'} {hr : r ≫ φ₄ = φ₂ ≫ r'} {hb : b ≫ φ₄ = φ₃ ≫ b'}
theorem mayerVietorisExactCoupleHom_def :
    mayerVietorisExactCoupleHom R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb =
      shortExactCohomologicalExactCoupleHom _ _ (mayerVietorisCochainShortComplexMap R k M
        sq.toCommSq sq'.toCommSq φ₁ φ₂ φ₃ φ₄ ht hl hr hb) := rfl

@[simp] theorem mayerVietorisExactCoupleHom_fA (pq : ℤ × ℤ) :
    (mayerVietorisExactCoupleHom R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).fA pq =
      shortExactCoupleMapA (mayerVietorisCochainShortComplexMap R k M sq.toCommSq sq'.toCommSq
        φ₁ φ₂ φ₃ φ₄ ht hl hr hb) pq := rfl

@[simp] theorem mayerVietorisExactCoupleHom_fE (pq : ℤ × ℤ) :
    (mayerVietorisExactCoupleHom R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).fE pq =
      shortExactCoupleMapE (mayerVietorisCochainShortComplexMap R k M sq.toCommSq sq'.toCommSq
        φ₁ φ₂ φ₃ φ₄ ht hl hr hb) pq := rfl
end HomAPI

/-- **Connecting naturality** for simplicial Mayer--Vietoris cochain exact couples. -/
theorem mayerVietoris_shortExact_connectingNat
    (sq : IsPushout t l r b) [Mono t] (sq' : IsPushout t' l' r' b') [Mono t']
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃) (φ₄ : X₄ ⟶ Y₄) (ht : t ≫ φ₂ = φ₁ ≫ t')
    (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r') (hb : b ≫ φ₄ = φ₃ ≫ b') (n : ℕ) :
    (SSet.mayerVietorisCochainδ R k M sq' n (n + 1) rfl ≫ HomologicalComplex.homologyMap
      (SSet.cochainComplexMap φ₄) (n + 1) = HomologicalComplex.homologyMap
      (SSet.cochainComplexMap φ₁) n ≫ SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl) ∧
    (HomologicalComplex.homologyMap (SSet.cochainComplexMap φ₄) n ≫
      SSet.mayerVietorisCochainToBiprod R k M r b n = SSet.mayerVietorisCochainToBiprod R k M
      r' b' n ≫ biprod.map (HomologicalComplex.homologyMap (SSet.cochainComplexMap φ₂) n)
        (HomologicalComplex.homologyMap (SSet.cochainComplexMap φ₃) n)) ∧
    (biprod.map (HomologicalComplex.homologyMap (SSet.cochainComplexMap φ₂) n)
      (HomologicalComplex.homologyMap (SSet.cochainComplexMap φ₃) n) ≫
        SSet.mayerVietorisCochainFromBiprod R k M t l n = SSet.mayerVietorisCochainFromBiprod
        R k M t' l' n ≫ HomologicalComplex.homologyMap (SSet.cochainComplexMap φ₁) n) ∧
    ((mayerVietorisExactCoupleHom R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).fE (0, (n : ℤ)) ≫
        (mayerVietorisExactCouple R k M sq).d (0, (n : ℤ)) =
      (mayerVietorisExactCouple R k M sq').d (0, (n : ℤ)) ≫
        (mayerVietorisExactCoupleHom R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).fE
          ((0, (n : ℤ)) + ((1, 0) + (0, 0)))) :=
  ⟨SSet.mayerVietorisCochainδ_naturality R k M φ₁ φ₂ φ₃ φ₄ sq sq' ht hl hr hb n (n + 1) rfl,
   SSet.mayerVietorisCochainToBiprod_naturality R k M φ₂ φ₃ φ₄ hr hb n,
   SSet.mayerVietorisCochainFromBiprod_naturality R k M φ₁ φ₂ φ₃ ht hl n,
   (mayerVietorisExactCoupleHom R k M sq sq' φ₁ φ₂ φ₃ φ₄ ht hl hr hb).fE_comp_d (0, (n : ℤ))⟩

/-- **Functoriality** (`id` and contravariant `comp`) of `mayerVietorisExactCoupleHom`,
`ExactCouple.derivedMap`, and `(ExactCouple.toCohomologicalSpectralSequenceFunctor k).map`. -/
theorem exactCouple_hom_mayerVietoris_functorial
    {Z₁ Z₂ Z₃ Z₄ : SSet.{w}} {t'' : Z₁ ⟶ Z₂} {l'' : Z₁ ⟶ Z₃} {r'' : Z₂ ⟶ Z₄} {b'' : Z₃ ⟶ Z₄}
    (sq₁ : IsPushout t l r b) [Mono t] (sq₂ : IsPushout t' l' r' b') [Mono t']
    (sq₃ : IsPushout t'' l'' r'' b'') [Mono t''] (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ₃ : X₃ ⟶ Y₃)
    (φ₄ : X₄ ⟶ Y₄) (ψ₁ : Y₁ ⟶ Z₁) (ψ₂ : Y₂ ⟶ Z₂) (ψ₃ : Y₃ ⟶ Z₃) (ψ₄ : Y₄ ⟶ Z₄)
    (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l') (hr : r ≫ φ₄ = φ₂ ≫ r')
    (hb : b ≫ φ₄ = φ₃ ≫ b') (ht' : t' ≫ ψ₂ = ψ₁ ≫ t'') (hl' : l' ≫ ψ₃ = ψ₁ ≫ l'')
    (hr' : r' ≫ ψ₄ = ψ₂ ≫ r'') (hb' : b' ≫ ψ₄ = ψ₃ ≫ b'') :
    let F := ExactCouple.toCohomologicalSpectralSequenceFunctor.{v} k
    let idHom := mayerVietorisExactCoupleHom R k M sq₁ sq₁ (𝟙 X₁) (𝟙 X₂) (𝟙 X₃) (𝟙 X₄)
      (by simp) (by simp) (by simp) (by simp)
    let compHom := mayerVietorisExactCoupleHom R k M sq₁ sq₃
      (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂) (φ₃ ≫ ψ₃) (φ₄ ≫ ψ₄)
      (by rw [← Category.assoc, ht, Category.assoc, ht', Category.assoc])
      (by rw [← Category.assoc, hl, Category.assoc, hl', Category.assoc])
      (by rw [← Category.assoc, hr, Category.assoc, hr', Category.assoc])
      (by rw [← Category.assoc, hb, Category.assoc, hb', Category.assoc])
    let hom₂ := mayerVietorisExactCoupleHom R k M sq₂ sq₃ ψ₁ ψ₂ ψ₃ ψ₄ ht' hl' hr' hb'
    let hom₁ := mayerVietorisExactCoupleHom R k M sq₁ sq₂ φ₁ φ₂ φ₃ φ₄ ht hl hr hb
    (idHom = 𝟙 (mayerVietorisExactCouple R k M sq₁)) ∧
    (ExactCouple.derivedMap idHom = 𝟙 (mayerVietorisExactCouple R k M sq₁).derived) ∧
    (F.map idHom = 𝟙 (F.obj (mayerVietorisExactCouple R k M sq₁))) ∧ (compHom = hom₂ ≫ hom₁) ∧
    (ExactCouple.derivedMap compHom =
      ExactCouple.derivedMap hom₂ ≫ ExactCouple.derivedMap hom₁) ∧
    (F.map compHom = F.map hom₂ ≫ F.map hom₁) := by
  intro F idHom compHom hom₂ hom₁
  have hid : idHom = 𝟙 _ := by
    dsimp [idHom]; rw [mayerVietorisExactCoupleHom_def, mayerVietorisCochainShortComplexMap_id,
      shortExactCohomologicalExactCoupleHom_id]; rfl
  have hcomp : compHom = hom₂ ≫ hom₁ := by
    dsimp [compHom, hom₂, hom₁]; rw [mayerVietorisExactCoupleHom_def,
      mayerVietorisCochainShortComplexMap_comp, shortExactCohomologicalExactCoupleHom_comp]; rfl
  exact ⟨hid, by rw [hid, ExactCouple.derivedMap_id], by rw [hid]; exact F.map_id _, hcomp,
    by rw [hcomp, ExactCouple.derivedMap_comp], by rw [hcomp]; exact F.map_comp _ _⟩

end Functoriality

end MayerVietorisCouple

section MayerVietorisSplitting

variable {C : Type u} [Category.{v, u} C] [HasCoproducts C] [Abelian C]
  (R : C) (k : Type u') [Ring k] [Linear k C] (M : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

/-- The degree-`n` short complex `(toBiprod n, fromBiprod n)` in `ModuleCat k`. -/
@[expose] noncomputable def mayerVietorisBiprodShortComplex
    (sq : CommSq t l r b) (n : ℕ) : ShortComplex (ModuleCat.{v} k) :=
  ShortComplex.mk (SSet.mayerVietorisCochainToBiprod R k M r b n)
    (SSet.mayerVietorisCochainFromBiprod R k M t l n)
    (SSet.mayerVietorisCochainToBiprod_fromBiprod R k M sq n)

theorem mayerVietorisBiprodShortComplex_def (sq : CommSq t l r b) (n : ℕ) :
    mayerVietorisBiprodShortComplex R k M sq n =
      ShortComplex.mk (SSet.mayerVietorisCochainToBiprod R k M r b n)
        (SSet.mayerVietorisCochainFromBiprod R k M t l n)
        (SSet.mayerVietorisCochainToBiprod_fromBiprod R k M sq n) := rfl

@[simp] theorem mayerVietorisBiprodShortComplex_f (sq : CommSq t l r b) (n : ℕ) :
    (mayerVietorisBiprodShortComplex R k M sq n).f =
      SSet.mayerVietorisCochainToBiprod R k M r b n := rfl

@[simp] theorem mayerVietorisBiprodShortComplex_g (sq : CommSq t l r b) (n : ℕ) :
    (mayerVietorisBiprodShortComplex R k M sq n).g =
      SSet.mayerVietorisCochainFromBiprod R k M t l n := rfl

/-- In degree `0`, `(toBiprod 0, fromBiprod 0)` is short exact iff `δ 0 1 = 0`. -/
theorem mayerVietoris_toBiprod_fromBiprod_shortExact_zero_iff (sq : IsPushout t l r b) [Mono t] :
    (mayerVietorisBiprodShortComplex R k M sq.toCommSq 0).ShortExact ↔
      SSet.mayerVietorisCochainδ R k M sq 0 1 rfl = 0 := by
  have hepi := (SSet.mayerVietorisCochain_exact₃ R k M sq 0 1 rfl).epi_f_iff
  exact ⟨fun h ↦ hepi.mp h.epi_g, fun h ↦ ShortComplex.ShortExact.mk'
    (SSet.mayerVietorisCochain_exact₂ R k M sq 0)
    (SSet.mono_mayerVietorisCochainToBiprod_zero R k M sq) (hepi.mpr h)⟩

/-- In degree `n + 1`, `(toBiprod (n + 1), fromBiprod (n + 1))` is short exact iff both adjacent
connecting morphisms vanish. -/
theorem mayerVietoris_toBiprod_fromBiprod_shortExact_iff_succ
    (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    (mayerVietorisBiprodShortComplex R k M sq.toCommSq (n + 1)).ShortExact ↔
      SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl = 0 ∧
        SSet.mayerVietorisCochainδ R k M sq (n + 1) (n + 2) rfl = 0 := by
  have hmono := (SSet.mayerVietorisCochain_exact₁ R k M sq n (n + 1) rfl).mono_g_iff
  have hepi := (SSet.mayerVietorisCochain_exact₃ R k M sq (n + 1) (n + 2) rfl).epi_f_iff
  exact ⟨fun h ↦ ⟨hmono.mp h.mono_f, hepi.mp h.epi_g⟩, fun ⟨h1, h2⟩ ↦ ShortComplex.ShortExact.mk'
    (SSet.mayerVietorisCochain_exact₂ R k M sq (n + 1)) (hmono.mpr h1) (hepi.mpr h2)⟩

/-- **Splitting characterization (retraction form)** over any ring `k`. -/
theorem mayerVietoris_toBiprod_fromBiprod_split_iff (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    Nonempty (mayerVietorisBiprodShortComplex R k M sq.toCommSq n).Splitting ↔
      IsSplitMono (SSet.mayerVietorisCochainToBiprod R k M r b n) ∧
        SSet.mayerVietorisCochainδ R k M sq n (n + 1) rfl = 0 := by
  have hepi := (SSet.mayerVietorisCochain_exact₃ R k M sq n (n + 1) rfl).epi_f_iff
  exact ⟨fun ⟨s⟩ ↦ ⟨⟨⟨s.r, s.f_r⟩⟩, hepi.mp s.shortExact.epi_g⟩, fun ⟨⟨⟨ret⟩⟩, hδ⟩ ↦
    ⟨ShortComplex.Splitting.ofExactOfRetraction _ (SSet.mayerVietorisCochain_exact₂ R k M sq n)
      ret.retraction ret.id (hepi.mpr hδ)⟩⟩

/-- **Dual splitting characterization (section form)** over any ring `k`. -/
theorem mayerVietoris_toBiprod_fromBiprod_split_iff_isSplitEpi
    (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    Nonempty (mayerVietorisBiprodShortComplex R k M sq.toCommSq n).Splitting ↔
      Mono (SSet.mayerVietorisCochainToBiprod R k M r b n) ∧
        IsSplitEpi (SSet.mayerVietorisCochainFromBiprod R k M t l n) :=
  ⟨fun ⟨s⟩ ↦ ⟨s.shortExact.mono_f, ⟨⟨s.s, s.s_g⟩⟩⟩, fun ⟨hmono, ⟨⟨sec⟩⟩⟩ ↦
    ⟨ShortComplex.Splitting.ofExactOfSection _ (SSet.mayerVietorisCochain_exact₂ R k M sq n)
      sec.section_ sec.id hmono⟩⟩

/-- Equivalence between `IsSplitMono` of `toBiprod n` and `IsSplitEpi` of `fromBiprod n`. -/
theorem mayerVietoris_toBiprod_fromBiprod_isSplitMono_iff_isSplitEpi
    (sq : CommSq t l r b) (n : ℕ)
    (hS : (mayerVietorisBiprodShortComplex R k M sq n).ShortExact) :
    IsSplitMono (SSet.mayerVietorisCochainToBiprod R k M r b n) ↔
      IsSplitEpi (SSet.mayerVietorisCochainFromBiprod R k M t l n) :=
  hS.isSplitMono_f_iff_isSplitEpi_g

private lemma isSplitMono_of_mono_of_field {F : Type u'} [Field F]
    {A B : ModuleCat.{v} F} (f : A ⟶ B) [Mono f] : IsSplitMono f := by
  have hinj : Function.Injective f := (ModuleCat.mono_iff_injective f).mp inferInstance
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩⟩

/-- **Splitting over a field**: `toBiprod n` is mono and `δ n (n + 1) = 0`. -/
theorem mayerVietoris_toBiprod_fromBiprod_split_iff_of_field
    {F : Type u'} [Field F] [Linear F C] (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    Nonempty (mayerVietorisBiprodShortComplex R F M sq.toCommSq n).Splitting ↔
      Mono (SSet.mayerVietorisCochainToBiprod R F M r b n) ∧
        SSet.mayerVietorisCochainδ R F M sq n (n + 1) rfl = 0 := by
  rw [mayerVietoris_toBiprod_fromBiprod_split_iff R F M sq n]
  exact ⟨fun ⟨_, hδ⟩ ↦ ⟨inferInstance, hδ⟩, fun ⟨_, hδ⟩ ↦ ⟨isSplitMono_of_mono_of_field _, hδ⟩⟩

/-- **Degree-0 splitting over a field**: splitting reduces to `δ 0 1 = 0`. -/
theorem mayerVietoris_toBiprod_fromBiprod_zero_split_iff_of_field
    {F : Type u'} [Field F] [Linear F C] (sq : IsPushout t l r b) [Mono t] :
    Nonempty (mayerVietorisBiprodShortComplex R F M sq.toCommSq 0).Splitting ↔
      SSet.mayerVietorisCochainδ R F M sq 0 1 rfl = 0 := by
  rw [mayerVietoris_toBiprod_fromBiprod_split_iff_of_field R M (F := F) sq 0]
  have := SSet.mono_mayerVietorisCochainToBiprod_zero R F M sq
  exact ⟨fun ⟨_, hδ⟩ ↦ hδ, fun hδ ↦ ⟨inferInstance, hδ⟩⟩

/-- **Degree-`(n + 1)` splitting over a field**: both adjacent connecting maps vanish. -/
theorem mayerVietoris_toBiprod_fromBiprod_succ_split_iff_of_field
    {F : Type u'} [Field F] [Linear F C] (sq : IsPushout t l r b) [Mono t] (n : ℕ) :
    Nonempty (mayerVietorisBiprodShortComplex R F M sq.toCommSq (n + 1)).Splitting ↔
      SSet.mayerVietorisCochainδ R F M sq n (n + 1) rfl = 0 ∧
        SSet.mayerVietorisCochainδ R F M sq (n + 1) (n + 2) rfl = 0 := by
  rw [mayerVietoris_toBiprod_fromBiprod_split_iff_of_field R M (F := F) sq (n + 1),
    (SSet.mayerVietorisCochain_exact₁ R F M sq n (n + 1) rfl).mono_g_iff]

end MayerVietorisSplitting

section Witnesses

open SSet

private lemma boundaryOne_δ_eq
    (σ : (SSet.boundary 1 : SSet.{0}).obj (Opposite.op (SimplexCategory.mk 1))) :
    (SSet.boundary 1 : SSet.{0}).δ 0 σ = (SSet.boundary 1 : SSet.{0}).δ 1 σ := by
  let g := SSet.stdSimplex.asOrderHom σ.1
  have h01 : g 0 = g 1 := by
    by_contra hne; apply σ.2; intro y
    obtain ⟨a, ha⟩ : ∃ a, g 0 = a := ⟨g 0, rfl⟩; obtain ⟨b, hb⟩ : ∃ b, g 1 = b := ⟨g 1, rfl⟩
    fin_cases a <;> fin_cases b <;> first
      | exact False.elim (hne (ha.trans hb.symm))
      | (fin_cases y <;> first | exact ⟨0, ha⟩ | exact ⟨1, hb⟩)
  apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective; ext j; fin_cases j
  have hn (i : Fin 2) := congrArg (fun f : (SSet.boundary 1).toSSet.obj _ ⟶ _ ↦ f σ)
    ((SSet.boundary 1).ι.naturality (SimplexCategory.δ i).op)
  have hm (i : Fin 2) : ((SSet.stdSimplex.obj { len := 1 }).map (SimplexCategory.δ i).op)
      ((SSet.boundary 1).ι.app (Opposite.op { len := 0 + 1 }) σ) =
      SSet.stdSimplex.objEquiv.symm ((SimplexCategory.δ i) ≫ SSet.stdSimplex.objEquiv σ.1) := by
    rw [show (SSet.boundary 1).ι.app (Opposite.op { len := 0 + 1 }) σ =
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ.1) from
      (SSet.stdSimplex.objEquiv.symm_apply_apply σ.1).symm, SSet.stdSimplex.map_objEquiv_symm]; rfl
  dsimp only [SimplicialObject.δ] at hn ⊢; simp only [ConcreteCategory.comp_apply] at hn
  change (((SSet.boundary 1).ι.app _ (((SSet.boundary 1).toSSet.map (SimplexCategory.δ 0).op) σ)
      |> SSet.stdSimplex.objEquiv).toOrderHom 0 : ℕ) = (((SSet.boundary 1).ι.app _
      (((SSet.boundary 1).toSSet.map (SimplexCategory.δ 1).op) σ) |>
      SSet.stdSimplex.objEquiv).toOrderHom 0 : ℕ)
  rw [hn 0, hn 1, hm 0, hm 1, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (g (SimplexCategory.δ 0 0) : ℕ) = g (SimplexCategory.δ 1 0)
  rw [SimplexCategory.δ_apply, SimplexCategory.δ_apply]; exact congrArg Fin.val h01.symm

/-- **Concrete `SSet` Mayer--Vietoris witness**: there exists a simplicial pushout square (witnessed
by `TauCeti.SSet.S1.isPushout` over `ℤ`) with nontrivial `E₁^{0, 0}`, nonzero connecting morphism
`δ 0 1`, failure of `IsCollapsedFrom 1`, and collapse from `E₂`. -/
private theorem circleMayerVietoris_witness :
    ∃ (X₁ X₂ X₃ X₄ : SSet.{0}) (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) (r : X₂ ⟶ X₄) (b : X₃ ⟶ X₄)
      (sq : IsPushout t l r b) (_ : Mono t),
      Nontrivial (((mayerVietorisExactCouple (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        sq).toCohomologicalSpectralSequence.page 1 le_rfl).X (0, 0)) ∧
      SSet.mayerVietorisCochainδ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) sq 0 1 rfl ≠ 0 ∧
      ¬ (mayerVietorisExactCouple (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        sq).toCohomologicalSpectralSequence.IsCollapsedFrom 1 le_rfl ∧
      (mayerVietorisExactCouple (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        sq).toCohomologicalSpectralSequence.IsCollapsedFrom 2 (by lia) := by
  refine ⟨_, _, _, _, _, _, _, _, TauCeti.SSet.S1.isPushout, inferInstance, ?_⟩
  let Z := ModuleCat.of ℤ ℤ; let cochainEv (X : SSet.{0}) := TauCeti.cochainValuesEquiv ℤ Z X
  let s₀ : SSet.{0} := SSet.stdSimplex.obj (SimplexCategory.mk 0)
  let s₁ : SSet.{0} := SSet.stdSimplex.obj (SimplexCategory.mk (0 + 1))
  let K : SSet.{0} := SSet.boundary 1
  let LK := (K.chainComplex Z).linearYonedaObj ℤ Z
  let L₀ := (s₀.chainComplex Z).linearYonedaObj ℤ Z
  let L₁ := (s₁.chainComplex Z).linearYonedaObj ℤ Z
  let pt0 := SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 0))
  let v (i : Fin 2) : K.obj (Opposite.op (SimplexCategory.mk 0)) :=
    (SSet.boundary.ι i).app (Opposite.op (SimplexCategory.mk 0)) pt0
  have hconst (y : s₁.obj (Opposite.op (SimplexCategory.mk 0))) : s₁.map
      ((Opposite.unop (Opposite.op (SimplexCategory.mk 0))).const (SimplexCategory.mk 0) 0).op y =
      y := by
    rw [show (Opposite.unop (Opposite.op (SimplexCategory.mk 0))).const (SimplexCategory.mk 0) 0 =
      𝟙 _ from Subsingleton.elim _ _, op_id, s₁.map_id]; rfl
  have hδ0 (x : s₀.obj (Opposite.op (SimplexCategory.mk 0))) : (SSet.stdSimplex.δ 0).app
      (Opposite.op (SimplexCategory.mk 0)) x = SSet.stdSimplex.obj₀Equiv.symm 1 := by
    rw [SSet.stdSimplex.δ_zero_eq_const, SSet.const_app]; exact hconst _
  have hδ1 (x : s₀.obj (Opposite.op (SimplexCategory.mk 0))) : (SSet.stdSimplex.δ 1).app
      (Opposite.op (SimplexCategory.mk 0)) x = SSet.stdSimplex.obj₀Equiv.symm 0 := by
    rw [SSet.stdSimplex.δ_one_eq_const, SSet.const_app]; exact hconst _
  have hv01 : v 0 ≠ v 1 := fun heq ↦ by
    have hv (i : Fin 2) : (SSet.boundary 1).ι.app (Opposite.op (SimplexCategory.mk 0)) (v i) =
        (SSet.stdSimplex.δ i).app (Opposite.op (SimplexCategory.mk 0)) pt0 :=
      congrArg (fun f : s₀ ⟶ s₁ ↦ f.app (Opposite.op (SimplexCategory.mk 0)) pt0)
        (SSet.boundary.ι_ι (n := 0) i)
    have h1 := congrArg ((SSet.boundary 1).ι.app (Opposite.op (SimplexCategory.mk 0))) heq
    rw [hv 0, hv 1, hδ0, hδ1] at h1
    exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h1) (by decide)
  let f₀ : K.obj (Opposite.op (SimplexCategory.mk 0)) → ℤ :=
    fun x ↦ @ite _ (x = v 0) (Classical.propDecidable _) 1 0
  let α : LK.X 0 := (cochainEv K 0).symm f₀
  have hdα : LK.d 0 1 α = 0 := by
    apply (cochainEv K 1).injective; ext σ
    have hd := TauCeti.cochainValuesEquiv_linearYonedaObj_d ℤ Z K 0 α σ
    change (cochainEv K 1) (LK.d 0 1 α) σ = _ at hd
    rw [show (cochainEv K 1) (0 : LK.X 1) σ = 0 from congrFun (cochainEv K 1).map_zero σ, hd,
      Fin.sum_univ_two]; simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_smul]; dsimp only [α, K]
    rw [LinearEquiv.apply_symm_apply, boundaryOne_δ_eq σ, add_neg_cancel]
  let cα : Z ⟶ LK.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ _ α)
  have hcα : cα ≫ LK.d 0 1 = 0 := ModuleCat.hom_ext (LinearMap.ext fun z ↦
    (congrArg (z • ·) hdα).trans (smul_zero z))
  let cycα : LK.cycles 0 := (LK.cyclesIsKernel 0 1
    ((ComplexShape.up ℕ).next_eq' rfl) |>.lift (KernelFork.ofι cα hcα)) (1 : ℤ)
  have hcycα : LK.iCycles 0 cycα = α := by
    have h1 := congrArg (fun φ : Z ⟶ _ ↦ φ (1 : ℤ)) (LK.cyclesIsKernel 0 1
      ((ComplexShape.up ℕ).next_eq' rfl) |>.fac (KernelFork.ofι cα hcα) WalkingParallelPair.zero)
    change LK.iCycles 0 cycα = cα (1 : ℤ) at h1; rw [h1]; exact one_smul ℤ α
  let z : LK.homology 0 := LK.homologyπ 0 cycα
  let diff : LK.homology 0 ⟶ L₀.homology 0 :=
    HomologicalComplex.homologyMap (SSet.cochainComplexMap (SSet.boundary.ι 0)) 0 -
      HomologicalComplex.homologyMap (SSet.cochainComplexMap (SSet.boundary.ι 1)) 0
  have hcomp_diff : SSet.mayerVietorisCochainFromBiprod Z ℤ Z (SSet.boundary 1).ι
      TauCeti.SSet.S1.boundaryCollapse 0 ≫ diff = 0 := by
    apply biprod.hom_ext'
    · rw [comp_zero, SSet.inl_mayerVietorisCochainFromBiprod_assoc]; dsimp [diff]
      rw [Preadditive.comp_sub, ← HomologicalComplex.homologyMap_comp,
        ← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
        ← SSet.cochainComplexMap_comp, SSet.boundary.ι_ι 0, SSet.boundary.ι_ι 1, sub_eq_zero,
        ← cancel_epi (L₁.homologyπ 0), HomologicalComplex.homologyπ_naturality,
        HomologicalComplex.homologyπ_naturality]; congr 1
      rw [← cancel_mono (L₀.iCycles 0), HomologicalComplex.cyclesMap_i,
        HomologicalComplex.cyclesMap_i]; apply ModuleCat.hom_ext; ext u
      let φu' : L₁.X 0 := L₁.iCycles 0 u; let φu : (s₁.chainComplex Z).X 0 ⟶ Z := φu'
      apply (cochainEv s₀ 0).injective; ext s
      change (cochainEv s₀ 0) ((SSet.chainComplexMap (SSet.stdSimplex.δ 0) Z).f 0 ≫ φu) s =
        (cochainEv s₀ 0) ((SSet.chainComplexMap (SSet.stdSimplex.δ 1) Z).f 0 ≫ φu) s
      rw [TauCeti.cochainValuesEquiv_chainComplexMap, TauCeti.cochainValuesEquiv_chainComplexMap]
      have hd1 : L₁.d 0 (0 + 1) φu' = 0 := by
        rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]; rfl
      have hd₁ := TauCeti.cochainValuesEquiv_linearYonedaObj_d ℤ Z s₁ 0 φu'
        (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk (0 + 1))))
      change (cochainEv s₁ (0 + 1)) (L₁.d 0 (0 + 1) φu') _ = _ at hd₁; rw [hd1] at hd₁
      have hval := (congrFun (cochainEv s₁ (0 + 1)).map_zero _).symm.trans hd₁
      rw [Fin.sum_univ_two] at hval
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at hval
      have hs (i : Fin 2) : (SSet.stdSimplex.δ i).app (Opposite.op (SimplexCategory.mk 0)) s =
          s₁.δ i (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk (0 + 1)))) := by
        rw [show s = pt0 from SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)]
        dsimp only [SimplicialObject.δ, s₁]; rw [SSet.stdSimplex.map_objEquiv_symm]
        fin_cases i <;> dsimp
        · rw [hδ0]; apply SSet.stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; decide
        · rw [hδ1]; apply SSet.stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; decide
      rw [hs 0, hs 1]; exact eq_of_add_neg_eq_zero hval.symm
    · rw [comp_zero, SSet.inr_mayerVietorisCochainFromBiprod_assoc, Preadditive.neg_comp,
        neg_eq_zero]; dsimp [diff]
      have hcol : SSet.boundary.ι (0 : Fin 2) ≫ TauCeti.SSet.S1.boundaryCollapse =
          SSet.boundary.ι 1 ≫ TauCeti.SSet.S1.boundaryCollapse := by
        apply NatTrans.ext; ext x s
        exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      rw [Preadditive.comp_sub, ← HomologicalComplex.homologyMap_comp,
        ← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
        ← SSet.cochainComplexMap_comp, hcol, sub_self]
  have hdiff_ne : diff z ≠ 0 := fun hdz ↦ by
    have : IsIso (L₀.homologyπ 0) := show IsIso (L₀.isoHomologyπ ((ComplexShape.up ℕ).prev 0) 0 rfl
      (L₀.shape _ 0 (by rw [ComplexShape.up_Rel]; omega))).hom from inferInstance
    have hn (i : Fin 2) : HomologicalComplex.homologyMap (SSet.cochainComplexMap
        (SSet.boundary.ι i)) 0 z = L₀.homologyπ 0 ((HomologicalComplex.cyclesMap
        (SSet.cochainComplexMap (SSet.boundary.ι i)) 0) cycα) := by
      change (LK.homologyπ 0 ≫ HomologicalComplex.homologyMap
        (SSet.cochainComplexMap (SSet.boundary.ι i)) 0) cycα = _
      rw [HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
    rw [show diff z = L₀.homologyπ 0 ((HomologicalComplex.cyclesMap (SSet.cochainComplexMap
      (SSet.boundary.ι 0)) 0) cycα - (HomologicalComplex.cyclesMap (SSet.cochainComplexMap
      (SSet.boundary.ι 1)) 0) cycα) from by dsimp [diff]; rw [map_sub, hn 0, hn 1, ← map_sub]]
      at hdz
    replace hdz := (ModuleCat.mono_iff_injective (L₀.homologyπ 0)).mp inferInstance
      (hdz.trans (L₀.homologyπ 0).hom.map_zero.symm)
    have hi : ((SSet.cochainComplexMap (SSet.boundary.ι 0)).f 0 : LK.X 0 ⟶ L₀.X 0) α -
        ((SSet.cochainComplexMap (SSet.boundary.ι 1)).f 0 : LK.X 0 ⟶ L₀.X 0) α = 0 := by
      have := congrArg (L₀.iCycles 0) hdz; rw [map_zero, map_sub] at this
      have h_i (i : Fin 2) : L₀.iCycles 0 ((HomologicalComplex.cyclesMap
          (SSet.cochainComplexMap (SSet.boundary.ι i)) 0) cycα) =
          (SSet.cochainComplexMap (SSet.boundary.ι i)).f 0 α := by
        rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, hcycα]
      rw [h_i 0, h_i 1] at this; exact this
    let α' : (K.chainComplex Z).X 0 ⟶ Z := α
    have hev : (cochainEv s₀ 0) ((SSet.chainComplexMap (SSet.boundary.ι 0) Z).f 0 ≫ α' -
        (SSet.chainComplexMap (SSet.boundary.ι 1) Z).f 0 ≫ α') pt0 = 0 := by
      have h0 := congrArg (fun w ↦ cochainEv s₀ 0 w pt0) hi
      have h0' : (cochainEv s₀ 0) (0 : L₀.X 0) pt0 = 0 := congrFun (cochainEv s₀ 0).map_zero _
      rw [h0'] at h0; exact h0
    rw [map_sub, Pi.sub_apply, TauCeti.cochainValuesEquiv_chainComplexMap,
      TauCeti.cochainValuesEquiv_chainComplexMap] at hev
    dsimp only [α', α, K] at hev; rw [LinearEquiv.apply_symm_apply] at hev
    change f₀ (v 0) - f₀ (v 1) = 0 at hev; simp [f₀, hv01.symm] at hev
  have hδz : SSet.mayerVietorisCochainδ Z ℤ Z TauCeti.SSet.S1.isPushout 0 1 rfl z ≠ 0 :=
    fun h0 ↦ by
      obtain ⟨w, hw⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (SSet.mayerVietorisCochain_exact₃ Z ℤ Z TauCeti.SSet.S1.isPushout 0 1 rfl) z).mp h0
      exact hdiff_ne (by rw [← hw, ← ModuleCat.comp_apply, hcomp_diff]; rfl)
  have hδne : SSet.mayerVietorisCochainδ Z ℤ Z TauCeti.SSet.S1.isPushout 0 1 rfl ≠ 0 :=
    fun h ↦ hδz (by simp [h])
  have hδne' : (SSet.shortExact_mayerVietorisCochainShortComplex Z ℤ Z
      TauCeti.SSet.S1.isPushout).δ 0 1 rfl ≠ 0 := by
    rw [← SSet.mayerVietorisCochainδ_def Z ℤ Z TauCeti.SSet.S1.isPushout 0 1 rfl]; exact hδne
  exact ⟨(⟨⟨z, 0, fun h ↦ hδz (by rw [h, map_zero])⟩⟩ : Nontrivial (LK.homology 0)), hδne,
    shortExactCohomologicalExactCouple_not_isCollapsedFrom_one_of_δ_ne_zero _ _ hδne',
    mayerVietorisExactCouple_isCollapsedFrom_two Z ℤ Z TauCeti.SSet.S1.isPushout⟩

end Witnesses

end PaperLib.AlgebraicTopology.MayerVietorisCouple
