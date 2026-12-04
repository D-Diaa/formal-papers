/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
public import TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ZModCoefficientSequence
public import PaperLib.Algebra.KTheory.Determinant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.Linear

/-!
# Odd-Prime Moore Smash Multiplication, Browder–Loday Products, and Cyclotomic Bott Elements

Following Browder (1978, §§1–3), Loday (1976, §2), and Soulé (1979, §I.2): (1) characterizes
`IsUnit (6 : ZMod (r ^ m)) ↔ 5 ≤ r` (sharp at `r = 2, 3`), builds Moore complexes, Puppe
exactness, `mooreComul`, odd-prime `mooreSmash`, and Künneth isomorphism; (2) constructs
`kroneckerGL` (`E_N × E_M → E_{NM}`) and finite-free `transferGL`; (3) defines bilinear
`browderProd` / `browderProdPlus` compatible with ring homs, reduction, and transfer; (4) builds
`bottElement` (`bottElementPlus`) with Bockstein lift, tower coherence, Galois equivariance,
`ZMod 11` ground witness, and sharpness over `ℤ` (`\label{sec:sct-blb-main}`).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open AlgebraicTopology Matrix TauCeti
open scoped BigOperators Kronecker

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrowderLodayBott

universe u v

/-! ### 1. Odd-Prime `r ≥ 5` Modular Arithmetic and Obstruction Sharpness -/

private lemma not_isUnit_prime_zmod_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    ¬ IsUnit (p : ZMod (p ^ m)) := fun h ↦ by
  have : NeZero (p ^ m) := ⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
  have := Nat.eq_one_of_dvd_one (((ZMod.isUnit_iff_coprime p (p ^ m)).mp h).gcd_eq_one ▸
    Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))); have := hp.two_le; omega

/-- Unit `2 ∈ (ZMod (r ^ m))ˣ` for prime `r ≥ 5` (`\label{prop:sct-blb-prime-units}`). -/
@[expose] def twoUnitZMod (r m : ℕ) [Fact r.Prime] (hr : 5 ≤ r) : (ZMod (r ^ m))ˣ :=
  ZMod.unitOfCoprime 2 ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
    have := (Fact.out : r.Prime).eq_one_or_self_of_dvd 2 h; omega).pow_right m)

/-- Unit `6 ∈ (ZMod (r ^ m))ˣ` for prime `r ≥ 5` (`\label{prop:sct-blb-prime-units}`). -/
@[expose] def sixUnitZMod (r m : ℕ) [Fact r.Prime] (hr : 5 ≤ r) : (ZMod (r ^ m))ˣ :=
  ZMod.unitOfCoprime 6 (by
    simpa only [show (6 : ℕ) = 2 * 3 by norm_num] using
      ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
        have := (Fact.out : r.Prime).eq_one_or_self_of_dvd 2 h; omega).pow_right m).mul_left
      ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h ↦ by
        have := (Fact.out : r.Prime).eq_one_or_self_of_dvd 3 h; omega).pow_right m))

/-- Sharpness at `r = 2`: `¬ IsUnit (2 : ZMod (2 ^ m))` (`\label{prop:sct-blb-prime-units}`). -/
theorem not_isUnit_two_zmod_pow_two {m : ℕ} (hm : 1 ≤ m) : ¬ IsUnit (2 : ZMod (2 ^ m)) :=
  not_isUnit_prime_zmod_pow Nat.prime_two hm

/-- Sharpness at `r = 3`: `¬ IsUnit (3 : ZMod (3 ^ m))` (`\label{prop:sct-blb-prime-units}`). -/
theorem not_isUnit_three_zmod_pow_three {m : ℕ} (hm : 1 ≤ m) : ¬ IsUnit (3 : ZMod (3 ^ m)) :=
  not_isUnit_prime_zmod_pow Nat.prime_three hm

/-- Characterization `IsUnit (6 : ZMod (r ^ m)) ↔ 5 ≤ r` (`\label{prop:sct-blb-prime-units}`). -/
theorem isUnit_six_zmod_pow_iff_five_le {r m : ℕ} [Fact r.Prime] (hm : 1 ≤ m) :
    IsUnit (6 : ZMod (r ^ m)) ↔ 5 ≤ r := by
  have hp : r.Prime := Fact.out; have : NeZero (r ^ m) := ⟨Nat.ne_of_gt (pow_pos hp.pos m)⟩
  refine ⟨fun h6 ↦ ?_, fun hr ↦ ⟨sixUnitZMod r m hr, by simp [sixUnitZMod]⟩⟩
  by_contra hlt; have hr23 : r = 2 ∨ r = 3 := by
    have := hp.two_le; have : r ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide); omega
  change IsUnit ((6 : ℕ) : ZMod (r ^ m)) at h6; rw [ZMod.isUnit_iff_coprime] at h6
  rcases hr23 with rfl | rfl <;> (have := Nat.eq_one_of_dvd_one (h6.gcd_eq_one ▸
    Nat.dvd_gcd (by decide) (dvd_pow_self _ (Nat.ne_of_gt hm))); omega)

/-! ### 2. Moore Complexes, Puppe Cofiber Sequence, `mooreComul`, and Odd-Prime `mooreSmash` -/

/-- Degree-`k` term of `mooreComplex R n p` (`\label{def:sct-blb-moore-complex}`). -/
abbrev mooreObj (R : Type) [CommRing R] (p k : ℕ) : ModuleCat.{0} R :=
  if k = p then ModuleCat.of R R else if k = p + 1 then ModuleCat.of R R else ModuleCat.of R PUnit

/-- Reduced cellular chain complex of `S^p` over `R` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def sphereComplex (R : Type) [CommRing R] (p : ℕ) : ChainComplex (ModuleCat.{0} R) ℕ where
  X k := if k = p then ModuleCat.of R R else ModuleCat.of R PUnit
  d _ _ := 0; shape _ _ _ := rfl; d_comp_d' _ _ _ _ _ := zero_comp

/-- Reduced cellular chain complex `C̃_*(P^{p+1}(n); R)` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def mooreComplex (R : Type) [CommRing R] (n : R) (p : ℕ) :
    ChainComplex (ModuleCat.{0} R) ℕ where
  X := mooreObj R p
  d i j := if h1 : i = p + 1 then if h2 : j = p then
      (eqToIso (show mooreObj R p i = ModuleCat.of R R by simp [mooreObj, h1])).hom ≫ (n • 𝟙 _) ≫
      (eqToIso (show mooreObj R p j = ModuleCat.of R R by simp [mooreObj, h2])).inv else 0 else 0
  shape i j hrel := by split_ifs <;> first | exact absurd (show j + 1 = i by omega) hrel | rfl
  d_comp_d' _ _ _ _ _ := by split_ifs <;> first | omega | simp only [comp_zero, zero_comp]

/-- Isomorphism `(sphereComplex R p).X k ≅ R` for `k = p` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def sphereObjIso {R : Type} [CommRing R] {p k : ℕ} (hk : k = p) :
    (sphereComplex R p).X k ≅ ModuleCat.of R R := eqToIso (by simp [sphereComplex, hk])

/-- Isomorphism `(mooreComplex R n p).X k ≅ R` for `k = p` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def mooreBotIso {R : Type} [CommRing R] {n : R} {p k : ℕ} (hk : k = p) :
    (mooreComplex R n p).X k ≅ ModuleCat.of R R := eqToIso (by simp [mooreComplex, mooreObj, hk])

/-- Top-degree isomorphism `(mooreComplex R n p).X k ≅ R` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def mooreTopIso {R : Type} [CommRing R] {n : R} {p k : ℕ} (hk : k = p + 1) :
    (mooreComplex R n p).X k ≅ ModuleCat.of R R := eqToIso (by simp [mooreComplex, mooreObj, hk])

/-- Top differential of `mooreComplex` equals `n • 𝟙 R` (`\label{def:sct-blb-moore-complex}`). -/
theorem mooreComplex_d_top (R : Type) [CommRing R] (n : R) (p : ℕ) :
    (mooreTopIso (R := R) (n := n) (p := p) rfl).inv ≫ (mooreComplex R n p).d (p + 1) p ≫
      (mooreBotIso (R := R) (n := n) (p := p) rfl).hom = n • 𝟙 (ModuleCat.of R R) := by
  have hd : (mooreComplex R n p).d (p + 1) p = (mooreTopIso (R := R) (n := n) (p := p) rfl).hom ≫
      (n • 𝟙 (ModuleCat.of R R)) ≫ (mooreBotIso (R := R) (n := n) (p := p) rfl).inv := by
    simp only [mooreComplex, mooreTopIso, mooreBotIso, ↓reduceDIte]
  rw [hd, ← Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma mooreComplex_d_eq_zero {R : Type} [CommRing R] {n : R} {p i j : ℕ}
    (h : i ≠ p + 1 ∨ j ≠ p) : (mooreComplex R n p).d i j = 0 := by
  rcases h with hi | hj <;> (simp [mooreComplex, ‹_›]; rfl)

/-- Bottom sphere inclusion `S^p ⟶ P^{p+1}(n)` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def mooreIncl (R : Type) [CommRing R] (n : R) (p : ℕ) :
    sphereComplex R p ⟶ mooreComplex R n p where
  f k := if hk : k = p then (sphereObjIso hk).hom ≫ (mooreBotIso (n := n) hk).inv else 0
  comm' i j _ := by
    rw [show (sphereComplex R p).d i j = 0 from rfl, zero_comp]; by_cases hi : i = p
    · rw [mooreComplex_d_eq_zero (Or.inl (by omega)), comp_zero]
    · simp only [hi, ↓reduceDIte, zero_comp]

/-- Top sphere collapse `P^{p+1}(n) ⟶ S^{p+1}` (`\label{def:sct-blb-moore-complex}`). -/
@[expose] def mooreQuot (R : Type) [CommRing R] (n : R) (p : ℕ) :
    mooreComplex R n p ⟶ sphereComplex R (p + 1) where
  f k := if hk : k = p + 1 then (mooreTopIso (n := n) hk).hom ≫ (sphereObjIso hk).inv else 0
  comm' i j hrel := by
    rw [show (sphereComplex R (p + 1)).d i j = 0 from rfl, comp_zero]; symm; by_cases hj : j = p + 1
    · have : j + 1 = i := hrel; rw [mooreComplex_d_eq_zero (Or.inl (by omega)), zero_comp]
    · simp only [hj, ↓reduceDIte, comp_zero]

/-- Puppe cofiber short complex `S^p ⟶ P^{p+1}(n) ⟶ S^{p+1}` (`\label{thm:sct-blb-puppe-comul}`). -/
@[expose] def moorePuppeShortComplex (R : Type) [CommRing R] (n : R) (p : ℕ) :
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (mooreIncl R n p) (mooreQuot R n p) (HomologicalComplex.hom_ext _ _ fun k ↦ by
    change (mooreIncl R n p).f k ≫ (mooreQuot R n p).f k = 0
    by_cases hk : k = p <;> simp [mooreIncl, mooreQuot, hk])

/-- **Puppe exactness** `0 → S^p → P^{p+1}(n) → S^{p+1} → 0` (`\label{thm:sct-blb-puppe-comul}`). -/
theorem moorePuppe_shortExact (R : Type) [CommRing R] (n : R) (p : ℕ) :
    (moorePuppeShortComplex R n p).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k ↦ by
    dsimp only [moorePuppeShortComplex, ShortComplex.map, ShortComplex.mk, eval_obj, eval_map]
    have : IsIso ((mooreIncl R n p).f p) := by simp only [mooreIncl, ↓reduceDIte]; infer_instance
    have : IsIso ((mooreQuot R n p).f (p + 1)) := by
      simp only [mooreQuot, ↓reduceDIte]; infer_instance
    have hsubS (q : ℕ) (h : k ≠ q) : Subsingleton ((sphereComplex R q).X k) :=
      (show (sphereComplex R q).X k = ModuleCat.of R PUnit by simp [sphereComplex, h]) ▸
        inferInstance
    refine ModuleCat.shortComplex_shortExact _ (fun x ↦ ?_) ?_ ?_
    · by_cases hk1 : k = p
      · subst k; exact ⟨fun _ ↦ (ModuleCat.epi_iff_surjective _).mp inferInstance x,
          fun _ ↦ by simp [mooreQuot]⟩
      · by_cases hk2 : k = p + 1
        · subst k; have hf0 : ∀ y, ((mooreIncl R n p).f (p + 1)).hom y = 0 := fun _ ↦ by
            simp [mooreIncl]
          exact ⟨fun hx ↦ ⟨0, by rw [hf0, (ModuleCat.mono_iff_injective
            ((mooreQuot R n p).f (p + 1))).mp inferInstance (hx.trans (map_zero _).symm)]⟩,
            by rintro ⟨_, rfl⟩; rw [hf0, map_zero]⟩
        · have : Subsingleton ((mooreComplex R n p).X k) := (show (mooreComplex R n p).X k =
            ModuleCat.of R PUnit by simp [mooreComplex, mooreObj, hk1, hk2]) ▸ inferInstance
          exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
            fun _ ↦ @Subsingleton.elim _ (hsubS (p + 1) hk2) _ _⟩
    · by_cases hk1 : k = p
      · subst k; exact (ModuleCat.mono_iff_injective ((mooreIncl R n p).f p)).mp inferInstance
      · exact fun _ _ _ ↦ @Subsingleton.elim _ (hsubS p hk1) _ _
    · by_cases hk2 : k = p + 1
      · subst k; exact (ModuleCat.epi_iff_surjective ((mooreQuot R n p).f (p + 1))).mp inferInstance
      · exact fun _ ↦ ⟨0, @Subsingleton.elim _ (hsubS (p + 1) hk2) _ _⟩

private lemma mooreTensor_d_zero_left {R : Type} [CommRing R] (n : R) (q k : ℕ) (hk : k = q) :
    ιTensorObj (mooreComplex R n 0) (mooreComplex R n q) 0 (q + 1) (k + 1) (by omega) ≫
      (HomologicalComplex.tensorObj (mooreComplex R n 0) (mooreComplex R n q)).d (k + 1) k =
      ((-1 : ℤ) ^ 0) • (((mooreComplex R n 0).X 0 ◁ (mooreComplex R n q).d (q + 1) q) ≫
        ιTensorObj (mooreComplex R n 0) (mooreComplex R n q) 0 q k (by omega)) := by
  subst hk; rw [mapBifunctor.d_eq, Preadditive.comp_add, _root_.ChainComplex.ιTensorObj_D₁_zero,
    _root_.ChainComplex.ιTensorObj_D₂_succ, zero_add]

/-- **Moore comultiplication** on Moore complexes (`\label{thm:sct-blb-puppe-comul}`). -/
@[expose] def mooreComul (R : Type) [CommRing R] (n : R) (p q : ℕ) :
    mooreComplex R n (p + q + 1) ⟶
      HomologicalComplex.tensorObj (mooreComplex R n p) (mooreComplex R n q) where
  f k :=
    let P := mooreComplex R n p; let Q := mooreComplex R n q
    if hk1 : k = p + q + 1 then (mooreBotIso hk1).hom ≫
      (((λ_ _).inv ≫ ((mooreBotIso rfl).inv ⊗ₘ (mooreTopIso rfl).inv) ≫
          ιTensorObj P Q p (q + 1) k (by omega)) +
       ((-1 : ℤ) ^ (p + 1)) • ((λ_ _).inv ≫ ((mooreTopIso rfl).inv ⊗ₘ (mooreBotIso rfl).inv) ≫
          ιTensorObj P Q (p + 1) q k (by omega)))
    else if hk2 : k = p + q + 2 then (mooreTopIso hk2).hom ≫ (λ_ _).inv ≫
      ((mooreTopIso rfl).inv ⊗ₘ (mooreTopIso rfl).inv) ≫
        ιTensorObj P Q (p + 1) (q + 1) k (by omega)
    else 0
  comm' i j hrel := by
    let P := mooreComplex R n p; let Q := mooreComplex R n q; have hij : j + 1 = i := hrel
    have hda (a : ℕ) : (mooreTopIso (R := R) (n := n) (p := a) rfl).inv ≫
        (mooreComplex R n a).d (a + 1) a = (n • 𝟙 _) ≫ (mooreBotIso (n := n) (p := a) rfl).inv :=
      (Iso.eq_comp_inv _).mpr (by simpa [Category.assoc] using mooreComplex_d_top R n a)
    have hL {X : ModuleCat.{0} R} (a : ℕ) (f : ModuleCat.of R R ⟶ X) :
        (f ⊗ₘ (mooreTopIso (n := n) (p := a) rfl).inv) ≫ (X ◁ (mooreComplex R n a).d (a + 1) a) =
        n • (f ⊗ₘ (mooreBotIso (n := n) (p := a) rfl).inv) := by
      rw [tensorHom_comp_whiskerLeft, hda a, Linear.smul_comp, tensorHom_def,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def, Category.id_comp]
    have hR {Y : ModuleCat.{0} R} (a : ℕ) (g : ModuleCat.of R R ⟶ Y) :
        ((mooreTopIso (n := n) (p := a) rfl).inv ⊗ₘ g) ≫ ((mooreComplex R n a).d (a + 1) a ▷ Y) =
        n • ((mooreBotIso (n := n) (p := a) rfl).inv ⊗ₘ g) := by
      rw [tensorHom_comp_whiskerRight, hda a, Linear.smul_comp, tensorHom_def,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def, Category.id_comp]
    by_cases hi : i = p + q + 2
    · subst hij; obtain rfl : j = p + q + 1 := by omega
      simp only [show ¬ (p + q + 1 + 1 = p + q + 1) by omega,
        show p + q + 1 + 1 = p + q + 2 from rfl, ↓reduceDIte, Category.assoc]
      rw [← Category.assoc ((mooreComplex R n (p + q + 1)).d _ _),
        (Iso.inv_comp_eq _).mp (mooreComplex_d_top R n (p + q + 1)),
        Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
        _root_.ChainComplex.ιTensorObj_D₁_succ, _root_.ChainComplex.ιTensorObj_D₂_succ,
        Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_zsmul, Linear.comp_smul,
        Linear.smul_comp, Category.id_comp, smul_add]
      congr 1; congr 1
      · rw [← Category.assoc ((mooreTopIso rfl).inv ⊗ₘ _), hR p, Linear.smul_comp, Linear.comp_smul]
      · rw [← Category.assoc ((mooreTopIso rfl).inv ⊗ₘ _), hL q, Linear.smul_comp, Linear.comp_smul,
          smul_comm]
    · rw [mooreComplex_d_eq_zero (Or.inl hi), zero_comp]; by_cases hi1 : i = p + q + 1
      · subst hij; obtain rfl : j = p + q := by omega
        simp only [↓reduceDIte]
        have h1 : ιTensorObj P Q p (q + 1) (p + q + 1) (by omega) ≫
            (HomologicalComplex.tensorObj P Q).d (p + q + 1) (p + q) =
            ((-1 : ℤ) ^ p) • ((P.X p ◁ Q.d (q + 1) q) ≫ ιTensorObj P Q p q (p + q) rfl) := by
          rcases p with _ | p'
          · exact mooreTensor_d_zero_left n q (0 + q) (Nat.zero_add q)
          · rw [mapBifunctor.d_eq, Preadditive.comp_add, _root_.ChainComplex.ιTensorObj_D₁_succ,
              _root_.ChainComplex.ιTensorObj_D₂_succ, mooreComplex_d_eq_zero (R := R) (n := n)
                (p := p' + 1) (i := p' + 1) (j := p') (Or.inl (by omega)),
              MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_add]
        have h2 : ιTensorObj P Q (p + 1) q (p + q + 1) (by omega) ≫
            (HomologicalComplex.tensorObj P Q).d (p + q + 1) (p + q) =
            (P.d (p + 1) p ▷ Q.X q) ≫ ιTensorObj P Q p q (p + q) rfl := by
          rcases q with _ | q'
          · simp only [Nat.add_zero]; rw [mapBifunctor.d_eq, Preadditive.comp_add,
              _root_.ChainComplex.ιTensorObj_D₁_succ, _root_.ChainComplex.ιTensorObj_D₂_zero,
              add_zero]
          · rw [mapBifunctor.d_eq, Preadditive.comp_add, _root_.ChainComplex.ιTensorObj_D₁_succ,
              _root_.ChainComplex.ιTensorObj_D₂_succ, mooreComplex_d_eq_zero (R := R) (n := n)
                (p := q' + 1) (i := q' + 1) (j := q') (Or.inl (by omega)),
              MonoidalPreadditive.whiskerLeft_zero, zero_comp, smul_zero, add_zero]
        rw [Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
          Category.assoc, Category.assoc, Category.assoc, h1, h2, Preadditive.comp_zsmul,
          Preadditive.comp_zsmul, ← Category.assoc ((mooreBotIso rfl).inv ⊗ₘ (mooreTopIso rfl).inv),
          hL q, ← Category.assoc ((mooreTopIso rfl).inv ⊗ₘ (mooreBotIso rfl).inv), hR p,
          Linear.smul_comp, Linear.comp_smul, smul_comm ((-1 : ℤ) ^ p) n,
          smul_comm ((-1 : ℤ) ^ (p + 1)) n, ← smul_add, ← add_smul,
          show (-1 : ℤ) ^ p + (-1 : ℤ) ^ (p + 1) = 0 by rw [pow_succ]; ring,
          zero_smul, smul_zero, comp_zero]
      · simp [hi1, hi]

/-- Mod-`r^m` Moore chain complex `C̃_*(P^{p+1}(r^m); ℤ/r^m)` (`\label{def:sct-blb-moore-mod}`). -/
abbrev mooreModComplex (r m p : ℕ) : ChainComplex (ModuleCat.{0} (ZMod (r ^ m))) ℕ :=
  mooreComplex (ZMod (r ^ m)) 0 p

private lemma mooreModComplex_d (r m p i j : ℕ) : (mooreModComplex r m p).d i j = 0 := by
  simp [mooreModComplex, mooreComplex]; rfl

/-- **Odd-prime (`r ≥ 5`) Moore smash multiplication** (`\label{thm:sct-blb-moore-smash}`). -/
@[expose] def mooreSmash (r m p q : ℕ) [Fact r.Prime] (hr : 5 ≤ r) :
    HomologicalComplex.tensorObj (mooreModComplex r m p) (mooreModComplex r m q) ⟶
      mooreModComplex r m (p + q + 1) where
  f k :=
    let R := ZMod (r ^ m); let lam := (λ_ (ModuleCat.of R R)).hom
    HomologicalComplex.mapBifunctorDesc (K₁ := mooreModComplex r m p) (K₂ := mooreModComplex r m q)
      (F := curriedTensor (ModuleCat.{0} R)) (c := ComplexShape.down ℕ)
      (A := (mooreModComplex r m (p + q + 1)).X k) (j := k) fun a b' (hab : a + b' = k) ↦
        if ht : a = p + 1 ∧ b' = q + 1 then
          ((mooreTopIso ht.1).hom ⊗ₘ (mooreTopIso ht.2).hom) ≫ lam ≫ (mooreTopIso (by omega)).inv
        else if hl : a = p ∧ b' = q + 1 then ((twoUnitZMod r m hr).inv : R) •
          (((mooreBotIso hl.1).hom ⊗ₘ (mooreTopIso hl.2).hom) ≫ lam ≫ (mooreBotIso (by omega)).inv)
        else if hr' : a = p + 1 ∧ b' = q then ((-1 : R) ^ (p + 1) * (twoUnitZMod r m hr).inv) •
          (((mooreTopIso hr'.1).hom ⊗ₘ (mooreBotIso hr'.2).hom) ≫ lam ≫
            (mooreBotIso (by omega)).inv) else 0
  comm' i j _ := by
    have hd : (HomologicalComplex.tensorObj (mooreModComplex r m p)
        (mooreModComplex r m q)).d i j = 0 := mapBifunctor.hom_ext fun a b _ ↦ by
      rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, comp_zero]
      rw [if h₁ : (ComplexShape.down ℕ).Rel a ((ComplexShape.down ℕ).next a) then
            by simp [mapBifunctor.d₁_eq' _ _ _ _ h₁, mooreModComplex_d]
          else mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h₁,
          if h₂ : (ComplexShape.down ℕ).Rel b ((ComplexShape.down ℕ).next b) then
            by simp [mapBifunctor.d₂_eq' _ _ _ _ _ h₂, mooreModComplex_d]
          else mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h₂, add_zero]
    rw [hd, mooreModComplex_d, comp_zero, zero_comp]

/-- **Moore smash retraction** `mooreComul ≫ mooreSmash = 𝟙` (`\label{thm:sct-blb-moore-smash}`). -/
theorem mooreComul_comp_mooreSmash (r m p q : ℕ) [Fact r.Prime] (hr : 5 ≤ r) :
    mooreComul (ZMod (r ^ m)) 0 p q ≫ mooreSmash r m p q hr =
      𝟙 (mooreModComplex r m (p + q + 1)) := HomologicalComplex.hom_ext _ _ fun k ↦ by
  let P := mooreModComplex r m p; let Q := mooreModComplex r m q
  have hinv : ((twoUnitZMod r m hr).inv : ZMod (r ^ m)) + (twoUnitZMod r m hr).inv = 1 := by
    rw [← two_mul, mul_comm]; simp [twoUnitZMod]
  change (mooreComul (ZMod (r ^ m)) 0 p q).f k ≫ (mooreSmash r m p q hr).f k = 𝟙 _
  by_cases hk1 : k = p + q + 1
  · subst k; simp only [mooreComul, mooreSmash, ↓reduceDIte, Preadditive.comp_add,
      Preadditive.add_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
    change (mooreBotIso rfl).hom ≫ ((λ_ _).inv ≫ ((mooreBotIso rfl).inv ⊗ₘ (mooreTopIso rfl).inv) ≫
        (P.ιMapBifunctor Q (curriedTensor _) (ComplexShape.down ℕ) p (q + 1) (p + q + 1)
          (show p + (q + 1) = p + q + 1 by omega) ≫ mapBifunctorDesc _) +
      ((-1 : ℤ) ^ (p + 1)) • ((λ_ _).inv ≫ ((mooreTopIso rfl).inv ⊗ₘ (mooreBotIso rfl).inv) ≫
        (P.ιMapBifunctor Q (curriedTensor _) (ComplexShape.down ℕ) (p + 1) q (p + q + 1)
          (show (p + 1) + q = p + q + 1 by omega) ≫ mapBifunctorDesc _))) = _
    rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc]
    have hne : p ≠ p + 1 ∧ q ≠ q + 1 ∧ p + 1 ≠ p := by omega
    simp only [hne.1, hne.2.1, hne.2.2, and_false, false_and, and_self, ↓reduceDIte,
      Linear.comp_smul, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp, Iso.inv_hom_id_assoc]
    rw [← Int.cast_smul_eq_zsmul (ZMod (r ^ m)), smul_smul,
      show (((-1 : ℤ) ^ (p + 1) : ℤ) : ZMod (r ^ m)) * ((-1 : ZMod (r ^ m)) ^ (p + 1) *
        (twoUnitZMod r m hr).inv) = (twoUnitZMod r m hr).inv by
        push_cast; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp,
      ← add_smul, hinv, one_smul, Iso.hom_inv_id]
  · by_cases hk2 : k = p + q + 2
    · subst k; simp only [mooreComul, mooreSmash, hk1, ↓reduceDIte, Category.assoc]
      change (mooreTopIso rfl).hom ≫ (λ_ _).inv ≫ ((mooreTopIso rfl).inv ⊗ₘ (mooreTopIso rfl).inv) ≫
        (P.ιMapBifunctor Q (curriedTensor _) (ComplexShape.down ℕ) (p + 1) (q + 1) (p + q + 2)
          (show (p + 1) + (q + 1) = p + q + 2 by omega) ≫ mapBifunctorDesc _) = _
      rw [HomologicalComplex.ι_mapBifunctorDesc]
      simp only [and_self, ↓reduceDIte, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
        id_tensorHom_id, Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    · exact ((show (mooreModComplex r m (p + q + 1)).X k = ModuleCat.of (ZMod (r ^ m)) PUnit by
        simp [mooreModComplex, mooreComplex, mooreObj, hk1, hk2]) ▸
        ModuleCat.isZero_of_subsingleton (ModuleCat.of (ZMod (r ^ m)) PUnit)).eq_of_src _ _

/-- **Künneth isomorphism** on `P^{p+1}(r^m) ⊗ P^{q+1}(r^m)` (`\label{thm:sct-blb-moore-smash}`). -/
theorem isIso_homologyKunneth_mooreModComplex (r m p q n : ℕ) :
    IsIso (HomologicalComplex.homologyKunneth (mooreModComplex r m p) (mooreModComplex r m q) n) :=
  HomologicalComplex.isIso_homologyKunneth_of_d_eq_zero n
    (mooreModComplex_d r m p) (mooreModComplex_d r m q)

/-! ### 3. Kronecker Matrix Tensor Product, Elementary Preservation, and Transfer on `GL_N(R)` -/

/-- Entrywise pushforward `GL (Fin N) R →* GL (Fin N) S` (`\label{def:sct-blb-kronecker}`). -/
@[expose] def mapGL {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ) :
    GL (Fin N) R →* GL (Fin N) S := Units.map (φ.mapMatrix (m := Fin N)).toMonoidHom

/-- Entry evaluation of `mapGL` (`\label{def:sct-blb-kronecker}`). -/
@[simp] theorem coe_mapGL_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    (N : ℕ) (A : GL (Fin N) R) (i j : Fin N) :
    (mapGL φ N A : Matrix (Fin N) (Fin N) S) i j = φ ((A : Matrix (Fin N) (Fin N) R) i j) := rfl

/-- **Kronecker product** `GL_N(R) × GL_M(R) →* GL_{NM}(R)` (`\label{def:sct-blb-kronecker}`). -/
@[expose] def kroneckerGL (R : Type u) [CommRing R] (N M : ℕ) :
    GL (Fin N) R × GL (Fin M) R →* GL (Fin (N * M)) R where
  toFun p := finProdFinEquiv.reindexGL R
    { val := (p.1 : Matrix (Fin N) (Fin N) R) ⊗ₖ (p.2 : Matrix (Fin M) (Fin M) R)
      inv := ((p.1⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) ⊗ₖ
        ((p.2⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R)
      val_inv := by rw [← Matrix.mul_kronecker_mul, Units.mul_inv, Units.mul_inv]; simp
      inv_val := by rw [← Matrix.mul_kronecker_mul, Units.inv_mul, Units.inv_mul]; simp }
  map_one' := Units.ext (by simp [Equiv.coe_reindexGL])
  map_mul' _ _ := by rw [← map_mul]; congr 1; exact Units.ext (Matrix.mul_kronecker_mul ..)

/-- Entry formula for `kroneckerGL` (`\label{def:sct-blb-kronecker}`). -/
@[simp] theorem coe_kroneckerGL_apply (R : Type u) [CommRing R] (N M : ℕ) (A : GL (Fin N) R)
    (B : GL (Fin M) R) (i j : Fin N) (k l : Fin M) :
    (kroneckerGL R N M (A, B) : Matrix (Fin (N * M)) (Fin (N * M)) R)
        (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      (A : Matrix (Fin N) (Fin N) R) i j * (B : Matrix (Fin M) (Fin M) R) k l := by
  simp [kroneckerGL]

/-- **Determinant**: `det (A ⊗ B) = det(A)^M * det(B)^N` (`\label{thm:sct-blb-kronecker-elem}`). -/
theorem det_kroneckerGL (R : Type u) [CommRing R] (N M : ℕ) (A : GL (Fin N) R) (B : GL (Fin M) R) :
    GeneralLinearGroup.det (kroneckerGL R N M (A, B)) =
      (GeneralLinearGroup.det A) ^ M * (GeneralLinearGroup.det B) ^ N :=
  Units.ext (by simp [kroneckerGL, Matrix.det_kronecker])

/-- Ring-homomorphism naturality of `kroneckerGL` (`\label{thm:sct-blb-kronecker-elem}`). -/
theorem mapGL_kroneckerGL {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    (N M : ℕ) (A : GL (Fin N) R) (B : GL (Fin M) R) :
    mapGL φ (N * M) (kroneckerGL R N M (A, B)) =
      kroneckerGL S N M (mapGL φ N A, mapGL φ M B) := Units.ext (Matrix.ext fun a b ↦ by
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b; simp [map_mul])

/-- Strict associativity of `kroneckerGL` (`\label{thm:sct-blb-kronecker-elem}`). -/
theorem kroneckerGL_assoc (R : Type u) [CommRing R] (N M K : ℕ) (A : GL (Fin N) R)
    (B : GL (Fin M) R) (C : GL (Fin K) R) :
    (finCongr (Nat.mul_assoc N M K)).reindexGL R
        (kroneckerGL R (N * M) K (kroneckerGL R N M (A, B), C)) =
      kroneckerGL R N (M * K) (A, kroneckerGL R M K (B, C)) := Units.ext (Matrix.ext fun a b ↦ by
  obtain ⟨⟨i, jk⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective jk
  obtain ⟨⟨i', jk'⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨j', k'⟩, rfl⟩ := finProdFinEquiv.surjective jk'
  have hidx (x : Fin N) (y : Fin M) (z : Fin K) :
      (finCongr (Nat.mul_assoc N M K)).symm (finProdFinEquiv (x, finProdFinEquiv (y, z))) =
        finProdFinEquiv (finProdFinEquiv (x, y), z) := Fin.ext (by
    change (z.1 + K * y.1) + (M * K) * x.1 = z.1 + K * (y.1 + M * x.1); ring)
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, hidx, coe_kroneckerGL_apply, mul_assoc])

private theorem mem_elementarySubgroup_of_one_add_univ_sum {α ι R : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] [CommRing R] (row col : ι → α) (c : ι → R)
    (hdisj : ∀ x y, row x ≠ col y) {g : GL α R} (hg : ∀ p q, (g : Matrix α α R) p q =
      (1 : Matrix α α R) p q + ∑ x : ι, Matrix.single (row x) (col x) (c x) p q) :
    g ∈ TauCeti.elementarySubgroup α R := by
  classical
  have hprod (m : List ι) : (((m.map fun x ↦ TauCeti.transvectionUnit (hdisj x x) (c x)).prod :
      GL α R) : Matrix α α R) = 1 + (m.map fun x ↦ Matrix.single (row x) (col x) (c x)).sum := by
    induction m with | nil => simp | cons a t ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ih, List.map_cons, List.sum_cons,
        TauCeti.coe_transvectionUnit_eq_one_add_single, add_mul, one_mul, mul_add, mul_one]
      have hz : Matrix.single (row a) (col a) (c a) *
          (t.map fun x ↦ Matrix.single (row x) (col x) (c x)).sum = 0 := by
        clear ih; induction t with | nil => simp | cons b t' ih' =>
          rw [List.map_cons, List.sum_cons, mul_add, ih', add_zero,
            Matrix.single_mul_single_of_ne (c a) (row a) (col a) (row b) (hdisj b a).symm (c b)]
      rw [hz, add_zero, add_assoc, add_comm (List.map _ _).sum]
  have hlist (l : List ι) (f : ι → Matrix α α R) (p q : α) : (l.map f).sum p q =
      (l.map fun x ↦ f x p q).sum := by induction l with | nil => simp | cons _ _ ih => simp [ih]
  rw [show g = ((Finset.univ.toList).map fun x ↦ TauCeti.transvectionUnit (hdisj x x) (c x)).prod
      from Units.ext (Matrix.ext fun p q ↦ by rw [hprod, Matrix.add_apply, hlist _ _ p q,
        ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, hg p q])]
  exact Subgroup.list_prod_mem _ fun _ hu ↦ let ⟨x, _, hx⟩ := List.mem_map.mp hu
    hx ▸ TauCeti.transvectionUnit_mem_elementarySubgroup (hdisj x x) (c x)

private lemma sum_ite_eq_unique {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (P : ι → Prop) [DecidablePred P] (Q : Prop) [Decidable Q] (x₀ : ι) (f : ι → M)
    (hiff : ∀ x, P x ↔ Q ∧ x = x₀) :
    (∑ x : ι, if P x then f x else 0) = if Q then f x₀ else 0 := by
  by_cases hQ : Q
  · rw [Finset.sum_eq_single x₀ (fun x _ h ↦ by simp [show ¬ P x from fun p ↦ h ((hiff x).mp p).2])
      (fun hm ↦ absurd (Finset.mem_univ x₀) hm)]; simp [(hiff x₀).mpr ⟨hQ, rfl⟩, hQ]
  · simp only [hQ, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [show ¬ P x from fun h ↦ hQ ((hiff x).mp h).1]

private lemma reindexGL_mem_elementarySubgroup {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] (e : α ≃ β) {g : GL α R}
    (hg : g ∈ TauCeti.elementarySubgroup α R) :
    e.reindexGL R g ∈ TauCeti.elementarySubgroup β R :=
  (TauCeti.elementarySubgroup_le_iff (H := (TauCeti.elementarySubgroup β R).comap
    (e.reindexGL R).toMonoidHom).mpr fun i j hij a ↦ by
    change e.reindexGL R (TauCeti.transvectionUnit hij a) ∈ TauCeti.elementarySubgroup β R
    convert TauCeti.transvectionUnit_mem_elementarySubgroup (e.injective.ne hij) a using 1
    apply Units.ext; ext p q; obtain ⟨p', rfl⟩ := e.surjective p; obtain ⟨q', rfl⟩ := e.surjective q
    simp [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply]) hg

/-- **Elementary preservation**: `E_N × E_M → E_{NM}` (`\label{thm:sct-blb-kronecker-elem}`). -/
theorem kroneckerGL_mem_elementarySubgroup (R : Type u) [CommRing R] (N M : ℕ)
    {A : GL (Fin N) R} {B : GL (Fin M) R} (hA : A ∈ TauCeti.elementarySubgroup (Fin N) R)
    (hB : B ∈ TauCeti.elementarySubgroup (Fin M) R) :
    kroneckerGL R N M (A, B) ∈ TauCeti.elementarySubgroup (Fin (N * M)) R := by
  have hleft {N M : ℕ} {A : GL (Fin N) R} (hA : A ∈ TauCeti.elementarySubgroup (Fin N) R) :
      kroneckerGL R N M (A, 1) ∈ TauCeti.elementarySubgroup (Fin (N * M)) R :=
    (TauCeti.elementarySubgroup_le_iff (H := (TauCeti.elementarySubgroup (Fin (N * M)) R).comap
      ((kroneckerGL R N M).comp (MonoidHom.inl _ _))).mpr fun i j hij a ↦
      mem_elementarySubgroup_of_one_add_univ_sum (ι := Fin M)
        (fun k ↦ finProdFinEquiv (i, k)) (fun k ↦ finProdFinEquiv (j, k)) (fun _ ↦ a)
        (fun _ _ h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h))) fun p q ↦ by
        obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective p
        obtain ⟨⟨j', l'⟩, rfl⟩ := finProdFinEquiv.surjective q
        simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, coe_kroneckerGL_apply,
          TauCeti.coe_transvectionUnit_eq_one_add_single, Units.val_one, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
        rw [sum_ite_eq_unique _ ((i = i' ∧ j = j') ∧ k' = l') k' (fun _ ↦ a)
          (fun x ↦ ⟨fun h ↦ ⟨⟨⟨h.1.1, h.2.1⟩, h.1.2.symm.trans h.2.2⟩, h.1.2⟩,
            by rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; simp⟩)]
        by_cases hkl : k' = l' <;> by_cases hij' : i' = j' <;> by_cases hm : i = i' ∧ j = j' <;>
          simp_all) hA
  have hright : kroneckerGL R N M (1, B) ∈ TauCeti.elementarySubgroup (Fin (N * M)) R := by
    let e := finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin M) (Fin N)).trans finProdFinEquiv)
    exact (show e.reindexGL R (kroneckerGL R M N (B, 1)) = kroneckerGL R N M (1, B) from
      Units.ext (Matrix.ext fun p q ↦ by
        obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
        obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective q
        simp [e, Equiv.coe_reindexGL, mul_comm])) ▸ reindexGL_mem_elementarySubgroup e (hleft hB)
  rw [show (A, B) = (A, 1) * (1, B) from Prod.ext (mul_one A).symm (one_mul B).symm, map_mul]
  exact mul_mem (hleft hA) hright

/-- Subgroup form `E_N × E_M ≤ kroneckerGL⁻¹(E_{NM})` (`\label{thm:sct-blb-kronecker-elem}`). -/
theorem prod_elementarySubgroup_le_comap_kroneckerGL (R : Type u) [CommRing R] (N M : ℕ) :
    (TauCeti.elementarySubgroup (Fin N) R).prod (TauCeti.elementarySubgroup (Fin M) R) ≤
      (TauCeti.elementarySubgroup (Fin (N * M)) R).comap (kroneckerGL R N M) :=
  fun _ hp ↦ kroneckerGL_mem_elementarySubgroup R N M hp.1 hp.2

/-- Block-matrix ring homomorphism `M_N(S) →+* M_{dN}(R)` (`\label{def:sct-blb-transfer}`). -/
@[expose] def transferMatrixRingHom {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (N : ℕ) :
    Matrix (Fin N) (Fin N) S →+* Matrix (Fin (d * N)) (Fin (d * N)) R where
  toFun A := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q : Fin d × Fin N ↦ Algebra.leftMulMatrix b (A p.2 q.2) p.1 q.1)
  map_one' := Matrix.ext fun p q ↦ by
    obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, Matrix.one_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    by_cases hij : i = j <;> simp_all [Matrix.one_apply]
  map_mul' A B := Matrix.ext fun p q ↦ by
    obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun r : Fin d × Fin N ↦
        Algebra.leftMulMatrix b (A i r.2) α r.1 * Algebra.leftMulMatrix b (B r.2 j) r.1 β)
      (fun _ ↦ by simp), Fintype.sum_prod_type_right]
  map_zero' := Matrix.ext fun _ _ ↦ by simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  map_add' _ _ := Matrix.ext fun _ _ ↦ by simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **Finite-free transfer** `GL_N(S) →* GL_{dN}(R)` (`\label{def:sct-blb-transfer}`). -/
@[expose] def transferGL {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (N : ℕ) : GL (Fin N) S →* GL (Fin (d * N)) R :=
  Units.map (transferMatrixRingHom b N).toMonoidHom

/-- Entry evaluation of `transferGL b N A` (`\label{def:sct-blb-transfer}`). -/
@[simp] theorem coe_transferGL_apply {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (N : ℕ) (A : GL (Fin N) S) (α β : Fin d) (i j : Fin N) :
    (transferGL b N A : Matrix (Fin (d * N)) (Fin (d * N)) R)
        (finProdFinEquiv (α, i)) (finProdFinEquiv (β, j)) =
      Algebra.leftMulMatrix b ((A : Matrix (Fin N) (Fin N) S) i j) α β := by
  simp [transferGL, transferMatrixRingHom]

/-- `transferGL` preserves elementary subgroups (`\label{thm:sct-blb-transfer-proj}`). -/
theorem transferGL_mem_elementarySubgroup {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (N : ℕ) {A : GL (Fin N) S}
    (hA : A ∈ TauCeti.elementarySubgroup (Fin N) S) :
    transferGL b N A ∈ TauCeti.elementarySubgroup (Fin (d * N)) R :=
  (TauCeti.elementarySubgroup_le_iff (H := (TauCeti.elementarySubgroup (Fin (d * N)) R).comap
    (transferGL b N)).mpr fun i j hij s ↦ mem_elementarySubgroup_of_one_add_univ_sum
    (ι := Fin d × Fin d) (fun x ↦ finProdFinEquiv (x.1, i)) (fun x ↦ finProdFinEquiv (x.2, j))
    (fun x ↦ Algebra.leftMulMatrix b s x.1 x.2)
    (fun _ _ h ↦ hij (congrArg Prod.snd (finProdFinEquiv.injective h))) fun p q ↦ by
    obtain ⟨⟨α, i'⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨β, j'⟩, rfl⟩ := finProdFinEquiv.surjective q
    simp only [coe_transferGL_apply, TauCeti.coe_transvectionUnit_eq_one_add_single,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq]
    rw [sum_ite_eq_unique _ (i = i' ∧ j = j') (α, β) (fun x ↦ Algebra.leftMulMatrix b s x.1 x.2)
      (fun x ↦ ⟨fun h ↦ ⟨⟨h.1.2, h.2.2⟩, Prod.ext h.1.1 h.2.1⟩,
        by rintro ⟨⟨rfl, rfl⟩, rfl⟩; simp⟩)]
    by_cases hij' : i' = j'
    · subst hij'; simp [show ¬ (i = i' ∧ j = i') from fun h ↦ hij (h.1.trans h.2.symm),
        Matrix.one_apply]
    · by_cases hm : i = i' ∧ j = j' <;> simp [hij', hm]) hA

/-- **Projection formula**: `Tr(A ⊗ i^*(B)) = Tr(A) ⊗ B` (`\label{thm:sct-blb-transfer-proj}`). -/
theorem transferGL_kroneckerGL_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (N M : ℕ) (A : GL (Fin N) S) (B : GL (Fin M) R) :
    (finCongr (Nat.mul_assoc d N M).symm).reindexGL R
        (transferGL b (N * M) (kroneckerGL S N M (A, mapGL (algebraMap R S) M B))) =
      kroneckerGL R (d * N) M (transferGL b N A, B) := Units.ext (Matrix.ext fun p q ↦ by
  obtain ⟨⟨αi, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective αi
  obtain ⟨⟨βi', j'⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨⟨β, i'⟩, rfl⟩ := finProdFinEquiv.surjective βi'
  have hidx (γ : Fin d) (u : Fin N) (v : Fin M) :
      (finCongr (Nat.mul_assoc d N M).symm).symm (finProdFinEquiv (finProdFinEquiv (γ, u), v)) =
        finProdFinEquiv (γ, finProdFinEquiv (u, v)) := Fin.ext (by
    change v.1 + M * (u.1 + N * γ.1) = (v.1 + M * u.1) + (N * M) * γ.1; ring)
  simp only [Equiv.coe_reindexGL, Matrix.submatrix_apply, hidx, coe_transferGL_apply,
    coe_kroneckerGL_apply, coe_mapGL_apply]
  rw [show (A : Matrix (Fin N) (Fin N) S) i i' *
      algebraMap R S ((B : Matrix (Fin M) (Fin M) R) j j') =
      ((B : Matrix (Fin M) (Fin M) R) j j') • (A : Matrix (Fin N) (Fin N) S) i i' by
      rw [Algebra.smul_def, mul_comm], map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm])

/-! ### 4. Bilinear Browder–Loday Product on `BGL_N(R)` and `BGL_N(R)^+` -/

/-- Coefficient module `ULift (ZMod (r ^ m))` (`\label{def:sct-blb-browder-prod}`). -/
abbrev zmodCoeff (r m : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} (ZMod (r ^ m)))

/-- Classifying space `BG` in `TopCat` (`\label{def:sct-blb-browder-prod}`). -/
abbrev bgTop (G : Type) [Group G] : TopCat.{0} := TopCat.of (classifyingSpace G)

/-- Classifying space map `BG ⟶ BH` (`\label{def:sct-blb-browder-prod}`). -/
abbrev bgMap {G H : Type} [Group G] [Group H] (φ : G →* H) : bgTop G ⟶ bgTop H :=
  TopCat.ofHom φ.classifyingSpaceMap

/-- Mod-`r^m` degree-`p` singular homology functor (`\label{def:sct-blb-browder-prod}`). -/
abbrev modH (r m p : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (zmodCoeff r m)

/-- Coefficient multiplication on `zmodCoeff r m` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def zmodCoeffMul (r m : ℕ) : zmodCoeff r m ⊗ zmodCoeff r m ⟶ zmodCoeff r m :=
  ModuleCat.ofHom (TensorProduct.lift
    { toFun := fun a ↦ LinearMap.mk (AddHom.mk (fun b ↦ ULift.up (a.down * b.down))
        (fun _ _ ↦ congrArg ULift.up (mul_add ..))) (fun k b ↦ ULift.down_injective (by
          change a.down * (k • b.down) = k • _; simp [zsmul_eq_mul, mul_left_comm]))
      map_add' := fun _ _ ↦ by ext; exact add_mul ..
      map_smul' := fun k a ↦ by
        ext b; change (k • a.down) * b.down = k • _; simp [zsmul_eq_mul, mul_assoc] })

/-- Reduction `zmodCoeff r (m + 1) ⟶ zmodCoeff r m` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def zmodCoeffRed (r m : ℕ) : zmodCoeff r (m + 1) ⟶ zmodCoeff r m := ModuleCat.ofHom
  { toFun := fun a ↦ ULift.up (ZMod.castHom (pow_dvd_pow r (Nat.le_succ m)) (ZMod (r ^ m)) a.down)
    map_add' := fun a b ↦ congrArg ULift.up (map_add _ a.down b.down)
    map_smul' := fun k a ↦ congrArg ULift.up (map_zsmul _ k a.down) }

/-- Compatibility of `zmodCoeffRed` with `zmodCoeffMul` (`\label{def:sct-blb-browder-prod}`). -/
theorem zmodCoeffRed_mul (r m : ℕ) :
    (zmodCoeffRed r m ⊗ₘ zmodCoeffRed r m) ≫ zmodCoeffMul r m =
      zmodCoeffMul r (m + 1) ≫ zmodCoeffRed r m :=
  ModuleCat.hom_ext (TensorProduct.ext' fun a b ↦ congrArg ULift.up
    (map_mul (ZMod.castHom (pow_dvd_pow r (Nat.le_succ m)) (ZMod (r ^ m))) a.down b.down).symm)

/-- Mod-`r^m` singular homology `H_p(X; ℤ/r^m)` (`\label{def:sct-blb-browder-prod}`). -/
abbrev ModHomologySpace (r m : ℕ) (X : TopCat.{0}) (p : ℕ) : Type := (modH r m p).obj X

/-- Mod-`r^m` singular homology `H_p(BGL_N(R); ℤ/r^m)` (`\label{def:sct-blb-browder-prod}`). -/
abbrev ModHomologyBGL (R : Type) [CommRing R] (r m N p : ℕ) : Type :=
  ModHomologySpace r m (bgTop (GL (Fin N) R)) p

private lemma singularHomologyFunctor_map_zsmul_id {A : ModuleCat.{0} ℤ} (X : TopCat.{0})
    (p : ℕ) (k : ℤ) : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).map (k • 𝟙 A)).app X =
    k • 𝟙 _ := by
  change HomologicalComplex.homologyMap
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map (k • 𝟙 A)).app X) p = _
  rw [Functor.map_zsmul, NatTrans.app_zsmul, HomologicalComplex.homologyMap_smul,
    CategoryTheory.Functor.map_id, NatTrans.id_app, HomologicalComplex.homologyMap_id]; rfl

/-- `ModHomologySpace r m X p` is `r^m`-torsion (`\label{def:sct-blb-browder-prod}`). -/
theorem nsmul_modHomologySpace_eq_zero (r m : ℕ) (X : TopCat.{0}) (p : ℕ)
    (x : ModHomologySpace r m X p) : (r ^ m) • x = 0 := by
  have hz : ((r ^ m : ℕ) : ℤ) • 𝟙 (zmodCoeff r m) = (0 : ℤ) • 𝟙 (zmodCoeff r m) :=
    ModuleCat.hom_ext (LinearMap.ext fun a ↦ ULift.ext (by
      change ((r ^ m : ℕ) : ℤ) • a.down = (0 : ℤ) • a.down
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_smul]))
  have h0 := congrArg (fun φ ↦ φ.hom x) ((singularHomologyFunctor_map_zsmul_id X p _).symm.trans
    ((congrArg (fun f ↦ ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).map f).app X) hz).trans
      (singularHomologyFunctor_map_zsmul_id X p 0)))
  change ((r ^ m : ℕ) : ℤ) • x = (0 : ℤ) • x at h0; rw [natCast_zsmul, zero_smul] at h0; exact h0

/-- Canonical `Module (ZMod (r ^ m))` on `ModHomologySpace` (`\label{def:sct-blb-browder-prod}`). -/
@[expose, instance_reducible] def moduleZModModHomologySpace (r m : ℕ) (X : TopCat.{0}) (p : ℕ) :
    Module (ZMod (r ^ m)) (ModHomologySpace r m X p) :=
  AddCommGroup.zmodModule (nsmul_modHomologySpace_eq_zero r m X p)

/-- Ring-homomorphism pushforward on `ModHomologyBGL` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def modHomologyBGLMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (r m N p : ℕ) : ModHomologyBGL R r m N p →ₗ[ℤ] ModHomologyBGL S r m N p :=
  ((modH r m p).map (bgMap (mapGL φ N))).hom

/-- Finite-free transfer on `ModHomologyBGL` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def modHomologyBGLTransfer {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (r m N p : ℕ) :
    ModHomologyBGL S r m N p →ₗ[ℤ] ModHomologyBGL R r m (d * N) p :=
  ((modH r m p).map (bgMap (transferGL b N))).hom

/-- Size-reindexing map on `ModHomologyBGL` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def modHomologyBGLReindex (R : Type) [CommRing R] (r m : ℕ) {A B : ℕ}
    (e : Fin A ≃ Fin B) (p : ℕ) : ModHomologyBGL R r m A p →ₗ[ℤ] ModHomologyBGL R r m B p :=
  ((modH r m p).map (bgMap (e.reindexGL R).toMonoidHom)).hom

/-- Reduction `r^{m+1} → r^m` on `ModHomologySpace` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def modHomologySpaceRed (r m : ℕ) (X : TopCat.{0}) (p : ℕ) :
    ModHomologySpace r (m + 1) X p →ₗ[ℤ] ModHomologySpace r m X p :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).map (zmodCoeffRed r m)).app X).hom

/-- Reduction `r^{m+1} → r^m` on `ModHomologyBGL` (`\label{def:sct-blb-browder-prod}`). -/
abbrev modHomologyBGLRed (R : Type) [CommRing R] (r m N p : ℕ) :
    ModHomologyBGL R r (m + 1) N p →ₗ[ℤ] ModHomologyBGL R r m N p :=
  modHomologySpaceRed r m (bgTop (GL (Fin N) R)) p

/-- Homology isomorphism induced by `B(G × H) → BG × BH` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def classifyingProdHomIso (G H : Type) [Group G] [Group H] (r m n : ℕ) :
    (modH r m n).obj (bgTop (G × H)) ≅ (modH r m n).obj (bgTop G ⊗ bgTop H) :=
  @CategoryTheory.asIso _ _ _ _ ((modH r m n).map
      (TopCat.ofHom (TauCeti.classifyingSpaceProdMap G H) : bgTop (G × H) ⟶ bgTop G ⊗ bgTop H))
    ((TauCeti.isWeakHomotopyEquivalence_classifyingSpaceProdMap G H).isIso_singularHomologyMap
      (zmodCoeff r m) n)

/-- Homology pairing `H_p(BG) ⊗ H_q(BH) ⟶ H_{p+q}(BK)` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def classifyingGroupPairing {G H K : Type} [Group G] [Group H] [Group K]
    (μ : G × H →* K) (r m p q : ℕ) :
    (modH r m p).obj (bgTop G) ⊗ (modH r m q).obj (bgTop H) ⟶ (modH r m (p + q)).obj (bgTop K) :=
  TopCat.singularHomologyCross (C := ModuleCat.{0} ℤ) (bgTop G) (bgTop H) (zmodCoeff r m)
      (zmodCoeff r m) p q (p + q) rfl ≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).map (zmodCoeffMul r m)).app _ ≫
    (classifyingProdHomIso G H r m (p + q)).inv ≫ (modH r m (p + q)).map (bgMap μ)

private lemma bgMap_comp {G H K : Type} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) :
    bgMap f ≫ bgMap g = bgMap (g.comp f) := TopCat.ext fun u ↦ by
  change (g.classifyingSpaceMap.comp f.classifyingSpaceMap) u = _
  rw [← MonoidHom.classifyingSpaceMap_comp]; rfl

private theorem classifyingGroupPairing_naturality {G H K G' H' K' : Type} [Group G] [Group H]
    [Group K] [Group G'] [Group H'] [Group K'] (μ : G × H →* K) (μ' : G' × H' →* K')
    (φ₁ : G →* G') (φ₂ : H →* H') (θ : K →* K') (hcomm : θ.comp μ = μ'.comp (φ₁.prodMap φ₂))
    (r m p q : ℕ) :
    classifyingGroupPairing μ r m p q ≫ (modH r m (p + q)).map (bgMap θ) =
      ((modH r m p).map (bgMap φ₁) ⊗ₘ (modH r m q).map (bgMap φ₂)) ≫
      classifyingGroupPairing μ' r m p q := by
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)
  let pGH : bgTop (G × H) ⟶ bgTop G ⊗ bgTop H := TopCat.ofHom (TauCeti.classifyingSpaceProdMap G H)
  let pG'H' : bgTop (G' × H') ⟶ bgTop G' ⊗ bgTop H' :=
    TopCat.ofHom (TauCeti.classifyingSpaceProdMap G' H')
  have hprodComm : pGH ≫ (bgMap φ₁ ⊗ₘ bgMap φ₂) = bgMap (φ₁.prodMap φ₂) ≫ pG'H' := TopCat.ext
    fun u ↦ Prod.ext
      (by change φ₁.classifyingSpaceMap (TauCeti.classifyingSpaceProdMap G H u).1 =
            (TauCeti.classifyingSpaceProdMap G' H' ((φ₁.prodMap φ₂).classifyingSpaceMap u)).1
          simp only [TauCeti.classifyingSpaceProdMap_apply]
          simp only [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; rfl)
      (by change φ₂.classifyingSpaceMap (TauCeti.classifyingSpaceProdMap G H u).2 =
            (TauCeti.classifyingSpaceProdMap G' H' ((φ₁.prodMap φ₂).classifyingSpaceMap u)).2
          simp only [TauCeti.classifyingSpaceProdMap_apply]
          simp only [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]; rfl)
  have hprodH : (modH r m (p + q)).map (bgMap φ₁ ⊗ₘ bgMap φ₂) ≫
      (classifyingProdHomIso G' H' r m (p + q)).inv =
      (classifyingProdHomIso G H r m (p + q)).inv ≫
        (modH r m (p + q)).map (bgMap (φ₁.prodMap φ₂)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Functor.map_comp _ pGH _).symm.trans
      ((congrArg (modH r m (p + q)).map hprodComm).trans (Functor.map_comp _ _ pG'H'))
  unfold classifyingGroupPairing; simp only [Category.assoc]
  rw [← Functor.map_comp, bgMap_comp, hcomm, ← bgMap_comp, Functor.map_comp,
    ← Category.assoc (classifyingProdHomIso G H r m (p + q)).inv, ← hprodH, Category.assoc,
    ← Category.assoc ((F.map (zmodCoeffMul r m)).app _),
    ← (F.map (zmodCoeffMul r m)).naturality (bgMap φ₁ ⊗ₘ bgMap φ₂), Category.assoc,
    ← Category.assoc (TopCat.singularHomologyCross ..),
    ← TopCat.singularHomologyCross_naturality (C := ModuleCat.{0} ℤ) (bgMap φ₁) (bgMap φ₂)
      (zmodCoeff r m) (zmodCoeff r m) p q (p + q) rfl, Category.assoc]

private lemma smul_eq_zsmul_int {M : Type} [AddCommGroup M] [m : Module ℤ M] (c : ℤ) (x : M) :
    @HSMul.hSMul ℤ M M (@instHSMul ℤ M m.toSMul) c x = c • x := by
  have := Subsingleton.elim m (AddCommGroup.toIntModule M); subst this; rfl

/-- Currying a `ModuleCat ℤ` tensor pairing `A ⊗ B ⟶ C` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def curryIntPairing {A B C : ModuleCat.{0} ℤ} (f : A ⊗ B ⟶ C) : A →ₗ[ℤ] B →ₗ[ℤ] C where
  toFun x :=
    { toFun := fun y ↦ f.hom (x ⊗ₜ[ℤ] y)
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun c y ↦ by
        simp only [RingHom.id_apply]; rw [smul_eq_zsmul_int, smul_eq_zsmul_int]
        rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩ <;> simp [TensorProduct.tmul_neg] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [TensorProduct.add_tmul]
  map_smul' c x := LinearMap.ext fun y ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
    rw [smul_eq_zsmul_int, show ∀ (g : B →ₗ[ℤ] C), (c • g) y = c • g y from fun _ ↦ rfl]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hns (n : ℕ) : (n • x) ⊗ₜ[ℤ] y = n • (x ⊗ₜ[ℤ] y) := by
      induction n with | zero => simp | succ k ih => simp [add_nsmul, TensorProduct.add_tmul, ih]
    rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
    · rw [natCast_zsmul, natCast_zsmul, hns, map_nsmul]
    · rw [neg_zsmul, neg_zsmul, natCast_zsmul, natCast_zsmul, TensorProduct.neg_tmul, hns,
        map_neg, map_nsmul]

/-- **Bilinear Browder–Loday product** on `ModHomologyBGL` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def browderProd (R : Type) [CommRing R] (r m N M p q : ℕ) :
    ModHomologyBGL R r m N p →ₗ[ℤ] ModHomologyBGL R r m M q →ₗ[ℤ]
      ModHomologyBGL R r m (N * M) (p + q) :=
  curryIntPairing (classifyingGroupPairing (kroneckerGL R N M) r m p q)

/-- **Browder–Loday product** on `BGL_N(R)^+` (`\label{def:sct-blb-browder-prod}`). -/
@[expose] def browderProdPlus {R : Type} [CommRing R] (r m N M p q : ℕ)
    {YN YM YNM : TopCat.{0}} (fN : bgTop (GL (Fin N) R) ⟶ YN) (fM : bgTop (GL (Fin M) R) ⟶ YM)
    (fNM : bgTop (GL (Fin (N * M)) R) ⟶ YNM)
    [IsIso ((modH r m p).map fN)] [IsIso ((modH r m q).map fM)] :
    ModHomologySpace r m YN p →ₗ[ℤ] ModHomologySpace r m YM q →ₗ[ℤ]
      ModHomologySpace r m YNM (p + q) :=
  curryIntPairing (((asIso ((modH r m p).map fN)).inv ⊗ₘ (asIso ((modH r m q).map fM)).inv) ≫
    classifyingGroupPairing (kroneckerGL R N M) r m p q ≫ (modH r m (p + q)).map fNM)

/-- **Ring-homomorphism compatibility of `browderProd`** (`\label{thm:sct-blb-browder-compat}`). -/
theorem modHomologyBGLMap_browderProd {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (r m N M p q : ℕ) (x : ModHomologyBGL R r m N p) (y : ModHomologyBGL R r m M q) :
    modHomologyBGLMap φ r m (N * M) (p + q) (browderProd R r m N M p q x y) =
      browderProd S r m N M p q
        (modHomologyBGLMap φ r m N p x) (modHomologyBGLMap φ r m M q y) :=
  congrArg (fun ψ ↦ ψ.hom (x ⊗ₜ[ℤ] y))
    (classifyingGroupPairing_naturality (kroneckerGL R N M) (kroneckerGL S N M)
      (mapGL φ N) (mapGL φ M) (mapGL φ (N * M))
      (MonoidHom.ext fun ⟨A, B⟩ ↦ mapGL_kroneckerGL φ N M A B) r m p q)

/-- **Reduction compatibility** of `browderProd` (`\label{thm:sct-blb-browder-compat}`). -/
theorem modHomologyBGLRed_browderProd (R : Type) [CommRing R] (r m N M p q : ℕ)
    (x : ModHomologyBGL R r (m + 1) N p) (y : ModHomologyBGL R r (m + 1) M q) :
    modHomologyBGLRed R r m (N * M) (p + q) (browderProd R r (m + 1) N M p q x y) =
      browderProd R r m N M p q
        (modHomologyBGLRed R r m N p x) (modHomologyBGLRed R r m M q y) := by
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)
  let Z := bgTop (GL (Fin N) R) ⊗ bgTop (GL (Fin M) R)
  have hprodRed : (F.map (zmodCoeffRed r m)).app Z ≫ (classifyingProdHomIso _ _ r m (p + q)).inv =
      (classifyingProdHomIso _ _ r (m + 1) (p + q)).inv ≫ (F.map (zmodCoeffRed r m)).app _ := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (F.map (zmodCoeffRed r m)).naturality (TopCat.ofHom (TauCeti.classifyingSpaceProdMap _ _))
  refine congrArg (fun ψ ↦ ψ.hom (x ⊗ₜ[ℤ] y)) (show classifyingGroupPairing (kroneckerGL R N M)
      r (m + 1) p q ≫ (F.map (zmodCoeffRed r m)).app _ =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).map (zmodCoeffRed r m)).app _ ⊗ₘ
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).map (zmodCoeffRed r m)).app _) ≫
      classifyingGroupPairing (kroneckerGL R N M) r m p q by
    unfold classifyingGroupPairing; dsimp only [modH, F]; simp only [Category.assoc]
    rw [(F.map (zmodCoeffRed r m)).naturality (bgMap (kroneckerGL R N M)),
      ← Category.assoc (classifyingProdHomIso _ _ r (m + 1) (p + q)).inv, ← hprodRed,
      Category.assoc, ← Category.assoc ((F.map (zmodCoeffMul r (m + 1))).app Z),
      show (F.map (zmodCoeffMul r (m + 1))).app Z ≫ (F.map (zmodCoeffRed r m)).app Z =
        (F.map (zmodCoeffRed r m ⊗ₘ zmodCoeffRed r m)).app Z ≫ (F.map (zmodCoeffMul r m)).app Z by
        exact congrArg (NatTrans.app · Z) ((F.map_comp _ _).symm.trans
          ((congrArg F.map (zmodCoeffRed_mul r m).symm).trans (F.map_comp _ _))),
      Category.assoc, ← Category.assoc (TopCat.singularHomologyCross ..),
      ← TopCat.singularHomologyCross_coefficient_naturality (C := ModuleCat.{0} ℤ)
        (bgTop (GL (Fin N) R)) (bgTop (GL (Fin M) R)) (zmodCoeffRed r m) (zmodCoeffRed r m)
        p q (p + q) rfl, Category.assoc])

/-- **Transfer projection**: `Tr(x · i^*(y)) = Tr(x) · y` (`\label{thm:sct-blb-browder-compat}`). -/
theorem modHomologyBGLTransfer_browderProd_algebraMap {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] {d : ℕ} (b : Module.Basis (Fin d) R S) (r m N M p q : ℕ)
    (x : ModHomologyBGL S r m N p) (y : ModHomologyBGL R r m M q) :
    modHomologyBGLReindex R r m (finCongr (Nat.mul_assoc d N M).symm) (p + q)
      (modHomologyBGLTransfer b r m (N * M) (p + q)
        (browderProd S r m N M p q x (modHomologyBGLMap (algebraMap R S) r m M q y))) =
      browderProd R r m (d * N) M p q (modHomologyBGLTransfer b r m N p x) y := by
  let μMid := (kroneckerGL S N M).comp ((MonoidHom.id _).prodMap (mapGL (algebraMap R S) M))
  let e := finCongr (Nat.mul_assoc d N M).symm
  let θ := (e.reindexGL R).toMonoidHom.comp (transferGL b (N * M))
  have h1 := classifyingGroupPairing_naturality μMid (kroneckerGL S N M)
    (MonoidHom.id _) (mapGL (algebraMap R S) M) (MonoidHom.id _) (by ext ⟨A, B⟩; rfl) r m p q
  have h2 := classifyingGroupPairing_naturality μMid (kroneckerGL R (d * N) M)
    (transferGL b N) (MonoidHom.id _) θ
    (MonoidHom.ext fun ⟨A, B⟩ ↦ transferGL_kroneckerGL_algebraMap b N M A B) r m p q
  have hid (G : Type) [Group G] : bgMap (MonoidHom.id G) = 𝟙 (bgTop G) := TopCat.ext fun _ ↦ by simp
  simp only [hid, CategoryTheory.Functor.map_id, Category.comp_id] at h1
  simp only [hid, CategoryTheory.Functor.map_id, show bgMap θ =
    bgMap (transferGL b (N * M)) ≫ bgMap (e.reindexGL R).toMonoidHom from (bgMap_comp _ _).symm,
    Functor.map_comp] at h2
  have hL := congrArg (fun ψ ↦ ψ.hom (x ⊗ₜ[ℤ] y)) h1
  have hR := congrArg (fun ψ ↦ ψ.hom (x ⊗ₜ[ℤ] y)) h2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom,
    ModuleCat.hom_id] at hL hR; rw [TensorProduct.map_tmul, LinearMap.id_apply] at hL hR
  change ((modH r m (p + q)).map _).hom (((modH r m (p + q)).map _).hom
    ((classifyingGroupPairing (kroneckerGL S N M) r m p q).hom
      (x ⊗ₜ[ℤ] ((modH r m q).map _).hom y))) = _
  rw [← hL]; exact hR

/-! ### 5. Cyclotomic Bott Element `β_m` (Canonical Bockstein Lift, Tower, and Galois Action) -/

/-- Diagonal matrix `diag(ζ, 1, ..., 1)` in `GL (Fin N) R` (`\label{def:sct-blb-bott}`). -/
@[expose] def rootUnitGL (R : Type u) [CommRing R] (N : ℕ) (hN : 1 ≤ N) (ζ : Rˣ) :
    GL (Fin N) R := TauCeti.stabilizeGL R hN (Matrix.GeneralLinearGroup.scalar (Fin 1) ζ)

/-- Class of `rootUnitGL` in `AlgebraicK1 R` equals `ofUnits R ζ` (`\label{def:sct-blb-bott}`). -/
theorem algebraicK1_mk_rootUnitGL (R : Type u) [CommRing R] (N : ℕ) (hN : 1 ≤ N) (ζ : Rˣ) :
    TauCeti.AlgebraicK1.mk R N (rootUnitGL R N hN ζ) = TauCeti.AlgebraicK1.ofUnits R ζ := by
  rw [rootUnitGL, TauCeti.AlgebraicK1.mk_stabilizeGL,
    PaperLib.Algebra.KTheory.AlgebraicK1.ofUnits_def, MonoidHom.comp_apply]
  congr 1; apply Units.ext; ext i j; fin_cases i; fin_cases j
  simp [PaperLib.Algebra.KTheory.glOfUnits_apply, Matrix.GeneralLinearGroup.scalar]

/-- Determinant of `rootUnitGL R N hN ζ` equals `ζ` (`\label{def:sct-blb-bott}`). -/
@[simp] theorem det_rootUnitGL (R : Type u) [CommRing R] (N : ℕ) (hN : 1 ≤ N) (ζ : Rˣ) :
    GeneralLinearGroup.det (rootUnitGL R N hN ζ) = ζ := by
  rw [← PaperLib.Algebra.KTheory.AlgebraicK1.det_mk, algebraicK1_mk_rootUnitGL,
    PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits]

/-- Naturality of `rootUnitGL` along `φ : R →+* S` (`\label{def:sct-blb-bott}`). -/
theorem mapGL_rootUnitGL {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
    (N : ℕ) (hN : 1 ≤ N) (ζ : Rˣ) :
    mapGL φ N (rootUnitGL R N hN ζ) = rootUnitGL S N hN (Units.map (φ : R →* S) ζ) := by
  apply Units.ext; ext i j; simp only [coe_mapGL_apply, rootUnitGL, TauCeti.coe_stabilizeGL_apply]
  split_ifs with h
  · simp [show (⟨i.1, h.1⟩ : Fin 1) = 0 from Subsingleton.elim _ _,
      show (⟨j.1, h.2⟩ : Fin 1) = 0 from Subsingleton.elim _ _, Matrix.GeneralLinearGroup.scalar]
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Cyclic homomorphism `ℤ/r^m →* GL (Fin N) R` (`\label{def:sct-blb-bott}`). -/
@[expose] def rootCyclicHom (R : Type u) [CommRing R] (r m N : ℕ) [NeZero (r ^ m)] (hN : 1 ≤ N)
    (ζ : Rˣ) (hζ : ζ ^ (r ^ m) = 1) : Multiplicative (ZMod (r ^ m)) →* GL (Fin N) R where
  toFun k := (rootUnitGL R N hN ζ) ^ ZMod.val (Multiplicative.toAdd k)
  map_one' := by simp
  map_mul' a b := by
    have hpow : (rootUnitGL R N hN ζ) ^ (r ^ m) = 1 := by
      rw [rootUnitGL, ← map_pow, ← map_pow, hζ, map_one, map_one]
    rw [toAdd_mul, ZMod.val_add, ← pow_add]; conv_rhs => rw [← Nat.div_add_mod
      (ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)) (r ^ m),
      pow_add, pow_mul, hpow, one_pow, one_mul]

/-- Integral homology equivalence `H_k(X; ULift ℤ) ≃ₗ[ℤ] H_k(X; ℤ)` (`\label{def:sct-blb-bott}`). -/
@[expose] def uliftIntHomologyEquiv (X : TopCat.{0}) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X ≃ₗ[ℤ]
      ((TauCeti.singularChains ℤ).obj X).homology k :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X).toLinearEquiv

/-- Singular-homology Bockstein `H_2(X; ℤ/r^m) →ₗ[ℤ] H_1(X; ℤ)` (`\label{def:sct-blb-bott}`). -/
@[expose] def bocksteinH2 (r m : ℕ) [NeZero (r ^ m)] (X : TopCat.{0}) :
    ModHomologySpace r m X 2 →ₗ[ℤ] ((TauCeti.singularChains ℤ).obj X).homology 1 :=
  (uliftIntHomologyEquiv X 1).toLinearMap.comp (TopCat.singularHomologyBockstein X
    (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) 2 1 rfl).hom

/-- Naturality of `bocksteinH2` along continuous maps (`\label{def:sct-blb-bott}`). -/
theorem bocksteinH2_naturality (r m : ℕ) [NeZero (r ^ m)] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (x : ModHomologySpace r m X 2) :
    (HomologicalComplex.homologyMap ((TauCeti.singularChains ℤ).map f) 1).hom
        (bocksteinH2 r m X x) = bocksteinH2 r m Y (((modH r m 2).map f).hom x) := by
  have h1 := congrArg (fun ψ ↦ ψ.hom x) (TopCat.singularHomologyBockstein_naturality
    (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) f 2 1 rfl)
  have h2 := congrArg (fun ψ ↦ ψ.hom ((TopCat.singularHomologyBockstein X
    (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) 2 1 rfl).hom x))
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).hom.naturality f)
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1 h2
  exact h2.symm.trans (congrArg _ h1)

/-- Reduction scaling `β_m(red(x)) = r • β_{m+1}(x)` (`\label{def:sct-blb-bott}`). -/
theorem bocksteinH2_red (r m : ℕ) [NeZero (r ^ (m + 1))] [NeZero (r ^ m)] (X : TopCat.{0})
    (x : ModHomologySpace r (m + 1) X 2) :
    bocksteinH2 r m X (modHomologySpaceRed r m X 2 x) = r • bocksteinH2 r (m + 1) X x := by
  let seqMap : TauCeti.zmodCoefficientSequence.{0} (r ^ (m + 1)) ⟶
      TauCeti.zmodCoefficientSequence.{0} (r ^ m) :=
    { τ₁ := (r : ℤ) • 𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ)), τ₂ := 𝟙 _, τ₃ := zmodCoeffRed r m
      comm₁₂ := by simp only [Preadditive.comp_zsmul, Category.comp_id, smul_smul]; congr 1
      comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun ⟨z⟩ ↦ ULift.ext
        (ZMod.cast_intCast (pow_dvd_pow r (Nat.le_succ m)) z).symm) }
  have h1 := congrArg (fun ψ ↦ (uliftIntHomologyEquiv X 1) (ψ.hom x))
    (TopCat.singularHomologyBockstein_naturality_coefficients
      (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ (m + 1))) X
      (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) seqMap 2 1 rfl)
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  simp only [bocksteinH2, modHomologySpaceRed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← h1, show ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map seqMap.τ₁).app X =
    (r : ℤ) • 𝟙 _ from singularHomologyFunctor_map_zsmul_id X 1 r]
  change (uliftIntHomologyEquiv X 1) ((r : ℤ) • _) = r • (uliftIntHomologyEquiv X 1) _
  rw [map_zsmul, natCast_zsmul]; rfl

/-- Injectivity of `bocksteinH2` when `H₂(X; ℤ)` is subsingleton (`\label{def:sct-blb-bott}`). -/
theorem bocksteinH2_injective_of_subsingleton_h2 (r m : ℕ) [NeZero (r ^ m)] (X : TopCat.{0})
    [Subsingleton (((TauCeti.singularChains ℤ).obj X).homology 2)] :
    Function.Injective (bocksteinH2 r m X) := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) := (uliftIntHomologyEquiv X 2).toEquiv.subsingleton
  rw [injective_iff_map_eq_zero]; intro x hx
  have hx' := (uliftIntHomologyEquiv X 1).injective (by simpa [bocksteinH2] using hx)
  obtain ⟨y, hy⟩ := ((TopCat.singularHomology_exact_coefficient₃ X
    (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) 2 1 rfl).moduleCat_range_eq_ker.symm ▸
    hx' : x ∈ LinearMap.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map
      (TauCeti.zmodCoefficientSequence.{0} (r ^ m)).g).app X).hom)
  rw [← hy, Subsingleton.elim y 0, map_zero]

/-- Surjectivity of `bocksteinH2` onto `r^m`-torsion (`\label{def:sct-blb-bott}`). -/
theorem exists_bocksteinH2_eq (r m : ℕ) [NeZero (r ^ m)] (X : TopCat.{0})
    {y : ((TauCeti.singularChains ℤ).obj X).homology 1} (hy : (r ^ m) • y = 0) :
    ∃ x : ModHomologySpace r m X 2, bocksteinH2 r m X x = y := by
  let y' := (uliftIntHomologyEquiv X 1).symm y
  have hy' : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map
      (TauCeti.zmodCoefficientSequence.{0} (r ^ m)).f).app X).hom y' = 0 := by
    rw [TopCat.singularHomologyFunctor_map_zmodCoefficientSequence_f_app, LinearMap.lsmul_apply,
      Nat.cast_smul_eq_nsmul, ← map_nsmul, hy, map_zero]
  obtain ⟨x, hx⟩ := ((TopCat.singularHomology_exact_coefficient₁ X
    (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) 2 1 rfl).moduleCat_range_eq_ker.symm ▸
    hy' : y' ∈ LinearMap.range (TopCat.singularHomologyBockstein X
      (TauCeti.zmodCoefficientSequence_shortExact.{0} (r ^ m)) 2 1 rfl).hom)
  exact ⟨x, by simp [bocksteinH2, hx, y']⟩

/-- Fundamental `H₁`-generator of `B(ℤ/r^m)` (`\label{def:sct-blb-bott}`). -/
@[expose] def cyclicB1Generator (r m : ℕ) :
    ((TauCeti.singularChains ℤ).obj (bgTop (Multiplicative (ZMod (r ^ m))))).homology 1 :=
  (TauCeti.classifyingSpaceFirstHomologyAddEquiv (Multiplicative (ZMod (r ^ m)))).symm
    (Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd (1 : ZMod (r ^ m)))))

/-- `cyclicB1Generator r m` is `r^m`-torsion (`\label{def:sct-blb-bott}`). -/
theorem nsmul_cyclicB1Generator_eq_zero (r m : ℕ) : (r ^ m) • cyclicB1Generator r m = 0 := by
  unfold cyclicB1Generator; rw [← map_nsmul, ← ofMul_pow, ← map_pow, ← ofAdd_nsmul,
    nsmul_eq_mul, mul_one, ZMod.natCast_self]; exact map_zero _

/-- Universal Bott class `u_{r^m} ∈ H_2(B(ℤ/r^m); ℤ/r^m)` (`\label{def:sct-blb-bott}`). -/
@[expose] def universalBottClass (r m : ℕ) [NeZero (r ^ m)] :
    ModHomologySpace r m (bgTop (Multiplicative (ZMod (r ^ m)))) 2 :=
  Classical.choose (exists_bocksteinH2_eq r m _ (nsmul_cyclicB1Generator_eq_zero r m))

/-- Bockstein evaluation of `universalBottClass r m` (`\label{def:sct-blb-bott}`). -/
theorem bocksteinH2_universalBottClass (r m : ℕ) [NeZero (r ^ m)] :
    bocksteinH2 r m _ (universalBottClass r m) = cyclicB1Generator r m :=
  Classical.choose_spec (exists_bocksteinH2_eq r m _ (nsmul_cyclicB1Generator_eq_zero r m))

/-- **Cyclotomic Bott Element** `β_m ∈ ModHomologyBGL R r m N 2` (`\label{def:sct-blb-bott}`). -/
@[expose] def bottElement (R : Type) [CommRing R] (r m N : ℕ) [NeZero (r ^ m)] (hN : 1 ≤ N)
    (ζ : Rˣ) (hζ : ζ ^ (r ^ m) = 1) : ModHomologyBGL R r m N 2 :=
  ((modH r m 2).map (bgMap (rootCyclicHom R r m N hN ζ hζ))).hom (universalBottClass r m)

/-- Pushforward of `bottElement` to any Quillen plus-space `Y` (`\label{def:sct-blb-bott}`). -/
@[expose] def bottElementPlus {R : Type} [CommRing R] {N : ℕ} {Y : TopCat.{0}}
    (f : bgTop (GL (Fin N) R) ⟶ Y) (r m : ℕ) [NeZero (r ^ m)] (hN : 1 ≤ N)
    (ζ : Rˣ) (hζ : ζ ^ (r ^ m) = 1) : ModHomologySpace r m Y 2 :=
  ((modH r m 2).map f).hom (bottElement R r m N hN ζ hζ)

/-- **Bockstein evaluation**: `β(β_m)` recovers `rootUnitGL ζ` (`\label{thm:sct-blb-bott-hom}`). -/
theorem bockstein_bottElement (R : Type) [CommRing R] {r m N : ℕ} [NeZero (r ^ m)]
    (hpow : 2 ≤ r ^ m) (hN : 1 ≤ N) (ζ : Rˣ) (hζ : ζ ^ (r ^ m) = 1) :
    TauCeti.classifyingSpaceFirstHomologyAddEquiv (GL (Fin N) R)
      (bocksteinH2 r m _ (bottElement R r m N hN ζ hζ)) =
      Additive.ofMul (Group.Abelianization.of (rootUnitGL R N hN ζ)) := by
  have : Fact (1 < r ^ m) := ⟨hpow⟩
  rw [bottElement, ← bocksteinH2_naturality, bocksteinH2_universalBottClass,
    TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap, cyclicB1Generator,
    AddEquiv.apply_symm_apply]; simp [rootCyclicHom, ZMod.val_one]

/-- **Tower compatibility (`m + 1 → m`) of `bottElement`** (`\label{thm:sct-blb-bott-hom}`). -/
theorem modHomologyBGLRed_bottElement (R : Type) [CommRing R] {r m N : ℕ}
    [NeZero (r ^ (m + 1))] [NeZero (r ^ m)] (hr : 2 ≤ r) (hm : 1 ≤ m) (hN : 1 ≤ N)
    {ζ₁ ζ₀ : Rˣ} (hζ₁ : ζ₁ ^ (r ^ (m + 1)) = 1) (hζ₀ : ζ₀ ^ (r ^ m) = 1) (hcoh : ζ₁ ^ r = ζ₀) :
    modHomologyBGLRed R r m N 2 (bottElement R r (m + 1) N hN ζ₁ hζ₁) =
      bottElement R r m N hN ζ₀ hζ₀ := by
  let incl : Multiplicative (ZMod (r ^ m)) →* Multiplicative (ZMod (r ^ (m + 1))) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((r : ZMod (r ^ (m + 1))) *
        (ZMod.val (Multiplicative.toAdd x) : ZMod (r ^ (m + 1))))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [toAdd_mul, ZMod.val_add, ← ofAdd_add]; congr 1
        set s := ZMod.val (Multiplicative.toAdd a) + ZMod.val (Multiplicative.toAdd b)
        have hdiv := congrArg (fun k : ℕ ↦ (r : ZMod (r ^ (m + 1))) * (k : ZMod (r ^ (m + 1))))
          (Nat.div_add_mod s (r ^ m))
        have hz : (r : ZMod (r ^ (m + 1))) * ((r ^ m * (s / r ^ m) : ℕ) : ZMod (r ^ (m + 1))) =
            0 := by push_cast; rw [← mul_assoc, ← pow_succ', ← Nat.cast_pow, ZMod.natCast_self,
              zero_mul]
        rw [Nat.cast_add, mul_add, hz, zero_add] at hdiv
        rw [Nat.cast_add, mul_add] at hdiv; exact hdiv }
  have : Subsingleton (((TauCeti.singularChains ℤ).obj
      (bgTop (Multiplicative (ZMod (r ^ (m + 1)))))).homology 2) :=
    TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even 2 ⟨1, rfl⟩
  have huniv : modHomologySpaceRed r m _ 2 (universalBottClass r (m + 1)) =
      ((modH r m 2).map (bgMap incl)).hom (universalBottClass r m) := by
    apply bocksteinH2_injective_of_subsingleton_h2 r m
    rw [bocksteinH2_red, bocksteinH2_universalBottClass, ← bocksteinH2_naturality,
      bocksteinH2_universalBottClass]
    apply (TauCeti.classifyingSpaceFirstHomologyAddEquiv _).injective
    rw [map_nsmul, TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap, cyclicB1Generator,
      cyclicB1Generator, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of,
      ← ofMul_pow, ← map_pow]
    have : Fact (1 < r ^ m) := ⟨lt_of_lt_of_le (by omega)
      (le_trans hr (Nat.le_self_pow (Nat.ne_of_gt hm) r))⟩
    congr 2; change Multiplicative.ofAdd (r • (1 : ZMod (r ^ (m + 1)))) =
      Multiplicative.ofAdd ((r : ZMod (r ^ (m + 1))) * (ZMod.val (1 : ZMod (r ^ m)) : _))
    rw [ZMod.val_one, Nat.cast_one, mul_one, nsmul_eq_mul, mul_one]
  let f₁ := rootCyclicHom R r (m + 1) N hN ζ₁ hζ₁
  have hcomp : f₁.comp incl = rootCyclicHom R r m N hN ζ₀ hζ₀ := MonoidHom.ext fun x ↦ by
    change (rootUnitGL R N hN ζ₁) ^ ZMod.val ((r : ZMod (r ^ (m + 1))) *
      (ZMod.val (Multiplicative.toAdd x) : ZMod (r ^ (m + 1)))) = _
    have hlt : r * ZMod.val (Multiplicative.toAdd x) < r ^ (m + 1) :=
      (pow_succ' r m).symm ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by omega)
    rw [← Nat.cast_mul, ZMod.val_natCast_of_lt hlt, pow_mul]
    congr 1; rw [rootUnitGL, rootUnitGL, ← map_pow, ← map_pow, hcoh]
  have hstep := congrArg (fun ψ ↦ ψ.hom (universalBottClass r (m + 1)))
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map (zmodCoeffRed r m)).naturality (bgMap f₁))
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hstep
  calc modHomologyBGLRed R r m N 2 (bottElement R r (m + 1) N hN ζ₁ hζ₁)
      = ((modH r m 2).map (bgMap f₁)).hom (modHomologySpaceRed r m _ 2 _) := hstep
    _ = ((modH r m 2).map (bgMap incl) ≫ (modH r m 2).map (bgMap f₁)).hom _ := by rw [huniv]; rfl
    _ = _ := by rw [← Functor.map_comp, bgMap_comp, hcomp]; rfl

/-- **Galois equivariance**: `σ · β_m = c • β_m` (`\label{thm:sct-blb-bott-hom}`). -/
theorem modHomologyBGLMap_bottElement_galois (R : Type) [CommRing R] {r m N : ℕ} [NeZero (r ^ m)]
    (hN : 1 ≤ N) (ζ : Rˣ) (hζ : ζ ^ (r ^ m) = 1) (σ : R ≃+* R) (c : ℕ)
    (hσ : Units.map (σ.toRingHom : R →* R) ζ = ζ ^ c) :
    modHomologyBGLMap σ.toRingHom r m N 2 (bottElement R r m N hN ζ hζ) =
      c • bottElement R r m N hN ζ hζ := by
  let mulC : Multiplicative (ZMod (r ^ m)) →* Multiplicative (ZMod (r ^ m)) :=
    { toFun := (· ^ c), map_one' := one_pow c, map_mul' := fun a b ↦ mul_pow a b c }
  have : Subsingleton (((TauCeti.singularChains ℤ).obj
      (bgTop (Multiplicative (ZMod (r ^ m))))).homology 2) :=
    TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even 2 ⟨1, rfl⟩
  have huniv : ((modH r m 2).map (bgMap mulC)).hom (universalBottClass r m) =
      c • universalBottClass r m := by
    apply bocksteinH2_injective_of_subsingleton_h2 r m
    rw [← bocksteinH2_naturality, map_nsmul, bocksteinH2_universalBottClass]
    apply (TauCeti.classifyingSpaceFirstHomologyAddEquiv _).injective
    rw [TauCeti.classifyingSpaceFirstHomologyAddEquiv_homologyMap, map_nsmul, cyclicB1Generator,
      AddEquiv.apply_symm_apply]
    simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, Group.Abelianization.map_of,
      ← ofMul_pow, ← map_pow]; rfl
  let f := rootCyclicHom R r m N hN ζ hζ
  have hcomp : (mapGL σ.toRingHom N).comp f = f.comp mulC := MonoidHom.ext fun x ↦ by
    change mapGL σ.toRingHom N ((rootUnitGL R N hN ζ) ^ ZMod.val (Multiplicative.toAdd x)) =
      f (x ^ c)
    rw [map_pow f x c, map_pow, mapGL_rootUnitGL, hσ]
    change (rootUnitGL R N hN (ζ ^ c)) ^ ZMod.val (Multiplicative.toAdd x) =
      ((rootUnitGL R N hN ζ) ^ ZMod.val (Multiplicative.toAdd x)) ^ c
    rw [rootUnitGL, map_pow, map_pow, ← pow_mul, mul_comm, pow_mul]; rfl
  calc (((modH r m 2).map (bgMap f) ≫ (modH r m 2).map (bgMap (mapGL σ.toRingHom N))).hom _)
      = (((modH r m 2).map (bgMap mulC) ≫ (modH r m 2).map (bgMap f)).hom _) := by
        rw [← Functor.map_comp, ← Functor.map_comp, bgMap_comp, bgMap_comp, hcomp]
    _ = _ := by dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]; rw [huniv, map_nsmul]; rfl

/-! ### 6. Concrete Ground Realization over `ZMod 11` and Sharpness over `ℤ` -/

/-- Primitive `5`-th root of unity `4 ∈ (ZMod 11)ˣ` (`\label{thm:sct-blb-ground}`). -/
@[expose] def fifthRootZMod11 : (ZMod 11)ˣ := Units.mkOfMulEqOne 4 3 (by decide)

/-- **Ground realization** over `ZMod 11` (`r = 5, m = 1, N = 2`) (`\label{thm:sct-blb-ground}`). -/
theorem ground_browder_loday_bott_zmod11 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : NeZero (5 ^ 1) := ⟨by decide⟩
    IsUnit (6 : ZMod (5 ^ 1)) ∧ fifthRootZMod11 ^ (5 ^ 1) = 1 ∧ fifthRootZMod11 ≠ 1 ∧
    bottElement (ZMod 11) 5 1 2 (by decide) fifthRootZMod11 (by apply Units.ext; decide) ≠ 0 ∧
    (TauCeti.elementarySubgroup (Fin 2) (ZMod 11)).prod
        (TauCeti.elementarySubgroup (Fin 2) (ZMod 11)) ≤
      (TauCeti.elementarySubgroup (Fin (2 * 2)) (ZMod 11)).comap (kroneckerGL (ZMod 11) 2 2) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : NeZero (5 ^ 1) := ⟨by decide⟩
  have h5 : fifthRootZMod11 ^ (5 ^ 1) = 1 := by apply Units.ext; decide
  have hne1 : fifthRootZMod11 ≠ 1 := fun h ↦ absurd (congrArg Units.val h) (by decide)
  refine ⟨(isUnit_six_zmod_pow_iff_five_le (r := 5) (m := 1) le_rfl).mpr le_rfl,
    h5, hne1, fun hzero ↦ ?_, prod_elementarySubgroup_le_comap_kroneckerGL (ZMod 11) 2 2⟩
  have hb := bockstein_bottElement (ZMod 11) (r := 5) (m := 1) (N := 2) (by decide) (by decide)
    fifthRootZMod11 h5; rw [hzero, map_zero, map_zero] at hb
  have hdet := congrArg (fun a ↦ Group.Abelianization.lift
    (GeneralLinearGroup.det (n := Fin 2) (R := ZMod 11)) (Additive.toMul a)) hb
  simp only [toMul_zero, map_one, toMul_ofMul] at hdet
  exact hne1 (by simpa [det_rootUnitGL] using hdet : (1 : (ZMod 11)ˣ) = fifthRootZMod11).symm

/-- **Sharpness**: `1 ⊗ diag(-1, 1) ∉ E_2(ℤ)` (`\label{thm:sct-blb-sharpness}`). -/
theorem not_kroneckerGL_mem_elementarySubgroup_int_sharpness :
    kroneckerGL ℤ 1 2 (1, rootUnitGL ℤ 2 (by decide) (-1 : ℤˣ)) ∉
      TauCeti.elementarySubgroup (Fin (1 * 2)) ℤ := fun hmem ↦ by
  have hdet1 : GeneralLinearGroup.det
      (kroneckerGL ℤ 1 2 (1, rootUnitGL ℤ 2 (by decide) (-1 : ℤˣ))) = 1 := by
    rw [← PaperLib.Algebra.KTheory.AlgebraicK1.det_mk (C := ℤ) (n := 1 * 2),
      TauCeti.AlgebraicK1.mk_eq_one_iff.mpr
        ⟨1 * 2, le_rfl, by simpa [TauCeti.stabilizeGL_refl] using hmem⟩, map_one]
  rw [det_kroneckerGL, map_one, one_pow, one_mul, pow_one, det_rootUnitGL] at hdet1
  exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) hdet1) (by decide)

/-- **Sharpness over `ℤ`**: `ζ = 1` and `bottElement = 0` (`\label{thm:sct-blb-sharpness}`). -/
theorem bottElement_int_eq_zero_of_oddPrime {r m N : ℕ} [Fact r.Prime] [NeZero (r ^ m)]
    (hr : 5 ≤ r) (hN : 1 ≤ N) (ζ : ℤˣ) (hζ : ζ ^ (r ^ m) = 1) :
    ζ = 1 ∧ bottElement ℤ r m N hN ζ hζ = 0 := by
  have hζ1 : ζ = 1 := by
    rcases Int.units_eq_one_or ζ with rfl | rfl; · rfl
    have hodd : Odd (r ^ m) := Odd.pow (Nat.Prime.odd_of_ne_two Fact.out (by omega))
    have hneg : ((-1 : ℤˣ) ^ (r ^ m) : ℤ) = -1 := by simpa using hodd.neg_one_pow (α := ℤ)
    have h1 : ((-1 : ℤˣ) ^ (r ^ m) : ℤ) = 1 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) hζ; omega
  refine ⟨hζ1, ?_⟩; subst hζ1
  have htop : bgMap (rootCyclicHom ℤ r m N hN 1 hζ) =
      bgMap (1 : Multiplicative (ZMod (r ^ m)) →* PUnit) ≫ bgMap (1 : PUnit →* GL (Fin N) ℤ) := by
    rw [bgMap_comp]; congr 1; exact MonoidHom.ext fun _ ↦ by simp [rootCyclicHom, rootUnitGL]
  have : Subsingleton (((TauCeti.singularChains ℤ).obj (bgTop PUnit)).homology 2) :=
    TauCeti.subsingleton_classifyingSpace_singularHomology_int_of_even 2 ⟨1, rfl⟩
  have : Subsingleton (((TauCeti.singularChains ℤ).obj (bgTop PUnit)).homology 1) :=
    (TauCeti.classifyingSpaceFirstHomologyAddEquiv PUnit).toEquiv.subsingleton
  have hzero : ((modH r m 2).map (bgMap (1 : Multiplicative (ZMod (r ^ m)) →* PUnit))).hom
      (universalBottClass r m) = 0 := bocksteinH2_injective_of_subsingleton_h2 r m _
    (Subsingleton.elim _ _)
  unfold bottElement; rw [htop, Functor.map_comp]
  dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]; rw [hzero, map_zero]

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrowderLodayBott
