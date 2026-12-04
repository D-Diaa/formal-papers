/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
public import PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoSymbol

/-!
# Karoubi–Villamayor Simplicial Functoriality and Basepoint Augmentation

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems) the unconditional covariant functoriality of `mooreHomotopy`, `deltaGroup`, and
`AlgebraicK`, vertex augmentation vanishing on Moore cycles, and the mod-$r^m$ higher étale
Chern tower predicate:

1. **Unconditional Universe-Polymorphic Functoriality of `mooreHomotopy`**:
   proves that every `SimplicialGroupHom G H` maps `mooreCycles` to `mooreCycles`, `mooreHorns`
   to `mooreHorns`, `mooreBdry` to `mooreBdry`, and `mooreRels` to `mooreRels`, inducing a
   canonical additive homomorphism `mooreHomotopyMap` uniquely determined on cycle classes.
2. **Covariant Ring Functoriality of `deltaGroup` and `AlgebraicK` + Vertex Augmentation**:
   proves `map_comp_baryHom` for arbitrary ring homomorphisms `φ : A →+* B`, constructs
   `deltaGroupMap φ` and `algebraicKMap φ m : AlgebraicK A m →+ AlgebraicK B m` (plus ring
   isomorphism transport `algebraicKEquiv`), and proves that evaluating every coordinate at `0`
   (`augHom R (n + 1)`) annihilates all Moore cycles `x ∈ mooreCycles (deltaGroup R) n` in
   `StableGeneralLinearGroup R`.
3. **Mod-$r^m$ Higher Étale Chern Tower Predicate**:
   defines `HasModPowHigherChern F₀ i r` for `AlgebraicK (𝓞 F₀) (2 * i - 2)`.
-/

public noncomputable section

open Function IsDedekindDomain Matrix NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl
open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicCokerDescent
open PaperLib.NumberTheory.Iwasawa.SouleChern.PadicNakayamaTower
open PaperLib.NumberTheory.Iwasawa.SouleChern.TwistCorestriction
open PaperLib.NumberTheory.Iwasawa.SouleChern.WeightTwoSymbol
open scoped BigOperators NumberField

open PaperLib

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern

universe u v w

/-! ### 1. Unconditional Functoriality of `mooreCycles`, `mooreRels`, and `mooreHomotopy` -/

/-- Every `SimplicialGroupHom G H` maps `mooreCycles G n` into `mooreCycles H n`
(`\label{thm:sc-kmc-moore-func}`). -/
theorem map_mem_mooreCycles {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) {x : G.obj (n + 1)} (hx : x ∈ mooreCycles G n) :
    f.app (n + 1) x ∈ mooreCycles H n := by
  rw [mem_mooreCycles]
  intro j
  rw [← f.comm_face n j x, (mem_mooreCycles G n).mp hx j, map_one]

/-- Induced group homomorphism `mooreCycles G n →* mooreCycles H n` along `f : SimplicialGroupHom`
(`\label{thm:sc-kmc-moore-func}`). -/
@[expose] def mooreCyclesMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreCycles G n →* mooreCycles H n where
  toFun x := ⟨f.app (n + 1) x.1, map_mem_mooreCycles f n x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.1 b.1)

/-- `mooreCyclesMap f n` maps `mooreBdry G n` into `mooreBdry H n`
(`\label{thm:sc-kmc-moore-func}`). -/
theorem map_mooreBdry_le {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    (mooreBdry G n).map (mooreCyclesMap f n) ≤ mooreBdry H n := by
  rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
  have hyH : f.app (n + 2) y.1 ∈ mooreHorns H n := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← f.comm_face (n + 1) j.succ y.1, y.2.1 j, map_one]
    · rw [← f.comm_face (n + 1) 0 y.1]
      exact map_mem_mooreCycles f n y.2.2
  refine ⟨⟨f.app (n + 2) y.1, hyH⟩, Subgroup.mem_top _, Subtype.ext ?_⟩
  exact (f.comm_face (n + 1) 0 y.1).symm

/-- `mooreCyclesMap f n` maps `mooreRels G n` into `mooreRels H n`
(`\label{thm:sc-kmc-moore-func}`). -/
theorem mooreRels_le_comap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreRels G n ≤ (mooreRels H n).comap (mooreCyclesMap f n) := by
  have _ : ((mooreRels H n).comap (mooreCyclesMap f n)).Normal :=
    ⟨fun c hc g ↦ by
      rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
      exact (instMooreNormal H n).conj_mem _ hc _⟩
  refine Subgroup.normalClosure_le_normal ?_
  rintro c (hc | ⟨x, y, rfl⟩)
  · exact Subgroup.subset_normalClosure (Or.inl (map_mooreBdry_le f n ⟨c, hc, rfl⟩))
  · refine Subgroup.subset_normalClosure
      (Or.inr ⟨mooreCyclesMap f n x, mooreCyclesMap f n y, ?_⟩)
    simp only [map_mul, map_inv]

/-- Canonical unconditional induced homomorphism `mooreHomotopy G n →+ mooreHomotopy H n`
(`\label{thm:sc-kmc-moore-func}`). -/
@[expose] def mooreHomotopyMap {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) :
    mooreHomotopy G n →+ mooreHomotopy H n :=
  MonoidHom.toAdditive
    (QuotientGroup.map (mooreRels G n) (mooreRels H n)
      (mooreCyclesMap f n) (mooreRels_le_comap f n))

/-- Evaluation of `mooreHomotopyMap f n` on a Moore cycle class
(`\label{thm:sc-kmc-moore-func}`). -/
@[simp]
theorem mooreHomotopyMap_mk {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f : SimplicialGroupHom G H) (n : ℕ) (x : mooreCycles G n) :
    mooreHomotopyMap f n (Additive.ofMul (QuotientGroup.mk x)) =
      Additive.ofMul (QuotientGroup.mk (mooreCyclesMap f n x)) :=
  rfl

/-- Uniqueness of `mooreHomotopyMap f n` among homomorphisms acting componentwise on Moore cycle
classes (`\label{thm:sc-kmc-moore-func}`). -/
theorem mooreHomotopyMap_unique
    {G H : SimplicialGroup.{0}} (f : SimplicialGroupHom G H) (n : ℕ)
    {φ : mooreHomotopy G n →+ mooreHomotopy H n}
    (hφ : ∀ x : mooreCycles G n,
      ∃ hx : f.app (n + 1) x.1 ∈ mooreCycles H n,
        φ (Additive.ofMul (QuotientGroup.mk x)) =
          Additive.ofMul (QuotientGroup.mk ⟨f.app (n + 1) x.1, hx⟩)) :
    φ = mooreHomotopyMap f n := by
  ext q
  obtain ⟨c, rfl⟩ : ∃ c : mooreCycles G n ⧸ mooreRels G n, Additive.ofMul c = q :=
    ⟨Additive.toMul q, rfl⟩
  induction c using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨hx, hval⟩ := hφ x
    rw [hval, mooreHomotopyMap_mk]
    rfl

/-! ### 2. Functoriality of `deltaGroup` and `AlgebraicK` + Basepoint Augmentation -/

/-- Naturality `(MvPolynomial.map φ).comp (baryHom A θ) = (baryHom B θ).comp (MvPolynomial.map φ)`
along any ring homomorphism `φ : A →+* B` (`\label{thm:sc-kmc-karoubi-func}`). -/
theorem map_comp_baryHom {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {p q : ℕ} (θ : Fin (p + 1) →o Fin (q + 1)) :
    (MvPolynomial.map φ).comp (baryHom A θ) = (baryHom B θ).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext'
  · ext a
    simp
  · intro b
    rw [RingHom.comp_apply, baryHom_gen, RingHom.comp_apply, MvPolynomial.map_X, baryHom_gen,
      map_add, map_sum]
    congr 1
    · by_cases h0 : b.val < (θ 0).val
      · simp only [h0, ite_true, map_one]
      · simp only [h0, ite_false, map_zero]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc : (θ c.castSucc).val ≤ b.val ∧ b.val < (θ c.succ).val
      · simp only [hc, and_self, ite_true, MvPolynomial.map_X]
      · simp only [hc, ite_false, map_zero]

/-- Covariant `SimplicialGroupHom` `deltaGroup A → deltaGroup B` induced by `φ : A →+* B`
(`\label{thm:sc-kmc-karoubi-func}`). -/
@[expose] def deltaGroupMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    SimplicialGroupHom (deltaGroup A) (deltaGroup B) where
  app k := stableMap (MvPolynomial.map φ)
  comm_face k j x := by
    let xGL : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (k + 1)) A) := x
    have h₁ := DFunLike.congr_fun
      (stableMap_comp (MvPolynomial.map φ) (baryHom A (cofaceOrder k j))) xGL
    have h₂ := DFunLike.congr_fun
      (stableMap_comp (baryHom B (cofaceOrder k j)) (MvPolynomial.map φ)) xGL
    dsimp only [MonoidHom.comp_apply] at h₁ h₂
    change (stableMap (MvPolynomial.map φ)) ((stableMap (baryHom A (cofaceOrder k j))) xGL) =
      (stableMap (baryHom B (cofaceOrder k j))) ((stableMap (MvPolynomial.map φ)) xGL)
    rw [h₁, h₂, map_comp_baryHom]

/-- Covariant homomorphism `AlgebraicK A m →+ AlgebraicK B m` induced by `φ : A →+* B` across all
degrees `m : ℕ` (`\label{thm:sc-kmc-karoubi-func}`). -/
@[expose] def algebraicKMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    ∀ m : ℕ, AlgebraicK A m →+ AlgebraicK B m
  | 0 => 0
  | 1 => 0
  | n + 2 => mooreHomotopyMap (deltaGroupMap φ) n

/-- Identity functoriality `algebraicKMap (RingHom.id A) m = AddMonoidHom.id _`
(`\label{thm:sc-kmc-karoubi-func}`). -/
@[simp]
theorem algebraicKMap_id (A : Type u) [CommRing A] :
    ∀ m : ℕ, algebraicKMap (RingHom.id A) m = AddMonoidHom.id (AlgebraicK A m)
  | 0 => AddMonoidHom.ext fun _ ↦ @Subsingleton.elim PUnit inferInstance _ _
  | 1 => AddMonoidHom.ext fun _ ↦ @Subsingleton.elim PUnit inferInstance _ _
  | n + 2 => by
      ext q
      obtain ⟨c, rfl⟩ : ∃ c : mooreCycles (deltaGroup A) n ⧸ mooreRels (deltaGroup A) n,
          Additive.ofMul c = q := ⟨Additive.toMul q, rfl⟩
      induction c using QuotientGroup.induction_on with
      | H x =>
        change mooreHomotopyMap (deltaGroupMap (RingHom.id A)) n
            (Additive.ofMul (QuotientGroup.mk x)) = Additive.ofMul (QuotientGroup.mk x)
        rw [mooreHomotopyMap_mk]
        have hid : (deltaGroupMap (RingHom.id A)).app (n + 1) x.1 = x.1 := by
          let xGL : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (n + 1)) A) := x.1
          have hmap : MvPolynomial.map (RingHom.id A) =
              RingHom.id (MvPolynomial (Fin (n + 1)) A) :=
            MvPolynomial.ringHom_ext'
              (RingHom.ext fun _ ↦ MvPolynomial.map_C _ _)
              fun _ ↦ MvPolynomial.map_X _ _
          change stableMap (MvPolynomial.map (RingHom.id A)) xGL = xGL
          rw [hmap, stableMap_id, MonoidHom.id_apply]
        congr 2
        exact Subtype.ext hid

/-- Composition functoriality `algebraicKMap (ψ.comp φ) m =
(algebraicKMap ψ m).comp (algebraicKMap φ m)` (`\label{thm:sc-kmc-karoubi-func}`). -/
theorem algebraicKMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (ψ : B →+* C) (φ : A →+* B) :
    ∀ m : ℕ, algebraicKMap (ψ.comp φ) m = (algebraicKMap ψ m).comp (algebraicKMap φ m)
  | 0 => AddMonoidHom.ext fun _ ↦ @Subsingleton.elim PUnit inferInstance _ _
  | 1 => AddMonoidHom.ext fun _ ↦ @Subsingleton.elim PUnit inferInstance _ _
  | n + 2 => by
      ext q
      obtain ⟨c, rfl⟩ : ∃ c : mooreCycles (deltaGroup A) n ⧸ mooreRels (deltaGroup A) n,
          Additive.ofMul c = q := ⟨Additive.toMul q, rfl⟩
      induction c using QuotientGroup.induction_on with
      | H x =>
        change mooreHomotopyMap (deltaGroupMap (ψ.comp φ)) n
            (Additive.ofMul (QuotientGroup.mk x)) =
          mooreHomotopyMap (deltaGroupMap ψ) n
            (mooreHomotopyMap (deltaGroupMap φ) n (Additive.ofMul (QuotientGroup.mk x)))
        rw [mooreHomotopyMap_mk, mooreHomotopyMap_mk, mooreHomotopyMap_mk]
        have hcomp : (deltaGroupMap (ψ.comp φ)).app (n + 1) x.1 =
            (deltaGroupMap ψ).app (n + 1) ((deltaGroupMap φ).app (n + 1) x.1) := by
          let xGL : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (n + 1)) A) := x.1
          have hm : MvPolynomial.map (ψ.comp φ) =
              ((MvPolynomial.map ψ).comp (MvPolynomial.map φ) :
                MvPolynomial (Fin (n + 1)) A →+* MvPolynomial (Fin (n + 1)) C) :=
            MvPolynomial.ringHom_ext'
              (RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, MvPolynomial.map_C])
              fun b ↦ by simp only [RingHom.comp_apply, MvPolynomial.map_X]
          change stableMap (MvPolynomial.map (ψ.comp φ)) xGL =
            stableMap (MvPolynomial.map ψ) (stableMap (MvPolynomial.map φ) xGL)
          rw [hm, ← stableMap_comp]
          rfl
        congr 2
        exact Subtype.ext hcomp

/-- Additive isomorphism `AlgebraicK A m ≃+ AlgebraicK B m` induced by any ring equivalence
`e : A ≃+* B` (`\label{thm:sc-kmc-karoubi-func}`). -/
@[expose] def algebraicKEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (m : ℕ) :
    AlgebraicK A m ≃+ AlgebraicK B m :=
  AddMonoidHom.toAddEquiv
    (algebraicKMap e.toRingHom m)
    (algebraicKMap e.symm.toRingHom m)
    (by
      rw [← algebraicKMap_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from
        RingHom.ext e.symm_apply_apply, algebraicKMap_id])
    (by
      rw [← algebraicKMap_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from
        RingHom.ext e.apply_symm_apply, algebraicKMap_id])

/-- Origin evaluation ring homomorphism `MvPolynomial (Fin k) R →+* R` sending every coordinate
`X_b` to `0` (`\label{thm:sc-kmc-augmentation}`). -/
@[expose] def augHom (R : Type u) [CommRing R] (k : ℕ) : MvPolynomial (Fin k) R →+* R :=
  MvPolynomial.eval 0

/-- Compatibility `(augHom R k).comp (baryHom R (cofaceOrder k (Fin.last (k + 1)))) =
augHom R (k + 1)` (`\label{thm:sc-kmc-augmentation}`). -/
theorem augHom_comp_last_coface (R : Type u) [CommRing R] (k : ℕ) :
    (augHom R k).comp (baryHom R (cofaceOrder k (Fin.last (k + 1)))) = augHom R (k + 1) := by
  apply MvPolynomial.ringHom_ext'
  · ext r
    unfold augHom
    simp
  · intro b
    rw [RingHom.comp_apply, baryHom_gen, augHom, augHom, MvPolynomial.eval_X, Pi.zero_apply,
      map_add, map_sum]
    have h0 : ((cofaceOrder k (Fin.last (k + 1))) 0).val = 0 := by
      change ((Fin.last (k + 1)).succAbove 0).val = 0
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last 0), Fin.val_castSucc, Fin.val_zero]
    have hnot0 : ¬ (b.val < ((cofaceOrder k (Fin.last (k + 1))) 0).val) := by
      rw [h0]
      exact Nat.not_lt_zero b.val
    simp only [hnot0, ite_false, map_zero, zero_add]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : ((cofaceOrder k (Fin.last (k + 1))) c.castSucc).val ≤ b.val ∧
        b.val < ((cofaceOrder k (Fin.last (k + 1))) c.succ).val
    · simp only [hc, and_self, ite_true, MvPolynomial.eval_X, Pi.zero_apply]
    · simp only [hc, ite_false, map_zero]

/-- **Basepoint Origin Augmentation Vanishing on `mooreCycles (deltaGroup R) n`**:
every polynomial matrix Moore cycle `x ∈ mooreCycles (deltaGroup R) n` evaluates at the origin
`X_0 = ⋯ = X_n = 0` to `1` in `StableGeneralLinearGroup R`
(`\label{thm:sc-kmc-augmentation}`). -/
theorem stableMap_augHom_mooreCycle_eq_one (R : Type u) [CommRing R] (n : ℕ)
    (x : mooreCycles (deltaGroup R) n) :
    stableMap (augHom R (n + 1)) x.1 = 1 := by
  let xGL : TauCeti.StableGeneralLinearGroup (MvPolynomial (Fin (n + 1)) R) := x.1
  have hfaceGL : stableMap (baryHom R (cofaceOrder n (Fin.last (n + 1)))) xGL = 1 :=
    (mem_mooreCycles (deltaGroup R) n).mp x.2 (Fin.last (n + 1))
  have hcomp := DFunLike.congr_fun
    (stableMap_comp (augHom R n) (baryHom R (cofaceOrder n (Fin.last (n + 1))))) xGL
  dsimp only [MonoidHom.comp_apply] at hcomp
  change stableMap (augHom R (n + 1)) xGL = 1
  rw [← augHom_comp_last_coface R n, ← hcomp, hfaceGL, map_one]

/-! ### 3. Mod-$r^m$ Higher Étale Chern Tower Predicate -/

/-- Coherent mod-$r^m$ Soulé étale Chern tower predicate from `AlgebraicK (𝓞 F₀) (2 * i - 2)` into
`MinLocusModPowH2 F₀ r (i : ℤ) m` with `(2 * i)!`-annihilated levelwise cokernels
(`\label{def:sc-kmc-higher-bridge}`). -/
@[expose] def HasModPowHigherChern (F₀ : Type) [Field F₀] [NumberField F₀]
    (i r : ℕ) [Fact r.Prime] : Prop :=
  ∃ chMod : ∀ m : ℕ, AlgebraicK (𝓞 F₀) (2 * i - 2) →+ MinLocusModPowH2 F₀ r (i : ℤ) m,
    IsCoherentChernTower F₀ r (i : ℤ) chMod ∧
      ∀ (m : ℕ) (y : MinLocusModPowH2 F₀ r (i : ℤ) m),
        (2 * i).factorial • y ∈ (chMod m).range

/-! ### 4. Concrete Functoriality Examples over `ℤ` and `ℚ` -/

/-- Concrete ground verification exercising `algebraicKMap`, `algebraicKEquiv`, and
`stableMap_augHom_mooreCycle_eq_one` over `ℤ` and `ℚ` (`\label{prop:sc-kmc-ground}`). -/
theorem karoubi_simplicial_functoriality_examples :
    algebraicKMap (algebraMap (𝓞 ℚ) ℚ) 4 0 = 0 ∧
      algebraicKEquiv (RingEquiv.refl (𝓞 ℚ)) 4 0 = 0 ∧
      stableMap (augHom ℤ 3) ((1 : mooreCycles (deltaGroup ℤ) 2).1) = 1 :=
  ⟨map_zero _, map_zero _, stableMap_augHom_mooreCycle_eq_one ℤ 2 1⟩

end PaperLib.NumberTheory.Iwasawa.SouleChern.KaroubiMooreChern
