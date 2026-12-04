/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic

import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Equivariant Locally Free Rank-`1` Bundles and Étale Picard Classes

Following A. Grothendieck (*Bull. Soc. Math. France* **86** (1958), 137–154; SGA 4, Exposés IV &
VIII), J. S. Milne (*Étale Cohomology*, Princeton Math. Ser. **33**, 1980, Ch. II–III), and
W. Fulton (*Intersection Theory*, 2nd ed., Springer, 1998, Ch. 3), this module develops the
functor-of-points theory of equivariant line bundles (`EquivAffineLine`) on any scheme `(X, ρ)`
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
rank-`1` trivialization algebra (`trivRatio`, `pullTriv`), bundle operations (`Iso`, `trivial`,
`pullback`, `restrict`, `tensor`, `exists_away_triv`), canonical `𝔾_m`-extensions and Picard
classes (`picClass`) with cocycle comparison, isomorphism invariance, tensor additivity, group
restriction, scheme pullback, `r = 3, 5` ground realizations, and sharpness.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite AlgebraicGeometry
  AlgebraicGeometry.Scheme Module
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
  PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
open Additive (ofMul toMul)
open scoped TensorProduct BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivLineBundle

universe u

private abbrev Ab := AddCommGrpCat.{u}
private abbrev ZAb : Ab.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev ET := @equivEtaleTopology
private abbrev EAt := @equivAffineTopology
private abbrev EAf := @EquivAffineEtale
private abbrev EBC := @equivBaseChangeFunctor
private abbrev gS := @gmEquivEtaleSheaf
private abbrev cZ {C : Type (u + 1)} [Category.{u} C] : Cᵒᵖ ⥤ Ab.{u} := (Functor.const _).obj ZAb
private abbrev Eeq {H : Type u} [Group H] {X : Scheme.{u}} (ρ : H →* Aut X) :=
  equivAffineSheafEquiv H X ρ Ab.{u}
private abbrev ZSh {H : Type u} [Group H] {X : Scheme.{u}} (ρ : H →* Aut X) :=
  (constantSheaf (ET H X ρ) Ab.{u}).obj ZAb.{u}
private abbrev cA := @congrArg
private abbrev uE {M : Type*} [Monoid M] {a b : Mˣ} (h : a.1 = b.1) : a = b := Units.ext h
private lemma aE {A B : Ab.{u}} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)
private lemma addEquiv₀_equivConstOne (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) :
    Abelian.Ext.addEquiv₀ (equivConstOne H X ρ) = 𝟙 (ZSh ρ) := AddEquiv.apply_symm_apply _ _
private lemma equivCohomRestrict_eq {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (G : Sheaf (ET H₂ X ρ) Ab.{u}) (q : ℕ) :
    equivCohomRestrict ρ φ G q =
      Sheaf.H.pullback (equivSheafRestrict ρ φ Ab.{u}) (equivConstRestrict ρ φ ZAb.{u}) G q := rfl
local notation "ofR[" f "]" => CommRingCat.ofHom f
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)
local notation "ofH[" f "]" => AddCommGrpCat.ofHom f

/-! ### 1. Rank-`1` Trivialization Algebra and Extension Presheaf Fibers -/

section RankOneAlgebra
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

section SingleMod
variable {M : Type u} [AddCommGroup M] [Module A M]

/-- Transition unit `e₁ (e₂⁻¹ 1) ∈ Aˣ` relating two trivializations of a rank-`1` `A`-module. -/
@[expose] def trivRatio (e₁ e₂ : M ≃ₗ[A] A) : Aˣ where
  val := e₁ (e₂.symm 1); inv := e₂ (e₁.symm 1)
  val_inv := by
    have h := cA e₂ (show e₂.symm 1 = e₁ (e₂.symm 1) • e₁.symm 1 from e₁.injective (by simp))
    rw [e₂.apply_symm_apply, map_smul, smul_eq_mul] at h; exact h.symm
  inv_val := by
    have h := cA e₁ (show e₁.symm 1 = e₂ (e₁.symm 1) • e₂.symm 1 from e₂.injective (by simp))
    rw [e₁.apply_symm_apply, map_smul, smul_eq_mul] at h; exact h.symm

/-- `trivRatio` of a trivialization with itself is `1`. -/
@[simp] theorem trivRatio_self (e : M ≃ₗ[A] A) : trivRatio e e = 1 := uE (by simp [trivRatio])

/-- Cocycle multiplicativity of `trivRatio`. -/
theorem trivRatio_mul (e₁ e₂ e₃ : M ≃ₗ[A] A) :
    trivRatio e₁ e₂ * trivRatio e₂ e₃ = trivRatio e₁ e₃ := uE <| by
  have h := cA e₁ (show e₃.symm 1 = e₂ (e₃.symm 1) • e₂.symm 1 from e₂.injective (by simp))
  rw [map_smul, smul_eq_mul] at h; simpa [trivRatio, mul_comm] using h.symm

/-- Two rank-`1` trivializations agreeing on `1` under `.symm` are equal. -/
theorem pullTriv_eq_of_symm_one {e₁ e₂ : M ≃ₗ[A] A} (h : e₁.symm 1 = e₂.symm 1) : e₁ = e₂ :=
  LinearEquiv.symm_bijective.injective <| LinearEquiv.ext fun a ↦ by
    rw [show e₁.symm a = a • e₁.symm 1 by rw [← map_smul, smul_eq_mul, mul_one],
      show e₂.symm a = a • e₂.symm 1 by rw [← map_smul, smul_eq_mul, mul_one], h]

end SingleMod

private def tE (A' : Type u) [CommRing A'] (M : Type u) [AddCommGroup M] [Module A' M] :
    AddSubgroup (ULift.{u} ℤ × Additive A'ˣ) where
  carrier := { p | ¬Nonempty (M ≃ₗ[A'] A') → p.1 = 0 }
  zero_mem' _ := rfl
  add_mem' ha hb h := by simp [ha h, hb h]
  neg_mem' ha h := by simp [ha h]
private def tEIncl (A' : Type u) [CommRing A'] (M : Type u) [AddCommGroup M] [Module A' M] :
    AddCommGrpCat.of (Additive A'ˣ) ⟶ AddCommGrpCat.of (tE A' M) :=
  ofH[⟨⟨fun c ↦ ⟨(0, c), fun _ ↦ rfl⟩, rfl⟩, fun _ _ ↦ rfl⟩]
private def tEProj (A' : Type u) [CommRing A'] (M : Type u) [AddCommGroup M] [Module A' M] :
    AddCommGrpCat.of (tE A' M) ⟶ ZAb.{u} := ofH[⟨⟨fun p ↦ p.1.1, rfl⟩, fun _ _ ↦ rfl⟩]
private def tEMk {M : Type u} [AddCommGroup M] [Module A M]
    (d : ULift.{u} ℤ) (e₀ : M ≃ₗ[A] A) : tE A M := ⟨(d, 0), fun h ↦ absurd ⟨e₀⟩ h⟩
private lemma tEIncl_inj (A' : Type u) [CommRing A'] (M : Type u) [AddCommGroup M] [Module A' M] :
    Function.Injective (tEIncl A' M).hom := fun _ _ hab ↦ cA (fun p : tE A' M ↦ p.1.2) hab
private lemma tE_exact (A' : Type u) [CommRing A'] (M : Type u) [AddCommGroup M] [Module A' M]
    (p : tE A' M) (hp : (tEProj A' M).hom p = 0) : ∃ c : Additive A'ˣ, (tEIncl A' M).hom c = p :=
  ⟨p.1.2, Subtype.ext (Prod.ext hp.symm rfl)⟩

section TwoMod
variable {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [Module.Finite B N] [Module.Projective B N]

/-- Transport a trivialization `e : M ≃ₗ[A] A` along a spanning `f`-semilinear map. -/
def pullTriv (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) (f : A →+* B) (φ : M →ₛₗ[f] N)
    (hφ : Submodule.span B (Set.range φ) = ⊤) (e : M ≃ₗ[A] A) : N ≃ₗ[B] B :=
  let g : B →ₗ[B] N := LinearMap.toSpanSingleton B N (φ (e.symm 1))
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hφ, Submodule.span_le]
    rintro _ ⟨m, rfl⟩; refine ⟨f (e m), ?_⟩
    have hm : m = e m • e.symm 1 := e.injective (by simp)
    change f (e m) • φ (e.symm 1) = φ m; rw [← map_smulₛₗ, ← hm]
  (LinearEquiv.ofBijective g (bijective_of_surjective_of_rankAtStalk_eq hsurj fun m _ ↦ by
    rw [hN ⟨m, inferInstance⟩, congrFun (rankAtStalk_eq_of_equiv
      (LinearEquiv.funUnique (Fin 1) B B).symm) ⟨m, inferInstance⟩, rankAtStalk_fin_fun])).symm

/-- `pullTriv` sends `1` to `φ (e⁻¹ 1)`. -/
@[simp] theorem pullTriv_symm_one (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) (f : A →+* B)
    (φ : M →ₛₗ[f] N) (hφ : Submodule.span B (Set.range φ) = ⊤) (e : M ≃ₗ[A] A) :
    (pullTriv hN f φ hφ e).symm 1 = φ (e.symm 1) := one_smul B _

/-- Base-change compatibility of `trivRatio` under `pullTriv`. -/
theorem trivRatio_pullTriv (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) (f : A →+* B)
    (φ : M →ₛₗ[f] N) (hφ : Submodule.span B (Set.range φ) = ⊤) (e₁ e₂ : M ≃ₗ[A] A) :
    trivRatio (pullTriv hN f φ hφ e₁) (pullTriv hN f φ hφ e₂) =
      Units.map f.toMonoidHom (trivRatio e₁ e₂) := uE <| by
  change (pullTriv hN f φ hφ e₁) ((pullTriv hN f φ hφ e₂).symm 1) = f (e₁ (e₂.symm 1))
  rw [pullTriv_symm_one]
  have h : e₂.symm 1 = e₁ (e₂.symm 1) • e₁.symm 1 := e₁.injective (by simp)
  conv_lhs => rw [h]
  rw [map_smulₛₗ, ← pullTriv_symm_one hN f φ hφ e₁, map_smul, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]

private def tERatio (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) (f : A →+* B)
    (φ : M →ₛₗ[f] N) (hφ : Submodule.span B (Set.range φ) = ⊤) : Bˣ := by
  classical
  exact if hM : Nonempty (M ≃ₗ[A] A) then
    trivRatio (pullTriv hN f φ hφ hM.some)
      (⟨pullTriv hN f φ hφ hM.some⟩ : Nonempty (N ≃ₗ[B] B)).some
  else 1
private def tEMap (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) (f : A →+* B) (φ : M →ₛₗ[f] N)
    (hφ : Submodule.span B (Set.range φ) = ⊤) :
    AddCommGrpCat.of (tE A M) ⟶ AddCommGrpCat.of (tE B N) :=
  let r := tERatio hN f φ hφ
  ofH[⟨⟨fun p ↦ ⟨(p.1.1, ofMul (r ^ p.1.1.down * Units.map f.toMonoidHom p.1.2.toMul)),
      fun hNn ↦ p.2 fun hM ↦ hNn ⟨pullTriv hN f φ hφ hM.some⟩⟩,
    Subtype.ext <| Prod.ext rfl <| toMul.injective <| by simp⟩,
    fun _ _ ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by
      simp only [AddSubgroup.coe_add, Prod.fst_add, ULift.add_down, Prod.snd_add, toMul_add,
        toMul_ofMul, zpow_add, map_mul]; ac_rfl⟩]
private lemma tEMap_congr (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) {f₁ f₂ : A →+* B}
    (hf : f₁ = f₂) {φ₁ : M →ₛₗ[f₁] N} {φ₂ : M →ₛₗ[f₂] N} (hφeq : ∀ x, φ₁ x = φ₂ x)
    (hφ₁ : Submodule.span B (Set.range φ₁) = ⊤) (hφ₂ : Submodule.span B (Set.range φ₂) = ⊤) :
    tEMap hN f₁ φ₁ hφ₁ = tEMap hN f₂ φ₂ hφ₂ := by
  subst hf; obtain rfl : φ₁ = φ₂ := LinearMap.ext hφeq; rfl
private lemma tEIncl_nat (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) (f : A →+* B)
    (φ : M →ₛₗ[f] N) (hφ : Submodule.span B (Set.range φ) = ⊤) :
    tEIncl A M ≫ tEMap hN f φ hφ = ofH[(Units.map f.toMonoidHom).toAdditive] ≫ tEIncl B N :=
  aE fun _ ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by simp [tEIncl, tEMap]
end TwoMod

private lemma tEMap_id {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.Projective A M] (hM : ∀ p : PrimeSpectrum A, rankAtStalk M p = 1)
    (φ : M →ₛₗ[RingHom.id A] M) (hφid : ∀ x, φ x = x) (hφ : Submodule.span A (Set.range φ) = ⊤) :
    tEMap hM (RingHom.id A) φ hφ = 𝟙 _ := by
  have hr : tERatio hM (RingHom.id A) φ hφ = 1 := by
    unfold tERatio; split_ifs with h
    · rw [pullTriv_eq_of_symm_one ((pullTriv_symm_one hM _ φ hφ h.some).trans (hφid _))]
      exact trivRatio_self _
    · rfl
  exact aE fun p ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by
    change tERatio hM _ φ hφ ^ p.1.1.down * Units.map (RingHom.id A).toMonoidHom p.1.2.toMul = _
    rw [hr, one_zpow, one_mul]; exact uE rfl
private lemma tEMap_comp {M N P : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module B N] [AddCommGroup P] [Module C P] [Module.Finite B N] [Module.Projective B N]
    [Module.Finite C P] [Module.Projective C P] (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1)
    (hP : ∀ p : PrimeSpectrum C, rankAtStalk P p = 1) (f₁ : B →+* C) (f₂ : A →+* B)
    (φ₁ : N →ₛₗ[f₁] P) (φ₂ : M →ₛₗ[f₂] N) (φ₁₂ : M →ₛₗ[f₁.comp f₂] P)
    (hcomp : ∀ x, φ₁₂ x = φ₁ (φ₂ x)) (hφ₁ : Submodule.span C (Set.range φ₁) = ⊤)
    (hφ₂ : Submodule.span B (Set.range φ₂) = ⊤) (hφ₁₂ : Submodule.span C (Set.range φ₁₂) = ⊤) :
    tEMap hP (f₁.comp f₂) φ₁₂ hφ₁₂ = tEMap hN f₂ φ₂ hφ₂ ≫ tEMap hP f₁ φ₁ hφ₁ :=
  aE fun p ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by
    change tERatio hP _ φ₁₂ hφ₁₂ ^ p.1.1.down * _ =
      tERatio hP f₁ φ₁ hφ₁ ^ p.1.1.down *
        Units.map f₁.toMonoidHom (tERatio hN f₂ φ₂ hφ₂ ^ p.1.1.down * _)
    rw [map_mul, map_zpow, ← mul_assoc, ← mul_zpow]
    by_cases hM : Nonempty (M ≃ₗ[A] A)
    · have hN' : Nonempty (N ≃ₗ[B] B) := ⟨pullTriv hN f₂ φ₂ hφ₂ hM.some⟩
      have hpC : pullTriv hP (f₁.comp f₂) φ₁₂ hφ₁₂ hM.some =
          pullTriv hP f₁ φ₁ hφ₁ (pullTriv hN f₂ φ₂ hφ₂ hM.some) := pullTriv_eq_of_symm_one <| by
        rw [pullTriv_symm_one, pullTriv_symm_one, pullTriv_symm_one, hcomp]
      have hr : tERatio hP (f₁.comp f₂) φ₁₂ hφ₁₂ =
          tERatio hP f₁ φ₁ hφ₁ * Units.map f₁.toMonoidHom (tERatio hN f₂ φ₂ hφ₂) := by
        simp only [tERatio, hM, hN', ↓reduceDIte, ← trivRatio_pullTriv hP f₁ φ₁ hφ₁,
          mul_comm (trivRatio (pullTriv hP f₁ φ₁ hφ₁ hN'.some) _), trivRatio_mul, hpC]
      rw [hr]; congr 1
    · simp only [show p.1.1.down = 0 from cA ULift.down (p.2 hM), zpow_zero, one_mul]; exact uE rfl

/-- A finite free `B`-module of constant stalk rank `1` is isomorphic to `B`. -/
theorem nonempty_linearEquiv_of_free_rank_one {N : Type u} [AddCommGroup N] [Module B N]
    [Module.Finite B N] [Module.Free B N] (hN : ∀ p : PrimeSpectrum B, rankAtStalk N p = 1) :
    Nonempty (N ≃ₗ[B] B) := by
  rcases subsingleton_or_nontrivial B with _ | _
  · have : Subsingleton N := Module.subsingleton B N
    exact ⟨⟨⟨⟨fun _ ↦ 0, fun _ _ ↦ (add_zero 0).symm⟩, fun _ _ ↦ Subsingleton.elim _ _⟩,
      fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · obtain ⟨m, hm⟩ := Ideal.exists_maximal B; let ι := Module.Free.ChooseBasisIndex B N
    have : Fintype ι := Module.Free.ChooseBasisIndex.fintype B N
    let eFin : N ≃ₗ[B] (Fin (Fintype.card ι) → B) := (Module.Free.chooseBasis B N).repr.trans
      ((Finsupp.linearEquivFunOnFinite B B ι).trans (LinearEquiv.funCongrLeft B B
        (Fintype.equivFin ι).symm))
    have hcard : Fintype.card ι = 1 := by
      have h1 := congrFun (rankAtStalk_eq_of_equiv eFin) ⟨m, hm.isPrime⟩
      rw [hN ⟨m, hm.isPrime⟩, rankAtStalk_fin_fun] at h1; exact h1.symm
    exact ⟨eFin.trans ((LinearEquiv.funCongrLeft B B (finCongr hcard).symm).trans
      (LinearEquiv.funUnique (Fin 1) B B))⟩

section TensorAlg
variable {M₁ M₂ : Type u} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]

private def tensorTriv (e₁ : M₁ ≃ₗ[A] A) (e₂ : M₂ ≃ₗ[A] A) : (M₁ ⊗[A] M₂) ≃ₗ[A] A :=
  (TensorProduct.congr e₁ e₂).trans (TensorProduct.lid A A)
private lemma trivRatio_tensorTriv (e₁ e₁' : M₁ ≃ₗ[A] A) (e₂ e₂' : M₂ ≃ₗ[A] A) :
    trivRatio (tensorTriv e₁ e₂) (tensorTriv e₁' e₂') = trivRatio e₁ e₁' * trivRatio e₂ e₂' :=
  uE rfl
end TensorAlg

private def tEPairGrp (A' : Type u) [CommRing A'] (M₁ M₂ : Type u) [AddCommGroup M₁] [Module A' M₁]
    [AddCommGroup M₂] [Module A' M₂] : AddSubgroup (tE A' M₁ × tE A' M₂) where
  carrier := { q | q.1.1.1 = q.2.1.1 }; zero_mem' := rfl
  add_mem' ha hb := congrArg₂ (· + ·) ha hb; neg_mem' ha := cA Neg.neg ha
private def tETensorRatio (A' : Type u) [CommRing A'] (M₁ M₂ : Type u) [AddCommGroup M₁]
    [Module A' M₁] [AddCommGroup M₂] [Module A' M₂] : A'ˣ := by
  classical
  exact if h : Nonempty (M₁ ≃ₗ[A'] A') ∧ Nonempty (M₂ ≃ₗ[A'] A') then
    trivRatio (tensorTriv h.1.some h.2.some)
      (⟨tensorTriv h.1.some h.2.some⟩ : Nonempty ((M₁ ⊗[A'] M₂) ≃ₗ[A'] A')).some
  else 1
private def tETensorHom (A' : Type u) [CommRing A'] (M₁ M₂ : Type u) [AddCommGroup M₁]
    [Module A' M₁] [AddCommGroup M₂] [Module A' M₂] :
    AddCommGrpCat.of (tEPairGrp A' M₁ M₂) ⟶ AddCommGrpCat.of (tE A' (M₁ ⊗[A'] M₂)) :=
  let r := tETensorRatio A' M₁ M₂
  ofH[⟨⟨fun q ↦ ⟨(q.1.1.1.1, ofMul (r ^ q.1.1.1.1.down * q.1.1.1.2.toMul * q.1.2.1.2.toMul)),
      fun hNn ↦ by
        by_contra hd; have h1 : Nonempty (M₁ ≃ₗ[A'] A') := by by_contra h1'; exact hd (q.1.1.2 h1')
        have h2 : Nonempty (M₂ ≃ₗ[A'] A') := by by_contra h2'; exact hd (q.2.trans (q.1.2.2 h2'))
        exact hNn ⟨tensorTriv h1.some h2.some⟩⟩,
    Subtype.ext <| Prod.ext rfl <| toMul.injective <| by simp⟩,
    fun _ _ ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by
      simp only [AddSubgroup.coe_add, Prod.fst_add, ULift.add_down, Prod.snd_add, toMul_add,
        toMul_ofMul, zpow_add]; ac_rfl⟩]
private lemma tETensorHom_incl (A' : Type u) [CommRing A'] (M₁ M₂ : Type u) [AddCommGroup M₁]
    [Module A' M₁] [AddCommGroup M₂] [Module A' M₂] (c₁ c₂ : Additive A'ˣ) :
    (tETensorHom A' M₁ M₂).hom ⟨((tEIncl A' M₁).hom c₁, (tEIncl A' M₂).hom c₂), rfl⟩ =
      (tEIncl A' (M₁ ⊗[A'] M₂)).hom (c₁ + c₂) :=
  Subtype.ext <| Prod.ext rfl <| toMul.injective <| by simp [tETensorHom, tEIncl]
private lemma tETensorHom_nat {M₁ M₂ N₁ N₂ : Type u}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup N₁] [Module B N₁] [AddCommGroup N₂] [Module B N₂]
    [Module.Finite B N₁] [Module.Projective B N₁] [Module.Finite B N₂] [Module.Projective B N₂]
    [Module.Projective B (N₁ ⊗[B] N₂)]
    (hN₁ : ∀ p : PrimeSpectrum B, rankAtStalk N₁ p = 1)
    (hN₂ : ∀ p : PrimeSpectrum B, rankAtStalk N₂ p = 1)
    (hN₁₂ : ∀ p : PrimeSpectrum B, rankAtStalk (N₁ ⊗[B] N₂) p = 1) (f : A →+* B)
    (φ₁ : M₁ →ₛₗ[f] N₁) (φ₂ : M₂ →ₛₗ[f] N₂) (φ₁₂ : (M₁ ⊗[A] M₂) →ₛₗ[f] (N₁ ⊗[B] N₂))
    (ht : ∀ x y, φ₁₂ (x ⊗ₜ[A] y) = φ₁ x ⊗ₜ[B] φ₂ y)
    (hφ₁ : Submodule.span B (Set.range φ₁) = ⊤) (hφ₂ : Submodule.span B (Set.range φ₂) = ⊤)
    (hφ₁₂ : Submodule.span B (Set.range φ₁₂) = ⊤) (q : tEPairGrp A M₁ M₂) :
    (tETensorHom B N₁ N₂).hom ⟨((tEMap hN₁ f φ₁ hφ₁).hom q.1.1, (tEMap hN₂ f φ₂ hφ₂).hom q.1.2),
      q.2⟩ = (tEMap hN₁₂ f φ₁₂ hφ₁₂).hom ((tETensorHom A M₁ M₂).hom q) := by
  refine Subtype.ext <| Prod.ext rfl <| toMul.injective <| ?_
  change tETensorRatio B N₁ N₂ ^ q.1.1.1.1.down *
      (tERatio hN₁ f φ₁ hφ₁ ^ q.1.1.1.1.down * Units.map f.toMonoidHom q.1.1.1.2.toMul) *
      (tERatio hN₂ f φ₂ hφ₂ ^ q.1.2.1.1.down * Units.map f.toMonoidHom q.1.2.1.2.toMul) =
    tERatio hN₁₂ f φ₁₂ hφ₁₂ ^ q.1.1.1.1.down *
      Units.map f.toMonoidHom
        (tETensorRatio A M₁ M₂ ^ q.1.1.1.1.down * q.1.1.1.2.toMul * q.1.2.1.2.toMul)
  rw [← q.2, map_mul, map_mul, map_zpow]
  by_cases h12 : Nonempty (M₁ ≃ₗ[A] A) ∧ Nonempty (M₂ ≃ₗ[A] A)
  · let e₁W := pullTriv hN₁ f φ₁ hφ₁ h12.1.some; let e₂W := pullTriv hN₂ f φ₂ hφ₂ h12.2.some
    have h12W : Nonempty (N₁ ≃ₗ[B] B) ∧ Nonempty (N₂ ≃ₗ[B] B) := ⟨⟨e₁W⟩, ⟨e₂W⟩⟩
    have hTU : Nonempty ((M₁ ⊗[A] M₂) ≃ₗ[A] A) := ⟨tensorTriv h12.1.some h12.2.some⟩
    have hTp : pullTriv hN₁₂ f φ₁₂ hφ₁₂ (tensorTriv h12.1.some h12.2.some) = tensorTriv e₁W e₂W :=
      pullTriv_eq_of_symm_one <| (pullTriv_symm_one _ _ _ _ _).trans <|
        (ht _ _).trans <| by
          change φ₁ (h12.1.some.symm 1) ⊗ₜ[B] φ₂ (h12.2.some.symm 1) = e₁W.symm 1 ⊗ₜ[B] e₂W.symm 1
          rw [pullTriv_symm_one, pullTriv_symm_one]
    have hrat : tETensorRatio B N₁ N₂ * tERatio hN₁ f φ₁ hφ₁ * tERatio hN₂ f φ₂ hφ₂ =
        tERatio hN₁₂ f φ₁₂ hφ₁₂ * Units.map f.toMonoidHom (tETensorRatio A M₁ M₂) := by
      simp only [tETensorRatio, tERatio, h12, h12W, hTU, and_self, ↓reduceDIte]
      rw [mul_assoc, ← trivRatio_tensorTriv, mul_comm (trivRatio (tensorTriv h12W.1.some _) _),
        trivRatio_mul, ← trivRatio_pullTriv hN₁₂ f φ₁₂ hφ₁₂,
        mul_comm (trivRatio (pullTriv _ _ _ _ hTU.some) _), trivRatio_mul, hTp]
    have hp := cA (fun u : Bˣ ↦ u ^ q.1.1.1.1.down *
      (Units.map f.toMonoidHom q.1.1.1.2.toMul * Units.map f.toMonoidHom q.1.2.1.2.toMul)) hrat
    simp only [mul_zpow] at hp
    exact (by ac_rfl : _ = tETensorRatio B N₁ N₂ ^ q.1.1.1.1.down *
      tERatio hN₁ f φ₁ hφ₁ ^ q.1.1.1.1.down * tERatio hN₂ f φ₂ hφ₂ ^ q.1.1.1.1.down *
      (Units.map f.toMonoidHom q.1.1.1.2.toMul * Units.map f.toMonoidHom q.1.2.1.2.toMul)).trans
      (hp.trans (by ac_rfl))
  · have hd0 : q.1.1.1.1 = 0 := by
      by_cases h1 : Nonempty (M₁ ≃ₗ[A] A)
      · exact q.2.trans (q.1.2.2 fun h2 ↦ h12 ⟨h1, h2⟩)
      · exact q.1.1.2 h1
    simp only [show q.1.1.1.1.down = 0 from cA ULift.down hd0, zpow_zero, one_mul]
end RankOneAlgebra

/-! ### 2. Functor-of-Points Equivariant Line Bundles and `𝔾_m`-Extensions -/

/-- **Functor-of-Points Equivariant Line Bundle (`EquivAffineLine`)**: assigns to every affine
point `u : Spec A ⟶ X` a finite projective rank-`1` `A`-module, functorially with respect to
ring maps and the `H`-action `ρ : H →* Aut X`. -/
structure EquivAffineLine (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) where
  /-- Underlying `A`-module over `u : Spec A ⟶ X`. -/
  carrier {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) : Type u
  /-- Additive group structure on `carrier u`. -/
  addCommGroup {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) : AddCommGroup (carrier u)
  /-- `A`-module structure on `carrier u`. -/
  module {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) :
    @Module A (carrier u) _ (addCommGroup u).toAddCommMonoid
  /-- Finiteness of `carrier u` over `A`. -/
  finite {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) :
    @Module.Finite A (carrier u) _ (addCommGroup u).toAddCommMonoid (module u)
  /-- Projectivity of `carrier u` over `A`. -/
  projective {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) :
    @Module.Projective A _ (carrier u) (addCommGroup u).toAddCommMonoid (module u)
  /-- Constant stalk rank `1` of `carrier u`. -/
  rank_eq {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) (p : PrimeSpectrum A) :
    @Module.rankAtStalk A (carrier u) _ (addCommGroup u) (module u) p = 1
  /-- Base-change & group-action semilinear transition map. -/
  map {A B : Type u} [CommRing A] [CommRing B] {u : Spec (.of A) ⟶ X} {v : Spec (.of B) ⟶ X}
    (f : A →+* B) (h : H) (hw : v ≫ (ρ h).asIso.hom = sp[f] ≫ u) : @LinearMap A B _ _ f (carrier u)
      (carrier v) (addCommGroup u).toAddCommMonoid (addCommGroup v).toAddCommMonoid
      (module u) (module v)
  /-- Identity law for `map`. -/
  map_id {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X)
    (hw : u ≫ (ρ 1).asIso.hom = sp[RingHom.id A] ≫ u) (x : carrier u) :
    map (RingHom.id A) 1 hw x = x
  /-- Composition law for `map`. -/
  map_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {u : Spec (.of A) ⟶ X}
    {v : Spec (.of B) ⟶ X} {w : Spec (.of C) ⟶ X} (f₁ : B →+* C) (f₂ : A →+* B) (h₁ h₂ : H)
    (hw₁ : w ≫ (ρ h₁).asIso.hom = sp[f₁] ≫ v) (hw₂ : v ≫ (ρ h₂).asIso.hom = sp[f₂] ≫ u)
    (hw₁₂ : w ≫ (ρ (h₂ * h₁)).asIso.hom = sp[f₁.comp f₂] ≫ u) (x : carrier u) :
    map (f₁.comp f₂) (h₂ * h₁) hw₁₂ x = map f₁ h₁ hw₁ (map f₂ h₂ hw₂ x)
  /-- Base-change surjectivity: the image of `map` spans `carrier v` over `B`. -/
  span_range {A B : Type u} [CommRing A] [CommRing B] {u : Spec (.of A) ⟶ X} {v : Spec (.of B) ⟶ X}
    (f : A →+* B) (h : H) (hw : v ≫ (ρ h).asIso.hom = sp[f] ≫ u) :
    @Submodule.span B (carrier v) _ (addCommGroup v).toAddCommMonoid (module v)
      (Set.range (map f h hw)) = ⊤

attribute [instance] EquivAffineLine.addCommGroup EquivAffineLine.module
  EquivAffineLine.finite EquivAffineLine.projective

section EquivAffineLineAPI
variable {H : Type u} [Group H]

/-- Equivariant isomorphism of `EquivAffineLine` bundles on `(X, ρ)`. -/
structure EquivAffineLine.Iso {X : Scheme.{u}} {ρ : H →* Aut X}
    (L₁ L₂ : EquivAffineLine H X ρ) where
  /-- Componentwise `A`-linear equivalence over each affine point `u : Spec A ⟶ X`. -/
  equiv {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X) : L₁.carrier u ≃ₗ[A] L₂.carrier u
  /-- Compatibility with all ring-hom and group-action transitions. -/
  naturality {A B : Type u} [CommRing A] [CommRing B] {u : Spec (.of A) ⟶ X} {v : Spec (.of B) ⟶ X}
    (f : A →+* B) (h : H) (hw : v ≫ (ρ h).asIso.hom = sp[f] ≫ u) (x : L₁.carrier u) :
    equiv v (L₁.map f h hw x) = L₂.map f h hw (equiv u x)

/-- Trivial equivariant line bundle `𝒪_X` on `(X, ρ)`. -/
@[expose] def EquivAffineLine.trivial (X : Scheme.{u}) (ρ : H →* Aut X) :
    EquivAffineLine H X ρ where
  carrier {A} _ _ := A; addCommGroup _ := inferInstance; module _ := inferInstance
  finite _ := inferInstance; projective _ := inferInstance
  rank_eq {A} _ _ p := by
    rw [congrFun (rankAtStalk_eq_of_equiv (LinearEquiv.funUnique (Fin 1) A A).symm) p,
      rankAtStalk_fin_fun]
  map f _ _ := f.toSemilinearMap; map_id _ _ _ := rfl; map_comp _ _ _ _ _ _ _ _ := rfl
  span_range {A B} _ _ _ _ f _ _ := top_unique fun b _ ↦
    (mul_one b) ▸ Submodule.smul_mem _ b (Submodule.subset_span ⟨(1 : A), map_one f⟩)

/-- Equivariant pullback `g^* L` of an `EquivAffineLine` along an `H`-equivariant morphism `g`. -/
@[expose] def EquivAffineLine.pullback {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
    (g : X ⟶ Y) (hg : ∀ h, (ρX h).asIso.hom ≫ g = g ≫ (ρY h).asIso.hom)
    (L : EquivAffineLine H Y ρY) : EquivAffineLine H X ρX where
  carrier u := L.carrier (u ≫ g); addCommGroup u := L.addCommGroup (u ≫ g)
  module u := L.module (u ≫ g); finite u := L.finite (u ≫ g); projective u := L.projective (u ≫ g)
  rank_eq u p := L.rank_eq (u ≫ g) p
  map f h hw := L.map f h (by rw [assoc, ← hg h, ← assoc, hw, assoc])
  map_id u _ x := L.map_id (u ≫ g) (by simp) x
  map_comp f₁ f₂ h₁ h₂ _ _ _ x := L.map_comp f₁ f₂ h₁ h₂ _ _ _ x
  span_range f h _ := L.span_range f h _

private lemma map_eq_of_eq {X : Scheme.{u}} {ρ : H →* Aut X} (L : EquivAffineLine H X ρ)
    {A B : Type u} [CommRing A] [CommRing B] {u : Spec (.of A) ⟶ X} {v : Spec (.of B) ⟶ X}
    {f₁ f₂ : A →+* B} (hf : f₁ = f₂) {h₁ h₂ : H} (hh : h₁ = h₂)
    (hw₁ : v ≫ (ρ h₁).asIso.hom = sp[f₁] ≫ u) (hw₂ : v ≫ (ρ h₂).asIso.hom = sp[f₂] ≫ u)
    (x : L.carrier u) : L.map f₁ h₁ hw₁ x = L.map f₂ h₂ hw₂ x := by subst hf; subst hh; rfl

/-- Group restriction of an `EquivAffineLine` along `φ : H₁ →* H₂`. -/
@[expose] def EquivAffineLine.restrict {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    {ρ : H₂ →* Aut X} (φ : H₁ →* H₂) (L : EquivAffineLine H₂ X ρ) :
    EquivAffineLine H₁ X (ρ.comp φ) where
  carrier u := L.carrier u; addCommGroup u := L.addCommGroup u; module u := L.module u
  finite u := L.finite u; projective u := L.projective u; rank_eq u p := L.rank_eq u p
  map f h hw := L.map f (φ h) hw
  map_id {A} _ u hw x := by
    have hEq : ∀ {h₁ h₂ : H₂} (hh : h₁ = h₂)
        (hw₁ : u ≫ (ρ h₁).asIso.hom = sp[RingHom.id A] ≫ u)
        (hw₂ : u ≫ (ρ h₂).asIso.hom = sp[RingHom.id A] ≫ u),
        L.map (RingHom.id A) h₁ hw₁ x = L.map (RingHom.id A) h₂ hw₂ x := by
      rintro _ _ rfl _ _; rfl
    exact (hEq (map_one φ) hw (by simp)).trans (L.map_id u _ x)
  map_comp {A B C} _ _ _ u v w f₁ f₂ h₁ h₂ hw₁ hw₂ hw₁₂ x := by
    have hEq : ∀ {k₁ k₂ : H₂} (hk : k₁ = k₂)
        (h₁' : w ≫ (ρ k₁).asIso.hom = sp[f₁.comp f₂] ≫ u)
        (h₂' : w ≫ (ρ k₂).asIso.hom = sp[f₁.comp f₂] ≫ u),
        L.map (f₁.comp f₂) k₁ h₁' x = L.map (f₁.comp f₂) k₂ h₂' x := by
      rintro _ _ rfl _ _; rfl
    exact (hEq (map_mul φ h₂ h₁) hw₁₂ (by simpa only [MonoidHom.comp_apply, map_mul] using hw₁₂)
      ).trans (L.map_comp f₁ f₂ (φ h₁) (φ h₂) hw₁ hw₂ _ x)
  span_range f h hw := L.span_range f (φ h) hw

/-- Tensor product `L₁ ⊗ L₂` of two `EquivAffineLine` bundles on `(X, ρ)`. -/
@[expose] def EquivAffineLine.tensor {X : Scheme.{u}} {ρ : H →* Aut X}
    (L₁ L₂ : EquivAffineLine H X ρ) : EquivAffineLine H X ρ where
  carrier {A} _ u := L₁.carrier u ⊗[A] L₂.carrier u
  addCommGroup _ := inferInstance; module _ := inferInstance; finite _ := inferInstance
  projective {A} _ u := by
    obtain ⟨s₁, hs₁⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination A (id : L₁.carrier u → L₁.carrier u)) LinearMap.id
      fun m ↦ ⟨Finsupp.single m 1, by simp⟩
    obtain ⟨s₂, hs₂⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination A (id : L₂.carrier u → L₂.carrier u)) LinearMap.id
      fun m ↦ ⟨Finsupp.single m 1, by simp⟩
    exact Module.Projective.of_split (TensorProduct.map s₁ s₂)
      (TensorProduct.map (Finsupp.linearCombination A id) (Finsupp.linearCombination A id))
      (by rw [← TensorProduct.map_comp, hs₁, hs₂, TensorProduct.map_id])
  rank_eq {A} _ u p := by
    let Rp := Localization.AtPrime p.asIdeal
    have : Module.Flat A (L₁.carrier u) := Module.Flat.of_projective
    have : Module.Flat A (L₂.carrier u) := Module.Flat.of_projective
    have : Module.Free Rp (Rp ⊗[A] L₁.carrier u) := Module.free_of_flat_of_isLocalRing
    have : Module.Free Rp (Rp ⊗[A] L₂.carrier u) := Module.free_of_flat_of_isLocalRing
    obtain ⟨e₁⟩ := nonempty_linearEquiv_of_free_rank_one (B := Rp) (N := Rp ⊗[A] L₁.carrier u)
      fun _ ↦ by rw [rankAtStalk_baseChange, L₁.rank_eq]
    obtain ⟨e₂⟩ := nonempty_linearEquiv_of_free_rank_one (B := Rp) (N := Rp ⊗[A] L₂.carrier u)
      fun _ ↦ by rw [rankAtStalk_baseChange, L₂.rank_eq]
    let e : LocalizedModule.AtPrime p.asIdeal (L₁.carrier u ⊗[A] L₂.carrier u) ≃ₗ[Rp] Rp :=
      (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl _).trans <|
        (TensorProduct.AlgebraTensorModule.distribBaseChange A Rp _ _).trans <|
          (TensorProduct.congr e₁ e₂).trans (TensorProduct.lid Rp Rp)
    change Module.finrank Rp (LocalizedModule.AtPrime p.asIdeal (L₁.carrier u ⊗[A] L₂.carrier u)) =
      1
    rw [e.finrank_eq, Module.finrank_self]
  map {A B} _ _ u v f h hw :=
    let _ : Algebra A B := f.toAlgebra
    let _ : Module A (L₁.carrier v ⊗[B] L₂.carrier v) := Module.compHom _ f
    let g := TensorProduct.lift
      { toFun := fun m₁ ↦
          { toFun := fun m₂ ↦ L₁.map f h hw m₁ ⊗ₜ[B] L₂.map f h hw m₂
            map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun _ _ ↦ by rw [map_smulₛₗ, TensorProduct.tmul_smul] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          change L₁.map f h hw (_ + _) ⊗ₜ[B] _ = _; rw [map_add, TensorProduct.add_tmul]; rfl
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          change L₁.map f h hw (_ • _) ⊗ₜ[B] _ = _
          rw [map_smulₛₗ, ← TensorProduct.smul_tmul']; rfl }
    { toFun := g, map_add' := g.map_add', map_smul' := g.map_smul' }
  map_id {A} _ u hw z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact congrArg₂ (· ⊗ₜ[A] ·) (L₁.map_id u hw x) (L₂.map_id u hw y)
    | add _ _ hx hy => rw [map_add, hx, hy]
  map_comp {A B C} _ _ _ _ _ _ f₁ f₂ h₁ h₂ hw₁ hw₂ hw₁₂ z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      exact congrArg₂ (· ⊗ₜ[C] ·) (L₁.map_comp f₁ f₂ h₁ h₂ hw₁ hw₂ hw₁₂ x)
        (L₂.map_comp f₁ f₂ h₁ h₂ hw₁ hw₂ hw₁₂ y)
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  span_range {A B} _ _ u v f h hw := top_unique fun z hz ↦ by
    clear hz
    let φ := let _ : Algebra A B := f.toAlgebra
      let _ : Module A (L₁.carrier v ⊗[B] L₂.carrier v) := Module.compHom _ f
      let g := TensorProduct.lift
        { toFun := fun m₁ ↦
            { toFun := fun m₂ ↦ L₁.map f h hw m₁ ⊗ₜ[B] L₂.map f h hw m₂
              map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun _ _ ↦ by rw [map_smulₛₗ, TensorProduct.tmul_smul] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            change L₁.map f h hw (_ + _) ⊗ₜ[B] _ = _; rw [map_add, TensorProduct.add_tmul]; rfl
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
            change L₁.map f h hw (_ • _) ⊗ₜ[B] _ = _
            rw [map_smulₛₗ, ← TensorProduct.smul_tmul']; rfl }
      ({ toFun := g, map_add' := g.map_add', map_smul' := g.map_smul' } :
        (L₁.carrier u ⊗[A] L₂.carrier u) →ₛₗ[f] (L₁.carrier v ⊗[B] L₂.carrier v))
    let S := Submodule.span B (Set.range φ)
    change z ∈ S; induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => exact S.add_mem hx hy
    | tmul x y =>
      have hx : x ∈ Submodule.span B (Set.range (L₁.map f h hw)) := by rw [L₁.span_range]; trivial
      have hy : y ∈ Submodule.span B (Set.range (L₂.map f h hw)) := by rw [L₂.span_range]; trivial
      induction hx using Submodule.span_induction with
      | zero => simp [S.zero_mem]
      | add _ _ _ _ h₁ h₂ => rw [TensorProduct.add_tmul]; exact S.add_mem h₁ h₂
      | smul b _ _ ih => rw [← TensorProduct.smul_tmul']; exact S.smul_mem b ih
      | mem _ hm₁ =>
        obtain ⟨m₁, rfl⟩ := hm₁; induction hy using Submodule.span_induction with
        | zero => simp [S.zero_mem]
        | add _ _ _ _ h₁ h₂ => rw [TensorProduct.tmul_add]; exact S.add_mem h₁ h₂
        | smul b _ _ ih => rw [TensorProduct.tmul_smul]; exact S.smul_mem b ih
        | mem _ hm₂ => obtain ⟨m₂, rfl⟩ := hm₂; exact Submodule.subset_span ⟨m₁ ⊗ₜ[A] m₂, rfl⟩

/-- Local trivialization of `L : EquivAffineLine H X ρ` on a principal open `D(a) ∋ p`. -/
theorem EquivAffineLine.exists_away_triv {X : Scheme.{u}} {ρ : H →* Aut X}
    (L : EquivAffineLine H X ρ) {A : Type u} [CommRing A] (u : Spec (.of A) ⟶ X)
    (p : PrimeSpectrum A) : ∃ (a : A), a ∉ p.asIdeal ∧ Nonempty (L.carrier
      (sp[algebraMap A (Localization.Away a)] ≫ u) ≃ₗ[Localization.Away a]
        Localization.Away a) := by
  have : Module.Flat A (L.carrier u) := Module.Flat.of_projective
  obtain ⟨a, ha, _⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant
    (L.carrier u) p.asIdeal fun m _ ↦ by rw [L.rank_eq u, L.rank_eq u]
  let B := Localization.Away a; let f : A →+* B := algebraMap A B; let v := sp[f] ≫ u
  have hw : v ≫ (ρ 1).asIso.hom = sp[f] ≫ u := by simp [v]
  let φ := L.map f 1 hw; let _ : Module A (L.carrier v) := Module.compHom (L.carrier v) f
  have _ : IsScalarTower A B (L.carrier v) := ⟨fun r b x ↦ by
    rw [Algebra.smul_def]; change (f r * b) • x = f r • (b • x); rw [mul_smul]⟩
  let φA : L.carrier u →ₗ[A] L.carrier v := ⟨⟨φ, φ.map_add'⟩, fun r x ↦ φ.map_smul' r x⟩
  have hunit : ∀ s : Submonoid.powers a,
      IsUnit (algebraMap A (Module.End A (L.carrier v)) s.1) := by
    rintro ⟨_, k, rfl⟩
    have hu : IsUnit (f (a ^ k)) :=
      (map_pow f a k) ▸ (IsLocalization.Away.algebraMap_isUnit a).pow k
    exact ⟨⟨_, ⟨⟨fun y ↦ hu.unit⁻¹.1 • y, fun _ _ ↦ smul_add _ _ _⟩,
        fun r y ↦ by change hu.unit⁻¹.1 • (f r • y) = f r • _; rw [smul_comm]⟩,
      LinearMap.ext fun y ↦ by
        change f (a ^ k) • (hu.unit⁻¹.1 • y) = y; rw [← mul_smul, hu.mul_val_inv, one_smul],
      LinearMap.ext fun y ↦ by
        change hu.unit⁻¹.1 • (f (a ^ k) • y) = y; rw [← mul_smul, hu.val_inv_mul, one_smul]⟩, rfl⟩
  let g : LocalizedModule.Away a (L.carrier u) →ₗ[B] L.carrier v :=
    LocalizedModule.lift (Submonoid.powers a) φA hunit
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← L.span_range f 1 hw, Submodule.span_le]
    rintro _ ⟨x, rfl⟩; exact ⟨LocalizedModule.mk x 1, LocalizedModule.lift_mk_one _ φA hunit x⟩
  have : Module.Flat B (L.carrier v) := Module.Flat.of_projective
  have : Module.Free B (L.carrier v) := Module.Free.of_equiv <| LinearEquiv.ofBijective g <|
    bijective_of_surjective_of_rankAtStalk_eq hsurj fun m _ ↦ by
      rw [L.rank_eq v,
        rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (Submonoid.powers a) (L.carrier u)),
        L.rank_eq u]
  exact ⟨a, ha, nonempty_linearEquiv_of_free_rank_one (L.rank_eq v)⟩

private lemma tEMap_line_comp {X : Scheme.{u}} {ρ : H →* Aut X} (L : EquivAffineLine H X ρ)
    {A₁ A₂ A₃ : Type u} [CommRing A₁] [CommRing A₂] [CommRing A₃] {u₁ : Spec (.of A₁) ⟶ X}
    {u₂ : Spec (.of A₂) ⟶ X} {u₃ : Spec (.of A₃) ⟶ X} {f₁ : A₂ →+* A₃} {f₂ : A₁ →+* A₂}
    {f₁₂ : A₁ →+* A₃} (hf : f₁₂ = f₁.comp f₂) {h₁ h₂ : H}
    (hw₁ : u₃ ≫ (ρ h₁).asIso.hom = sp[f₁] ≫ u₂) (hw₂ : u₂ ≫ (ρ h₂).asIso.hom = sp[f₂] ≫ u₁)
    (hw₁₂ : u₃ ≫ (ρ (h₂ * h₁)).asIso.hom = sp[f₁₂] ≫ u₁) :
    tEMap (L.rank_eq u₃) f₁₂ (L.map f₁₂ (h₂ * h₁) hw₁₂) (L.span_range _ _ _) =
      tEMap (L.rank_eq u₂) f₂ (L.map f₂ h₂ hw₂) (L.span_range _ _ _) ≫
        tEMap (L.rank_eq u₃) f₁ (L.map f₁ h₁ hw₁) (L.span_range _ _ _) :=
  have hw' : u₃ ≫ (ρ (h₂ * h₁)).asIso.hom = sp[f₁.comp f₂] ≫ u₁ := hf ▸ hw₁₂
  (tEMap_congr (L.rank_eq u₃) hf (fun x ↦ map_eq_of_eq L hf rfl hw₁₂ hw' x)
    (L.span_range _ _ hw₁₂) (L.span_range _ _ hw')).trans
    (tEMap_comp (L.rank_eq u₂) (L.rank_eq u₃) f₁ f₂ _ _ (L.map (f₁.comp f₂) (h₂ * h₁) hw')
      (L.map_comp _ _ _ _ _ _ hw') _ _ (L.span_range _ _ hw'))

section FixedSpace
variable {X : Scheme.{u}} {ρ : H →* Aut X}

private def affRingHom {W U : EAf H X ρ} (ψ : W ⟶ U) : U.left.unop →+* W.left.unop :=
  (Spec.preimage (ψ.hom.left : Spec W.left.unop ⟶ Spec U.left.unop)).hom
private lemma affRingHom_spec {W U : EAf H X ρ} (ψ : W ⟶ U) : sp[affRingHom ψ] = ψ.hom.left := by
  dsimp only [affRingHom]; rw [CommRingCat.ofHom_hom]; exact Spec.map_preimage _
private lemma affRingHom_w {W U : EAf H X ρ} (ψ : W ⟶ U) :
    W.hom ≫ (ρ ψ.hom.groupElem).asIso.hom = sp[affRingHom ψ] ≫ U.hom := by
  rw [affRingHom_spec]; exact ψ.hom.w
private lemma affRingHom_id (U : EAf H X ρ) : affRingHom (𝟙 U) = RingHom.id U.left.unop :=
  cA CommRingCat.Hom.hom <| Spec.map_injective <| (affRingHom_spec (𝟙 U)).trans (Spec.map_id _).symm
private lemma affRingHom_comp {V W U : EAf H X ρ} (ψ₁ : V ⟶ W) (ψ₂ : W ⟶ U) :
    affRingHom (ψ₁ ≫ ψ₂) = (affRingHom ψ₁).comp (affRingHom ψ₂) :=
  have h : ofR[affRingHom (ψ₁ ≫ ψ₂)] = ofR[affRingHom ψ₂] ≫ ofR[affRingHom ψ₁] :=
    Spec.map_injective <| by
      rw [affRingHom_spec, Spec.map_comp, affRingHom_spec, affRingHom_spec]; rfl
  cA CommRingCat.Hom.hom h
private def affExtP (L : EquivAffineLine H X ρ) : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (tE U.unop.left.unop (L.carrier U.unop.hom))
  map {_ W} ψ := tEMap (L.rank_eq W.unop.hom) (affRingHom ψ.unop)
    (L.map (affRingHom ψ.unop) ψ.unop.hom.groupElem (affRingHom_w ψ.unop)) (L.span_range _ _ _)
  map_id U :=
    have hwid : U.unop.hom ≫ (ρ 1).asIso.hom = sp[RingHom.id U.unop.left.unop] ≫ U.unop.hom := by
      simp
    (tEMap_congr (L.rank_eq U.unop.hom) (affRingHom_id U.unop)
      (fun x ↦ map_eq_of_eq L (affRingHom_id U.unop) rfl (affRingHom_w (𝟙 U.unop)) hwid x)
      (L.span_range _ _ _) (L.span_range _ _ hwid)).trans
      (tEMap_id (L.rank_eq U.unop.hom) _ (L.map_id U.unop.hom hwid) (L.span_range _ _ hwid))
  map_comp ψ₂ ψ₁ :=
    tEMap_line_comp L (affRingHom_comp ψ₁.unop ψ₂.unop) (affRingHom_w ψ₁.unop)
      (affRingHom_w ψ₂.unop) (affRingHom_w (ψ₁.unop ≫ ψ₂.unop))
private abbrev affGmP (ρ : H →* Aut X) : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u} :=
  ((Eeq ρ).inverse.obj (gS H X ρ)).obj
private def affGmToRing (U : EAf H X ρ) :
    (affGmP ρ).obj (op U) ⟶ AddCommGrpCat.of (Additive U.left.unopˣ) :=
  ofH[(Units.map (Scheme.ΓSpecIso U.left.unop).hom.hom.toMonoidHom).toAdditive]
private lemma affGmToRing_nat {U W : (EAf H X ρ)ᵒᵖ} (ψ : U ⟶ W) :
    affGmToRing U.unop ≫ ofH[(Units.map (affRingHom ψ.unop).toMonoidHom).toAdditive] =
      (affGmP ρ).map ψ ≫ affGmToRing W.unop := aE fun u ↦ cA ofMul <| uE <|
  (cA (fun θ : Γ(Spec U.unop.left.unop, ⊤) ⟶ W.unop.left.unop ↦ θ.hom u.toMul.val)
    ((cA (·.appTop ≫ _) (affRingHom_spec ψ.unop).symm).trans (Scheme.ΓSpecIso_naturality _))).symm
private def affExtIncl (L : EquivAffineLine H X ρ) : affGmP ρ ⟶ affExtP L where
  app U := affGmToRing U.unop ≫ tEIncl U.unop.left.unop (L.carrier U.unop.hom)
  naturality {U W} ψ := by
    change (affGmP ρ).map ψ ≫ affGmToRing W.unop ≫ tEIncl _ _ =
      (affGmToRing U.unop ≫ tEIncl _ _) ≫ tEMap _ _ _ _
    rw [assoc, tEIncl_nat, ← assoc, ← affGmToRing_nat, assoc]
private def affExtProj (L : EquivAffineLine H X ρ) : affExtP L ⟶ cZ where
  app U := tEProj U.unop.left.unop (L.carrier U.unop.hom); naturality {_ _} _ := aE fun _ ↦ rfl
private lemma affExtIncl_comp_proj (L : EquivAffineLine H X ρ) :
    affExtIncl L ≫ affExtProj L = 0 := by ext _ _; rfl
private lemma affExtIncl_inj (L : EquivAffineLine H X ρ) (U : (EAf H X ρ)ᵒᵖ) :
    Function.Injective ((affExtIncl L).app U) := fun _ _ hab ↦ toMul.injective <| uE <|
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso U.unop.left.unop).hom).1 <|
  cA (fun x : Additive U.unop.left.unopˣ ↦ x.toMul.val) (tEIncl_inj _ _ hab)
private lemma affExt_exact (L : EquivAffineLine H X ρ) (U : (EAf H X ρ)ᵒᵖ) (e)
    (he : (affExtProj L).app U e = 0) : ∃ g, (affExtIncl L).app U g = e := by
  obtain ⟨c, hc⟩ := tE_exact U.unop.left.unop (L.carrier U.unop.hom) e he
  refine ⟨ofMul (Units.map (Scheme.ΓSpecIso U.unop.left.unop).inv.hom.toMonoidHom c.toMul), ?_⟩
  exact (cA (tEIncl _ _).hom <| toMul.injective <| uE <| by
    change ((Scheme.ΓSpecIso _).inv ≫ (Scheme.ΓSpecIso _).hom).hom c.toMul.val = _
    rw [Iso.inv_hom_id]; rfl).trans hc
private def affTotAdj (ρ : H →* Aut X) :=
  (sheafificationAdjunction (EAt H X ρ) Ab.{u}).comp (Eeq ρ).toAdjunction
private lemma affTotAdj_unit_map {P : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u}} {G : Sheaf (ET H X ρ) Ab.{u}}
    (f : (Eeq ρ).functor.obj ((presheafToSheaf (EAt H X ρ) Ab.{u}).obj P) ⟶ G) :
    (affTotAdj ρ).unit.app P ≫ ((Eeq ρ).inverse.map f).hom = (affTotAdj ρ).homEquiv P G f :=
  ((affTotAdj ρ).homEquiv_unit P G f).symm
private def toAffConst (ρ : H →* Aut X) : cZ (C := EAf H X ρ) ⟶ ((Eeq ρ).inverse.obj (ZSh ρ)).obj :=
  Functor.whiskerLeft (equivAffineToEtale H X ρ).op (toSheafify (ET H X ρ) cZ)
private lemma locallySurjective_of_away {P : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u}} (π : P ⟶ cZ)
    (hcov : ∀ (U : EAf H X ρ) (d : ULift.{u} ℤ) (p : PrimeSpectrum U.left.unop),
      ∃ (a : U.left.unop), a ∉ p.asIdeal ∧
        let sf := sp[algebraMap U.left.unop (Localization.Away a)]
        have : IsOpenImmersion sf := isOpenImmersion_SpecMap_localizationAway a
        have : Etale U.hom := U.prop
        ∃ x : P.obj (op (AffineEtale.mk (R := CommRingCat.of (Localization.Away a)) (sf ≫ U.hom))),
          π.app _ x = d) : Presheaf.IsLocallySurjective (EAt H X ρ) π :=
  ⟨fun {U} d ↦ (Functor.IsDenseSubsite.functorPushforward_mem_iff
      (G := equivAffineToEtale H X ρ) (K := ET H X ρ)).mp <|
    (mem_equivEtaleTopology_iff _ _ _ _).mpr fun p ↦ by
      obtain ⟨a, ha, x, hx⟩ := hcov U d p
      let B := Localization.Away a; let sf := sp[algebraMap U.left.unop B]
      have : IsOpenImmersion sf := isOpenImmersion_SpecMap_localizationAway a
      have : Etale U.hom := U.prop
      let W : EAf H X ρ := AffineEtale.mk (R := CommRingCat.of B) (sf ≫ U.hom)
      let ψ : W ⟶ U := InducedCategory.homMk ⟨1, sf, by
        change (sf ≫ U.hom) ≫ (ρ 1).asIso.hom = sf ≫ U.hom; simp⟩
      obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap U.left.unop B)) := by
        rwa [PrimeSpectrum.localization_away_comap_range B a]
      exact ⟨(AffineEtale.Spec X).obj W, mkEtaleHom X sf rfl, q,
        ⟨W, ψ, 𝟙 _, ⟨x, hx⟩, EquivEtaleHom.hom_ext H X ρ (mul_one 1).symm (id_comp sf).symm⟩, hq⟩⟩
private abbrev etaleExtOfAff (F : Sheaf (ET H X ρ) Ab.{u}) (P : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u})
    (ι : ((Eeq ρ).inverse.obj F).obj ⟶ P) (π : P ⟶ cZ) (h0 : ι ≫ π = 0) :
    ShortComplex (Sheaf (ET H X ρ) Ab.{u}) :=
  ShortComplex.mk
    ((Eeq ρ).inverse.preimage (ObjectProperty.homMk (ι ≫ (affTotAdj ρ).unit.app P)) :
      F ⟶ (Eeq ρ).functor.obj ((presheafToSheaf (EAt H X ρ) Ab.{u}).obj P))
    (((affTotAdj ρ).homEquiv P (ZSh ρ)).symm (π ≫ toAffConst ρ)) <| by
    have : (Eeq ρ).inverse.PreservesZeroMorphisms :=
      (Eeq ρ).symm.functor.preservesZeroMorphisms_of_isRightAdjoint
    apply (Eeq ρ).inverse.map_injective
    rw [(Eeq ρ).inverse.map_comp, (Eeq ρ).inverse.map_zero, Functor.map_preimage]
    apply ObjectProperty.hom_ext
    change (ι ≫ (affTotAdj ρ).unit.app P) ≫ ((Eeq ρ).inverse.map _).hom = 0
    rw [assoc, affTotAdj_unit_map, Equiv.apply_symm_apply, ← assoc, h0, zero_comp]
private def affConstEtaleIso (ρ : H →* Aut X) :
    (Eeq ρ).functor.obj ((presheafToSheaf (EAt H X ρ) Ab.{u}).obj cZ) ≅ ZSh ρ :=
  let rHE {Q : Sheaf (ET H X ρ) Ab.{u}} :=
    Functor.IsCoverDense.restrictHomEquivHom (G := equivAffineToEtale H X ρ) (ℱ := cZ) (ℱ' := Q)
  let h3 := ((affTotAdj ρ).homEquiv cZ (ZSh ρ)).symm (toAffConst ρ)
  let i3 := ((sheafificationAdjunction (ET H X ρ) Ab.{u}).homEquiv cZ _).symm
    (rHE ((affTotAdj ρ).unit.app cZ))
  ⟨h3, i3,
    ((affTotAdj ρ).homEquiv cZ _).injective <|
      ((affTotAdj ρ).homEquiv_naturality_right h3 i3).trans <|
      (cA (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
      (Functor.whiskerLeft_comp (equivAffineToEtale H X ρ).op _ _).symm.trans <|
      (cA (Functor.whiskerLeft (equivAffineToEtale H X ρ).op)
        (((sheafificationAdjunction (ET H X ρ) Ab.{u}).homEquiv cZ _).apply_symm_apply _)).trans <|
      (rHE.symm_apply_apply _).trans ((affTotAdj ρ).homEquiv_id cZ).symm,
    ((sheafificationAdjunction (ET H X ρ) Ab.{u}).homEquiv cZ (ZSh ρ)).injective <|
      ((sheafificationAdjunction (ET H X ρ) Ab.{u}).homEquiv_naturality_right i3 h3).trans <|
      (cA (· ≫ h3.hom) (Equiv.apply_symm_apply _ _)).trans <|
      (Functor.IsCoverDense.restrictHomEquivHom_naturality_right (G := equivAffineToEtale H X ρ)
        (ℱ := cZ) (ℱ' := (Eeq ρ).functor.obj ((presheafToSheaf (EAt H X ρ) Ab.{u}).obj cZ))
        ((affTotAdj ρ).unit.app cZ) h3).symm.trans <|
      (cA rHE ((affTotAdj_unit_map h3).trans (Equiv.apply_symm_apply _ _))).trans <|
      (rHE.apply_symm_apply _).trans
        ((sheafificationAdjunction (ET H X ρ) Ab.{u}).homEquiv_id cZ).symm⟩
private lemma etaleExtOfAff_shortExact (F : Sheaf (ET H X ρ) Ab.{u}) (P : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u})
    (ι : ((Eeq ρ).inverse.obj F).obj ⟶ P) (π : P ⟶ cZ) (h0 : ι ≫ π = 0)
    (hinj : ∀ U, Function.Injective (ι.app U)) (hker : ∀ U e, π.app U e = 0 → ∃ g, ι.app U g = e)
    (hsurj : Presheaf.IsLocallySurjective (EAt H X ρ) π) :
    (etaleExtOfAff F P ι π h0).ShortExact := by
  let E := Eeq ρ; let J := EAt H X ρ; let sh := presheafToSheaf J Ab.{u}
  let adj := sheafificationAdjunction J Ab.{u}; let FA := E.inverse.obj F
  have htri := adj.right_triangle_components FA
  have : E.functor.PreservesZeroMorphisms := E.functor.preservesZeroMorphisms_of_isRightAdjoint
  let SA := ShortComplex.mk (ObjectProperty.homMk (ι ≫ toSheafify J P) : FA ⟶ sh.obj P) (sh.map π)
    (ObjectProperty.hom_ext _ <| (assoc _ _ _).trans <|
      (cA (ι ≫ ·) (toSheafify_naturality _ π).symm).trans <|
        (assoc _ _ _).symm.trans <| (cA (· ≫ _) h0).trans zero_comp)
  let eF : sh.obj FA.obj ≅ FA := ⟨adj.counit.app FA, ObjectProperty.homMk (toSheafify J FA.obj),
    (adj.homEquiv FA.obj _).injective <| (assoc _ _ _).symm.trans <|
      (cA (· ≫ toSheafify J FA.obj) htri).trans <| (id_comp _).trans (comp_id _).symm,
    ObjectProperty.hom_ext _ htri⟩
  have hPre : IsLimit (KernelFork.ofι ι h0) := evaluationJointlyReflectsLimits _ fun U ↦
    (KernelFork.isLimitMapConeEquiv _ _).symm <|
      have : Mono (ι.app U) := (AddCommGrpCat.mono_iff_injective _).mpr (hinj U)
      ((ShortComplex.ab_exact_iff_function_exact
        (ShortComplex.mk (ι.app U) (π.app U) (cA (·.app U) h0))).mpr fun e ↦
        ⟨hker U e, fun ⟨g, hg⟩ ↦ hg ▸ ConcreteCategory.congr_hom (cA (·.app U) h0) g⟩).fIsKernel
  have hLimA : IsLimit (KernelFork.ofι SA.f SA.zero) :=
    IsLimit.ofIsoLimit (KernelFork.isLimitMapConeEquiv _ _ (isLimitOfPreserves sh hPre))
      (Fork.ext eF <| (adj.homEquiv FA.obj _).injective <| (assoc _ _ _).symm.trans <|
        (cA (· ≫ (ι ≫ toSheafify J P)) htri).trans <| (id_comp _).trans (toSheafify_naturality J ι))
  have hEpiA : Epi SA.g := (Sheaf.isLocallySurjective_iff_epi' _ _).mp <|
    have := hsurj; have := Presheaf.isLocallySurjective_comp J π (toSheafify J _)
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (toSheafify_naturality J π).symm
  have : PreservesLimit (parallelPair SA.g 0) E.functor :=
    E.symm.toAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape.preservesLimit
  have hLim : IsLimit (KernelFork.ofι (E.functor.map SA.f) (SA.map E.functor).zero) :=
    (KernelFork.isLimitMapConeEquiv _ _).toFun (isLimitOfPreserves E.functor hLimA)
  have h1 : (SA.map E.functor).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ hLim, mono_f := mono_of_isLimit_fork hLim,
      epi_g := E.functor.map_epi SA.g }
  let eSC : SA.map E.functor ≅ etaleExtOfAff F P ι π h0 :=
    ShortComplex.isoMk (E.counitIso.app F) (Iso.refl _) (affConstEtaleIso ρ) (by
      apply E.inverse.map_injective
      rw [E.inverse.map_comp, E.inverse.map_comp, Iso.refl_hom, E.inverse.map_id, comp_id]
      change E.inverse.map (E.counitIso.app F).hom ≫ E.inverse.map (E.inverse.preimage _) = _
      rw [Functor.map_preimage]; apply ObjectProperty.hom_ext
      have hnat : (E.unitIso.hom.app FA).hom ≫ (E.inverse.map (E.functor.map SA.f)).hom =
          SA.f.hom ≫ (E.unitIso.hom.app (sh.obj P)).hom :=
        cA (fun θ ↦ θ.hom) (E.unitIso.hom.naturality SA.f).symm
      have htriE : (E.unitIso.hom.app FA).hom ≫ (E.inverse.map (E.counitIso.app F).hom).hom =
          𝟙 _ := cA (fun θ ↦ θ.hom) (E.toAdjunction.right_triangle_components F)
      change (E.inverse.map (E.counitIso.app F).hom).hom ≫ _ =
        (E.inverse.map (E.functor.map SA.f)).hom
      rw [← cancel_epi (E.unitIso.hom.app FA).hom, ← assoc, htriE, id_comp, hnat]
      exact (assoc _ _ _).symm) (by
      apply ((affTotAdj ρ).homEquiv P (ZSh ρ)).injective
      exact (cA ((affTotAdj ρ).homEquiv P (ZSh ρ)) (id_comp _)).trans <|
        (Equiv.apply_symm_apply _ _).trans <|
          (cA (π ≫ ·) (Equiv.apply_symm_apply _ _).symm).trans
            ((affTotAdj ρ).homEquiv_naturality_left π (affConstEtaleIso ρ).hom).symm)
  exact ShortComplex.shortExact_of_iso eSC h1

/-- **Canonical Equivariant Extension Sheaf `ℰ_L`** on `(X, H)_et`. -/
def EquivAffineLine.extSheaf (L : EquivAffineLine H X ρ) :
    Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u} :=
  (etaleExtOfAff (gS H X ρ) (affExtP L) (affExtIncl L) (affExtProj L) (affExtIncl_comp_proj L)).X₂
/-- **Canonical Equivariant `𝔾_m`-Inclusion `𝔾_m ⟶ ℰ_L`** on `(X, H)_et`. -/
def EquivAffineLine.extIncl (L : EquivAffineLine H X ρ) : gmEquivEtaleSheaf H X ρ ⟶ L.extSheaf :=
  (etaleExtOfAff (gS H X ρ) (affExtP L) (affExtIncl L) (affExtProj L) (affExtIncl_comp_proj L)).f
/-- **Canonical Equivariant Degree Projection `ℰ_L ⟶ ℤ_X`** on `(X, H)_et`. -/
def EquivAffineLine.extProj (L : EquivAffineLine H X ρ) :
    L.extSheaf ⟶ (constantSheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (etaleExtOfAff (gS H X ρ) (affExtP L) (affExtIncl L) (affExtProj L) (affExtIncl_comp_proj L)).g
/-- Exactness composition `L.extIncl ≫ L.extProj = 0`. -/
theorem EquivAffineLine.extIncl_comp_proj (L : EquivAffineLine H X ρ) :
    L.extIncl ≫ L.extProj = 0 :=
  (etaleExtOfAff (gS H X ρ) (affExtP L) (affExtIncl L) (affExtProj L) (affExtIncl_comp_proj L)).zero
/-- **Canonical Equivariant Extension Short Complex `0 → 𝔾_m → ℰ_L → ℤ_X → 0`**. -/
@[expose] def EquivAffineLine.extShortComplex (L : EquivAffineLine H X ρ) :
    ShortComplex (Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}) :=
  ShortComplex.mk L.extIncl L.extProj L.extIncl_comp_proj
/-- **Short Exactness of `L.extShortComplex`**. -/
theorem EquivAffineLine.shortExact_extShortComplex (L : EquivAffineLine H X ρ) :
    L.extShortComplex.ShortExact :=
  etaleExtOfAff_shortExact (gS H X ρ) (affExtP L) (affExtIncl L) (affExtProj L)
    (affExtIncl_comp_proj L) (affExtIncl_inj L) (affExt_exact L)
    (locallySurjective_of_away (affExtProj L) fun U d p ↦ by
      obtain ⟨a, ha, ⟨e₀⟩⟩ := L.exists_away_triv U.hom p; exact ⟨a, ha, tEMk d e₀, rfl⟩)
/-- **Equivariant Picard Class `[L] ∈ H^1_H(X, 𝔾_m)`** of an `EquivAffineLine`. -/
@[expose] def EquivAffineLine.picClass (L : EquivAffineLine H X ρ) :
    Sheaf.H (gmEquivEtaleSheaf H X ρ) 1 :=
  Sheaf.H.δ L.shortExact_extShortComplex 0 1 rfl (equivConstOne H X ρ)

private lemma etaleExtOfAff_δ_eq {F₁ F₂ : Sheaf (ET H X ρ) Ab.{u}} {P₁ P₂ : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u}}
    {ι₁ : ((Eeq ρ).inverse.obj F₁).obj ⟶ P₁} {π₁ : P₁ ⟶ cZ} {h₁ : ι₁ ≫ π₁ = 0}
    (hS₁ : (etaleExtOfAff F₁ P₁ ι₁ π₁ h₁).ShortExact)
    {ι₂ : ((Eeq ρ).inverse.obj F₂).obj ⟶ P₂} {π₂ : P₂ ⟶ cZ} {h₂ : ι₂ ≫ π₂ = 0}
    (hS₂ : (etaleExtOfAff F₂ P₂ ι₂ π₂ h₂).ShortExact) (φF : F₁ ⟶ F₂) (α : P₁ ⟶ P₂)
    (hι : ι₁ ≫ α = ((Eeq ρ).inverse.map φF).hom ≫ ι₂) (hπ : α ≫ π₂ = π₁) :
    Sheaf.H.map φF 1 (Sheaf.H.δ hS₁ 0 1 rfl (equivConstOne H X ρ)) =
      Sheaf.H.δ hS₂ 0 1 rfl (equivConstOne H X ρ) := by
  let E := Eeq ρ
  let τ : (etaleExtOfAff F₁ P₁ ι₁ π₁ h₁).X₂ ⟶ (etaleExtOfAff F₂ P₂ ι₂ π₂ h₂).X₂ :=
    ((affTotAdj ρ).homEquiv P₁ _).symm (α ≫ (affTotAdj ρ).unit.app P₂)
  have h12 : φF ≫ (etaleExtOfAff F₂ P₂ ι₂ π₂ h₂).f = (etaleExtOfAff F₁ P₁ ι₁ π₁ h₁).f ≫ τ := by
    apply E.inverse.map_injective
    rw [E.inverse.map_comp, E.inverse.map_comp, Functor.map_preimage, Functor.map_preimage]
    apply ObjectProperty.hom_ext
    change (E.inverse.map φF).hom ≫ ι₂ ≫ (affTotAdj ρ).unit.app P₂ =
      (ι₁ ≫ (affTotAdj ρ).unit.app P₁) ≫ (E.inverse.map τ).hom
    exact (assoc _ _ _).symm.trans <| (cA (· ≫ _) hι.symm).trans <| (assoc _ _ _).trans <|
      (cA (ι₁ ≫ ·) ((Equiv.apply_symm_apply _ _).symm.trans (affTotAdj_unit_map τ).symm)).trans
        (assoc _ _ _).symm
  have h23 : τ ≫ (etaleExtOfAff F₂ P₂ ι₂ π₂ h₂).g = (etaleExtOfAff F₁ P₁ ι₁ π₁ h₁).g ≫ 𝟙 _ := by
    apply ((affTotAdj ρ).homEquiv P₁ (ZSh ρ)).injective
    rw [comp_id, (affTotAdj ρ).homEquiv_naturality_right, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (assoc _ _ _).trans <| (cA (α ≫ ·) ((affTotAdj_unit_map _).trans
      (Equiv.apply_symm_apply _ _))).trans <| (assoc _ _ _).symm.trans (cA (· ≫ _) hπ)
  exact (Sheaf.H.δ_naturality 0 1 rfl hS₁ hS₂ ⟨φF, τ, 𝟙 _, h12, h23⟩ _).symm.trans
    (cA (Sheaf.H.δ hS₂ 0 1 rfl) (Sheaf.H.map_id_apply _))

/-- **Universal Cocycle Comparison**: if an equivariant `𝔾_m`-extension `0 → 𝔾_m → ℰ → ℤ_X → 0`
admits compatible degree-`1` sections `σ U e` over every trivialized affine étale `U` with
cocycle shift `trivRatio e₁ e₂`, then `L.picClass` equals its connecting-homomorphism class. -/
theorem EquivAffineLine.picClass_eq_delta_of_trivSections (L : EquivAffineLine H X ρ)
    {ℰ : Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}}
    {ι : gmEquivEtaleSheaf H X ρ ⟶ ℰ}
    {π : ℰ ⟶ (constantSheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))}
    {h0 : ι ≫ π = 0} (hS : (ShortComplex.mk ι π h0).ShortExact)
    (σ : ∀ (U : EquivAffineEtale H X ρ),
      (L.carrier U.hom ≃ₗ[U.left.unop] U.left.unop) →
        ℰ.obj.obj (op ((equivAffineToEtale H X ρ).obj U)))
    (hproj : ∀ (U : EquivAffineEtale H X ρ) (e : L.carrier U.hom ≃ₗ[U.left.unop] U.left.unop),
      (π.hom.app (op ((equivAffineToEtale H X ρ).obj U))).hom (σ U e) =
        ((toSheafify (equivEtaleTopology H X ρ)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))).app
            (op ((equivAffineToEtale H X ρ).obj U))).hom ⟨1⟩)
    (hcocycle : ∀ (U : EquivAffineEtale H X ρ)
      (e₁ e₂ : L.carrier U.hom ≃ₗ[U.left.unop] U.left.unop),
      σ U e₁ = σ U e₂ + (ι.hom.app (op ((equivAffineToEtale H X ρ).obj U))).hom
        (ofMul (Units.map (Scheme.ΓSpecIso U.left.unop).inv.hom.toMonoidHom (trivRatio e₁ e₂))))
    (hnat : ∀ {W U : EquivAffineEtale H X ρ} (ψ : W ⟶ U) (f : U.left.unop →+* W.left.unop)
      (hf : Spec.map (CommRingCat.ofHom f) = ψ.hom.left)
      (e : L.carrier U.hom ≃ₗ[U.left.unop] U.left.unop),
      (ℰ.obj.map ((equivAffineToEtale H X ρ).map ψ).op).hom (σ U e) =
        σ W (pullTriv (L.rank_eq W.hom) f (L.map f ψ.hom.groupElem (hf ▸ ψ.hom.w))
          (L.span_range _ _ _) e)) :
    L.picClass = Sheaf.H.δ hS 0 1 rfl (equivConstOne H X ρ) := by
  classical
  let gInv (U : EAf H X ρ) : Additive U.left.unopˣ →+ (affGmP ρ).obj (op U) :=
    (Units.map (Scheme.ΓSpecIso U.left.unop).inv.hom.toMonoidHom).toAdditive
  have hG (U : EAf H X ρ) (c : Additive U.left.unopˣ) : (affGmToRing U).hom (gInv U c) = c :=
    toMul.injective <| uE <| by
      change ((Scheme.ΓSpecIso _).inv ≫ (Scheme.ΓSpecIso _).hom).hom c.toMul.val = _
      rw [Iso.inv_hom_id]; rfl
  have hgCancel (U : EAf H X ρ) (u : (affGmP ρ).obj (op U)) :
      gInv U ((affGmToRing U).hom u) = u := toMul.injective <| uE <| by
    change ((Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv).hom u.toMul.val = _
    rw [Iso.hom_inv_id]; rfl
  have hgNat {U W : (EAf H X ρ)ᵒᵖ} (ψ : U ⟶ W) (c : Additive U.unop.left.unopˣ) :
      ((affGmP ρ).map ψ).hom (gInv U.unop c) =
        gInv W.unop (ofMul (Units.map (affRingHom ψ.unop).toMonoidHom c.toMul)) := by
    apply (show Function.Injective (affGmToRing W.unop).hom from fun _ _ h ↦ toMul.injective <|
      uE <| (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso W.unop.left.unop).hom).1 <|
        cA (fun x : Additive W.unop.left.unopˣ ↦ x.toMul.val) h)
    rw [hG]; change ((affGmP ρ).map ψ ≫ affGmToRing W.unop).hom (gInv U.unop c) = _
    rw [← affGmToRing_nat]
    exact cA (ofH[(Units.map (affRingHom ψ.unop).toMonoidHom).toAdditive]).hom (hG U.unop c)
  let α : affExtP L ⟶ ((Eeq ρ).inverse.obj ℰ).obj :=
    { app := fun U ↦
        let fι := (((Eeq ρ).inverse.map ι).hom.app U).hom
        let sU (e : L.carrier U.unop.hom ≃ₗ[U.unop.left.unop] U.unop.left.unop) :
            ((Eeq ρ).inverse.obj ℰ).obj.obj U := σ U.unop e
        ofH[⟨⟨fun p ↦
          (if hM : Nonempty (L.carrier U.unop.hom ≃ₗ[U.unop.left.unop] U.unop.left.unop) then
            p.1.1.down • sU hM.some else 0) + fι (gInv U.unop p.1.2), by
          split_ifs <;> (simp [map_zero]; rfl)⟩, fun a b ↦ by
          dsimp only; split_ifs with hM
          · simp only [AddSubgroup.coe_add, Prod.fst_add, ULift.add_down, Prod.snd_add, add_zsmul,
              map_add]; abel
          · simp only [AddSubgroup.coe_add, Prod.snd_add, map_add, zero_add]; rfl⟩]
      naturality := fun {U W} ψ ↦ aE fun p ↦ by
        let iW := (((Eeq ρ).inverse.map ι).hom.app W).hom
        have hιn : ∀ u, (((Eeq ρ).inverse.obj ℰ).obj.map ψ).hom
            ((((Eeq ρ).inverse.map ι).hom.app U).hom u) = iW (((affGmP ρ).map ψ).hom u) := fun u ↦
          cA (fun f : (affGmP ρ).obj U ⟶ _ ↦ f.hom u)
            (((Eeq ρ).inverse.map ι).hom.naturality ψ).symm
        symm; change (((Eeq ρ).inverse.obj ℰ).obj.map ψ).hom (_ + _) = _ + iW _
        rw [map_add, hιn, hgNat]
        by_cases hM : Nonempty (L.carrier U.unop.hom ≃ₗ[U.unop.left.unop] U.unop.left.unop)
        · let eP := pullTriv (L.rank_eq W.unop.hom) (affRingHom ψ.unop)
            (L.map _ _ (affRingHom_w ψ.unop)) (L.span_range _ _ _) hM.some
          have hW : Nonempty (L.carrier W.unop.hom ≃ₗ[W.unop.left.unop] W.unop.left.unop) := ⟨eP⟩
          let sW : ((Eeq ρ).inverse.obj ℰ).obj.obj W := σ W.unop hW.some
          simp only [hM, hW, ↓reduceDIte]
          have h1 : (((Eeq ρ).inverse.obj ℰ).obj.map ψ).hom (p.1.1.down • σ U.unop hM.some) =
              p.1.1.down • sW + p.1.1.down • iW (gInv W.unop (ofMul (trivRatio eP hW.some))) :=
            ((((Eeq ρ).inverse.obj ℰ).obj.map ψ).hom.map_zsmul _ _).trans <|
              (cA (p.1.1.down • ·) <|
                (hnat ψ.unop (affRingHom ψ.unop) (affRingHom_spec ψ.unop) hM.some).trans
                  (hcocycle W.unop _ hW.some)).trans (smul_add _ _ _)
          have h2 : p.1.1.down • iW (gInv W.unop (ofMul (trivRatio eP hW.some))) =
              iW (gInv W.unop (ofMul (trivRatio eP hW.some ^ p.1.1.down))) := by
            rw [← map_zsmul, ← map_zsmul]; rfl
          refine (congrArg (· + _) h1).trans <| (add_assoc _ _ _).trans <|
            congrArg (p.1.1.down • sW + ·) <| (congrArg (· + _) h2).trans <|
              (iW.map_add _ _).symm.trans <| cA iW <| ((gInv W.unop).map_add _ _).symm.trans <|
                cA (gInv W.unop) ?_
          change ofMul (trivRatio eP hW.some ^ p.1.1.down) +
              ofMul (Units.map (affRingHom ψ.unop).toMonoidHom p.1.2.toMul) =
            ofMul (tERatio (L.rank_eq W.unop.hom) (affRingHom ψ.unop)
              (L.map _ _ (affRingHom_w ψ.unop)) (L.span_range _ _ _) ^ p.1.1.down *
                Units.map (affRingHom ψ.unop).toMonoidHom p.1.2.toMul)
          simp only [tERatio, hM, ↓reduceDIte]; rfl
        · have hp0 : p.1.1.down = 0 := cA ULift.down (p.2 hM)
          simp only [hM, ↓reduceDIte, map_zero, zero_add]
          have hzero : (if hW : Nonempty (L.carrier W.unop.hom ≃ₗ[W.unop.left.unop]
              W.unop.left.unop) then p.1.1.down • (σ W.unop hW.some :
                ((Eeq ρ).inverse.obj ℰ).obj.obj W) else 0) = 0 := by split_ifs <;> simp [hp0]
          exact (zero_add _).symm.trans (congrArg₂ (· + ·) hzero.symm
            (cA (fun x ↦ iW (gInv W.unop (ofMul x))) (by rw [hp0, zpow_zero, one_mul]))) }
  let τ : L.extSheaf ⟶ ℰ := ((affTotAdj ρ).homEquiv (affExtP L) ℰ).symm α
  have h12 : 𝟙 (gS H X ρ) ≫ ι = L.extIncl ≫ τ := by
    rw [id_comp]; apply (Eeq ρ).inverse.map_injective
    dsimp only [EquivAffineLine.extIncl, EquivAffineLine.extSheaf]
    rw [(Eeq ρ).inverse.map_comp, Functor.map_preimage]; apply ObjectProperty.hom_ext
    change ((Eeq ρ).inverse.map ι).hom = (affExtIncl L ≫ (affTotAdj ρ).unit.app (affExtP L)) ≫ _
    rw [assoc, affTotAdj_unit_map, Equiv.apply_symm_apply]
    refine NatTrans.ext (funext fun U ↦ aE fun u ↦ ?_)
    have h0' : (if hM : Nonempty (L.carrier U.unop.hom ≃ₗ[U.unop.left.unop] U.unop.left.unop) then
        (0 : ℤ) • (σ U.unop hM.some : ((Eeq ρ).inverse.obj ℰ).obj.obj U) else 0) = 0 := by
      split_ifs <;> simp
    exact (zero_add _).symm.trans (congrArg₂ (· + ·) h0'.symm
      (cA (((Eeq ρ).inverse.map ι).hom.app U).hom (hgCancel U.unop u).symm))
  have h23 : τ ≫ π = L.extProj ≫ 𝟙 (ZSh ρ) := by
    rw [comp_id]; dsimp only [EquivAffineLine.extProj, EquivAffineLine.extSheaf] at τ ⊢
    apply ((affTotAdj ρ).homEquiv (affExtP L) (ZSh ρ)).injective
    rw [(affTotAdj ρ).homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine NatTrans.ext (funext fun U ↦ aE fun p ↦ ?_)
    have hπ0 : ∀ u, (((Eeq ρ).inverse.map π).hom.app U).hom
        ((((Eeq ρ).inverse.map ι).hom.app U).hom u) = 0 := fun u ↦
      cA (fun f : (affGmP ρ).obj U ⟶ _ ↦ f.hom u)
        (cA (fun θ : gS H X ρ ⟶ ZSh ρ ↦ θ.hom.app ((equivAffineToEtale H X ρ).op.obj U)) h0)
    change (((Eeq ρ).inverse.map π).hom.app U).hom (_ + _) = ((toAffConst ρ).app U).hom p.1.1
    rw [map_add, hπ0, add_zero]
    by_cases hM : Nonempty (L.carrier U.unop.hom ≃ₗ[U.unop.left.unop] U.unop.left.unop)
    · simp only [hM, ↓reduceDIte]
      exact ((((Eeq ρ).inverse.map π).hom.app U).hom.map_zsmul _ _).trans <|
        (cA (p.1.1.down • ·) (hproj U.unop hM.some)).trans <|
          (map_zsmul (((toAffConst ρ).app U).hom) p.1.1.down ⟨1⟩).symm.trans <|
            cA _ (ULift.ext (by simp))
    · simp only [hM, ↓reduceDIte, map_zero, p.2 hM]
  exact ((Sheaf.H.map_id_apply L.picClass).symm.trans
    (Sheaf.H.δ_naturality 0 1 rfl L.shortExact_extShortComplex hS ⟨𝟙 _, τ, 𝟙 _, h12, h23⟩
      (equivConstOne H X ρ)).symm).trans (cA _ (Sheaf.H.map_id_apply _))

/-- **Vanishing of `picClass` for the Trivial Bundle**: `[𝒪_X] = 0` in `H^1_H(X, 𝔾_m)`. -/
theorem EquivAffineLine.picClass_trivial :
    (EquivAffineLine.trivial (H := H) X ρ).picClass = 0 := by
  let L := EquivAffineLine.trivial (H := H) X ρ
  let eCh (A : Type u) [CommRing A] : A ≃ₗ[A] A :=
    (⟨LinearEquiv.refl A A⟩ : Nonempty (A ≃ₗ[A] A)).some
  let sAff : cZ ⟶ affExtP L :=
    { app := fun U ↦ ofH[⟨⟨fun d ↦
          ⟨(d, ofMul (trivRatio (LinearEquiv.refl _ _) (eCh U.unop.left.unop) ^ d.down)),
            fun h ↦ absurd ⟨LinearEquiv.refl _ _⟩ h⟩,
        Subtype.ext <| Prod.ext rfl <| toMul.injective <| by simp⟩,
        fun _ _ ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by simp [zpow_add]⟩]
      naturality := fun {U W} ψ ↦ aE fun d ↦ Subtype.ext <| Prod.ext rfl <| toMul.injective <| by
        symm
        let f := affRingHom ψ.unop; let φ := L.map f ψ.unop.hom.groupElem (affRingHom_w ψ.unop)
        change tERatio (L.rank_eq W.unop.hom) f φ (L.span_range _ _ _) ^ d.down *
          Units.map f.toMonoidHom (trivRatio (LinearEquiv.refl _ _) (eCh _) ^ d.down) =
          trivRatio (LinearEquiv.refl _ _) (eCh _) ^ d.down
        rw [map_zpow, ← mul_zpow]; congr 1
        have hM : Nonempty (L.carrier U.unop.hom ≃ₗ[U.unop.left.unop] U.unop.left.unop) :=
          ⟨LinearEquiv.refl _ _⟩
        have hrefl : pullTriv (L.rank_eq W.unop.hom) f φ (L.span_range _ _ _)
            (LinearEquiv.refl _ _) = LinearEquiv.refl _ _ :=
          pullTriv_eq_of_symm_one ((pullTriv_symm_one _ _ _ _ _).trans (map_one f))
        simp only [tERatio, hM, ↓reduceDIte]
        exact (cA (trivRatio (pullTriv (L.rank_eq W.unop.hom) f φ (L.span_range _ _ _) hM.some)
            (eCh W.unop.left.unop) * ·)
          (trivRatio_pullTriv (L.rank_eq W.unop.hom) f φ (L.span_range _ _ _)
            (LinearEquiv.refl _ _) hM.some).symm).trans <|
          (mul_comm _ _).trans <|
            (trivRatio_mul _ _ (eCh W.unop.left.unop)).trans
              (cA (fun e ↦ trivRatio e (eCh W.unop.left.unop)) hrefl) }
  let s' := ((affTotAdj ρ).homEquiv cZ L.extSheaf).symm (sAff ≫ (affTotAdj ρ).unit.app (affExtP L))
  have hs' : s' ≫ L.extProj = (affConstEtaleIso ρ).hom := by
    apply ((affTotAdj ρ).homEquiv cZ (ZSh ρ)).injective
    rw [(affTotAdj ρ).homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact (assoc _ _ _).trans <| (cA (sAff ≫ ·) ((affTotAdj_unit_map L.extProj).trans
      (Equiv.apply_symm_apply _ _))).trans <| (assoc _ _ _).symm.trans <|
      (cA (· ≫ toAffConst ρ) (by ext _ _; rfl : sAff ≫ affExtProj L = 𝟙 _)).trans <|
      (id_comp _).trans (Equiv.apply_symm_apply _ _).symm
  let s : ZSh ρ ⟶ L.extSheaf := (affConstEtaleIso ρ).inv ≫ s'
  have hs : s ≫ L.extProj = 𝟙 (ZSh ρ) :=
    (assoc _ _ _).trans <| (cA (_ ≫ ·) hs').trans (affConstEtaleIso ρ).inv_hom_id
  have h1 : Sheaf.H.map L.extProj 0 (Abelian.Ext.addEquiv₀.symm s) = equivConstOne H X ρ :=
    Abelian.Ext.addEquiv₀.injective <| by
      rw [Sheaf.H.addEquiv₀_map, AddEquiv.apply_symm_apply, addEquiv₀_equivConstOne, hs]
  change Sheaf.H.δ L.shortExact_extShortComplex 0 1 rfl (equivConstOne H X ρ) = 0
  rw [← h1]; exact (Sheaf.H.exact_map_δ L.shortExact_extShortComplex 0 1 rfl _).2 ⟨_, rfl⟩

/-- **Isomorphism Invariance of `picClass`**. -/
theorem EquivAffineLine.picClass_eq_of_iso {L₁ L₂ : EquivAffineLine H X ρ} (e : L₁.Iso L₂) :
    L₁.picClass = L₂.picClass := by
  have hsp (U : (EAf H X ρ)ᵒᵖ) :
      Submodule.span U.unop.left.unop (Set.range (e.equiv U.unop.hom).toLinearMap) = ⊤ :=
    top_unique fun y _ ↦ Submodule.subset_span ⟨(e.equiv U.unop.hom).symm y,
      (e.equiv U.unop.hom).apply_symm_apply y⟩
  let α : affExtP L₁ ⟶ affExtP L₂ :=
    { app := fun U ↦ tEMap (L₂.rank_eq U.unop.hom) (RingHom.id _) (e.equiv U.unop.hom).toLinearMap
        (hsp U)
      naturality := fun {U W} ψ ↦ by
        let φ₁ := L₁.map (affRingHom ψ.unop) ψ.unop.hom.groupElem (affRingHom_w ψ.unop)
        let φ₂ := L₂.map (affRingHom ψ.unop) ψ.unop.hom.groupElem (affRingHom_w ψ.unop)
        have h1 : Submodule.span W.unop.left.unop
            (Set.range (φ₂.comp (e.equiv U.unop.hom).toLinearMap)) = ⊤ :=
          top_unique fun y _ ↦ by
            have hy : y ∈ Submodule.span W.unop.left.unop (Set.range φ₂) := by
              rw [L₂.span_range]; trivial
            refine Submodule.span_mono ?_ hy
            rintro _ ⟨x, rfl⟩; exact ⟨(e.equiv U.unop.hom).symm x, by simp⟩
        have h2 : Submodule.span W.unop.left.unop
            (Set.range ((e.equiv W.unop.hom).toLinearMap.comp φ₁)) = ⊤ := by
          rw [LinearMap.coe_comp, Set.range_comp, ← Submodule.map_span, L₁.span_range,
            Submodule.map_top, LinearEquiv.range]
        exact ((tEMap_comp (L₂.rank_eq U.unop.hom) (L₂.rank_eq W.unop.hom) (affRingHom ψ.unop)
          (RingHom.id _) φ₂ _ (φ₂.comp (e.equiv U.unop.hom).toLinearMap) (fun _ ↦ rfl)
          (L₂.span_range _ _ _) (hsp U) h1).symm.trans <|
          (tEMap_congr (L₂.rank_eq W.unop.hom) (RingHom.comp_id _)
            (fun x ↦ (e.naturality _ _ _ x).symm) h1 h2).trans
            (tEMap_comp (L₁.rank_eq W.unop.hom) (L₂.rank_eq W.unop.hom) (RingHom.id _)
              (affRingHom ψ.unop) _ φ₁ ((e.equiv W.unop.hom).toLinearMap.comp φ₁) (fun _ ↦ rfl)
              (hsp W) (L₁.span_range _ _ _) h2)).symm }
  exact (Sheaf.H.map_id_apply L₁.picClass).symm.trans <|
    etaleExtOfAff_δ_eq (h₁ := affExtIncl_comp_proj L₁) L₁.shortExact_extShortComplex
      (h₂ := affExtIncl_comp_proj L₂) L₂.shortExact_extShortComplex (𝟙 _) α
      (NatTrans.ext <| funext fun U ↦ aE fun u ↦ by
        have h1 : ((Eeq ρ).inverse.map (𝟙 (gS H X ρ))).hom = 𝟙 _ :=
          cA (sheafToPresheaf (EAt H X ρ) Ab.{u}).map ((Eeq ρ).inverse.map_id _)
        rw [h1, id_comp]; change ((affGmToRing U.unop ≫ tEIncl _ _) ≫ tEMap _ _ _ _).hom u = _
        rw [assoc, tEIncl_nat]; exact cA (tEIncl _ _).hom (cA ofMul (uE rfl))) (by ext _ _; rfl)

private def pairExtP (L₁ L₂ : EquivAffineLine H X ρ) : (EAf H X ρ)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of
    (tEPairGrp U.unop.left.unop (L₁.carrier U.unop.hom) (L₂.carrier U.unop.hom))
  map {_ _} ψ := ofH[⟨⟨fun q ↦
      ⟨(((affExtP L₁).map ψ).hom q.1.1, ((affExtP L₂).map ψ).hom q.1.2), q.2⟩,
      Subtype.ext (Prod.ext (map_zero _) (map_zero _))⟩,
      fun _ _ ↦ Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))⟩]
  map_id U := aE fun q ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom ((affExtP L₁).map_id U) q.1.1)
    (ConcreteCategory.congr_hom ((affExtP L₂).map_id U) q.1.2)
  map_comp ψ₂ ψ₁ := aE fun q ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom ((affExtP L₁).map_comp ψ₂ ψ₁) q.1.1)
    (ConcreteCategory.congr_hom ((affExtP L₂).map_comp ψ₂ ψ₁) q.1.2)
private def tensorMulHom (L₁ L₂ : EquivAffineLine H X ρ) :
    pairExtP L₁ L₂ ⟶ affExtP (L₁.tensor L₂) where
  app U := tETensorHom U.unop.left.unop (L₁.carrier U.unop.hom) (L₂.carrier U.unop.hom)
  naturality {_ W} ψ := aE fun q ↦
    let _ := (L₁.tensor L₂).projective W.unop.hom
    tETensorHom_nat (L₁.rank_eq W.unop.hom) (L₂.rank_eq W.unop.hom)
      ((L₁.tensor L₂).rank_eq W.unop.hom) (affRingHom ψ.unop)
      (L₁.map _ _ _) (L₂.map _ _ _) ((L₁.tensor L₂).map _ _ _) (fun _ _ ↦ rfl) (L₁.span_range _ _ _)
      (L₂.span_range _ _ _)
      ((L₁.tensor L₂).span_range (affRingHom ψ.unop) ψ.unop.hom.groupElem (affRingHom_w ψ.unop)) q

/-- **Tensor-Product Additivity of `picClass`**:
`(L₁.tensor L₂).picClass = L₁.picClass + L₂.picClass` in `H^1_H(X, 𝔾_m)`. -/
theorem EquivAffineLine.picClass_tensor (L₁ L₂ : EquivAffineLine H X ρ) :
    (L₁.tensor L₂).picClass = L₁.picClass + L₂.picClass := by
  let G := gS H X ρ; let E := Eeq ρ; let P₁₂ := pairExtP L₁ L₂
  let fstU (U : (EAf H X ρ)ᵒᵖ) := (E.inverse.map (biprod.fst : G ⊞ G ⟶ G)).hom.app U
  let sndU (U : (EAf H X ρ)ᵒᵖ) := (E.inverse.map (biprod.snd : G ⊞ G ⟶ G)).hom.app U
  let ι₁₂ : (E.inverse.obj (G ⊞ G)).obj ⟶ P₁₂ :=
    { app := fun U ↦ ofH[⟨⟨fun c ↦ ⟨((affExtIncl L₁).app U (fstU U c),
            (affExtIncl L₂).app U (sndU U c)), rfl⟩,
          Subtype.ext (Prod.ext (by change ((affExtIncl L₁).app U).hom ((fstU U).hom 0) = 0; simp)
            (by change ((affExtIncl L₂).app U).hom ((sndU U).hom 0) = 0; simp))⟩,
          fun x y ↦ Subtype.ext (Prod.ext
            ((cA ((affExtIncl L₁).app U).hom ((fstU U).hom.map_add x y)).trans (map_add ..))
            ((cA ((affExtIncl L₂).app U).hom ((sndU U).hom.map_add x y)).trans (map_add ..)))⟩]
      naturality := fun {U W} ψ ↦ aE fun c ↦ Subtype.ext <| Prod.ext
        ((cA ((affExtIncl L₁).app W) (ConcreteCategory.congr_hom
            ((E.inverse.map biprod.fst).hom.naturality ψ) c)).trans
          (ConcreteCategory.congr_hom ((affExtIncl L₁).naturality ψ) (fstU U c)))
        ((cA ((affExtIncl L₂).app W) (ConcreteCategory.congr_hom
            ((E.inverse.map biprod.snd).hom.naturality ψ) c)).trans
          (ConcreteCategory.congr_hom ((affExtIncl L₂).naturality ψ) (sndU U c))) }
  let π₁₂ : P₁₂ ⟶ cZ := ⟨fun _ ↦ ofH[⟨⟨fun q ↦ q.1.1.1.1, rfl⟩, fun _ _ ↦ rfl⟩],
    fun {_ _} _ ↦ aE fun _ ↦ rfl⟩
  have h0 : ι₁₂ ≫ π₁₂ = 0 := by ext _ _; rfl
  have hBip (U : (EAf H X ρ)ᵒᵖ) : (∀ a b, fstU U a = fstU U b → sndU U a = sndU U b → a = b) ∧
      (∀ x y, ∃ c, fstU U c = x ∧ sndU U c = y) := by
    have : E.inverse.PreservesZeroMorphisms :=
      E.symm.functor.preservesZeroMorphisms_of_isRightAdjoint
    let inlU := (E.inverse.map (biprod.inl : G ⟶ G ⊞ G)).hom.app U
    let inrU := (E.inverse.map (biprod.inr : G ⟶ G ⊞ G)).hom.app U
    have htot := cA (fun θ : G ⊞ G ⟶ G ⊞ G ↦ (E.inverse.map θ).hom.app U) biprod.total
    have hf1 := cA (fun θ : G ⟶ G ↦ (E.inverse.map θ).hom.app U) (biprod.inl_fst (X := G) (Y := G))
    have hf2 := cA (fun θ : G ⟶ G ↦ (E.inverse.map θ).hom.app U) (biprod.inr_fst (X := G) (Y := G))
    have hs1 := cA (fun θ : G ⟶ G ↦ (E.inverse.map θ).hom.app U) (biprod.inl_snd (X := G) (Y := G))
    have hs2 := cA (fun θ : G ⟶ G ↦ (E.inverse.map θ).hom.app U) (biprod.inr_snd (X := G) (Y := G))
    refine ⟨fun a b h1 h2 ↦ ?_, fun x y ↦ ⟨inlU x + inrU y,
        (map_add _ _ _).trans <| (congrArg₂ (· + ·) (ConcreteCategory.congr_hom hf1 x)
          (ConcreteCategory.congr_hom hf2 y)).trans <| by
          rw [E.inverse.map_id, E.inverse.map_zero]; exact add_zero x,
        (map_add _ _ _).trans <| (congrArg₂ (· + ·) (ConcreteCategory.congr_hom hs1 x)
          (ConcreteCategory.congr_hom hs2 y)).trans <| by
          rw [E.inverse.map_id, E.inverse.map_zero]; exact zero_add y⟩⟩
    have ha : inlU (fstU U a) + inrU (sndU U a) = a := ConcreteCategory.congr_hom htot a
    have hb : inlU (fstU U b) + inrU (sndU U b) = b := ConcreteCategory.congr_hom htot b
    rw [← ha, ← hb, h1, h2]
  have hS₁₂ : (etaleExtOfAff (G ⊞ G) P₁₂ ι₁₂ π₁₂ h0).ShortExact :=
    etaleExtOfAff_shortExact (G ⊞ G) P₁₂ ι₁₂ π₁₂ h0
      (fun U a b hab ↦ (hBip U).1 a b (affExtIncl_inj L₁ U (cA (fun q ↦ q.1.1) hab))
        (affExtIncl_inj L₂ U (cA (fun q ↦ q.1.2) hab)))
      (fun U q hq ↦ by
        obtain ⟨g₁, hg₁⟩ := affExt_exact L₁ U q.1.1 hq
        obtain ⟨g₂, hg₂⟩ := affExt_exact L₂ U q.1.2 (q.2.symm.trans hq)
        obtain ⟨c, hc₁, hc₂⟩ := (hBip U).2 g₁ g₂
        exact ⟨c, Subtype.ext (Prod.ext
          (by change (affExtIncl L₁).app U (fstU U c) = _; rw [hc₁, hg₁])
          (by change (affExtIncl L₂).app U (sndU U c) = _; rw [hc₂, hg₂]))⟩)
      (locallySurjective_of_away π₁₂ fun U d p ↦ by
        obtain ⟨a₁, ha₁, ⟨e₁⟩⟩ := L₁.exists_away_triv U.hom p
        obtain ⟨a₂, ha₂, ⟨e₂⟩⟩ := L₂.exists_away_triv U.hom p
        let a := a₁ * a₂; let B := Localization.Away a; let sf := sp[algebraMap U.left.unop B]
        have mkW {x : U.left.unop} (hx : IsUnit (algebraMap U.left.unop B x)) :
            (sf ≫ U.hom) ≫ (ρ 1).asIso.hom = sp[(IsLocalization.Away.lift x hx :
              Localization.Away x →+* B)] ≫
              (sp[algebraMap U.left.unop (Localization.Away x)] ≫ U.hom) :=
          (cA ((sf ≫ U.hom) ≫ ·) (by simp)).trans <| (comp_id _).trans <| (cA (· ≫ U.hom)
            ((cA (fun φ ↦ sp[φ]) (IsLocalization.Away.lift_comp x hx).symm).trans
              (Spec.map_comp _ _))).trans (assoc _ _ _)
        have hu : IsUnit (algebraMap U.left.unop B a₁ * algebraMap U.left.unop B a₂) := by
          rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit a
        exact ⟨a, p.isPrime.mul_notMem ha₁ ha₂, ⟨(tEMk d (pullTriv (L₁.rank_eq (sf ≫ U.hom)) _
          (L₁.map _ 1 (mkW (isUnit_of_mul_isUnit_left hu))) (L₁.span_range _ _ _) e₁), tEMk d
          (pullTriv (L₂.rank_eq (sf ≫ U.hom)) _ (L₂.map _ 1 (mkW (isUnit_of_mul_isUnit_right hu)))
            (L₂.span_range _ _ _) e₂)), rfl⟩, rfl⟩)
  let δP := Sheaf.H.δ hS₁₂ 0 1 rfl (equivConstOne H X ρ)
  have hfst : Sheaf.H.map biprod.fst 1 δP = L₁.picClass :=
    etaleExtOfAff_δ_eq hS₁₂ (h₂ := affExtIncl_comp_proj L₁) L₁.shortExact_extShortComplex biprod.fst
      ⟨fun _ ↦ ofH[⟨⟨fun q ↦ q.1.1, rfl⟩, fun _ _ ↦ rfl⟩], fun {_ _} _ ↦ aE fun _ ↦ rfl⟩
      (by ext _ _; rfl) (by ext _ _; rfl)
  have hsnd : Sheaf.H.map biprod.snd 1 δP = L₂.picClass :=
    etaleExtOfAff_δ_eq hS₁₂ (h₂ := affExtIncl_comp_proj L₂) L₂.shortExact_extShortComplex biprod.snd
      ⟨fun _ ↦ ofH[⟨⟨fun q ↦ q.1.2, rfl⟩, fun _ _ ↦ rfl⟩], fun {_ _} _ ↦ aE fun _ ↦ rfl⟩
      (by ext _ _; rfl) (by ext U q; exact q.2.symm)
  have hcodiag : (biprod.desc (𝟙 G) (𝟙 G) : G ⊞ G ⟶ G) = biprod.fst + biprod.snd :=
    biprod.hom_ext' _ _ (by simp) (by simp)
  have hmul : Sheaf.H.map (biprod.desc (𝟙 G) (𝟙 G)) 1 δP = (L₁.tensor L₂).picClass :=
    etaleExtOfAff_δ_eq hS₁₂ (h₂ := affExtIncl_comp_proj (L₁.tensor L₂))
      (L₁.tensor L₂).shortExact_extShortComplex (biprod.desc (𝟙 G) (𝟙 G)) (tensorMulHom L₁ L₂)
      (NatTrans.ext <| funext fun U ↦ aE fun c ↦
        (tETensorHom_incl _ _ _ _ _).trans <|
          cA (tEIncl _ _).hom <| ((affGmToRing U.unop).hom.map_add _ _).symm.trans <|
            cA (affGmToRing U.unop).hom
              (cA (fun θ : G ⊞ G ⟶ G ↦ (E.inverse.map θ).hom.app U c) hcodiag).symm)
      (by ext _ _; rfl)
  rw [← hmul, hcodiag, Sheaf.H.map_apply, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add,
    ← Sheaf.H.map_apply, ← Sheaf.H.map_apply, hfst, hsnd]
end FixedSpace

/-- Exposed canonical group-restriction isomorphism on `𝔾_m`. -/
@[expose] def gmRestrictIso {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) :
    (equivSheafRestrict ρ φ AddCommGrpCat.{u}).obj (gmEquivEtaleSheaf H₂ X ρ) ≅
      gmEquivEtaleSheaf H₁ X (ρ.comp φ) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext _; rfl))

/-- **Group-Restriction Compatibility of `picClass`**. -/
theorem EquivAffineLine.picClass_restrict {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    {ρ : H₂ →* Aut X} (φ : H₁ →* H₂) (L : EquivAffineLine H₂ X ρ) :
    (L.restrict φ).picClass =
      Sheaf.H.map (gmRestrictIso ρ φ).hom 1 (equivCohomRestrict ρ φ _ 1 L.picClass) := by
  let ρ₁ := ρ.comp φ; let R := equivSheafRestrict ρ φ Ab.{u}; let E₁ := Eeq ρ₁
  let uA : EAf H₁ X ρ₁ ⥤ EAf H₂ X ρ :=
    { obj := fun U ↦ U
      map := fun ψ ↦ InducedCategory.homMk ⟨φ ψ.hom.groupElem, ψ.hom.left, ψ.hom.w⟩
      map_id := fun _ ↦ InducedCategory.hom_ext <| EquivEtaleHom.hom_ext H₂ X ρ (map_one φ) rfl
      map_comp := fun _ _ ↦ InducedCategory.hom_ext <|
        EquivEtaleHom.hom_ext H₂ X ρ (map_mul φ _ _) rfl }
  have huEq : affExtP (L.restrict φ) = uA.op ⋙ affExtP L :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {_ W} _ ↦
      (tEMap_congr (L.rank_eq W.unop.hom) rfl (fun _ ↦ rfl) _ _).trans <|
        (id_comp _).symm.trans (comp_id _).symm
  let α : affExtP (L.restrict φ) ⟶ (E₁.inverse.obj (R.obj L.extSheaf)).obj :=
    (eqToHom huEq) ≫ Functor.whiskerLeft uA.op ((affTotAdj ρ).unit.app (affExtP L))
  let τ : (L.restrict φ).extSheaf ⟶ R.obj L.extSheaf :=
    ((affTotAdj ρ₁).homEquiv (affExtP (L.restrict φ)) (R.obj L.extSheaf)).symm α
  have h12 : (gmRestrictIso ρ φ).inv ≫ R.map L.extIncl = (L.restrict φ).extIncl ≫ τ := by
    apply E₁.inverse.map_injective; rw [E₁.inverse.map_comp, E₁.inverse.map_comp]
    apply ObjectProperty.hom_ext
    have hL : (E₁.inverse.map (gmRestrictIso ρ φ).inv).hom ≫
        (E₁.inverse.map (R.map L.extIncl)).hom = affExtIncl (L.restrict φ) ≫ α := by
      ext U u
      have hpre : (Eeq ρ).inverse.map L.extIncl =
          ObjectProperty.homMk (affExtIncl L ≫ (affTotAdj ρ).unit.app (affExtP L)) :=
        Functor.map_preimage (Eeq ρ).inverse _
      change ((Eeq ρ).inverse.map L.extIncl).hom.app (op (uA.obj U.unop)) u = _; rw [hpre]; rfl
    have hpre₁ : E₁.inverse.map (L.restrict φ).extIncl = ObjectProperty.homMk
        (affExtIncl (L.restrict φ) ≫ (affTotAdj ρ₁).unit.app (affExtP (L.restrict φ))) :=
      Functor.map_preimage E₁.inverse _
    exact hL.trans ((cA (·.hom ≫ _) hpre₁).trans <| (assoc (affExtIncl (L.restrict φ)) _ _).trans <|
      cA (affExtIncl (L.restrict φ) ≫ ·) ((affTotAdj_unit_map τ).trans
        (Equiv.apply_symm_apply _ _))).symm
  have h23 : τ ≫ R.map L.extProj = (L.restrict φ).extProj ≫ equivConstRestrict ρ φ ZAb.{u} := by
    apply ((affTotAdj ρ₁).homEquiv (affExtP (L.restrict φ)) (R.obj (ZSh ρ))).injective
    have hc : toSheafify (ET H₁ X ρ₁) cZ ≫ (equivConstRestrict ρ φ ZAb.{u}).hom =
        Functor.whiskerLeft (restrictActionFunctor ρ φ).op (toSheafify (ET H₂ X ρ) cZ) :=
      ((sheafificationAdjunction (ET H₁ X ρ₁) Ab.{u}).homEquiv cZ _).apply_symm_apply _
    have hL : (affTotAdj ρ₁).homEquiv (affExtP (L.restrict φ)) (R.obj (ZSh ρ))
          (τ ≫ R.map L.extProj) = affExtProj (L.restrict φ) ≫
            Functor.whiskerLeft (equivAffineToEtale H₁ X ρ₁).op
              (Functor.whiskerLeft (restrictActionFunctor ρ φ).op (toSheafify (ET H₂ X ρ) cZ)) :=
      ((affTotAdj ρ₁).homEquiv_naturality_right τ (R.map L.extProj)).trans <|
      (cA (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <| (assoc (eqToHom huEq) _ _).trans <|
      (cA (eqToHom huEq ≫ Functor.whiskerLeft uA.op ·)
        ((affTotAdj_unit_map L.extProj).trans (Equiv.apply_symm_apply _ _))).trans <|
      (cA (eqToHom huEq ≫ ·)
        (Functor.whiskerLeft_comp uA.op (affExtProj L) (toAffConst ρ))).trans <|
      (assoc _ _ _).symm.trans (cA (· ≫ _) (by ext _ _; rfl))
    exact hL.trans <| (((affTotAdj ρ₁).homEquiv_naturality_right (X := affExtP (L.restrict φ))
      (Y := ZSh ρ₁) (Y' := R.obj (ZSh ρ)) (L.restrict φ).extProj
      (equivConstRestrict ρ φ ZAb.{u})).trans <|
      (cA (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
      (assoc (affExtProj (L.restrict φ)) (toAffConst ρ₁) _).trans <|
      cA (affExtProj (L.restrict φ) ≫ ·)
        ((Functor.whiskerLeft_comp _ _ _).symm.trans (cA (Functor.whiskerLeft _) hc))).symm
  have hc1 : Sheaf.H.map (equivConstRestrict ρ φ ZAb.{u}) 0 (equivConstOne H₁ X ρ₁) =
      equivCohomRestrict ρ φ _ 0 (equivConstOne H₂ X ρ) := Abelian.Ext.addEquiv₀.injective <| by
    rw [Sheaf.H.addEquiv₀_map, equivCohomRestrict_eq, Sheaf.H.addEquiv₀_pullback,
      addEquiv₀_equivConstOne, addEquiv₀_equivConstOne, R.map_id, id_comp, comp_id]
  exact ((cA (Sheaf.H.map (gmRestrictIso ρ φ).hom 1) <|
    (Sheaf.H.pullback_δ R (equivConstRestrict ρ φ ZAb.{u}) L.shortExact_extShortComplex 0 1 rfl
      (equivConstOne H₂ X ρ)).trans <|
    (cA (Sheaf.H.δ (L.shortExact_extShortComplex.map_of_exact R) 0 1 rfl) hc1.symm).trans <|
    Sheaf.H.δ_naturality 0 1 rfl (L.restrict φ).shortExact_extShortComplex
      (L.shortExact_extShortComplex.map_of_exact R)
      ⟨(gmRestrictIso ρ φ).inv, τ, equivConstRestrict ρ φ ZAb.{u}, h12, h23⟩ _).trans <|
    (Sheaf.H.map_comp_apply (gmRestrictIso ρ φ).inv (gmRestrictIso ρ φ).hom _).symm.trans <|
    (cA (fun f ↦ Sheaf.H.map f 1 _) (gmRestrictIso ρ φ).inv_hom_id).trans
      (Sheaf.H.map_id_apply _)).symm

/-- Exposed equivariant `𝔾_m` pushforward morphism `𝔾_{m, Y} ⟶ g_* 𝔾_{m, X}`. -/
@[expose] def gmPushforward {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
    (g : X ⟶ Y) (hg : ∀ h, (ρX h).asIso.hom ≫ g = g ≫ (ρY h).asIso.hom) :
    gmEquivEtaleSheaf H Y ρY ⟶
      ((equivBaseChangeFunctor g hg).sheafPushforwardContinuous AddCommGrpCat.{u}
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj (gmEquivEtaleSheaf H X ρX) :=
  ⟨⟨fun V ↦ AddCommGrpCat.ofHom (Units.map (pullback.fst V.unop.toEtale.hom g :
      ((equivBaseChangeFunctor g hg).obj V.unop).toEtale.left ⟶ _).appTop.hom.toMonoidHom
    ).toAdditive,
    fun {V W} ψ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun u ↦ congrArg ofMul <| Units.ext <|
      congrArg (fun θ : Γ(V.unop.toEtale.left, ⊤) ⟶ _ ↦ θ.hom u.toMul.val) <|
        ((Scheme.Hom.comp_appTop ((equivBaseChangeFunctor g hg).map ψ.unop).left _).symm.trans <|
          (congrArg Scheme.Hom.appTop (pullback.lift_fst _ _ _)).trans <|
            Scheme.Hom.comp_appTop (pullback.fst W.unop.toEtale.hom g) _).symm⟩⟩

/-- Exposed adjoint pullback morphism `g^* 𝔾_{m, Y} ⟶ 𝔾_{m, X}`. -/
@[expose] def gmPullbackHom {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
    (g : X ⟶ Y) (hg : ∀ h, (ρX h).asIso.hom ≫ g = g ≫ (ρY h).asIso.hom) :
    ((equivBaseChangeFunctor g hg).sheafPullback AddCommGrpCat.{u}
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj (gmEquivEtaleSheaf H Y ρY) ⟶
      gmEquivEtaleSheaf H X ρX :=
  (((equivBaseChangeFunctor g hg).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).homEquiv _ _).symm (gmPushforward g hg)

/-- **Scheme-Pullback Compatibility of `picClass`**. -/
theorem EquivAffineLine.picClass_pullback {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
    (g : X ⟶ Y) (hg : ∀ h, (ρX h).asIso.hom ≫ g = g ≫ (ρY h).asIso.hom)
    (L : EquivAffineLine H Y ρY) : (L.pullback g hg).picClass =
      Sheaf.H.map (gmPullbackHom g hg) 1 (equivCohomPullback g hg _ 1 L.picClass) := by
  let u := EBC g hg; let JY := ET H Y ρY; let JX := ET H X ρX
  let iX := equivAffineToEtale H X ρX; let iY := equivAffineToEtale H Y ρY
  let pb := u.sheafPullback Ab.{u} JY JX; let pf := u.sheafPushforwardContinuous Ab.{u} JY JX
  let adj := u.sheafAdjunctionContinuous Ab.{u} JY JX; let adjC := (affTotAdj ρY).comp adj
  let cIso := u.sheafPullbackConstantSheafIso Ab.{u} JY JX ZAb.{u}; let LX := L.pullback g hg
  let pRing {U : EAf H Y ρY} {W : EAf H X ρX} (ψ : iX.obj W ⟶ u.obj (iY.obj U)) :
      U.left.unop →+* W.left.unop :=
    (Spec.preimage (ψ.left ≫ pullback.fst U.hom g : Spec W.left.unop ⟶ Spec U.left.unop)).hom
  have hpSpec {U : EAf H Y ρY} {W : EAf H X ρX} (ψ : iX.obj W ⟶ u.obj (iY.obj U)) :
      sp[pRing ψ] = ψ.left ≫ pullback.fst U.hom g := by
    dsimp only [pRing]; rw [CommRingCat.ofHom_hom]; exact Spec.map_preimage _
  have hpW {U : EAf H Y ρY} {W : EAf H X ρX} (ψ : iX.obj W ⟶ u.obj (iY.obj U)) :
      (W.hom ≫ g) ≫ (ρY ψ.groupElem).asIso.hom = sp[pRing ψ] ≫ U.hom :=
    (assoc W.hom g _).trans <| (cA (W.hom ≫ ·) (hg ψ.groupElem).symm).trans <|
      (assoc W.hom _ g).symm.trans <| (cA (· ≫ g) ψ.w).trans <|
        (assoc ψ.left (pullback.snd U.hom g) g).trans <|
          (cA (ψ.left ≫ ·) pullback.condition.symm).trans <|
            (assoc ψ.left (pullback.fst U.hom g) U.hom).symm.trans (cA (· ≫ U.hom) (hpSpec ψ).symm)
  let β (U : EAf H Y ρY) : iX.op ⋙ yoneda.obj (u.obj (iY.obj U)) ⟶
      iX.op ⋙ (sheafOver LX.extSheaf ((affExtP L).obj (op U))).obj :=
    { app := fun W ↦ TypeCat.ofHom fun ψ ↦
        tEMap (L.rank_eq (W.unop.hom ≫ g)) (pRing ψ) (L.map (pRing ψ) ψ.groupElem (hpW ψ))
          (L.span_range _ _ _) ≫ ((affTotAdj ρX).unit.app (affExtP LX)).app W
      naturality := fun {W₁ W₂} θ ↦ by
        ext ψ
        let mψ := tEMap (L.rank_eq (W₁.unop.hom ≫ g)) (pRing ψ)
          (L.map (pRing ψ) ψ.groupElem (hpW ψ)) (L.span_range _ _ _)
        have hR : (mψ ≫ ((affTotAdj ρX).unit.app (affExtP LX)).app W₁) ≫
            LX.extSheaf.obj.map (iX.map θ.unop).op =
            (mψ ≫ (affExtP LX).map θ) ≫ ((affTotAdj ρX).unit.app (affExtP LX)).app W₂ :=
          (assoc _ _ _).trans <|
            (cA (mψ ≫ ·) (((affTotAdj ρX).unit.app (affExtP LX)).naturality θ).symm).trans
              (assoc _ _ _).symm
        refine Eq.trans ?_ hR.symm; apply cA (· ≫ ((affTotAdj ρX).unit.app (affExtP LX)).app W₂)
        have hf : pRing (iX.map θ.unop ≫ ψ) = (affRingHom θ.unop).comp (pRing ψ) :=
          cA CommRingCat.Hom.hom <| Spec.map_injective <| (hpSpec _).trans <| (assoc _ _ _).trans <|
            (cA (· ≫ _) (affRingHom_spec θ.unop).symm).trans <|
              (cA (_ ≫ ·) (hpSpec ψ).symm).trans (Spec.map_comp _ _).symm
        exact tEMap_line_comp L hf _ (hpW ψ) (hpW (iX.map θ.unop ≫ ψ)) }
  have hβR (U : EAf H Y ρY) (W : EAf H X ρX) (ψ : iX.obj W ⟶ u.obj (iY.obj U)) :
      Functor.IsCoverDense.Types.appHom (G := iX) (β U) (u.obj (iY.obj U)) (𝟙 _) ≫
        LX.extSheaf.obj.map ψ.op = (β U).app (op W) ψ :=
    (Functor.IsCoverDense.Types.appHom_restrict (G := iX) (β U) ψ.op (𝟙 _)).trans
      (cA ((β U).app (op W)) (comp_id ψ))
  let α : affExtP L ⟶ ((Eeq ρY).inverse.obj (pf.obj LX.extSheaf)).obj :=
    { app := fun U ↦ Functor.IsCoverDense.Types.appHom (G := iX) (K := JX) (β U.unop)
        (u.obj (iY.obj U.unop)) (𝟙 _)
      naturality := fun {U₁ U₂} φ ↦ by
        apply Functor.IsCoverDense.ext iX (sheafOver LX.extSheaf ((affExtP L).obj U₁))
          (u.obj (iY.obj U₂.unop)); intro W ψ
        have hL : ((affExtP L).map φ ≫ Functor.IsCoverDense.Types.appHom (G := iX) (β U₂.unop)
            (u.obj (iY.obj U₂.unop)) (𝟙 _)) ≫ LX.extSheaf.obj.map ψ.op =
            ((affExtP L).map φ ≫ tEMap (L.rank_eq (W.hom ≫ g)) (pRing ψ)
              (L.map (pRing ψ) ψ.groupElem (hpW ψ)) (L.span_range _ _ _)) ≫
              ((affTotAdj ρX).unit.app (affExtP LX)).app (op W) :=
          (assoc _ _ _).trans <| (cA ((affExtP L).map φ ≫ ·) (hβR U₂.unop W ψ)).trans
            (assoc _ _ _).symm
        have hR : (Functor.IsCoverDense.Types.appHom (G := iX) (β U₁.unop) (u.obj (iY.obj U₁.unop))
            (𝟙 _) ≫ LX.extSheaf.obj.map (u.map (iY.map φ.unop)).op) ≫ LX.extSheaf.obj.map ψ.op =
            (β U₁.unop).app (op W) (ψ ≫ u.map (iY.map φ.unop)) :=
          (assoc _ _ _).trans <| (cA (_ ≫ ·) (LX.extSheaf.obj.map_comp _ _).symm).trans
            (hβR U₁.unop W (ψ ≫ u.map (iY.map φ.unop)))
        refine hL.trans (Eq.trans ?_ hR.symm)
        apply cA (· ≫ ((affTotAdj ρX).unit.app (affExtP LX)).app (op W))
        have hf : pRing (ψ ≫ u.map (iY.map φ.unop)) = (pRing ψ).comp (affRingHom φ.unop) :=
          cA CommRingCat.Hom.hom <| Spec.map_injective <| (hpSpec _).trans <| (assoc _ _ _).trans <|
            (cA (ψ.left ≫ ·) (pullback.lift_fst _ _ _)).trans <| (assoc _ _ _).symm.trans <|
              (cA (· ≫ _) (hpSpec ψ).symm).trans <| (cA (_ ≫ ·) (affRingHom_spec φ.unop).symm).trans
                (Spec.map_comp _ _).symm
        exact (tEMap_line_comp L hf (hpW ψ) (affRingHom_w φ.unop)
          (hpW (ψ ≫ u.map (iY.map φ.unop)))).symm }
  let τ : pb.obj L.extSheaf ⟶ LX.extSheaf := (adjC.homEquiv (affExtP L) LX.extSheaf).symm α
  have h12 : gmPullbackHom g hg ≫ LX.extIncl = pb.map L.extIncl ≫ τ := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
    dsimp only [gmPullbackHom]; rw [Equiv.apply_symm_apply]
    apply (Eeq ρY).inverse.map_injective; rw [Functor.map_comp, Functor.map_comp]
    have hpreY : (Eeq ρY).inverse.map L.extIncl =
        ObjectProperty.homMk (affExtIncl L ≫ (affTotAdj ρY).unit.app (affExtP L)) :=
      Functor.map_preimage (Eeq ρY).inverse _
    rw [hpreY]; refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ?_))
    apply Functor.IsCoverDense.ext iX (sheafOver LX.extSheaf ((affGmP ρY).obj U))
      (u.obj (iY.obj U.unop)); intro W ψ
    have hgm : ((Eeq ρY).inverse.map (gmPushforward g hg)).hom.app U ≫
        (gS H X ρX).obj.map ψ.op ≫ affGmToRing W =
        affGmToRing U.unop ≫ ofH[(Units.map (pRing ψ).toMonoidHom).toAdditive] :=
      aE fun v ↦ cA ofMul <| uE <|
        cA (fun θ : Γ(Spec U.unop.left.unop, ⊤) ⟶ W.left.unop ↦ θ.hom v.toMul.val) <|
          (assoc _ _ _).symm.trans <| (cA (· ≫ _) (Scheme.Hom.comp_appTop _ _).symm).trans <|
            (cA (·.appTop ≫ _) (hpSpec ψ).symm).trans (Scheme.ΓSpecIso_naturality _)
    have hpreX : (Eeq ρX).inverse.map LX.extIncl =
        ObjectProperty.homMk (affExtIncl LX ≫ (affTotAdj ρX).unit.app (affExtP LX)) :=
      Functor.map_preimage (Eeq ρX).inverse _
    have hL : (((Eeq ρY).inverse.map (gmPushforward g hg)).hom.app U ≫
        LX.extIncl.hom.app (op (u.obj (iY.obj U.unop)))) ≫ LX.extSheaf.obj.map ψ.op =
        (affExtIncl L).app U ≫ (β U.unop).app (op W) ψ :=
      (assoc _ _ _).trans <| (cA (_ ≫ ·) (LX.extIncl.hom.naturality ψ.op).symm).trans <|
      (cA (_ ≫ (gS H X ρX).obj.map ψ.op ≫ ·) (cA (fun θ ↦ θ.hom.app (op W)) hpreX)).trans <|
      (cA (_ ≫ ·) (assoc _ _ _).symm).trans <| (assoc _ _ _).symm.trans <|
      (cA (· ≫ ((affTotAdj ρX).unit.app (affExtP LX)).app (op W)) <|
        (assoc _ _ _).trans <| (cA (_ ≫ ·) (assoc _ _ _).symm).trans <| (assoc _ _ _).symm.trans <|
        (cA (· ≫ tEIncl _ _) hgm).trans <| (assoc _ _ _).trans <|
        (cA (affGmToRing U.unop ≫ ·) (tEIncl_nat _ _ _ _).symm).trans (assoc _ _ _).symm).trans
      (assoc _ _ _)
    have hτ : (affTotAdj ρY).unit.app (affExtP L) ≫
        ((Eeq ρY).inverse.map (adj.homEquiv L.extSheaf LX.extSheaf τ)).hom = α :=
      (affTotAdj_unit_map (adj.homEquiv L.extSheaf LX.extSheaf τ)).trans
        ((adjC.homEquiv (affExtP L) LX.extSheaf).apply_symm_apply α)
    exact hL.trans <| ((cA (· ≫ _) ((assoc ((affExtIncl L).app U) _ _).trans
        (cA ((affExtIncl L).app U ≫ ·) (cA (fun θ ↦ θ.app U) hτ)))).trans <|
      (assoc ((affExtIncl L).app U) _ _).trans
        (cA ((affExtIncl L).app U ≫ ·) (hβR U.unop W ψ))).symm
  have h23 : τ ≫ LX.extProj = pb.map L.extProj ≫ cIso.hom := by
    apply (adjC.homEquiv (affExtP L) (ZSh ρX)).injective
    let target : affExtP L ⟶ ((Eeq ρY).inverse.obj (pf.obj (ZSh ρX))).obj :=
      affExtProj L ≫ Functor.whiskerLeft (iY ⋙ u).op (toSheafify JX cZ)
    have hL : adjC.homEquiv (affExtP L) (ZSh ρX) (τ ≫ LX.extProj) = target := by
      rw [adjC.homEquiv_naturality_right, Equiv.apply_symm_apply]
      refine NatTrans.ext (funext fun U ↦ ?_)
      apply Functor.IsCoverDense.ext iX (sheafOver (ZSh ρX) ((affExtP L).obj U))
        (u.obj (iY.obj U.unop)); intro W ψ
      have huX := cA (fun θ ↦ θ.app (op W))
        ((affTotAdj_unit_map LX.extProj).trans (Equiv.apply_symm_apply _ _))
      refine ((assoc _ _ _).trans <| (cA (_ ≫ ·) (LX.extProj.hom.naturality ψ.op).symm).trans <|
        (assoc _ _ _).symm.trans <|
        (cA (· ≫ LX.extProj.hom.app (op (iX.obj W))) (hβR U.unop W ψ)).trans <|
        (assoc _ _ _).trans <| (cA (_ ≫ ·) huX).trans ?_)
      change tEMap _ _ _ _ ≫ tEProj _ _ ≫ (toSheafify JX cZ).app (op (iX.obj W)) =
        tEProj _ _ ≫ (toSheafify JX cZ).app (op (u.obj (iY.obj U.unop))) ≫ (ZSh ρX).obj.map ψ.op
      exact (assoc _ _ _).symm.trans <| (cA (· ≫ _) (aE fun _ ↦ rfl)).trans <|
        (cA (tEProj _ _ ≫ ·) ((id_comp _).symm.trans ((toSheafify JX cZ).naturality ψ.op)))
    exact hL.trans <| ((cA ((affTotAdj ρY).homEquiv (affExtP L) (pf.obj (ZSh ρX)))
        (adj.homEquiv_naturality_left L.extProj cIso.hom)).trans <|
      ((affTotAdj ρY).homEquiv_naturality_right (X := affExtP L) (Y := ZSh ρY)
        (Y' := pf.obj (ZSh ρX)) L.extProj (adj.homEquiv (ZSh ρY) (ZSh ρX) cIso.hom)).trans <|
      (cA (· ≫ _) (Equiv.apply_symm_apply _ _)).trans <|
      (assoc (affExtProj L) (toAffConst ρY) _).trans <|
      cA (affExtProj L ≫ ·) ((Functor.whiskerLeft_comp iY.op _ _).symm.trans <|
        cA (Functor.whiskerLeft iY.op) <|
          (cA (toSheafify JY cZ ≫ ·) (cA (fun f ↦ (adj.homEquiv _ _ f).hom)
            (u.sheafPullbackConstantSheafIso_hom Ab.{u} JY JX ZAb.{u}))).trans <|
          (comp_id _).symm.trans
            (u.homEquiv_sheafPullbackConstantSheafHom_comp Ab.{u} JY JX ZAb.{u} (𝟙 _)))).symm
  exact ((Sheaf.H.map_pullback_δ pb cIso.inv L.shortExact_extShortComplex
    LX.shortExact_extShortComplex ⟨gmPullbackHom g hg, τ, cIso.hom, h12, h23⟩ 0 1 rfl
    (equivConstOne H Y ρY)).trans <| cA (Sheaf.H.δ LX.shortExact_extShortComplex 0 1 rfl) <|
    Abelian.Ext.addEquiv₀.injective <| by
      change Abelian.Ext.addEquiv₀ (Sheaf.H.map cIso.hom 0 (Sheaf.H.pullback pb cIso.inv _ 0
        (equivConstOne H Y ρY))) = Abelian.Ext.addEquiv₀ (equivConstOne H X ρX)
      rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_pullback, addEquiv₀_equivConstOne,
        addEquiv₀_equivConstOne, pb.map_id, comp_id, cIso.inv_hom_id]).symm

end EquivAffineLineAPI

/-! ### 3. Concrete Ground Realizations (`r = 3, 5`) and Sharpness Probes -/

section GroundAndSharpness

/-- Concrete `r = 3` ground realization over `ZMod 7`: the trivial equivariant line bundle on
`Spec (ZMod 7)` has short exact `𝔾_m`-extension and satisfies tensor additivity. -/
theorem ground_equivLineBundle_r3 :
    let L := EquivAffineLine.trivial (H := PUnit) (Spec (.of (ZMod 7))) 1
    L.extShortComplex.ShortExact ∧ (L.tensor L).picClass = L.picClass + L.picClass :=
  ⟨(EquivAffineLine.trivial (H := PUnit) (Spec (.of (ZMod 7))) 1).shortExact_extShortComplex,
    (EquivAffineLine.trivial (H := PUnit) (Spec (.of (ZMod 7))) 1).picClass_tensor _⟩

/-- Concrete `r = 5` ground realization over `ZMod 11`: the trivial equivariant line bundle on
`Spec (ZMod 11)` has short exact `𝔾_m`-extension and satisfies tensor additivity. -/
theorem ground_equivLineBundle_r5 :
    let L := EquivAffineLine.trivial (H := PUnit) (Spec (.of (ZMod 11))) 1
    L.extShortComplex.ShortExact ∧ (L.tensor L).picClass = L.picClass + L.picClass :=
  ⟨(EquivAffineLine.trivial (H := PUnit) (Spec (.of (ZMod 11))) 1).shortExact_extShortComplex,
    (EquivAffineLine.trivial (H := PUnit) (Spec (.of (ZMod 11))) 1).picClass_tensor _⟩

/-- Sharpness probe: distinct trivializations of a rank-`1` `ZMod 7`-module have nontrivial
transition ratio `trivRatio ≠ 1`. -/
theorem sharpness_trivRatio_ne_one :
    trivRatio (LinearEquiv.refl (ZMod 7) (ZMod 7))
      (LinearEquiv.smulOfUnit (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) :
        ZMod 7 ≃ₗ[ZMod 7] ZMod 7) ≠ 1 := fun h ↦ by
  have h1 : ((trivRatio (LinearEquiv.refl (ZMod 7) (ZMod 7))
      (LinearEquiv.smulOfUnit (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) :
        ZMod 7 ≃ₗ[ZMod 7] ZMod 7)).1 : ZMod 7) = 1 := cA Units.val h
  change (4 : ZMod 7) = 1 at h1; exact absurd h1 (by decide)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivLineBundle
