/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivProjAction
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivTateRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
/-! # Equivariant Étale Leray–Hirsch Theorem and Grothendieck Equivariant Chern Classes -/
public noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Abelian
  Opposite AlgebraicGeometry Scheme TauCeti Polynomial PaperLib.NumberTheory.Iwasawa.SouleChernTower
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open EquivEtaleSite EquivEtaleTopos EtaleYonedaCup ProjBundleCohom EquivProjAction EquivTateRing
open scoped TensorProduct ZeroObject BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
universe u
private abbrev ESite := @EquivEtaleSite
private abbrev ETop := @equivEtaleTopology
private abbrev EBC := @equivBaseChangeFunctor
private abbrev Ab := AddCommGrpCat.{u}
private abbrev ZU := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev MMod (n : ℕ) := ModuleCat.{u} (ZModULift.{u} n)
section Abbrevs
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
private abbrev MSh (n : ℕ) := EquivModSheaf H X ρ (ZModULift.{u} n)
private abbrev AbSh := Sheaf (ETop H X ρ) Ab.{u}
private abbrev ZAb := (constantSheaf (ETop H X ρ) Ab.{u}).obj ZU.{u}
private abbrev Cst := (Functor.const (ESite H X ρ)ᵒᵖ).obj ZU.{u}
end Abbrevs
private abbrev RSh := @muModEquivSheaf
private abbrev TSh := @tateTwistEquivSheaf
private abbrev EGP := @equivGeomPoint
private abbrev ShAdj := @sheafificationAdjunction
private abbrev S2P := @sheafToPresheaf
private abbrev ETO := @equivEvenTateOf
private abbrev ab_ext {A B : Ab.{u}} {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext h)
private abbrev sh_ext {C A : Type*} [Category* C] [Category* A] {J : GrothendieckTopology C}
    {F G : Sheaf J A} {f g : F ⟶ G} (h : ∀ V, f.hom.app V = g.hom.app V) : f = g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext h
private abbrev cA := @congrArg
private lemma pf_μ_eq {C : Type*} [Category* C] [MonoidalCategory C] {A B Y Z : C} {f : A ⊗ B ⟶ Y}
    {g : Y ⟶ Z} {k : A ⊗ B ⟶ Z} (h : f ≫ g = k) : f ≫ (g ≫ 𝟙 Z) = (𝟙 A ⊗ₘ 𝟙 B) ≫ k := by
  rw [comp_id, h, id_tensorHom_id, id_comp]
private lemma sq2 {C : Type*} [Category* C] {A B D E F G H I : C} {a : A ⟶ B} {e : B ⟶ D}
    {p : D ⟶ I} {q : B ⟶ E} {r : E ⟶ I} {s : A ⟶ F} {t : F ⟶ E} {u : F ⟶ G} {v : G ⟶ I}
    {b : A ⟶ H} {c : H ⟶ D} {w : H ⟶ G} (h1 : e ≫ p = q ≫ r) (h2 : b ≫ w = s ≫ u) (h3 : a ≫ q =
    s ≫ t) (h4 : t ≫ r = u ≫ v) (h5 : c ≫ p = w ≫ v) : (a ≫ e) ≫ p = (b ≫ c) ≫ p := by
  rw [assoc, h1, ← assoc, h3, assoc, h4, ← assoc, ← h2, assoc, ← h5, ← assoc]
private lemma sq1 {C : Type*} [Category* C] {A B D E J K : C} {a : A ⟶ B} {e : B ⟶ D} {p : D ⟶ K}
    {q : B ⟶ K} {s : A ⟶ J} {k : J ⟶ K} {b : A ⟶ E} {c : E ⟶ D} {r : E ⟶ J} (h1 : e ≫ p = q)
    (h2 : b ≫ r = s) (h3 : a ≫ q = s ≫ k) (h4 : c ≫ p = r ≫ k) : (a ≫ e) ≫ p = (b ≫ c) ≫ p := by
  rw [assoc, h1, h3, ← h2, assoc, ← h4, ← assoc]
/-! ### 1. Ring Homomorphisms on `EquivEvenTateRing` and `Sheaf.H` Bridge -/
section GeneralMap
variable {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X Y : Scheme.{u}} {ρX : H₁ →* Aut X}
  {ρY : H₂ →* Aut Y} {n : ℕ} (Φ : EquivModSheaf H₂ Y ρY (ZModULift.{u} n) ⥤
    EquivModSheaf H₁ X ρX (ZModULift.{u} n)) [Φ.Additive] [Φ.OplaxMonoidal] [IsIso (η Φ)]
  [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  (τ : Φ.obj (muModEquivSheaf H₂ Y ρY n) ⟶ muModEquivSheaf H₁ X ρX n)
/-- Iterated transition morphism `Φ(μ_n^{⊗ k}) ⟶ μ_n^{⊗ k}` induced by `τ : Φ(μ_n) ⟶ μ_n`. -/
@[expose] def tateTwistTransition : ∀ k : ℕ,
    Φ.obj (tateTwistEquivSheaf H₂ Y ρY n k) ⟶ tateTwistEquivSheaf H₁ X ρX n k
  | 0 => η Φ | k + 1 => δ Φ _ _ ≫ (tateTwistTransition k ⊗ₘ τ)
private abbrev ttt := @tateTwistTransition
omit [Φ.Additive] [IsIso (η Φ)] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] in
private lemma ttt_mul (a : ℕ) : ∀ b : ℕ, Φ.map (tateTwistEquivMulIso H₂ Y ρY n a b).hom ≫
    ttt Φ τ (a + b) = δ Φ (TSh H₂ Y ρY n a) (TSh H₂ Y ρY n b) ≫ (ttt Φ τ a ⊗ₘ ttt Φ τ b) ≫
      (tateTwistEquivMulIso H₁ X ρX n a b).hom
  | 0 => by change Φ.map (ρ_ _).hom ≫ ttt Φ τ a = δ Φ _ (𝟙_ _) ≫ (ttt Φ τ a ⊗ₘ η Φ) ≫ (ρ_ _).hom
            rw [δ_comp_tensorHom_η_assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  | b + 1 => by
    let Ta := TSh H₂ Y ρY n a; let Tb := TSh H₂ Y ρY n b; let MY := RSh H₂ Y ρY n
    let MX := RSh H₁ X ρX n; let mY := (tateTwistEquivMulIso H₂ Y ρY n a b).hom
    let mX := (tateTwistEquivMulIso H₁ X ρX n a b).hom
    have hsplit : (δ Φ Ta Tb ≫ (ttt Φ τ a ⊗ₘ ttt Φ τ b) ≫ mX) ⊗ₘ τ = (δ Φ Ta Tb ▷ Φ.obj MY) ≫
        ((ttt Φ τ a ⊗ₘ ttt Φ τ b) ⊗ₘ τ) ≫ (mX ▷ MX) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        id_comp, comp_id]
    change Φ.map ((α_ Ta Tb MY).inv ≫ (mY ▷ MY)) ≫ δ Φ _ MY ≫ (ttt Φ τ (a + b) ⊗ₘ τ) =
      δ Φ Ta (Tb ⊗ MY) ≫ (ttt Φ τ a ⊗ₘ (δ Φ Tb MY ≫ (ttt Φ τ b ⊗ₘ τ))) ≫ (α_ _ _ MX).inv ≫ (mX ▷ MX)
    rw [Φ.map_comp, assoc, ← δ_natural_left_assoc Φ _ MY, ← tensorHom_id, tensorHom_comp_tensorHom,
      id_comp, ttt_mul a b, hsplit, ← assoc (δ Φ _ MY), ← assoc (Φ.map (α_ Ta Tb MY).inv),
      ← Functor.OplaxMonoidal.associativity_inv Φ Ta Tb MY, assoc, assoc,
      ← associator_inv_naturality_assoc, ← id_tensorHom (Φ.obj Ta) (δ Φ Tb MY),
      tensorHom_comp_tensorHom_assoc, id_comp]
/-- General equivariant Tate cohomology map induced by an exact oplax-monoidal functor. -/
@[expose] def equivTateMap (p k : ℕ) :
    EquivTateCohom H₂ Y ρY n p k →+ EquivTateCohom H₁ X ρX n p k where
  toFun α := ((Ext.mk₀ (inv (η Φ))).comp (α.mapExactFunctor Φ) (zero_add p)).comp (Ext.mk₀
    (tateTwistTransition Φ τ k)) (add_zero p)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp]
  map_add' _ _ := by rw [Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp]
private lemma equivTateMap_cup (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) {p q r a b
    c : ℕ} (hdeg : p + q = r) (htw : a + b = c) (α : EquivTateCohom H₂ Y ρY n p a) (β :
    EquivTateCohom H₂ Y ρY n q b) : equivTateMap Φ τ r c (equivTateCup H₂ Y ρY n hnY hdeg htw α β) =
    equivTateCup H₁ X ρX n hnX hdeg htw (equivTateMap Φ τ p a α) (equivTateMap Φ τ q b β) := by
  subst htw; let fT := @isEquivStalkwiseFlat_tateTwistEquivSheaf
  let eF := @exact_tensorLeft_of_isEquivStalkwiseFlat; let eη := Ext.mk₀ (inv (η Φ))
  have ⟨_, _⟩ := eF _ (fT H₂ Y ρY n hnY a); have ⟨_, _⟩ := eF _ (fT H₁ X ρX n hnX a)
  have ⟨_, _⟩ := eF _ (isEquivStalkwiseFlat_map_tateTwist Φ hnY hnX a)
  have htr : Φ.map (tateTwistEquivMulIsoOfEq H₂ Y ρY n rfl).hom ≫ ttt Φ τ (a + b) = δ Φ _ _ ≫
      (ttt Φ τ a ⊗ₘ ttt Φ τ b) ≫ (tateTwistEquivMulIsoOfEq H₁ X ρX n rfl).hom := by
    simpa only [tateTwistEquivMulIsoOfEq, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, comp_id] using
      ttt_mul Φ τ a b
  change (eη.comp ((equivTateCup H₂ Y ρY n hnY hdeg rfl α β).mapExactFunctor Φ) (zero_add r)).comp
    (Ext.mk₀ (ttt Φ τ (a + b))) (add_zero r) = _
  rw [equivTateCup_apply, equivTateCup_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, htr,
    ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (δ Φ ..)),
    ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (ttt Φ τ a ⊗ₘ _)), ← Ext.comp_assoc eη _
      (Ext.mk₀ (tateTwistEquivMulIsoOfEq _ _ _ _ rfl).hom) (zero_add r) (add_zero r) (zero_add r),
    ← Ext.comp_assoc eη _ (Ext.mk₀ (ttt Φ τ a ⊗ₘ _)) (zero_add r) (add_zero r) (zero_add r),
    yonedaExtCup_mapExactOplax Φ _ _ hdeg α β, yonedaExtCup_naturality _ (ttt Φ τ a) _ hdeg]; rfl
/-- Ring homomorphism on `EquivEvenTateRing` induced by an exact oplax-monoidal functor. -/
@[expose] def equivEvenTateMap (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    EquivEvenTateRing H₂ Y ρY n hnY →+* EquivEvenTateRing H₁ X ρX n hnX :=
  DirectSum.toSemiring
    (fun k ↦ (equivEvenTateOf H₁ X ρX n hnX k).comp (equivTateMap Φ τ (2 * k) k))
    (by
      refine congrArg (equivEvenTateOf H₁ X ρX n hnX 0) ?_
      change ((Ext.mk₀ (inv (η Φ))).comp ((Ext.mk₀ (𝟙 _)).mapExactFunctor Φ) (zero_add 0)).comp
        (Ext.mk₀ (η Φ)) (add_zero 0) = Ext.mk₀ (𝟙 _)
      rw [Ext.mapExactFunctor_mk₀, Φ.map_id, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, comp_id,
        IsIso.inv_hom_id])
    (fun {i j} x y ↦ by
      exact (congrArg (equivEvenTateOf H₁ X ρX n hnX (i + j))
        (equivTateMap_cup Φ τ hnY hnX (by omega) rfl x y)).trans
        (equivEvenTateOf_mul H₁ X ρX n hnX (equivTateMap Φ τ (2 * i) i x) _).symm)
@[simp] lemma equivEvenTateMap_of (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) (k : ℕ)
    (x : EquivEvenTateComp H₂ Y ρY n hnY k) : equivEvenTateMap Φ τ hnY hnX (equivEvenTateOf H₂ Y ρY
    n hnY k x) = equivEvenTateOf H₁ X ρX n hnX k (equivTateMap Φ τ (2 * k) k x) :=
  DirectSum.toSemiring_of _ _ _ k x
end GeneralMap
private abbrev ETM := @equivEvenTateMap
section FunctorialAux
variable {H₁ H₂ H₃ : Type u} [Group H₁] [Group H₂] [Group H₃] {X₁ X₂ X₃ : Scheme.{u}}
  {ρ₁ : H₁ →* Aut X₁} {ρ₂ : H₂ →* Aut X₂} {ρ₃ : H₃ →* Aut X₃} {n : ℕ}
private lemma ttt_nat (Φ₁ Φ₂ : MSh H₂ X₂ ρ₂ n ⥤ MSh H₁ X₁ ρ₁ n) [Φ₁.OplaxMonoidal]
    [Φ₂.OplaxMonoidal] (τ₁ : Φ₁.obj (RSh H₂ X₂ ρ₂ n) ⟶ _) (τ₂ : Φ₂.obj (RSh H₂ X₂ ρ₂ n) ⟶ RSh H₁ X₁
    ρ₁ n) (α : Φ₁ ⟶ Φ₂) (hη : α.app (𝟙_ _) ≫ η Φ₂ = η Φ₁) (hδ : ∀ A B, α.app (A ⊗ B) ≫ δ Φ₂ A B =
    δ Φ₁ A B ≫ (α.app A ⊗ₘ α.app B)) (hτ : α.app (RSh H₂ X₂ ρ₂ n) ≫ τ₂ = τ₁) : ∀ k, α.app (TSh H₂
    X₂ ρ₂ n k) ≫ ttt Φ₂ τ₂ k = ttt Φ₁ τ₁ k
  | 0 => hη
  | k + 1 => by change α.app (_ ⊗ _) ≫ δ Φ₂ _ _ ≫ (_ ⊗ₘ τ₂) = δ Φ₁ _ _ ≫ (_ ⊗ₘ τ₁)
                rw [← assoc, hδ, assoc, tensorHom_comp_tensorHom, ttt_nat Φ₁ Φ₂ τ₁ τ₂ α hη hδ hτ k,
                  hτ]
private lemma etm_nat (hn₂ hn₁) (Φ₁ Φ₂ : MSh H₂ X₂ ρ₂ n ⥤ MSh H₁ X₁ ρ₁ n) [Φ₁.Additive]
    [Φ₁.OplaxMonoidal] [IsIso (η Φ₁)] [PreservesFiniteLimits Φ₁] [PreservesFiniteColimits Φ₁]
    [Φ₂.Additive] [Φ₂.OplaxMonoidal] [IsIso (η Φ₂)] [PreservesFiniteLimits Φ₂]
    [PreservesFiniteColimits Φ₂] (τ₁ : Φ₁.obj (RSh H₂ X₂ ρ₂ n) ⟶ _) (τ₂ : Φ₂.obj (RSh H₂ X₂ ρ₂ n) ⟶
    RSh H₁ X₁ ρ₁ n) (α : Φ₁ ⟶ Φ₂) (hη : α.app (𝟙_ _) ≫ η Φ₂ = η Φ₁) (hδ : ∀ A B, α.app (A ⊗ B) ≫
    δ Φ₂ A B = δ Φ₁ A B ≫ (α.app A ⊗ₘ α.app B)) (hτ : α.app (RSh H₂ X₂ ρ₂ n) ≫ τ₂ = τ₁) :
    ETM Φ₁ τ₁ hn₂ hn₁ = ETM Φ₂ τ₂ hn₂ hn₁ := by
  refine RingHom.toAddMonoidHom_injective <| DirectSum.addHom_ext fun k x ↦ ?_
  dsimp [RingHom.toAddMonoidHom]; rw [equivEvenTateMap_of, equivEvenTateMap_of]; congr 1
  have hη' : inv (η Φ₁) ≫ α.app (𝟙_ _) = inv (η Φ₂) := by
    rw [IsIso.inv_comp_eq, ← hη, assoc, IsIso.hom_inv_id, comp_id]
  let e1 := Ext.mk₀ (inv (η Φ₁)); let ea := Ext.mk₀ (α.app (TSh H₂ X₂ ρ₂ n k))
  change (e1.comp (x.mapExactFunctor Φ₁) (zero_add (2 * k))).comp (Ext.mk₀ (ttt Φ₁ τ₁ k))
    (add_zero _) = _
  rw [← ttt_nat Φ₁ Φ₂ τ₁ τ₂ α hη hδ hτ k, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero _
    ea, Ext.comp_assoc e1 _ ea (zero_add _) (add_zero _) (zero_add _),
    Ext.mapExactFunctor_comp_mk₀_natTransApp x α, ← Ext.comp_assoc e1 (Ext.mk₀ (α.app (𝟙_ _))) _
      (zero_add 0) (zero_add _) (zero_add _), Ext.mk₀_comp_mk₀, hη']; rfl
private lemma ttt_comp (Φ : MSh H₃ X₃ ρ₃ n ⥤ MSh H₂ X₂ ρ₂ n) (Ψ : MSh H₂ X₂ ρ₂ n ⥤ MSh H₁ X₁ ρ₁ n)
    [Φ.OplaxMonoidal] [Ψ.OplaxMonoidal] (τΦ : Φ.obj (RSh H₃ X₃ ρ₃ n) ⟶ RSh H₂ X₂ ρ₂ n) (τΨ : Ψ.obj
    (RSh H₂ X₂ ρ₂ n) ⟶ RSh H₁ X₁ ρ₁ n) : ∀ k, Ψ.map (ttt Φ τΦ k) ≫ ttt Ψ τΨ k =
    ttt (Φ ⋙ Ψ) (Ψ.map τΦ ≫ τΨ) k
  | 0 => rfl
  | k + 1 => by change Ψ.map (δ Φ _ _ ≫ (_ ⊗ₘ τΦ)) ≫ δ Ψ _ _ ≫ (_ ⊗ₘ τΨ) = (Ψ.map (δ Φ _ _) ≫ _) ≫ _
                rw [Ψ.map_comp, assoc, ← assoc (Ψ.map (_ ⊗ₘ _)), ← δ_natural Ψ, assoc,
                  tensorHom_comp_tensorHom, ttt_comp Φ Ψ τΦ τΨ k]; exact (assoc _ _ _).symm
private lemma etm_comp (hn₃ hn₂ hn₁) (Φ : MSh H₃ X₃ ρ₃ n ⥤ MSh H₂ X₂ ρ₂ n) (Ψ : MSh H₂ X₂ ρ₂ n ⥤
    MSh H₁ X₁ ρ₁ n) [Φ.Additive] [Φ.OplaxMonoidal] [IsIso (η Φ)] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] [Ψ.Additive] [Ψ.OplaxMonoidal] [IsIso (η Ψ)] [PreservesFiniteLimits
    Ψ] [PreservesFiniteColimits Ψ] (τΦ : Φ.obj (RSh H₃ X₃ ρ₃ n) ⟶ RSh H₂ X₂ ρ₂ n) (τΨ : Ψ.obj (RSh
    H₂ X₂ ρ₂ n) ⟶ RSh H₁ X₁ ρ₁ n) : (ETM Ψ τΨ hn₂ hn₁).comp (ETM Φ τΦ hn₃ hn₂) =
    ETM (Φ ⋙ Ψ) (Ψ.map τΦ ≫ τΨ) hn₃ hn₁ := by
  refine RingHom.toAddMonoidHom_injective <| DirectSum.addHom_ext fun k x ↦ ?_
  let y : EquivTateCohom H₃ X₃ ρ₃ n (2 * k) k := x
  refine (cA (ETM Ψ τΨ hn₂ hn₁) (equivEvenTateMap_of Φ τΦ hn₃ hn₂ k y)).trans <|
    (equivEvenTateMap_of Ψ τΨ hn₂ hn₁ k _).trans <|
      (cA (ETO _ _ _ _ _ k) ?_).trans (equivEvenTateMap_of (Φ ⋙ Ψ) _ hn₃ hn₁ k y).symm
  let eΨ := Ext.mk₀ (inv (η Ψ)); let tΦ := ttt Φ τΦ k; let tΨ := ttt Ψ τΨ k
  change (eΨ.comp ((((Ext.mk₀ (inv (η Φ))).comp (y.mapExactFunctor Φ) (zero_add _)).comp
    (Ext.mk₀ tΦ) (add_zero _)).mapExactFunctor Ψ) (zero_add _)).comp (Ext.mk₀ tΨ) (add_zero _) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc eΨ _ (Ext.mk₀ (Ψ.map tΦ)) (zero_add _) (add_zero _)
      (zero_add _), ← Ext.comp_assoc eΨ (Ext.mk₀ (Ψ.map (inv (η Φ)))) _ (zero_add 0) (zero_add _)
      (zero_add _), Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (Ψ.map tΦ)),
    Ext.mk₀_comp_mk₀, ttt_comp Φ Ψ τΦ τΨ k, ← Ext.comp_mapExactFunctor y Φ Ψ, show inv (η Ψ) ≫ Ψ.map
      (inv (η Φ)) = inv (η (Φ ⋙ Ψ)) from (cancel_mono (η (Φ ⋙ Ψ))).mp <| by
        rw [IsIso.inv_hom_id, assoc, show η (Φ ⋙ Ψ) = Ψ.map (η Φ) ≫ η Ψ from rfl,
          ← Ψ.map_comp_assoc, IsIso.inv_hom_id, Ψ.map_id, id_comp, IsIso.inv_hom_id]]; rfl
private lemma etm_id_comp (hn₂ hn₁) (Φ : MSh H₂ X₂ ρ₂ n ⥤ MSh H₁ X₁ ρ₁ n) [Φ.Additive]
    [Φ.OplaxMonoidal] [IsIso (η Φ)] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (τ :
    Φ.obj (RSh H₂ X₂ ρ₂ n) ⟶ RSh H₁ X₁ ρ₁ n) : ETM (𝟭 _ ⋙ Φ) τ hn₂ hn₁ = ETM Φ τ hn₂ hn₁ :=
  etm_nat hn₂ hn₁ (𝟭 _ ⋙ Φ) Φ τ τ (Functor.leftUnitor Φ).hom (by simp) (by simp) (id_comp _)
private lemma etm_comp_id (hn₂ hn₁) (Φ : MSh H₂ X₂ ρ₂ n ⥤ MSh H₁ X₁ ρ₁ n) [Φ.Additive]
    [Φ.OplaxMonoidal] [IsIso (η Φ)] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ] (τ :
    Φ.obj (RSh H₂ X₂ ρ₂ n) ⟶ RSh H₁ X₁ ρ₁ n) : ETM (Φ ⋙ 𝟭 _) τ hn₂ hn₁ = ETM Φ τ hn₂ hn₁ :=
  etm_nat hn₂ hn₁ (Φ ⋙ 𝟭 _) Φ τ τ (Functor.rightUnitor Φ).hom (by simp) (by simp) (id_comp _)
private lemma etm_mate {H₄ : Type u} [Group H₄] {X₄ : Scheme.{u}} {ρ₄ : H₄ →* Aut X₄} (hn₃ hn₁)
    {S : MSh H₃ X₃ ρ₃ n ⥤ MSh H₂ X₂ ρ₂ n} {T : MSh H₄ X₄ ρ₄ n ⥤ MSh H₁ X₁ ρ₁ n} {L₁ : MSh H₂ X₂ ρ₂
    n ⥤ MSh H₁ X₁ ρ₁ n} {R₁ : MSh H₁ X₁ ρ₁ n ⥤ MSh H₂ X₂ ρ₂ n} {L₂ : MSh H₃ X₃ ρ₃ n ⥤ MSh H₄ X₄ ρ₄
    n} {R₂ : MSh H₄ X₄ ρ₄ n ⥤ MSh H₃ X₃ ρ₃ n} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [S.Additive]
    [T.Additive] [L₁.Additive] [L₂.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits L₁]
    [PreservesFiniteColimits L₁] [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
    [S.Monoidal] [T.Monoidal] [R₁.LaxMonoidal] [R₂.LaxMonoidal] [L₁.OplaxMonoidal]
    [L₂.OplaxMonoidal] [adj₁.IsMonoidal] [adj₂.IsMonoidal] [IsIso (η L₁)] [IsIso (η L₂)] (ePF : T ⋙
    R₁ ≅ R₂ ⋙ S) (hePF_ε : ε (T ⋙ R₁) ≫ ePF.hom.app (𝟙_ _) = ε (R₂ ⋙ S)) (hePF_μ : ∀ A B, μ (T ⋙
    R₁) A B ≫ ePF.hom.app (A ⊗ B) = (ePF.hom.app A ⊗ₘ ePF.hom.app B) ≫ μ (R₂ ⋙ S) A B) (τ₁ : (S ⋙
    L₁).obj (RSh H₃ X₃ ρ₃ n) ⟶ RSh H₁ X₁ ρ₁ n) (τ₂ : (L₂ ⋙ T).obj (RSh H₃ X₃ ρ₃ n) ⟶ RSh H₁ X₁ ρ₁
    n) (hτ : S.map (adj₂.unit.app _) ≫ ePF.inv.app _ ≫ R₁.map τ₂ = adj₁.homEquiv (S.obj (RSh H₃ X₃
    ρ₃ n)) _ τ₁) : ETM (L₂ ⋙ T) τ₂ hn₃ hn₁ = ETM (S ⋙ L₁) τ₁ hn₃ hn₁ := by
  let m0 F := (adj₁.homEquiv (S.obj F) (T.obj (L₂.obj F))).symm
    (S.map (adj₂.unit.app F) ≫ ePF.inv.app (L₂.obj F))
  have hm (F) : adj₁.homEquiv (S.obj F) (T.obj (L₂.obj F)) (m0 F) =
      S.map (adj₂.unit.app F) ≫ ePF.inv.app (L₂.obj F) := Equiv.apply_symm_apply _ _
  have hnat {U V W} (h : U ⟶ V) (k : R₁.obj (T.obj V) ⟶ W) : S.map (R₂.map h) ≫ ePF.inv.app V ≫ k =
      ePF.inv.app U ≫ R₁.map (T.map h) ≫ k := ePF.inv.naturality_assoc h k
  let m : S ⋙ L₁ ⟶ L₂ ⋙ T := ⟨m0, fun {F G} g ↦ (adj₁.homEquiv _ _).injective <| by
    dsimp only [Functor.comp_obj, Functor.comp_map]; rw [adj₁.homEquiv_naturality_left,
      adj₁.homEquiv_naturality_right, hm G, hm F, ← assoc, ← S.map_comp,
      show g ≫ adj₂.unit.app G = adj₂.unit.app F ≫ R₂.map (L₂.map g) from adj₂.unit.naturality g,
      S.map_comp, assoc, show S.map (R₂.map (L₂.map g)) ≫ ePF.inv.app (L₂.obj G) = ePF.inv.app
        (L₂.obj F) ≫ R₁.map (T.map (L₂.map g)) from ePF.inv.naturality (L₂.map g), assoc]⟩
  refine (etm_nat hn₃ hn₁ (S ⋙ L₁) (L₂ ⋙ T) τ₁ τ₂ m ?_ ?_ ?_).symm
  · refine (adj₁.homEquiv _ _).injective <| (cancel_epi (εIso S).hom).mp ?_
    change ε S ≫ adj₁.homEquiv (S.obj (𝟙_ _)) (𝟙_ _) (m0 (𝟙_ _) ≫ T.map (η L₂) ≫ η T) =
      ε S ≫ adj₁.homEquiv (S.obj (𝟙_ _)) (𝟙_ _) (L₁.map (η S) ≫ η L₁)
    rw [adj₁.homEquiv_naturality_right (m0 (𝟙_ _)), adj₁.homEquiv_naturality_left (η S),
      hm (𝟙_ _), R₁.map_comp, assoc, ← hnat (η L₂), ← S.map_comp_assoc,
      Adjunction.unit_app_unit_comp_map_η (adj := adj₂), ← assoc (ε S), show ε S ≫ S.map (ε R₂) =
        ε (R₂ ⋙ S) from rfl, ← hePF_ε, assoc, Iso.hom_inv_id_app_assoc, show ε (T ⋙ R₁) ≫
        R₁.map (η T) = ε R₁ from (assoc ..).trans <| (cA (_ ≫ ·) ((R₁.map_comp ..).symm.trans <|
        (cA R₁.map (ε_η T)).trans (R₁.map_id _))).trans (comp_id _), adj₁.homEquiv_unit,
      ε_η_assoc S, Adjunction.unit_app_unit_comp_map_η (adj := adj₁)]
  · intro A B; refine (adj₁.homEquiv _ _).injective <| (cancel_epi (μIso S A B).hom).mp ?_
    change μ S A B ≫ adj₁.homEquiv (S.obj (A ⊗ B)) _ (m0 (A ⊗ B) ≫ T.map (δ L₂ A B) ≫ δ T _ _) =
      μ S A B ≫ adj₁.homEquiv (S.obj (A ⊗ B)) _ (L₁.map (δ S A B) ≫ δ L₁ _ _ ≫ (m0 A ⊗ₘ m0 B))
    rw [adj₁.homEquiv_naturality_right (m0 (A ⊗ B)), hm (A ⊗ B), R₁.map_comp, assoc,
      ← hnat (δ L₂ A B), ← S.map_comp_assoc, Adjunction.unit_app_tensor_comp_map_δ (adj := adj₂),
      S.map_comp, assoc, ← μ_natural_assoc S, adj₁.homEquiv_naturality_left,
      adj₁.homEquiv_naturality_right, adj₁.homEquiv_unit, μ_δ_assoc S, assoc,
      Adjunction.unit_app_tensor_comp_map_δ_assoc (adj := adj₁), ← μ_natural R₁,
      tensorHom_comp_tensorHom_assoc, ← adj₁.homEquiv_unit, ← adj₁.homEquiv_unit, hm A, hm B,
      ← cancel_mono (R₁.map (μ T (L₂.obj A) (L₂.obj B)) ≫ ePF.hom.app _)]
    simp only [assoc, ← R₁.map_comp_assoc, δ_μ T, R₁.map_id, id_comp, Iso.inv_hom_id_app]
    change (_ ⊗ₘ _) ≫ μ (R₂ ⋙ S) _ _ = _ ≫ μ (T ⋙ R₁) _ _ ≫ ePF.hom.app _
    simp only [hePF_μ, tensorHom_comp_tensorHom_assoc, assoc, Iso.inv_hom_id_app, Functor.comp_obj,
      comp_id]
  · refine (adj₁.homEquiv _ _).injective <| (adj₁.homEquiv_naturality_right (m0 _) _).trans ?_
    rw [hm, assoc, hτ]
private def siteCompIso {w₁ w₂ : ESite H₁ X₁ ρ₁ ⥤ ESite H₂ X₂ ρ₂} (eS : w₁ ≅ w₂)
    (F : MSh H₂ X₂ ρ₂ n) : w₁.op ⋙ F.obj ≅ w₂.op ⋙ F.obj :=
  NatIso.ofComponents (fun V ↦ F.obj.mapIso (eS.symm.app V.unop).op) fun {V W} ψ ↦ by
    change F.obj.map (w₁.map ψ.unop).op ≫ F.obj.map (eS.inv.app W.unop).op = F.obj.map (eS.inv.app
      V.unop).op ≫ F.obj.map (w₂.map ψ.unop).op
    rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, ← eS.inv.naturality ψ.unop]
end FunctorialAux
/-- Canonical isomorphism `equivSheafRestrict(muModEquivSheaf) ≅ muModEquivSheaf`. -/
@[expose] def muModRestrictIso {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (n : ℕ) :
    (equivSheafRestrict ρ φ (ModuleCat.{u} (ZModULift.{u} n))).obj
      (muModEquivSheaf H₂ X ρ n) ≅ muModEquivSheaf H₁ X (ρ.comp φ) n :=
  ObjectProperty.isoMk (Presheaf.IsSheaf (equivEtaleTopology H₁ X (ρ.comp φ)))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm)
/-- Group-restriction ring homomorphism `φ^*` on `EquivEvenTateRing`. -/
@[expose] def equivEvenTateRestrict {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    EquivEvenTateRing H₂ X ρ n hn →+* EquivEvenTateRing H₁ X (ρ.comp φ) n hn :=
  equivEvenTateMap (equivSheafRestrict ρ φ (ModuleCat.{u} (ZModULift.{u} n)))
    (muModRestrictIso ρ φ n).hom hn hn
/-- Degree-`k` action of `equivEvenTateRestrict` on `equivEvenTateOf`. -/
theorem equivEvenTateRestrict_of {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (k : ℕ)
    (x : EquivEvenTateComp H₂ X ρ n hn k) :
    equivEvenTateRestrict ρ φ n hn (equivEvenTateOf H₂ X ρ n hn k x) =
      equivEvenTateOf H₁ X (ρ.comp φ) n hn k (equivTateMap
        (equivSheafRestrict ρ φ (ModuleCat.{u} (ZModULift.{u} n)))
        (muModRestrictIso ρ φ n).hom (2 * k) k x) :=
  equivEvenTateMap_of _ _ hn hn k x
section PullbackDefs
variable {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
/-- Canonical pushforward morphism `muModEquivSheaf Y ⟶ f_*(muModEquivSheaf X)`. -/
@[expose] def muModPushforward (f : X ⟶ Y) (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (n : ℕ) : muModEquivSheaf H Y ρY n ⟶ ((equivBaseChangeFunctor f hρ).sheafPushforwardContinuous
      (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj
      (muModEquivSheaf H X ρX n) :=
  ⟨⟨fun U ↦ ModuleCat.ofHom (rootsOfUnityZModMap n (pullback.fst U.unop.toEtale.hom f).appTop.hom),
    fun {U V} ψ ↦ by
      exact ModuleCat.hom_ext <| LinearMap.ext fun u ↦ congrArg Additive.ofMul <| Subtype.ext <|
        Units.ext <| congrArg (fun φ : Γ(U.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom u.toMul.1.val) <|
          (Scheme.Hom.comp_appTop (pullback.fst V.unop.toEtale.hom f) ψ.unop.left).symm.trans <|
            (congrArg Scheme.Hom.appTop (pullback.lift_fst _ _ _).symm).trans <|
              Scheme.Hom.comp_appTop ((equivBaseChangeFunctor f hρ).map ψ.unop).left _⟩⟩
/-- Adjoint pullback morphism `f^*(muModEquivSheaf Y) ⟶ muModEquivSheaf X`. -/
@[expose] def muModPullbackHom (f : X ⟶ Y) (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (n : ℕ) : ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)).obj (muModEquivSheaf H Y ρY n) ⟶
      muModEquivSheaf H X ρX n :=
  (((equivBaseChangeFunctor f hρ).sheafAdjunctionContinuous _ _ _).homEquiv _ _).symm
    (muModPushforward f hρ n)
/-- Equivariant scheme-pullback ring homomorphism `f^*` on `EquivEvenTateRing`. -/
@[expose] def equivEvenTatePullback (f : X ⟶ Y)
    (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) : EquivEvenTateRing H Y ρY n
    hnY →+* EquivEvenTateRing H X ρX n hnX :=
  equivEvenTateMap ((equivBaseChangeFunctor f hρ).sheafPullback _ _ _)
    (muModPullbackHom f hρ n) hnY hnX
/-- Degree-`k` action of `equivEvenTatePullback` on `equivEvenTateOf`. -/
theorem equivEvenTatePullback_of (f : X ⟶ Y)
    (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ)
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) (k : ℕ)
    (x : EquivEvenTateComp H Y ρY n hnY k) :
    equivEvenTatePullback f hρ n hnY hnX (equivEvenTateOf H Y ρY n hnY k x) =
      equivEvenTateOf H X ρX n hnX k (equivTateMap ((equivBaseChangeFunctor f hρ).sheafPullback
        (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
        (equivEtaleTopology H X ρX)) (muModPullbackHom f hρ n) (2 * k) k x) :=
  equivEvenTateMap_of _ _ hnY hnX k x
/-- Unfolding formula for `equivTateMap` along equivariant sheaf pullback in Tate twist `1`. -/
theorem equivTateMap_pullback_one_eq (f : X ⟶ Y)
    (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n q : ℕ)
    (α : EquivTateCohom H Y ρY n q 1) :
    equivTateMap ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) (muModPullbackHom f hρ n) q 1 α =
      ((Ext.mk₀ (inv (η ((equivBaseChangeFunctor f hρ).sheafPullback
        (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
        (equivEtaleTopology H X ρX))))).comp
        (α.mapExactFunctor ((equivBaseChangeFunctor f hρ).sheafPullback
          (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
          (equivEtaleTopology H X ρX))) (zero_add q)).comp
        (Ext.mk₀ (δ ((equivBaseChangeFunctor f hρ).sheafPullback
          (ModuleCat.{u} (ZModULift.{u} n)) (equivEtaleTopology H Y ρY)
          (equivEtaleTopology H X ρX)) _ _ ≫
          (η ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
            (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) ⊗ₘ
            muModPullbackHom f hρ n))) (add_zero q) :=
  rfl
private abbrev ETP := @equivEvenTatePullback
private lemma etp_congr {f g : X ⟶ Y} (hfg : f = g) (hf hg) (n : ℕ) (hnY hnX) : ETP (ρX := ρX)
    (ρY := ρY) f hf n hnY hnX = ETP g hg n hnY hnX := by subst hfg; rfl
end PullbackDefs
/-- Pullback commutes with group restriction on `EquivEvenTateRing`. -/
theorem equivEvenTatePullback_restrict_comm {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {X Y : Scheme.{u}} {ρX : H₂ →* Aut X} {ρY : H₂ →* Aut Y} (φ : H₁ →* H₂) (f : X ⟶ Y)
    (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (hρ' : ∀ h, ((ρX.comp φ) h).asIso.hom ≫ f = f ≫ ((ρY.comp φ) h).asIso.hom := fun h ↦ hρ (φ h))
    (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    (equivEvenTateRestrict ρX φ n hnX).comp (equivEvenTatePullback f hρ n hnY hnX) =
      (equivEvenTatePullback f hρ' n hnY hnX).comp (equivEvenTateRestrict ρY φ n hnY) := by
  rw [equivEvenTateRestrict, equivEvenTateRestrict, equivEvenTatePullback, equivEvenTatePullback,
    etm_comp, etm_comp]
  let Λ := ZModULift.{u} n; let u₂ := EBC f hρ; let u₁ := EBC f hρ'; let M := MMod.{u} n
  let sX := restrictActionFunctor ρX φ; let sY := restrictActionFunctor ρY φ
  let J₂Y := ETop H₂ Y ρY; let J₂X := ETop H₂ X ρX; let J₁Y := ETop H₁ Y (ρY.comp φ)
  let J₁X := ETop H₁ X (ρX.comp φ); let pf₂ := u₂.sheafPushforwardContinuous M J₂Y J₂X
  let pf₁ := u₁.sheafPushforwardContinuous M J₁Y J₁X; let rX := equivSheafRestrict ρX φ M
  let rY := equivSheafRestrict ρY φ M; let adj₁ := u₁.sheafAdjunctionContinuous M J₁Y J₁X
  let adj₂ := u₂.sheafAdjunctionContinuous M J₂Y J₂X; let pb₂ := muModPullbackHom f hρ n
  let ePF : rX ⋙ pf₁ ≅ pf₂ ⋙ rY := NatIso.ofComponents (fun _ ↦ ObjectProperty.isoMk _
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm))
    fun _ ↦ sh_ext fun _ ↦ (comp_id _).trans (id_comp _).symm
  have hM := isMonoidal_of_siteIso Λ (Iso.refl (u₁ ⋙ sX)) (rX ⋙ pf₁) (pf₂ ⋙ rY) (fun _ ↦ Iso.refl _)
    (fun _ ↦ Iso.refl _) ((cA (_ ≫ ·) (comp_id _)).trans (equivPushforward_comp_ε_hom Λ u₁ sX))
    ((cA (_ ≫ ·) (comp_id _)).trans (equivPushforward_comp_ε_hom Λ sY u₂))
    (fun A B ↦ pf_μ_eq (equivPushforward_comp_μ_hom Λ u₁ sX A B))
    (fun A B ↦ pf_μ_eq (equivPushforward_comp_μ_hom Λ sY u₂ A B))
    ePF fun A _ ↦ (id_comp _).trans <| (comp_id _).trans (A.obj.map_id _).symm
  let pb₁ := muModPullbackHom f hρ' n; refine etm_mate hnY hnX adj₁ adj₂ ePF hM.1 hM.2 _ _ ?_
  rw [adj₁.homEquiv_naturality_left, show adj₁.homEquiv _ _ pb₁ = muModPushforward f hρ' n from
      Equiv.apply_symm_apply _ _, pf₁.map_comp, ← assoc (ePF.inv.app _), ← show rY.map (pf₂.map pb₂)
      ≫ ePF.inv.app _ = ePF.inv.app _ ≫ pf₁.map (rX.map pb₂) from ePF.inv.naturality pb₂, assoc,
    ← rY.map_comp_assoc, show adj₂.unit.app (RSh H₂ Y ρY n) ≫ pf₂.map pb₂ = muModPushforward f hρ n
      from (adj₂.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)]
  exact sh_ext fun _ ↦ (cA (_ ≫ ·) (comp_id _)).trans <| (comp_id _).trans (id_comp _).symm
/-- Pullback functoriality `(f ≫ g)^* = f^* ∘ g^*` on `EquivEvenTateRing`. -/
theorem equivEvenTatePullback_comp {H : Type u} [Group H] {X Y Z : Scheme.{u}} {ρX : H →* Aut X}
    {ρY : H →* Aut Y} {ρZ : H →* Aut Z} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : ∀ h, (ρX h).asIso.hom ≫ f = f
    ≫ (ρY h).asIso.hom) (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρZ h).asIso.hom) (hfg : ∀ h, (ρX
    h).asIso.hom ≫ (f ≫ g) = (f ≫ g) ≫ (ρZ h).asIso.hom := fun h ↦ by
      rw [← assoc, hf, assoc, hg, assoc]) (n : ℕ) (hnZ : IsUnit (n : Γ(Z, ⊤)))
    (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    (equivEvenTatePullback f hf n hnY hnX).comp (equivEvenTatePullback g hg n hnZ hnY) =
      equivEvenTatePullback (f ≫ g) hfg n hnZ hnX := by
  rw [equivEvenTatePullback, equivEvenTatePullback, equivEvenTatePullback, etm_comp]
  let Λ := ZModULift.{u} n; let uf := EBC f hf; let ug := EBC g hg; let ufg := EBC (f ≫ g) hfg
  let JX := ETop H X ρX; let JY := ETop H Y ρY; let JZ := ETop H Z ρZ; let M := MMod.{u} n
  let adjg := ug.sheafAdjunctionContinuous M JZ JY; let adjf := uf.sheafAdjunctionContinuous M JY JX
  let pg := ug.sheafPushforwardContinuous M JZ JY; let pf := uf.sheafPushforwardContinuous M JY JX
  let adjfg := ufg.sheafAdjunctionContinuous M JZ JX
  let pfg := ufg.sheafPushforwardContinuous M JZ JX
  let h1 : (ρX 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl
  let e (V : ESite H Z ρZ) := pullbackLeftPullbackSndIso V.toEtale.hom g f
  let eS : ug ⋙ uf ≅ ufg := NatIso.ofComponents (fun V ↦
    { hom := ⟨1, (e V).hom, (cA (pullback.snd _ f ≫ ·) h1).trans <|
        (comp_id _).trans (pullbackLeftPullbackSndIso_hom_snd ..).symm⟩
      inv := ⟨1, (e V).inv, (cA (pullback.snd _ (f ≫ g) ≫ ·) h1).trans <|
        (comp_id _).trans (pullbackLeftPullbackSndIso_inv_snd_snd ..).symm⟩
      hom_inv_id := EquivEtaleHom.hom_ext _ _ _ (mul_one 1) (e V).hom_inv_id
      inv_hom_id := EquivEtaleHom.hom_ext _ _ _ (mul_one 1) (e V).inv_hom_id }) fun {V W} ψ ↦
    EquivEtaleHom.hom_ext _ _ _ ((one_mul ψ.groupElem).trans (mul_one _).symm) <| pullback.hom_ext
      (sq2 (pullbackLeftPullbackSndIso_hom_fst W.toEtale.hom g f)
        (pullbackLeftPullbackSndIso_hom_fst V.toEtale.hom g f) (pullback.lift_fst _ _ _)
        (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _))
      (sq1 (pullbackLeftPullbackSndIso_hom_snd W.toEtale.hom g f)
        (pullbackLeftPullbackSndIso_hom_snd V.toEtale.hom g f) (pullback.lift_snd _ _ _)
        (pullback.lift_snd _ _ _))
  let ePF : 𝟭 _ ⋙ (pf ⋙ pg) ≅ pfg ⋙ 𝟭 _ := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
    (siteCompIso eS F)) fun g' ↦ sh_ext fun V ↦ (g'.hom.naturality (eS.inv.app V.unop).op).symm
  let S1 := S2P JZ M; let pbF := muModPullbackHom f hf n; let pbG := muModPullbackHom g hg n
  let pbFG := muModPullbackHom (f ≫ g) hfg n; let e1 := equivPushforward_comp_ε_hom Λ ug uf
  let m1 := equivPushforward_comp_μ_hom Λ ug uf
  have hM := isMonoidal_of_siteIso Λ eS (𝟭 _ ⋙ (pf ⋙ pg)) (pfg ⋙ 𝟭 _) (fun _ ↦ Iso.refl _)
    (fun _ ↦ Iso.refl _) (by rw [show ε (𝟭 _ ⋙ (pf ⋙ pg)) = ε (pf ⋙ pg) from (cA (_ ≫ ·)
      ((pf ⋙ pg).map_id _)).trans (comp_id _)]; exact (cA (ε S1 ≫ ·) (comp_id _)).trans e1)
    (by rw [show ε (pfg ⋙ 𝟭 _) = ε pfg from id_comp _]
        exact (cA (ε S1 ≫ ·) (comp_id _)).trans (equivPushforward_ε_hom Λ ufg))
    (fun A B ↦ by rw [show μ (𝟭 _ ⋙ (pf ⋙ pg)) A B = μ (pf ⋙ pg) A B from (cA (_ ≫ ·)
      ((pf ⋙ pg).map_id _)).trans (comp_id _)]; exact pf_μ_eq (m1 A B))
    (fun A B ↦ by rw [show μ (pfg ⋙ 𝟭 _) A B = μ pfg A B from id_comp _]
                  exact pf_μ_eq (equivPushforward_μ_hom Λ ufg A B)) ePF
    fun _ _ ↦ (id_comp _).trans (comp_id _)
  have hEq := etm_mate hnZ hnX (adjg.comp adjf) adjfg ePF hM.1 hM.2
    ((uf.sheafPullback _ JY JX).map pbG ≫ pbF) pbFG <| by
      rw [Adjunction.comp_homEquiv, Equiv.trans_apply, adjf.homEquiv_naturality_left,
        show adjf.homEquiv _ _ pbF = muModPushforward f hf n from Equiv.apply_symm_apply _ _,
        adjg.homEquiv_naturality_right, show adjg.homEquiv ((𝟭 _).obj (RSh H Z ρZ n))
          (RSh H Y ρY n) pbG = muModPushforward g hg n from Equiv.apply_symm_apply _ _,
        ← show pfg.map pbFG ≫ ePF.inv.app _ = ePF.inv.app _ ≫ (pf ⋙ pg).map pbFG from
          ePF.inv.naturality _, ← assoc]
      change (adjfg.unit.app _ ≫ pfg.map pbFG) ≫ ePF.inv.app _ = _
      rw [show adjfg.unit.app (RSh H Z ρZ n) ≫ pfg.map pbFG = muModPushforward (f ≫ g) hfg n from
        (adjfg.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)]
      apply ObjectProperty.hom_ext; ext V u; exact cA Additive.ofMul <| Subtype.ext <| Units.ext <|
        cA (fun φ : Γ(V.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom u.toMul.1.val) <|
          (Scheme.Hom.comp_appTop (eS.hom.app V.unop).left _).symm.trans <|
            (cA Scheme.Hom.appTop (pullbackLeftPullbackSndIso_hom_fst _ g f)).trans
              (Scheme.Hom.comp_appTop (pullback.fst _ f) _)
  exact (etm_id_comp ..).symm.trans <| hEq.symm.trans (etm_comp_id ..)
private lemma injective_pi {C : Type*} [Category* C] {ι : Type u} (F : ι → C) [HasProduct F]
    [∀ i, Injective (F i)] : Injective (∏ᶜ F) := ⟨fun {_ _} f g _ ↦
  ⟨Pi.lift fun i ↦ Injective.factorThru (f ≫ Pi.π F i) g, Pi.hom_ext _ _ fun _ ↦ by simp⟩⟩
private theorem preservesLimits_forget₂_mod_ab (Λ : Type u) [CommRing Λ] :
    PreservesLimitsOfSize.{u, u + 1} (forget₂ (ModuleCat.{u} Λ) Ab.{u}) := ⟨fun {J} _ ↦
  have : PreservesLimitsOfShape J (forget₂ (ModuleCat.{u} Λ) Ab.{u} ⋙ CategoryTheory.forget Ab.{u})
    := ((ModuleCat.adj.{u} Λ).rightAdjoint_preservesLimits).preservesLimitsOfShape
  preservesLimitsOfShape_of_reflects_of_preserves _ (CategoryTheory.forget Ab.{u})⟩
section ModToAbBase
variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (n : ℕ)
/-- Exact forgetful functor from equivariant `ZModULift n`-module sheaves to abelian sheaves. -/
@[expose] def equivModToAbFunctor : EquivModSheaf H X ρ (ZModULift.{u} n) ⥤
    Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u} where
  obj F := ⟨F.obj ⋙ forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}, by
    have := preservesLimits_forget₂_mod_ab (ZModULift.{u} n)
    exact Presheaf.isSheaf_comp_of_isSheaf (equivEtaleTopology H X ρ) F.obj _ F.2⟩
  map α := ⟨Functor.whiskerRight α.hom (forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat)⟩
  map_id _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦
    (forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}).map_id _
  map_comp _ _ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ ↦
    (forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}).map_comp _ _
private def modToAb_S2P_iso : S2P (ETop H X ρ) (MMod.{u} n) ⋙ (Functor.whiskeringRight _ _ _).obj
    (forget₂ _ Ab.{u}) ≅ equivModToAbFunctor H X ρ n ⋙ S2P (ETop H X ρ) Ab.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ (comp_id _).trans (id_comp _).symm
instance additive_equivModToAbFunctor : (equivModToAbFunctor H X ρ n).Additive where
  map_add {_ _} _ _ := sh_ext fun _ ↦ ab_ext fun _ ↦ rfl
instance preservesFiniteLimits_equivModToAbFunctor :
    PreservesFiniteLimits (equivModToAbFunctor H X ρ n) :=
  have := preservesLimits_forget₂_mod_ab (ZModULift.{u} n)
  ⟨fun J _ _ ↦ have : PreservesLimitsOfShape J (equivModToAbFunctor H X ρ n ⋙ S2P (ETop H X ρ)
      Ab.{u}) := preservesLimitsOfShape_of_natIso (modToAb_S2P_iso H X ρ n)
    preservesLimitsOfShape_of_reflects_of_preserves _ (S2P (ETop H X ρ) Ab.{u})⟩
instance preservesFiniteColimits_equivModToAbFunctor :
    PreservesFiniteColimits (equivModToAbFunctor H X ρ n) :=
  ⟨fun I _ _ ↦ ⟨fun {F} ↦ let G := equivModToAbFunctor H X ρ n
    have : ∀ Φ : (ObjectProperty.ofObj (EGP H X ρ)).FullSubcategory,
        IsIso (Φ.obj.sheafFiber.map (colimit.post F G)) := fun ⟨_, ⟨x⟩⟩ ↦ let Φx := EGP H X ρ x
      have : PreservesFiniteColimits (S2P (ETop H X ρ) (MMod.{u} n) ⋙ Φx.presheafFiber) :=
        inferInstanceAs (PreservesFiniteColimits Φx.sheafFiber)
      have : PreservesFiniteColimits (G ⋙ Φx.sheafFiber) := preservesFiniteColimits_of_natIso <|
        (Functor.isoWhiskerRight (modToAb_S2P_iso H X ρ n).symm Φx.presheafFiber ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Φx.presheafFiberCompIso _) ≪≫
          (Functor.associator _ _ _).symm).symm
      have : IsIso (colimit.post (F ⋙ G) Φx.sheafFiber ≫ Φx.sheafFiber.map (colimit.post F G)) := by
        rw [show colimit.post (F ⋙ G) Φx.sheafFiber ≫ Φx.sheafFiber.map (colimit.post F G) =
          colimit.post F (G ⋙ Φx.sheafFiber) from colimit.hom_ext fun _ ↦ by simp]; infer_instance
      IsIso.of_isIso_comp_left (colimit.post (F ⋙ G) Φx.sheafFiber) _
    have : IsIso (colimit.post F G) :=
      ((isConservativeFamilyOfPoints_equivGeomPoint H X ρ).jointlyReflectIsomorphisms _).isIso _
    preservesColimit_of_isIso_post (F := F) (G := G)⟩⟩
/-- Canonical morphism `ℤ_X ⟶ U_n(𝟙_X)` sending `⟨k⟩ ↦ (k : ZModULift n)`. -/
@[expose] def equivModToAbUnit : (constantSheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift ℤ)) ⟶ (equivModToAbFunctor H X ρ n).obj
      (𝟙_ (EquivModSheaf H X ρ (ZModULift.{u} n))) :=
  let cPre : (Functor.const (EquivEtaleSite H X ρ)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (𝟙_ ((EquivEtaleSite H X ρ)ᵒᵖ ⥤ ModuleCat.{u} (ZModULift.{u} n))) ⋙
        forget₂ _ AddCommGrpCat.{u} :=
    ⟨fun _ ↦ AddCommGrpCat.ofHom ⟨⟨fun k ↦ (k.down : ZModULift.{u} n), ULift.ext Int.cast_zero⟩,
      fun _ _ ↦ ULift.ext (Int.cast_add _ _)⟩, fun {_ _} _ ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun _ ↦ rfl)⟩
  ((sheafificationAdjunction (equivEtaleTopology H X ρ) AddCommGrpCat.{u}).homEquiv _ _).symm
    (cPre ≫ Functor.whiskerRight (ε (sheafToPresheaf (equivEtaleTopology H X ρ) _))
      (forget₂ _ AddCommGrpCat.{u}))
end ModToAbBase
private abbrev M2A := @equivModToAbFunctor
section ModToAbImpl
variable {H : Type u} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X}
private lemma m2aUnit_he (n : ℕ) (V : (ESite H X ρ)ᵒᵖ) (k : ULift.{u} ℤ) :
    (((ShAdj (ETop H X ρ) Ab.{u}).homEquiv _ _ (equivModToAbUnit H X ρ n)).app V).hom k =
      ((ε (S2P (ETop H X ρ) (MMod.{u} n))).app V).hom (k.down : ZModULift.{u} n) :=
  cA (fun τ ↦ (τ.app V).hom k) <|
    ((ShAdj (ETop H X ρ) Ab.{u}).homEquiv (Cst H X ρ) ((M2A H X ρ n).obj (𝟙_ _))).apply_symm_apply _
/-- Comparison homomorphism `Ext^q_{ESh}(𝟙_, F) →+ Sheaf.H (U_n F) q`. -/
@[expose] def equivModToAbHom {n : ℕ} (F : EquivModSheaf H X ρ (ZModULift.{u} n)) (q : ℕ) :
    Ext (𝟙_ (EquivModSheaf H X ρ (ZModULift.{u} n))) F q →+
      Sheaf.H ((equivModToAbFunctor H X ρ n).obj F) q where
  toFun α := (Ext.mk₀ (equivModToAbUnit H X ρ n)).comp (α.mapExactFunctor _) (zero_add q)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' _ _ := by rw [Ext.mapExactFunctor_add, Ext.comp_add]
private lemma m2aHom_zero {n : ℕ} (F : MSh H X ρ n) : Function.Bijective (equivModToAbHom F 0) := by
  let J := ETop H X ρ; let R := ZModULift.{u} n; let M := MMod.{u} n; let L := presheafToSheaf J M
  let adjM := ShAdj J M; let adjA := ShAdj J Ab.{u}; let ZJ := ZAb H X ρ; let cZ := Cst H X ρ
  let G := M2A H X ρ n; let u0 := equivModToAbUnit H X ρ n
  let secOf (h : ZJ ⟶ G.obj F) (V) : F.obj.obj V := ((adjA.homEquiv _ _ h).app V).hom ⟨1⟩
  let toPre (h : ZJ ⟶ G.obj F) : 𝟙_ ((ESite H X ρ)ᵒᵖ ⥤ M) ⟶ F.obj := ⟨fun V ↦ ModuleCat.ofHom
    ⟨⟨fun r : R ↦ r • secOf h V, fun _ _ ↦ add_smul _ _ _⟩, fun _ _ ↦ mul_smul _ _ _⟩,
    fun {V W} ψ ↦ ModuleCat.hom_ext <| LinearMap.ext fun r : R ↦ by
      have hnat : secOf h W = (F.obj.map ψ).hom (secOf h V) :=
        cA (fun τ : ZU.{u} ⟶ _ ↦ τ.hom ⟨1⟩) ((adjA.homEquiv _ _ h).naturality ψ)
      change r • secOf h W = (F.obj.map ψ).hom (r • secOf h V); rw [map_smul, hnat]⟩
  have hL (g : 𝟙_ (MSh H X ρ n) ⟶ F) : ε L ≫ (adjM.homEquiv _ F).symm (toPre (u0 ≫ G.map g)) = g :=
    (cancel_epi (η L)).mp <| (η_ε_assoc L _).trans <| (adjM.homEquiv _ _).injective <| NatTrans.ext
      <| funext fun V ↦ ModuleCat.hom_ext <| LinearMap.ext fun r : R ↦ by
        have h2 : secOf (u0 ≫ G.map g) V = ((adjM.homEquiv _ _ (η L ≫ g)).app V).hom (1 : R) :=
          (cA (fun τ : cZ ⟶ _ ↦ (τ.app V).hom ⟨1⟩) (adjA.homEquiv_naturality_right ..)).trans <| by
            change (g.hom.app V).hom (((adjA.homEquiv _ _ u0).app V).hom ⟨1⟩) = _
            rw [m2aUnit_he n V ⟨1⟩]; exact cA (g.hom.app V).hom <| cA ((ε (S2P J M)).app V).hom
              (ULift.ext Int.cast_one)
        refine (cA (fun τ : _ ⟶ F.obj ↦ (τ.app V).hom r) ((adjM.homEquiv _ F).apply_symm_apply
          (toPre _))).trans ?_; change r • secOf _ V = ((adjM.homEquiv _ _ (η L ≫ g)).app V).hom r
        rw [h2, ← map_smul, smul_eq_mul, mul_one]
  have hR (h : ZJ ⟶ G.obj F) : u0 ≫ G.map (ε L ≫ (adjM.homEquiv _ F).symm (toPre h)) = h :=
    (adjA.homEquiv _ _).injective <| NatTrans.ext <| funext fun V ↦ ab_ext fun k ↦ by
      have hηε : ε (S2P J M) ≫ (ε L).hom = toSheafify J (𝟙_ _) := by
        rw [show ε (S2P J M) = toSheafify J _ ≫ (η L).hom from rfl, assoc,
          show (η L).hom ≫ (ε L).hom = (S2P J M).map (η L ≫ ε L) from rfl, η_ε L]; exact comp_id _
      have h1 : (((adjA.homEquiv _ _ (u0 ≫ G.map (ε L ≫ (adjM.homEquiv _ F).symm (toPre h)))).app
          V).hom k) = ((k.down : R) • secOf h V : F.obj.obj V) := (cA (fun τ : cZ ⟶ _ ↦
        (τ.app V).hom k) (adjA.homEquiv_naturality_right ..)).trans <| by
          change ((ε L ≫ (adjM.homEquiv _ F).symm (toPre h)).hom.app V).hom
            (((adjA.homEquiv _ _ u0).app V).hom k) = _; rw [m2aUnit_he n V k]
          exact cA (fun τ : _ ⟶ F.obj ↦ (τ.app V).hom (k.down : R)) ((assoc ..).symm.trans <|
            (cA (· ≫ _) hηε).trans ((adjM.homEquiv _ F).apply_symm_apply (toPre h)))
      refine h1.trans <| (Int.cast_smul_eq_zsmul R k.down (secOf h V)).trans <| (map_zsmul
        ((adjA.homEquiv _ _ h).app V).hom k.down ⟨1⟩).symm.trans (cA _ (ULift.ext (by simp)))
  let φ : (𝟙_ (MSh H X ρ n) ⟶ F) ≃ (ZJ ⟶ G.obj F) := ⟨fun g ↦ u0 ≫ G.map g,
    fun h ↦ ε L ≫ (adjM.homEquiv _ F).symm (toPre h), hL, hR⟩
  have hc : ⇑(equivModToAbHom F 0) = Ext.addEquiv₀.symm ∘ φ ∘ Ext.addEquiv₀ := funext fun α ↦ by
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective α; dsimp only [Function.comp_apply]
    rw [AddEquiv.apply_symm_apply]; change (Ext.mk₀ _).comp ((Ext.mk₀ g).mapExactFunctor _) rfl =
      Ext.mk₀ _; rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]; rfl
  exact hc ▸ Ext.addEquiv₀.symm.bijective.comp (φ.bijective.comp Ext.addEquiv₀.bijective)
private lemma se_of_eval {C : Type*} [Category* C] (S : ShortComplex (C ⥤ Ab.{u}))
    (h : ∀ V, (S.map ((evaluation C Ab.{u}).obj V)).ShortExact) : S.ShortExact :=
  have _ V : Mono (S.f.app V) := (h V).mono_f; have _ V : Epi (S.g.app V) := (h V).epi_g
  have : Mono S.f := NatTrans.mono_of_mono_app S.f; have : Epi S.g := NatTrans.epi_of_epi_app S.g
  ⟨(ShortComplex.exact_iff_isZero_homology S).mpr <| (IsZero.iff_id_eq_zero _).mpr <| NatTrans.ext
    <| funext fun V ↦ (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h V).exact)
      (ShortComplex.mapHomologyIso S _).symm).eq_of_src _ _⟩
private lemma se_pi_ab {ι : Type u} {A B C : ι → Ab.{u}} (f : ∀ i, A i ⟶ B i) (g : ∀ i, B i ⟶ C i)
    (hz : ∀ i, f i ≫ g i = 0) (hS : ∀ i, (ShortComplex.mk (f i) (g i) (hz i)).ShortExact) :
    (ShortComplex.mk (Limits.Pi.map f) (Limits.Pi.map g) (Pi.hom_ext _ _ fun i ↦ by
      rw [assoc, Pi.map_π, Pi.map_π_assoc, hz i, Limits.comp_zero, Limits.zero_comp])).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Pi.hom_ext _ _ fun _ ↦ rfl) (Pi.hom_ext _ _ fun _ ↦ rfl)) ((se_of_eval (ShortComplex.mk
    (Discrete.natTrans (F := Discrete.functor A) (G := Discrete.functor B) fun i ↦ f i.as)
    (Discrete.natTrans (F := Discrete.functor B) (G := Discrete.functor C) fun i ↦ g i.as)
    (NatTrans.ext (funext fun i ↦ hz i.as))) fun i ↦ hS i.as).map_of_exact lim)
private lemma hasLim_disc_pre : HasLimitsOfShape (Discrete X) ((ESite H X ρ)ᵒᵖ ⥤ Ab.{u}) :=
  have : HasLimitsOfShape (Discrete X) Ab.{u} := AddCommGrpCat.hasLimitsOfShape
  Limits.functorCategoryHasLimitsOfShape
private lemma hasLim_disc_ab : HasLimitsOfShape (Discrete X) (AbSh H X ρ) :=
  have := hasLim_disc_pre (ρ := ρ)
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (S2P (ETop H X ρ) Ab.{u})
private lemma ss_sky_pi (A : X → Ab.{u}) (q : ℕ) : have := hasLim_disc_ab (ρ := ρ)
    Subsingleton (Sheaf.H (∏ᶜ fun x : X ↦ (EGP H X ρ x).skyscraperSheaf (A := Ab.{u}) (A x))
      (q + 1)) := by
  let J := ETop H X ρ; let Φ := EGP H X ρ
  let D x : Ab.{u} := AddCommGrpCat.of (CharacterModule (A x) → ULift.{u} (AddCircle (1 : ℚ)))
  let j x : A x ⟶ D x := AddCommGrpCat.ofHom ⟨⟨fun a c ↦ ULift.up (c a), funext fun c ↦
    cA ULift.up (map_zero c)⟩, fun a b ↦ funext fun c ↦ cA ULift.up (map_add c a b)⟩
  have hj x : Mono (j x) := (AddCommGrpCat.mono_iff_injective (j x)).mpr <|
    (injective_iff_map_eq_zero _).mpr fun _ h0 ↦
      CharacterModule.eq_zero_of_character_apply fun c ↦ cA ULift.down (congrFun h0 c)
  let Q x := cokernel (j x); let p x := cokernel.π (j x)
  have hQ x : Injective (Q x) :=
    have hs := (AddCommGrpCat.epi_iff_surjective (p x)).mp inferInstance
    have : DivisibleBy (Q x) ℤ := ⟨fun q m ↦ (p x).hom (DivisibleBy.div (Classical.choose (hs q))
      m), fun _ ↦ by rw [DivisibleBy.div_zero, map_zero], fun {m} q hm ↦ by
        rw [← map_zsmul, DivisibleBy.div_cancel _ hm, Classical.choose_spec (hs q)]⟩
    AddCommGrpCat.injective_of_divisible (Q x)
  have : HasLimitsOfShape (Discrete X) Ab.{u} := AddCommGrpCat.hasLimitsOfShape
  have := hasLim_disc_pre (ρ := ρ); have := hasLim_disc_ab (ρ := ρ)
  let PA : AbSh H X ρ := ∏ᶜ fun x : X ↦ (Φ x).skyscraperSheaf (A := Ab.{u}) (A x)
  let PD : AbSh H X ρ := ∏ᶜ fun x : X ↦ (Φ x).skyscraperSheaf (A := Ab.{u}) (D x)
  let PQ : AbSh H X ρ := ∏ᶜ fun x : X ↦ (Φ x).skyscraperSheaf (A := Ab.{u}) (Q x)
  let fP : PA ⟶ PD := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (j x)
  let gP : PD ⟶ PQ := Limits.Pi.map fun x ↦ (Φ x).skyscraperSheafFunctor.map (p x)
  let S := ShortComplex.mk fP gP (Pi.hom_ext _ _ fun x ↦ by rw [assoc, Pi.map_π, Pi.map_π_assoc,
    ← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero, Limits.zero_comp])
  have hPre : (S.map (S2P J Ab.{u})).ShortExact := se_of_eval _ fun V ↦ by
    let Fe := S2P J Ab.{u} ⋙ (evaluation _ Ab.{u}).obj V
    let sF x := (Φ x).skyscraperSheafFunctor (A := Ab.{u})
    have hsq {B₁ B₂ : X → Ab.{u}} (k : ∀ x, B₁ x ⟶ B₂ x) : (PreservesProduct.iso Fe fun x : X ↦
        (Φ x).skyscraperSheaf (A := Ab.{u}) (B₁ x)).hom ≫ Limits.Pi.map (fun x ↦ Fe.map ((sF x).map
        (k x))) = Fe.map (Limits.Pi.map fun x : X ↦ (sF x).map (k x)) ≫ (PreservesProduct.iso Fe
        fun x : X ↦ (Φ x).skyscraperSheaf (A := Ab.{u}) (B₂ x)).hom := Pi.hom_ext _ _ fun x ↦ by
      rw [assoc, Limits.Pi.map_π, ← assoc, PreservesProduct.iso_hom, piComparison_comp_π, assoc,
        PreservesProduct.iso_hom, piComparison_comp_π, ← Fe.map_comp]
      change _ = Fe.map (Limits.Pi.map _) ≫ Fe.map (Pi.π (fun y : X ↦ (Φ y).skyscraperSheaf
        (A := Ab.{u}) (B₂ y)) x); rw [← Fe.map_comp, Limits.Pi.map_π]
    have hfg' x : Fe.map ((sF x).map (j x)) ≫ Fe.map ((sF x).map (p x)) = 0 := by
      rw [← Fe.map_comp, ← Functor.map_comp, cokernel.condition, Functor.map_zero, Fe.map_zero]
    let pI (B : X → Ab.{u}) := PreservesProduct.iso Fe fun x ↦ (Φ x).skyscraperSheaf (B x)
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (pI A) (pI D) (pI Q) (hsq j)
      (hsq p)).symm (se_pi_ab _ _ hfg' fun x ↦ se_pi_ab _ _ (fun _ ↦ cokernel.condition (j x))
        fun _ ↦ { exact := ShortComplex.cokernelSequence_exact (j x), mono_f := hj x })
  have hS : S.ShortExact := let cIso := asIso (ShAdj J Ab.{u}).counit
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (cIso.app PA) (cIso.app PD) (cIso.app PQ)
      (cIso.hom.naturality fP).symm (cIso.hom.naturality gP).symm)
      (hPre.map_of_exact (presheafToSheaf J Ab.{u}))
  let sA x := (Φ x).skyscraperSheafAdjunction (A := Ab.{u}); let ZJ := ZAb H X ρ
  have _ x : Injective (D x) := AddCommGrpCat.injective_of_divisible _
  have _ x := Injective.injective_of_adjoint (sA x) (D x)
  have _ x := (have := hQ x; Injective.injective_of_adjoint (sA x) (Q x))
  have _ : Injective PD := injective_pi _; have _ : Injective PQ := injective_pi _
  cases q with
  | succ m =>
    refine subsingleton_of_forall_eq 0 fun (α : Ext ZJ PA (m + 2)) ↦ ?_
    obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ ZJ hS α (Subsingleton.elim _ _) rfl
    rw [← hβ, Subsingleton.elim β 0, Ext.zero_comp]
  | zero =>
    refine subsingleton_of_forall_eq 0 fun (α : Ext ZJ PA 1) ↦ ?_
    obtain ⟨β, hβ⟩ := Ext.covariant_sequence_exact₁ ZJ hS α (Subsingleton.elim _ _) rfl
    have hlift (x : X) : ∃ d : (Φ x).sheafFiber.obj ZJ ⟶ D x, d ≫ p x =
        ((sA x).homEquiv _ _).symm (Ext.addEquiv₀ β ≫ Pi.π _ x) := by
      let eZ := (Φ x).sheafFiberConstantSheafIso ZU.{u}
      let v := eZ.inv ≫ ((sA x).homEquiv _ _).symm (Ext.addEquiv₀ β ≫ Pi.π _ x)
      obtain ⟨d₀, hd₀⟩ := (AddCommGrpCat.epi_iff_surjective (p x)).mp inferInstance (v.hom ⟨1⟩)
      refine ⟨eZ.hom ≫ AddCommGrpCat.ofHom ⟨⟨fun k : ULift ℤ ↦ k.down • d₀, zero_zsmul d₀⟩,
        fun _ _ ↦ add_zsmul d₀ _ _⟩, (cancel_epi eZ.inv).mp <| by
          rw [← assoc, Iso.inv_hom_id_assoc]
          exact ab_ext fun k ↦ (map_zsmul (p x).hom k.down d₀).trans <| (cA (k.down • ·) hd₀).trans
            <| (map_zsmul v.hom k.down ⟨1⟩).symm.trans (cA v.hom (ULift.ext (by simp)))⟩
    have hβ' : (Ext.mk₀ (Pi.lift fun x ↦ (sA x).homEquiv _ _ (hlift x).choose)).comp
        (Ext.mk₀ gP) (add_zero 0) = β := (Ext.mk₀_comp_mk₀ _ _).trans <| (cA Ext.mk₀ <| Pi.hom_ext _
      _ fun x ↦ by rw [assoc, Pi.map_π, Pi.lift_comp_π_assoc, ← (sA x).homEquiv_naturality_right,
        (hlift x).choose_spec, Equiv.apply_symm_apply]; rfl).trans (Ext.mk₀_homEquiv₀_apply β)
    rw [← hβ, ← hβ', Ext.comp_assoc_of_second_deg_zero _ _ _ rfl, hS.comp_extClass, Ext.comp_zero]
private lemma ss_m2a_inj {n : ℕ} (I : MSh H X ρ n) [Injective I] (q : ℕ) :
    Subsingleton (Sheaf.H ((M2A H X ρ n).obj I) (q + 1)) := by
  let J := ETop H X ρ; let Λ := ZModULift.{u} n; let G := M2A H X ρ n; let Φ := EGP H X ρ
  let U := forget₂ (MMod.{u} n) Ab.{u}; let A x := U.obj ((Φ x).sheafFiber.obj I)
  have : HasLimitsOfShape (Discrete X) Ab.{u} := AddCommGrpCat.hasLimitsOfShape
  have := hasLim_disc_pre (ρ := ρ); have := hasLim_disc_ab (ρ := ρ)
  let PA : AbSh H X ρ := ∏ᶜ fun x : X ↦ (Φ x).skyscraperSheaf (A := Ab.{u}) (A x)
  have hPA : Subsingleton (Sheaf.H PA (q + 1)) := ss_sky_pi (ρ := ρ) A q
  let PM : MSh H X ρ n := ∏ᶜ fun x : X ↦ (Φ x).skyscraperSheaf ((Φ x).sheafFiber.obj I)
  let ι : I ⟶ PM := Pi.lift fun x ↦ ((Φ x).skyscraperSheafAdjunction.homEquiv I _) (𝟙 _)
  have : Mono ι := mono_godement_equivModSheaf H X ρ Λ (fun x ↦ (Φ x).sheafFiber.obj I) fun _ ↦ 𝟙 _
  let r : PM ⟶ I := Injective.factorThru (𝟙 I) ι; have hιr := Injective.comp_factorThru (𝟙 I) ι
  have : PreservesLimitsOfSize.{u, u + 1} U := preservesLimits_forget₂_mod_ab Λ
  have : PreservesLimitsOfShape (Discrete X) G :=
    have : PreservesLimitsOfShape (Discrete X) (G ⋙ S2P J Ab.{u}) :=
      preservesLimitsOfShape_of_natIso (modToAb_S2P_iso H X ρ n)
    preservesLimitsOfShape_of_reflects_of_preserves G (S2P J Ab.{u})
  let ePM : G.obj PM ≅ PA := PreservesProduct.iso G _ ≪≫ Pi.mapIso fun x ↦ ObjectProperty.isoMk
    (Presheaf.IsSheaf J) (NatIso.ofComponents (fun _ ↦ PreservesProduct.iso U _) fun {V W} ψ ↦
      Pi.hom_ext _ _ fun v ↦ by
        let pI := (Φ x).sheafFiber.obj I; let fm := (Φ x).fiber.map ψ.unop
        change (U.map (Pi.lift fun w ↦ Pi.π (fun _ ↦ pI) (fm w)) ≫ (PreservesProduct.iso U _).hom) ≫
          Pi.π _ v = ((PreservesProduct.iso U _).hom ≫ Pi.lift fun w ↦ Pi.π (fun _ ↦ A x) (fm w)) ≫
            Pi.π _ v
        rw [assoc, PreservesProduct.iso_hom, piComparison_comp_π, assoc, show Pi.lift (fun w ↦ Pi.π
          (fun _ ↦ A x) (fm w)) ≫ Pi.π _ v = Pi.π (fun _ ↦ A x) (fm v) from limit.lift_π (Fan.mk _
          _) (.mk v), ← U.map_comp, show Pi.lift (fun w ↦ Pi.π (fun _ ↦ pI) (fm w)) ≫ Pi.π _ v =
          Pi.π (fun _ ↦ pI) (fm v) from limit.lift_π (Fan.mk _ _) (.mk v), PreservesProduct.iso_hom,
          piComparison_comp_π])
  refine subsingleton_of_forall_eq 0 fun α ↦ ((Sheaf.H.map_comp_apply (G.map ι ≫ ePM.hom) (ePM.inv ≫
    G.map r) α).symm.trans <| by rw [assoc, Iso.hom_inv_id_assoc, ← G.map_comp, hιr, G.map_id,
      Sheaf.H.map_id_apply]).symm.trans ((cA _ (hPA.elim _ 0)).trans (map_zero _))
/-- **Equivariant `Sheaf.H`–`Ext` Equivalence**: `Ext^q_{ESh}(𝟙_, F) ≃+ Sheaf.H (U_n F) q`. -/
@[expose] def equivModToAbEquiv {n : ℕ} (F : EquivModSheaf H X ρ (ZModULift.{u} n)) (q : ℕ) :
    Ext (𝟙_ (EquivModSheaf H X ρ (ZModULift.{u} n))) F q ≃+
      Sheaf.H ((equivModToAbFunctor H X ρ n).obj F) q :=
  AddEquiv.ofBijective (equivModToAbHom F q) <| by induction q generalizing F with
  | zero => exact m2aHom_zero F
  | succ q ih =>
    let I := Injective.under F; let ι := Injective.ι F; let S := ShortComplex.cokernelSequence ι
    have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.cokernelSequence_exact ι)
    let G := M2A H X ρ n; have hG := hS.map_of_exact G; have hI₂ := ss_m2a_inj I q
    have hI₁ : Subsingleton (Ext (𝟙_ _) S.X₂ (q + 1)) := Ext.subsingleton_of_injective _ _ _
    have hc {A B : MSh H X ρ n} {p r s} (α : Ext (𝟙_ _) A p) (β : Ext A B r) (h : p + r = s) :
      equivModToAbHom B s (α.comp β h) = (equivModToAbHom A p α).comp (β.mapExactFunctor G) h := by
      change (Ext.mk₀ _).comp ((α.comp β h).mapExactFunctor G) (zero_add s) = _
      rw [Ext.mapExactFunctor_comp, ← Ext.comp_assoc (Ext.mk₀ _) _ _ (zero_add p) h (by omega)]; rfl
    have h2 (α : Ext _ _ q) := (hc α hS.extClass rfl).trans (by rw [Ext.mapExactFunctor_extClass])
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (hI₁.elim _ _) rfl
      obtain ⟨y₂, hy₂⟩ := Ext.covariant_sequence_exact₃ _ hG _ rfl ((h2 x₃).symm.trans hx)
      obtain ⟨x₂, rfl⟩ := (ih S.X₂).2 y₂
      have hx := (ih S.X₃).1 ((hc x₂ (Ext.mk₀ S.g) (add_zero q)).trans <| by
        rw [Ext.mapExactFunctor_mk₀]; exact hy₂)
      rw [← hx, Ext.comp_assoc_of_second_deg_zero _ _ _ rfl, hS.comp_extClass, Ext.comp_zero]; rfl
    · obtain ⟨y₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ hG y (hI₂.elim _ _) rfl
      obtain ⟨x₃, rfl⟩ := (ih S.X₃).2 y₃; exact ⟨x₃.comp hS.extClass rfl, h2 x₃⟩
end ModToAbImpl
/-- Canonical isomorphism `U_n(muModEquivSheaf n) ≅ muEquivEtaleSheaf n`. -/
@[expose] def muModToAbIso (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) (n : ℕ) :
    (equivModToAbFunctor H X ρ n).obj (muModEquivSheaf H X ρ n) ≅ muEquivEtaleSheaf H X ρ n :=
  ObjectProperty.isoMk (Presheaf.IsSheaf (equivEtaleTopology H X ρ))
    (NatIso.ofComponents (fun V ↦ (Iso.refl _ :
      ((equivModToAbFunctor H X ρ n).obj (muModEquivSheaf H X ρ n)).obj.obj V ≅ _))
      fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))
/-- Canonical equivalence `EquivTateCohom H X ρ n q 1 ≃+ Sheaf.H (muEquivEtaleSheaf H X ρ n) q`. -/
@[expose] def equivTateOneToAbEquiv (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)
    (n q : ℕ) : EquivTateCohom H X ρ n q 1 ≃+ Sheaf.H (muEquivEtaleSheaf H X ρ n) q :=
  let G := equivModToAbFunctor H X ρ n
  (equivModToAbEquiv (tateTwistEquivSheaf H X ρ n 1) q).trans <| AddEquiv.mk
    { toFun := Sheaf.H.map (G.map (λ_ _).hom ≫ (muModToAbIso ..).hom) q
      invFun := Sheaf.H.map ((muModToAbIso ..).inv ≫ G.map (λ_ _).inv) q
      left_inv := fun _ ↦ by rw [← Sheaf.H.map_comp_apply, assoc, Iso.hom_inv_id_assoc,
        ← G.map_comp, Iso.hom_inv_id, G.map_id, Sheaf.H.map_id_apply]
      right_inv := fun _ ↦ by rw [← Sheaf.H.map_comp_apply, assoc, ← G.map_comp_assoc,
        Iso.inv_hom_id, G.map_id, id_comp, Iso.inv_hom_id, Sheaf.H.map_id_apply] } (map_add _)
private abbrev ET1 := @equivTateOneToAbEquiv
private abbrev lift1 {H} [Group H] {X : Scheme.{u}} {ρ : H →* Aut X} {n : ℕ} (hn : IsUnit (n :
    Γ(X, ⊤))) (z : Sheaf.H (muEquivEtaleSheaf H X ρ n) 2) := ETO H X ρ n hn 1 ((ET1 ..).symm z)
private lemma et1_map {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X Y : Scheme.{u}} {ρX : H₁ →* Aut X}
    {ρY : H₂ →* Aut Y} {n q : ℕ} (ΦM : MSh H₂ Y ρY n ⥤ MSh H₁ X ρX n) [ΦM.Additive]
    [ΦM.OplaxMonoidal] [IsIso (η ΦM)] [PreservesFiniteLimits ΦM] [PreservesFiniteColimits ΦM] (ΦA :
    AbSh H₂ Y ρY ⥤ AbSh H₁ X ρX) [ΦA.Additive] [PreservesFiniteLimits ΦA]
    [PreservesFiniteColimits ΦA] (cA : ZAb H₁ X ρX ⟶ ΦA.obj (ZAb H₂ Y ρY)) (τ : M2A H₂ Y ρY n ⋙ ΦA
    ⟶ ΦM ⋙ M2A H₁ X ρX n) (φM : ΦM.obj (RSh H₂ Y ρY n) ⟶ RSh H₁ X ρX n) (φA : ΦA.obj
    (muEquivEtaleSheaf H₂ Y ρY n) ⟶ muEquivEtaleSheaf H₁ X ρX n) (hU : cA ≫ ΦA.map
    (equivModToAbUnit H₂ Y ρY n) ≫ τ.app (𝟙_ _) = equivModToAbUnit H₁ X ρX n ≫ (M2A H₁ X ρX n).map
    (inv (η ΦM))) (hM : τ.app (RSh H₂ Y ρY n) ≫ (M2A H₁ X ρX n).map φM ≫ (muModToAbIso H₁ X ρX
    n).hom = ΦA.map (muModToAbIso H₂ Y ρY n).hom ≫ φA) (α : EquivTateCohom H₂ Y ρY n q 1) :
    ET1 H₁ X ρX n q (equivTateMap ΦM φM q 1 α) = Sheaf.H.map φA q (Sheaf.H.pullback ΦA cA _ q (ET1
      H₂ Y ρY n q α)) := by
  let GX := M2A H₁ X ρX n; let GY := M2A H₂ Y ρY n; let uX := equivModToAbUnit H₁ X ρX n
  let uY := equivModToAbUnit H₂ Y ρY n; let iX := (muModToAbIso H₁ X ρX n).hom; let z := zero_add q
  let iY := (muModToAbIso H₂ Y ρY n).hom; let tt1 := ttt ΦM φM 1; let a := add_zero q
  have ht1 : tt1 ≫ (λ_ (RSh H₁ X ρX n)).hom = ΦM.map (λ_ (RSh H₂ Y ρY n)).hom ≫ φM := by
    change δ ΦM (𝟙_ _) (RSh H₂ Y ρY n) ≫ (η ΦM ⊗ₘ φM) ≫ (λ_ _).hom = _
    rw [tensorHom_def, assoc, leftUnitor_naturality, ← assoc (δ ΦM ..), ← assoc]
    refine congrArg (· ≫ φM) <| (cancel_epi (ΦM.map (λ_ _).inv)).mp ?_; rw [← assoc,
      ← oplax_left_unitality ΦM, Iso.inv_hom_id, ← ΦM.map_comp, Iso.inv_hom_id, ΦM.map_id]
  change Sheaf.H.map (GX.map (λ_ _).hom ≫ iX) q (equivModToAbHom _ q _) = Sheaf.H.map φA q
    (Sheaf.H.pullback ΦA cA _ q (Sheaf.H.map (GY.map (λ_ _).hom ≫ iY) q (equivModToAbHom _ q α)))
  rw [Sheaf.H.pullback_naturality, ← Sheaf.H.map_comp_apply, Sheaf.H.map_apply, Sheaf.H.map_apply,
    Sheaf.H.pullback_apply]
  let eX := Ext.mk₀ uX; let eA := Ext.mk₀ cA; let eY := Ext.mk₀ (ΦA.map uY)
  let eT := Ext.mk₀ (τ.app (TSh H₂ Y ρY n 1)); let ett := Ext.mk₀ (GX.map tt1)
  change (eX.comp ((((Ext.mk₀ (inv (η ΦM))).comp (α.mapExactFunctor ΦM) z).comp (Ext.mk₀ tt1)
    a).mapExactFunctor GX) z).comp (Ext.mk₀ (GX.map (λ_ _).hom ≫ iX)) a = (eA.comp (((Ext.mk₀
    uY).comp (α.mapExactFunctor GY) z).mapExactFunctor ΦA) z).comp (Ext.mk₀ (ΦA.map (GY.map
    (λ_ _).hom ≫ iY) ≫ φA)) a
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc eX _ ett z a z, Ext.comp_assoc_of_third_deg_zero _ ett, Ext.mk₀_comp_mk₀,
    ← assoc, ← GX.map_comp, ht1, GX.map_comp, assoc, ← Ext.comp_assoc eX (Ext.mk₀ (GX.map (inv
    (η ΦM)))) _ (zero_add 0) z z, Ext.mk₀_comp_mk₀, ← hU, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc eA _ _ (zero_add 0) z z, Ext.comp_assoc eY (Ext.mk₀ (τ.app (𝟙_ _))) _
      (zero_add 0) z z, ← Ext.comp_mapExactFunctor α ΦM GX,
    ← Ext.mapExactFunctor_comp_mk₀_natTransApp α τ, Ext.comp_mapExactFunctor α GY ΦA,
    ← Ext.comp_assoc eY _ eT z a z, ← Ext.comp_assoc eA _ eT z a z,
    Ext.comp_assoc_of_third_deg_zero _ eT, Ext.mk₀_comp_mk₀, ← assoc (τ.app _),
    show τ.app (TSh H₂ Y ρY n 1) ≫ GX.map (ΦM.map (λ_ _).hom) = ΦA.map (GY.map (λ_ _).hom) ≫
      τ.app (RSh H₂ Y ρY n) from (τ.naturality _).symm, assoc, hM, ΦA.map_comp, assoc]
/-- Compatibility of `equivTateOneToAbEquiv` with group restriction `φ : H₁ →* H₂`. -/
theorem equivTateOneToAbEquiv_restrict {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (n q : ℕ) (α : EquivTateCohom H₂ X ρ n q 1) :
    equivTateOneToAbEquiv H₁ X (ρ.comp φ) n q (equivTateMap
      (equivSheafRestrict ρ φ (ModuleCat.{u} (ZModULift.{u} n))) (muModRestrictIso ρ φ n).hom q 1 α)
      = equivMuRestrict ρ φ n q (equivTateOneToAbEquiv H₂ X ρ n q α) := by
  let Λ := ZModULift.{u} n; let RMod := equivSheafRestrict ρ φ (MMod.{u} n)
  let cR := equivConstRestrict ρ φ ZU.{u}; let RAb := equivSheafRestrict ρ φ Ab.{u}
  let u := restrictActionFunctor ρ φ; let adj₁ := ShAdj (ETop H₁ X (ρ.comp φ)) Ab.{u}
  let τ : M2A H₂ X ρ n ⋙ RAb ⟶ RMod ⋙ M2A H₁ X (ρ.comp φ) n :=
    ⟨fun _ ↦ ⟨⟨fun _ ↦ 𝟙 _, fun {_ _} _ ↦ (comp_id _).trans (id_comp _).symm⟩⟩,
      fun {_ _} _ ↦ sh_ext fun _ ↦ (comp_id _).trans (id_comp _).symm⟩
  refine et1_map RMod RAb cR τ (muModRestrictIso ρ φ n).hom (equivMuRestrictIso ρ φ n).hom ?_
    (sh_ext fun _ ↦ rfl) α
  let u₁ := equivModToAbUnit H₁ X (ρ.comp φ) n; let u₂ := equivModToAbUnit H₂ X ρ n
  rw [show inv (η RMod) = ε RMod from IsIso.inv_eq_of_hom_inv_id (η_ε RMod)]
  refine (adj₁.homEquiv _ _).injective <| NatTrans.ext <| funext fun V ↦ ab_ext fun k ↦ ?_
  let G₁ := M2A H₁ X (ρ.comp φ) n; let cZ := Cst H₁ X (ρ.comp φ)
  let evk (σ : cZ ⟶ (G₁.obj (RMod.obj (𝟙_ _))).obj) := (σ.app V).hom k
  have hL := cA evk (adj₁.homEquiv_naturality_right cR (RAb.map u₂ ≫ τ.app (𝟙_ _)))
  have hR := cA evk (adj₁.homEquiv_naturality_right u₁ (G₁.map (ε RMod)))
  have hR0 : ((adj₁.homEquiv _ _) cR).app V = (toSheafify (ETop H₂ X ρ) ((Functor.const _).obj
      _)).app (op (u.obj V.unop)) := cA (fun σ : cZ ⟶ (RAb.obj (ZAb H₂ X ρ)).obj ↦ σ.app V)
    ((adj₁.homEquiv cZ (RAb.obj (ZAb H₂ X ρ))).apply_symm_apply _)
  have hε := cA (fun σ : ModuleCat.of Λ Λ ⟶ _ ↦ σ.hom (k.down : Λ))
    (NatTrans.congr_app (equivPushforward_ε_hom Λ u) V); refine hL.trans (Eq.trans ?_ hR.symm)
  change (u₂.hom.app (op (u.obj V.unop))).hom (((adj₁.homEquiv _ _ cR).app V).hom k) =
    ((ε RMod).hom.app V).hom (((adj₁.homEquiv _ _ u₁).app V).hom k)
  rw [hR0, m2aUnit_he n V k]; exact (m2aUnit_he n (op (u.obj V.unop)) k).trans hε.symm
/-- Compatibility of `equivTateOneToAbEquiv` with equivariant scheme pullback `f : X ⟶ Y`. -/
theorem equivTateOneToAbEquiv_pullback {H : Type u} [Group H] {X Y : Scheme.{u}}
    {ρX : H →* Aut X} {ρY : H →* Aut Y} (f : X ⟶ Y)
    (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n q : ℕ)
    (α : EquivTateCohom H Y ρY n q 1) :
    equivTateOneToAbEquiv H X ρX n q (equivTateMap
      ((equivBaseChangeFunctor f hρ).sheafPullback (ModuleCat.{u} (ZModULift.{u} n))
        (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)) (muModPullbackHom f hρ n) q 1 α) =
      equivMuPullback f hρ n q (equivTateOneToAbEquiv H Y ρY n q α) := by
  let Λ := ZModULift.{u} n; let M := MMod.{u} n; let u := EBC f hρ; let JY := ETop H Y ρY
  let JX := ETop H X ρX; let U := forget₂ M Ab.{u}; let pbM := u.sheafPullback M JY JX
  let pfM := u.sheafPushforwardContinuous M JY JX; let adjM := u.sheafAdjunctionContinuous M JY JX
  let pbA := u.sheafPullback Ab.{u} JY JX; let adjA := u.sheafAdjunctionContinuous Ab.{u} JY JX
  let GY := M2A H Y ρY n; let GX := M2A H X ρX n; let uY := equivModToAbUnit H Y ρY n
  let pbH := muModPullbackHom f hρ n
  let τ0 F := (adjA.homEquiv (GY.obj F) (GX.obj (pbM.obj F))).symm (GY.map (adjM.unit.app F))
  have hτ0 (F) : adjA.homEquiv (GY.obj F) (GX.obj (pbM.obj F)) (τ0 F) = GY.map (adjM.unit.app F) :=
    Equiv.apply_symm_apply _ _
  let τ : GY ⋙ pbA ⟶ pbM ⋙ GX := ⟨τ0, fun {F₁ F₂} g ↦ (adjA.homEquiv _ _).injective <| by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    rw [adjA.homEquiv_naturality_left, adjA.homEquiv_naturality_right, hτ0 F₂, hτ0 F₁]
    exact (GY.map_comp g (adjM.unit.app F₂)).symm.trans <| (cA GY.map (adjM.unit.naturality
      g)).trans (GY.map_comp (adjM.unit.app F₁) (pfM.map (pbM.map g)))⟩
  let cIso := u.sheafPullbackConstantSheafIso Ab.{u} JY JX ZU.{u}
  refine et1_map pbM pbA cIso.inv τ pbH (equivMuPullbackHom f hρ n) ?_ ?_ α
  · rw [← cancel_epi cIso.hom, Iso.hom_inv_id_assoc, ← cancel_mono (GX.map (η pbM)), assoc, assoc,
      assoc, ← GX.map_comp, IsIso.inv_hom_id, GX.map_id, comp_id]
    let adjJY := ShAdj JY Ab.{u}; apply ((adjJY.comp adjA).homEquiv _ _).injective
    rw [u.sheafPullbackConstantSheafIso_hom, u.homEquiv_sheafPullbackConstantSheafHom_comp]
    change (adjJY.homEquiv _ _) ((adjA.homEquiv _ _) (pbA.map uY ≫ τ0 (𝟙_ _) ≫ GX.map (η pbM))) = _
    rw [adjA.homEquiv_naturality_left, adjA.homEquiv_naturality_right, hτ0 (𝟙_ _)]
    change (adjJY.homEquiv _ _) (uY ≫ GY.map (adjM.unit.app (𝟙_ _) ≫ pfM.map (η pbM))) = _
    rw [Adjunction.unit_app_unit_comp_map_η (adj := adjM), adjJY.homEquiv_naturality_right]
    dsimp only [uY]; rw [equivModToAbUnit, equivModToAbUnit, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    change _ ≫ Functor.whiskerRight (ε (S2P JY M)) U ≫ Functor.whiskerRight (ε pfM).hom U = _
    rw [← Functor.whiskerRight_comp, equivPushforward_ε_hom Λ u]; ext _; rfl
  · exact (adjA.homEquiv _ _).injective <| by
      change adjA.homEquiv _ _ (τ0 _ ≫ GX.map pbH ≫ _) = _
      rw [adjA.homEquiv_naturality_right (τ0 _), adjA.homEquiv_naturality_left, hτ0 _,
        show adjA.homEquiv _ _ (equivMuPullbackHom f hρ n) = equivMuPushforward f hρ n from
          Equiv.apply_symm_apply _ _, Functor.map_comp]
      exact (assoc ..).symm.trans <| (cA (· ≫ _) ((GY.map_comp (adjM.unit.app _) (pfM.map
        pbH)).symm.trans <| cA GY.map ((adjM.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply
        _ _)))).trans <| sh_ext fun _ ↦ ab_ext fun _ ↦ rfl
private lemma etPb1 {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →* Aut X} {ρY : H →* Aut Y}
    (f : X ⟶ Y) (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) (n : ℕ) (hnY hnX) (x :
    Sheaf.H (muEquivEtaleSheaf H Y ρY n) 2) : ETP f hρ n hnY hnX (lift1 hnY x) = lift1 hnX
    (equivMuPullback f hρ n 2 x) :=
  (equivEvenTateMap_of _ _ hnY hnX 1 _).trans <| cA (ETO H X ρX n hnX 1) <| (ET1 H X ρX n
    2).injective <| (equivTateOneToAbEquiv_pullback f hρ n 2 _).trans <| (cA _ ((ET1 H Y ρY n
      2).apply_symm_apply x)).trans ((ET1 H X ρX n 2).apply_symm_apply _).symm
private lemma etRes1 {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}} (ρ : H₂ →* Aut X) (φ :
    H₁ →* H₂) (n : ℕ) (hn) (x : Sheaf.H (muEquivEtaleSheaf H₂ X ρ n) 2) :
    equivEvenTateRestrict ρ φ n hn (lift1 hn x) = lift1 hn (equivMuRestrict ρ φ n 2 x) :=
  (equivEvenTateMap_of _ _ hn hn 1 _).trans <| cA (ETO H₁ X (ρ.comp φ) n hn 1) <| (ET1 H₁ X
    (ρ.comp φ) n 2).injective <| (equivTateOneToAbEquiv_restrict ρ φ n 2 _).trans <| (cA _ ((ET1 H₂
      X ρ n 2).apply_symm_apply x)).trans ((ET1 H₁ X (ρ.comp φ) n 2).apply_symm_apply _).symm
/-- Degree-`1` equivariant pullback compatibility between `EquivEvenTateRing` and `Sheaf.H`. -/
theorem equivEvenTatePullback_deg1 {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →* Aut X}
    {ρY : H →* Aut Y} (f : X ⟶ Y) (hρ : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤)))
    (x : Sheaf.H (muEquivEtaleSheaf H Y ρY n) 2) :
    equivEvenTatePullback f hρ n hnY hnX
      (equivEvenTateOf H Y ρY n hnY 1 ((equivTateOneToAbEquiv H Y ρY n 2).symm x)) =
      equivEvenTateOf H X ρX n hnX 1
        ((equivTateOneToAbEquiv H X ρX n 2).symm (equivMuPullback f hρ n 2 x)) :=
  etPb1 f hρ n hnY hnX x
/-- Degree-`1` group-restriction compatibility between `EquivEvenTateRing` and `Sheaf.H`. -/
theorem equivEvenTateRestrict_deg1 {H₁ H₂ : Type u} [Group H₁] [Group H₂] {X : Scheme.{u}}
    (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (x : Sheaf.H (muEquivEtaleSheaf H₂ X ρ n) 2) :
    equivEvenTateRestrict ρ φ n hn
      (equivEvenTateOf H₂ X ρ n hn 1 ((equivTateOneToAbEquiv H₂ X ρ n 2).symm x)) =
      equivEvenTateOf H₁ X (ρ.comp φ) n hn 1
        ((equivTateOneToAbEquiv H₁ X (ρ.comp φ) n 2).symm (equivMuRestrict ρ φ n 2 x)) :=
  etRes1 ρ φ n hn x
section FirstChernBridge
variable (R : Type u) [CommRing R]
/-- Equivariant first Chern class `ξ ∈ EquivTateCohom (GL_N R) ℙ^{N-1}_R n 2 1`. -/
@[expose] def equivFirstChernMod (N n : ℕ) (hnP : IsUnit (n : Γ(mvProjSpace R N, ⊤))) :
    EquivTateCohom (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n 2 1 :=
  (equivTateOneToAbEquiv _ _ _ n 2).symm (equivFirstChern R N n hnP)
/-- Unfolding formula for `equivFirstChernMod`. -/
theorem equivFirstChernMod_eq (N n : ℕ) (hnP : IsUnit (n : Γ(mvProjSpace R N, ⊤))) :
    equivFirstChernMod R N n hnP =
      (equivTateOneToAbEquiv (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n 2).symm
        (equivFirstChern R N n hnP) :=
  rfl
/-- Equivariant first Chern class `ξ ∈ EquivEvenTateRing (GL_N R) ℙ^{N-1}_R n` in deg `(2,1)`. -/
@[expose] def equivFirstChernRing (N n : ℕ) (hnP : IsUnit (n : Γ(mvProjSpace R N, ⊤))) :
    EquivEvenTateRing (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n hnP :=
  equivEvenTateOf _ _ _ n hnP 1 (equivFirstChernMod R N n hnP)
/-- Unfolding formula for `equivFirstChernRing`. -/
theorem equivFirstChernRing_eq (N n : ℕ) (hnP : IsUnit (n : Γ(mvProjSpace R N, ⊤))) :
    equivFirstChernRing R N n hnP =
      equivEvenTateOf (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n hnP 1
        ((equivTateOneToAbEquiv (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n 2).symm
          (equivFirstChern R N n hnP)) :=
  rfl
/-- Equivariant character Chern class `c_1^{eq}(χ_i) ∈ EquivTateCohom T_N(R) (Spec R) n 2 1`. -/
@[expose] def equivFirstChernCharMod (N : ℕ) (i : Fin N) (n : ℕ)
    (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) :
    EquivTateCohom (DiagTorus R N) (Spec (.of R)) 1 n 2 1 :=
  (equivTateOneToAbEquiv _ _ _ n 2).symm (equivFirstChernChar R N i n hnS)
/-- Equivariant character Chern class `c_1^{eq}(χ_i) ∈ EquivEvenTateRing T_N(R) (Spec R) n`. -/
@[expose] def equivFirstChernCharRing (N : ℕ) (i : Fin N) (n : ℕ)
    (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) :
    EquivEvenTateRing (DiagTorus R N) (Spec (.of R)) 1 n hnS :=
  equivEvenTateOf _ _ _ n hnS 1 (equivFirstChernCharMod R N i n hnS)
/-- **Torus Coordinate Normalization in `EquivEvenTateRing`**: `e_i^*(ξ|_{T_N}) = c_1^{eq}(χ_i)`. -/
theorem equivEvenTatePullback_coordSection_equivFirstChernRing (N : ℕ) (i : Fin N) (n : ℕ) (hnP :
    IsUnit (n : Γ(mvProjSpace R N, ⊤))) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) :
    equivEvenTatePullback (coordSection R N i) (coordSection_equivariant R N i) n hnP hnS
      (equivEvenTateRestrict (glMvProjAction R N) (diagTorusToGL R N) n hnP (equivFirstChernRing R N
        n hnP)) = equivFirstChernCharRing R N i n hnS :=
  (cA _ (etRes1 (glMvProjAction R N) (diagTorusToGL R N) n hnP _)).trans <|
    (etPb1 (coordSection R N i) (coordSection_equivariant R N i) n hnP hnS _).trans <|
      cA (lift1 hnS) (equivMuPullback_coordSection_equivFirstChern R N i n hnP hnS)
/-- **Basic-Open Pullback of `ξ|_{T_N}`**: if `g` lands in `D_+(X_i)`, `g^*(ξ) = (g ≫ π)^*(χ_i)`. -/
theorem equivEvenTatePullback_of_preimage_basicOpen_eq_top {X : Scheme.{u}} {N : ℕ} {ρX : DiagTorus
    R N →* Aut X} (i : Fin N) (g : X ⟶ mvProjSpace R N) (hg : ∀ t, (ρX t).asIso.hom ≫ g = g ≫
    ((glMvProjAction R N).comp (diagTorusToGL R N) t).asIso.hom) (hp' : ∀ t, (ρX t).asIso.hom ≫ (g ≫
    mvProjToSpec R N) = (g ≫ mvProjToSpec R N) ≫ ((1 : DiagTorus R N →* Aut (Spec (.of R)))
    t).asIso.hom) (hpre : g ⁻¹ᵁ mvProjBasicOpen R N i = ⊤) (n : ℕ) (hnP : IsUnit (n : Γ(mvProjSpace
    R N, ⊤))) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    equivEvenTatePullback g hg n hnP hnX (equivEvenTateRestrict (glMvProjAction R N) (diagTorusToGL
    R N) n hnP (equivFirstChernRing R N n hnP)) = equivEvenTatePullback (g ≫ mvProjToSpec R N) hp' n
    hnS hnX (equivFirstChernCharRing R N i n hnS) :=
  (cA _ (etRes1 (glMvProjAction R N) (diagTorusToGL R N) n hnP _)).trans <|
    (etPb1 g hg n hnP hnX _).trans <| (cA (lift1 hnX) (equivMuPullback_of_preimage_basicOpen_eq_top
      R i g hg hp' hpre n hnP hnS hnX)).trans (etPb1 (g ≫ mvProjToSpec R N) hp' n hnS hnX _).symm
/-- **Block-Diagonal Linear Subspace Functoriality in `EquivEvenTateRing`**. -/
theorem equivEvenTatePullback_linearSubspaceLeft_equivFirstChernRing (N₁ N₂ n : ℕ) (hn12 : IsUnit
    (n : Γ(mvProjSpace R (N₁ + N₂), ⊤))) (hn1 : IsUnit (n : Γ(mvProjSpace R N₁, ⊤))) :
    equivEvenTatePullback (linearSubspaceLeft R N₁ N₂) (linearSubspaceLeft_equivariant R N₁ N₂) n
    hn12 hn1 (equivEvenTateRestrict (glMvProjAction R (N₁ + N₂)) (blockDiagGL R N₁ N₂) n hn12
    (equivFirstChernRing R (N₁ + N₂) n hn12)) = equivEvenTateRestrict (glMvProjAction R N₁)
    (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) n hn1 (equivFirstChernRing R N₁ n hn1) := by
  rw [equivFirstChernRing, equivFirstChernRing, equivFirstChernMod, equivFirstChernMod,
    etRes1 (glMvProjAction R (N₁ + N₂)) (blockDiagGL R N₁ N₂) n hn12,
    etPb1 (linearSubspaceLeft R N₁ N₂) (linearSubspaceLeft_equivariant R N₁ N₂) n hn12 hn1,
    equivMuPullback_linearSubspaceLeft_equivFirstChern,
    ← etRes1 (glMvProjAction R N₁) (MonoidHom.fst (GL (Fin N₁) R) (GL (Fin N₂) R)) n hn1]
/-- **Arbitrary Base Change Functoriality in `EquivEvenTateRing`**. -/
theorem equivEvenTatePullback_mvProjBaseChange_equivFirstChernRing {R' : Type u} [CommRing R'] (φ :
    R →+* R') (N n : ℕ) (hnR : IsUnit (n : Γ(mvProjSpace R N, ⊤))) (hnR' : IsUnit (n : Γ(mvProjSpace
    R' N, ⊤))) : equivEvenTatePullback (mvProjBaseChange R φ N) (mvProjBaseChange_equivariant R φ N)
    n hnR hnR' (equivFirstChernRing R N n hnR) = equivEvenTateRestrict (glMvProjAction R' N)
    (glMapRingHom R φ N) n hnR' (equivFirstChernRing R' N n hnR') :=
  (etPb1 (mvProjBaseChange R φ N) (mvProjBaseChange_equivariant R φ N) n hnR hnR' _).trans <|
    (cA (lift1 hnR') (equivMuPullback_mvProjBaseChange_equivFirstChern R φ N n hnR hnR')).trans
      (etRes1 (glMvProjAction R' N) (glMapRingHom R φ N) n hnR' _).symm
end FirstChernBridge
/-! ### 2. Equivariant Leray–Hirsch Decomposition, `E_2`-Degeneration, and Chern Classes -/
/-- Pullback along `𝟙 X` is the identity ring homomorphism on `EquivEvenTateRing`. -/
theorem equivEvenTatePullback_id {H : Type u} [Group H] {X : Scheme.{u}} {ρX : H →* Aut X}
    (hρ : ∀ h, (ρX h).asIso.hom ≫ 𝟙 X = 𝟙 X ≫ (ρX h).asIso.hom :=
      fun _ ↦ (comp_id _).trans (id_comp _).symm) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    equivEvenTatePullback (𝟙 X) hρ n hn hn = RingHom.id _ := by
  let Λ := ZModULift.{u} n; let M := MMod.{u} n; let u := EBC (𝟙 X) hρ; let JX := ETop H X ρX
  let adj := u.sheafAdjunctionContinuous M JX JX; let pf := u.sheafPushforwardContinuous M JX JX
  let h1 : (ρX 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl
  let pb1 := muModPullbackHom (𝟙 X) hρ n
  let eS : 𝟭 (ESite H X ρX) ≅ u := NatIso.ofComponents (fun V ↦
    { hom := ⟨1, pullback.lift (𝟙 _) V.toEtale.hom ((id_comp _).trans (comp_id _).symm),
        (cA (V.toEtale.hom ≫ ·) h1).trans <| (comp_id _).trans (pullback.lift_snd ..).symm⟩
      inv := ⟨1, pullback.fst V.toEtale.hom (𝟙 X), (cA (pullback.snd _ (𝟙 X) ≫ ·) h1).trans <|
        (comp_id _).trans (pullback.condition.trans (comp_id _)).symm⟩
      hom_inv_id := EquivEtaleHom.hom_ext _ _ _ (mul_one 1) (pullback.lift_fst _ _ _)
      inv_hom_id := EquivEtaleHom.hom_ext _ _ _ (mul_one 1) <| pullback.hom_ext
        ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst ..)).trans <| (comp_id _).trans
          (id_comp _).symm)
        ((assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_snd ..)).trans <| pullback.condition.trans
          <| (comp_id _).trans (id_comp _).symm) }) fun {V W} ψ ↦
    EquivEtaleHom.hom_ext _ _ _ ((one_mul ψ.groupElem).trans (mul_one _).symm) <| pullback.hom_ext
      (sq1 (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) ((comp_id _).trans (id_comp _).symm)
        (pullback.lift_fst _ _ _))
      (sq1 (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ψ.w.symm (pullback.lift_snd _ _ _))
  let ePF : 𝟭 _ ⋙ 𝟭 _ ≅ pf ⋙ 𝟭 _ := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
    (siteCompIso eS F)) fun g' ↦ sh_ext fun V ↦ (g'.hom.naturality (eS.inv.app V.unop).op).symm
  have hM := isMonoidal_of_siteIso Λ eS (𝟭 _ ⋙ 𝟭 _) (pf ⋙ 𝟭 _) (fun _ ↦ Iso.refl _)
    (fun _ ↦ Iso.refl _) (by apply NatTrans.ext; funext _; simp)
    (by rw [show ε (pf ⋙ 𝟭 _) = ε pf from id_comp _]
        exact (cA (ε (S2P JX M) ≫ ·) (comp_id _)).trans (equivPushforward_ε_hom Λ u))
    (fun _ _ ↦ by apply NatTrans.ext; funext _; simp; rfl) (fun A B ↦ by
      rw [show μ (pf ⋙ 𝟭 _) A B = μ pf A B from id_comp _]
      exact pf_μ_eq (equivPushforward_μ_hom Λ u A B)) ePF fun _ _ ↦ (id_comp _).trans (comp_id _)
  have hEq := etm_mate hn hn Adjunction.id adj ePF hM.1 hM.2 (𝟙 _) pb1 <| by
    change adj.unit.app _ ≫ ePF.inv.app _ ≫ (𝟭 _ ⋙ 𝟭 _).map pb1 = 𝟙 _
    rw [← ePF.inv.naturality, ← assoc]; change (adj.unit.app _ ≫ pf.map pb1) ≫ ePF.inv.app _ = 𝟙 _
    rw [show adj.unit.app _ ≫ pf.map pb1 = muModPushforward (𝟙 X) hρ n from
      (adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)]
    apply ObjectProperty.hom_ext; ext V u'; exact cA Additive.ofMul <| Subtype.ext <| Units.ext <|
      cA (fun φ : Γ(V.unop.toEtale.left, ⊤) ⟶ _ ↦ φ.hom u'.toMul.1.val) <|
        (Scheme.Hom.comp_appTop (eS.hom.app V.unop).left (pullback.fst V.unop.toEtale.hom _)).symm
          |>.trans <| (cA Scheme.Hom.appTop (pullback.lift_fst (𝟙 _) V.unop.toEtale.hom _)).trans
            Scheme.Hom.id_appTop
  change ETM (u.sheafPullback M JX JX) pb1 hn hn = _
  rw [← etm_comp_id hn hn (u.sheafPullback _ JX JX), hEq, etm_id_comp hn hn]
  refine RingHom.toAddMonoidHom_injective <| DirectSum.addHom_ext fun k x ↦ ?_
  let y : EquivTateCohom H X ρX n (2 * k) k := x; let T1 := ttt (𝟭 (MSh H X ρX n)) (𝟙 _)
  refine (equivEvenTateMap_of (𝟭 _) (𝟙 _) hn hn k y).trans <| cA (ETO H X ρX n hn k) ?_
  have ht : ∀ m, T1 m = 𝟙 _ := Nat.rec rfl fun m ih ↦ by
    change (𝟙 _ ≫ 𝟙 _) ≫ (T1 m ⊗ₘ 𝟙 _) = 𝟙 _; rw [ih, id_tensorHom_id, comp_id, comp_id]
  change ((Ext.mk₀ (inv (η (𝟭 (MSh H X ρX n))))).comp (y.mapExactFunctor (𝟭 _)) (zero_add _)).comp
    (Ext.mk₀ (T1 k)) (add_zero _) = y
  rw [ht k, show inv (η (𝟭 (MSh H X ρX n))) = 𝟙 _ by simp, Ext.id_mapExactFunctor, Ext.mk₀_id_comp,
    Ext.comp_mk₀_id]
/-- An equivariant scheme isomorphism induces a bijective pullback on `EquivEvenTateRing`. -/
theorem equivEvenTatePullback_bijective_of_iso {H : Type u} [Group H] {X Y : Scheme.{u}} {ρX : H →*
    Aut X} {ρY : H →* Aut Y} (f : X ⟶ Y) (g : Y ⟶ X) (hf : ∀ h, (ρX h).asIso.hom ≫ f = f ≫ (ρY
    h).asIso.hom) (hg : ∀ h, (ρY h).asIso.hom ≫ g = g ≫ (ρX h).asIso.hom) (hfg : f ≫ g = 𝟙 X) (hgf :
    g ≫ f = 𝟙 Y) (n : ℕ) (hnY : IsUnit (n : Γ(Y, ⊤))) (hnX : IsUnit (n : Γ(X, ⊤))) :
    Function.Bijective (equivEvenTatePullback f hf n hnY hnX) :=
  Function.bijective_iff_has_inverse.mpr ⟨ETP g hg n hnX hnY,
    fun y ↦ RingHom.congr_fun ((equivEvenTatePullback_comp g f hg hf (fun h ↦ by
      rw [← assoc, hg, assoc, hf, assoc]) n hnY hnX hnY).trans <| (etp_congr hgf _ (fun _ ↦
        (comp_id _).trans (id_comp _).symm) n hnY hnY).trans (equivEvenTatePullback_id _ n hnY)) y,
    fun x ↦ RingHom.congr_fun ((equivEvenTatePullback_comp f g hf hg (fun h ↦ by
      rw [← assoc, hf, assoc, hg, assoc]) n hnX hnY hnX).trans <| (etp_congr hfg _ (fun _ ↦
        (comp_id _).trans (id_comp _).symm) n hnX hnX).trans (equivEvenTatePullback_id _ n hnX)) x⟩
section GradedLH
variable {H : Type u} [Group H] {P B : Scheme.{u}} {ρP : H →* Aut P} {ρB : H →* Aut B} (π : P ⟶ B)
  (hπ : ∀ h, (ρP h).asIso.hom ≫ π = π ≫ (ρB h).asIso.hom) (n : ℕ) (hnB : IsUnit (n : Γ(B, ⊤)))
  (hnP : IsUnit (n : Γ(P, ⊤))) (ξ₁ : EquivTateCohom H P ρP n 2 1) (N : ℕ)
/-- Graded degree-`k` equivariant Leray–Hirsch map `⨁_{j<N,j≤k} H^{2(k-j)} →+ H^{2k}`. -/
@[expose] def equivLerayHirschGraded (k : ℕ) : (∀ j : {j : Fin N // j.1 ≤ k}, EquivEvenTateComp H B
    ρB n hnB (k - j.1.1)) →+ EquivEvenTateComp H P ρP n hnP k where
  toFun a := (∑ j : {j : Fin N // j.1 ≤ k}, equivEvenTatePullback π hπ n hnB hnP
    (equivEvenTateOf H B ρB n hnB (k - j.1.1) (a j)) *
      equivEvenTateOf H P ρP n hnP 1 ξ₁ ^ j.1.1) k
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
private lemma pbEval_deg (k : ℕ) (c : Fin N → EquivEvenTateRing H B ρB n hnB) :
    projBasisEval (ETP π hπ n hnB hnP) (ETO H P ρP n hnP 1 ξ₁) N c k =
      equivLerayHirschGraded π hπ n hnB hnP ξ₁ N k fun j ↦ c j.1 (k - j.1.1) := by
  classical
  let f := ETP π hπ n hnB hnP; let ofB := ETO H B ρB n hnB; let ofP := ETO H P ρP n hnP
  let ξ := ofP 1 (ξ₁ : EquivEvenTateComp H P ρP n hnP 1)
  have hpow : ∀ j, ∃ p, ξ ^ j = ofP j p := Nat.rec ⟨equivTateOne H P ρP n, rfl⟩ fun _ ⟨p, hp⟩ ↦
    ⟨_, (pow_succ ξ _).trans <| (cA (· * ξ) hp).trans (equivEvenTateOf_mul H P ρP n hnP p ξ₁)⟩
  have ht (j : Fin N) : (f (c j) * ξ ^ j.1) k = if j.1 ≤ k then
      (f (ofB (k - j.1) (c j (k - j.1))) * ξ ^ j.1) k else 0 := by
    obtain ⟨_, hpj⟩ := hpow j.1
    have h0 (m x) (hne : m + j.1 ≠ k) : (f (ofB m x) * ξ ^ j.1) k = 0 :=
      (cA (fun z : EquivEvenTateRing .. ↦ z k) <| (congrArg₂ (· * ·) (equivEvenTateMap_of _ _ hnB
        hnP m x) hpj).trans (equivEvenTateOf_mul H P ρP n hnP _ _)).trans
        (DirectSum.of_eq_of_ne (m + j.1) k _ (Ne.symm hne))
    conv_lhs => rw [← DirectSum.sum_support_of (c j)]
    rw [map_sum, Finset.sum_mul, DirectSum.sum_apply]; split_ifs with hjk
    · by_cases hm : k - j.1 ∈ (c j).support
      · exact Finset.sum_eq_single (k - j.1) (fun m _ h ↦ h0 m _ (by omega)) (fun h ↦ absurd hm h)
      · rw [DFinsupp.notMem_support_iff.mp hm, map_zero, map_zero, zero_mul, DirectSum.zero_apply]
        exact Finset.sum_eq_zero fun m _ ↦ h0 m _ fun he ↦ hm (by rwa [show k - j.1 = m by omega])
    · exact Finset.sum_eq_zero fun m _ ↦ h0 m _ (by omega)
  change (∑ j : Fin N, f (c j) * ξ ^ j.1) k = (∑ j : {j : Fin N // j.1 ≤ k}, f (ofB (k - j.1.1)
    (c j.1 (k - j.1.1))) * ξ ^ j.1.1) k; rw [DirectSum.sum_apply, DirectSum.sum_apply]; simp_rw [ht]
  rw [← Finset.sum_filter]; exact Finset.sum_subtype (Finset.univ.filter fun j : Fin N ↦ j.1 ≤ k)
    (p := fun j : Fin N ↦ j.1 ≤ k) (fun _ ↦ by simp) (fun j ↦ (f (ofB (k - j.1) (c j (k - j.1))) *
      ξ ^ j.1) k)
/-- **Equivariant Leray–Hirsch Basis Equivalence**: free basis iff graded maps are bijective. -/
theorem isProjBundleBasis_iff_equivLerayHirschGraded_bijective :
    IsProjBundleBasis (equivEvenTatePullback π hπ n hnB hnP) (equivEvenTateOf H P ρP n hnP 1 ξ₁) N
      ↔ ∀ k : ℕ, Function.Bijective (equivLerayHirschGraded π hπ n hnB hnP ξ₁ N k) := by
  classical
  let ofB := ETO H B ρB n hnB; let ofP := ETO H P ρP n hnP
  let lh := equivLerayHirschGraded π hπ n hnB hnP ξ₁ N
  let ev := projBasisEval (ETP π hπ n hnB hnP) (ofP 1 ξ₁) N
  refine ⟨fun hB k ↦ ⟨fun a₁ a₂ ha ↦ ?_, fun y ↦ ?_⟩,
    fun hG ↦ ⟨fun c₁ c₂ hc ↦ funext fun j ↦ DirectSum.ext fun m ↦ ?_, fun y ↦ ?_⟩⟩
  · let emb (a : ∀ j : {j : Fin N // j.1 ≤ k}, EquivEvenTateComp H B ρB n hnB (k - j.1.1))
        (j : Fin N) := if h : j.1 ≤ k then ofB (k - j.1) (a ⟨j, h⟩) else 0
    have hev (a) : ev (emb a) = ofP k (lh k a) := DirectSum.ext fun m ↦ by
      rw [pbEval_deg]; by_cases hmk : m = k
      · subst hmk; rw [DirectSum.of_eq_same]; exact cA (lh m) <| funext fun ⟨j, hj⟩ ↦ by
          simp [emb, hj, ofB, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne k m _ hmk, ← map_zero (lh m)]; refine cA _ (funext fun j ↦ ?_)
        have := j.2; simp only [emb, Pi.zero_apply]; split_ifs <;> try rfl
        exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    funext ⟨j, hj⟩; simpa only [emb, hj, ↓reduceDIte, ofB, DirectSum.of_eq_same] using cA
      (fun f ↦ f j (k - j.1)) (hB.1 ((hev a₁).trans ((cA _ ha).trans (hev a₂).symm)))
  · obtain ⟨c, hc⟩ := hB.2 (ofP k y); exact ⟨fun j ↦ c j.1 (k - j.1.1), (pbEval_deg ..).symm.trans
      ((cA (fun z : EquivEvenTateRing .. ↦ z k) hc).trans (DirectSum.of_eq_same k y))⟩
  · have h := congrFun ((hG (m + j.1)).1 <| (pbEval_deg ..).symm.trans <| (cA (fun z :
      EquivEvenTateRing .. ↦ z (m + j.1)) hc).trans (pbEval_deg ..)) ⟨j, Nat.le_add_left j.1 m⟩
    generalize hm : m + j.1 - j.1 = t at h; rw [Nat.add_sub_cancel] at hm; subst hm; exact h
  · choose a ha using fun k ↦ (hG k).2 (y k); let S := y.support
    refine ⟨fun j ↦ ∑ k ∈ S, if h : j.1 ≤ k then ofB (k - j.1) (a k ⟨j, h⟩) else 0,
      DirectSum.ext fun k ↦ ?_⟩; change ev _ k = y k; rw [pbEval_deg]
    have harg (j : {j : Fin N // j.1 ≤ k}) : (∑ m ∈ S, if h : j.1.1 ≤ m then
        ofB (m - j.1.1) (a m ⟨j.1, h⟩) else 0) (k - j.1.1) = if k ∈ S then a k j else 0 := by
      have hne (m) (hmk : m ≠ k) : (if h : j.1.1 ≤ m then ofB (m - j.1.1) (a m ⟨j.1, h⟩) else 0)
          (k - j.1.1) = 0 := by
        split_ifs; · exact DirectSum.of_eq_of_ne _ _ _ (by have := j.2; omega)
        · exact DirectSum.zero_apply _
      rw [DirectSum.sum_apply]; split_ifs with hk
      · rw [Finset.sum_eq_single k (fun m _ ↦ hne m) (fun h ↦ absurd hk h)]; simp [j.2, ofB]
      · exact Finset.sum_eq_zero fun m hm ↦ hne m fun h ↦ hk (h ▸ hm)
    simp_rw [harg]; split_ifs with hk; · exact ha k
    · change lh k 0 = y k; rw [map_zero, DFinsupp.notMem_support_iff.mp hk]
end GradedLH
section E2DegenSec
variable {C : Type*} [Category* C] [Abelian C] (E : E₂CohomologicalSpectralSequenceNat C)
private lemma e2Degen (P : ℕ × ℕ → Prop) (h0 : ∀ pq, ¬ P pq → IsZero ((E.page 2).X pq))
    (hnb : ∀ pq, P pq → ∀ s, 2 ≤ s → ∀ pq', (ComplexShape.spectralSequenceNat ⟨s, 1 - s⟩).Rel pq pq'
      ∨ (ComplexShape.spectralSequenceNat ⟨s, 1 - s⟩).Rel pq' pq → ¬ P pq') : (∀ r (hr : 2 ≤ r) i j,
    (E.page r hr).d i j = 0) ∧ (∀ r (hr : 2 ≤ r) pq, Nonempty ((E.page r hr).X pq ≅ (E.page 2).X
    pq)) := let _ := Classical.decPred P; ⟨fun r hr i _ ↦ if h : P i then
  E.page_d_eq_zero_of_forall_isZero le_rfl (fun s hs q hq ↦ h0 q (hnb i h s hs q hq)) r hr
    (Or.inl rfl) else E.page_d_eq_zero_of_le le_rfl (Or.inl (h0 i h)) r hr, fun r hr x ↦ if h : P x
  then ⟨E.pageXIsoOfLEOfIsZero le_rfl (fun s hs q hq ↦ h0 q (hnb x h s hs q hq)) r hr⟩ else
  ⟨(E.isZero_page_X_of_le le_rfl (h0 x h) r hr).iso (h0 x h)⟩⟩
/-- **`E_2`-Degeneration by Even Total-Degree Lacunarity** (Deligne 1968 / SGA 5 VII). -/
theorem e2Degenerate_of_even_total (heven : ∀ p q, (p + q) % 2 = 1 → IsZero ((E.page 2).X (p, q))) :
    (∀ r (hr : 2 ≤ r) i j, (E.page r hr).d i j = 0) ∧
      (∀ r (hr : 2 ≤ r) pq, Nonempty ((E.page r hr).X pq ≅ (E.page 2).X pq)) :=
  e2Degen E (fun pq ↦ (pq.1 + pq.2) % 2 = 0) (fun _ h ↦ heven _ _ (by omega))
    (fun _ hp _ _ _ hr ↦ by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
/-- **`E_2`-Degeneration for Row-Zero Spectral Sequences** (e.g. `R^q π_* = 0` for `q > 0`). -/
theorem e2Degenerate_of_row_zero (hrow : ∀ p q : ℕ, 0 < q → IsZero ((E.page 2).X (p, q))) :
    (∀ r (hr : 2 ≤ r) i j, (E.page r hr).d i j = 0) ∧
      (∀ r (hr : 2 ≤ r) pq, Nonempty ((E.page r hr).X pq ≅ (E.page 2).X pq)) :=
  e2Degen E (fun pq ↦ pq.2 = 0) (fun _ h ↦ hrow _ _ (Nat.pos_of_ne_zero h))
    (fun _ hp _ _ _ hr ↦ by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
end E2DegenSec
section EquivChern
variable (R : Type u) [CommRing R]
/-- Structural pullback `π^* : EquivEvenTateRing GL_N(R) (Spec R) n →+* ℙ^{N-1}_R`. -/
abbrev mvProjRingPull (N n : ℕ) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) (hnP : IsUnit (n :
    Γ(mvProjSpace R N, ⊤))) : EquivEvenTateRing (GL (Fin N) R) (Spec (.of R)) 1 n hnS →+*
    EquivEvenTateRing (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n hnP :=
  equivEvenTatePullback (mvProjToSpec R N)
    (fun g ↦ (glMvProjAction_hom_mvProjToSpec R N g).trans (by simp)) n hnS hnP
section EquivChernBasic
variable (N n : ℕ) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) (hnP : IsUnit (n : Γ(mvProjSpace R N,
  ⊤))) (hB : IsProjBundleBasis (mvProjRingPull R N n hnS hnP) (equivFirstChernRing R N n hnP) N)
/-- **Grothendieck Equivariant Chern Classes** `c_k^{eq}(E_N)` in `EquivEvenTateRing`. -/
@[expose] def equivChernClass (k : ℕ) : EquivEvenTateRing (GL (Fin N) R) (Spec (.of R)) 1 n hnS :=
  grothendieckChern hB k
@[simp] theorem equivChernClass_zero : equivChernClass R N n hnS hnP hB 0 = 1 :=
  grothendieckChern_zero hB
theorem equivChernClass_eq_zero_of_lt {k : ℕ} (hk : N < k) :
    equivChernClass R N n hnS hnP hB k = 0 := grothendieckChern_eq_zero_of_lt hB hk
/-- **Grothendieck Defining Relation** for `equivChernClass`:
`ξ^N + ∑_{k=1}^N (-1)^k π^*(c_k^{eq}(E_N)) ξ^{N-k} = 0`. -/
theorem equivChernClass_relation :
    equivFirstChernRing R N n hnP ^ N + ∑ k ∈ Finset.Icc 1 N,
      (-1 : EquivEvenTateRing (GL (Fin N) R) (mvProjSpace R N) (glMvProjAction R N) n hnP) ^ k *
        mvProjRingPull R N n hnS hnP (equivChernClass R N n hnS hnP hB k) *
        equivFirstChernRing R N n hnP ^ (N - k) = 0 :=
  grothendieckChern_relation hB
/-- **Diagonal Torus Root Relation**: each `c_1^{eq}(χ_i)` satisfies the monic Chern relation. -/
theorem equivChernClass_torus_eval_zero (i : Fin N) : equivFirstChernCharRing R N i n hnS ^ N + ∑ k
    ∈ Finset.Icc 1 N, (-1 : EquivEvenTateRing (DiagTorus R N) (Spec (.of R)) 1 n hnS) ^ k *
    equivEvenTateRestrict 1 (diagTorusToGL R N) n hnS (equivChernClass R N n hnS hnP hB k) *
    equivFirstChernCharRing R N i n hnS ^ (N - k) = 0 := by
  let f := (ETP (coordSection R N i) (coordSection_equivariant R N i) n hnP hnS).comp
    (equivEvenTateRestrict (glMvProjAction R N) (diagTorusToGL R N) n hnP)
  have hπ (a) : f (mvProjRingPull R N n hnS hnP a) =
      equivEvenTateRestrict 1 (diagTorusToGL R N) n hnS a := by
    dsimp only [f, mvProjRingPull]; rw [RingHom.comp_apply, ← RingHom.comp_apply
      (equivEvenTateRestrict ..), equivEvenTatePullback_restrict_comm, RingHom.comp_apply,
      ← RingHom.comp_apply, equivEvenTatePullback_comp]
    exact RingHom.congr_fun ((etp_congr (coordSection_mvProjToSpec R N i) _ (fun _ ↦ (comp_id
      _).trans (id_comp _).symm) n hnS hnS).trans (equivEvenTatePullback_id _ n hnS)) _
  simpa only [equivChernClass, map_zero, map_add, map_pow, map_sum, map_mul, map_neg, map_one, hπ,
    show f (equivFirstChernRing R N n hnP) = equivFirstChernCharRing R N i n hnS from
      equivEvenTatePullback_coordSection_equivFirstChernRing R N i n hnP hnS] using
    cA f (grothendieckChern_relation hB)
/-- **Diagonal Torus Splitting Expansion**: `c_k(E_N)|_{T_N} = e_k(c_1(χ_0), …, c_1(χ_{N-1}))`. -/
theorem equivChernClass_torus_esymm (hsp : (chernTotalPoly (equivChernClass R N n hnS hnP hB) N).map
    (equivEvenTateRestrict 1 (diagTorusToGL R N) n hnS) = ∏ i : Fin N, (1 + C
    (equivFirstChernCharRing R N i n hnS) * X)) (k : ℕ) : equivEvenTateRestrict 1 (diagTorusToGL R
    N) n hnS (equivChernClass R N n hnS hnP hB k) = MvPolynomial.aeval (fun i ↦
    equivFirstChernCharRing R N i n hnS) (MvPolynomial.esymm (Fin N) ℤ k) :=
  map_eq_esymm_of_chernTotalPoly _ (fun _ ↦ equivChernClass_eq_zero_of_lt R N n hnS hnP hB) hsp k
end EquivChernBasic
/-- **Equivariant Whitney Sum Formula** for `blockDiagGL R N₁ N₂` via diagonal torus splitting. -/
theorem equivChernClass_whitneySum (N₁ N₂ n : ℕ) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤)))
    {c₁ c₂ c : ℕ → EquivEvenTateRing (GL (Fin N₁) R × GL (Fin N₂) R) (Spec (.of R)) 1 n hnS}
    {x : Fin N₁ → EquivEvenTateRing (DiagTorus R N₁ × DiagTorus R N₂) (Spec (.of R)) 1 n hnS}
    {y : Fin N₂ → EquivEvenTateRing (DiagTorus R N₁ × DiagTorus R N₂) (Spec (.of R)) 1 n hnS}
    (hz₁ : ∀ k, N₁ < k → c₁ k = 0) (hz₂ : ∀ k, N₂ < k → c₂ k = 0) (hz : ∀ k, N₁ + N₂ < k → c k = 0)
    : let res := equivEvenTateRestrict 1 (MonoidHom.prodMap (diagTorusToGL R N₁)
        (diagTorusToGL R N₂)) n hnS
    Function.Injective res → (chernTotalPoly c₁ N₁).map res = ∏ i : Fin N₁, (1 + C (x i) * X) →
    (chernTotalPoly c₂ N₂).map res = ∏ j : Fin N₂, (1 + C (y j) * X) → (chernTotalPoly c
      (N₁ + N₂)).map res = ∏ k : Fin (N₁ + N₂), (1 + C ((Sum.elim x y ∘ finSumFinEquiv.symm) k) * X)
    → ∀ k, c k = ∑ p ∈ Finset.antidiagonal k, c₁ p.1 * c₂ p.2 :=
  fun hTinj h₁ h₂ hsum k ↦ whitneySum_of_splitting _ hTinj hz₁ hz₂ hz h₁ h₂ hsum k
/-- **Base-Change Functoriality of Grothendieck Equivariant Chern Classes** along `φ : R →+* R'`. -/
theorem equivChernClass_baseChange {R' : Type u} [CommRing R'] (φ : R →+* R') (N n : ℕ) (hnS :
    IsUnit (n : Γ(Spec (.of R), ⊤))) (hnS' : IsUnit (n : Γ(Spec (.of R'), ⊤))) (hnP : IsUnit (n :
    Γ(mvProjSpace R N, ⊤))) (hnP' : IsUnit (n : Γ(mvProjSpace R' N, ⊤))) (hB : IsProjBundleBasis
    (mvProjRingPull R N n hnS hnP) (equivFirstChernRing R N n hnP) N) (hB' : IsProjBundleBasis
    (equivEvenTatePullback (mvProjToSpec R' N) (ρX := (glMvProjAction R' N).comp (glMapRingHom R φ
      N)) (ρY := 1) (fun g ↦ (glMvProjAction_hom_mvProjToSpec R' N _).trans (by simp)) n hnS' hnP')
    (equivEvenTateRestrict (glMvProjAction R' N) (glMapRingHom R φ N) n hnP' (equivFirstChernRing R'
      N n hnP')) N) (k : ℕ) : equivEvenTatePullback (Spec.map (CommRingCat.ofHom φ)) (ρX := 1)
    (ρY := 1) (fun _ ↦ by simp) n hnS hnS' (equivChernClass R N n hnS hnP hB k) =
    grothendieckChern hB' k := grothendieckChern_pullback hB hB' _ (ETP (mvProjBaseChange R φ N)
  (mvProjBaseChange_equivariant R φ N) n hnP hnP') ((equivEvenTatePullback_comp ..).trans <|
    (etp_congr (mvProjBaseChange_mvProjToSpec R φ N) _ _ n hnS hnP').trans
      (equivEvenTatePullback_comp ..).symm)
  (equivEvenTatePullback_mvProjBaseChange_equivFirstChernRing R φ N n hnP hnP') k
/-- **Unconditional `d = 1` Scheme Isomorphism**: `mvProjToSpec R 1 : ℙ^0_R ⟶ Spec R` is an iso. -/
theorem isIso_mvProjToSpec_one : IsIso (mvProjToSpec R 1) := by
  let hSm := MvPolynomial.homogeneousSubmodule (Fin 1) R; let A := HomogeneousLocalization.Away hSm
    (MvPolynomial.X 0); have hX : (MvPolynomial.X 0 : _) ∈ hSm 1 := MvPolynomial.isHomogeneous_X R 0
  let ι := Proj.awayι hSm _ hX one_pos; have hcomp := Proj.awayι_toSpecCoeff hSm hX one_pos
  have : IsIso ι := isIso_of_isOpenImmersion_of_opensRange_eq_top ι <| (Proj.opensRange_awayι hSm _
    hX one_pos).trans <| (iSup_unique (f := mvProjBasicOpen R 1)).symm.trans
    (iSup_mvProjBasicOpen_eq_top R 1)
  have hsurj : Function.Surjective (algebraMap R A) := fun z ↦ by
    obtain ⟨k, hk⟩ := z.den_mem; by_cases hdk : z.deg = k
    · refine ⟨z.num.coeff (Finsupp.single 0 z.deg), (HomogeneousLocalization.ext_iff_val ..).mpr ?_⟩
      rw [z.eq_num_div_den, HomogeneousLocalization.val_algebraMap, IsScalarTower.algebraMap_apply R
        (MvPolynomial (Fin 1) R), ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]; refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul]; ext d
      rw [MvPolynomial.algebraMap_eq, mul_comm, MvPolynomial.coeff_C_mul, ← hk,
        MvPolynomial.coeff_X_pow]
      have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun i ↦ by fin_cases i; simp
      by_cases h : Finsupp.single 0 k = d; · subst h; simp [hdk]
      · simp only [h, ↓reduceIte, mul_zero]; refine (MvPolynomial.IsHomogeneous.coeff_eq_zero
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp z.num_mem_deg) (d := d) ?_).symm
        rw [hd, Finsupp.degree_single]; exact fun e ↦ h (hd.trans (cA _ (e.trans hdk))).symm
    · have hc : (1 : R) = 0 := by
        have h0 := MvPolynomial.IsHomogeneous.coeff_eq_zero ((MvPolynomial.mem_homogeneousSubmodule
          _ _).mp (hk ▸ z.den_mem_deg)) (d := Finsupp.single 0 k) (by simp [Ne.symm hdk])
        dsimp only at h0; simpa [MvPolynomial.coeff_X_pow] using h0
      exact ⟨0, (subsingleton_of_zero_eq_one ((map_zero (algebraMap R A)).symm.trans <|
        (cA _ hc.symm).trans (map_one _))).elim _ _⟩
  let ψ := (Scheme.Spec.preimage (coordSection R 1 0 ≫ inv ι)).unop
  have hψ : CommRingCat.ofHom (algebraMap R A) ≫ ψ = 𝟙 (CommRingCat.of R) := Quiver.Hom.op_inj <|
    Scheme.Spec.map_injective <| by
      rw [op_comp, op_id, Scheme.Spec.map_comp, Scheme.Spec.map_id, show Scheme.Spec.map ψ.op =
        coordSection R 1 0 ≫ inv ι from Scheme.Spec.map_preimage _, show Scheme.Spec.map
        (CommRingCat.ofHom (algebraMap R A)).op = ι ≫ mvProjToSpec R 1 from hcomp.symm, assoc,
        IsIso.inv_hom_id_assoc]; exact coordSection_mvProjToSpec R 1 0
  have : IsIso (CommRingCat.ofHom (algebraMap R A)) := ⟨⟨ψ, hψ, CommRingCat.hom_ext <| RingHom.ext
    fun z ↦ let ⟨r, hr⟩ := hsurj z; hr ▸ cA (algebraMap R A) (ConcreteCategory.congr_hom hψ r)⟩⟩
  have : IsIso (ι ≫ mvProjToSpec R 1) := hcomp ▸ inferInstance; exact IsIso.of_isIso_comp_left ι _
/-- `coordSection R 1 0` is a two-sided inverse to `mvProjToSpec R 1`. -/
theorem mvProjToSpec_one_comp_coordSection : mvProjToSpec R 1 ≫ coordSection R 1 0 = 𝟙 _ :=
  have := isIso_mvProjToSpec_one R; (cancel_mono (mvProjToSpec R 1)).mp <| by
    rw [assoc, coordSection_mvProjToSpec R 1 0, comp_id, id_comp]
/-- The `GL_1(R)`-action on `ℙ^0_R` is trivial. -/
theorem glMvProjAction_one_eq_one (g : GL (Fin 1) R) : glMvProjAction R 1 g = 1 :=
  have := isIso_mvProjToSpec_one R; Aut.ext <| Iso.ext <| (cancel_mono (mvProjToSpec R 1)).mp <| by
    rw [glMvProjAction_hom_mvProjToSpec R 1 g, Aut.one_asIso, Iso.refl_hom, id_comp]
/-- **Unconditional `d = 1` Equivariant Leray–Hirsch Basis** (`ℙ^0_R ≅ Spec R`). -/
theorem isProjBundleBasis_mvProjSpace_one (n : ℕ) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤)))
    (hnP : IsUnit (n : Γ(mvProjSpace R 1, ⊤))) :
    IsProjBundleBasis (mvProjRingPull R 1 n hnS hnP) (equivFirstChernRing R 1 n hnP) 1 := by
  have hbij := equivEvenTatePullback_bijective_of_iso (ρY := (1 : GL (Fin 1) R →* Aut _))
    (mvProjToSpec R 1) (coordSection R 1 0) (fun g ↦ (glMvProjAction_hom_mvProjToSpec R 1 g).trans
      (by simp)) (fun g ↦ by rw [glMvProjAction_one_eq_one R g]; simp)
    (mvProjToSpec_one_comp_coordSection R) (coordSection_mvProjToSpec R 1 0) n hnS hnP
  let f := mvProjRingPull R 1 n hnS hnP; let ξ := equivFirstChernRing R 1 n hnP
  change Function.Bijective fun c : Fin 1 → _ ↦ ∑ j : Fin 1, f (c j) * ξ ^ j.1
  rw [show (fun c : Fin 1 → _ ↦ ∑ j : Fin 1, f (c j) * ξ ^ j.1) = f ∘ (fun c : Fin 1 → _ ↦ c 0)
    from funext fun _ ↦ by simp]; exact hbij.comp (Function.bijective_iff_has_inverse.mpr
      ⟨fun a _ ↦ a, fun c ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩)
/-- **Unconditional `d = 1` Torus Character Normalization**: `c_1(E_1)|_{T_1} = c_1(χ_0)`. -/
theorem equivChernClass_one_torus (n : ℕ) (hnS : IsUnit (n : Γ(Spec (.of R), ⊤))) (hnP : IsUnit
    (n : Γ(mvProjSpace R 1, ⊤))) : equivEvenTateRestrict 1 (diagTorusToGL R 1) n hnS
    (equivChernClass R 1 n hnS hnP (isProjBundleBasis_mvProjSpace_one R n hnS hnP) 1) =
    equivFirstChernCharRing R 1 0 n hnS := by
  have h1 := equivChernClass_torus_eval_zero R 1 n hnS hnP (isProjBundleBasis_mvProjSpace_one ..) 0
  simp only [pow_one, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
    neg_one_mul] at h1; exact (sub_eq_zero.mp (by rwa [sub_eq_add_neg])).symm
end EquivChern
/-! ### 3. Closed Ground Realizations and Drop-One Sharpness Counterexamples -/
/-- `EquivEvenTateRing` is nontrivial whenever `X` is nonempty and `1 < n`. -/
theorem nontrivial_equivEvenTateRing_of_nonempty {H : Type u} [Group H] {X : Scheme.{u}}
    {ρ : H →* Aut X} (x : X) {n : ℕ} (hn1 : 1 < n) (hn : IsUnit (n : Γ(X, ⊤))) :
    Nontrivial (EquivEvenTateRing H X ρ n hn) := ⟨⟨1, 0, fun h10 ↦ by
  have h0 : equivTateOne H X ρ n = 0 := (DirectSum.of_eq_same 0 (equivTateOne H X ρ n :
    EquivEvenTateComp H X ρ n hn 0)).symm.trans <| cA (fun z : EquivEvenTateRing .. ↦ z 0) h10
  let st := equivStalk H X ρ (ZModULift.{u} n) x
  have hst := cA (fun f ↦ (st.map f).hom ((εIso st).hom.hom (ULift.up (1 : ZMod n))))
    (Ext.addEquiv₀.symm.injective (h0.trans (map_zero _).symm) : 𝟙 (𝟙_ (MSh H X ρ n)) = 0)
  rw [st.map_id, Functor.map_zero] at hst; have : Fact (1 < n) := ⟨hn1⟩
  exact one_ne_zero (cA ULift.down <| (ModuleCat.mono_iff_injective (εIso st).hom).mp inferInstance
    (hst.trans (map_zero _).symm) : (1 : ZMod n) = 0)⟩⟩
/-- Closed ground realization (`d = 1`, `r = 3` over `ZMod 7`): basis, graded bij, `c_1`, `c_2`. -/
theorem ground_equivLerayHirsch_d1_r3 :
    let R := ZMod 7; let hn : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
    let hnS := isUnit_natCast_spec R hn; let hnP := isUnit_natCast_mvProjSpace (N := 1) R hn
    let hB := isProjBundleBasis_mvProjSpace_one R 3 hnS hnP
    IsProjBundleBasis (mvProjRingPull R 1 3 hnS hnP) (equivFirstChernRing R 1 3 hnP) 1 ∧
    (∀ k, Function.Bijective (equivLerayHirschGraded (ρB := (1 : GL (Fin 1) R →* Aut _))
      (mvProjToSpec R 1) (fun g ↦ (glMvProjAction_hom_mvProjToSpec R 1 g).trans (by simp)) 3 hnS hnP
      (equivFirstChernMod R 1 3 hnP) 1 k)) ∧ equivEvenTateRestrict 1 (diagTorusToGL R 1) 3 hnS
      (equivChernClass R 1 3 hnS hnP hB 1) = equivFirstChernCharRing R 1 0 3 hnS ∧
      equivChernClass R 1 3 hnS hnP hB 2 = 0 := by
  intro R hn hnS hnP hB; exact ⟨hB, (isProjBundleBasis_iff_equivLerayHirschGraded_bijective ..).mp
    hB, equivChernClass_one_torus _ 3 _ _, equivChernClass_eq_zero_of_lt _ 1 3 _ _ hB one_lt_two⟩
/-- Closed ground realization (`r = 5` over `ZMod 11`): `d = 1` basis plus `N = 3` functoriality. -/
theorem ground_equivLerayHirsch_r5 :
    let R := ZMod 11; let hn : IsUnit ((5 : ℕ) : R) := ⟨⟨5, 9, rfl, rfl⟩, rfl⟩
    let hnS := isUnit_natCast_spec R hn; let hnP (N) := isUnit_natCast_mvProjSpace (N := N) R hn
    IsProjBundleBasis (mvProjRingPull R 1 5 hnS (hnP 1)) (equivFirstChernRing R 1 5 (hnP 1)) 1 ∧
    equivEvenTatePullback (coordSection R 3 0) (coordSection_equivariant R 3 0) 5 (hnP 3) hnS
      (equivEvenTateRestrict (glMvProjAction R 3) (diagTorusToGL R 3) 5 (hnP 3)
        (equivFirstChernRing R 3 5 (hnP 3))) = equivFirstChernCharRing R 3 0 5 hnS ∧
    equivEvenTatePullback (linearSubspaceLeft R 1 2) (linearSubspaceLeft_equivariant R 1 2) 5 (hnP
      3) (hnP 1) (equivEvenTateRestrict (glMvProjAction R 3) (blockDiagGL R 1 2) 5 (hnP 3)
      (equivFirstChernRing R 3 5 (hnP 3))) = equivEvenTateRestrict (glMvProjAction R 1)
      (MonoidHom.fst (GL (Fin 1) R) (GL (Fin 2) R)) 5 (hnP 1) (equivFirstChernRing R 1 5 (hnP 1)) :=
  ⟨isProjBundleBasis_mvProjSpace_one _ 5 _ _, equivEvenTatePullback_coordSection_equivFirstChernRing
    _ 3 0 5 _ _, equivEvenTatePullback_linearSubspaceLeft_equivFirstChernRing _ 1 2 5 _ _⟩
/-- Drop-one sharpness (invertibility): `2` fails `IsUnit` in `Γ(ℙ^0_{ZMod 2}, ⊤)`. -/
theorem sharpness_equivLerayHirsch_not_isUnit_two_ZMod2 : ¬ IsUnit ((2 : ℕ) : Γ(mvProjSpace
    (ZMod 2) 1, ⊤)) := EquivProjAction.sharpness_not_isUnit_two_ZMod2
/-- Drop-one sharpness (rank `N = 1` on `ℙ^0_{ZMod 7}`): `N = 0, 2` fail basis; `ℙ^{-1}` empty. -/
theorem sharpness_equivLerayHirsch_rank_sharp :
    let R := ZMod 7; let hn : IsUnit ((3 : ℕ) : R) := ⟨⟨3, 5, rfl, rfl⟩, rfl⟩
    let hnS := isUnit_natCast_spec R hn; let hnP := isUnit_natCast_mvProjSpace (N := 1) R hn
    let π := mvProjRingPull R 1 3 hnS hnP; let ξ := equivFirstChernRing R 1 3 hnP
    IsEmpty (mvProjSpace R 0) ∧ ¬ IsProjBundleBasis π ξ 0 ∧ ¬ IsProjBundleBasis π ξ 2 := by
  intro R hn hnS hnP π ξ; have : Nontrivial R := ⟨⟨0, 1, fun h ↦ Nat.zero_ne_one (cA ZMod.val h)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R; let p : Spec (.of R) := ⟨m, hm.isPrime⟩
  have _ := nontrivial_equivEvenTateRing_of_nonempty (H := GL (Fin 1) R) (ρ := 1) p (by omega) hnS
  have _ := nontrivial_equivEvenTateRing_of_nonempty (H := GL (Fin 1) R) (ρ := glMvProjAction R 1)
    (coordSection R 1 0 p) (by omega) hnP
  refine ⟨EquivProjAction.sharpness_isEmpty_mvProjSpace_zero, fun h0 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨_, hc⟩ := h0.2 (1 : EquivEvenTateRing (GL (Fin 1) R) (mvProjSpace R 1) _ 3 hnP)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc; exact zero_ne_one hc
  · obtain ⟨c, hc⟩ := (isProjBundleBasis_mvProjSpace_one R 3 hnS hnP).2 ξ; exact one_ne_zero
      (congrFun (h2.1 (a₁ := ![-c 0, 1]) (a₂ := ![0, 0]) (by
        simp [Fin.sum_univ_two, show π (c 0) = ξ by simpa using hc])) 1)
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EquivLerayHirsch
