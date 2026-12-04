/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.PoincareTateDuality
public import
  PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge.TestRingKummerCore
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.TensorProduct

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Line-Bundle Power Towers and Constructive Test-Ring Kummer Cocycles

Constructs the test-ring Kummer 1-cocycle and `Ext¹` class from `p`-power towers of invertible
sheaves (zero Hilbert-90 assumption):
1. **Trivialization calculus & power towers** (`trivRatio`, `tensorPow`, `LineBundlePowerTower`):
   lifts `T_p(Pic(X))` to `p`-power towers and proves uniqueness when `Γ(X, ⊤)ˣ` is `p`-divisible.
2. **Kummer cocycle & class** (`NormTrivTower`, `towerKummerCocycle`, `towerKummerClass`): proves
   coboundary independence, tower-iso invariance, tensor additivity, pullback naturality, and
   `χ(g)⁻¹`-twisted Galois equivariance.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TauCeti
open TauCeti.AlgebraicGeometry PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge

/-! ### Section 4: Trivialization Calculus, Power Towers, and Constructive Kummer Map -/

section ConstructiveKummer

/-- Unit ratio comparing two trivializations `α, β : M ≅ 𝟙_ T.Modules` of the same sheaf `M`. -/
def trivRatio {T : Scheme.{0}} {M : T.Modules} (α β : M ≅ 𝟙_ T.Modules) : Γ(T, ⊤)ˣ :=
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ T.Modules)).symm (Aut.of (α.symm ≪≫ β))

theorem trivRatio_spec {T : Scheme.{0}} {M : T.Modules} (α β : M ≅ 𝟙_ T.Modules) :
    β.hom = α.hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (trivRatio α β) := by
  have h := Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm
    (M := 𝟙_ T.Modules) (Aut.of (α.symm ≪≫ β))
  change Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (trivRatio α β) = α.inv ≫ β.hom at h
  rw [h, Iso.hom_inv_id_assoc]

theorem trivRatio_unique {T : Scheme.{0}} {M : T.Modules} (α β : M ≅ 𝟙_ T.Modules)
    (v : Γ(T, ⊤)ˣ) (hv : β.hom = α.hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) v) :
    trivRatio α β = v := by
  have h1 := trivRatio_spec α β
  rw [hv] at h1
  have h2 := (cancel_epi α.hom).mp h1
  exact Units.ext (Scheme.Modules.globalSectionsAction_injective (𝟙_ T.Modules)
    (by simpa [Scheme.Modules.globalSectionsAction_apply] using congrArg End.of h2.symm))

@[simp] theorem trivRatio_refl {T : Scheme.{0}} {M : T.Modules} (α : M ≅ 𝟙_ T.Modules) :
    trivRatio α α = 1 := trivRatio_unique α α 1 (by simp)

theorem trivRatio_trans {T : Scheme.{0}} {M : T.Modules} (α β γ : M ≅ 𝟙_ T.Modules) :
    trivRatio α γ = trivRatio α β * trivRatio β γ := by
  refine trivRatio_unique α γ (trivRatio α β * trivRatio β γ) ?_
  rw [trivRatio_spec β γ, trivRatio_spec α β, Category.assoc, Units.val_mul, mul_comm,
    Scheme.Modules.globalSectionsSmul_mul]

@[simp] theorem trivRatio_precomp {T : Scheme.{0}} {M M' : T.Modules} (e : M' ≅ M)
    (α β : M ≅ 𝟙_ T.Modules) : trivRatio (e ≪≫ α) (e ≪≫ β) = trivRatio α β := by
  refine trivRatio_unique (e ≪≫ α) (e ≪≫ β) (trivRatio α β) ?_
  simp only [Iso.trans_hom, Category.assoc]; rw [← trivRatio_spec α β]

/-- Rescaling a trivialization by a global unit `v ∈ Γ(T, ⊤)ˣ`. -/
def scaleTriv {T : Scheme.{0}} {M : T.Modules} (v : Γ(T, ⊤)ˣ) (α : M ≅ 𝟙_ T.Modules) :
    M ≅ 𝟙_ T.Modules := α ≪≫ asIso (Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) v)

@[simp] theorem trivRatio_scaleTriv_right {T : Scheme.{0}} {M : T.Modules} (v : Γ(T, ⊤)ˣ)
    (α β : M ≅ 𝟙_ T.Modules) : trivRatio α (scaleTriv v β) = trivRatio α β * v := by
  rw [trivRatio_trans α β (scaleTriv v β)]; congr 1
  exact trivRatio_unique β (scaleTriv v β) v rfl

@[simp] theorem trivRatio_scaleTriv_left {T : Scheme.{0}} {M : T.Modules} (v : Γ(T, ⊤)ˣ)
    (α β : M ≅ 𝟙_ T.Modules) : trivRatio (scaleTriv v α) β = v⁻¹ * trivRatio α β := by
  refine trivRatio_unique (scaleTriv v α) β (v⁻¹ * trivRatio α β) ?_
  simp only [scaleTriv, Iso.trans_hom, asIso_hom, Category.assoc, Units.val_mul]
  rw [mul_comm ((v⁻¹ : Γ(T, ⊤)ˣ) : Γ(T, ⊤)), Scheme.Modules.globalSectionsSmul_mul,
    ← Category.assoc (Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (v : Γ(T, ⊤))),
    ← Scheme.Modules.globalSectionsSmul_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Scheme.Modules.globalSectionsSmul_one, Category.id_comp, ← trivRatio_spec α β]

/-- Pullback of a trivialization along `g : T' ⟶ T` with `w : s' = g ≫ s` (without changing `L`).
-/
def pullTriv {T' T Y : Scheme.{0}} {s' : T' ⟶ Y} {s : T ⟶ Y} {g : T' ⟶ T}
    (w : s' = g ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').obj L ≅ 𝟙_ T'.Modules :=
  (Scheme.Modules.pullbackCongr w).app L ≪≫
    ((Scheme.Modules.pullbackComp g s).app L).symm ≪≫
    (Scheme.Modules.pullback g).mapIso α ≪≫
    Scheme.Modules.pullbackObjUnitIso g

theorem trivRatio_pullTriv {T' T Y : Scheme.{0}} {s' : T' ⟶ Y} {s : T ⟶ Y} {g : T' ⟶ T}
    (w : s' = g ≫ s) (L : Y.Modules)
    (α β : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    trivRatio (pullTriv w L α) (pullTriv w L β) = Units.map g.appTop.hom (trivRatio α β) := by
  refine trivRatio_unique _ _ _ ?_
  simp only [pullTriv, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc]
  rw [trivRatio_spec α β, Functor.map_comp, Category.assoc,
    Scheme.Modules.pullback_map_globalSectionsSmul, Scheme.Modules.globalSectionsSmul_naturality]
  rfl

theorem pullTriv_comp {T'' T' T Y : Scheme.{0}} {s'' : T'' ⟶ Y} {s' : T' ⟶ Y} {s : T ⟶ Y}
    {g' : T'' ⟶ T'} {g : T' ⟶ T} (w : s' = g ≫ s) (w' : s'' = g' ≫ s')
    (w'' : s'' = (g' ≫ g) ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    pullTriv w'' L α = pullTriv w' L (pullTriv w L α) := by
  ext1
  simp only [pullTriv, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← Scheme.Modules.pullbackObjUnitIso_comp g' g, ← Functor.comp_map,
    NatTrans.naturality_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

theorem pullTriv_naturality {T' T Y : Scheme.{0}} {s' : T' ⟶ Y} {s : T ⟶ Y} {g : T' ⟶ T}
    (w : s' = g ≫ s) {L M : Y.Modules} (e : L ≅ M)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj M ≅ 𝟙_ T.Modules)
    (he : (Scheme.Modules.pullback s).map e.hom ≫ β.hom = α.hom) :
    (Scheme.Modules.pullback s').map e.hom ≫ (pullTriv w M β).hom = (pullTriv w L α).hom := by
  simp only [pullTriv, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    ← he, Functor.map_comp]
  rw [← Functor.comp_map, NatTrans.naturality_assoc, NatTrans.naturality_assoc, Functor.comp_map,
    Category.assoc]

/-- Tensor product of two trivializations on `InvertibleSheaf.tensorProduct L K`. -/
def tensorTriv {T Y : Scheme.{0}} {s : T ⟶ Y} {L K : InvertibleSheaf Y}
    (α : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj K.obj ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s).obj (InvertibleSheaf.tensorProduct L K).obj ≅ 𝟙_ T.Modules :=
  (RigidifiedLineBundle.tensorProduct ⟨L, α⟩ ⟨K, β⟩).rigidification

private lemma globalSectionsSmul_tensor_leftUnitor {T : Scheme.{0}} (r s : Γ(T, ⊤)) :
    (Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) r ⊗ₘ
        Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) s) ≫ (λ_ (𝟙_ T.Modules)).hom =
      (λ_ (𝟙_ T.Modules)).hom ≫ Scheme.Modules.globalSectionsSmul (𝟙_ T.Modules) (r * s) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
    unitors_equal, rightUnitor_naturality_assoc, ← unitors_equal,
    ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]

theorem trivRatio_tensorTriv {T Y : Scheme.{0}} {s : T ⟶ Y} {L K : InvertibleSheaf Y}
    (α₁ α₂ : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules)
    (β₁ β₂ : (Scheme.Modules.pullback s).obj K.obj ≅ 𝟙_ T.Modules) :
    trivRatio (tensorTriv α₁ β₁) (tensorTriv α₂ β₂) = trivRatio α₁ α₂ * trivRatio β₁ β₂ := by
  refine trivRatio_unique _ _ _ ?_
  simp only [tensorTriv, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, tensorIso_hom,
    Category.assoc]
  rw [trivRatio_spec α₁ α₂, trivRatio_spec β₁ β₂, ← tensorHom_comp_tensorHom_assoc,
    globalSectionsSmul_tensor_leftUnitor]
  rfl

theorem pullTriv_tensorTriv {T' T Y : Scheme.{0}} {s' : T' ⟶ Y} {s : T ⟶ Y} {g : T' ⟶ T}
    (w : s' = g ≫ s) {L K : InvertibleSheaf Y}
    (α : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj K.obj ≅ 𝟙_ T.Modules) :
    pullTriv w (InvertibleSheaf.tensorProduct L K).obj (tensorTriv α β) =
      tensorTriv (pullTriv w L.obj α) (pullTriv w K.obj β) := by
  ext1
  simp only [pullTriv, tensorTriv, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, asIso_hom, tensorIso_hom, Functor.map_comp, Category.assoc]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [← Scheme.Modules.pullbackCongr_hom_app_comp_δ_assoc, Scheme.Modules.pullback_comp_δ g s]
  simp only [Category.assoc]
  have hc {Z : T'.Modules}
      (k : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback s).obj L.obj) ⊗
        (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback s).obj K.obj) ⟶ Z) :
      ((Scheme.Modules.pullbackComp g s).hom.app L.obj ⊗ₘ
          (Scheme.Modules.pullbackComp g s).hom.app K.obj) ≫
        ((Scheme.Modules.pullbackComp g s).inv.app L.obj ⊗ₘ
          (Scheme.Modules.pullbackComp g s).inv.app K.obj) ≫ k = k := by
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
      id_tensorHom_id, Category.id_comp]
  rw [hc, Functor.OplaxMonoidal.δ_natural_assoc, ← Scheme.Modules.pullback_η,
    Functor.OplaxMonoidal.δ_comp_η_tensorHom_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have h₁ := (Scheme.Modules.pullbackCongr w).hom.naturality
    (InvertibleSheaf.tensorProductObjIso L K).hom
  have h₂ := (Scheme.Modules.pullbackComp g s).inv.naturality
    (InvertibleSheaf.tensorProductObjIso L K).hom
  simp only [Functor.comp_map] at h₂
  rw [reassoc_of% h₁, reassoc_of% h₂]

/-- Recursive `m`-th tensor power of an `InvertibleSheaf X`. -/
def tensorPow {X : Scheme.{0}} (L : InvertibleSheaf X) : ℕ → InvertibleSheaf X
  | 0 => ⟨𝟙_ X.Modules, (RigidifiedLineBundle.trivial (𝟙 X)).lineBundle.property⟩
  | m + 1 => InvertibleSheaf.tensorProduct (tensorPow L m) L

@[simp]
theorem lineBundleClass_mk_tensorPow {X : Scheme.{0}} (L : InvertibleSheaf X) (m : ℕ) :
    LineBundleClass.mk (tensorPow L m) = (LineBundleClass.mk L) ^ m := by
  induction m with
  | zero => exact LineBundleClass.mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  | succ m ih =>
    rw [tensorPow, LineBundleClass.mk_tensorProduct, ih, pow_succ]

/-- `m`-th tensor power of a trivialization `α : (pullback s).obj L.obj ≅ 𝟙_ T.Modules`. -/
def powTriv {T Y : Scheme.{0}} {s : T ⟶ Y} {L : InvertibleSheaf Y}
    (α : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules) :
    (m : ℕ) → (Scheme.Modules.pullback s).obj (tensorPow L m).obj ≅ 𝟙_ T.Modules
  | 0 => Scheme.Modules.pullbackObjUnitIso s
  | m + 1 => tensorTriv (powTriv α m) α

theorem trivRatio_powTriv {T Y : Scheme.{0}} {s : T ⟶ Y} {L : InvertibleSheaf Y}
    (α β : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules) (m : ℕ) :
    trivRatio (powTriv α m) (powTriv β m) = trivRatio α β ^ m := by
  induction m with
  | zero =>
    dsimp only [powTriv, tensorPow]
    rw [trivRatio_refl, pow_zero]
  | succ m ih =>
    dsimp only [powTriv, tensorPow]
    rw [trivRatio_tensorTriv, ih, pow_succ]

theorem pullTriv_powTriv {T' T Y : Scheme.{0}} {s' : T' ⟶ Y} {s : T ⟶ Y} {g : T' ⟶ T}
    (w : s' = g ≫ s) {L : InvertibleSheaf Y}
    (α : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules) (m : ℕ) :
    pullTriv w (tensorPow L m).obj (powTriv α m) = powTriv (pullTriv w L.obj α) m := by
  induction m with
  | zero =>
    ext1
    dsimp only [powTriv, tensorPow, pullTriv]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    rw [Scheme.Modules.pullbackObjUnitIso_comp g s]
    exact Scheme.Modules.pullbackObjUnitIso_congr w
  | succ m ih =>
    dsimp only [powTriv, tensorPow]
    rw [pullTriv_tensorTriv, ih]

/-- Functorial `m`-th tensor power of an isomorphism `e : L.obj ≅ M.obj`. -/
def tensorPowIso {X : Scheme.{0}} {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    (m : ℕ) → (tensorPow L m).obj ≅ (tensorPow M m).obj
  | 0 => Iso.refl _
  | m + 1 =>
    InvertibleSheaf.tensorProductObjIso _ _ ≪≫ (tensorPowIso e m ⊗ᵢ e) ≪≫
      (InvertibleSheaf.tensorProductObjIso _ _).symm

theorem tensorPowIso_powTriv {T Y : Scheme.{0}} {s : T ⟶ Y} {L M : InvertibleSheaf Y}
    (e : L.obj ≅ M.obj)
    (α : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj M.obj ≅ 𝟙_ T.Modules)
    (he : (Scheme.Modules.pullback s).map e.hom ≫ β.hom = α.hom) (m : ℕ) :
    (Scheme.Modules.pullback s).map (tensorPowIso e m).hom ≫ (powTriv β m).hom =
      (powTriv α m).hom := by
  induction m with
  | zero =>
    dsimp only [tensorPowIso, powTriv, tensorPow]
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
  | succ m ih =>
    dsimp only [tensorPowIso, powTriv, tensorPow, tensorTriv]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.mapIso_hom, asIso_hom,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc, ih, he]

/-- Multiplicativity isomorphism
`(tensorPow (L ⊗ K) m).obj ≅ (tensorPow L m).obj ⊗ (tensorPow K m).obj`.
-/
def tensorPowTensorIso {X : Scheme.{0}} (L K : InvertibleSheaf X) :
    (m : ℕ) → (tensorPow (InvertibleSheaf.tensorProduct L K) m).obj ≅
      (InvertibleSheaf.tensorProduct (tensorPow L m) (tensorPow K m)).obj
  | 0 => (λ_ (𝟙_ X.Modules)).symm ≪≫
      (InvertibleSheaf.tensorProductObjIso (tensorPow L 0) (tensorPow K 0)).symm
  | m + 1 =>
    InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      ((tensorPowTensorIso L K m ≪≫ InvertibleSheaf.tensorProductObjIso _ _) ⊗ᵢ
        InvertibleSheaf.tensorProductObjIso L K) ≪≫
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      ((InvertibleSheaf.tensorProductObjIso _ _).symm ⊗ᵢ
        (InvertibleSheaf.tensorProductObjIso _ _).symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso _ _).symm

private lemma pullback_assoc_triv {T Y : Scheme.{0}} (s : T ⟶ Y) {A B C : Y.Modules}
    (a : (Scheme.Modules.pullback s).obj A ⟶ 𝟙_ T.Modules)
    (b : (Scheme.Modules.pullback s).obj B ⟶ 𝟙_ T.Modules)
    (c : (Scheme.Modules.pullback s).obj C ⟶ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s).map (α_ A B C).hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A (B ⊗ C) ≫
        (a ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) B C ≫
          (b ⊗ₘ c) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫ (λ_ (𝟙_ T.Modules)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) (A ⊗ B) C ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A B ≫
          (a ⊗ₘ b) ≫ (λ_ (𝟙_ T.Modules)).hom) ⊗ₘ c) ≫ (λ_ (𝟙_ T.Modules)).hom := by
  have hL : (a ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) B C ≫
        (b ⊗ₘ c) ≫ (λ_ (𝟙_ T.Modules)).hom)) =
      ((Scheme.Modules.pullback s).obj A ◁
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) B C) ≫
        (a ⊗ₘ ((b ⊗ₘ c) ≫ (λ_ (𝟙_ T.Modules)).hom)) := by
    rw [whiskerLeft_comp_tensorHom]
  have hR : ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A B ≫
        (a ⊗ₘ b) ≫ (λ_ (𝟙_ T.Modules)).hom) ⊗ₘ c) =
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A B ▷
          (Scheme.Modules.pullback s).obj C) ≫
        (((a ⊗ₘ b) ≫ (λ_ (𝟙_ T.Modules)).hom) ⊗ₘ c) := by
    rw [whiskerRight_comp_tensorHom]
  rw [hL, hR]
  simp only [Category.assoc]
  rw [← Functor.OplaxMonoidal.associativity_assoc]
  congr 1
  congr 1
  monoidal

private lemma pullback_assoc_inv_triv {T Y : Scheme.{0}} (s : T ⟶ Y) {A B C : Y.Modules}
    (a : (Scheme.Modules.pullback s).obj A ⟶ 𝟙_ T.Modules)
    (b : (Scheme.Modules.pullback s).obj B ⟶ 𝟙_ T.Modules)
    (c : (Scheme.Modules.pullback s).obj C ⟶ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s).map (α_ A B C).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) (A ⊗ B) C ≫
        ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A B ≫
          (a ⊗ₘ b) ≫ (λ_ (𝟙_ T.Modules)).hom) ⊗ₘ c) ≫ (λ_ (𝟙_ T.Modules)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A (B ⊗ C) ≫
        (a ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) B C ≫
          (b ⊗ₘ c) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫ (λ_ (𝟙_ T.Modules)).hom := by
  rw [← pullback_assoc_triv s a b c, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

private lemma pullback_braid_triv {T Y : Scheme.{0}} (s : T ⟶ Y) {A B : Y.Modules}
    (a : (Scheme.Modules.pullback s).obj A ⟶ 𝟙_ T.Modules)
    (b : (Scheme.Modules.pullback s).obj B ⟶ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s).map (β_ A B).hom ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) B A ≫
        (b ⊗ₘ a) ≫ (λ_ (𝟙_ T.Modules)).hom =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) A B ≫
        (a ⊗ₘ b) ≫ (λ_ (𝟙_ T.Modules)).hom := by
  rw [Scheme.Modules.pullback_map_braiding_hom_comp_δ_assoc,
    ← BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left, unitors_equal]
  simp

theorem tensorPowTensorIso_powTriv {T Y : Scheme.{0}} {s : T ⟶ Y} {L K : InvertibleSheaf Y}
    (α : (Scheme.Modules.pullback s).obj L.obj ≅ 𝟙_ T.Modules)
    (β : (Scheme.Modules.pullback s).obj K.obj ≅ 𝟙_ T.Modules) (m : ℕ) :
    (Scheme.Modules.pullback s).map (tensorPowTensorIso L K m).hom ≫
        (tensorTriv (powTriv α m) (powTriv β m)).hom =
      (powTriv (tensorTriv α β) m).hom := by
  induction m with
  | zero =>
    dsimp only [tensorPowTensorIso, powTriv, tensorPow, tensorTriv, asIso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, tensorIso_hom,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [← Scheme.Modules.pullback_η, Functor.OplaxMonoidal.δ_comp_η_tensorHom_assoc,
      ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
      ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  | succ m ih =>
    have hswap :
        (Scheme.Modules.pullback s).map
            (α_ (tensorPow L m).obj (tensorPow K m).obj (L.obj ⊗ K.obj)).hom ≫
          (Scheme.Modules.pullback s).map
            ((tensorPow L m).obj ◁
              ((α_ (tensorPow K m).obj L.obj K.obj).inv ≫
                (β_ (tensorPow K m).obj L.obj).hom ▷ K.obj ≫
                (α_ L.obj (tensorPow K m).obj K.obj).hom)) ≫
          (Scheme.Modules.pullback s).map
            (α_ (tensorPow L m).obj L.obj ((tensorPow K m).obj ⊗ K.obj)).inv ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) _ _ ≫
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) _ _ ≫
            ((powTriv α m).hom ⊗ₘ α.hom) ≫ (λ_ (𝟙_ T.Modules)).hom) ⊗ₘ
           (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) _ _ ≫
            ((powTriv β m).hom ⊗ₘ β.hom) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫ (λ_ (𝟙_ T.Modules)).hom =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) _ _ ≫
          ((Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) _ _ ≫
            ((powTriv α m).hom ⊗ₘ (powTriv β m).hom) ≫ (λ_ (𝟙_ T.Modules)).hom) ⊗ₘ
           (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) _ _ ≫
            (α.hom ⊗ₘ β.hom) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫ (λ_ (𝟙_ T.Modules)).hom := by
      rw [pullback_assoc_inv_triv]
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, whiskerLeft_comp_tensorHom_assoc]
      have hmid :
          (Scheme.Modules.pullback s).map (α_ (tensorPow K m).obj L.obj K.obj).inv ≫
            (Scheme.Modules.pullback s).map ((β_ (tensorPow K m).obj L.obj).hom ▷ K.obj) ≫
            (Scheme.Modules.pullback s).map (α_ L.obj (tensorPow K m).obj K.obj).hom ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) L.obj
              ((tensorPow K m).obj ⊗ K.obj) ≫
            (α.hom ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) (tensorPow K m).obj
              K.obj ≫ ((powTriv β m).hom ⊗ₘ β.hom) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫
            (λ_ (𝟙_ T.Modules)).hom =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) (tensorPow K m).obj (L.obj ⊗ K.obj) ≫
            ((powTriv β m).hom ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) L.obj K.obj ≫
              (α.hom ⊗ₘ β.hom) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫ (λ_ (𝟙_ T.Modules)).hom := by
        rw [pullback_assoc_triv, ← Functor.OplaxMonoidal.δ_natural_left_assoc,
          whiskerRight_comp_tensorHom_assoc, pullback_braid_triv, pullback_assoc_inv_triv]
      have hmid' :
          (Scheme.Modules.pullback s).map ((α_ (tensorPow K m).obj L.obj K.obj).inv ≫
              (β_ (tensorPow K m).obj L.obj).hom ▷ K.obj ≫
              (α_ L.obj (tensorPow K m).obj K.obj).hom) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) L.obj
              ((tensorPow K m).obj ⊗ K.obj) ≫
            (α.hom ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) (tensorPow K m).obj
              K.obj ≫ ((powTriv β m).hom ⊗ₘ β.hom) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫
            (λ_ (𝟙_ T.Modules)).hom =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) (tensorPow K m).obj (L.obj ⊗ K.obj) ≫
            ((powTriv β m).hom ⊗ₘ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s) L.obj K.obj ≫
              (α.hom ⊗ₘ β.hom) ≫ (λ_ (𝟙_ T.Modules)).hom)) ≫ (λ_ (𝟙_ T.Modules)).hom := by
        simp only [Functor.map_comp, Category.assoc]; exact hmid
      rw [hmid', pullback_assoc_triv]
    dsimp only [tensorPowTensorIso, powTriv, tensorPow]
    conv_lhs => dsimp only [tensorTriv]
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Functor.mapIso_hom, asIso_hom, tensorIso_hom, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_map_assoc]
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_map_assoc, ← tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    change _ = (Scheme.Modules.pullback s).map
        (InvertibleSheaf.tensorProductObjIso (tensorPow (InvertibleSheaf.tensorProduct L K) m)
          (InvertibleSheaf.tensorProduct L K)).hom ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback s)
        (tensorPow (InvertibleSheaf.tensorProduct L K) m).obj
        (InvertibleSheaf.tensorProduct L K).obj ≫
      ((powTriv (tensorTriv α β) m).hom ⊗ₘ (tensorTriv α β).hom) ≫ (λ_ (𝟙_ T.Modules)).hom
    rw [hswap, ← ih]
    simp only [tensorTriv, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, tensorIso_hom]
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Functor.map_comp, Category.assoc]

/-- Pullback comparison isomorphism for `tensorPow`:
`(pullback u).obj (tensorPow L m).obj ≅
(tensorPow ((InvertibleSheaf.pullback u).obj L) m).obj`. -/
def pullbackTensorPowIso {W Y : Scheme.{0}} (u : W ⟶ Y) (L : InvertibleSheaf Y) :
    (m : ℕ) → (Scheme.Modules.pullback u).obj (tensorPow L m).obj ≅
      (tensorPow ((InvertibleSheaf.pullback u).obj L) m).obj
  | 0 => Scheme.Modules.pullbackObjUnitIso u
  | m + 1 =>
    (Scheme.Modules.pullback u).mapIso (InvertibleSheaf.tensorProductObjIso (tensorPow L m) L) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback u) (tensorPow L m).obj L.obj) ≪≫
      (pullbackTensorPowIso u L m ⊗ᵢ eqToIso (InvertibleSheaf.pullback_obj_obj u L).symm) ≪≫
      (InvertibleSheaf.tensorProductObjIso
        (tensorPow ((InvertibleSheaf.pullback u).obj L) m)
        ((InvertibleSheaf.pullback u).obj L)).symm

/-- A concrete `p`-power torsion tower of invertible sheaves on a scheme `X`. -/
structure LineBundlePowerTower (p : ℕ) (X : Scheme.{0}) where
  /-- Level-`n` invertible sheaf `L_n` on `X`. -/
  bundle : ℕ → InvertibleSheaf X
  /-- Trivialization at level `0`. -/
  trivZero : (bundle 0).obj ≅ 𝟙_ X.Modules
  /-- Compatibility `L_{n + 1}^{⊗ p} ≅ L_n`. -/
  powIso : ∀ n : ℕ, (tensorPow (bundle (n + 1)) p).obj ≅ (bundle n).obj

namespace LineBundlePowerTower

variable {p : ℕ} {X : Scheme.{0}}

/-- The Tate-module element in `T_p(Pic(X))` represented by a `LineBundlePowerTower`. -/
def toTateModule (τ : LineBundlePowerTower p X) :
    TateModule p (Additive (LineBundleClass X)) := by
  have hpow : ∀ n : ℕ, (LineBundleClass.mk (τ.bundle n)) ^ (p ^ n) = 1 := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_one]
      exact LineBundleClass.mk_eq_one_iff.mpr ⟨τ.trivZero⟩
    | succ n ih =>
      have h1 : (LineBundleClass.mk (τ.bundle (n + 1))) ^ p = LineBundleClass.mk (τ.bundle n) := by
        rw [← lineBundleClass_mk_tensorPow]
        exact LineBundleClass.mk_eq_mk_iff.mpr ⟨τ.powIso n⟩
      rw [pow_succ', pow_mul, h1, ih]
  refine TateModule.mk (fun n ↦ ⟨Additive.ofMul (LineBundleClass.mk (τ.bundle n)), ?_⟩) fun n ↦ ?_
  · rw [AddSubgroup.torsionBy.nsmul_iff]
    rw [← ofMul_pow, hpow n, ofMul_one]
  · apply Subtype.ext
    rw [tateModuleTransition_apply, ← ofMul_pow, ← lineBundleClass_mk_tensorPow]
    exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr ⟨τ.powIso n⟩)

/-- Every element of `T_p(Pic(X))` is represented by a `LineBundlePowerTower p X`. -/
theorem exists_of_tateModule (t : TateModule p (Additive (LineBundleClass X))) :
    ∃ τ : LineBundlePowerTower p X, τ.toTateModule = t := by
  choose L hL using fun n : ℕ ↦
    LineBundleClass.mk_surjective ((TateModule.proj n t).1.toMul)
  have h0 : Nonempty ((L 0).obj ≅ 𝟙_ X.Modules) := by
    rw [← LineBundleClass.mk_eq_one_iff, hL 0]
    have ht0 : (TateModule.proj 0 t).1 = 0 := by
      have := AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj 0 t).2
      simpa using this
    exact congrArg Additive.toMul ht0
  have hpow (n : ℕ) : Nonempty ((tensorPow (L (n + 1)) p).obj ≅ (L n).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, lineBundleClass_mk_tensorPow, hL (n + 1), hL n]
    have hsucc := congrArg Subtype.val (TateModule.proj_succ t n)
    rw [tateModuleTransition_apply] at hsucc
    simpa only [toMul_nsmul] using congrArg Additive.toMul hsucc
  refine ⟨⟨L, Classical.choice h0, fun n ↦ Classical.choice (hpow n)⟩, ?_⟩
  apply TateModule.ext; intro n; apply Subtype.ext
  simp only [toTateModule, TateModule.proj_mk]; rw [hL n]; rfl

/-- Tensor product of two `LineBundlePowerTower`s, representing `t₁ + t₂`. -/
def tensor (τ₁ τ₂ : LineBundlePowerTower p X) : LineBundlePowerTower p X where
  bundle n := InvertibleSheaf.tensorProduct (τ₁.bundle n) (τ₂.bundle n)
  trivZero := InvertibleSheaf.tensorProductObjIso _ _ ≪≫
    (τ₁.trivZero ⊗ᵢ τ₂.trivZero) ≪≫ λ_ (𝟙_ X.Modules)
  powIso n := tensorPowTensorIso _ _ p ≪≫ InvertibleSheaf.tensorProductObjIso _ _ ≪≫
    (τ₁.powIso n ⊗ᵢ τ₂.powIso n) ≪≫ (InvertibleSheaf.tensorProductObjIso _ _).symm

theorem toTateModule_tensor (τ₁ τ₂ : LineBundlePowerTower p X) :
    (τ₁.tensor τ₂).toTateModule = τ₁.toTateModule + τ₂.toTateModule := by
  apply TateModule.ext; intro n; apply Subtype.ext
  simp only [toTateModule, tensor, map_add, AddSubgroup.coe_add, TateModule.proj_mk]
  rw [LineBundleClass.mk_tensorProduct, ofMul_mul]

/-- Pullback of a `LineBundlePowerTower` along any scheme morphism `u : W ⟶ X`. -/
def pullback {W : Scheme.{0}} (u : W ⟶ X) (τ : LineBundlePowerTower p X) :
    LineBundlePowerTower p W where
  bundle n := (InvertibleSheaf.pullback u).obj (τ.bundle n)
  trivZero := (Scheme.Modules.pullback u).mapIso τ.trivZero ≪≫ Scheme.Modules.pullbackObjUnitIso u
  powIso n := (pullbackTensorPowIso u (τ.bundle (n + 1)) p).symm ≪≫
    (Scheme.Modules.pullback u).mapIso (τ.powIso n)

theorem toTateModule_pullback [Fact p.Prime] {W : Scheme.{0}} (u : W ⟶ X)
    (τ : LineBundlePowerTower p X) :
    (τ.pullback u).toTateModule =
      TateModule.mapLinearMap (p := p) (LineBundleClass.pullbackHom u).toAdditive
        τ.toTateModule := by
  apply TateModule.ext; intro n; apply Subtype.ext
  simp only [toTateModule, pullback, TateModule.mapLinearMap_apply, TateModule.proj_map,
    TateModule.proj_mk, TateModule.levelMap_apply]
  change Additive.ofMul (LineBundleClass.mk ((InvertibleSheaf.pullback u).obj (τ.bundle n))) =
    (LineBundleClass.pullbackHom u).toAdditive (Additive.ofMul (LineBundleClass.mk (τ.bundle n)))
  rw [MonoidHom.coe_toAdditive, Function.comp_apply, Function.comp_apply, toMul_ofMul,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]

/-- A strict isomorphism between two `LineBundlePowerTower`s on `X`. -/
structure TowerIso (τ₁ τ₂ : LineBundlePowerTower p X) where
  /-- Level-`n` bundle isomorphism `e_n : L_{1,n} ≅ L_{2,n}`. -/
  iso : ∀ n : ℕ, (τ₁.bundle n).obj ≅ (τ₂.bundle n).obj
  /-- Compatibility with `trivZero`. -/
  commZero : (iso 0).hom ≫ τ₂.trivZero.hom = τ₁.trivZero.hom
  /-- Compatibility with `powIso`. -/
  commPow : ∀ n : ℕ, (tensorPowIso (iso (n + 1)) p).hom ≫ (τ₂.powIso n).hom =
    (τ₁.powIso n).hom ≫ (iso n).hom

private lemma globalSectionsSmul_tensor_appTop_eq {X U : Scheme.{0}} (ι : U ⟶ X)
    (M N : InvertibleSheaf X) (r s c : Γ(X, ⊤))
    (hφ_eq : (Scheme.Modules.globalSectionsSmul M.obj r ⊗ₘ
        Scheme.Modules.globalSectionsSmul N.obj s) =
      Scheme.Modules.globalSectionsSmul (M.obj ⊗ N.obj) c)
    (eM : (Scheme.Modules.pullback ι).obj M.obj ≅ 𝟙_ U.Modules)
    (eN : (Scheme.Modules.pullback ι).obj N.obj ≅ 𝟙_ U.Modules) :
    ι.appTop c = ι.appTop (r * s) := by
  let eTot : (Scheme.Modules.pullback ι).obj (M.obj ⊗ N.obj) ≅ 𝟙_ U.Modules :=
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) M.obj N.obj) ≪≫
      (eM ⊗ᵢ eN) ≪≫ λ_ (𝟙_ U.Modules)
  have hpull := congrArg (Scheme.Modules.pullback ι).map hφ_eq
  rw [Scheme.Modules.pullback_map_globalSectionsSmul] at hpull
  have hconj : Scheme.Modules.globalSectionsSmul (𝟙_ U.Modules) (ι.appTop c) =
      Scheme.Modules.globalSectionsSmul (𝟙_ U.Modules) (ι.appTop r * ι.appTop s) := by
    have h1 : eTot.inv ≫
        (Scheme.Modules.pullback ι).map
          (Scheme.Modules.globalSectionsSmul M.obj r ⊗ₘ
            Scheme.Modules.globalSectionsSmul N.obj s) ≫ eTot.hom =
        Scheme.Modules.globalSectionsSmul (𝟙_ U.Modules) (ι.appTop c) := by
      rw [hpull, Scheme.Modules.globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
    rw [← h1]
    simp only [eTot, Iso.trans_hom, Iso.trans_inv, asIso_hom, asIso_inv,
      tensorIso_hom, tensorIso_inv, Category.assoc]
    rw [← Functor.OplaxMonoidal.δ_natural_assoc, Scheme.Modules.pullback_map_globalSectionsSmul,
      Scheme.Modules.pullback_map_globalSectionsSmul, tensorHom_comp_tensorHom_assoc,
      Scheme.Modules.globalSectionsSmul_naturality, Scheme.Modules.globalSectionsSmul_naturality,
      ← tensorHom_comp_tensorHom_assoc, globalSectionsSmul_tensor_leftUnitor,
      IsIso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [map_mul]
  exact Scheme.Modules.globalSectionsAction_injective (𝟙_ U.Modules)
    (by simpa [Scheme.Modules.globalSectionsAction_apply] using congrArg End.of hconj)

private lemma globalSectionsSmul_tensor_on_inter {X : Scheme.{0}} (M N : InvertibleSheaf X)
    (r s c : Γ(X, ⊤))
    (hφ_eq : (Scheme.Modules.globalSectionsSmul M.obj r ⊗ₘ
        Scheme.Modules.globalSectionsSmul N.obj s) =
      Scheme.Modules.globalSectionsSmul (M.obj ⊗ N.obj) c)
    (V₁ V₂ : X.Opens)
    (t₁ : SheafOfModules.free (R := X.ringCatSheaf.over V₁) PUnit ≅ M.obj.over V₁)
    (t₂ : SheafOfModules.free (R := X.ringCatSheaf.over V₂) PUnit ≅ N.obj.over V₂) :
    X.presheaf.map (homOfLE le_top : V₁ ⊓ V₂ ⟶ ⊤).op c =
      X.presheaf.map (homOfLE le_top : V₁ ⊓ V₂ ⟶ ⊤).op (r * s) := by
  let U : X.Opens := V₁ ⊓ V₂
  let eM_V : (Scheme.Modules.pullback V₁.ι).obj M.obj ≅ 𝟙_ (V₁ : Scheme).Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback V₁.ι).app M.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t₁).symm
  let eN_V : (Scheme.Modules.pullback V₂.ι).obj N.obj ≅ 𝟙_ (V₂ : Scheme).Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback V₂.ι).app N.obj).symm ≪≫
      (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t₂).symm
  let eM : (Scheme.Modules.pullback U.ι).obj M.obj ≅ 𝟙_ (U : Scheme).Modules :=
    pullTriv (Scheme.homOfLE_ι X (inf_le_left : U ≤ V₁)).symm M.obj eM_V
  let eN : (Scheme.Modules.pullback U.ι).obj N.obj ≅ 𝟙_ (U : Scheme).Modules :=
    pullTriv (Scheme.homOfLE_ι X (inf_le_right : U ≤ V₂)).symm N.obj eN_V
  have happ : U.ι.appTop c = U.ι.appTop (r * s) :=
    globalSectionsSmul_tensor_appTop_eq U.ι M N r s c hφ_eq eM eN
  have hcomp : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    change X.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) le_top).op ≫
      X.presheaf.map (eqToIso U.ι_image_top.symm).hom.op = _
    rw [← Functor.map_comp]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  have happ2 := congrArg U.topIso.hom happ
  change X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op c =
    X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (r * s)
  rw [← hcomp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact happ2

/-- On the tensor product of two invertible sheaves,
`globalSectionsSmul M r ⊗ₘ globalSectionsSmul N s`
equals `globalSectionsSmul (M ⊗ N) (r * s)`. -/
private lemma globalSectionsSmul_tensor {X : Scheme.{0}} (M N : InvertibleSheaf X)
    (r s : Γ(X, ⊤)) :
    (Scheme.Modules.globalSectionsSmul M.obj r ⊗ₘ Scheme.Modules.globalSectionsSmul N.obj s) =
      Scheme.Modules.globalSectionsSmul (M.obj ⊗ N.obj) (r * s) := by
  let MN : InvertibleSheaf X := InvertibleSheaf.tensorProduct M N
  let eMN : MN.obj ≅ M.obj ⊗ N.obj := InvertibleSheaf.tensorProductObjIso M N
  let φ : MN.obj ⟶ MN.obj :=
    eMN.hom ≫ (Scheme.Modules.globalSectionsSmul M.obj r ⊗ₘ
      Scheme.Modules.globalSectionsSmul N.obj s) ≫ eMN.inv
  obtain ⟨c, hc⟩ := Scheme.Modules.globalSectionsAction_surjective MN.obj (End.of φ)
  have hφ_eq : (Scheme.Modules.globalSectionsSmul M.obj r ⊗ₘ
      Scheme.Modules.globalSectionsSmul N.obj s) =
      Scheme.Modules.globalSectionsSmul (M.obj ⊗ N.obj) c := by
    have h1 : Scheme.Modules.globalSectionsSmul MN.obj c = φ := by
      simpa [Scheme.Modules.globalSectionsAction_apply] using hc
    have h2 : eMN.inv ≫ Scheme.Modules.globalSectionsSmul MN.obj c ≫ eMN.hom =
        Scheme.Modules.globalSectionsSmul (M.obj ⊗ N.obj) c := by
      rw [Scheme.Modules.globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]
    rw [← h2, h1]
    simp only [φ, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  suffices hcrs : c = r * s by rw [hφ_eq, hcrs]
  choose V₁ t₁ hxV₁ using fun x : X ↦ Scheme.Modules.exists_mem_trivialization M.obj x
  choose V₂ t₂ hxV₂ using fun x : X ↦ Scheme.Modules.exists_mem_trivialization N.obj x
  let U (x : X) : X.Opens := V₁ x ⊓ V₂ x
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV₁ x, hxV₂ x⟩
  exact X.sheaf.eq_of_locally_eq' U ⊤ (fun _ ↦ homOfLE le_top) hcover c (r * s) fun x ↦
    globalSectionsSmul_tensor_on_inter M N r s c hφ_eq (V₁ x) (V₂ x) (t₁ x) (t₂ x)

/-- Whenever `Γ(X, ⊤)ˣ` is `p`-divisible (e.g. on a smooth proper geometrically connected curve
over an algebraically closed field), ANY two `LineBundlePowerTower`s representing the same element
of `T_p(Pic(X))` admit a strict `TowerIso`. -/
theorem exists_towerIso_of_toTateModule_eq
    (hdiv : ∀ u : Γ(X, ⊤)ˣ, ∃ v : Γ(X, ⊤)ˣ, v ^ p = u)
    {τ₁ τ₂ : LineBundlePowerTower p X} (heq : τ₁.toTateModule = τ₂.toTateModule) :
    Nonempty (TowerIso τ₁ τ₂) := by
  have hmk (n : ℕ) : Nonempty ((τ₁.bundle n).obj ≅ (τ₂.bundle n).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff]
    have h := congrArg (fun x ↦ Additive.toMul (TateModule.proj n x).1) heq
    simpa only [toTateModule, TateModule.proj_mk, toMul_ofMul] using h
  have hstep : ∀ (n : ℕ) (e_n : (τ₁.bundle n).obj ≅ (τ₂.bundle n).obj),
      ∃ e_succ : (τ₁.bundle (n + 1)).obj ≅ (τ₂.bundle (n + 1)).obj,
        (tensorPowIso e_succ p).hom ≫ (τ₂.powIso n).hom = (τ₁.powIso n).hom ≫ e_n.hom := by
    intro n e_n
    obtain ⟨f⟩ := hmk (n + 1)
    let lhs : (tensorPow (τ₁.bundle (n + 1)) p).obj ≅ (τ₂.bundle n).obj :=
      tensorPowIso f p ≪≫ τ₂.powIso n
    let rhs : (tensorPow (τ₁.bundle (n + 1)) p).obj ≅ (τ₂.bundle n).obj :=
      τ₁.powIso n ≪≫ e_n
    let aut : Aut (τ₂.bundle n).obj := Aut.of (lhs.symm ≪≫ rhs)
    let u : Γ(X, ⊤)ˣ :=
      (Scheme.Modules.unitsGlobalSectionsMulEquivAut (τ₂.bundle n).obj).symm aut
    obtain ⟨v, hv⟩ := hdiv u
    let f' : (τ₁.bundle (n + 1)).obj ≅ (τ₂.bundle (n + 1)).obj :=
      f ≪≫ asIso (Scheme.Modules.globalSectionsSmul (τ₂.bundle (n + 1)).obj v)
    have hpow_smul : ∀ m : ℕ, (tensorPowIso f' m).hom =
        (tensorPowIso f m).hom ≫
          Scheme.Modules.globalSectionsSmul (tensorPow (τ₂.bundle (n + 1)) m).obj (v ^ m) := by
      intro m
      induction m with
      | zero =>
        dsimp only [tensorPowIso, tensorPow]
        rw [Iso.refl_hom, pow_zero, Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
      | succ m ih =>
        dsimp only [tensorPowIso, tensorPow]
        simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, ih, f', asIso_hom,
          ← tensorHom_comp_tensorHom_assoc, globalSectionsSmul_tensor, Category.assoc]
        rw [Scheme.Modules.globalSectionsSmul_naturality, pow_succ]
    refine ⟨f', ?_⟩
    rw [hpow_smul p, Category.assoc, Scheme.Modules.globalSectionsSmul_naturality, ← Category.assoc,
      ← Units.val_pow_eq_pow_val, hv]
    have hu_eq := Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm
      (M := (τ₂.bundle n).obj) aut
    change Scheme.Modules.globalSectionsSmul (τ₂.bundle n).obj u = lhs.inv ≫ rhs.hom at hu_eq
    rw [hu_eq]
    simp [lhs, rhs]
  let build : (n : ℕ) → (τ₁.bundle n).obj ≅ (τ₂.bundle n).obj :=
    Nat.rec (τ₁.trivZero ≪≫ τ₂.trivZero.symm) (fun n e_n ↦ Classical.choose (hstep n e_n))
  refine ⟨⟨build, by simp [build], fun n ↦ Classical.choose_spec (hstep n (build n))⟩⟩

end LineBundlePowerTower

/-! ### Section 4b: Normalized Trivialization Towers and the Test-Ring Kummer Cocycle -/

section KummerCocycleConstruction

/-- Base-change scheme `Y ×_{Spec R} Spec Ω` of `Y : Over (Spec R)`. For `Y = xOneScheme L h4`,
this is definitionally `xOneFiber L h4 Ω`. -/
abbrev baseChangeScheme (R : CommRingCat.{0}) (Ω : Type) [CommRing Ω] [Algebra R Ω]
    (Y : Over (Spec R)) : Scheme.{0} :=
  Limits.pullback Y.hom (Spec.map (CommRingCat.ofHom (algebraMap R Ω)))

/-- Base-change morphism `W_Ω ⟶ Y_Ω` induced by `u : W ⟶ Y` in `Over (Spec R)`. -/
@[expose] def baseChangeSchemeMap {R : CommRingCat.{0}} (Ω : Type) [CommRing Ω] [Algebra R Ω]
    {W Y : Over (Spec R)} (u : W ⟶ Y) :
    baseChangeScheme R Ω W ⟶ baseChangeScheme R Ω Y :=
  pullback.lift (pullback.fst _ _ ≫ u.left) (pullback.snd _ _) (by
    rw [Category.assoc, Over.w u]; exact pullback.condition)

/-- Base-change Galois scheme automorphism `Y_Ω ⟶ Y_Ω` induced by `g : Ω ≃ₐ[R] Ω`. -/
@[expose] def baseChangeGaloisHom {R : CommRingCat.{0}} {Ω : Type} [CommRing Ω] [Algebra R Ω]
    (Y : Over (Spec R)) (g : Ω ≃ₐ[R] Ω) :
    baseChangeScheme R Ω Y ⟶ baseChangeScheme R Ω Y :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom g.toRingHom))
    (by
      rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcomm : g.toRingHom.comp (algebraMap R Ω) = algebraMap R Ω :=
        RingHom.ext fun r ↦ g.commutes r
      rw [hcomm]; exact pullback.condition)


/-- A normalized trivialization tower of `τ : LineBundlePowerTower p X` along `s : Spec B ⟶ X`. -/
@[ext] structure NormTrivTower {p : ℕ} {X : Scheme.{0}} (τ : LineBundlePowerTower p X)
    {B : CommRingCat.{0}} (s : Spec B ⟶ X) where
  /-- Trivialization of `s^* L_n` over `Spec B`. -/
  triv : ∀ n : ℕ, (Scheme.Modules.pullback s).obj (τ.bundle n).obj ≅ 𝟙_ (Spec B).Modules
  /-- Normalization at level `0`. -/
  triv_zero : triv 0 = (Scheme.Modules.pullback s).mapIso τ.trivZero ≪≫
    Scheme.Modules.pullbackObjUnitIso s
  /-- Normalization `triv (n + 1)^{⊗ p} = s^*(τ.powIso n) ≪≫ triv n`. -/
  triv_pow : ∀ n : ℕ, powTriv (triv (n + 1)) p =
    (Scheme.Modules.pullback s).mapIso (τ.powIso n) ≪≫ triv n


/-- Canonical `RootUnitTower p B` comparing two `NormTrivTower`s of `τ` at `s : Spec B ⟶ X`. -/
def normTrivRatio {p : ℕ} {X : Scheme.{0}} {τ : LineBundlePowerTower p X} {B : CommRingCat.{0}}
    {s : Spec B ⟶ X} (α β : NormTrivTower τ s) : RootUnitTower p B where
  val n := Units.map (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.toMonoidHom
    (trivRatio (α.triv n) (β.triv n))
  val_zero := by rw [α.triv_zero, β.triv_zero, trivRatio_refl, map_one]
  val_pow_succ n := by
    rw [← map_pow, ← trivRatio_powTriv, α.triv_pow, β.triv_pow, trivRatio_precomp]

@[simp] theorem normTrivRatio_refl {p : ℕ} {X : Scheme.{0}} {τ : LineBundlePowerTower p X}
    {B : CommRingCat.{0}} {s : Spec B ⟶ X} (α : NormTrivTower τ s) : normTrivRatio α α = 1 :=
  RootUnitTower.ext (funext fun n ↦ by
    change Units.map _ (trivRatio (α.triv n) (α.triv n)) = 1; rw [trivRatio_refl, map_one])

theorem normTrivRatio_trans {p : ℕ} {X : Scheme.{0}} {τ : LineBundlePowerTower p X}
    {B : CommRingCat.{0}} {s : Spec B ⟶ X} (α β γ : NormTrivTower τ s) :
    normTrivRatio α γ = normTrivRatio α β * normTrivRatio β γ :=
  RootUnitTower.ext (funext fun n ↦ by
    change Units.map _ (trivRatio (α.triv n) (γ.triv n)) =
      Units.map _ (trivRatio (α.triv n) (β.triv n)) * Units.map _ (trivRatio (β.triv n) (γ.triv n))
    rw [trivRatio_trans (α.triv n) (β.triv n) (γ.triv n), map_mul])

/-- Pullback of a `NormTrivTower` along `Spec.map f : Spec B' ⟶ Spec B`. -/
def normTrivPull {p : ℕ} {X : Scheme.{0}} {τ : LineBundlePowerTower p X}
    {B B' : CommRingCat.{0}} {f : B ⟶ B'} {s' : Spec B' ⟶ X} {s : Spec B ⟶ X}
    (w : s' = Spec.map f ≫ s) (α : NormTrivTower τ s) : NormTrivTower τ s' where
  triv n := pullTriv w (τ.bundle n).obj (α.triv n)
  triv_zero := by
    ext1
    have h0 := pullTriv_naturality w τ.trivZero
      ((Scheme.Modules.pullback s).mapIso τ.trivZero ≪≫ Scheme.Modules.pullbackObjUnitIso s)
      (Scheme.Modules.pullbackObjUnitIso s) rfl
    rw [← α.triv_zero] at h0
    have hunit : pullTriv w (𝟙_ X.Modules) (Scheme.Modules.pullbackObjUnitIso s) =
        Scheme.Modules.pullbackObjUnitIso s' :=
      pullTriv_powTriv w (L := τ.bundle 0) (α.triv 0) 0
    rw [hunit] at h0
    exact h0.symm
  triv_pow n := by
    rw [← pullTriv_powTriv w (α.triv (n + 1)) p, α.triv_pow n]
    ext1
    exact (pullTriv_naturality w (τ.powIso n)
      ((Scheme.Modules.pullback s).mapIso (τ.powIso n) ≪≫ α.triv n) (α.triv n) rfl).symm

theorem normTrivPull_comp {p : ℕ} {X : Scheme.{0}} {τ : LineBundlePowerTower p X}
    {B B' B'' : CommRingCat.{0}} {f : B ⟶ B'} {g : B' ⟶ B''}
    {s : Spec B ⟶ X} {s' : Spec B' ⟶ X} {s'' : Spec B'' ⟶ X}
    (w : s' = Spec.map f ≫ s) (w' : s'' = Spec.map g ≫ s')
    (w'' : s'' = Spec.map (f ≫ g) ≫ s) (α : NormTrivTower τ s) :
    normTrivPull w'' α = normTrivPull w' (normTrivPull w α) := by
  refine NormTrivTower.ext (funext fun n ↦ ?_)
  dsimp only [normTrivPull]
  have hpull_eq : ∀ {g₁ g₂ : Spec B'' ⟶ Spec B} (_ : g₁ = g₂)
      (w₁ : s'' = g₁ ≫ s) (w₂ : s'' = g₂ ≫ s),
      pullTriv w₁ (τ.bundle n).obj (α.triv n) = pullTriv w₂ (τ.bundle n).obj (α.triv n) := by
    rintro g₁ _ rfl _ _; rfl
  have hspec : Spec.map (f ≫ g) = Spec.map g ≫ Spec.map f := Spec.map_comp f g
  exact (hpull_eq hspec w'' (by rwa [← hspec])).trans
    (pullTriv_comp w w' (by rwa [← hspec]) (τ.bundle n).obj (α.triv n))

theorem normTrivRatio_pull {p : ℕ} {X : Scheme.{0}} {τ : LineBundlePowerTower p X}
    {B B' : CommRingCat.{0}} {f : B ⟶ B'} {s' : Spec B' ⟶ X} {s : Spec B ⟶ X}
    (w : s' = Spec.map f ≫ s) (α β : NormTrivTower τ s) :
    normTrivRatio (normTrivPull w α) (normTrivPull w β) = (normTrivRatio α β).map f.hom := by
  refine RootUnitTower.ext (funext fun n ↦ Units.ext ?_)
  rw [RootUnitTower.map_val]
  dsimp only [normTrivRatio, normTrivPull]
  rw [trivRatio_pullTriv]
  simp only [Units.coe_map]
  exact congrArg (fun k : Γ(Spec B, ⊤) ⟶ B' ↦ k.hom (trivRatio (α.triv n) (β.triv n)))
    (Scheme.ΓSpecIso_naturality f)

/-- Tensor product of `NormTrivTower`s for `τ₁.tensor τ₂`. -/
def normTrivTensor {p : ℕ} {X : Scheme.{0}} {τ₁ τ₂ : LineBundlePowerTower p X}
    {B : CommRingCat.{0}} {s : Spec B ⟶ X} (α₁ : NormTrivTower τ₁ s) (α₂ : NormTrivTower τ₂ s) :
    NormTrivTower (τ₁.tensor τ₂) s where
  triv n := tensorTriv (α₁.triv n) (α₂.triv n)
  triv_zero := by
    ext1
    dsimp only [tensorTriv, LineBundlePowerTower.tensor]
    simp only [α₁.triv_zero, α₂.triv_zero, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      tensorIso_hom, Functor.map_comp, Category.assoc]
    rw [← tensorHom_comp_tensorHom_assoc, Functor.OplaxMonoidal.δ_natural_assoc,
      ← Scheme.Modules.pullback_η, Functor.OplaxMonoidal.δ_comp_η_tensorHom_assoc,
      ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  triv_pow n := by
    ext1
    dsimp only [LineBundlePowerTower.tensor]
    rw [← tensorPowTensorIso_powTriv (α₁.triv (n + 1)) (α₂.triv (n + 1)) p,
      α₁.triv_pow n, α₂.triv_pow n]
    simp only [tensorTriv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
      tensorIso_hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [← tensorHom_comp_tensorHom_assoc, Functor.OplaxMonoidal.δ_natural_assoc]

theorem normTrivRatio_tensor {p : ℕ} {X : Scheme.{0}} {τ₁ τ₂ : LineBundlePowerTower p X}
    {B : CommRingCat.{0}} {s : Spec B ⟶ X}
    (α₁ β₁ : NormTrivTower τ₁ s) (α₂ β₂ : NormTrivTower τ₂ s) :
    normTrivRatio (normTrivTensor α₁ α₂) (normTrivTensor β₁ β₂) =
      normTrivRatio α₁ β₁ * normTrivRatio α₂ β₂ :=
  RootUnitTower.ext (funext fun n ↦ by
    change Units.map _ (trivRatio (tensorTriv (α₁.triv n) (α₂.triv n))
        (tensorTriv (β₁.triv n) (β₂.triv n))) =
      Units.map _ (trivRatio (α₁.triv n) (β₁.triv n)) *
        Units.map _ (trivRatio (α₂.triv n) (β₂.triv n))
    rw [trivRatio_tensorTriv, map_mul])

/-- Transport of a `NormTrivTower` along a strict `TowerIso e : TowerIso τ₁ τ₂`. -/
def normTrivOfTowerIso {p : ℕ} {X : Scheme.{0}} {τ₁ τ₂ : LineBundlePowerTower p X}
    (e : τ₁.TowerIso τ₂) {B : CommRingCat.{0}} {s : Spec B ⟶ X} (α : NormTrivTower τ₂ s) :
    NormTrivTower τ₁ s where
  triv n := (Scheme.Modules.pullback s).mapIso (e.iso n) ≪≫ α.triv n
  triv_zero := by
    ext1; simp only [Iso.trans_hom, Functor.mapIso_hom, α.triv_zero, ← Functor.map_comp_assoc,
      e.commZero]
  triv_pow n := by
    ext1
    rw [← tensorPowIso_powTriv (e.iso (n + 1))
      ((Scheme.Modules.pullback s).mapIso (e.iso (n + 1)) ≪≫ α.triv (n + 1)) (α.triv (n + 1))
      rfl p, α.triv_pow n]
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Functor.map_comp_assoc, e.commPow, Functor.map_comp_assoc]

/-- Transport of a `NormTrivTower` along a scheme pullback `u : W ⟶ X`. -/
def normTrivPullbackScheme {p : ℕ} {W X : Scheme.{0}} (u : W ⟶ X)
    {τ : LineBundlePowerTower p X} {B : CommRingCat.{0}} {s : Spec B ⟶ W}
    (α : NormTrivTower τ (s ≫ u)) : NormTrivTower (τ.pullback u) s where
  triv n := (Scheme.Modules.pullbackComp s u).app (τ.bundle n).obj ≪≫ α.triv n
  triv_zero := by
    ext1; dsimp only [LineBundlePowerTower.pullback]; rw [α.triv_zero]
    change (Scheme.Modules.pullbackComp s u).hom.app (τ.bundle 0).obj ≫
        (Scheme.Modules.pullback (s ≫ u)).map τ.trivZero.hom ≫
        (Scheme.Modules.pullbackObjUnitIso (s ≫ u)).hom =
      (Scheme.Modules.pullback s).map
          ((Scheme.Modules.pullback u).map τ.trivZero.hom ≫
            (Scheme.Modules.pullbackObjUnitIso u).hom) ≫
        (Scheme.Modules.pullbackObjUnitIso s).hom
    rw [Functor.map_comp, Category.assoc]
    have hnat := (Scheme.Modules.pullbackComp s u).hom.naturality τ.trivZero.hom
    simp only [Functor.comp_map] at hnat
    rw [← reassoc_of% hnat, ← Scheme.Modules.pullbackObjUnitIso_comp s u, Iso.hom_inv_id_app_assoc]
  triv_pow n := by
    have hpow : ∀ (L : InvertibleSheaf X) (β : (Scheme.Modules.pullback (s ≫ u)).obj L.obj ≅
        𝟙_ (Spec B).Modules) (m : ℕ),
        (Scheme.Modules.pullback s).map (pullbackTensorPowIso u L m).hom ≫
          (powTriv (L := (InvertibleSheaf.pullback u).obj L)
            ((Scheme.Modules.pullbackComp s u).app L.obj ≪≫ β) m).hom =
        (Scheme.Modules.pullbackComp s u).hom.app (tensorPow L m).obj ≫ (powTriv β m).hom := by
      intro L β m
      let βu : (Scheme.Modules.pullback s).obj ((InvertibleSheaf.pullback u).obj L).obj ≅
          𝟙_ (Spec B).Modules :=
        (Scheme.Modules.pullbackComp s u).app L.obj ≪≫ β
      change (Scheme.Modules.pullback s).map (pullbackTensorPowIso u L m).hom ≫
          (powTriv (L := (InvertibleSheaf.pullback u).obj L) βu m).hom = _
      induction m with
      | zero =>
        dsimp only [pullbackTensorPowIso, powTriv, tensorPow]
        rw [← Scheme.Modules.pullbackObjUnitIso_comp s u, Iso.hom_inv_id_app_assoc]
      | succ m ih =>
        dsimp only [pullbackTensorPowIso, powTriv, tensorPow, tensorTriv]
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
          tensorIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
        have hr : (Scheme.Modules.pullback s).map
            (eqToHom (InvertibleSheaf.pullback_obj_obj u L).symm) ≫ βu.hom =
            (Scheme.Modules.pullbackComp s u).hom.app L.obj ≫ β.hom := by
          rw [eqToHom_map]
          change 𝟙 _ ≫ ((Scheme.Modules.pullbackComp s u).hom.app L.obj ≫ β.hom) = _
          exact Category.id_comp _
        rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
          hr, ih, ← tensorHom_comp_tensorHom_assoc,
          ← TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ_assoc s u]
        have hnat := (Scheme.Modules.pullbackComp s u).hom.naturality
          (InvertibleSheaf.tensorProductObjIso (tensorPow L m) L).hom
        simp only [Functor.comp_map] at hnat
        rw [← reassoc_of% hnat]
    ext1
    have hstep := hpow (τ.bundle (n + 1)) (α.triv (n + 1)) p
    have hinv : (powTriv (L := (InvertibleSheaf.pullback u).obj (τ.bundle (n + 1)))
        ((Scheme.Modules.pullbackComp s u).app (τ.bundle (n + 1)).obj ≪≫
          α.triv (n + 1)) p).hom =
        (Scheme.Modules.pullback s).map (pullbackTensorPowIso u (τ.bundle (n + 1)) p).inv ≫
          (Scheme.Modules.pullbackComp s u).hom.app (tensorPow (τ.bundle (n + 1)) p).obj ≫
          (powTriv (α.triv (n + 1)) p).hom := by
      rw [← hstep, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    dsimp only [LineBundlePowerTower.pullback]
    rw [hinv, α.triv_pow n]
    change (Scheme.Modules.pullback s).map (pullbackTensorPowIso u (τ.bundle (n + 1)) p).inv ≫
        (Scheme.Modules.pullbackComp s u).hom.app (tensorPow (τ.bundle (n + 1)) p).obj ≫
        (Scheme.Modules.pullback (s ≫ u)).map (τ.powIso n).hom ≫ (α.triv n).hom =
      (Scheme.Modules.pullback s).map
          ((pullbackTensorPowIso u (τ.bundle (n + 1)) p).inv ≫
            (Scheme.Modules.pullback u).map (τ.powIso n).hom) ≫
        (Scheme.Modules.pullbackComp s u).hom.app (τ.bundle n).obj ≫ (α.triv n).hom
    rw [Functor.map_comp, Category.assoc]
    have hnat := (Scheme.Modules.pullbackComp s u).hom.naturality (τ.powIso n).hom
    simp only [Functor.comp_map] at hnat
    rw [reassoc_of% hnat]

private theorem pullTriv_pullbackComp {T' T W X : Scheme.{0}} {s' : T' ⟶ W} {s : T ⟶ W}
    {g : T' ⟶ T} (w : s' = g ≫ s) (u : W ⟶ X) (M : X.Modules)
    (β : (Scheme.Modules.pullback (s ≫ u)).obj M ≅ 𝟙_ T.Modules) :
    pullTriv w ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullbackComp s u).app M ≪≫ β) =
      (Scheme.Modules.pullbackComp s' u).app M ≪≫
        pullTriv (by rw [w, Category.assoc]) M β := by
  ext1
  simp only [pullTriv, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

private theorem normTrivRatio_pullbackScheme {p : ℕ} {W X : Scheme.{0}} (u : W ⟶ X)
    {τ : LineBundlePowerTower p X} {B B' : CommRingCat.{0}} {f : B ⟶ B'}
    {sW : Spec B ⟶ W} {sW' : Spec B' ⟶ W} (wW : sW' = Spec.map f ≫ sW)
    {sX : Spec B ⟶ X} {sX' : Spec B' ⟶ X} (wX : sX' = Spec.map f ≫ sX)
    (h1 : sX = sW ≫ u) (h2 : sX' = sW' ≫ u)
    (α : NormTrivTower τ sX) (β : NormTrivTower τ sX') :
    normTrivRatio
        (normTrivPull wW (normTrivPullbackScheme u (h1 ▸ α)))
        (normTrivPullbackScheme u (h2 ▸ β)) =
      normTrivRatio (normTrivPull wX α) β := by
  subst h1; subst h2
  refine RootUnitTower.ext (funext fun n ↦ congrArg (Units.map _) ?_)
  change trivRatio
      (pullTriv wW ((Scheme.Modules.pullback u).obj (τ.bundle n).obj)
        ((Scheme.Modules.pullbackComp sW u).app (τ.bundle n).obj ≪≫ α.triv n))
      ((Scheme.Modules.pullbackComp sW' u).app (τ.bundle n).obj ≪≫ β.triv n) = _
  rw [pullTriv_pullbackComp, trivRatio_precomp]; rfl


private lemma normTrivRatio_pullback_eq_of_eq {p : ℕ} {W X : Scheme.{0}} (u : W ⟶ X)
    {τ : LineBundlePowerTower p X} {B B' : CommRingCat.{0}} {f : B ⟶ B'}
    {ι : Type*} (pt : ι → (Spec B' ⟶ X)) (β : ∀ i : ι, NormTrivTower τ (pt i))
    {sW : Spec B ⟶ W} {sW' : Spec B' ⟶ W} (wW : sW' = Spec.map f ≫ sW)
    {sX : Spec B ⟶ X} {i₁ i₂ : ι} (hi : i₂ = i₁)
    (wX : pt i₂ = Spec.map f ≫ sX) (h1 : sX = sW ≫ u) (h2 : pt i₁ = sW' ≫ u)
    (α : NormTrivTower τ sX) :
    normTrivRatio (normTrivPull wW (normTrivPullbackScheme u (h1 ▸ α)))
        (normTrivPullbackScheme u (h2 ▸ β i₁)) =
      normTrivRatio (normTrivPull wX α) (β i₂) := by
  subst hi; exact normTrivRatio_pullbackScheme u wW wX h1 h2 α (β i₂)


end KummerCocycleConstruction
end ConstructiveKummer
end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
