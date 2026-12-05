module

public import PaperLib.RepresentationTheory.FusionQuiver.TwistedDouble
public import PaperLib.RepresentationTheory.Rep.DrinfeldDouble.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Group

/-!
# Untwisted Recovery and $\mathbb{Z}/2\mathbb{Z}$ Witness for $D^\omega(G)$

Recovers `FDRep.DrinfeldDoubleRep k G` from
`TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k)` at `ω = 1` via a braided $k$-linear
strong monoidal equivalence, and builds a 2-dim witness over `Multiplicative (ZMod 2)` with
`zmodTwoTwistedOmega`.

## Main declarations

* `CategoryTheory.MonoidalCategory.TwistedDoubleRep.toDrinfeldDouble`, `fromDrinfeldDouble`,
  `CategoryTheory.MonoidalCategory.twistedDoubleTrivialEquivDrinfeldDouble`: braided equivalence.
* `CategoryTheory.MonoidalCategory.NormalizedThreeCocycle.zmodTwoTwistedOmega_transgressed_self`,
  `CategoryTheory.MonoidalCategory.TwistedDoubleRep.zmodTwoTwistedRep`, `zmodTwoTwistedWitness`,
  `zmodTwoTwistedWitness_rat`: 2-dimensional witness over char `≠ 2` and `ℚ`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory
open scoped TensorProduct BigOperators

universe u v

namespace CategoryTheory.MonoidalCategory

/-! ### Braided $k$-Linear Monoidal Recovery of `FDRep.DrinfeldDoubleRep k G` at `ω = 1` -/

namespace TwistedDoubleRep

section UntwistedRecovery

private abbrev TdTriv (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G] :=
  TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k)

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G]

private def trivialRep (X : TdTriv k G) : Representation k G X where
  toFun := X.ρ
  map_one' := X.ρ_one
  map_mul' x y := hom_ext_of_mem fun h v hv ↦ by simp [X.ρ_mul_apply_of_mem x y h hv]

private def shrinkEquiv (X : TdTriv k G) :
    (FDRep.ofShrink (trivialRep X) : Type u) ≃ₗ[k] (X : Type (max u v)) :=
  (FDRep.ofShrinkEquiv (trivialRep X)).toLinearEquiv

private lemma shrinkEquiv_ρ (X : TdTriv k G) (x : G) (v : FDRep.ofShrink (trivialRep X)) :
    shrinkEquiv X ((FDRep.ofShrink (trivialRep X)).ρ x v) = X.ρ x (shrinkEquiv X v) :=
  Representation.IntertwiningMap.isIntertwining
    (ρ := (FDRep.ofShrink (trivialRep X)).ρ) (σ := trivialRep X)
    (FDRep.ofShrinkEquiv (trivialRep X)).toIntertwiningMap x v

private lemma shrinkEquiv_symm_ρ (X : TdTriv k G) (x : G) (v : X) :
    (shrinkEquiv X).symm (X.ρ x v) =
      (FDRep.ofShrink (trivialRep X)).ρ x ((shrinkEquiv X).symm v) :=
  (shrinkEquiv X).injective (by simp [shrinkEquiv_ρ])

private def toDrinfeldDoubleObj (X : TdTriv k G) : FDRep.DrinfeldDoubleRep k G where
  rep := FDRep.ofShrink (trivialRep X)
  proj g := (shrinkEquiv X).symm.toLinearMap ∘ₗ X.proj g⁻¹ ∘ₗ (shrinkEquiv X).toLinearMap
  proj_comp_self g := LinearMap.ext fun v ↦ by simp
  proj_comp_of_ne g h hgh := LinearMap.ext fun v ↦ by
    simp [X.proj_proj_apply_of_ne (inv_inj.ne.mpr hgh)]
  sum_proj := LinearMap.ext fun v ↦ by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.id_apply, ← map_sum]
    have hsum : ∑ g : G, X.proj g⁻¹ (shrinkEquiv X v) = shrinkEquiv X v := by
      simpa using (Equiv.sum_comp (Equiv.inv G) (fun g ↦ X.proj g (shrinkEquiv X v))).trans
        (X.sum_proj_apply _)
    rw [hsum, LinearEquiv.symm_apply_apply]
  proj_conj x h := LinearMap.ext fun v ↦ (shrinkEquiv X).injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, shrinkEquiv_ρ,
      LinearEquiv.apply_symm_apply, X.ρ_proj_apply]; congr 2; group

variable (k G) in
/-- Functor `TwistedDoubleRep k G 1 ⥤ FDRep.DrinfeldDoubleRep k G` via `V'_g = V_{g⁻¹}`. -/
def toDrinfeldDouble :
    TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k) ⥤ FDRep.DrinfeldDoubleRep k G where
  obj := toDrinfeldDoubleObj
  map {X Y} φ := FDRep.DrinfeldDoubleRep.homMk
    ((shrinkEquiv Y).symm.toLinearMap ∘ₗ φ.hom.hom.hom ∘ₗ (shrinkEquiv X).toLinearMap)
    (fun x v ↦ by
      change (shrinkEquiv Y).symm (φ.hom.hom.hom (shrinkEquiv X
          ((FDRep.ofShrink (trivialRep X)).ρ x v))) = _
      rw [shrinkEquiv_ρ X x v, φ.comm_ρ_apply]; exact shrinkEquiv_symm_ρ Y x _)
    (fun g v ↦ by
      change (shrinkEquiv Y).symm (φ.hom.hom.hom (shrinkEquiv X ((shrinkEquiv X).symm
          (X.proj g⁻¹ (shrinkEquiv X v))))) = (shrinkEquiv Y).symm (Y.proj g⁻¹
        (shrinkEquiv Y ((shrinkEquiv Y).symm (φ.hom.hom.hom (shrinkEquiv X v)))))
      simp [φ.comm_proj_apply])
  map_id X := FDRep.DrinfeldDoubleRep.hom_ext_apply fun v ↦ by
    rw [FDRep.DrinfeldDoubleRep.homMk_f_apply]; exact (shrinkEquiv X).symm_apply_apply v
  map_comp {X Y Z} φ ψ := FDRep.DrinfeldDoubleRep.hom_ext_apply fun v ↦ by
    rw [FDRep.DrinfeldDoubleRep.homMk_f_apply, FDRep.DrinfeldDoubleRep.comp_f, Action.comp_hom,
      FGModuleCat.hom_hom_comp, LinearMap.comp_apply, FDRep.DrinfeldDoubleRep.homMk_f_apply,
      FDRep.DrinfeldDoubleRep.homMk_f_apply]
    exact congrArg (shrinkEquiv Z).symm
      (congrArg ψ.hom.hom.hom ((shrinkEquiv Y).apply_symm_apply _).symm)

/-- Underlying $k$-linear equivalence identifying `(toDrinfeldDouble k G).obj X` with `X`. -/
def toObjEquiv (X : TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k)) :
    ((toDrinfeldDouble k G).obj X : Type u) ≃ₗ[k] (X : Type (max u v)) := shrinkEquiv X

private lemma toDrinfeldDouble_rep_ρ (X : TdTriv k G) (x : G) (u : (toDrinfeldDouble k G).obj X) :
    ((toDrinfeldDouble k G).obj X).rep.ρ x u = (toObjEquiv X).symm (X.ρ x (toObjEquiv X u)) :=
  (toObjEquiv X).injective <| (shrinkEquiv_ρ X x u).trans
    (LinearEquiv.apply_symm_apply (toObjEquiv X) _).symm

private lemma toDrinfeldDouble_proj_apply (X : TdTriv k G) (g : G)
    (u : (toDrinfeldDouble k G).obj X) :
    ((toDrinfeldDouble k G).obj X).proj g u = (toObjEquiv X).symm (X.proj g⁻¹ (toObjEquiv X u)) :=
  rfl

private lemma toDrinfeldDouble_map_apply {X Y : TdTriv k G} (φ : X ⟶ Y)
    (u : (toDrinfeldDouble k G).obj X) :
    ((toDrinfeldDouble k G).map φ).f.hom.hom.hom u =
      (toObjEquiv Y).symm (φ.hom.hom.hom (toObjEquiv X u)) := rfl

instance instAdditiveToDrinfeldDouble : (toDrinfeldDouble k G).Additive where
  map_add {X Y} φ ψ := FDRep.DrinfeldDoubleRep.hom_ext_apply fun v ↦ by
    rw [toDrinfeldDouble_map_apply,
      show (φ + ψ).hom.hom.hom = φ.hom.hom.hom + ψ.hom.hom.hom from rfl,
      LinearMap.add_apply, map_add]; rfl

instance instLinearToDrinfeldDouble : (toDrinfeldDouble k G).Linear k where
  map_smul {X Y} φ c := FDRep.DrinfeldDoubleRep.hom_ext_apply fun v ↦ by
    rw [toDrinfeldDouble_map_apply, show (c • φ).hom.hom.hom = c • φ.hom.hom.hom from rfl,
      LinearMap.smul_apply, map_smul]; rfl

private def twistMap (X Y : TdTriv k G) (f : G → X →ₗ[k] X) : (X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y) :=
  ∑ b : G, TensorProduct.map (f b) (Y.proj b)

private lemma twistMap_tmul_of_mem (X Y : TdTriv k G) (f : G → X →ₗ[k] X) {b : G} (v : X) {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) : twistMap X Y f (v ⊗ₜ[k] w) = f b v ⊗ₜ[k] w := by
  rw [twistMap, LinearMap.sum_apply, Finset.sum_eq_single b]
  · simp [(Y.mem_gradeSubmodule_iff b w).mp hw]
  · intro c _ hcb; simp [Y.proj_apply_eq_zero_of_mem_gradeSubmodule hcb hw]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

private def twistHomLinear (X Y : TdTriv k G) : (X ⊗[k] Y) →ₗ[k] (X ⊗[k] Y) := twistMap X Y X.ρ

private lemma twistHomLinear_tmul_of_mem (X Y : TdTriv k G) {b : G} (v : X) {w : Y}
    (hw : w ∈ Y.gradeSubmodule b) : twistHomLinear X Y (v ⊗ₜ[k] w) = X.ρ b v ⊗ₜ[k] w :=
  twistMap_tmul_of_mem X Y X.ρ v hw

private def twistEquiv (X Y : TdTriv k G) : (X ⊗[k] Y) ≃ₗ[k] (X ⊗[k] Y) :=
  LinearEquiv.ofLinearMap (twistHomLinear X Y) (twistMap X Y (fun b ↦ X.ρ b⁻¹))
    (tensor_ext_of_mem fun a _ v _ hv hw ↦ by
      simp [twistMap_tmul_of_mem X Y _ v hw, twistHomLinear_tmul_of_mem X Y _ hw,
        X.ρ_mul_apply_of_mem _ _ a hv])
    (tensor_ext_of_mem fun a _ v _ hv hw ↦ by
      simp [twistHomLinear_tmul_of_mem X Y v hw, twistMap_tmul_of_mem X Y _ _ hw,
        X.ρ_mul_apply_of_mem _ _ a hv])

private lemma toDrinfeldDouble_mem_grade (X : TdTriv k G) {g : G}
    {u : (toDrinfeldDouble k G).obj X}
    (hu : u ∈ ((toDrinfeldDouble k G).obj X).gradeSubmodule g) :
    toObjEquiv X u ∈ X.gradeSubmodule g⁻¹ := by
  rw [FDRep.DrinfeldDoubleRep.mem_gradeSubmodule_iff, toDrinfeldDouble_proj_apply] at hu
  rw [mem_gradeSubmodule_iff]
  exact ((toObjEquiv X).apply_symm_apply _).symm.trans (congrArg (toObjEquiv X) hu)

private def unitToULift : (𝟙_ (FDRep.DrinfeldDoubleRep k G) : Type u) ≃ₗ[k]
    (𝟙_ (TdTriv k G) : Type (max u v)) where
  toFun := ULift.up; invFun := ULift.down
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private def ddTmul {A B : FDRep.DrinfeldDoubleRep k G} (a : A) (b : B) :
    (A ⊗ B : FDRep.DrinfeldDoubleRep k G) := a ⊗ₜ[k] b

private lemma ddComp_f_apply {A B C : FDRep.DrinfeldDoubleRep k G} (φ : A ⟶ B) (ψ : B ⟶ C)
    (a : A) : (φ ≫ ψ).f.hom.hom.hom a = ψ.f.hom.hom.hom (φ.f.hom.hom.hom a) := rfl

private lemma ddWhiskerRight_tmul {A₁ A₂ : FDRep.DrinfeldDoubleRep k G} (φ : A₁ ⟶ A₂)
    (B : FDRep.DrinfeldDoubleRep k G) (a : A₁) (b : B) :
    (φ ▷ B).f.hom.hom.hom (ddTmul a b) = ddTmul (φ.f.hom.hom.hom a) b := rfl

private lemma ddWhiskerLeft_tmul (A : FDRep.DrinfeldDoubleRep k G)
    {B₁ B₂ : FDRep.DrinfeldDoubleRep k G} (φ : B₁ ⟶ B₂) (a : A) (b : B₁) :
    (A ◁ φ).f.hom.hom.hom (ddTmul a b) = ddTmul a (φ.f.hom.hom.hom b) := rfl

private lemma ddAssoc_hom_tmul (A B C : FDRep.DrinfeldDoubleRep k G) (a : A) (b : B) (c : C) :
    (α_ A B C).hom.f.hom.hom.hom (ddTmul (ddTmul a b) c) = ddTmul a (ddTmul b c) := rfl

private lemma ddLeftUnitor_hom_tmul (A : FDRep.DrinfeldDoubleRep k G)
    (c : 𝟙_ (FDRep.DrinfeldDoubleRep k G)) (a : A) :
    (λ_ A).hom.f.hom.hom.hom (ddTmul c a) = (unitToULift (k := k) (G := G) c).down • a := rfl

private lemma ddRightUnitor_hom_tmul (A : FDRep.DrinfeldDoubleRep k G) (a : A)
    (c : 𝟙_ (FDRep.DrinfeldDoubleRep k G)) :
    (ρ_ A).hom.f.hom.hom.hom (ddTmul a c) = (unitToULift (k := k) (G := G) c).down • a := rfl

private lemma ddRep_ρ_tmul (A B : FDRep.DrinfeldDoubleRep k G) (x : G) (a : A) (b : B) :
    (A ⊗ B).rep.ρ x (ddTmul a b) = ddTmul (A.rep.ρ x a) (B.rep.ρ x b) := rfl

private lemma drinfeldTensor_eq_of_tmul {A B : FDRep.DrinfeldDoubleRep k G} {T : Type*}
    [AddCommMonoid T] [Module k T] (f g : (A ⊗ B : FDRep.DrinfeldDoubleRep k G) →ₗ[k] T)
    (H : ∀ (a : A) (b : B), f (ddTmul a b) = g (ddTmul a b))
    (v : (A ⊗ B : FDRep.DrinfeldDoubleRep k G)) : f v = g v :=
  LinearMap.congr_fun (TensorProduct.ext' (R := k) (M := A) (N := B) (g := f) (h := g) H) v

private lemma drinfeldHom_tensor_ext {A B W : FDRep.DrinfeldDoubleRep k G}
    {φ ψ : (A ⊗ B : FDRep.DrinfeldDoubleRep k G) ⟶ W}
    (H : ∀ (a : A) (b : B), φ.f.hom.hom.hom (ddTmul a b) = ψ.f.hom.hom.hom (ddTmul a b)) :
    φ = ψ :=
  FDRep.DrinfeldDoubleRep.hom_ext <| Action.Hom.ext <| FGModuleCat.hom_ext <|
    LinearMap.ext (drinfeldTensor_eq_of_tmul _ _ H)

private lemma drinfeldHom_triple_left_ext {U V W Z : FDRep.DrinfeldDoubleRep k G}
    {φ ψ : ((U ⊗ V) ⊗ W : FDRep.DrinfeldDoubleRep k G) ⟶ Z}
    (H : ∀ (u : U) (v : V) (w : W),
      φ.f.hom.hom.hom (ddTmul (ddTmul u v) w) = ψ.f.hom.hom.hom (ddTmul (ddTmul u v) w)) :
    φ = ψ :=
  drinfeldHom_tensor_ext fun uv w ↦ drinfeldTensor_eq_of_tmul (A := U) (B := V)
    (φ.f.hom.hom.hom.comp ((TensorProduct.mk k (U ⊗ V : FDRep.DrinfeldDoubleRep k G) W).flip w))
    (ψ.f.hom.hom.hom.comp ((TensorProduct.mk k (U ⊗ V : FDRep.DrinfeldDoubleRep k G) W).flip w))
    (fun u v ↦ H u v w) uv

private def toDrinfeldDoubleεIso : 𝟙_ (FDRep.DrinfeldDoubleRep k G) ≅
    (toDrinfeldDouble k G).obj (𝟙_ (TdTriv k G)) :=
  FDRep.DrinfeldDoubleRep.isoMkOfLinearEquiv
    (unitToULift.trans (toObjEquiv (𝟙_ (TdTriv k G))).symm)
    (fun g c ↦ by
      rw [LinearEquiv.trans_apply, show (𝟙_ (FDRep.DrinfeldDoubleRep k G)).rep.ρ g c = c from rfl,
        LinearEquiv.trans_apply, toDrinfeldDouble_rep_ρ, LinearEquiv.apply_symm_apply]; rfl)
    (fun g c ↦ by
      classical
      let unitT : TdTriv k G := 𝟙_ _; apply (toObjEquiv unitT).injective
      let c' : k := (unitToULift (k := k) (G := G) c).down
      have hL : toObjEquiv unitT ((unitToULift.trans (toObjEquiv unitT).symm)
            ((𝟙_ (FDRep.DrinfeldDoubleRep k G)).proj g c)) =
          ULift.up (if g = 1 then c' else 0) := by
        rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        exact congrArg ULift.up (FDRep.DrinfeldDoubleRep.tensorUnit_proj_apply g c')
      have hR : toObjEquiv unitT (((toDrinfeldDouble k G).obj unitT).proj g
          ((unitToULift.trans (toObjEquiv unitT).symm) c)) =
          tensorUnit.proj g⁻¹ (unitToULift c) := by
        rw [toDrinfeldDouble_proj_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply]; rfl
      rw [hL, hR]; split_ifs with hg
      · subst hg; rw [inv_one]
        exact ((mem_gradeSubmodule_iff tensorUnit 1 _).mp
          (mem_gradeSubmodule_tensorUnit_one _)).symm
      · rw [tensorUnit.proj_apply_eq_zero_of_mem_gradeSubmodule (fun h ↦ hg (inv_eq_one.mp h))
          (mem_gradeSubmodule_tensorUnit_one _)]; rfl)

private def μEquiv (X Y : TdTriv k G) : ((toDrinfeldDouble k G).obj X ⊗
    (toDrinfeldDouble k G).obj Y : FDRep.DrinfeldDoubleRep k G) ≃ₗ[k]
    ((toDrinfeldDouble k G).obj (X ⊗ Y) : Type u) :=
  ((TensorProduct.congr (toObjEquiv X) (toObjEquiv Y)).trans (twistEquiv X Y)).trans
    (toObjEquiv (X ⊗ Y : TdTriv k G)).symm

private def toObjTwistMap (X Y : TdTriv k G) :
    ((toDrinfeldDouble k G).obj X : Type u) ⊗[k] ((toDrinfeldDouble k G).obj Y : Type u) →ₗ[k]
      ((X ⊗ Y : TdTriv k G) : Type (max u v)) :=
  twistHomLinear X Y ∘ₗ (TensorProduct.congr (toObjEquiv X) (toObjEquiv Y)).toLinearMap

private lemma toObjEquiv_μEquiv (X Y : TdTriv k G)
    (t : ((toDrinfeldDouble k G).obj X ⊗ (toDrinfeldDouble k G).obj Y :
      FDRep.DrinfeldDoubleRep k G)) :
    toObjEquiv (X ⊗ Y : TdTriv k G) (μEquiv X Y t) = toObjTwistMap X Y t :=
  (toObjEquiv (X ⊗ Y : TdTriv k G)).apply_symm_apply _

private lemma toObjEquiv_μEquiv_tmul (X Y : TdTriv k G)
    (u₁ : (toDrinfeldDouble k G).obj X) (u₂ : (toDrinfeldDouble k G).obj Y) :
    toObjEquiv (X ⊗ Y : TdTriv k G) (μEquiv X Y (ddTmul u₁ u₂)) =
      twistHomLinear X Y (toObjEquiv X u₁ ⊗ₜ[k] toObjEquiv Y u₂) :=
  toObjEquiv_μEquiv X Y (ddTmul u₁ u₂)

private lemma μEquiv_comp_eq {X Y : TdTriv k G}
    {L₁ : ((toDrinfeldDouble k G).obj X ⊗ (toDrinfeldDouble k G).obj Y :
        FDRep.DrinfeldDoubleRep k G) →ₗ[k] _}
    {L₂ : ((toDrinfeldDouble k G).obj (X ⊗ Y) : Type u) →ₗ[k] _}
    (H : ∀ (u₁ : (toDrinfeldDouble k G).obj X) (u₂ : (toDrinfeldDouble k G).obj Y),
      toObjEquiv (X ⊗ Y : TdTriv k G) (μEquiv X Y (L₁ (ddTmul u₁ u₂))) =
      toObjEquiv (X ⊗ Y : TdTriv k G) (L₂ (μEquiv X Y (ddTmul u₁ u₂))))
    (v : ((toDrinfeldDouble k G).obj X ⊗ (toDrinfeldDouble k G).obj Y :
      FDRep.DrinfeldDoubleRep k G)) : μEquiv X Y (L₁ v) = L₂ (μEquiv X Y v) :=
  drinfeldTensor_eq_of_tmul ((μEquiv X Y).toLinearMap ∘ₗ L₁) (L₂ ∘ₗ (μEquiv X Y).toLinearMap)
    (fun u₁ u₂ ↦ (toObjEquiv (X ⊗ Y : TdTriv k G)).injective (H u₁ u₂)) v

private def toDrinfeldDoubleμIso (X Y : TdTriv k G) :
    ((toDrinfeldDouble k G).obj X ⊗ (toDrinfeldDouble k G).obj Y :
        FDRep.DrinfeldDoubleRep k G) ≅ (toDrinfeldDouble k G).obj (X ⊗ Y) :=
  FDRep.DrinfeldDoubleRep.isoMkOfLinearEquiv (μEquiv X Y)
    (fun x ↦ μEquiv_comp_eq fun u₁ u₂ ↦ by
      rw [ddRep_ρ_tmul, toObjEquiv_μEquiv_tmul, toDrinfeldDouble_rep_ρ, toDrinfeldDouble_rep_ρ,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, toDrinfeldDouble_rep_ρ,
        LinearEquiv.apply_symm_apply, toObjEquiv_μEquiv_tmul,
        ← X.sum_proj_apply (toObjEquiv X u₁), ← Y.sum_proj_apply (toObjEquiv Y u₂), map_sum,
        map_sum, TensorProduct.sum_tmul, TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have ha := X.proj_mem_gradeSubmodule a (toObjEquiv X u₁)
      have hb := Y.proj_mem_gradeSubmodule b (toObjEquiv Y u₂)
      rw [twistHomLinear_tmul_of_mem X Y _ (Y.ρ_mem_gradeSubmodule x b hb),
        twistHomLinear_tmul_of_mem X Y _ hb, tensor_ρ,
        tensorRho_tmul_of_mem X Y x (b * a * b⁻¹) b (X.ρ_mem_gradeSubmodule b a ha) hb,
        X.ρ_mul_apply_of_mem (x * b * x⁻¹) x a ha, X.ρ_mul_apply_of_mem x b a ha]
      simp [show (x * b * x⁻¹) * x = x * b by group])
    (fun g ↦ μEquiv_comp_eq fun u₁ u₂ ↦ by
      classical
      have hL1 : toObjEquiv (X ⊗ Y : TdTriv k G) (μEquiv X Y (((toDrinfeldDouble k G).obj X ⊗
            (toDrinfeldDouble k G).obj Y : FDRep.DrinfeldDoubleRep k G).proj g (ddTmul u₁ u₂))) =
          ∑ a : G, twistHomLinear X Y
            (X.proj a⁻¹ (toObjEquiv X u₁) ⊗ₜ[k] Y.proj (a⁻¹ * g)⁻¹ (toObjEquiv Y u₂)) := by
        rw [toObjEquiv_μEquiv]
        change toObjTwistMap X Y (((toDrinfeldDouble k G).obj X ⊗ (toDrinfeldDouble k G).obj Y :
          FDRep.DrinfeldDoubleRep k G).proj g (u₁ ⊗ₜ[k] u₂)) = _
        rw [FDRep.DrinfeldDoubleRep.tensor_proj_tmul, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [toObjTwistMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          TensorProduct.congr_tmul, toDrinfeldDouble_proj_apply, LinearEquiv.apply_symm_apply]
      have hR1 : toObjEquiv (X ⊗ Y : TdTriv k G) (((toDrinfeldDouble k G).obj (X ⊗ Y)).proj g
            (μEquiv X Y (ddTmul u₁ u₂))) =
          tensorProj X Y g⁻¹ (twistHomLinear X Y (toObjEquiv X u₁ ⊗ₜ[k] toObjEquiv Y u₂)) := by
        rw [toDrinfeldDouble_proj_apply, LinearEquiv.apply_symm_apply, toObjEquiv_μEquiv_tmul]
        rfl
      refine hL1.trans (Eq.trans ?_ hR1.symm)
      conv_rhs => rw [← X.sum_proj_apply (toObjEquiv X u₁), ← Y.sum_proj_apply (toObjEquiv Y u₂),
        TensorProduct.sum_tmul, map_sum, map_sum]
      have hR : ∑ p : G, tensorProj X Y g⁻¹ (twistHomLinear X Y
            (X.proj p (toObjEquiv X u₁) ⊗ₜ[k] ∑ q : G, Y.proj q (toObjEquiv Y u₂))) =
          ∑ p : G, ∑ q : G, if q * p = g⁻¹ then
            X.ρ q (X.proj p (toObjEquiv X u₁)) ⊗ₜ[k] Y.proj q (toObjEquiv Y u₂) else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [TensorProduct.tmul_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [twistHomLinear_tmul_of_mem X Y _ (Y.proj_mem_gradeSubmodule q _),
          tensorProj_tmul_of_mem X Y g⁻¹ (q * p * q⁻¹) q (X.ρ_mem_gradeSubmodule q p
            (X.proj_mem_gradeSubmodule p _)) (Y.proj_mem_gradeSubmodule q _),
          show (q * p * q⁻¹) * q = q * p by group]
      have hL : ∑ a : G, twistHomLinear X Y
            (X.proj a⁻¹ (toObjEquiv X u₁) ⊗ₜ[k] Y.proj (a⁻¹ * g)⁻¹ (toObjEquiv Y u₂)) =
          ∑ p : G, X.ρ (g⁻¹ * p⁻¹) (X.proj p (toObjEquiv X u₁)) ⊗ₜ[k]
            Y.proj (g⁻¹ * p⁻¹) (toObjEquiv Y u₂) :=
        (Finset.sum_congr rfl fun a _ ↦ by
          rw [twistHomLinear_tmul_of_mem X Y _ (Y.proj_mem_gradeSubmodule (a⁻¹ * g)⁻¹ _)]
          simp [mul_inv_rev]).trans (Equiv.sum_comp (Equiv.inv G) fun p ↦
            X.ρ (g⁻¹ * p⁻¹) (X.proj p (toObjEquiv X u₁)) ⊗ₜ[k]
              Y.proj (g⁻¹ * p⁻¹) (toObjEquiv Y u₂))
      rw [hR, hL]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_eq_single (g⁻¹ * p⁻¹)]
      · simp
      · intro q _ hq
        simp [show q * p ≠ g⁻¹ from fun heq ↦ hq
          (by have := congrArg (· * p⁻¹) heq; simpa [mul_assoc] using this)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h)

private lemma toDrinfeldDoubleεIso_hom_apply (c : 𝟙_ (FDRep.DrinfeldDoubleRep k G)) :
    toObjEquiv (𝟙_ (TdTriv k G)) (toDrinfeldDoubleεIso.hom.f.hom.hom.hom c) = unitToULift c :=
  (toObjEquiv _).apply_symm_apply (unitToULift c)

private lemma toObjEquiv_μIso_hom_tmul (X Y : TdTriv k G)
    (u₁ : (toDrinfeldDouble k G).obj X) (u₂ : (toDrinfeldDouble k G).obj Y) :
    toObjEquiv (X ⊗ Y : TdTriv k G)
        ((toDrinfeldDoubleμIso X Y).hom.f.hom.hom.hom (ddTmul u₁ u₂)) =
      twistHomLinear X Y (toObjEquiv X u₁ ⊗ₜ[k] toObjEquiv Y u₂) := by
  rw [show (toDrinfeldDoubleμIso X Y).hom.f.hom.hom.hom (ddTmul u₁ u₂) = μEquiv X Y (ddTmul u₁ u₂)
    from FDRep.DrinfeldDoubleRep.isoMkOfLinearEquiv_hom_apply (μEquiv X Y) _ _ (ddTmul u₁ u₂),
    toObjEquiv_μEquiv_tmul]

/-- Core monoidal data making `toDrinfeldDouble k G` strong monoidal. -/
def toDrinfeldDoubleCoreMonoidal : (toDrinfeldDouble k G).CoreMonoidal where
  εIso := toDrinfeldDoubleεIso
  μIso := toDrinfeldDoubleμIso
  μIso_hom_natural_left {X₁ X₂} φ Y := drinfeldHom_tensor_ext fun u₁ u₂ ↦
    (toObjEquiv (X₂ ⊗ Y : TdTriv k G)).injective <| by
      simp only [ddComp_f_apply, ddWhiskerRight_tmul, toObjEquiv_μIso_hom_tmul,
        toDrinfeldDouble_map_apply, LinearEquiv.apply_symm_apply]
      change twistHomLinear X₂ Y (φ.hom.hom.hom (toObjEquiv X₁ u₁) ⊗ₜ[k] toObjEquiv Y u₂) =
        LinearMap.rTensor Y φ.hom.hom.hom
          (twistHomLinear X₁ Y (toObjEquiv X₁ u₁ ⊗ₜ[k] toObjEquiv Y u₂))
      rw [← Y.sum_proj_apply (toObjEquiv Y u₂), TensorProduct.tmul_sum, TensorProduct.tmul_sum,
        map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [twistHomLinear_tmul_of_mem X₂ Y _ (Y.proj_mem_gradeSubmodule b _),
        twistHomLinear_tmul_of_mem X₁ Y _ (Y.proj_mem_gradeSubmodule b _),
        LinearMap.rTensor_tmul, φ.comm_ρ_apply]
  μIso_hom_natural_right {Y₁ Y₂} X φ := drinfeldHom_tensor_ext fun u₁ u₂ ↦
    (toObjEquiv (X ⊗ Y₂ : TdTriv k G)).injective <| by
      simp only [ddComp_f_apply, ddWhiskerLeft_tmul, toObjEquiv_μIso_hom_tmul,
        toDrinfeldDouble_map_apply, LinearEquiv.apply_symm_apply]
      change twistHomLinear X Y₂ (toObjEquiv X u₁ ⊗ₜ[k] φ.hom.hom.hom (toObjEquiv Y₁ u₂)) =
        LinearMap.lTensor X φ.hom.hom.hom
          (twistHomLinear X Y₁ (toObjEquiv X u₁ ⊗ₜ[k] toObjEquiv Y₁ u₂))
      rw [← Y₁.sum_proj_apply (toObjEquiv Y₁ u₂), map_sum, TensorProduct.tmul_sum,
        TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [twistHomLinear_tmul_of_mem X Y₂ _
          (φ.map_mem_gradeSubmodule b (Y₁.proj_mem_gradeSubmodule b _)),
        twistHomLinear_tmul_of_mem X Y₁ _ (Y₁.proj_mem_gradeSubmodule b _),
        LinearMap.lTensor_tmul]
  associativity U V W := drinfeldHom_triple_left_ext fun u₀ v₀ w₀ ↦
    (toObjEquiv (U ⊗ (V ⊗ W) : TdTriv k G)).injective <| by
      have hL : toObjEquiv (U ⊗ (V ⊗ W) : TdTriv k G)
          (((toDrinfeldDoubleμIso U V).hom ▷ (toDrinfeldDouble k G).obj W ≫
            (toDrinfeldDoubleμIso (U ⊗ V) W).hom ≫ (toDrinfeldDouble k G).map (α_ U V W).hom).f
              |>.hom.hom.hom (ddTmul (ddTmul u₀ v₀) w₀)) =
          assocHomLinear U V W (twistHomLinear (U ⊗ V) W (twistHomLinear U V
            (toObjEquiv U u₀ ⊗ₜ[k] toObjEquiv V v₀) ⊗ₜ[k] toObjEquiv W w₀)) := by
        simp only [ddComp_f_apply, ddWhiskerRight_tmul, toDrinfeldDouble_map_apply,
          LinearEquiv.apply_symm_apply, toObjEquiv_μIso_hom_tmul]; rfl
      have hR : toObjEquiv (U ⊗ (V ⊗ W) : TdTriv k G)
          (((α_ ((toDrinfeldDouble k G).obj U) ((toDrinfeldDouble k G).obj V)
              ((toDrinfeldDouble k G).obj W)).hom ≫
            (toDrinfeldDouble k G).obj U ◁ (toDrinfeldDoubleμIso V W).hom ≫
            (toDrinfeldDoubleμIso U (V ⊗ W)).hom).f.hom.hom.hom (ddTmul (ddTmul u₀ v₀) w₀)) =
          twistHomLinear U (V ⊗ W : TdTriv k G) (toObjEquiv U u₀ ⊗ₜ[k]
            twistHomLinear V W (toObjEquiv V v₀ ⊗ₜ[k] toObjEquiv W w₀)) := by
        simp only [ddComp_f_apply, ddAssoc_hom_tmul, ddWhiskerLeft_tmul, toObjEquiv_μIso_hom_tmul]
      refine hL.trans (Eq.trans ?_ hR.symm)
      conv_lhs => rw [← U.sum_proj_apply (toObjEquiv U u₀), ← V.sum_proj_apply (toObjEquiv V v₀),
        ← W.sum_proj_apply (toObjEquiv W w₀)]
      conv_rhs => rw [← U.sum_proj_apply (toObjEquiv U u₀), ← V.sum_proj_apply (toObjEquiv V v₀),
        ← W.sum_proj_apply (toObjEquiv W w₀)]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      have hc := U.proj_mem_gradeSubmodule c (toObjEquiv U u₀)
      have hb := V.proj_mem_gradeSubmodule b (toObjEquiv V v₀)
      have ha := W.proj_mem_gradeSubmodule a (toObjEquiv W w₀)
      rw [twistHomLinear_tmul_of_mem U V _ hb, twistHomLinear_tmul_of_mem (U ⊗ V) W _ ha,
        tensor_ρ, tensorRho_tmul_of_mem U V a (b * c * b⁻¹) b (U.ρ_mem_gradeSubmodule b c hc) hb,
        NormalizedThreeCocycle.comulTwoCochain_trivial, Units.val_one, one_smul,
        U.ρ_mul_apply_of_mem a b c hc, NormalizedThreeCocycle.transgressedTwoCochain_trivial,
        Units.val_one, one_smul, assocHomLinear_tmul_of_mem U V W
          (U.ρ_mem_gradeSubmodule (a * b) c hc) (V.ρ_mem_gradeSubmodule a b hb) ha,
        NormalizedThreeCocycle.trivial_ω, Units.val_one, one_smul,
        twistHomLinear_tmul_of_mem V W _ ha, twistHomLinear_tmul_of_mem U (V ⊗ W : TdTriv k G) _
          (by have hm := tensorObj_tmul_mem (V.ρ_mem_gradeSubmodule a b hb) ha
              rwa [show (a * b * a⁻¹) * a = a * b by group] at hm)]
  left_unitality X := drinfeldHom_tensor_ext fun c u ↦ (toObjEquiv X).injective <| by
    simp only [ddComp_f_apply, ddLeftUnitor_hom_tmul, ddWhiskerRight_tmul, map_smul,
      toDrinfeldDouble_map_apply, LinearEquiv.apply_symm_apply, toObjEquiv_μIso_hom_tmul,
      toDrinfeldDoubleεIso_hom_apply]
    change (unitToULift (k := k) (G := G) c).down • toObjEquiv X u =
      (λ_ X).hom.hom.hom.hom (twistHomLinear tensorUnit X (unitToULift c ⊗ₜ[k] toObjEquiv X u))
    rw [← X.sum_proj_apply (toObjEquiv X u), TensorProduct.tmul_sum, map_sum, map_sum,
      Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [twistHomLinear_tmul_of_mem tensorUnit X _ (X.proj_mem_gradeSubmodule b _)]; rfl
  right_unitality X := drinfeldHom_tensor_ext fun u c ↦ (toObjEquiv X).injective <| by
    simp only [ddComp_f_apply, ddRightUnitor_hom_tmul, ddWhiskerLeft_tmul, map_smul,
      toDrinfeldDouble_map_apply, LinearEquiv.apply_symm_apply, toObjEquiv_μIso_hom_tmul,
      toDrinfeldDoubleεIso_hom_apply]
    change (unitToULift (k := k) (G := G) c).down • toObjEquiv X u =
      (ρ_ X).hom.hom.hom.hom (twistHomLinear X tensorUnit (toObjEquiv X u ⊗ₜ[k] unitToULift c))
    rw [twistHomLinear_tmul_of_mem X tensorUnit _ (mem_gradeSubmodule_tensorUnit_one _),
      X.ρ_one_apply]; rfl

instance instMonoidalToDrinfeldDouble : (toDrinfeldDouble k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal toDrinfeldDoubleCoreMonoidal

private lemma toDrinfeldDouble_braided
    (X Y : TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k)) :
    Functor.LaxMonoidal.μ (toDrinfeldDouble k G) X Y ≫ (toDrinfeldDouble k G).map (β_ X Y).hom =
      (β_ ((toDrinfeldDouble k G).obj X) ((toDrinfeldDouble k G).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (toDrinfeldDouble k G) Y X :=
  let ΦX := (toDrinfeldDouble k G).obj X; let ΦY := (toDrinfeldDouble k G).obj Y
  drinfeldHom_tensor_ext fun u₁ u₂ ↦ (toObjEquiv (Y ⊗ X : TdTriv k G)).injective <| by
    have hL : toObjEquiv (Y ⊗ X : TdTriv k G) (((toDrinfeldDoubleμIso X Y).hom ≫
          (toDrinfeldDouble k G).map (β_ X Y).hom).f.hom.hom.hom (ddTmul u₁ u₂)) =
        ∑ p : G, ∑ q : G, (β_ X Y).hom.hom.hom.hom (twistHomLinear X Y
          (toObjEquiv X (ΦX.proj p u₁) ⊗ₜ[k] toObjEquiv Y (ΦY.proj q u₂))) := by
      simp only [ddComp_f_apply, toDrinfeldDouble_map_apply, LinearEquiv.apply_symm_apply,
        toObjEquiv_μIso_hom_tmul]
      change (β_ X Y).hom.hom.hom.hom (twistHomLinear X Y
        (toObjEquiv X u₁ ⊗ₜ[k] toObjEquiv Y u₂)) = _
      conv_lhs => rw [← ΦX.sum_proj_apply u₁, ← ΦY.sum_proj_apply u₂, map_sum, map_sum,
        TensorProduct.sum_tmul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      conv_lhs => rw [TensorProduct.tmul_sum, map_sum, map_sum]
    have hR : toObjEquiv (Y ⊗ X : TdTriv k G)
        (((β_ ΦX ΦY).hom ≫ (toDrinfeldDoubleμIso Y X).hom).f.hom.hom.hom (ddTmul u₁ u₂)) =
        ∑ p : G, ∑ q : G, twistHomLinear Y X
          (toObjEquiv Y (ΦY.rep.ρ p (ΦY.proj q u₂)) ⊗ₜ[k] toObjEquiv X (ΦX.proj p u₁)) := by
      rw [ddComp_f_apply, show (toDrinfeldDoubleμIso Y X).hom.f.hom.hom.hom _ = μEquiv Y X _ from
          FDRep.DrinfeldDoubleRep.isoMkOfLinearEquiv_hom_apply (μEquiv Y X) _ _ _,
        toObjEquiv_μEquiv, show ((β_ ΦX ΦY).hom.f : ΦX.rep ⊗ ΦY.rep ⟶ ΦY.rep ⊗ ΦX.rep).hom.hom.hom
          (ddTmul u₁ u₂) = ∑ p : G, ΦY.rep.ρ p u₂ ⊗ₜ[k] ΦX.proj p u₁ from
          FDRep.DrinfeldDoubleRep.braiding_hom_tmul ΦX ΦY u₁ u₂, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [toObjTwistMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.congr_tmul]
      conv_lhs => rw [← ΦY.sum_proj_apply u₂, map_sum, map_sum, TensorProduct.sum_tmul, map_sum]
    refine hL.trans (Eq.trans ?_ hR.symm)
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hv := toDrinfeldDouble_mem_grade X (ΦX.proj_mem_gradeSubmodule p u₁)
    have hw := toDrinfeldDouble_mem_grade Y (ΦY.proj_mem_gradeSubmodule q u₂)
    rw [twistHomLinear_tmul_of_mem X Y _ hw, braiding_hom_tmul_of_mem X Y _ hw,
      X.ρInv_apply_of_mem q⁻¹ (q⁻¹ * p⁻¹ * (q⁻¹)⁻¹) (X.ρ_mem_gradeSubmodule q⁻¹ p⁻¹ hv),
      NormalizedThreeCocycle.transgressedTwoCochain_trivial, inv_one, Units.val_one, one_smul,
      inv_inv, X.ρ_mul_apply_of_mem q q⁻¹ p⁻¹ hv, mul_inv_cancel,
      NormalizedThreeCocycle.transgressedTwoCochain_trivial, Units.val_one, one_smul,
      X.ρ_one_apply, toDrinfeldDouble_rep_ρ, LinearEquiv.apply_symm_apply,
      twistHomLinear_tmul_of_mem Y X _ hv, Y.ρ_mul_apply_of_mem p⁻¹ p q⁻¹ hw, inv_mul_cancel,
      NormalizedThreeCocycle.transgressedTwoCochain_trivial, Units.val_one, one_smul,
      Y.ρ_one_apply]

instance instBraidedToDrinfeldDouble : (toDrinfeldDouble k G).Braided where
  braided := private toDrinfeldDouble_braided

private abbrev uLiftEq (W : FDRep.DrinfeldDoubleRep k G) : ULift.{v, u} (W : Type u) ≃ₗ[k] W :=
  ULift.moduleEquiv.{u, u, v} (R := k) (M := W)

private def fromDrinfeldDoubleObj (W : FDRep.DrinfeldDoubleRep k G) :
    TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k) where
  V := FGModuleCat.of k (ULift.{v} W)
  proj g := (uLiftEq W).symm.toLinearMap ∘ₗ W.proj g⁻¹ ∘ₗ (uLiftEq W).toLinearMap
  proj_comp_self g := LinearMap.ext fun v ↦ by simp
  proj_comp_of_ne g h hgh := LinearMap.ext fun v ↦ (uLiftEq W).injective <| by
    simp [W.proj_proj_apply_of_ne (inv_inj.ne.mpr hgh)]
  sum_proj := LinearMap.ext fun v ↦ by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.id_apply, ← map_sum]
    have hsum := (Equiv.sum_comp (Equiv.inv G) (fun g ↦ W.proj g (uLiftEq W v))).trans
      (W.sum_proj_apply _)
    simpa [LinearEquiv.symm_apply_apply] using congrArg (uLiftEq W).symm hsum
  ρ x := (uLiftEq W).symm.toLinearMap ∘ₗ W.rep.ρ x ∘ₗ (uLiftEq W).toLinearMap
  ρ_one := LinearMap.ext fun v ↦ by simp
  proj_conj x h := LinearMap.ext fun v ↦ (uLiftEq W).injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      W.ρ_proj_apply]; congr 2; group
  ρ_mul_proj x y h := LinearMap.ext fun v ↦ (uLiftEq W).injective <| by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      NormalizedThreeCocycle.transgressedTwoCochain_trivial, Units.val_one, one_smul, map_mul,
      mul_apply_eq_comp]

variable (k G) in
/-- Inverse functor `FDRep.DrinfeldDoubleRep k G ⥤ TwistedDoubleRep k G 1`. -/
def fromDrinfeldDouble :
    FDRep.DrinfeldDoubleRep k G ⥤ TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k) where
  obj := fromDrinfeldDoubleObj
  map {W₁ W₂} φ := homMk
    ((uLiftEq W₂).symm.toLinearMap ∘ₗ φ.f.hom.hom.hom ∘ₗ (uLiftEq W₁).toLinearMap)
    (fun g v ↦ congrArg (uLiftEq W₂).symm <| (φ.comm_proj_apply g⁻¹ (uLiftEq W₁ v)).trans
      (congrArg (W₂.proj g⁻¹) ((uLiftEq W₂).apply_symm_apply _).symm))
    (fun x v ↦ congrArg (uLiftEq W₂).symm <| (φ.comm_ρ_apply x (uLiftEq W₁ v)).trans
      (congrArg (W₂.rep.ρ x) ((uLiftEq W₂).apply_symm_apply _).symm))
  map_id W := hom_ext_apply fun v ↦ (uLiftEq W).symm_apply_apply v
  map_comp {W₁ W₂ W₃} φ ψ := hom_ext_apply fun v ↦ congrArg (uLiftEq W₃).symm <|
    congrArg ψ.f.hom.hom.hom
      ((uLiftEq W₂).apply_symm_apply (φ.f.hom.hom.hom (uLiftEq W₁ v))).symm

/-- Underlying $k$-linear equivalence identifying `(fromDrinfeldDouble k G).obj W` with `W`. -/
def fromObjEquiv (W : FDRep.DrinfeldDoubleRep k G) :
    ((fromDrinfeldDouble k G).obj W : Type (max u v)) ≃ₗ[k] (W : Type u) := uLiftEq W

private lemma fromDrinfeldDouble_proj_apply (W : FDRep.DrinfeldDoubleRep k G) (g : G)
    (v : (fromDrinfeldDouble k G).obj W) :
    ((fromDrinfeldDouble k G).obj W).proj g v =
      (fromObjEquiv W).symm (W.proj g⁻¹ (fromObjEquiv W v)) := rfl

private lemma fromDrinfeldDouble_ρ_apply (W : FDRep.DrinfeldDoubleRep k G) (x : G)
    (v : (fromDrinfeldDouble k G).obj W) :
    ((fromDrinfeldDouble k G).obj W).ρ x v =
      (fromObjEquiv W).symm (W.rep.ρ x (fromObjEquiv W v)) := rfl

private lemma fromDrinfeldDouble_map_apply {W₁ W₂ : FDRep.DrinfeldDoubleRep k G} (φ : W₁ ⟶ W₂)
    (v : (fromDrinfeldDouble k G).obj W₁) :
    ((fromDrinfeldDouble k G).map φ).hom.hom.hom v =
      (fromObjEquiv W₂).symm (φ.f.hom.hom.hom (fromObjEquiv W₁ v)) := rfl
end UntwistedRecovery
end TwistedDoubleRep

section
open TwistedDoubleRep

variable (k : Type u) [Field k] (G : Type v) [Group G] [Fintype G] in
/-- Braided $k$-linear strong monoidal equivalence recovering `FDRep.DrinfeldDoubleRep k G` from
`TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k)` at trivial 3-cocycle `ω = 1`. -/
def twistedDoubleTrivialEquivDrinfeldDouble :
    TwistedDoubleRep k G (NormalizedThreeCocycle.trivial G k) ≌ FDRep.DrinfeldDoubleRep k G where
  functor := toDrinfeldDouble k G
  inverse := fromDrinfeldDouble k G
  unitIso := NatIso.ofComponents (fun X ↦ isoMkOfLinearEquiv
    ((toObjEquiv X).symm.trans (fromObjEquiv ((toDrinfeldDouble k G).obj X)).symm)
    (fun g v ↦ by simp [fromDrinfeldDouble_proj_apply, toDrinfeldDouble_proj_apply])
    (fun x v ↦ by simp [fromDrinfeldDouble_ρ_apply, toDrinfeldDouble_rep_ρ])) fun φ ↦
    hom_ext_apply fun v ↦ by
      change (fromObjEquiv _).symm ((toObjEquiv _).symm (φ.hom.hom.hom v)) =
        ((fromDrinfeldDouble k G).map ((toDrinfeldDouble k G).map φ)).hom.hom.hom
          ((fromObjEquiv _).symm ((toObjEquiv _).symm v))
      rw [fromDrinfeldDouble_map_apply, toDrinfeldDouble_map_apply]; simp
  counitIso := NatIso.ofComponents (fun W ↦ FDRep.DrinfeldDoubleRep.isoMkOfLinearEquiv
    ((toObjEquiv ((fromDrinfeldDouble k G).obj W)).trans (fromObjEquiv W))
    (fun x v ↦ by simp [toDrinfeldDouble_rep_ρ, fromDrinfeldDouble_ρ_apply])
    (fun g v ↦ by simp [toDrinfeldDouble_proj_apply, fromDrinfeldDouble_proj_apply])) fun φ ↦
    FDRep.DrinfeldDoubleRep.hom_ext_apply fun v ↦ by
      change (fromObjEquiv _) (toObjEquiv ((fromDrinfeldDouble k G).obj _)
          (((toDrinfeldDouble k G).map ((fromDrinfeldDouble k G).map φ)).f.hom.hom.hom v)) =
        φ.f.hom.hom.hom ((fromObjEquiv _) (toObjEquiv ((fromDrinfeldDouble k G).obj _) v))
      rw [toDrinfeldDouble_map_apply, fromDrinfeldDouble_map_apply]; simp
  functor_unitIso_comp X := FDRep.DrinfeldDoubleRep.hom_ext_apply fun v ↦ by
    simp only [FDRep.DrinfeldDoubleRep.comp_f, Action.comp_hom, FGModuleCat.hom_hom_comp,
      LinearMap.comp_apply, NatIso.ofComponents_hom_app, toDrinfeldDouble_map_apply,
      FDRep.DrinfeldDoubleRep.id_f, Action.id_hom, FGModuleCat.hom_hom_id, LinearMap.id_apply]
    erw [FDRep.DrinfeldDoubleRep.isoMkOfLinearEquiv_hom_apply, isoMkOfLinearEquiv_hom_apply]
    simp

@[simp] theorem twistedDoubleTrivialEquivDrinfeldDouble_functor {k : Type u} [Field k]
    {G : Type v} [Group G] [Fintype G] :
    (twistedDoubleTrivialEquivDrinfeldDouble k G).functor = toDrinfeldDouble k G := by rfl

end

/-! ### Concrete 2-Dimensional Non-Degenerate Witness over `Multiplicative (ZMod 2)` -/

section ZModTwoWitness
private lemma zmodTwo_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (Multiplicative.toAdd g) with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h))

private lemma zmodTwo_one_ne :
    (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) :=
  fun h ↦ by have := congrArg Multiplicative.toAdd h; simp at this

private lemma zmodTwo_mul_self :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
  Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)

private lemma zmodTwo_inv_self :
    (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) :=
  inv_eq_of_mul_eq_one_right zmodTwo_mul_self

/-- On `Multiplicative (ZMod 2)` with the nontrivial 3-cocycle `zmodTwoTwistedOmega`, the
transgressed 2-cochain evaluated at the generator $g$ satisfies $\theta_g(g, g) = -1$. -/
theorem NormalizedThreeCocycle.zmodTwoTwistedOmega_transgressed_self (k : Type u) [CommRing k] :
    (AbelianThreeCocycle.zmodTwoTwistedOmega k).transgressedTwoCochain
        (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  rw [NormalizedThreeCocycle.transgressedTwoCochain_def]
  simp [zmodTwo_inv_self, zmodTwo_mul_self, AbelianThreeCocycle.zmodTwoTwistedOmega_ω_one]

private def rot90 (k : Type u) [Field k] : (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun v i := if i = 0 then -v 1 else v 0
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp [add_comm]
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp

private lemma rot90_comp_rot90 (k : Type u) [Field k] :
    rot90 k ∘ₗ rot90 k = (-1 : k) • (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) :=
  LinearMap.ext fun _ ↦ funext fun i ↦ by fin_cases i <;> simp [rot90]

/-- Explicit 2-dimensional nontrivial representation of $D^\omega(\mathbb{Z}/2\mathbb{Z})$ over
any field `k`, concentrated in degree $g = 1 \pmod 2$ with projective action
$\rho(g) = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ satisfying
$\rho(g)^2 = -\mathrm{id} = \theta_g(g, g)\,\rho(1)$. -/
def TwistedDoubleRep.zmodTwoTwistedRep (k : Type u) [Field k] :
    TwistedDoubleRep k (Multiplicative (ZMod 2)) (AbelianThreeCocycle.zmodTwoTwistedOmega k) where
  V := FGModuleCat.of k (Fin 2 → k)
  proj h := if h = Multiplicative.ofAdd (1 : ZMod 2) then LinearMap.id else 0
  proj_comp_self h := by split_ifs <;> simp
  proj_comp_of_ne g h hgh := by
    split_ifs with hg hh
    · exact absurd (hg.trans hh.symm) hgh
    all_goals simp
  sum_proj := by simp
  ρ x := if x = Multiplicative.ofAdd (1 : ZMod 2) then rot90 k else LinearMap.id
  ρ_one := by simp [zmodTwo_one_ne]
  proj_conj x h := by
    rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases h with rfl | rfl <;>
      simp [zmodTwo_one_ne, zmodTwo_inv_self, zmodTwo_mul_self]
  ρ_mul_proj x y h := by
    rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
      rcases zmodTwo_cases h with rfl | rfl <;>
      simp [zmodTwo_one_ne, zmodTwo_inv_self, zmodTwo_mul_self, rot90_comp_rot90,
        NormalizedThreeCocycle.zmodTwoTwistedOmega_transgressed_self]

/-- Non-degenerate witness over every field `k` with `(-1 : k) ≠ 1`: the 2-dimensional twisted
double representation `zmodTwoTwistedRep k` has $\dim_k V = 2$, $\theta_g(g, g) = -1 \neq 1$, and
genuinely projective action $\rho(g)^2 \neq \rho(g^2)$. -/
theorem TwistedDoubleRep.zmodTwoTwistedWitness (k : Type u) [Field k] (h2 : (-1 : k) ≠ 1) :
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    Module.finrank k (TwistedDoubleRep.zmodTwoTwistedRep k) = 2 ∧
      ((AbelianThreeCocycle.zmodTwoTwistedOmega k).transgressedTwoCochain g g g : k) = -1 ∧
      ((AbelianThreeCocycle.zmodTwoTwistedOmega k).transgressedTwoCochain g g g : k) ≠ 1 ∧
      (TwistedDoubleRep.zmodTwoTwistedRep k).ρ g ∘ₗ (TwistedDoubleRep.zmodTwoTwistedRep k).ρ g ≠
        (TwistedDoubleRep.zmodTwoTwistedRep k).ρ (g * g) := by
  intro g
  have hθ : ((AbelianThreeCocycle.zmodTwoTwistedOmega k).transgressedTwoCochain g g g : k) = -1 :=
    by rw [NormalizedThreeCocycle.zmodTwoTwistedOmega_transgressed_self]; simp
  refine ⟨by change Module.finrank k (Fin 2 → k) = 2; simp, hθ,
    by rw [hθ]; exact h2, fun h ↦ h2 ?_⟩
  have h0 := congrFun (LinearMap.congr_fun h (fun _ ↦ 1)) 0
  change (rot90 k (rot90 k fun _ ↦ 1)) 0 =
    (LinearMap.id : (Fin 2 → k) →ₗ[k] (Fin 2 → k)) (fun _ ↦ 1) 0 at h0
  simpa [rot90] using h0

/-- Rational specialization of `zmodTwoTwistedWitness` over `ℚ`. -/
theorem TwistedDoubleRep.zmodTwoTwistedWitness_rat :
    let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    Module.finrank ℚ (TwistedDoubleRep.zmodTwoTwistedRep ℚ) = 2 ∧
      ((AbelianThreeCocycle.zmodTwoTwistedOmega ℚ).transgressedTwoCochain g g g : ℚ) = -1 ∧
      ((AbelianThreeCocycle.zmodTwoTwistedOmega ℚ).transgressedTwoCochain g g g : ℚ) ≠ 1 ∧
      (TwistedDoubleRep.zmodTwoTwistedRep ℚ).ρ g ∘ₗ (TwistedDoubleRep.zmodTwoTwistedRep ℚ).ρ g ≠
        (TwistedDoubleRep.zmodTwoTwistedRep ℚ).ρ (g * g) :=
  TwistedDoubleRep.zmodTwoTwistedWitness ℚ (by norm_num)

end ZModTwoWitness
end CategoryTheory.MonoidalCategory
