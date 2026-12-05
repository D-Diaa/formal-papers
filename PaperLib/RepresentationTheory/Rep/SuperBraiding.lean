/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.CharP.Two
public import PaperLib.CategoryTheory.Monoidal.WittGroup.Basic
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import TauCeti.RepresentationTheory.FDRep.FrobeniusSchur

/-!
# Super-Representation Categories and Twisted Symmetric Braidings

Given a monoid `G` and a central involution `u : G` (`IsCentralInvolution u`: `u * u = 1` and
`∀ g : G, u * g = g * u`), over any commutative ring `k` with `[Invertible (2 : k)]` we equip the
category of finite-dimensional representations of `G` with the `u`-twisted symmetric braiding

`c_{V, W}(v ⊗ₜ w) = ⅟2 • (w ⊗ₜ v + (W.ρ u w) ⊗ₜ v + w ⊗ₜ (V.ρ u v) - (W.ρ u w) ⊗ₜ (V.ρ u v))`
`                  = w ⊗ₜ v - 2 • (oddProj (W.ρ u) w ⊗ₜ oddProj (V.ρ u) v)`.

We package this as a thin wrapper `FDRep.SuperFDRep k G u` carrying the abelian, `k`-linear,
monoidal, rigid, and finite semisimple structure of `FDRep k G` via the additive strong monoidal
(non-braided) equivalence `FDRep.SuperFDRep.forgetEquiv : SuperFDRep k G u ≌ FDRep k G`, avoiding
any conflict with the standard `SymmetricCategory (FDRep k G)` instance.

Over an algebraically closed field `k`, `u` acts on every simple `V : FDRep k G` by a scalar
`FDRep.uScalar u V ∈ {1, -1}`. On simple `V, W`, `c_{V, W}` is the standard flip when
`uScalar u V = 1 ∨ uScalar u W = 1` and minus the flip when `uScalar u V = -1 ∧ uScalar u W = -1`.
For any `G`-invariant bilinear form `b : V ⊗ V ⟶ 𝟙_` on simple `V`, precomposition with `c_{V, V}`
multiplies `b` by `ν₂(V) * uScalar u V`, so a nonzero form is symmetric in `SuperFDRep k G u` iff
`ν₂(V) * uScalar u V = 1`.

## Main declarations

* `IsCentralInvolution`, `FDRep.uAction`, `FDRep.evenProjHom`, `FDRep.oddProjHom`,
  `FDRep.superTwistHom`, `FDRep.superBraidingHom`, `FDRep.superBraidingIso`.
* `FDRep.SuperFDRep`, `FDRep.SuperFDRep.forget`, `FDRep.SuperFDRep.ofFunctor`,
  `FDRep.SuperFDRep.forgetEquiv`, `FDRep.SuperFDRep.simpleClassesEquiv`, and full
  abelian / `k`-linear / monoidal / rigid / symmetric braided / finite semisimple instances.
* `FDRep.uScalar`, `FDRep.superBraidingHom_simple_of_one`,
  `FDRep.superBraidingHom_simple_of_neg_one`,
  `FDRep.braiding_comp_form_eq_frobeniusSchurIndicator_smul`,
  `FDRep.SuperFDRep.isSymmetricForm_iff_of_ne_zero`,
  `FDRep.SuperFDRep.exists_nonsingular_isSymmetricForm_iff` (and `FDRep.frobeniusSchurIndicator`
  counterparts).
* `FDRep.zmodTwoSignRep`, `FDRep.zmodTwoSignForm`, `FDRep.superBraiding_ne_braiding_zmodTwoSignRep`,
  `FDRep.SuperFDRep.isEmpty_braided_forget_zmodTwo`: separation witnesses (general, `ℚ`, `ℂ`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u₁ v

/-! ### Central involutions -/

section CentralInvolution

/-- An element `u` of a monoid `G` is a *central involution* if `u * u = 1` and `u` commutes with
every element of `G`. -/
class IsCentralInvolution {G : Type*} [Monoid G] (u : G) : Prop where
  /-- Squaring `u` yields the identity element. -/
  mul_self : u * u = 1
  /-- `u` commutes with every element of `G`. -/
  mul_comm : ∀ g : G, u * g = g * u

/-- Characterization of `IsCentralInvolution` in terms of `u * u = 1` and centrality. -/
@[simp] theorem isCentralInvolution_iff {G : Type*} [Monoid G] {u : G} :
    IsCentralInvolution u ↔ u * u = 1 ∧ ∀ g : G, u * g = g * u :=
  ⟨fun h ↦ ⟨h.mul_self, h.mul_comm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsCentralInvolution

variable {G : Type*} [Monoid G] (u : G) [IsCentralInvolution u]

theorem comm_mul (g : G) : g * u = u * g := (IsCentralInvolution.mul_comm (u := u) g).symm

@[simp] theorem sq_eq_one : u ^ 2 = 1 := by rw [sq, IsCentralInvolution.mul_self]

theorem mem_center : u ∈ Submonoid.center G := Submonoid.mem_center_iff.mpr fun g ↦ comm_mul u g

@[simp] theorem inv_eq {H : Type*} [Group H] (w : H) [IsCentralInvolution w] : w⁻¹ = w :=
  inv_eq_of_mul_eq_one_right (IsCentralInvolution.mul_self (u := w))

/-- The identity element of any monoid is a central involution. -/
instance one {M : Type*} [Monoid M] : IsCentralInvolution (1 : M) where
  mul_self := mul_one 1
  mul_comm g := by rw [one_mul, mul_one]

/-- Positive nontrivial witness: `Multiplicative.ofAdd 1` in `Multiplicative (ZMod 2)`. -/
instance instZModTwo : IsCentralInvolution (Multiplicative.ofAdd (1 : ZMod 2)) where
  mul_self := by change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0; decide
  mul_comm g := _root_.mul_comm _ g

/-- Negative witness (central, order `3`): `ofAdd 1` in `Multiplicative (ZMod 3)`. -/
theorem not_zmodThree : ¬ IsCentralInvolution (Multiplicative.ofAdd (1 : ZMod 3)) := by
  intro h; have h1 : (1 : ZMod 3) + 1 = 0 := by simpa [← ofAdd_add] using h.mul_self
  revert h1; decide

/-- Negative witness (involution, non-central): `Equiv.swap 0 1` in `Equiv.Perm (Fin 3)`. -/
theorem not_swapFinThree : ¬ IsCentralInvolution (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  have hcomm := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
    (h.mul_comm (Equiv.swap (1 : Fin 3) 2))
  revert hcomm; decide

end IsCentralInvolution

end CentralInvolution

/-! ### Involution action, projections, and super-braiding morphisms in `FDRep` -/

namespace FDRep

section UAction

variable {k : Type u₁} {G : Type v} [CommRing k] [Monoid G]

private lemma whiskerLeft_sub_hom (X : FDRep k G) {Y Z : FDRep k G} (f g : Y ⟶ Z) :
    X ◁ (f - g) = X ◁ f - X ◁ g := by
  have hneg : X ◁ (-g) = -(X ◁ g) := eq_neg_of_add_eq_zero_left <| by
    rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel, MonoidalPreadditive.whiskerLeft_zero]
  rw [sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add, hneg, ← sub_eq_add_neg]

private lemma sub_whiskerRight_hom {X Y : FDRep k G} (f g : X ⟶ Y) (Z : FDRep k G) :
    (f - g) ▷ Z = f ▷ Z - g ▷ Z := by
  have hneg : (-g) ▷ Z = -(g ▷ Z) := eq_neg_of_add_eq_zero_left <| by
    rw [← MonoidalPreadditive.add_whiskerRight, neg_add_cancel,
      MonoidalPreadditive.zero_whiskerRight]
  rw [sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, hneg, ← sub_eq_add_neg]

variable (u : G) [IsCentralInvolution u]

/-- The `G`-equivariant endomorphism of `V : FDRep k G` given by a central involution `u : G`. -/
noncomputable def uAction (V : FDRep k G) : V ⟶ V where
  hom := FGModuleCat.ofHom (V.ρ u)
  comm g := by
    apply FGModuleCat.hom_ext; ext v
    change V.ρ u (V.ρ g v) = V.ρ g (V.ρ u v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
      IsCentralInvolution.mul_comm (u := u) g]

@[simp] theorem uAction_hom_hom (V : FDRep k G) : (uAction u V).hom.hom.hom = V.ρ u := rfl

@[simp] theorem uAction_comp_self (V : FDRep k G) : uAction u V ≫ uAction u V = 𝟙 V := by
  ext1; apply FGModuleCat.hom_ext; ext v
  change V.ρ u (V.ρ u v) = v
  rw [← mul_apply_eq_comp, ← map_mul, IsCentralInvolution.mul_self, map_one, one_apply_eq_self]

@[reassoc (attr := simp)]
theorem uAction_naturality {V W : FDRep k G} (f : V ⟶ W) : f ≫ uAction u W = uAction u V ≫ f := by
  ext1; apply FGModuleCat.hom_ext; ext v
  simpa using (LinearMap.congr_fun (FDRep.hom_hom_hom_comm f u) v).symm

@[simp] theorem uAction_tensorUnit : uAction u (𝟙_ (FDRep k G)) = 𝟙 (𝟙_ (FDRep k G)) := by
  ext1; apply FGModuleCat.hom_ext; rfl

@[simp] theorem uAction_tensorObj (V W : FDRep k G) :
    uAction u (V ⊗ W) = uAction u V ⊗ₘ uAction u W := by
  ext1; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro v w; rfl

@[simp] theorem uAction_one (V : FDRep k G) : uAction (1 : G) V = 𝟙 V := by
  ext1; apply FGModuleCat.hom_ext; ext v; simp

end UAction

section SuperBraidingMorphisms

variable {k : Type u₁} {G : Type v} [CommRing k] [Invertible (2 : k)] [Monoid G]
variable (u : G) [IsCentralInvolution u]

/-- The even eigenspace projection `⅟2 • (𝟙 V + uAction u V)` in `FDRep k G`. -/
noncomputable def evenProjHom (V : FDRep k G) : V ⟶ V := ⅟(2 : k) • (𝟙 V + uAction u V)

/-- The odd eigenspace projection `⅟2 • (𝟙 V - uAction u V)` in `FDRep k G`. -/
noncomputable def oddProjHom (V : FDRep k G) : V ⟶ V := ⅟(2 : k) • (𝟙 V - uAction u V)

theorem evenProjHom_def (V : FDRep k G) : evenProjHom u V = ⅟(2 : k) • (𝟙 V + uAction u V) := rfl

theorem oddProjHom_def (V : FDRep k G) : oddProjHom u V = ⅟(2 : k) • (𝟙 V - uAction u V) := rfl

@[simp] theorem evenProjHom_hom_hom (V : FDRep k G) :
    (evenProjHom u V).hom.hom.hom = Module.End.evenProj (V.ρ u) := by
  ext v; simp [evenProjHom, Module.End.evenProj_apply]

@[simp] theorem oddProjHom_hom_hom (V : FDRep k G) :
    (oddProjHom u V).hom.hom.hom = Module.End.oddProj (V.ρ u) := by
  ext v; simp [oddProjHom, Module.End.oddProj_apply]

@[simp] theorem evenProjHom_add_oddProjHom (V : FDRep k G) :
    evenProjHom u V + oddProjHom u V = 𝟙 V := by
  rw [evenProjHom_def, oddProjHom_def, ← smul_add, add_add_sub_cancel, ← two_smul k (𝟙 V),
    smul_smul, invOf_mul_self, one_smul]

theorem uAction_eq_id_sub_two_smul_oddProjHom (V : FDRep k G) :
    uAction u V = 𝟙 V - (2 : k) • oddProjHom u V := by
  rw [oddProjHom_def, smul_smul, mul_invOf_self, one_smul, sub_sub_cancel]

@[simp] theorem oddProjHom_comp_self (V : FDRep k G) :
    oddProjHom u V ≫ oddProjHom u V = oddProjHom u V := by
  rw [oddProjHom_def, Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    uAction_comp_self]
  have h : 𝟙 V - uAction u V - (uAction u V - 𝟙 V) = (2 : k) • (𝟙 V - uAction u V) := by
    rw [two_smul]; abel
  rw [h, smul_smul, mul_assoc, invOf_mul_self, mul_one]

@[reassoc (attr := simp)]
theorem oddProjHom_naturality {V W : FDRep k G} (f : V ⟶ W) :
    f ≫ oddProjHom u W = oddProjHom u V ≫ f := by simp [oddProjHom_def]

@[simp] theorem oddProjHom_tensorUnit : oddProjHom u (𝟙_ (FDRep k G)) = 0 := by
  simp [oddProjHom_def]

@[simp] theorem oddProjHom_one (V : FDRep k G) : oddProjHom (1 : G) V = 0 := by
  simp [oddProjHom_def]

/-- Tensor-product formula: `P_{V ⊗ W} = P_V ▷ W + V ◁ P_W - 2 • (P_V ⊗ₘ P_W)`. -/
theorem oddProjHom_tensorObj (V W : FDRep k G) :
    oddProjHom u (V ⊗ W) =
      oddProjHom u V ▷ W + V ◁ oddProjHom u W - (2 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W) := by
  have h4 : (2 : k) * 2 = 4 := by norm_num
  have hu : uAction u (V ⊗ W) =
      𝟙 (V ⊗ W) - (2 : k) • (oddProjHom u V ▷ W) - (2 : k) • (V ◁ oddProjHom u W) +
        (4 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W) := by
    rw [uAction_tensorObj, uAction_eq_id_sub_two_smul_oddProjHom u V,
      uAction_eq_id_sub_two_smul_oddProjHom u W, tensorHom_def, sub_whiskerRight_hom,
      whiskerLeft_sub_hom]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id, ← tensorHom_def,
      smul_sub, smul_smul, h4]
    abel
  rw [oddProjHom_def, hu]
  have hsub : 𝟙 (V ⊗ W) -
      (𝟙 (V ⊗ W) - (2 : k) • (oddProjHom u V ▷ W) - (2 : k) • (V ◁ oddProjHom u W) +
        (4 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W)) =
      (2 : k) • (oddProjHom u V ▷ W + V ◁ oddProjHom u W -
        (2 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W)) := by
    simp only [smul_sub, smul_add, smul_smul, h4]; abel
  rw [hsub, smul_smul, invOf_mul_self, one_smul]

/-- The Koszul sign-twist automorphism `𝟙 (V ⊗ W) - 2 • (oddProjHom u V ⊗ₘ oddProjHom u W)`. -/
noncomputable def superTwistHom (V W : FDRep k G) : V ⊗ W ⟶ V ⊗ W :=
  𝟙 (V ⊗ W) - (2 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W)

theorem superTwistHom_def (V W : FDRep k G) :
    superTwistHom u V W = 𝟙 (V ⊗ W) - (2 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W) := rfl

@[simp] theorem superTwistHom_comp_self (V W : FDRep k G) :
    superTwistHom u V W ≫ superTwistHom u V W = 𝟙 (V ⊗ W) := by
  rw [superTwistHom_def]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    Linear.smul_comp, Linear.comp_smul, tensorHom_comp_tensorHom, oddProjHom_comp_self,
    smul_sub, smul_smul]
  have h4 : (2 : k) * 2 = 4 := by norm_num
  have h22 : (2 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W) +
      (2 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W) =
      (4 : k) • (oddProjHom u V ⊗ₘ oddProjHom u W) := by rw [← add_smul]; norm_num
  rw [h4, ← h22]; abel

@[reassoc (attr := simp)]
theorem superTwistHom_naturality {V V' W W' : FDRep k G} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ superTwistHom u V' W' = superTwistHom u V W ≫ (f ⊗ₘ g) := by
  simp only [superTwistHom_def, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp, Linear.comp_smul, Linear.smul_comp, tensorHom_comp_tensorHom,
    oddProjHom_naturality]

/-- The `u`-twisted symmetric braiding morphism `V ⊗ W ⟶ W ⊗ V` in `FDRep k G`. -/
noncomputable def superBraidingHom (V W : FDRep k G) : V ⊗ W ⟶ W ⊗ V :=
  superTwistHom u V W ≫ (β_ V W).hom

theorem superBraidingHom_def (V W : FDRep k G) :
    superBraidingHom u V W = superTwistHom u V W ≫ (β_ V W).hom := rfl

theorem superBraidingHom_eq_braiding_comp_superTwist (V W : FDRep k G) :
    superBraidingHom u V W = (β_ V W).hom ≫ superTwistHom u W V := by
  simp only [superBraidingHom_def, superTwistHom_def, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul, braiding_naturality]

/-- Formula for `FDRep.superBraidingHom u V W` in terms of `uAction`. -/
theorem superBraidingHom_eq_invOf_two_smul (V W : FDRep k G) :
    superBraidingHom u V W =
      ⅟(2 : k) • ((β_ V W).hom ≫
        (𝟙 (W ⊗ V) + uAction u W ▷ V + W ◁ uAction u V - uAction u W ⊗ₘ uAction u V)) := by
  rw [superBraidingHom_eq_braiding_comp_superTwist, superTwistHom_def, oddProjHom_def,
    oddProjHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul]
  have h2 : (2 : k) * ⅟(2 : k) * ⅟(2 : k) = ⅟(2 : k) := by rw [mul_invOf_self, one_mul]
  have h1 : (β_ V W).hom ≫ 𝟙 (W ⊗ V) =
      ⅟(2 : k) • ((β_ V W).hom ≫ ((2 : k) • 𝟙 (W ⊗ V))) := by
    rw [Linear.comp_smul, smul_smul, invOf_mul_self, one_smul]
  rw [h2, Preadditive.comp_sub, Linear.comp_smul, h1, ← smul_sub, ← Preadditive.comp_sub]
  congr 2; rw [sub_whiskerRight_hom, whiskerLeft_sub_hom]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, id_whiskerRight, whiskerLeft_id,
    Category.id_comp, Category.comp_id, ← tensorHom_def, two_smul]
  abel

theorem superBraidingHom_apply (V W : FDRep k G) (v : V) (w : W) :
    (superBraidingHom u V W).hom.hom.hom (v ⊗ₜ[k] w) =
      ⅟(2 : k) • (w ⊗ₜ[k] v + (W.ρ u w) ⊗ₜ[k] v + w ⊗ₜ[k] (V.ρ u v) -
        (W.ρ u w) ⊗ₜ[k] (V.ρ u v)) := by
  rw [superBraidingHom_eq_invOf_two_smul]; rfl

theorem superBraidingHom_apply_oddProj (V W : FDRep k G) (v : V) (w : W) :
    (superBraidingHom u V W).hom.hom.hom (v ⊗ₜ[k] w) =
      w ⊗ₜ[k] v - (2 : k) • (Module.End.oddProj (W.ρ u) w ⊗ₜ[k] Module.End.oddProj (V.ρ u) v) := by
  rw [superBraidingHom_eq_braiding_comp_superTwist, superTwistHom_def]
  change w ⊗ₜ[k] v - (2 : k) • ((oddProjHom u W).hom.hom.hom w ⊗ₜ[k]
    (oddProjHom u V).hom.hom.hom v) = _
  rw [oddProjHom_hom_hom, oddProjHom_hom_hom]

@[simp] theorem superBraidingHom_one (V W : FDRep k G) :
    superBraidingHom (1 : G) V W = (β_ V W).hom := by
  simp [superBraidingHom_def, superTwistHom_def]

@[simp] theorem superBraidingHom_comp_self (V W : FDRep k G) :
    superBraidingHom u V W ≫ superBraidingHom u W V = 𝟙 (V ⊗ W) := by
  rw [superBraidingHom_def, superBraidingHom_eq_braiding_comp_superTwist, Category.assoc,
    SymmetricCategory.symmetry_assoc, superTwistHom_comp_self]

@[reassoc (attr := simp)]
theorem superBraidingHom_naturality_left {V V' : FDRep k G} (f : V ⟶ V') (W : FDRep k G) :
    f ▷ W ≫ superBraidingHom u V' W = superBraidingHom u V W ≫ W ◁ f := by
  rw [superBraidingHom_def, superBraidingHom_def, ← tensorHom_id,
    superTwistHom_naturality_assoc, tensorHom_id, braiding_naturality_left, Category.assoc]

@[reassoc (attr := simp)]
theorem superBraidingHom_naturality_right (V : FDRep k G) {W W' : FDRep k G} (g : W ⟶ W') :
    V ◁ g ≫ superBraidingHom u V W' = superBraidingHom u V W ≫ g ▷ V := by
  rw [superBraidingHom_def, superBraidingHom_def, ← id_tensorHom,
    superTwistHom_naturality_assoc, id_tensorHom, braiding_naturality_right, Category.assoc]

private lemma superTwistHom_tensor_right (X Y Z : FDRep k G) :
    (α_ X Y Z).hom ≫ superTwistHom u X (Y ⊗ Z) =
      (superTwistHom u X Y ▷ Z) ≫ (α_ X Y Z).hom ≫
        (𝟙 (X ⊗ (Y ⊗ Z)) - (2 : k) • (oddProjHom u X ⊗ₘ (Y ◁ oddProjHom u Z))) := by
  rw [superTwistHom_def, superTwistHom_def, oddProjHom_tensorObj, sub_whiskerRight_hom]
  simp only [MonoidalLinear.smul_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub,
    Linear.smul_comp, Linear.comp_smul, id_whiskerRight, Category.id_comp, Category.comp_id]
  have h1 : (oddProjHom u X ⊗ₘ (oddProjHom u Y ▷ Z + Y ◁ oddProjHom u Z -
      (2 : k) • (oddProjHom u Y ⊗ₘ oddProjHom u Z))) =
      oddProjHom u X ⊗ₘ (oddProjHom u Y ▷ Z) + oddProjHom u X ⊗ₘ (Y ◁ oddProjHom u Z) -
      (2 : k) • (oddProjHom u X ⊗ₘ (oddProjHom u Y ⊗ₘ oddProjHom u Z)) := by
    simp only [tensorHom_def, whiskerLeft_sub_hom, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sub, Preadditive.comp_add, Linear.comp_smul]
  have ha1 : (α_ X Y Z).hom ≫ (oddProjHom u X ⊗ₘ (oddProjHom u Y ▷ Z)) =
      ((oddProjHom u X ⊗ₘ oddProjHom u Y) ▷ Z) ≫ (α_ X Y Z).hom := by
    symm; rw [← tensorHom_id, ← tensorHom_id, associator_naturality, tensorHom_id]
  have ha2 : ((oddProjHom u X ⊗ₘ oddProjHom u Y) ▷ Z) ≫ (α_ X Y Z).hom ≫
      (oddProjHom u X ⊗ₘ (Y ◁ oddProjHom u Z)) =
      (α_ X Y Z).hom ≫ (oddProjHom u X ⊗ₘ (oddProjHom u Y ⊗ₘ oddProjHom u Z)) := by
    rw [← Category.assoc, ← ha1, Category.assoc, tensorHom_comp_tensorHom, oddProjHom_comp_self,
      ← tensorHom_def]
  rw [h1]
  simp only [Preadditive.comp_sub, Preadditive.comp_add, Linear.comp_smul, smul_sub, smul_add,
    smul_smul, ha1, ha2]
  abel

/-- Forward hexagon identity for `FDRep.superBraidingHom`. -/
theorem superBraidingHom_hexagon_forward (X Y Z : FDRep k G) :
    (α_ X Y Z).hom ≫ superBraidingHom u X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      superBraidingHom u X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superBraidingHom u X Z := by
  have hmove : (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superTwistHom u X Z =
      (α_ X Y Z).hom ≫
        (𝟙 (X ⊗ (Y ⊗ Z)) - (2 : k) • (oddProjHom u X ⊗ₘ (Y ◁ oddProjHom u Z))) ≫
        (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
    simp only [superTwistHom_def, whiskerLeft_sub_hom, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp, Iso.hom_inv_id_assoc]
    congr 2
    calc (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (oddProjHom u X ⊗ₘ oddProjHom u Z)
        = (β_ X Y).hom ▷ Z ≫ ((Y ◁ oddProjHom u X) ⊗ₘ oddProjHom u Z) ≫ (α_ Y X Z).hom := by
            rw [← id_tensorHom (X := Y), ← id_tensorHom (X := Y), ← associator_naturality]
      _ = ((oddProjHom u X ▷ Y) ⊗ₘ oddProjHom u Z) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
            rw [← tensorHom_id (f := (β_ X Y).hom), tensorHom_comp_tensorHom_assoc,
              ← braiding_naturality_left, Category.id_comp, ← Category.comp_id (oddProjHom u Z),
              ← tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_id]
      _ = (α_ X Y Z).hom ≫ (oddProjHom u X ⊗ₘ (Y ◁ oddProjHom u Z)) ≫
            (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom := by
            symm
            rw [← tensorHom_id (f := oddProjHom u X), ← id_tensorHom (X := Y),
              ← associator_naturality_assoc, Iso.hom_inv_id_assoc]
  calc (α_ X Y Z).hom ≫ superBraidingHom u X (Y ⊗ Z) ≫ (α_ Y Z X).hom
      = ((α_ X Y Z).hom ≫ superTwistHom u X (Y ⊗ Z)) ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
          simp only [superBraidingHom_def, Category.assoc]
    _ = (superTwistHom u X Y ▷ Z) ≫ (α_ X Y Z).hom ≫
          (𝟙 (X ⊗ (Y ⊗ Z)) - (2 : k) • (oddProjHom u X ⊗ₘ (Y ◁ oddProjHom u Z))) ≫
          (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom) := by
          rw [superTwistHom_tensor_right, ← hexagon_forward]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (superTwistHom u X Y ▷ Z) ≫ ((β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
          Y ◁ superTwistHom u X Z) ≫ Y ◁ (β_ X Z).hom := by
          simp only [← Category.assoc]; congr 1; simp only [Category.assoc, hmove]
    _ = superBraidingHom u X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ superBraidingHom u X Z := by
          simp only [superBraidingHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- The `u`-twisted symmetric braiding isomorphism `V ⊗ W ≅ W ⊗ V` in `FDRep k G`. -/
noncomputable def superBraidingIso (V W : FDRep k G) : V ⊗ W ≅ W ⊗ V where
  hom := superBraidingHom u V W
  inv := superBraidingHom u W V
  hom_inv_id := superBraidingHom_comp_self u V W
  inv_hom_id := superBraidingHom_comp_self u W V

@[simp] theorem superBraidingIso_hom (V W : FDRep k G) :
    (superBraidingIso u V W).hom = superBraidingHom u V W := rfl

@[simp] theorem superBraidingIso_inv (V W : FDRep k G) :
    (superBraidingIso u V W).inv = superBraidingHom u W V := rfl

/-- Reverse hexagon identity for `FDRep.superBraidingHom`. -/
theorem superBraidingHom_hexagon_reverse (X Y Z : FDRep k G) :
    (α_ X Y Z).inv ≫ superBraidingHom u (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ superBraidingHom u Y Z ≫ (α_ X Z Y).inv ≫ superBraidingHom u X Z ▷ Y := by
  let eL : (Z ⊗ X) ⊗ Y ≅ X ⊗ (Y ⊗ Z) := α_ Z X Y ≪≫ superBraidingIso u Z (X ⊗ Y) ≪≫ α_ X Y Z
  let eR : (Z ⊗ X) ⊗ Y ≅ X ⊗ (Y ⊗ Z) :=
    whiskerRightIso (superBraidingIso u Z X) Y ≪≫ α_ X Z Y ≪≫
      whiskerLeftIso X (superBraidingIso u Z Y)
  simpa [eL, eR, Category.assoc] using
    congrArg Iso.inv (Iso.ext (superBraidingHom_hexagon_forward u Z X Y) : eL = eR)

end SuperBraidingMorphisms

/-! ### The super-representation category `FDRep.SuperFDRep k G u` -/

/-- The super-representation category `Rep(G)_u`: a thin wrapper around `FDRep k G` carrying its
abelian, `k`-linear, monoidal, and rigid structure, equipped with the `u`-twisted symmetric
braiding when `u` is a central involution and `2` is invertible in `k`. -/
@[ext]
structure SuperFDRep (k : Type u₁) (G : Type v) [Ring k] [Monoid G] (u : G) where
  /-- The underlying finite-dimensional representation in `FDRep k G`. -/
  rep : FDRep k G

namespace SuperFDRep

section Category

variable {k : Type u₁} {G : Type v} [Ring k] [Monoid G] {u : G}

/-- Morphisms in `SuperFDRep k G u` are morphisms of the underlying representations. -/
@[ext]
structure Hom (V W : SuperFDRep k G u) where
  /-- The underlying morphism in `FDRep k G`. -/
  hom : V.rep ⟶ W.rep

/-- The category structure on `SuperFDRep k G u`, induced from `FDRep k G`. -/
instance instCategory : Category (SuperFDRep k G u) where
  Hom V W := Hom V W
  id V := ⟨𝟙 V.rep⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

@[ext] theorem hom_ext {V W : SuperFDRep k G u} {f g : V ⟶ W} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp] theorem id_hom (V : SuperFDRep k G u) : (𝟙 V : V ⟶ V).hom = 𝟙 V.rep := rfl

@[simp, reassoc] theorem comp_hom {U V W : SuperFDRep k G u} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct a morphism in `SuperFDRep k G u` from a morphism of underlying representations. -/
def homMk {V W : SuperFDRep k G u} (f : V.rep ⟶ W.rep) : V ⟶ W := ⟨f⟩

@[simp] theorem homMk_hom {V W : SuperFDRep k G u} (f : V.rep ⟶ W.rep) : (homMk f).hom = f := rfl

@[simp] theorem homMk_rep {V W : SuperFDRep k G u} (f : V ⟶ W) : homMk f.hom = f := rfl

/-- Construct an isomorphism in `SuperFDRep k G u` from an isomorphism of underlying reps. -/
def isoMk {V W : SuperFDRep k G u} (e : V.rep ≅ W.rep) : V ≅ W where
  hom := homMk e.hom
  inv := homMk e.inv
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp] theorem isoMk_hom_hom {V W : SuperFDRep k G u} (e : V.rep ≅ W.rep) :
    (isoMk e).hom.hom = e.hom := rfl

@[simp] theorem isoMk_inv_hom {V W : SuperFDRep k G u} (e : V.rep ≅ W.rep) :
    (isoMk e).inv.hom = e.inv := rfl

variable (k G u)

/-- The forgetful functor `SuperFDRep k G u ⥤ FDRep k G`. -/
def forget : SuperFDRep k G u ⥤ FDRep k G where
  obj V := V.rep
  map f := f.hom

/-- The canonical inclusion functor `FDRep k G ⥤ SuperFDRep k G u`. -/
def ofFunctor : FDRep k G ⥤ SuperFDRep k G u where
  obj V := ⟨V⟩
  map f := ⟨f⟩

/-- The canonical equivalence `SuperFDRep k G u ≌ FDRep k G` (additive, strong monoidal,
in general non-braided). -/
def forgetEquiv : SuperFDRep k G u ≌ FDRep k G where
  functor := forget k G u
  inverse := ofFunctor k G u
  unitIso := Iso.refl _
  counitIso := Iso.refl _

variable {k G u}

@[simp] theorem forget_obj (V : SuperFDRep k G u) : (forget k G u).obj V = V.rep := rfl

@[simp] theorem forget_map {V W : SuperFDRep k G u} (f : V ⟶ W) :
    (forget k G u).map f = f.hom := rfl

@[simp] theorem ofFunctor_obj (V : FDRep k G) : (ofFunctor k G u).obj V = ⟨V⟩ := rfl

@[simp] theorem ofFunctor_map {V W : FDRep k G} (f : V ⟶ W) :
    (ofFunctor k G u).map f = homMk f := rfl

@[simp] theorem forgetEquiv_functor : (forgetEquiv k G u).functor = forget k G u := rfl

@[simp] theorem forgetEquiv_inverse : (forgetEquiv k G u).inverse = ofFunctor k G u := rfl

instance instIsEquivalenceForget : (forget k G u).IsEquivalence :=
  (forgetEquiv k G u).isEquivalence_functor

instance instIsEquivalenceOfFunctor : (ofFunctor k G u).IsEquivalence :=
  (forgetEquiv k G u).isEquivalence_inverse

end Category

section PreadditiveLinear

variable {k : Type u₁} {G : Type v} [CommRing k] [Monoid G] {u : G}

instance instAddHom (V W : SuperFDRep k G u) : Add (V ⟶ W) := ⟨fun f g ↦ ⟨f.hom + g.hom⟩⟩

instance instZeroHom (V W : SuperFDRep k G u) : Zero (V ⟶ W) := ⟨⟨0⟩⟩

instance instNegHom (V W : SuperFDRep k G u) : Neg (V ⟶ W) := ⟨fun f ↦ ⟨-f.hom⟩⟩

instance instSubHom (V W : SuperFDRep k G u) : Sub (V ⟶ W) := ⟨fun f g ↦ ⟨f.hom - g.hom⟩⟩

instance instSMulNatHom (V W : SuperFDRep k G u) : SMul ℕ (V ⟶ W) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩

instance instSMulIntHom (V W : SuperFDRep k G u) : SMul ℤ (V ⟶ W) := ⟨fun n f ↦ ⟨n • f.hom⟩⟩

instance instAddCommGroupHom (V W : SuperFDRep k G u) : AddCommGroup (V ⟶ W) :=
  Function.Injective.addCommGroup Hom.hom (fun _ _ h ↦ hom_ext h) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_hom (V W : SuperFDRep k G u) : (0 : V ⟶ W).hom = 0 := rfl

@[simp] theorem add_hom {V W : SuperFDRep k G u} (f g : V ⟶ W) : (f + g).hom = f.hom + g.hom := rfl

@[simp] theorem neg_hom {V W : SuperFDRep k G u} (f : V ⟶ W) : (-f).hom = -f.hom := rfl

@[simp] theorem sub_hom {V W : SuperFDRep k G u} (f g : V ⟶ W) : (f - g).hom = f.hom - g.hom := rfl

instance instPreadditive : Preadditive (SuperFDRep k G u) where
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

instance instAdditiveForget : (forget k G u).Additive where map_add := fun {_ _ _ _} ↦ rfl

instance instAdditiveOfFunctor : (ofFunctor k G u).Additive where map_add := fun {_ _ _ _} ↦ rfl

instance instSMulHom (V W : SuperFDRep k G u) : SMul k (V ⟶ W) := ⟨fun c f ↦ ⟨c • f.hom⟩⟩

instance instModuleHom (V W : SuperFDRep k G u) : Module k (V ⟶ W) :=
  Function.Injective.module k
    { toFun := Hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ hom_ext h) (fun _ _ ↦ rfl)

@[simp] theorem smul_hom {V W : SuperFDRep k G u} (c : k) (f : V ⟶ W) :
    (c • f).hom = c • f.hom := rfl

instance instLinear : Linear k (SuperFDRep k G u) where
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _)

instance instLinearForget : (forget k G u).Linear k where map_smul := fun _ _ ↦ rfl

instance instLinearOfFunctor : (ofFunctor k G u).Linear k where map_smul := fun _ _ ↦ rfl

/-- The `k`-linear equivalence `(V ⟶ W) ≃ₗ[k] (V.rep ⟶ W.rep)` induced by `forget`. -/
def forgetLinearEquiv (V W : SuperFDRep k G u) : (V ⟶ W) ≃ₗ[k] (V.rep ⟶ W.rep) where
  toFun f := f.hom
  invFun f := homMk f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem forgetLinearEquiv_apply {V W : SuperFDRep k G u} (f : V ⟶ W) :
    forgetLinearEquiv V W f = f.hom := rfl

@[simp] theorem forgetLinearEquiv_symm_apply {V W : SuperFDRep k G u} (f : V.rep ⟶ W.rep) :
    (forgetLinearEquiv V W).symm f = homMk f := rfl

end PreadditiveLinear

section Abelian

variable {k : Type u₁} {G : Type v} [Field k] [Monoid G] {u : G}

instance instFiniteDimensionalHom (V W : SuperFDRep k G u) : FiniteDimensional k (V ⟶ W) :=
  (forgetLinearEquiv V W).symm.finiteDimensional

noncomputable instance instHasLimitsOfShape (J : Type*) [Category* J]
    [HasLimitsOfShape J (FDRep k G)] : HasLimitsOfShape J (SuperFDRep k G u) :=
  Adjunction.hasLimitsOfShape_of_equivalence (forget k G u)

noncomputable instance instHasFiniteLimits : HasFiniteLimits (SuperFDRep k G u) :=
  ⟨fun _ ↦ inferInstance⟩

noncomputable instance instHasFiniteBiproducts : HasFiniteBiproducts (SuperFDRep k G u) :=
  HasFiniteBiproducts.of_hasFiniteProducts

noncomputable instance instAbelian : Abelian (SuperFDRep k G u) :=
  abelianOfEquivalence (forget k G u)

end Abelian

section Monoidal

variable {k : Type u₁} {G : Type v} [CommRing k] [Monoid G] {u : G}

/-- The monoidal data on `SuperFDRep k G u`, transferred directly from `FDRep k G`. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (SuperFDRep k G u) where
  tensorObj V W := ⟨V.rep ⊗ W.rep⟩
  tensorUnit := ⟨𝟙_ (FDRep k G)⟩
  whiskerLeft V _ _ f := ⟨V.rep ◁ f.hom⟩
  whiskerRight f W := ⟨f.hom ▷ W.rep⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom⟩
  associator X Y Z := isoMk (α_ X.rep Y.rep Z.rep)
  leftUnitor X := isoMk (λ_ X.rep)
  rightUnitor X := isoMk (ρ_ X.rep)

@[simp] theorem tensorObj_rep (V W : SuperFDRep k G u) : (V ⊗ W).rep = V.rep ⊗ W.rep := rfl

@[simp] theorem tensorUnit_rep : (𝟙_ (SuperFDRep k G u)).rep = 𝟙_ (FDRep k G) := rfl

@[simp] theorem whiskerLeft_hom (V : SuperFDRep k G u) {W₁ W₂ : SuperFDRep k G u} (f : W₁ ⟶ W₂) :
    (V ◁ f).hom = V.rep ◁ f.hom := rfl

@[simp] theorem whiskerRight_hom {V₁ V₂ : SuperFDRep k G u} (f : V₁ ⟶ V₂) (W : SuperFDRep k G u) :
    (f ▷ W).hom = f.hom ▷ W.rep := rfl

@[simp] theorem tensorHom_hom {V₁ V₂ W₁ W₂ : SuperFDRep k G u} (f : V₁ ⟶ V₂) (g : W₁ ⟶ W₂) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

@[simp] theorem associator_hom_hom (X Y Z : SuperFDRep k G u) :
    (α_ X Y Z).hom.hom = (α_ X.rep Y.rep Z.rep).hom := rfl

@[simp] theorem associator_inv_hom (X Y Z : SuperFDRep k G u) :
    (α_ X Y Z).inv.hom = (α_ X.rep Y.rep Z.rep).inv := rfl

@[simp] theorem leftUnitor_hom_hom (X : SuperFDRep k G u) : (λ_ X).hom.hom = (λ_ X.rep).hom := rfl

@[simp] theorem leftUnitor_inv_hom (X : SuperFDRep k G u) : (λ_ X).inv.hom = (λ_ X.rep).inv := rfl

@[simp] theorem rightUnitor_hom_hom (X : SuperFDRep k G u) : (ρ_ X).hom.hom = (ρ_ X.rep).hom := rfl

@[simp] theorem rightUnitor_inv_hom (X : SuperFDRep k G u) : (ρ_ X).inv.hom = (ρ_ X.rep).inv := rfl

noncomputable instance instMonoidalCategory : MonoidalCategory (SuperFDRep k G u) :=
  Monoidal.induced (forget k G u) { μIso := fun _ _ ↦ Iso.refl _, εIso := Iso.refl _ }

noncomputable instance instMonoidalForget : (forget k G u).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ ↦ Iso.refl _ }

@[simp] theorem forget_ε : ε (forget k G u) = 𝟙 _ := rfl

@[simp] theorem forget_η : η (forget k G u) = 𝟙 _ := rfl

@[simp] theorem forget_μ (V W : SuperFDRep k G u) : μ (forget k G u) V W = 𝟙 _ := rfl

@[simp] theorem forget_δ (V W : SuperFDRep k G u) : δ (forget k G u) V W = 𝟙 _ := rfl

noncomputable instance instMonoidalOfFunctor : (ofFunctor k G u).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ ↦ Iso.refl _ }

instance instMonoidalPreadditive : MonoidalPreadditive (SuperFDRep k G u) where
  whiskerLeft_zero := hom_ext MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := hom_ext MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := fun _ _ ↦ hom_ext (MonoidalPreadditive.whiskerLeft_add _ _)
  add_whiskerRight := fun _ _ ↦ hom_ext (MonoidalPreadditive.add_whiskerRight _ _)

instance instMonoidalLinear : MonoidalLinear k (SuperFDRep k G u) :=
  MonoidalLinear.ofFaithful (R := k) (forget k G u)

end Monoidal

section Rigid

variable {k : Type u₁} {G : Type v} [Field k] [Group G] {u : G}

/-- `SuperFDRep k G u` is a rigid category, with duals, evaluations, and coevaluations transferred
directly from `FDRep k G`. -/
noncomputable instance instRigidCategory : RigidCategory (SuperFDRep k G u) where
  rightDual V :=
    { rightDual := ⟨V.repᘁ⟩
      exact :=
        { evaluation' := homMk (ε_ V.rep V.repᘁ)
          coevaluation' := homMk (η_ V.rep V.repᘁ)
          evaluation_coevaluation' := hom_ext (evaluation_coevaluation V.rep V.repᘁ)
          coevaluation_evaluation' := hom_ext (coevaluation_evaluation V.rep V.repᘁ) } }
  leftDual V :=
    { leftDual := ⟨ᘁV.rep⟩
      exact :=
        { evaluation' := homMk (ε_ (ᘁV.rep) V.rep)
          coevaluation' := homMk (η_ (ᘁV.rep) V.rep)
          evaluation_coevaluation' := hom_ext (evaluation_coevaluation (ᘁV.rep) V.rep)
          coevaluation_evaluation' := hom_ext (coevaluation_evaluation (ᘁV.rep) V.rep) } }

@[simp] theorem rightDual_rep (V : SuperFDRep k G u) : (Vᘁ).rep = V.repᘁ := rfl

@[simp] theorem leftDual_rep (V : SuperFDRep k G u) : (ᘁV).rep = ᘁV.rep := rfl

@[simp] theorem evaluation_hom (V : SuperFDRep k G u) : (ε_ V Vᘁ).hom = ε_ V.rep V.repᘁ := rfl

@[simp] theorem coevaluation_hom (V : SuperFDRep k G u) : (η_ V Vᘁ).hom = η_ V.rep V.repᘁ := rfl

@[simp] theorem formToRightDual_hom {V : SuperFDRep k G u} (b : V ⊗ V ⟶ 𝟙_ (SuperFDRep k G u)) :
    (formToRightDual b).hom = formToRightDual b.hom := by
  symm; rw [formToRightDual_eq_iff]
  exact congrArg Hom.hom (formToRightDual_whiskerRight_comp_evaluation b)

/-- A bilinear form in `SuperFDRep k G u` is non-singular iff its underlying form in `FDRep` is. -/
theorem isNonsingularForm_iff {V : SuperFDRep k G u} (b : V ⊗ V ⟶ 𝟙_ (SuperFDRep k G u)) :
    IsNonsingularForm b ↔ IsNonsingularForm b.hom := by
  rw [isNonsingularForm_def, isNonsingularForm_def, ← formToRightDual_hom]
  refine ⟨fun _ ↦ Functor.map_isIso (forget k G u) (formToRightDual b), fun h ↦ ?_⟩
  have : IsIso ((forget k G u).map (formToRightDual b)) := h
  exact isIso_of_reflects_iso (formToRightDual b) (forget k G u)

end Rigid

section BraidedSymmetric

variable {k : Type u₁} {G : Type v} [CommRing k] [Invertible (2 : k)] [Monoid G]
variable {u : G} [IsCentralInvolution u]

/-- The `u`-twisted braided monoidal structure on `SuperFDRep k G u`. -/
noncomputable instance instBraidedCategory : BraidedCategory (SuperFDRep k G u) where
  braiding V W := isoMk (superBraidingIso u V.rep W.rep)
  braiding_naturality_left := fun f W ↦ hom_ext (superBraidingHom_naturality_left u f.hom W.rep)
  braiding_naturality_right := fun V _ _ g ↦
    hom_ext (superBraidingHom_naturality_right u V.rep g.hom)
  hexagon_forward := fun X Y Z ↦ hom_ext (superBraidingHom_hexagon_forward u X.rep Y.rep Z.rep)
  hexagon_reverse := fun X Y Z ↦ hom_ext (superBraidingHom_hexagon_reverse u X.rep Y.rep Z.rep)

/-- The `u`-twisted braiding on `SuperFDRep k G u` is symmetric. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (SuperFDRep k G u) where
  symmetry V W := hom_ext (superBraidingHom_comp_self u V.rep W.rep)

@[simp] theorem braiding_hom_hom (V W : SuperFDRep k G u) :
    (β_ V W).hom.hom = superBraidingHom u V.rep W.rep := rfl

@[simp] theorem braiding_inv_hom (V W : SuperFDRep k G u) :
    (β_ V W).inv.hom = superBraidingHom u W.rep V.rep := rfl

theorem braiding_hom_apply (V W : SuperFDRep k G u) (v : V.rep) (w : W.rep) :
    (β_ V W).hom.hom.hom.hom.hom (v ⊗ₜ[k] w) =
      ⅟(2 : k) • (w ⊗ₜ[k] v + (W.rep.ρ u w) ⊗ₜ[k] v + w ⊗ₜ[k] (V.rep.ρ u v) -
        (W.rep.ρ u w) ⊗ₜ[k] (V.rep.ρ u v)) :=
  superBraidingHom_apply u V.rep W.rep v w

theorem braiding_hom_apply_oddProj (V W : SuperFDRep k G u) (v : V.rep) (w : W.rep) :
    (β_ V W).hom.hom.hom.hom.hom (v ⊗ₜ[k] w) =
      w ⊗ₜ[k] v -
        (2 : k) • (Module.End.oddProj (W.rep.ρ u) w ⊗ₜ[k] Module.End.oddProj (V.rep.ρ u) v) :=
  superBraidingHom_apply_oddProj u V.rep W.rep v w

/-- A bilinear form `b : V ⊗ V ⟶ 𝟙_` in `SuperFDRep k G u` is symmetric iff
`superBraidingHom u V.rep V.rep ≫ b.hom = b.hom`. -/
theorem isSymmetricForm_iff {V : SuperFDRep k G u} (b : V ⊗ V ⟶ 𝟙_ (SuperFDRep k G u)) :
    IsSymmetricForm b ↔ superBraidingHom u V.rep V.rep ≫ b.hom = b.hom := by
  rw [isSymmetricForm_def]
  exact ⟨fun h ↦ congrArg Hom.hom h, fun h ↦ hom_ext h⟩

end BraidedSymmetric

section Semisimple

variable {k : Type u₁} {G : Type v} [Field k] [Monoid G] {u : G}

/-- An object `V : SuperFDRep k G u` is simple iff its underlying representation `V.rep` is. -/
theorem simple_iff_rep (V : SuperFDRep k G u) : Simple V ↔ Simple V.rep :=
  ⟨fun _ ↦ simple_obj (forget k G u) V, fun _ ↦ simple_obj (ofFunctor k G u) V.rep⟩

instance instSimpleMk (V : FDRep k G) [Simple V] : Simple (⟨V⟩ : SuperFDRep k G u) :=
  (simple_iff_rep ⟨V⟩).mpr inferInstance

instance instSimpleRep (V : SuperFDRep k G u) [Simple V] : Simple V.rep :=
  (simple_iff_rep V).mp inferInstance

instance instSimpleTensorUnit : Simple (𝟙_ (SuperFDRep k G u)) :=
  (simple_iff_rep (𝟙_ (SuperFDRep k G u))).mpr (FDRep.instSimpleTensorUnit k G)

variable (k G u)

/-- Canonical bijection on `SimpleClasses` induced by `SuperFDRep.forgetEquiv`. -/
noncomputable def simpleClassesEquiv :
    TauCeti.SimpleClasses (SuperFDRep k G u) ≃ TauCeti.SimpleClasses (FDRep k G) :=
  TauCeti.SimpleClasses.equiv (forgetEquiv k G u)

variable {k G u}

@[simp] theorem simpleClassesEquiv_classOf (V : SuperFDRep k G u) [Simple V] :
    simpleClassesEquiv k G u (TauCeti.SimpleClasses.classOf V) =
      TauCeti.SimpleClasses.classOf V.rep :=
  TauCeti.SimpleClasses.equiv_apply_classOf (forgetEquiv k G u) V

@[simp] theorem simpleClassesEquiv_symm_classOf (V : FDRep k G) [Simple V] :
    (simpleClassesEquiv k G u).symm (TauCeti.SimpleClasses.classOf V) =
      TauCeti.SimpleClasses.classOf (⟨V⟩ : SuperFDRep k G u) :=
  (simpleClassesEquiv k G u).injective (by simp)

/-- Maschke finite semisimplicity of `SuperFDRep k G u`. -/
instance instIsFiniteSemisimpleCategory {H : Type v} [Group H]
    [NeZero (Nat.card H : k)] {w : H} :
    TauCeti.IsFiniteSemisimpleCategory (SuperFDRep k H w) :=
  TauCeti.IsFiniteSemisimpleCategory.of_equivalence (forgetEquiv k H w).symm

instance instFiniteSimpleClasses {H : Type v} [Group H]
    [NeZero (Nat.card H : k)] {w : H} :
    Finite (TauCeti.SimpleClasses (SuperFDRep k H w)) :=
  Finite.of_equiv _ (simpleClassesEquiv k H w).symm

end Semisimple

end SuperFDRep

/-! ### Scalar action of `u` and super-braiding on simple representations -/

section SimpleAction

variable {k : Type u₁} {G : Type v} [Field k] [IsAlgClosed k] [Monoid G]
variable (u : G) [IsCentralInvolution u]

/-- The unique scalar `u_V : k` by which a central involution `u : G` acts on a simple
representation `V : FDRep k G` over an algebraically closed field `k`. -/
noncomputable def uScalar (V : FDRep k G) [Simple V] : k :=
  (endomorphism_simple_eq_smul_id k (uAction u V)).choose

theorem uAction_eq_uScalar_smul (V : FDRep k G) [Simple V] :
    uAction u V = uScalar u V • 𝟙 V :=
  (endomorphism_simple_eq_smul_id k (uAction u V)).choose_spec.symm

theorem uScalar_eq_iff (V : FDRep k G) [Simple V] {c : k} :
    uScalar u V = c ↔ uAction u V = c • 𝟙 V :=
  ⟨fun h ↦ h ▸ uAction_eq_uScalar_smul u V,
   fun h ↦ smul_left_injective k (CategoryTheory.id_ne_zero V)
     ((uAction_eq_uScalar_smul u V).symm.trans h)⟩

theorem rho_u_eq_uScalar_smul (V : FDRep k G) [Simple V] :
    V.ρ u = uScalar u V • LinearMap.id := by
  rw [← uAction_hom_hom u V, uAction_eq_uScalar_smul u V]; rfl

@[simp] theorem rho_u_apply_eq_uScalar_smul (V : FDRep k G) [Simple V] (v : V) :
    V.ρ u v = uScalar u V • v := by rw [rho_u_eq_uScalar_smul u V]; rfl

@[simp] theorem uScalar_sq_eq_one (V : FDRep k G) [Simple V] : uScalar u V ^ 2 = 1 := by
  have h : (uScalar u V ^ 2) • 𝟙 V = (1 : k) • 𝟙 V := by
    calc (uScalar u V ^ 2) • 𝟙 V
        = (uScalar u V • 𝟙 V) ≫ (uScalar u V • 𝟙 V) := by
            rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, sq]
      _ = uAction u V ≫ uAction u V := by rw [← uAction_eq_uScalar_smul u V]
      _ = (1 : k) • 𝟙 V := by rw [uAction_comp_self, one_smul]
  exact smul_left_injective k (CategoryTheory.id_ne_zero V) h

/-- The scalar `uScalar u V` is either `1` or `-1`. -/
theorem uScalar_eq_one_or_neg_one (V : FDRep k G) [Simple V] :
    uScalar u V = 1 ∨ uScalar u V = -1 := sq_eq_one_iff.mp (uScalar_sq_eq_one u V)

theorem uScalar_congr {V W : FDRep k G} [Simple V] [Simple W] (e : V ≅ W) :
    uScalar u V = uScalar u W := by
  rw [uScalar_eq_iff]
  have h := uAction_naturality u e.hom
  rw [uAction_eq_uScalar_smul u W, Linear.comp_smul, Category.comp_id] at h
  have h2 := congrArg (· ≫ e.inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Linear.smul_comp] at h2
  exact h2.symm

@[simp] theorem uScalar_tensorUnit :
    @uScalar k G _ _ _ u _ (𝟙_ (FDRep k G)) (FDRep.instSimpleTensorUnit k G) = 1 := by
  let _ : Simple (𝟙_ (FDRep k G)) := FDRep.instSimpleTensorUnit k G
  rw [uScalar_eq_iff, one_smul, uAction_tensorUnit]

section InvertibleTwo

variable [Invertible (2 : k)]

theorem oddProjHom_simple_eq_zero (V : FDRep k G) [Simple V] (hV : uScalar u V = 1) :
    oddProjHom u V = 0 := by
  rw [oddProjHom_def, uAction_eq_uScalar_smul u V, hV, one_smul, sub_self, smul_zero]

theorem oddProjHom_simple_eq_id (V : FDRep k G) [Simple V] (hV : uScalar u V = -1) :
    oddProjHom u V = 𝟙 V := by
  rw [oddProjHom_def, uAction_eq_uScalar_smul u V, hV, neg_one_smul, sub_neg_eq_add,
    ← two_smul k (𝟙 V), smul_smul, invOf_mul_self, one_smul]

/-- On simple `V, W` with `uScalar u V = 1 ∨ uScalar u W = 1`, `superBraidingHom` is the flip. -/
theorem superBraidingHom_simple_of_one (V W : FDRep k G) [Simple V] [Simple W]
    (h : uScalar u V = 1 ∨ uScalar u W = 1) :
    superBraidingHom u V W = (β_ V W).hom := by
  rcases h with hV | hW
  · rw [superBraidingHom_def, superTwistHom_def, oddProjHom_simple_eq_zero u V hV, tensorHom_def,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, smul_zero, sub_zero, Category.id_comp]
  · rw [superBraidingHom_def, superTwistHom_def, oddProjHom_simple_eq_zero u W hW, tensorHom_def,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero, smul_zero, sub_zero, Category.id_comp]

/-- On simple `V, W` with `uScalar u V = -1` and `uScalar u W = -1`,
`superBraidingHom u V W = -β_{V, W}`. -/
theorem superBraidingHom_simple_of_neg_one (V W : FDRep k G) [Simple V] [Simple W]
    (hV : uScalar u V = -1) (hW : uScalar u W = -1) :
    superBraidingHom u V W = -(β_ V W).hom := by
  rw [superBraidingHom_def, superTwistHom_def, oddProjHom_simple_eq_id u V hV,
    oddProjHom_simple_eq_id u W hW, id_tensorHom_id, Preadditive.sub_comp, Linear.smul_comp,
    Category.id_comp, two_smul]
  abel

/-- On any simple representation `V`, `superBraidingHom u V V = uScalar u V • (β_ V V).hom`. -/
theorem superBraidingHom_simple_self (V : FDRep k G) [Simple V] :
    superBraidingHom u V V = uScalar u V • (β_ V V).hom := by
  rcases uScalar_eq_one_or_neg_one u V with hV | hV
  · rw [superBraidingHom_simple_of_one u V V (Or.inl hV), hV, one_smul]
  · rw [superBraidingHom_simple_of_neg_one u V V hV hV, hV, neg_one_smul]

theorem SuperFDRep.braiding_simple_of_one (V W : SuperFDRep k G u) [Simple V] [Simple W]
    (h : uScalar u V.rep = 1 ∨ uScalar u W.rep = 1) :
    (β_ V W).hom = SuperFDRep.homMk (β_ V.rep W.rep).hom :=
  SuperFDRep.hom_ext (superBraidingHom_simple_of_one u V.rep W.rep h)

theorem SuperFDRep.braiding_simple_of_neg_one (V W : SuperFDRep k G u) [Simple V] [Simple W]
    (hV : uScalar u V.rep = -1) (hW : uScalar u W.rep = -1) :
    (β_ V W).hom = SuperFDRep.homMk (-(β_ V.rep W.rep).hom) :=
  SuperFDRep.hom_ext (superBraidingHom_simple_of_neg_one u V.rep W.rep hV hW)

end InvertibleTwo

end SimpleAction

/-! ### Second Frobenius–Schur indicator and form symmetry on simple objects -/

section FrobeniusSchurForms

variable {k : Type u₁} {G : Type v} [Field k] [IsAlgClosed k] [Group G]

private lemma comp_braiding_eq_frobeniusSchurIndicator_smul (V : FDRep k G) [Simple V]
    (g : 𝟙_ (FDRep k G) ⟶ V ⊗ V) :
    g ≫ (β_ V V).hom = TauCeti.frobeniusSchurIndicator k V 2 • g := by
  by_cases hsd : Nonempty (V ≅ Vᘁ)
  · obtain ⟨e⟩ := hsd
    let L : (𝟙_ (FDRep k G) ⟶ TauCeti.tensorPow V 2) ≃ₗ[k] (V ⟶ V) :=
      (TauCeti.homTensorPowTwoLinearEquiv k V).trans (Linear.homCongr k e.symm (Iso.refl V))
    let T : Module.End k (V ⟶ V) := L.conj (TauCeti.frobeniusSchurEnd k V 1)
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (T (𝟙 V))
    have hT : T = c • 1 := by
      ext f; obtain ⟨d, rfl⟩ := endomorphism_simple_eq_smul_id k f
      rw [map_smul, ← hc, LinearMap.smul_apply, one_apply_eq_self, smul_comm]
    have htr : TauCeti.frobeniusSchurIndicator k V 2 = c := by
      rw [TauCeti.frobeniusSchurIndicator_two,
        ← LinearMap.trace_conj' (TauCeti.frobeniusSchurEnd k V 1) L]
      change LinearMap.trace k (V ⟶ V) T = c
      rw [hT, map_smul, LinearMap.trace_one, finrank_endomorphism_simple_eq_one k V,
        Nat.cast_one, smul_eq_mul, mul_one]
    have hE : ∀ h : 𝟙_ (FDRep k G) ⟶ TauCeti.tensorPow V 2,
        TauCeti.frobeniusSchurEnd k V 1 h = c • h := fun h ↦
      L.injective (by simpa [T, LinearEquiv.conj_apply] using LinearMap.congr_fun hT (L h))
    let ρ2 : V ⊗ V ≅ TauCeti.tensorPow V 2 := whiskerLeftIso V (ρ_ V).symm
    have hrot := hE (g ≫ ρ2.hom)
    rw [congrFun (TauCeti.coe_frobeniusSchurEnd k V 1) (g ≫ ρ2.hom),
      TauCeti.frobeniusSchurRotate_eq_comp_tensorPowShiftIso_hom] at hrot
    have hshift : ρ2.hom ≫ (TauCeti.tensorPowShiftIso V 1).hom = (β_ V V).hom ≫ ρ2.hom := by
      rw [TauCeti.tensorPowShiftIso_succ_hom, TauCeti.tensorPowShiftIso_zero]
      simp only [ρ2, whiskerLeftIso_hom, Iso.refl_hom, whiskerLeft_id, Category.comp_id]
      change V ◁ (ρ_ V).inv ≫ (α_ V V (𝟙_ _)).inv ≫ (β_ V V).hom ▷ 𝟙_ _ ≫
        (α_ V V (𝟙_ _)).hom = (β_ V V).hom ≫ V ◁ (ρ_ V).inv
      rw [← rightUnitor_tensor_inv_assoc, ← rightUnitor_inv_naturality_assoc,
        rightUnitor_tensor_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, hshift, ← Category.assoc, ← Linear.smul_comp] at hrot
    rw [htr]; exact (cancel_mono ρ2.hom).mp hrot
  · have : Subsingleton (Vᘁ ⟶ V) := subsingleton_of_forall_eq 0 fun f ↦ by
      by_contra hf; have : IsIso f := isIso_of_hom_simple hf; exact hsd ⟨(asIso f).symm⟩
    have hg0 : g = 0 := by
      let L : (𝟙_ (FDRep k G) ⟶ V ⊗ V) ≃ₗ[k] (Vᘁ ⟶ V) :=
        (Linear.homCongr k (Iso.refl (𝟙_ (FDRep k G))) (whiskerLeftIso V (ρ_ V).symm)).trans
          (TauCeti.homTensorPowTwoLinearEquiv k V)
      have : Subsingleton (𝟙_ (FDRep k G) ⟶ V ⊗ V) := L.subsingleton
      exact Subsingleton.elim g 0
    simp [hg0]

/-- On simple `V : FDRep k G` over an algebraically closed field `k`, precomposing a bilinear form
`b : V ⊗ V ⟶ 𝟙_` with the standard braiding multiplies `b` by `ν₂(V)`. -/
theorem braiding_comp_form_eq_frobeniusSchurIndicator_smul (V : FDRep k G) [Simple V]
    (b : V ⊗ V ⟶ 𝟙_ (FDRep k G)) :
    (β_ V V).hom ≫ b = TauCeti.frobeniusSchurIndicator k V 2 • b := by
  by_cases hb : b = 0
  · simp [hb]
  · let f : V ⟶ Vᘁ := formToRightDual b
    have hf0 : f ≠ 0 := fun hf ↦
      hb (by rw [← formToRightDual_whiskerRight_comp_evaluation b]; simp [f, hf])
    have : IsIso f := isIso_of_hom_simple hf0
    let e : V ≅ Vᘁ := asIso f
    let L : (V ⊗ V ⟶ 𝟙_ (FDRep k G)) ≃ₗ[k] (V ⟶ V) :=
      (formToRightDualLinearEquiv k V).trans (Linear.homCongr k (Iso.refl V) e.symm)
    have hLb : L b = 𝟙 V := by simp [L, e, f, Linear.homCongr_apply]
    obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id k (L ((β_ V V).hom ≫ b))
    have hbs : (β_ V V).hom ≫ b = s • b := L.injective (by rw [map_smul, hLb, hs])
    set t : k := TauCeti.frobeniusSchurIndicator k V 2
    let g : 𝟙_ (FDRep k G) ⟶ V ⊗ V := η_ V Vᘁ ≫ V ◁ inv f
    have hgt : g ≫ (β_ V V).hom = t • g := comp_braiding_eq_frobeniusSchurIndicator_smul V g
    have hsnake1 : (λ_ V).inv ≫ g ▷ V ≫ (α_ V V V).hom ≫ V ◁ b ≫ (ρ_ V).hom = 𝟙 V := by
      rw [← formToRightDual_whiskerRight_comp_evaluation b]
      calc (λ_ V).inv ≫ (η_ V Vᘁ ≫ V ◁ inv f) ▷ V ≫ (α_ V V V).hom ≫
            V ◁ (f ▷ V ≫ ε_ V Vᘁ) ≫ (ρ_ V).hom
          = (λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫
              V ◁ ((inv f ≫ f) ▷ V ≫ ε_ V Vᘁ) ≫ (ρ_ V).hom := by
              simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
              rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight]
        _ = (λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ ε_ V Vᘁ ≫ (ρ_ V).hom := by
              rw [IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
        _ = 𝟙 V := by rw [evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    have hsnake2 : (λ_ V).inv ≫ (g ≫ (β_ V V).hom) ▷ V ≫ (α_ V V V).hom ≫
        V ◁ ((β_ V V).hom ≫ b) ≫ (ρ_ V).hom = 𝟙 V := by
      have hb' : (β_ V V).hom ≫ b = V ◁ f ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ := by
        rw [← formToRightDual_whiskerRight_comp_evaluation b]
        change (β_ V V).hom ≫ f ▷ V ≫ ε_ V Vᘁ = _; rw [← braiding_naturality_right_assoc]
      have hg' : g ≫ (β_ V V).hom = η_ V Vᘁ ≫ (β_ V Vᘁ).hom ≫ inv f ▷ V := by
        simp only [g, Category.assoc, braiding_naturality_right]
      have hpiv : (λ_ (Vᘁ : FDRep k G)).inv ≫ (η_ V Vᘁ ≫ (β_ V Vᘁ).hom) ▷ Vᘁ ≫
          (α_ Vᘁ V Vᘁ).hom ≫ Vᘁ ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ Vᘁ).hom = 𝟙 Vᘁ := by
        rw [← TauCeti.pivotalExactPairing_coevaluation_eq_braiding V,
          ← TauCeti.pivotalExactPairing_evaluation_eq_braiding V]
        have h := @ExactPairing.evaluation_coevaluation (FDRep k G) _ _ Vᘁ V
          (TauCeti.pivotalExactPairing V)
        simp only [← Category.assoc] at h ⊢
        rw [Category.assoc (λ_ Vᘁ).inv, Category.assoc (λ_ Vᘁ).inv, h]; simp
      rw [hg', hb']
      calc (λ_ V).inv ≫ (η_ V Vᘁ ≫ (β_ V Vᘁ).hom ≫ inv f ▷ V) ▷ V ≫ (α_ V V V).hom ≫
            V ◁ (V ◁ f ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ V).hom
          = f ≫ ((λ_ (Vᘁ : FDRep k G)).inv ≫ (η_ V Vᘁ ≫ (β_ V Vᘁ).hom) ▷ Vᘁ ≫
              (α_ Vᘁ V Vᘁ).hom ≫ Vᘁ ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ Vᘁ).hom) ≫ inv f := by
              simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
              rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
              slice_lhs 4 6 => rw [← associator_naturality_right_assoc]
              slice_lhs 3 4 => rw [← whisker_exchange]
              slice_lhs 2 3 => rw [← whisker_exchange]
              slice_lhs 1 2 => rw [← leftUnitor_inv_naturality]
              simp only [Category.assoc]
              congr 5
              rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
        _ = 𝟙 V := by rw [hpiv, Category.id_comp, IsIso.hom_inv_id]
    have hts_id : (t * s) • 𝟙 V = 𝟙 V := by
      calc (t * s) • 𝟙 V
          = (t * s) • ((λ_ V).inv ≫ g ▷ V ≫ (α_ V V V).hom ≫ V ◁ b ≫ (ρ_ V).hom) := by rw [hsnake1]
        _ = (λ_ V).inv ≫ (t • g) ▷ V ≫ (α_ V V V).hom ≫ V ◁ (s • b) ≫ (ρ_ V).hom := by
              simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
                Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
        _ = 𝟙 V := by rw [← hgt, ← hbs, hsnake2]
    have hts : t * s = 1 :=
      smul_left_injective k (CategoryTheory.id_ne_zero V) (by simpa using hts_id)
    have ht_sq : t ^ 2 = 1 := by
      rcases TauCeti.frobeniusSchurIndicator_two_eq_one_or_eq_neg_one_of_nonempty_iso k V ⟨e⟩ with
        ht1 | ht1 <;> simp [t, ht1]
    have hst : s = t := by
      calc s = (t ^ 2) * s := by rw [ht_sq, one_mul]
        _ = t * (t * s) := by ring
        _ = t := by rw [hts, mul_one]
    rw [hbs, hst]

section TwistedForms

variable [Invertible (2 : k)] (u : G) [IsCentralInvolution u]

/-- On simple `V : FDRep k G`, `superBraidingHom u V V ≫ b = (ν₂(V) * uScalar u V) • b`. -/
theorem superBraidingHom_comp_form_eq_smul (V : FDRep k G) [Simple V]
    (b : V ⊗ V ⟶ 𝟙_ (FDRep k G)) :
    superBraidingHom u V V ≫ b =
      (TauCeti.frobeniusSchurIndicator k V 2 * uScalar u V) • b := by
  rw [superBraidingHom_simple_self u V, Linear.smul_comp,
    braiding_comp_form_eq_frobeniusSchurIndicator_smul V b, smul_smul, mul_comm]

/-- In `SuperFDRep k G u`, `(β_ ⟨V⟩ ⟨V⟩).hom ≫ b = (ν₂(V) * uScalar u V) • b`. -/
theorem SuperFDRep.braiding_comp_form_eq_smul (V : FDRep k G) [Simple V]
    (b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u)) :
    (β_ (⟨V⟩ : SuperFDRep k G u) ⟨V⟩).hom ≫ b =
      (TauCeti.frobeniusSchurIndicator k V 2 * uScalar u V) • b :=
  SuperFDRep.hom_ext (superBraidingHom_comp_form_eq_smul u V b.hom)

/-- A nonzero bilinear form `b : ⟨V⟩ ⊗ ⟨V⟩ ⟶ 𝟙_` on simple `V` is symmetric in `SuperFDRep k G u`
iff `ν₂(V) * uScalar u V = 1`. -/
theorem SuperFDRep.isSymmetricForm_iff_of_ne_zero (V : FDRep k G) [Simple V]
    {b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u)} (hb : b ≠ 0) :
    IsSymmetricForm b ↔ TauCeti.frobeniusSchurIndicator k V 2 * uScalar u V = 1 := by
  rw [isSymmetricForm_def, SuperFDRep.braiding_comp_form_eq_smul u V b]
  exact ⟨fun h ↦ smul_left_injective k hb (by simpa using h), fun h ↦ by rw [h, one_smul]⟩

/-- Simple `⟨V⟩` in `SuperFDRep k G u` admits a non-singular symmetric bilinear form iff
`ν₂(V) * uScalar u V = 1`. -/
theorem SuperFDRep.exists_nonsingular_isSymmetricForm_iff (V : FDRep k G) [Simple V] :
    (∃ b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u),
      IsNonsingularForm b ∧ IsSymmetricForm b) ↔
      TauCeti.frobeniusSchurIndicator k V 2 * uScalar u V = 1 := by
  have ne_zero_of_ns : ∀ {b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u)},
      IsNonsingularForm b → b ≠ 0 := fun {b} hns hb ↦ by
    have hiso : IsIso (formToRightDual b) := hns
    rw [hb, formToRightDual_zero] at hiso
    exact CategoryTheory.id_ne_zero (⟨V⟩ : SuperFDRep k G u)
      (by simpa using hiso.out.choose_spec.1.symm)
  refine ⟨fun ⟨b, hns, hsym⟩ ↦ (SuperFDRep.isSymmetricForm_iff_of_ne_zero u V
      (ne_zero_of_ns hns)).mp hsym, fun hprod ↦ ?_⟩
  obtain ⟨e⟩ := (TauCeti.frobeniusSchurIndicator_two_ne_zero_iff k V).mp fun h0 ↦ by
    simp [h0] at hprod
  let b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u) :=
    SuperFDRep.homMk (e.hom ▷ V ≫ ε_ V Vᘁ)
  have hns : IsNonsingularForm b := by
    rw [SuperFDRep.isNonsingularForm_iff, isNonsingularForm_def]
    change IsIso (formToRightDual (e.hom ▷ V ≫ ε_ V Vᘁ))
    rw [formToRightDual_whiskerRight_evaluation]; infer_instance
  exact ⟨b, hns, (SuperFDRep.isSymmetricForm_iff_of_ne_zero u V (ne_zero_of_ns hns)).mpr hprod⟩

end TwistedForms

end FrobeniusSchurForms

section FiniteGroupFrobeniusSchur

variable {k : Type} {G : Type v} [Field k] [IsAlgClosed k] [Invertible (2 : k)]
variable [Group G] [Fintype G] [NeZero (Nat.card G : k)] (u : G) [IsCentralInvolution u]

/-- Character-average form: `superBraidingHom u V V ≫ b = (ν₂(V) * uScalar u V) • b`. -/
theorem superBraidingHom_comp_form_eq_fdRep_frobeniusSchurIndicator_smul
    (V : FDRep k G) [Simple V] (b : V ⊗ V ⟶ 𝟙_ (FDRep k G)) :
    superBraidingHom u V V ≫ b = (FDRep.frobeniusSchurIndicator V * uScalar u V) • b := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  rw [← FDRep.frobeniusSchurIndicator_fdRep_two]; exact superBraidingHom_comp_form_eq_smul u V b

/-- Character-average symmetry criterion for a nonzero bilinear form on simple `⟨V⟩`. -/
theorem SuperFDRep.isSymmetricForm_iff_fdRep_frobeniusSchurIndicator (V : FDRep k G) [Simple V]
    {b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u)} (hb : b ≠ 0) :
    IsSymmetricForm b ↔ FDRep.frobeniusSchurIndicator V * uScalar u V = 1 := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  rw [← FDRep.frobeniusSchurIndicator_fdRep_two]
  exact SuperFDRep.isSymmetricForm_iff_of_ne_zero u V hb

/-- Character-average existence criterion for a non-singular symmetric bilinear form on `⟨V⟩`. -/
theorem SuperFDRep.exists_nonsingular_isSymmetricForm_iff_fdRep_frobeniusSchurIndicator
    (V : FDRep k G) [Simple V] :
    (∃ b : (⟨V⟩ : SuperFDRep k G u) ⊗ ⟨V⟩ ⟶ 𝟙_ (SuperFDRep k G u),
      IsNonsingularForm b ∧ IsSymmetricForm b) ↔
      FDRep.frobeniusSchurIndicator V * uScalar u V = 1 := by
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (NeZero.ne _)
  rw [← FDRep.frobeniusSchurIndicator_fdRep_two]
  exact SuperFDRep.exists_nonsingular_isSymmetricForm_iff u V

end FiniteGroupFrobeniusSchur

/-! ### Concrete nontrivial separation witnesses on `Multiplicative (ZMod 2)` -/

section SeparationWitness

private lemma zmodTwo_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmodTwo_val_one : (1 : ZMod 2).val = 1 := rfl

/-- The unbundled 1-dimensional sign representation of `Multiplicative (ZMod 2)` on `k`. -/
def zmodTwoSignRepresentation (k : Type u₁) [Field k] :
    Representation k (Multiplicative (ZMod 2)) k where
  toFun g := ((-1 : k) ^ (Multiplicative.toAdd g).val) • LinearMap.id
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    change ((-1 : k) ^ (Multiplicative.toAdd g + Multiplicative.toAdd h).val) • x =
      ((-1 : k) ^ (Multiplicative.toAdd g).val) • (((-1 : k) ^ (Multiplicative.toAdd h).val) • x)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd g) with ha | ha <;>
      rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd h) with hb | hb <;>
      simp [ha, hb, h11, zmodTwo_val_one]

/-- The 1-dimensional sign representation of `Multiplicative (ZMod 2)` in `FDRep`. -/
noncomputable def zmodTwoSignRep (k : Type u₁) [Field k] : FDRep k (Multiplicative (ZMod 2)) :=
  FDRep.of (zmodTwoSignRepresentation k)

/-- The canonical linear equivalence between the carrier of `zmodTwoSignRep k` and `k`. -/
def zmodTwoSignRepEquiv (k : Type u₁) [Field k] : zmodTwoSignRep k ≃ₗ[k] k := LinearEquiv.refl k k

@[simp] theorem zmodTwoSignRep_rho_ofAdd_one (k : Type u₁) [Field k] :
    (zmodTwoSignRep k).ρ (Multiplicative.ofAdd (1 : ZMod 2)) = -LinearMap.id := by
  apply LinearMap.ext; intro x
  change ((-1 : k) ^ (1 : ZMod 2).val) • x = -x; simp [zmodTwo_val_one]

instance instSimpleZmodTwoSignRep (k : Type u₁) [Field k] : Simple (zmodTwoSignRep k) := by
  refine Simple.mk fun {Y} f _ ↦ ⟨fun _ h0 ↦ ?_, fun hf ↦ ?_⟩
  · have hid : (𝟙 (zmodTwoSignRep k) : zmodTwoSignRep k ⟶ zmodTwoSignRep k) = 0 := by
      rw [← IsIso.inv_hom_id (f := f)]; exact (congrArg (inv f ≫ ·) h0).trans comp_zero
    have h1 := congrArg (fun φ : zmodTwoSignRep k ⟶ zmodTwoSignRep k ↦
      zmodTwoSignRepEquiv k (φ.hom.hom.hom ((zmodTwoSignRepEquiv k).symm 1))) hid
    simp at h1
  · have hne : f.hom.hom.hom ≠ 0 := fun h0 ↦ hf (by ext1; apply FGModuleCat.hom_ext; exact h0)
    have hsurj : Function.Surjective f.hom.hom.hom := fun y ↦ by
      obtain ⟨x, hx⟩ : ∃ x, f.hom.hom.hom x ≠ 0 := by
        by_contra h; push Not at h; exact hne (LinearMap.ext h)
      let a : k := zmodTwoSignRepEquiv k (f.hom.hom.hom x)
      let b : k := zmodTwoSignRepEquiv k y
      have ha : a ≠ 0 := fun h0 ↦ hx ((zmodTwoSignRepEquiv k).injective (by simpa [a] using h0))
      refine ⟨(b * a⁻¹) • x, (zmodTwoSignRepEquiv k).injective ?_⟩
      rw [map_smul, map_smul, smul_eq_mul]; change b * a⁻¹ * a = b
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    have hinj : Function.Injective f.hom.hom.hom := by
      have : Mono f.hom := (Action.forget (FGModuleCat k) _).map_mono f
      have : Mono f.hom.hom := (forget₂ (FGModuleCat k) (ModuleCat k)).map_mono f.hom
      exact (ModuleCat.mono_iff_injective f.hom.hom).mp inferInstance
    let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨hinj, hsurj⟩
    refine ⟨⟨⟨FGModuleCat.ofHom e.symm.toLinearMap, fun g ↦ ?_⟩, ?_, ?_⟩⟩
    · apply FGModuleCat.hom_ext; apply LinearMap.ext; intro y
      change e.symm ((zmodTwoSignRep k).ρ g y) = Y.ρ g (e.symm y)
      apply e.injective; rw [e.apply_symm_apply]
      have hc := LinearMap.congr_fun (FDRep.hom_hom_hom_comm f g) (e.symm y)
      change e (Y.ρ g (e.symm y)) = (zmodTwoSignRep k).ρ g (e (e.symm y)) at hc
      rw [hc, e.apply_symm_apply]
    · ext1; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact e.symm_apply_apply x
    · ext1; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro y; exact e.apply_symm_apply y

/-- The multiplication bilinear form `zmodTwoSignRep k ⊗ zmodTwoSignRep k ⟶ 𝟙_`. -/
noncomputable def zmodTwoSignForm (k : Type u₁) [Field k] :
    zmodTwoSignRep k ⊗ zmodTwoSignRep k ⟶ 𝟙_ (FDRep k (Multiplicative (ZMod 2))) where
  hom := FGModuleCat.ofHom
    ((TensorProduct.lift (LinearMap.mul k k)).comp
      (TensorProduct.map (zmodTwoSignRepEquiv k).toLinearMap (zmodTwoSignRepEquiv k).toLinearMap))
  comm g := by
    apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y
    change ((-1 : k) ^ (Multiplicative.toAdd g).val • (zmodTwoSignRepEquiv k x)) *
      ((-1 : k) ^ (Multiplicative.toAdd g).val • (zmodTwoSignRepEquiv k y)) =
      (zmodTwoSignRepEquiv k x) * (zmodTwoSignRepEquiv k y)
    rcases zmodTwo_eq_zero_or_one (Multiplicative.toAdd g) with ha | ha <;>
      simp [ha, zmodTwo_val_one]

theorem zmodTwoSignForm_apply (k : Type u₁) [Field k] (x y : zmodTwoSignRep k) :
    (zmodTwoSignForm k).hom.hom.hom (x ⊗ₜ[k] y) =
      zmodTwoSignRepEquiv k x * zmodTwoSignRepEquiv k y := rfl

theorem zmodTwoSignForm_ne_zero (k : Type u₁) [Field k] : zmodTwoSignForm k ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun φ : zmodTwoSignRep k ⊗ zmodTwoSignRep k ⟶
      𝟙_ (FDRep k (Multiplicative (ZMod 2))) ↦
      φ.hom.hom.hom ((zmodTwoSignRepEquiv k).symm 1 ⊗ₜ[k] (zmodTwoSignRepEquiv k).symm 1)) h
  rw [zmodTwoSignForm_apply] at h1; simp at h1

theorem isSymmetricForm_zmodTwoSignForm (k : Type u₁) [Field k] :
    IsSymmetricForm (zmodTwoSignForm k) := by
  rw [isSymmetricForm_def]; ext1; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y
  change zmodTwoSignRepEquiv k y * zmodTwoSignRepEquiv k x =
    zmodTwoSignRepEquiv k x * zmodTwoSignRepEquiv k y
  exact mul_comm _ _

theorem braiding_zmodTwoSignRep_eq_id (k : Type u₁) [Field k] :
    (β_ (zmodTwoSignRep k) (zmodTwoSignRep k)).hom = 𝟙 _ := by
  ext1; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y
  change y ⊗ₜ[k] x = x ⊗ₜ[k] y
  let e := zmodTwoSignRepEquiv k
  have hx : x = e x • e.symm 1 := e.injective (by simp)
  have hy : y = e y • e.symm 1 := e.injective (by simp)
  calc y ⊗ₜ[k] x = (e y • e.symm 1) ⊗ₜ[k] (e x • e.symm 1) := congrArg₂ (· ⊗ₜ[k] ·) hy hx
    _ = (e y * e x) • (e.symm 1 ⊗ₜ[k] e.symm 1) := by
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    _ = (e x * e y) • (e.symm 1 ⊗ₜ[k] e.symm 1) := by rw [mul_comm]
    _ = (e x • e.symm 1) ⊗ₜ[k] (e y • e.symm 1) := by
          rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    _ = x ⊗ₜ[k] y := congrArg₂ (· ⊗ₜ[k] ·) hx.symm hy.symm

theorem superBraidingHom_zmodTwoSignRep (k : Type u₁) [Field k] [Invertible (2 : k)] :
    superBraidingHom (Multiplicative.ofAdd (1 : ZMod 2)) (zmodTwoSignRep k) (zmodTwoSignRep k) =
      -(β_ (zmodTwoSignRep k) (zmodTwoSignRep k)).hom := by
  have hodd : oddProjHom (Multiplicative.ofAdd (1 : ZMod 2)) (zmodTwoSignRep k) =
      𝟙 (zmodTwoSignRep k) := by
    ext1; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    simp [oddProjHom_hom_hom, ← two_smul k x, smul_smul]
  rw [superBraidingHom_def, superTwistHom_def, hodd, id_tensorHom_id, Preadditive.sub_comp,
    Linear.smul_comp, Category.id_comp, two_smul]
  abel

/-- Separation witness: `zmodTwoSignForm k` is symmetric in `FDRep`, but not in `SuperFDRep`. -/
theorem not_isSymmetricForm_superFDRep_zmodTwoSignForm (k : Type u₁) [Field k]
    [Invertible (2 : k)] :
    ¬ IsSymmetricForm (SuperFDRep.homMk (u := Multiplicative.ofAdd (1 : ZMod 2))
        (V := ⟨zmodTwoSignRep k⟩ ⊗ ⟨zmodTwoSignRep k⟩)
        (W := 𝟙_ (SuperFDRep k (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))))
        (zmodTwoSignForm k)) := by
  intro hsym; rw [SuperFDRep.isSymmetricForm_iff] at hsym
  change superBraidingHom (Multiplicative.ofAdd (1 : ZMod 2))
      (zmodTwoSignRep k) (zmodTwoSignRep k) ≫ zmodTwoSignForm k = zmodTwoSignForm k at hsym
  rw [superBraidingHom_zmodTwoSignRep, Preadditive.neg_comp,
    (isSymmetricForm_def _).mp (isSymmetricForm_zmodTwoSignForm k)] at hsym
  have h1 := congrArg (fun φ : zmodTwoSignRep k ⊗ zmodTwoSignRep k ⟶
      𝟙_ (FDRep k (Multiplicative (ZMod 2))) ↦
      φ.hom.hom.hom ((zmodTwoSignRepEquiv k).symm 1 ⊗ₜ[k] (zmodTwoSignRepEquiv k).symm 1)) hsym
  change -(zmodTwoSignForm k).hom.hom.hom
      ((zmodTwoSignRepEquiv k).symm 1 ⊗ₜ[k] (zmodTwoSignRepEquiv k).symm 1) =
    (zmodTwoSignForm k).hom.hom.hom
      ((zmodTwoSignRepEquiv k).symm 1 ⊗ₜ[k] (zmodTwoSignRepEquiv k).symm 1) at h1
  rw [zmodTwoSignForm_apply] at h1
  have hneg : (-1 : k) = 1 := by simpa using h1
  exact Invertible.ne_zero (2 : k) <| by
    rw [← one_add_one_eq_two, ← neg_add_cancel (1 : k)]; exact congrArg (· + 1) hneg.symm

/-- Separation witness (braiding): the braiding of `SuperFDRep` differs from that of `FDRep`. -/
theorem superBraiding_ne_braiding_zmodTwoSignRep (k : Type u₁) [Field k] [Invertible (2 : k)] :
    (β_ (⟨zmodTwoSignRep k⟩ : SuperFDRep k (Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2))) ⟨zmodTwoSignRep k⟩).hom.hom ≠
      (β_ (zmodTwoSignRep k) (zmodTwoSignRep k)).hom := fun h ↦ by
  apply not_isSymmetricForm_superFDRep_zmodTwoSignForm k
  rw [SuperFDRep.isSymmetricForm_iff]
  change (β_ (⟨zmodTwoSignRep k⟩ : SuperFDRep k (Multiplicative (ZMod 2))
      (Multiplicative.ofAdd (1 : ZMod 2))) ⟨zmodTwoSignRep k⟩).hom.hom ≫
      zmodTwoSignForm k = zmodTwoSignForm k
  rw [h]; exact (isSymmetricForm_def _).mp (isSymmetricForm_zmodTwoSignForm k)

/-- Separation witness (functor): `SuperFDRep.forget` carries no braided functor structure (for
any monoidal structure) on `G = Multiplicative (ZMod 2)`, `u = ofAdd 1`. -/
theorem SuperFDRep.isEmpty_braided_forget_zmodTwo (k : Type u₁) [Field k] [Invertible (2 : k)] :
    IsEmpty (SuperFDRep.forget k (Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2))).Braided := by
  refine ⟨fun hbr ↦ ?_⟩
  let _ := hbr.toMonoidal
  let F := SuperFDRep.forget k (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  let V : SuperFDRep k (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)) :=
    ⟨zmodTwoSignRep k⟩
  let μVV : zmodTwoSignRep k ⊗ zmodTwoSignRep k ⟶ zmodTwoSignRep k ⊗ zmodTwoSignRep k :=
    Functor.LaxMonoidal.μ F V V
  let δVV : zmodTwoSignRep k ⊗ zmodTwoSignRep k ⟶ zmodTwoSignRep k ⊗ zmodTwoSignRep k :=
    Functor.OplaxMonoidal.δ F V V
  have hδμ : δVV ≫ μVV = 𝟙 _ := Functor.Monoidal.δ_μ F V V
  have h : μVV ≫ superBraidingHom (Multiplicative.ofAdd (1 : ZMod 2))
      (zmodTwoSignRep k) (zmodTwoSignRep k) =
    (β_ (zmodTwoSignRep k) (zmodTwoSignRep k)).hom ≫ μVV := hbr.braided V V
  rw [superBraidingHom_zmodTwoSignRep, braiding_zmodTwoSignRep_eq_id, Category.id_comp] at h
  have hneg : -(𝟙 (zmodTwoSignRep k ⊗ zmodTwoSignRep k)) = 𝟙 _ := by
    have h' := congrArg (δVV ≫ ·) h
    rw [← Category.assoc, hδμ, Category.id_comp] at h'; exact h'
  apply superBraiding_ne_braiding_zmodTwoSignRep k
  change superBraidingHom (Multiplicative.ofAdd (1 : ZMod 2))
      (zmodTwoSignRep k) (zmodTwoSignRep k) = _
  rw [superBraidingHom_zmodTwoSignRep, braiding_zmodTwoSignRep_eq_id, hneg]

/-- Ground-field separation witness over `ℚ`. -/
theorem superBraiding_ne_braiding_rat_zmodTwo :
    (β_ (⟨zmodTwoSignRep ℚ⟩ : SuperFDRep ℚ (Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2))) ⟨zmodTwoSignRep ℚ⟩).hom.hom ≠
      (β_ (zmodTwoSignRep ℚ) (zmodTwoSignRep ℚ)).hom :=
  superBraiding_ne_braiding_zmodTwoSignRep ℚ

/-- Ground-field separation witness over `ℂ`. -/
theorem superBraiding_ne_braiding_complex_zmodTwo :
    (β_ (⟨zmodTwoSignRep ℂ⟩ : SuperFDRep ℂ (Multiplicative (ZMod 2))
        (Multiplicative.ofAdd (1 : ZMod 2))) ⟨zmodTwoSignRep ℂ⟩).hom.hom ≠
      (β_ (zmodTwoSignRep ℂ) (zmodTwoSignRep ℂ)).hom :=
  superBraiding_ne_braiding_zmodTwoSignRep ℂ

/-- Form-symmetry separation over `ℂ`. -/
theorem isSymmetricForm_separation_complex_zmodTwo :
    IsSymmetricForm (zmodTwoSignForm ℂ) ∧
      ¬ IsSymmetricForm (SuperFDRep.homMk (u := Multiplicative.ofAdd (1 : ZMod 2))
        (V := ⟨zmodTwoSignRep ℂ⟩ ⊗ ⟨zmodTwoSignRep ℂ⟩)
        (W := 𝟙_ (SuperFDRep ℂ (Multiplicative (ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))))
        (zmodTwoSignForm ℂ)) :=
  ⟨isSymmetricForm_zmodTwoSignForm ℂ, not_isSymmetricForm_superFDRep_zmodTwoSignForm ℂ⟩

end SeparationWitness

end FDRep
