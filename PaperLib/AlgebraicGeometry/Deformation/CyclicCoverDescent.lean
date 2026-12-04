/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Deformation.SchlessingerFunctor
public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate

import PaperLib.AlgebraicGeometry.Deformation.FormalTower

/-!
# Cyclic Cover Descent, Obstruction Traces, and Twisted Rigidity

This module develops three reusable categorical and algebraic deformation-theoretic tools:

1. **Simple-object cyclic cover descent** (`HasScalarEnd`, `iteratedTwistIso`,
   `HasCyclicCoverLift`, `hasCyclicCoverLift_iff_nonempty_iso`): in an `A`-linear category `C`,
   given an `A`-linear autoequivalence `L : C ≌ C` with trivialization
   `σ : PaperLib.CategoryTheory.Functor.iter L.functor n ≅ 𝟭 C`,
   an object `E` with scalar endomorphisms (`HasScalarEnd A E`) admits a coherent cyclic-cover lift
   whenever `E ≅ L.functor.obj E` and `Aˣ` admits `n`-th roots. We specialize to Henselian local
   rings with algebraically closed residue field and to `ArtinLocalAlg W k`, and establish a
   sharpness counterexample over `ℚ` at `n = 2`.
2. **Obstruction trace cancellation and finite-degree pullback descent**
   (`eq_zero_of_injective_pullback_and_trace_split`): over a commutative ring `R` in which the
   degree `m` is a unit, proves simultaneous vanishing of an element `x` and a family `w` from
   injective `pullback`, injective componentwise `trace`, zero trace sum, and constant traces,
   accompanied by three sharp `[Nontrivial]` counterexamples dropping each hypothesis in turn.
3. **Twisted deformation functor rigidity and DVR Brauer pullback specialization**
   (`twistedDefFunctor`, `twistedDefForget`, `twistedDefForgetIso`,
   `isIso_twistedDefForget_of_bijective_res`, `brauer_pullback_special_eq_of_dvr_iso`): proves that
   twisting a pointed deformation functor `DefX : ArtinLocalAlg W k ⥤ Type w` by a fiberwise
   coefficient system whose augmentation restrictions are bijective leaves the deformation functor
   naturally isomorphic via the forgetful morphism, exhibits positive and negative `[Nontrivial]`
   witnesses on `maximalIdealFunctor`, and derives DVR Brauer pullback specialization along
   injective generic-fiber restriction.

## Main declarations (in `PaperLib.AlgebraicGeometry.Deformation`)

- `HasScalarEnd`, `HasScalarEnd.endRingEquiv`, `HasScalarEnd.autEquivUnits`,
  `hasScalarEnd_moduleCat_self`, `not_hasScalarEnd_moduleCat_prod`.
- `unitSmulIso`, `scaleIdNatIso`, `iteratedTwistIso`, `iteratedTwistIso_unitSmulIso_hom`,
  `HasCyclicCoverLift`, `hasCyclicCoverLift_iff_nonempty_iso`,
  `hasCyclicCoverLift_iff_of_henselianLocalRing`, `hasCyclicCoverLift_iff_of_artinLocalAlg`,
  `not_hasCyclicCoverLift_rat_scale_two`.
- `eq_zero_of_isUnit_card_sum_eq_zero`, `eq_zero_of_injective_pullback_and_trace_split`,
  `exists_counterexample_obstruction_trace_not_isUnit`,
  `exists_counterexample_obstruction_trace_not_injective_pullback`,
  `exists_counterexample_obstruction_trace_not_injective_trace`.
- `twistedDefFunctor`, `twistedDefForget`, `isIso_twistedDefForget_of_bijective_res`,
  `twistedDefForgetIso`, `isIso_twistedDefForget_maximalIdealFunctor_const`,
  `not_isIso_twistedDefForget_maximalIdealFunctor_ring`,
  `brauer_pullback_special_eq_of_dvr_iso`,
  `exists_counterexample_brauer_pullback_not_injective`.
-/

public section

open CategoryTheory
open TauCeti.Deformation

universe u v w

namespace PaperLib.AlgebraicGeometry.Deformation

/-! ### Section 1: Simple-object cyclic cover descent criterion -/

section CyclicCoverDescent

open PaperLib.CategoryTheory.Functor (iter idIterIso)

/-- An object `E` in an `A`-linear category `C` has *scalar endomorphisms* over `A` if the
canonical scalar map `a ↦ a • 𝟙 E` from `A` to `E ⟶ E` is bijective. -/
@[expose]
def HasScalarEnd (A : Type*) [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] (E : C) : Prop :=
  Function.Bijective (fun a : A ↦ a • 𝟙 E)

/-- Explicit definition of `HasScalarEnd`. -/
theorem hasScalarEnd_def (A : Type*) [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] (E : C) :
    HasScalarEnd A E = Function.Bijective (fun a : A ↦ a • 𝟙 E) :=
  rfl

/-- Characterization of `HasScalarEnd A E` as bijectivity of `a ↦ a • 𝟙 E`. -/
theorem hasScalarEnd_iff (A : Type*) [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] (E : C) :
    HasScalarEnd A E ↔ Function.Bijective (fun a : A ↦ a • 𝟙 E) :=
  Iff.rfl

namespace HasScalarEnd

variable {A : Type*} [CommRing A] {C : Type*} [Category* C] [Preadditive C]
  [CategoryTheory.Linear A C] {E : C}

/-- Ring isomorphism `A ≃+* End E` induced by `HasScalarEnd A E`, sending `a` to
`End.of (a • 𝟙 E)`. -/
@[expose]
noncomputable def endRingEquiv (hE : HasScalarEnd A E) : A ≃+* End E :=
  RingEquiv.ofBijective
    ({ toFun := fun a ↦ End.of (a • 𝟙 E)
       map_one' := by
         apply End.ext
         exact one_smul A (𝟙 E)
       map_mul' := fun a b ↦ by
         apply End.ext
         change (a * b) • 𝟙 E = (b • 𝟙 E) ≫ (a • 𝟙 E)
         rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]
       map_zero' := by
         apply End.ext
         exact zero_smul A (𝟙 E)
       map_add' := fun a b ↦ by
         apply End.ext
         exact add_smul a b (𝟙 E) } : A →+* End E)
    (End.homEquiv.symm.bijective.comp hE)

/-- Underlying morphism of `hE.endRingEquiv a`. -/
@[simp, grind =]
theorem endRingEquiv_apply_asHom (hE : HasScalarEnd A E) (a : A) :
    (hE.endRingEquiv a).asHom = a • 𝟙 E :=
  rfl

/-- Applying `hE.endRingEquiv.symm` to an endomorphism recovers the unique scalar multiplying
`𝟙 E`. -/
@[simp, grind =]
theorem endRingEquiv_symm_smul_id (hE : HasScalarEnd A E) (f : End E) :
    hE.endRingEquiv.symm f • 𝟙 E = f.asHom :=
  congrArg End.asHom (hE.endRingEquiv.apply_symm_apply f)

/-- Multiplicative equivalence `Aut E ≃* Aˣ` identifying automorphisms of an object with scalar
endomorphisms with units of the ground ring `A`. -/
@[expose]
noncomputable def autEquivUnits (hE : HasScalarEnd A E) : Aut E ≃* Aˣ :=
  (Aut.unitsEndEquivAut (X := E)).symm.trans (Units.mapEquiv hE.endRingEquiv.symm.toMulEquiv)

/-- Definitional formula for `HasScalarEnd.autEquivUnits`. -/
theorem autEquivUnits_def (hE : HasScalarEnd A E) :
    hE.autEquivUnits =
      (Aut.unitsEndEquivAut (X := E)).symm.trans
        (Units.mapEquiv hE.endRingEquiv.symm.toMulEquiv) :=
  rfl

/-- The forward morphism of `hE.autEquivUnits.symm u` is `(u : A) • 𝟙 E`. -/
@[simp, grind =]
theorem autEquivUnits_symm_asIso_hom (hE : HasScalarEnd A E) (u : Aˣ) :
    (hE.autEquivUnits.symm u).asIso.hom = (u : A) • 𝟙 E :=
  rfl

/-- The inverse morphism of `hE.autEquivUnits.symm u` is `(↑u⁻¹ : A) • 𝟙 E`. -/
@[simp, grind =]
theorem autEquivUnits_symm_asIso_inv (hE : HasScalarEnd A E) (u : Aˣ) :
    (hE.autEquivUnits.symm u).asIso.inv = ((u⁻¹ : Aˣ) : A) • 𝟙 E :=
  rfl

/-- Every automorphism `f : Aut E` has underlying forward morphism
`(hE.autEquivUnits f : A) • 𝟙 E`. -/
@[simp, grind =]
theorem autEquivUnits_smul_id (hE : HasScalarEnd A E) (f : Aut E) :
    ((hE.autEquivUnits f : Aˣ) : A) • 𝟙 E = f.asIso.hom :=
  congrArg (fun g : Aut E ↦ g.asIso.hom) (hE.autEquivUnits.symm_apply_apply f)

end HasScalarEnd

/-- Positive witness for `HasScalarEnd`: the rank-one free module `ModuleCat.of A A` over any
commutative ring `A` has scalar endomorphisms. -/
theorem hasScalarEnd_moduleCat_self (A : Type u) [CommRing A] :
    HasScalarEnd A (ModuleCat.of A A) := by
  refine ⟨fun a b h ↦ ?_, fun f ↦ ⟨f.hom 1, ?_⟩⟩
  · have h1 := congrArg (fun g : ModuleCat.of A A ⟶ ModuleCat.of A A ↦ g.hom 1) h
    simpa [smul_eq_mul] using h1
  · ext
    simp [smul_eq_mul]

/-- Negative `[Nontrivial]` witness for `HasScalarEnd`: over any nontrivial commutative ring `A`,
the rank-two free module `A × A` in `ModuleCat A` does not have scalar endomorphisms. -/
theorem not_hasScalarEnd_moduleCat_prod (A : Type u) [CommRing A] [Nontrivial A] :
    ¬ HasScalarEnd A (ModuleCat.of A (A × A)) := by
  intro hE
  let p : ModuleCat.of A (A × A) ⟶ ModuleCat.of A (A × A) :=
    ModuleCat.ofHom ((LinearMap.inl A A A).comp (LinearMap.fst A A A))
  obtain ⟨a, ha⟩ := hE.2 p
  have h10 := congrArg (fun g : ModuleCat.of A (A × A) ⟶ ModuleCat.of A (A × A) ↦ (g.hom (1, 0)).1)
    ha
  have h01 := congrArg (fun g : ModuleCat.of A (A × A) ⟶ ModuleCat.of A (A × A) ↦ (g.hom (0, 1)).2)
    ha
  simp only [p, ModuleCat.hom_smul, ModuleCat.hom_id, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at h10 h01
  exact one_ne_zero (h10.symm.trans h01)

/-- Rescaling an isomorphism `e : X ≅ Y` in an `A`-linear category by a unit `r : Aˣ`. -/
@[expose]
def unitSmulIso {A : Type*} [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] {X Y : C} (r : Aˣ) (e : X ≅ Y) : X ≅ Y where
  hom := (r : A) • e.hom
  inv := ((r⁻¹ : Aˣ) : A) • e.inv
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Iso.inv_hom_id, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

/-- Forward morphism of `unitSmulIso r e`. -/
@[simp, grind =]
theorem unitSmulIso_hom {A : Type*} [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] {X Y : C} (r : Aˣ) (e : X ≅ Y) :
    (unitSmulIso r e).hom = (r : A) • e.hom :=
  rfl

/-- Inverse morphism of `unitSmulIso r e`. -/
@[simp, grind =]
theorem unitSmulIso_inv {A : Type*} [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] {X Y : C} (r : Aˣ) (e : X ≅ Y) :
    (unitSmulIso r e).inv = ((r⁻¹ : Aˣ) : A) • e.inv :=
  rfl

/-- The natural automorphism of `𝟭 C` multiplying every object's identity by a unit `u : Aˣ`. -/
@[expose]
def scaleIdNatIso (A : Type*) [CommRing A] (C : Type*) [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] (u : Aˣ) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X ↦ unitSmulIso u (Iso.refl X)) fun f ↦ by
    simp only [Functor.id_obj, Functor.id_map, unitSmulIso_hom, Iso.refl_hom, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- Forward component of `scaleIdNatIso A C u` at `X`. -/
@[simp, grind =]
theorem scaleIdNatIso_hom_app (A : Type*) [CommRing A] (C : Type*) [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] (u : Aˣ) (X : C) :
    (scaleIdNatIso A C u).hom.app X = (u : A) • 𝟙 X :=
  rfl

/-- Inverse component of `scaleIdNatIso A C u` at `X`. -/
@[simp, grind =]
theorem scaleIdNatIso_inv_app (A : Type*) [CommRing A] (C : Type*) [Category* C] [Preadditive C]
    [CategoryTheory.Linear A C] (u : Aˣ) (X : C) :
    (scaleIdNatIso A C u).inv.app X = ((u⁻¹ : Aˣ) : A) • 𝟙 X :=
  rfl

/-- Given an autoequivalence `L : C ≌ C` and a twist isomorphism `θ : E ≅ L.functor.obj E`,
recursively constructs the `m`-fold iterated twist isomorphism `E ≅ (iter L.functor m).obj E`
matching `PaperLib.CategoryTheory.Functor.iter_zero` and
`PaperLib.CategoryTheory.Functor.iter_succ`. -/
@[expose]
def iteratedTwistIso {C : Type*} [Category* C] (L : C ≌ C) {E : C} (θ : E ≅ L.functor.obj E) :
    ∀ m : ℕ, E ≅ (iter L.functor m).obj E
  | 0 => Iso.refl E
  | m + 1 => θ ≪≫ L.functor.mapIso (iteratedTwistIso L θ m)

/-- Base case `m = 0` of `iteratedTwistIso`. -/
theorem iteratedTwistIso_zero {C : Type*} [Category* C] (L : C ≌ C) {E : C}
    (θ : E ≅ L.functor.obj E) : iteratedTwistIso L θ 0 = Iso.refl E :=
  rfl

/-- Recursive step `m + 1` of `iteratedTwistIso`. -/
theorem iteratedTwistIso_succ {C : Type*} [Category* C] (L : C ≌ C) {E : C}
    (θ : E ≅ L.functor.obj E) (m : ℕ) :
    iteratedTwistIso L θ (m + 1) = θ ≪≫ L.functor.mapIso (iteratedTwistIso L θ m) :=
  rfl

/-- Forward morphism of `iteratedTwistIso L θ 0`. -/
@[simp, grind =]
theorem iteratedTwistIso_zero_hom {C : Type*} [Category* C] (L : C ≌ C) {E : C}
    (θ : E ≅ L.functor.obj E) : (iteratedTwistIso L θ 0).hom = 𝟙 E :=
  rfl

/-- Forward morphism recursion for `iteratedTwistIso L θ (m + 1)`. -/
@[simp, grind =]
theorem iteratedTwistIso_succ_hom {C : Type*} [Category* C] (L : C ≌ C) {E : C}
    (θ : E ≅ L.functor.obj E) (m : ℕ) :
    (iteratedTwistIso L θ (m + 1)).hom = θ.hom ≫ L.functor.map (iteratedTwistIso L θ m).hom :=
  rfl

/-- Inverse morphism of `iteratedTwistIso L θ 0`. -/
@[simp, grind =]
theorem iteratedTwistIso_zero_inv {C : Type*} [Category* C] (L : C ≌ C) {E : C}
    (θ : E ≅ L.functor.obj E) : (iteratedTwistIso L θ 0).inv = 𝟙 E :=
  rfl

/-- Inverse morphism recursion for `iteratedTwistIso L θ (m + 1)`. -/
@[simp, grind =]
theorem iteratedTwistIso_succ_inv {C : Type*} [Category* C] (L : C ≌ C) {E : C}
    (θ : E ≅ L.functor.obj E) (m : ℕ) :
    (iteratedTwistIso L θ (m + 1)).inv = L.functor.map (iteratedTwistIso L θ m).inv ≫ θ.inv :=
  rfl

/-- Unit scaling law for `iteratedTwistIso`: scaling `θ` by `r : Aˣ` scales the `m`-fold iterated
twist morphism by `r ^ m`. -/
theorem iteratedTwistIso_unitSmulIso_hom {A : Type*} [CommRing A] {C : Type*} [Category* C]
    [Preadditive C] [CategoryTheory.Linear A C] (L : C ≌ C) [L.functor.Linear A] {E : C}
    (r : Aˣ) (θ : E ≅ L.functor.obj E) (m : ℕ) :
    (iteratedTwistIso L (unitSmulIso r θ) m).hom =
      ((r ^ m : Aˣ) : A) • (iteratedTwistIso L θ m).hom := by
  induction m with
  | zero =>
    change 𝟙 E = ((r ^ 0 : Aˣ) : A) • 𝟙 E
    rw [pow_zero, Units.val_one, one_smul]
  | succ m ih =>
    change ((r : A) • θ.hom) ≫ L.functor.map (iteratedTwistIso L (unitSmulIso r θ) m).hom =
      ((r ^ (m + 1) : Aˣ) : A) • (θ.hom ≫ L.functor.map (iteratedTwistIso L θ m).hom)
    rw [ih, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul,
      pow_succ']

/-- An object `E` admits a *cyclic cover lift* with respect to an autoequivalence `L : C ≌ C` and
a trivialization `σ : iter L.functor n ≅ 𝟭 C` if there exists `θ : E ≅ L.functor.obj E` whose
`n`-fold iterate trivializes via `σ` to `𝟙 E`. -/
@[expose]
def HasCyclicCoverLift {C : Type*} [Category* C] (L : C ≌ C) {n : ℕ}
    (σ : iter L.functor n ≅ 𝟭 C) (E : C) : Prop :=
  ∃ θ : E ≅ L.functor.obj E, (iteratedTwistIso L θ n).hom ≫ σ.hom.app E = 𝟙 E

/-- Explicit definition of `HasCyclicCoverLift`. -/
theorem hasCyclicCoverLift_def {C : Type*} [Category* C] (L : C ≌ C) {n : ℕ}
    (σ : iter L.functor n ≅ 𝟭 C) (E : C) :
    HasCyclicCoverLift L σ E =
      ∃ θ : E ≅ L.functor.obj E, (iteratedTwistIso L θ n).hom ≫ σ.hom.app E = 𝟙 E :=
  rfl

/-- Characterization of `HasCyclicCoverLift L σ E`. -/
theorem hasCyclicCoverLift_iff {C : Type*} [Category* C] (L : C ≌ C) {n : ℕ}
    (σ : iter L.functor n ≅ 𝟭 C) (E : C) :
    HasCyclicCoverLift L σ E ↔
      ∃ θ : E ≅ L.functor.obj E, (iteratedTwistIso L θ n).hom ≫ σ.hom.app E = 𝟙 E :=
  Iff.rfl

/-- Simple-object cyclic cover descent criterion: in an `A`-linear category `C`, if every unit in
`Aˣ` admits an `n`-th root and `E` has scalar endomorphisms (`HasScalarEnd A E`), then `E` admits
a coherent cyclic cover lift for `(L, σ)` if and only if `E ≅ L.functor.obj E`. -/
theorem hasCyclicCoverLift_iff_nonempty_iso {A : Type*} [CommRing A] {C : Type*} [Category* C]
    [Preadditive C] [CategoryTheory.Linear A C] (L : C ≌ C) [L.functor.Linear A] {n : ℕ}
    (σ : iter L.functor n ≅ 𝟭 C) {E : C} (hroot : ∀ u : Aˣ, ∃ r : Aˣ, r ^ n = u)
    (hE : HasScalarEnd A E) :
    HasCyclicCoverLift L σ E ↔ Nonempty (E ≅ L.functor.obj E) := by
  refine ⟨fun ⟨θ, _⟩ ↦ ⟨θ⟩, fun ⟨θ⟩ ↦ ?_⟩
  let φ : Aut E := Aut.of (iteratedTwistIso L θ n ≪≫ σ.app E)
  let u : Aˣ := hE.autEquivUnits φ
  obtain ⟨r, hr⟩ := hroot u⁻¹
  refine ⟨unitSmulIso r θ, ?_⟩
  rw [iteratedTwistIso_unitSmulIso_hom, Linear.smul_comp, hr]
  have hφ : (iteratedTwistIso L θ n).hom ≫ σ.hom.app E = (u : A) • 𝟙 E :=
    (hE.autEquivUnits_smul_id φ).symm
  rw [hφ, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Strictly Henselian specialization of cyclic cover descent: over a Henselian local ring `A`
with algebraically closed residue field and invertible degree `n : A`, a simple object `E` admits
a cyclic cover lift if and only if `E ≅ L.functor.obj E`. -/
theorem hasCyclicCoverLift_iff_of_henselianLocalRing {A : Type*} [CommRing A]
    [HenselianLocalRing A] [IsAlgClosed (IsLocalRing.ResidueField A)] {C : Type*} [Category* C]
    [Preadditive C] [CategoryTheory.Linear A C] (L : C ≌ C) [L.functor.Linear A] {n : ℕ}
    (hn : IsUnit (n : A)) (σ : iter L.functor n ≅ 𝟭 C) {E : C} (hE : HasScalarEnd A E) :
    HasCyclicCoverLift L σ E ↔ Nonempty (E ≅ L.functor.obj E) :=
  hasCyclicCoverLift_iff_nonempty_iso L σ (HenselianLocalRing.exists_unit_pow_eq_of_isAlgClosed hn)
    hE

/-- Artinian local specialization of cyclic cover descent: over `A : ArtinLocalAlg W k` with
algebraically closed residue field `k` and invertible degree `n : k`, a simple object `E` in an
`A`-linear category admits a cyclic cover lift if and only if `E ≅ L.functor.obj E`. -/
theorem hasCyclicCoverLift_iff_of_artinLocalAlg {W : Type u} [CommRing W] {k : Type v} [Field k]
    [IsAlgClosed k] [Algebra W k] {n : ℕ} (hn : IsUnit (n : k)) (A : ArtinLocalAlg W k)
    {C : Type*} [Category* C] [Preadditive C] [CategoryTheory.Linear A.obj.left C] (L : C ≌ C)
    [L.functor.Linear A.obj.left] (σ : iter L.functor n ≅ 𝟭 C) {E : C}
    (hE : HasScalarEnd A.obj.left E) :
    HasCyclicCoverLift L σ E ↔ Nonempty (E ≅ L.functor.obj E) :=
  hasCyclicCoverLift_iff_nonempty_iso L σ
    (ArtinLocalAlg.exists_unit_pow_eq_of_isAlgClosed hn A) hE

/-- The natural isomorphism `iter Equivalence.refl.functor 2 ≅ 𝟭 (ModuleCat ℚ)` scaling every
object by `2 : ℚˣ`. -/
@[expose]
def ratScaleTwoIso :
    iter (CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ)).functor 2 ≅
      𝟭 (ModuleCat.{0} ℚ) :=
  idIterIso (ModuleCat.{0} ℚ) 2 ≪≫
    scaleIdNatIso ℚ (ModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)

/-- Positive witness for `HasCyclicCoverLift`: on `ModuleCat ℚ` with the trivial `2`-fold
trivialization `idIterIso (ModuleCat ℚ) 2`, `ModuleCat.of ℚ ℚ` admits a cyclic cover lift. -/
theorem hasCyclicCoverLift_rat_id :
    HasCyclicCoverLift (CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ))
      (idIterIso (ModuleCat.{0} ℚ) 2) (ModuleCat.of ℚ ℚ) :=
  ⟨Iso.refl _, by simp⟩

/-- Sharpness counterexample for cyclic cover descent: over `ℚ` (where `2 : ℚˣ` has no square
root), `E = ModuleCat.of ℚ ℚ` satisfies `HasScalarEnd ℚ E` and `Nonempty (E ≅ L.obj E)` for
`L = CategoryTheory.Equivalence.refl`, yet fails `HasCyclicCoverLift` for the `2`-scaled
trivialization `ratScaleTwoIso`. -/
theorem not_hasCyclicCoverLift_rat_scale_two :
    HasScalarEnd ℚ (ModuleCat.of ℚ ℚ) ∧
      Nonempty (ModuleCat.of ℚ ℚ ≅
        (CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ)).functor.obj
          (ModuleCat.of ℚ ℚ)) ∧
      ¬ HasCyclicCoverLift (CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ)) ratScaleTwoIso
        (ModuleCat.of ℚ ℚ) := by
  have hE : HasScalarEnd ℚ (ModuleCat.of ℚ ℚ) := hasScalarEnd_moduleCat_self ℚ
  refine ⟨hE, ⟨Iso.refl _⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  let r : ℚˣ := hE.autEquivUnits (Aut.of θ)
  have hθ_eq : θ = unitSmulIso r (Iso.refl (ModuleCat.of ℚ ℚ)) := by
    ext : 1
    exact (hE.autEquivUnits_smul_id (Aut.of θ)).symm
  have : (CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ)).functor.Linear ℚ :=
    ⟨fun _ _ ↦ rfl⟩
  rw [hθ_eq, iteratedTwistIso_unitSmulIso_hom, Linear.smul_comp] at hθ
  have hcomp : (iteratedTwistIso (CategoryTheory.Equivalence.refl (C := ModuleCat.{0} ℚ))
      (Iso.refl (ModuleCat.of ℚ ℚ)) 2).hom ≫ ratScaleTwoIso.hom.app (ModuleCat.of ℚ ℚ) =
      (2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ) := by
    change (𝟙 (ModuleCat.of ℚ ℚ) ≫ 𝟙 (ModuleCat.of ℚ ℚ) ≫ 𝟙 (ModuleCat.of ℚ ℚ)) ≫
      ((idIterIso (ModuleCat.{0} ℚ) 2).hom.app (ModuleCat.of ℚ ℚ) ≫
        (scaleIdNatIso ℚ (ModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)).hom.app
          (ModuleCat.of ℚ ℚ)) = (2 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ)
    simp
  rw [hcomp, smul_smul] at hθ
  have hone : (1 : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ) = 𝟙 (ModuleCat.of ℚ ℚ) := one_smul ℚ _
  have hmul : ((r ^ 2 : ℚˣ) : ℚ) * (2 : ℚ) = 1 := hE.1 (hθ.trans hone.symm)
  apply HenselianLocalRing.not_exists_rat_units_sq_eq_two
  refine ⟨r⁻¹, Units.ext ?_⟩
  change (((r⁻¹ : ℚˣ) ^ 2 : ℚˣ) : ℚ) = 2
  rw [inv_pow, Units.val_inv_eq_inv_val]
  exact inv_eq_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_left hmul)

end CyclicCoverDescent

/-! ### Section 2: Obstruction trace cancellation and finite-degree pullback descent -/

section ObstructionTraceCancellation

/-- Constant-sum cancellation over `Fin m`: if `m` is invertible in `R`, a constant family
`x : Fin m → H` with `∑ i, x i = 0` vanishes identically. -/
theorem eq_zero_of_isUnit_card_sum_eq_zero {R H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] {m : ℕ} (hm : IsUnit (m : R)) {c : H} {x : Fin m → H}
    (hsum : ∑ i : Fin m, x i = 0) (hconst : ∀ i : Fin m, x i = c) :
    c = 0 ∧ ∀ i : Fin m, x i = 0 := by
  have hmc : (m : R) • c = 0 := by
    calc (m : R) • c = m • c := Nat.cast_smul_eq_nsmul R m c
      _ = ∑ _i : Fin m, c := by simp
      _ = ∑ i : Fin m, x i := Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
      _ = 0 := hsum
  obtain ⟨u, hu⟩ := hm
  have hc : c = 0 := by
    calc c = (1 : R) • c := (one_smul R c).symm
      _ = ((u⁻¹ : Rˣ) : R) • ((u : R) • c) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = ((u⁻¹ : Rˣ) : R) • ((m : R) • c) := by rw [hu]
      _ = 0 := by rw [hmc, smul_zero]
  exact ⟨hc, fun i ↦ (hconst i).trans hc⟩

/-- Obstruction trace cancellation and finite-degree pullback descent: over a commutative ring
`R` in which `m` is a unit, if `pullback` and every component trace `trace i` are injective,
`pullback x = 0 ↔ ∀ i, w i = 0`, the component traces sum to `0`, and `trace i (w i)` is
constant in `i`, then `x = 0` and `∀ i, w i = 0`. -/
theorem eq_zero_of_injective_pullback_and_trace_split
    {R M N H : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup H] [Module R H]
    {m : ℕ} (hm : 0 < m) {W : Fin m → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module R (W i)]
    (pullback : M →ₗ[R] N) (trace : ∀ i : Fin m, W i →ₗ[R] H)
    (x : M) (w : ∀ i : Fin m, W i)
    (hpb : Function.Injective pullback)
    (htrace : ∀ i : Fin m, Function.Injective (trace i))
    (hm_unit : IsUnit (m : R))
    (hpb_iff : pullback x = 0 ↔ ∀ i : Fin m, w i = 0)
    (hsum : ∑ i : Fin m, trace i (w i) = 0)
    (hconst : ∀ i : Fin m, trace i (w i) = trace ⟨0, hm⟩ (w ⟨0, hm⟩)) :
    x = 0 ∧ ∀ i : Fin m, w i = 0 := by
  have htr_zero : ∀ i : Fin m, trace i (w i) = 0 :=
    (eq_zero_of_isUnit_card_sum_eq_zero hm_unit hsum hconst).2
  have hw : ∀ i : Fin m, w i = 0 := fun i ↦ htrace i ((htr_zero i).trans (map_zero (trace i)).symm)
  have hx : x = 0 := hpb ((hpb_iff.mpr hw).trans (map_zero pullback).symm)
  exact ⟨hx, hw⟩

/-- Sharpness counterexample 1 for `eq_zero_of_injective_pullback_and_trace_split`: dropping
`IsUnit (m : R)` over `ZMod 2` at `m = 2` allows a nonzero pair `(x, w)` satisfying all other
hypotheses. -/
theorem exists_counterexample_obstruction_trace_not_isUnit :
    ∃ (pullback : ZMod 2 →ₗ[ZMod 2] (Fin 2 → ZMod 2))
      (trace : ∀ _ : Fin 2, ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (x : ZMod 2) (w : Fin 2 → ZMod 2),
      Function.Injective pullback ∧
      (∀ i, Function.Injective (trace i)) ∧
      ¬ IsUnit ((2 : ℕ) : ZMod 2) ∧
      (pullback x = 0 ↔ ∀ i, w i = 0) ∧
      (∑ i : Fin 2, trace i (w i) = 0) ∧
      (∀ i : Fin 2, trace i (w i) = trace ⟨0, Nat.zero_lt_two⟩ (w ⟨0, Nat.zero_lt_two⟩)) ∧
      x ≠ 0 ∧ ∀ i, w i ≠ 0 := by
  let pullback : ZMod 2 →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun a _ ↦ a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨pullback, fun _ ↦ LinearMap.id, 1, fun _ ↦ 1, ?_,
    fun _ ↦ Function.injective_id, ?_, ?_, ?_, fun _ ↦ rfl,
    one_ne_zero, fun _ ↦ one_ne_zero⟩
  · intro a b hab
    exact congrFun hab 0
  · have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2]
    exact not_isUnit_zero
  · refine ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
  · decide

/-- Sharpness counterexample 2 for `eq_zero_of_injective_pullback_and_trace_split`: dropping
`Function.Injective pullback` over `ℚ` at `m = 2` allows `x ≠ 0` while all remaining hypotheses
hold. -/
theorem exists_counterexample_obstruction_trace_not_injective_pullback :
    ∃ (pullback : ℚ →ₗ[ℚ] ℚ) (trace : ∀ _ : Fin 2, ℚ →ₗ[ℚ] ℚ)
      (x : ℚ) (w : Fin 2 → ℚ),
      ¬ Function.Injective pullback ∧
      (∀ i, Function.Injective (trace i)) ∧
      IsUnit ((2 : ℕ) : ℚ) ∧
      (pullback x = 0 ↔ ∀ i, w i = 0) ∧
      (∑ i : Fin 2, trace i (w i) = 0) ∧
      (∀ i : Fin 2, trace i (w i) = trace ⟨0, Nat.zero_lt_two⟩ (w ⟨0, Nat.zero_lt_two⟩)) ∧
      x ≠ 0 := by
  refine ⟨0, fun _ ↦ LinearMap.id, 1, fun _ ↦ 0, ?_, fun _ ↦ Function.injective_id,
    isUnit_iff_ne_zero.mpr (by norm_num), ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, by simp,
    fun _ ↦ rfl, one_ne_zero⟩
  intro hinj
  exact one_ne_zero (hinj (show (0 : ℚ →ₗ[ℚ] ℚ) 1 = (0 : ℚ →ₗ[ℚ] ℚ) 0 from rfl))

/-- Sharpness counterexample 3 for `eq_zero_of_injective_pullback_and_trace_split`: dropping
`∀ i, Function.Injective (trace i)` over `ℚ` at `m = 2` allows `x ≠ 0` and `∀ i, w i ≠ 0` while
all remaining hypotheses hold. -/
theorem exists_counterexample_obstruction_trace_not_injective_trace :
    ∃ (pullback : ℚ →ₗ[ℚ] ℚ) (trace : ∀ _ : Fin 2, ℚ →ₗ[ℚ] ℚ)
      (x : ℚ) (w : Fin 2 → ℚ),
      Function.Injective pullback ∧
      ¬ (∀ i, Function.Injective (trace i)) ∧
      IsUnit ((2 : ℕ) : ℚ) ∧
      (pullback x = 0 ↔ ∀ i, w i = 0) ∧
      (∑ i : Fin 2, trace i (w i) = 0) ∧
      (∀ i : Fin 2, trace i (w i) = trace ⟨0, Nat.zero_lt_two⟩ (w ⟨0, Nat.zero_lt_two⟩)) ∧
      x ≠ 0 ∧ ∀ i, w i ≠ 0 := by
  refine ⟨LinearMap.id, fun _ ↦ 0, 1, fun _ ↦ 1, Function.injective_id, ?_,
    isUnit_iff_ne_zero.mpr (by norm_num), ⟨fun h _ ↦ h, fun h ↦ h 0⟩, by simp,
    fun _ ↦ rfl, one_ne_zero, fun _ ↦ one_ne_zero⟩
  intro h
  exact one_ne_zero (h 0 (show (0 : ℚ →ₗ[ℚ] ℚ) 1 = (0 : ℚ →ₗ[ℚ] ℚ) 0 from rfl))

end ObstructionTraceCancellation

/-! ### Section 3: Twisted deformation functor rigidity and DVR Brauer specialization -/

section TwistedDeformationRigidity

open ArtinLocalAlg

section GeneralTwistedFunctor

variable {W : Type u} [CommRing W] {k : Type v} [Field k] [Algebra W k]
variable (DefX : ArtinLocalAlg W k ⥤ Type w)
variable (Br : ∀ A : ArtinLocalAlg W k, DefX.obj A → Type w)
variable (res : ∀ {A B : ArtinLocalAlg W k} (f : A ⟶ B) (x : DefX.obj A),
    Br A x → Br B (DefX.map f x))
variable (res_id : ∀ (A : ArtinLocalAlg W k) (x : DefX.obj A) (α : Br A x),
    HEq (res (𝟙 A) x α) α)
variable (res_comp : ∀ {A B C : ArtinLocalAlg W k} (f : A ⟶ B) (g : B ⟶ C) (x : DefX.obj A)
    (α : Br A x), HEq (res (f ≫ g) x α) (res g (DefX.map f x) (res f x α)))
variable {x₀ : DefX.obj (residue W k)} (α₀ : Br (residue W k) x₀)

/-- The twisted deformation functor `Def_{(X, α₀)} : ArtinLocalAlg W k ⥤ Type w` associating to
each Artinian local algebra `A` the pairs `(x, α)` with `x ∈ DefX(A)` and `α ∈ Br A x` restricting
to `α₀` over `residue W k`. -/
@[expose]
def twistedDefFunctor : ArtinLocalAlg W k ⥤ Type w where
  obj A := { p : Σ x : DefX.obj A, Br A x // HEq (res (toResidue A) p.1 p.2) α₀ }
  map {A B} f := TypeCat.ofHom fun p ↦
    ⟨⟨DefX.map f p.1.1, res f p.1.1 p.1.2⟩, by
      have hcomp := (res_comp f (toResidue B) p.1.1 p.1.2).symm
      have heq : f ≫ toResidue B = toResidue A := eq_toResidue (f ≫ toResidue B)
      refine hcomp.trans ?_
      rw [heq]
      exact p.2⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun p ↦
    Subtype.ext (Sigma.ext (DefX.map_id_apply A p.1.1) (res_id A p.1.1 p.1.2))
  map_comp {A B C} f g := ConcreteCategory.hom_ext _ _ fun p ↦
    Subtype.ext (Sigma.ext (DefX.map_comp_apply f g p.1.1) (res_comp f g p.1.1 p.1.2))

/-- Object evaluation of `twistedDefFunctor`. -/
theorem twistedDefFunctor_obj (A : ArtinLocalAlg W k) :
    (twistedDefFunctor DefX Br res res_id res_comp α₀).obj A =
      { p : Σ x : DefX.obj A, Br A x // HEq (res (toResidue A) p.1 p.2) α₀ } :=
  rfl

/-- First component of morphism action on `twistedDefFunctor`. -/
@[simp, grind =]
theorem twistedDefFunctor_map_val_fst {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    (p : (twistedDefFunctor DefX Br res res_id res_comp α₀).obj A) :
    ((twistedDefFunctor DefX Br res res_id res_comp α₀).map f p).1.1 = DefX.map f p.1.1 :=
  rfl

/-- Second component of morphism action on `twistedDefFunctor`. -/
@[simp, grind =]
theorem twistedDefFunctor_map_val_snd {A B : ArtinLocalAlg W k} (f : A ⟶ B)
    (p : (twistedDefFunctor DefX Br res res_id res_comp α₀).obj A) :
    ((twistedDefFunctor DefX Br res res_id res_comp α₀).map f p).1.2 = res f p.1.1 p.1.2 :=
  rfl

/-- Heterogeneous agreement `HEq (res (toResidue A) x α) α₀` is equivalent to transported equality
along a path `hx : DefX.map (toResidue A) x = x₀`. -/
theorem twistedDefFunctor_heq_iff_eqRec {A : ArtinLocalAlg W k} (x : DefX.obj A) (α : Br A x)
    (hx : DefX.map (toResidue A) x = x₀) :
    HEq (res (toResidue A) x α) α₀ ↔ (hx ▸ res (toResidue A) x α) = α₀ := by
  cases hx
  exact heq_iff_eq

/-- Forgetful natural transformation `twistedDefFunctor ... ⟶ DefX` sending `(x, α)` to `x`. -/
@[expose]
def twistedDefForget : twistedDefFunctor DefX Br res res_id res_comp α₀ ⟶ DefX where
  app _ := TypeCat.ofHom fun p ↦ p.1.1
  naturality _ _ _ := rfl

/-- Component evaluation of `twistedDefForget`. -/
@[simp, grind =]
theorem twistedDefForget_app (A : ArtinLocalAlg W k)
    (p : (twistedDefFunctor DefX Br res res_id res_comp α₀).obj A) :
    (twistedDefForget DefX Br res res_id res_comp α₀).app A p = p.1.1 :=
  rfl

/-- Componentwise bijectivity of `twistedDefForget` whenever `DefX` satisfies `(H0)` and every
augmentation restriction `res (toResidue A) x` is bijective. -/
theorem bijective_twistedDefForget_app_of_bijective_res [HasSchlessingerH0 DefX]
    (hbij : ∀ (A : ArtinLocalAlg W k) (x : DefX.obj A), Function.Bijective (res (toResidue A) x))
    (A : ArtinLocalAlg W k) :
    Function.Bijective ((twistedDefForget DefX Br res res_id res_comp α₀).app A) := by
  have := (HasSchlessingerH0.nonempty_unique_residue (F := DefX)).some
  refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · rcases p with ⟨⟨x, α⟩, hα⟩
    rcases q with ⟨⟨y, β⟩, hβ⟩
    dsimp only [twistedDefForget_app] at hpq
    subst hpq
    have heq_res : res (toResidue A) x α = res (toResidue A) x β :=
      eq_of_heq (hα.trans hβ.symm)
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((hbij A x).1 heq_res)))
  · have hx : DefX.map (toResidue A) x = x₀ := Subsingleton.elim _ _
    obtain ⟨α, hα⟩ := (hbij A x).2 (hx.symm ▸ α₀)
    refine ⟨⟨⟨x, α⟩, ?_⟩, rfl⟩
    dsimp only
    rw [hα]
    exact eqRec_heq hx.symm α₀

/-- Twisted deformation rigidity: if `DefX` satisfies `(H0)` and `res (toResidue A) x` is bijective
for every `A` and `x : DefX.obj A`, then `twistedDefForget` is an isomorphism in
`ArtinLocalAlg W k ⥤ Type w`. -/
theorem isIso_twistedDefForget_of_bijective_res [HasSchlessingerH0 DefX]
    (hbij : ∀ (A : ArtinLocalAlg W k) (x : DefX.obj A), Function.Bijective (res (toResidue A) x)) :
    IsIso (twistedDefForget DefX Br res res_id res_comp α₀) := by
  have : ∀ A : ArtinLocalAlg W k,
      IsIso ((twistedDefForget DefX Br res res_id res_comp α₀).app A) := fun A ↦
    (isIso_iff_bijective _).mpr
      (bijective_twistedDefForget_app_of_bijective_res DefX Br res res_id res_comp α₀ hbij A)
  exact NatIso.isIso_of_isIso_app (twistedDefForget DefX Br res res_id res_comp α₀)

/-- Canonical natural isomorphism `twistedDefFunctor ... ≅ DefX` whenever `DefX` satisfies `(H0)`
and every augmentation restriction `res (toResidue A) x` is bijective. -/
@[expose]
noncomputable def twistedDefForgetIso [HasSchlessingerH0 DefX]
    (hbij : ∀ (A : ArtinLocalAlg W k) (x : DefX.obj A), Function.Bijective (res (toResidue A) x)) :
    twistedDefFunctor DefX Br res res_id res_comp α₀ ≅ DefX :=
  have := isIso_twistedDefForget_of_bijective_res DefX Br res res_id res_comp α₀ hbij
  asIso (twistedDefForget DefX Br res res_id res_comp α₀)

/-- Forward natural transformation of `twistedDefForgetIso` is `twistedDefForget`. -/
@[simp, grind =]
theorem twistedDefForgetIso_hom [HasSchlessingerH0 DefX]
    (hbij : ∀ (A : ArtinLocalAlg W k) (x : DefX.obj A), Function.Bijective (res (toResidue A) x)) :
    (twistedDefForgetIso DefX Br res res_id res_comp α₀ hbij).hom =
      twistedDefForget DefX Br res res_id res_comp α₀ :=
  rfl

/-- Applying `(twistedDefForgetIso ...).inv.app A` lifts `x : DefX.obj A` with underlying base
deformation equal to `x`. -/
@[simp, grind =]
theorem twistedDefForgetIso_inv_app_fst [HasSchlessingerH0 DefX]
    (hbij : ∀ (A : ArtinLocalAlg W k) (x : DefX.obj A), Function.Bijective (res (toResidue A) x))
    (A : ArtinLocalAlg W k) (x : DefX.obj A) :
    ((twistedDefForgetIso DefX Br res res_id res_comp α₀ hbij).inv.app A x).1.1 = x := by
  have h := Iso.inv_hom_id_app_apply
    (twistedDefForgetIso DefX Br res res_id res_comp α₀ hbij) A x
  rw [twistedDefForgetIso_hom, twistedDefForget_app] at h
  exact h

end GeneralTwistedFunctor

section TwistedDeformationWitnesses

variable (W : Type u) [CommRing W] (k : Type v) [Field k] [Algebra W k]

private theorem hasSchlessingerH0_maximalIdealFunctor :
    HasSchlessingerH0 (maximalIdealFunctor (Λ := W) (k := k)) where
  nonempty_unique_residue := ⟨{
    default := ⟨0, Ideal.zero_mem _⟩
    uniq := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      have h0 : (residue W k).augmentation x = 0 := augmentation_eq_zero_iff.mpr hx
      rw [augmentation_residue] at h0
      exact h0 }⟩

/-- The value of `maximalIdealFunctor` at `dualNumbers W k` is nontrivial. -/
theorem nontrivial_maximalIdealFunctor_dualNumbers :
    Nontrivial ((maximalIdealFunctor (Λ := W) (k := k)).obj (dualNumbers W k)) :=
  (maximalIdealDualNumbersEquiv W k).toEquiv.nontrivial_congr.mpr inferInstance

/-- Positive `[Nontrivial]` witness for twisted deformation rigidity: twisting
`maximalIdealFunctor` by the constant `k`-valued coefficient system yields a forgetful isomorphism
`twistedDefForget`. -/
theorem isIso_twistedDefForget_maximalIdealFunctor_const :
    IsIso (twistedDefForget (maximalIdealFunctor (Λ := W) (k := k)) (fun _ _ ↦ k) (fun _ _ ↦ id)
      (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
      (x₀ := (⟨0, Ideal.zero_mem _⟩ : (maximalIdealFunctor (Λ := W) (k := k)).obj (residue W k)))
      (0 : k)) := by
  have := hasSchlessingerH0_maximalIdealFunctor W k
  exact isIso_twistedDefForget_of_bijective_res _ _ _ _ _ _ fun _ _ ↦ Function.bijective_id

/-- Negative `[Nontrivial]` witness for twisted deformation rigidity: twisting
`maximalIdealFunctor` by the non-rigid algebra family `A ↦ A.obj.left` with restriction
`f.hom.left.hom` fails augmentation bijectivity at `dualNumbers W k`, and `twistedDefForget` is
not an isomorphism. -/
theorem not_isIso_twistedDefForget_maximalIdealFunctor_ring :
    ¬ IsIso (twistedDefForget (maximalIdealFunctor (Λ := W) (k := k)) (fun A _ ↦ A.obj.left)
      (fun f _ a ↦ f.hom.left.hom a) (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
      (x₀ := (⟨0, Ideal.zero_mem _⟩ : (maximalIdealFunctor (Λ := W) (k := k)).obj (residue W k)))
      (0 : k)) := by
  intro hiso
  have hbij : Function.Bijective ((twistedDefForget (maximalIdealFunctor (Λ := W) (k := k))
      (fun A _ ↦ A.obj.left) (fun f _ a ↦ f.hom.left.hom a)
      (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
      (x₀ := (⟨0, Ideal.zero_mem _⟩ : (maximalIdealFunctor (Λ := W) (k := k)).obj (residue W k)))
      (0 : k)).app (dualNumbers W k)) :=
    (isIso_iff_bijective _).mp (NatIso.isIso_app_of_isIso _ (dualNumbers W k))
  let x : (maximalIdealFunctor (Λ := W) (k := k)).obj (dualNumbers W k) := ⟨0, Ideal.zero_mem _⟩
  let p₀ : (twistedDefFunctor (maximalIdealFunctor (Λ := W) (k := k)) (fun A _ ↦ A.obj.left)
      (fun f _ a ↦ f.hom.left.hom a) (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
      (x₀ := (⟨0, Ideal.zero_mem _⟩ : (maximalIdealFunctor (Λ := W) (k := k)).obj (residue W k)))
      (0 : k)).obj (dualNumbers W k) :=
    ⟨⟨x, (0 : (dualNumbers W k).obj.left)⟩, heq_of_eq (map_zero _)⟩
  let eps : (dualNumbers W k).obj.left := TrivSqZeroExt.inr (1 : k)
  let p₁ : (twistedDefFunctor (maximalIdealFunctor (Λ := W) (k := k)) (fun A _ ↦ A.obj.left)
      (fun f _ a ↦ f.hom.left.hom a) (fun _ _ _ ↦ HEq.rfl) (fun _ _ _ _ ↦ HEq.rfl)
      (x₀ := (⟨0, Ideal.zero_mem _⟩ : (maximalIdealFunctor (Λ := W) (k := k)).obj (residue W k)))
      (0 : k)).obj (dualNumbers W k) :=
    ⟨⟨x, eps⟩, heq_of_eq <| by
      change (toResidue (dualNumbers W k)).hom.left.hom eps = 0
      rw [toResidue_hom_left_hom]
      exact (DFunLike.congr_fun augmentation_dualNumbers eps).trans (TrivSqZeroExt.fst_inr k 1)⟩
  have hp : p₀ = p₁ := hbij.1 rfl
  have hval : (0 : (dualNumbers W k).obj.left) = eps :=
    eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hp)).2
  have hsnd := congrArg (TrivSqZeroExt.snd (R := k) (M := k)) hval
  exact zero_ne_one hsnd

end TwistedDeformationWitnesses

section DVRBrauerSpecialization

/-- DVR Brauer pullback specialization: given commutative restriction squares on generic and
special fibers (`resXK ∘ fR = fK ∘ resYK` and `resXk ∘ fR = fk ∘ resYk`) with injective
generic-fiber restriction `resXK`, agreement `fK (resYK βR) = resXK αR` on the generic fiber
forces `fR βR = αR` over the DVR and `fk (resYk βR) = resXk αR` on the special fiber. -/
theorem brauer_pullback_special_eq_of_dvr_iso
    {BrXR BrXK BrXk BrYR BrYK BrYk : Type*}
    [AddMonoid BrXR] [AddMonoid BrXK] [AddMonoid BrXk]
    [AddMonoid BrYR] [AddMonoid BrYK] [AddMonoid BrYk]
    (resXK : BrXR →+ BrXK) (resXk : BrXR →+ BrXk)
    (resYK : BrYR →+ BrYK) (resYk : BrYR →+ BrYk)
    (fR : BrYR →+ BrXR) (fK : BrYK →+ BrXK) (fk : BrYk →+ BrXk)
    (hK : resXK.comp fR = fK.comp resYK)
    (hk : resXk.comp fR = fk.comp resYk)
    (hinj : Function.Injective resXK)
    {αR : BrXR} {βR : BrYR}
    (hgen : fK (resYK βR) = resXK αR) :
    fR βR = αR ∧ fk (resYk βR) = resXk αR := by
  have hR : fR βR = αR := hinj <| by
    calc resXK (fR βR) = (resXK.comp fR) βR := rfl
      _ = (fK.comp resYK) βR := congrArg (fun φ ↦ φ βR) hK
      _ = fK (resYK βR) := rfl
      _ = resXK αR := hgen
  refine ⟨hR, ?_⟩
  calc fk (resYk βR) = (fk.comp resYk) βR := rfl
    _ = (resXk.comp fR) βR := congrArg (fun φ ↦ φ βR) hk.symm
    _ = resXk (fR βR) := rfl
    _ = resXk αR := congrArg resXk hR

/-- Sharpness counterexample for `brauer_pullback_special_eq_of_dvr_iso`: dropping
`Function.Injective resXK` over `ℤ` allows generic-fiber agreement with distinct integral and
special-fiber pullbacks. -/
theorem exists_counterexample_brauer_pullback_not_injective :
    ∃ (resXK resXk resYK resYk fR fK fk : ℤ →+ ℤ) (αR βR : ℤ),
      resXK.comp fR = fK.comp resYK ∧
      resXk.comp fR = fk.comp resYk ∧
      ¬ Function.Injective resXK ∧
      fK (resYK βR) = resXK αR ∧
      fR βR ≠ αR ∧ fk (resYk βR) ≠ resXk αR := by
  refine ⟨0, AddMonoidHom.id ℤ, 0, AddMonoidHom.id ℤ, AddMonoidHom.id ℤ, AddMonoidHom.id ℤ,
    AddMonoidHom.id ℤ, 0, 1, by ext; rfl, by ext; rfl, ?_, rfl, one_ne_zero, one_ne_zero⟩
  intro hinj
  exact one_ne_zero (hinj (show (0 : ℤ →+ ℤ) 1 = (0 : ℤ →+ ℤ) 0 from rfl))

end DVRBrauerSpecialization

end TwistedDeformationRigidity

end PaperLib.AlgebraicGeometry.Deformation
