module

public import PaperLib.AlgebraicGeometry.Motives.SemisimpleKaroubi
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Pseudofunctor

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

/-!
# Tensor-Invertible Picard Groups, Categorical Group Actions, and Cyclic Cohomology

Categorical and group-cohomological infrastructure for monoidal categories, categorical group
actions modeled canonically via `MonoidalLeftAction (Discrete G) D`, and cyclic Postnikov
obstruction calculations:

1. **Tensor-invertible objects and `CategoryTheory.TensorInvGroup B`**: two-sided tensor
   invertibility, closure under units, tensor products, isomorphisms, and strong monoidal functors,
   `Group` and braided `CommGroup` structures on isomorphism classes, strong monoidal pushforwards
   and equivalences, and separating witnesses on `FGModuleCat ℚ`.
2. **Discrete categorical actions (`MonoidalLeftAction (Discrete G) D`) and
   `CategoryTheory.tensorInvRep`**: trivial discrete action `MonoidalLeftAction.trivialDiscrete`,
   monoidal/braided/additive/linear compatibility classes (`DiscreteActionMonoidal`,
   `DiscreteActionBraided`, `DiscreteActionAdditive`, `DiscreteActionLinear`) with trivial-action
   instances, induced automorphism homomorphism
   `tensorInvMulAutHom : G →* MulAut (TensorInvGroup B)`, and `tensorInvRep`.
3. **Shapiro vanishing and cyclic $H^3 / H^4(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times)$**:
   cohomology vanishing $H^{n+1}(G, A^G) = 0$ for regular permutation modules, cyclic $H^4$
   vanishing over $\mathbb{C}^\times$, and $H^3(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times) \simeq_+
   \mathbb{Z}/N\mathbb{Z}$.

## Main declarations

- `CategoryTheory.IsTensorInvertible`, `CategoryTheory.TensorInvGroup`,
  `CategoryTheory.TensorInvGroup.map`, `CategoryTheory.TensorInvGroup.mulEquivOfEquivalence`.
- `CategoryTheory.MonoidalCategory.MonoidalLeftAction.trivialDiscrete`,
  `CategoryTheory.DiscreteActionMonoidal`, `CategoryTheory.DiscreteActionBraided`,
  `CategoryTheory.DiscreteActionAdditive`, `CategoryTheory.DiscreteActionLinear`,
  `CategoryTheory.tensorInvMulAutHom`, `CategoryTheory.tensorInvRep`.
- `CategoryTheory.regularPermRep`, `CategoryTheory.isZero_groupCohomology_succ_regularPermRep`,
  `CategoryTheory.complexUnitsTrivRep`, `CategoryTheory.isZero_H4_cyclic_complexUnits`,
  `CategoryTheory.zmodEquivKerNormComplexUnits`, `CategoryTheory.h3CyclicComplexUnitsEquivZMod`.
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory
open Category MonoidalCategory

/-! ### 1. Tensor-invertible objects and `TensorInvGroup` -/

section IsTensorInvertible
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- An object $X$ of a monoidal category $\mathcal{B}$ is *tensor-invertible* if there exists
$Y \in \mathcal{B}$ with $X \otimes Y \cong \mathbf{1}_{\mathcal{B}}$ and
$Y \otimes X \cong \mathbf{1}_{\mathcal{B}}$. -/
def IsTensorInvertible (X : B) : Prop :=
  ∃ Y : B, Nonempty (X ⊗ Y ≅ 𝟙_ B) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ B)

/-- Definitional characterization of `IsTensorInvertible`. -/
@[simp, grind =] theorem isTensorInvertible_iff (X : B) :
    IsTensorInvertible X ↔ ∃ Y : B, Nonempty (X ⊗ Y ≅ 𝟙_ B) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ B) := Iff.rfl

/-- Chosen two-sided tensor inverse of a tensor-invertible object $X$. -/
noncomputable def IsTensorInvertible.invObj {X : B} (hX : IsTensorInvertible X) : B := hX.choose

/-- Definitional unfolding of `IsTensorInvertible.invObj`. -/
theorem IsTensorInvertible.invObj_def {X : B} (hX : IsTensorInvertible X) :
    hX.invObj = hX.choose := rfl

/-- Right-inverse isomorphism $X \otimes X^{-1} \cong \mathbf{1}_{\mathcal{B}}$. -/
noncomputable def IsTensorInvertible.mulInvIso {X : B} (hX : IsTensorInvertible X) :
    X ⊗ hX.invObj ≅ 𝟙_ B := hX.choose_spec.1.some

/-- Left-inverse isomorphism $X^{-1} \otimes X \cong \mathbf{1}_{\mathcal{B}}$. -/
noncomputable def IsTensorInvertible.invMulIso {X : B} (hX : IsTensorInvertible X) :
    hX.invObj ⊗ X ≅ 𝟙_ B := hX.choose_spec.2.some

/-- The chosen tensor inverse `hX.invObj` is itself tensor-invertible. -/
theorem IsTensorInvertible.invObj_isTensorInvertible {X : B} (hX : IsTensorInvertible X) :
    IsTensorInvertible hX.invObj := ⟨X, ⟨hX.invMulIso⟩, ⟨hX.mulInvIso⟩⟩

/-- Canonical isomorphism between a left tensor inverse $Z$ ($Z \otimes X \cong
\mathbf{1}_{\mathcal{B}}$) and a right tensor inverse $Y$ ($X \otimes Y \cong
\mathbf{1}_{\mathcal{B}}$) of $X$. -/
def tensorInvUniqueIso {X Y Z : B} (eR : X ⊗ Y ≅ 𝟙_ B) (eL : Z ⊗ X ≅ 𝟙_ B) : Z ≅ Y :=
  (ρ_ Z).symm ≪≫ whiskerLeftIso Z eR.symm ≪≫ (α_ Z X Y).symm ≪≫ whiskerRightIso eL Y ≪≫ λ_ Y

/-- Definitional unfolding of `tensorInvUniqueIso`. -/
theorem tensorInvUniqueIso_def {X Y Z : B} (eR : X ⊗ Y ≅ 𝟙_ B) (eL : Z ⊗ X ≅ 𝟙_ B) :
    tensorInvUniqueIso eR eL = (ρ_ Z).symm ≪≫ whiskerLeftIso Z eR.symm ≪≫ (α_ Z X Y).symm ≪≫
      whiskerRightIso eL Y ≪≫ λ_ Y := rfl

/-- The monoidal unit $\mathbf{1}_{\mathcal{B}}$ is tensor-invertible. -/
theorem isTensorInvertible_tensorUnit : IsTensorInvertible (𝟙_ B) :=
  ⟨𝟙_ B, ⟨λ_ (𝟙_ B)⟩, ⟨λ_ (𝟙_ B)⟩⟩

/-- Tensor-invertible objects are closed under tensor product ($X \otimes Y$ has inverse
$Y^{-1} \otimes X^{-1}$). -/
theorem IsTensorInvertible.tensor {X Y : B} (hX : IsTensorInvertible X)
    (hY : IsTensorInvertible Y) : IsTensorInvertible (X ⊗ Y) := by
  rcases hX with ⟨X', ⟨eXR⟩, ⟨eXL⟩⟩; rcases hY with ⟨Y', ⟨eYR⟩, ⟨eYL⟩⟩
  exact ⟨Y' ⊗ X',
    ⟨α_ X Y (Y' ⊗ X') ≪≫ whiskerLeftIso X ((α_ Y Y' X').symm ≪≫
      whiskerRightIso eYR X' ≪≫ λ_ X') ≪≫ eXR⟩,
    ⟨α_ Y' X' (X ⊗ Y) ≪≫ whiskerLeftIso Y' ((α_ X' X Y).symm ≪≫
      whiskerRightIso eXL Y ≪≫ λ_ Y) ≪≫ eYL⟩⟩

/-- Tensor invertibility transfers forward along categorical isomorphisms. -/
theorem IsTensorInvertible.of_iso {X Y : B} (hX : IsTensorInvertible X) (e : X ≅ Y) :
    IsTensorInvertible Y := by
  rcases hX with ⟨Z, ⟨eR⟩, ⟨eL⟩⟩
  exact ⟨Z, ⟨whiskerRightIso e.symm Z ≪≫ eR⟩, ⟨whiskerLeftIso Z e.symm ≪≫ eL⟩⟩

/-- Isomorphic objects have equivalent tensor-invertibility predicates. -/
theorem isTensorInvertible_congr {X Y : B} (e : X ≅ Y) :
    IsTensorInvertible X ↔ IsTensorInvertible Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩
end IsTensorInvertible

section IsTensorInvertibleBraidedAndMap
/-- In a braided monoidal category, right tensor invertibility implies two-sided tensor
invertibility via the braiding $Y \otimes X \cong X \otimes Y$. -/
theorem isTensorInvertible_iff_exists_right {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] (X : B) :
    IsTensorInvertible X ↔ ∃ Y : B, Nonempty (X ⊗ Y ≅ 𝟙_ B) :=
  ⟨fun ⟨Y, hR, _⟩ ↦ ⟨Y, hR⟩, fun ⟨Y, ⟨e⟩⟩ ↦ ⟨Y, ⟨e⟩, ⟨BraidedCategory.braiding Y X ≪≫ e⟩⟩⟩

/-- Strong monoidal functors preserve tensor-invertible objects. -/
theorem IsTensorInvertible.map {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] {X : B} (hX : IsTensorInvertible X)
    (F : B ⥤ C) [F.Monoidal] : IsTensorInvertible (F.obj X) := by
  rcases hX with ⟨Y, ⟨eR⟩, ⟨eL⟩⟩
  exact ⟨F.obj Y,
    ⟨Functor.Monoidal.μIso F X Y ≪≫ F.mapIso eR ≪≫ (Functor.Monoidal.εIso F).symm⟩,
    ⟨Functor.Monoidal.μIso F Y X ≪≫ F.mapIso eL ≪≫ (Functor.Monoidal.εIso F).symm⟩⟩
end IsTensorInvertibleBraidedAndMap

section TensorInvGroup
/-- Isomorphism equivalence relation on `{X : B // IsTensorInvertible X}`. -/
instance tensorInvSetoid (B : Type u) [Category.{v} B] [MonoidalCategory B] :
    Setoid {X : B // IsTensorInvertible X} where
  r X Y := Nonempty (X.1 ≅ Y.1)
  iseqv := ⟨fun X ↦ ⟨Iso.refl X.1⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Characterization of the equivalence relation on `tensorInvSetoid B`. -/
@[simp] theorem tensorInvSetoid_rel {B : Type u} [Category.{v} B] [MonoidalCategory B]
    (X Y : {X : B // IsTensorInvertible X}) :
    (tensorInvSetoid B).r X Y ↔ Nonempty (X.1 ≅ Y.1) := Iff.rfl

/-- The group $\mathrm{Inv}(\mathcal{B})$ of isomorphism classes of tensor-invertible objects of a
monoidal category $\mathcal{B}$. -/
def TensorInvGroup (B : Type u) [Category.{v} B] [MonoidalCategory B] : Type u :=
  _root_.Quotient (tensorInvSetoid B)

namespace TensorInvGroup
section Basic
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- Isomorphism class $[X] \in \mathrm{Inv}(\mathcal{B})$ of a tensor-invertible object $X$. -/
def mk (X : B) (hX : IsTensorInvertible X) : TensorInvGroup B :=
  _root_.Quotient.mk (tensorInvSetoid B) ⟨X, hX⟩

/-- Definitional unfolding of `TensorInvGroup.mk`. -/
theorem mk_def (X : B) (hX : IsTensorInvertible X) :
    mk X hX = _root_.Quotient.mk (tensorInvSetoid B) ⟨X, hX⟩ := rfl

/-- Chosen representative object in $\mathcal{B}$ of $x \in \mathrm{Inv}(\mathcal{B})$. -/
noncomputable def rep (x : TensorInvGroup B) : B := (_root_.Quotient.out x).1

/-- Definitional unfolding of `TensorInvGroup.rep`. -/
theorem rep_def (x : TensorInvGroup B) : x.rep = (_root_.Quotient.out x).1 := rfl

/-- Every chosen representative `x.rep` of $x \in \mathrm{Inv}(\mathcal{B})$ is
tensor-invertible. -/
theorem isTensorInvertible_rep (x : TensorInvGroup B) : IsTensorInvertible x.rep :=
  (_root_.Quotient.out x).2

/-- Taking the isomorphism class of the chosen representative `x.rep` recovers `x`. -/
@[simp] theorem mk_rep (x : TensorInvGroup B) : mk x.rep (isTensorInvertible_rep x) = x :=
  _root_.Quotient.out_eq x

/-- Two tensor-invertible objects define the same class iff they are isomorphic in $\mathcal{B}$. -/
theorem mk_eq_mk_iff {X Y : B} (hX : IsTensorInvertible X) (hY : IsTensorInvertible Y) :
    mk X hX = mk Y hY ↔ Nonempty (X ≅ Y) := _root_.Quotient.eq

/-- Quotient induction principle for `TensorInvGroup B`. -/
@[elab_as_elim] theorem ind {motive : TensorInvGroup B → Prop}
    (h : ∀ (X : B) (hX : IsTensorInvertible X), motive (mk X hX)) (x : TensorInvGroup B) :
    motive x := _root_.Quotient.ind (fun ⟨X, hX⟩ ↦ h X hX) x

/-- Computable monoid structure on `TensorInvGroup B` induced by `𝟙_ B` and `⊗`. -/
instance instMonoid : Monoid (TensorInvGroup B) where
  one := mk (𝟙_ B) isTensorInvertible_tensorUnit
  mul := _root_.Quotient.lift₂ (fun X Y ↦ mk (X.1 ⊗ Y.1) (X.2.tensor Y.2))
    (fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨e₁ ⊗ᵢ e₂⟩)
  mul_assoc x y z := by
    induction x using ind; induction y using ind; induction z using ind
    exact (mk_eq_mk_iff _ _).mpr ⟨α_ _ _ _⟩
  one_mul x := by induction x using ind; exact (mk_eq_mk_iff _ _).mpr ⟨λ_ _⟩
  mul_one x := by induction x using ind; exact (mk_eq_mk_iff _ _).mpr ⟨ρ_ _⟩

/-- Group structure on `TensorInvGroup B`, extending `instMonoid` via two-sided tensor inverses. -/
noncomputable instance instGroup : Group (TensorInvGroup B) :=
  { instMonoid with
    inv := _root_.Quotient.lift (fun X ↦ mk X.2.invObj X.2.invObj_isTensorInvertible)
      (fun X Y ⟨e⟩ ↦ (mk_eq_mk_iff _ _).mpr
        ⟨tensorInvUniqueIso ((e ⊗ᵢ Iso.refl Y.2.invObj) ≪≫ Y.2.mulInvIso) X.2.invMulIso⟩)
    inv_mul_cancel := fun x ↦ by
      induction x using ind with | h X hX => exact (mk_eq_mk_iff _ _).mpr ⟨hX.invMulIso⟩ }

/-- The identity element of `TensorInvGroup B` is the class of the monoidal unit `𝟙_ B`. -/
theorem one_eq_mk : (1 : TensorInvGroup B) = mk (𝟙_ B) isTensorInvertible_tensorUnit := rfl

/-- The class of the monoidal unit `𝟙_ B` equals `1` in `TensorInvGroup B`. -/
theorem mk_tensorUnit (h : IsTensorInvertible (𝟙_ B)) : mk (𝟙_ B) h = 1 :=
  (mk_eq_mk_iff _ _).mpr ⟨Iso.refl (𝟙_ B)⟩

/-- A class `mk X hX` is trivial in `TensorInvGroup B` iff `X` is isomorphic to `𝟙_ B`. -/
theorem mk_eq_one_iff {X : B} (hX : IsTensorInvertible X) :
    mk X hX = 1 ↔ Nonempty (X ≅ 𝟙_ B) := mk_eq_mk_iff hX isTensorInvertible_tensorUnit

/-- Multiplication in `TensorInvGroup B` corresponds to tensor product on representatives. -/
theorem mk_mul_mk {X Y : B} (hX : IsTensorInvertible X) (hY : IsTensorInvertible Y) :
    mk X hX * mk Y hY = mk (X ⊗ Y) (hX.tensor hY) := rfl

/-- Inversion in `TensorInvGroup B` sends `mk X hX` to the class of `hX.invObj`. -/
theorem inv_mk {X : B} (hX : IsTensorInvertible X) :
    (mk X hX)⁻¹ = mk hX.invObj hX.invObj_isTensorInvertible := rfl

/-- Equality `(mk X hX)⁻¹ = mk Y hY` holds iff `X ⊗ Y` is isomorphic to `𝟙_ B`. -/
theorem inv_mk_eq_mk_iff {X Y : B} (hX : IsTensorInvertible X) (hY : IsTensorInvertible Y) :
    (mk X hX)⁻¹ = mk Y hY ↔ Nonempty (X ⊗ Y ≅ 𝟙_ B) := by
  rw [inv_eq_iff_mul_eq_one, mk_mul_mk, mk_eq_one_iff]
end Basic

/-- Commutative group structure on `TensorInvGroup B` when $\mathcal{B}$ is braided. -/
noncomputable instance instCommGroup {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] : CommGroup (TensorInvGroup B) :=
  { (instGroup : Group (TensorInvGroup B)) with
    mul_comm := fun x y ↦ by
      induction x using ind; induction y using ind
      exact (mk_eq_mk_iff _ _).mpr ⟨BraidedCategory.braiding _ _⟩ }

section Functoriality
variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- Group homomorphism $\mathrm{Inv}(\mathcal{B}) \to \mathrm{Inv}(\mathcal{C})$ induced by a strong
monoidal functor $F : \mathcal{B} \to \mathcal{C}$. -/
def map (F : B ⥤ C) [F.Monoidal] : TensorInvGroup B →* TensorInvGroup C where
  toFun := _root_.Quotient.lift (fun X ↦ mk (F.obj X.1) (X.2.map F))
    (fun _ _ ⟨e⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨F.mapIso e⟩)
  map_one' := (mk_eq_mk_iff _ _).mpr ⟨(Functor.Monoidal.εIso F).symm⟩
  map_mul' x y := by
    induction x using ind; induction y using ind
    exact (mk_eq_mk_iff _ _).mpr ⟨(Functor.Monoidal.μIso F _ _).symm⟩

/-- Definitional unfolding of `TensorInvGroup.map`. -/
theorem map_def (F : B ⥤ C) [F.Monoidal] :
    map F = { toFun := _root_.Quotient.lift (fun X ↦ mk (F.obj X.1) (X.2.map F))
                (fun _ _ ⟨e⟩ ↦ (mk_eq_mk_iff _ _).mpr ⟨F.mapIso e⟩)
              map_one' := (mk_eq_mk_iff _ _).mpr ⟨(Functor.Monoidal.εIso F).symm⟩
              map_mul' := (map F).map_mul' } := rfl

/-- Action of `TensorInvGroup.map F` on a class `mk X hX`. -/
@[simp, grind =] theorem map_mk (F : B ⥤ C) [F.Monoidal] (X : B) (hX : IsTensorInvertible X) :
    map F (mk X hX) = mk (F.obj X) (hX.map F) := rfl

/-- Naturally isomorphic strong monoidal functors induce identical homomorphisms on
`TensorInvGroup`. -/
theorem map_congr {F G : B ⥤ C} [F.Monoidal] [G.Monoidal] (α : F ≅ G) : map F = map G := by
  ext x; induction x using ind with | h X _ => exact (mk_eq_mk_iff _ _).mpr ⟨α.app X⟩

/-- Multiplicative isomorphism $\mathrm{Inv}(\mathcal{B}) \simeq_* \mathrm{Inv}(\mathcal{C})$
induced by a categorical equivalence whose forward functor is strong monoidal. -/
noncomputable def mulEquivOfEquivalence (e : B ≌ C) [e.functor.Monoidal] :
    TensorInvGroup B ≃* TensorInvGroup C :=
  let _ : e.inverse.Monoidal := e.inverseMonoidal
  { toFun := map e.functor, invFun := map e.inverse
    left_inv := fun x ↦ by
      induction x using ind with | h X _ => exact (mk_eq_mk_iff _ _).mpr ⟨e.unitIso.symm.app X⟩
    right_inv := fun y ↦ by
      induction y using ind with | h Y _ => exact (mk_eq_mk_iff _ _).mpr ⟨e.counitIso.app Y⟩
    map_mul' := map_mul (map e.functor) }

/-- Definitional unfolding of `TensorInvGroup.mulEquivOfEquivalence`. -/
theorem mulEquivOfEquivalence_def (e : B ≌ C) [e.functor.Monoidal] :
    mulEquivOfEquivalence e =
      let _ : e.inverse.Monoidal := e.inverseMonoidal
      { toFun := map e.functor, invFun := map e.inverse
        left_inv := (mulEquivOfEquivalence e).left_inv
        right_inv := (mulEquivOfEquivalence e).right_inv
        map_mul' := map_mul (map e.functor) } := rfl

/-- Forward evaluation of `mulEquivOfEquivalence e`. -/
@[simp, grind =]
theorem mulEquivOfEquivalence_apply (e : B ≌ C) [e.functor.Monoidal] (x : TensorInvGroup B) :
    mulEquivOfEquivalence e x = map e.functor x := rfl

/-- Inverse evaluation of `mulEquivOfEquivalence e`. -/
@[simp, grind =]
theorem mulEquivOfEquivalence_symm_apply (e : B ≌ C) [e.functor.Monoidal] (y : TensorInvGroup C) :
    (mulEquivOfEquivalence e).symm y = @map _ _ _ _ _ _ e.inverse e.inverseMonoidal y := rfl
end Functoriality
/-- The identity functor induces the identity homomorphism on `TensorInvGroup B`. -/
@[simp] theorem map_id (B : Type u) [Category.{v} B] [MonoidalCategory B] :
    map (𝟭 B) = MonoidHom.id (TensorInvGroup B) := by ext x; induction x using ind; rfl

/-- `TensorInvGroup.map` respects composition of strong monoidal functors. -/
theorem map_comp {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
    {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D]
    (F : B ⥤ C) [F.Monoidal] (G : C ⥤ D) [G.Monoidal] :
    map (F ⋙ G) = (map G).comp (map F) := by ext x; induction x using ind; rfl
end TensorInvGroup
end TensorInvGroup

section FGModuleCatWitnesses
/-- The category `FGModuleCat ℚ` of finite-dimensional $\mathbb{Q}$-vector spaces has distinct
objects ($\mathbb{Q}$ and $\mathbb{Q}^2$). -/
theorem nontrivial_fgModuleCat_rat : Nontrivial (FGModuleCat.{0} ℚ) := by
  refine ⟨FGModuleCat.of ℚ ℚ, FGModuleCat.of ℚ (ℚ × ℚ), fun h ↦ ?_⟩
  have hrank := LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv (eqToIso h))
  change Module.finrank ℚ ℚ = Module.finrank ℚ (ℚ × ℚ) at hrank
  rw [Module.finrank_prod, Module.finrank_self] at hrank; omega

/-- Positive witness for `CategoryTheory.IsTensorInvertible` on `FGModuleCat ℚ`. -/
theorem isTensorInvertible_unit_fgModuleCat_rat : IsTensorInvertible (𝟙_ (FGModuleCat.{0} ℚ)) :=
  isTensorInvertible_tensorUnit

/-- Negative witness for `CategoryTheory.IsTensorInvertible` on `FGModuleCat ℚ`: the $2$-dimensional
object $\mathbb{Q} \oplus \mathbb{Q}$ is not tensor-invertible by multiplicativity of
`Module.finrank` under tensor products. -/
theorem not_isTensorInvertible_prod_fgModuleCat_rat :
    ¬ IsTensorInvertible (FGModuleCat.of ℚ (ℚ × ℚ) : FGModuleCat.{0} ℚ) := by
  rintro ⟨Y, ⟨e⟩, -⟩
  have hrank := LinearEquiv.finrank_eq (FGModuleCat.isoToLinearEquiv e)
  change Module.finrank ℚ (TensorProduct ℚ (ℚ × ℚ) Y) = Module.finrank ℚ ℚ at hrank
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self] at hrank; omega
end FGModuleCatWitnesses

/-! ### 2. Discrete categorical actions (`MonoidalLeftAction (Discrete G) D`) and `tensorInvRep` -/

namespace MonoidalCategory.MonoidalLeftAction

/-- Trivial left monoidal action of `Discrete G` on a category $\mathcal{D}$, obtained via
`TauCeti.trivialAction` and `Pseudofunctor.monoidalLeftAction`: every element of $G$ acts by
the identity endofunctor with identity unit and associativity comparisons. -/
@[instance_reducible]
def trivialDiscrete (G : Type w) [Group G] (D : Type u) [Category.{v} D] :
    MonoidalLeftAction (Discrete G) D :=
  (TauCeti.trivialAction G (Cat.of D)).monoidalLeftAction

/-- Definitional unfolding of `MonoidalLeftAction.trivialDiscrete`. -/
theorem trivialDiscrete_def (G : Type w) [Group G] (D : Type u) [Category.{v} D] :
    trivialDiscrete G D = (TauCeti.trivialAction G (Cat.of D)).monoidalLeftAction := rfl

/-- Under `trivialDiscrete G D`, every group element acts as the identity functor `𝟭 D`. -/
theorem trivialDiscrete_actionLeft (G : Type w) [Group G] (D : Type u) [Category.{v} D]
    (c : Discrete G) :
    let _ := trivialDiscrete G D
    actionLeft D c = 𝟭 D := rfl

end MonoidalCategory.MonoidalLeftAction

section DiscreteActionCompatibility
open MonoidalLeftAction

/-- Strong monoidal compatibility on a categorical group action
`MonoidalLeftAction (Discrete G) D`: each action endofunctor `actionLeft D ⟨g⟩` is strong monoidal,
and both the unit comparison `actionUnitNatIso (Discrete G) D` and the multiplication comparisons
`actionLeftTensorIso D ⟨g⟩ ⟨h⟩` are monoidal natural isomorphisms. -/
class DiscreteActionMonoidal (G : Type w) [Group G] (D : Type u) [Category.{v} D]
    [MonoidalCategory D] [MonoidalLeftAction (Discrete G) D] where
  /-- Strong monoidal structure on each action endofunctor `actionLeft D ⟨g⟩`. -/
  [functorMonoidal : ∀ g : G, (actionLeft D (Discrete.mk g)).Monoidal]
  /-- Monoidality of the unit comparison `actionLeft D (𝟙_ (Discrete G)) ≅ 𝟭 D`. -/
  [unitIsoMonoidal :
    @NatTrans.IsMonoidal D _ _ D _ _ (actionLeft D (𝟙_ (Discrete G))) (𝟭 D)
      (actionUnitNatIso (Discrete G) D).hom (functorMonoidal 1).toLaxMonoidal inferInstance]
  /-- Monoidality of the multiplication comparisons
  `actionLeft D (⟨g⟩ ⊗ ⟨h⟩) ≅ actionLeft D ⟨h⟩ ⋙ actionLeft D ⟨g⟩`. -/
  [assocIsoMonoidal : ∀ g h : G,
    @NatTrans.IsMonoidal D _ _ D _ _
      (actionLeft D (Discrete.mk g ⊗ Discrete.mk h))
      (actionLeft D (Discrete.mk h) ⋙ actionLeft D (Discrete.mk g))
      (actionLeftTensorIso D (Discrete.mk g) (Discrete.mk h)).hom
      (functorMonoidal (g * h)).toLaxMonoidal
      (@Functor.LaxMonoidal.comp D _ _ D _ _ D _ _
        (actionLeft D (Discrete.mk h)) (actionLeft D (Discrete.mk g))
        (functorMonoidal h).toLaxMonoidal (functorMonoidal g).toLaxMonoidal)]

/-- Instance projection equipping `actionLeft D c` with its strong monoidal structure. -/
instance instFunctorMonoidalOfDiscreteActionMonoidal {G : Type w} [Group G] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] [MonoidalLeftAction (Discrete G) D]
    [h : DiscreteActionMonoidal G D] (c : Discrete G) : (actionLeft D c).Monoidal :=
  h.functorMonoidal c.as

attribute [instance] DiscreteActionMonoidal.unitIsoMonoidal
  DiscreteActionMonoidal.assocIsoMonoidal

/-- The trivial discrete categorical action on any monoidal category is strong monoidal. -/
instance instDiscreteActionMonoidalTrivial (G : Type w) [Group G] (D : Type u) [Category.{v} D]
    [MonoidalCategory D] :
    @DiscreteActionMonoidal G _ D _ _ (MonoidalLeftAction.trivialDiscrete G D) := by
  refine @DiscreteActionMonoidal.mk G _ D _ _ (MonoidalLeftAction.trivialDiscrete G D)
    (fun _ ↦ inferInstanceAs (𝟭 D).Monoidal) ?_ fun _ _ ↦ ?_
  · exact @NatTrans.IsMonoidal.mk D _ _ D _ _ _ _ _
      (inferInstance : (𝟭 D).Monoidal).toLaxMonoidal
      (inferInstance : (𝟭 D).Monoidal).toLaxMonoidal
      (by change 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) = 𝟙 (𝟙_ D); simp)
      (fun X Y ↦ by change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y); simp)
  · exact @NatTrans.IsMonoidal.mk D _ _ D _ _ _ _ _
      (inferInstance : (𝟭 D).Monoidal).toLaxMonoidal
      (@Functor.LaxMonoidal.comp D _ _ D _ _ D _ _ (𝟭 D) (𝟭 D)
        (inferInstance : (𝟭 D).Monoidal).toLaxMonoidal
        (inferInstance : (𝟭 D).Monoidal).toLaxMonoidal)
      (by
        simp only [actionLeftTensorIso_hom_app]
        change 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) = 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D); rfl)
      (fun X Y ↦ by
        simp only [actionLeftTensorIso_hom_app]
        change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ (𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)); simp)

/-- Braided compatibility on a strong monoidal categorical group action
`MonoidalLeftAction (Discrete G) D`: every action endofunctor `actionLeft D ⟨g⟩` preserves the
braiding with respect to its strong monoidal structure from `DiscreteActionMonoidal G D`. -/
class DiscreteActionBraided (G : Type w) [Group G] (D : Type u) [Category.{v} D]
    [MonoidalCategory D] [BraidedCategory D] [MonoidalLeftAction (Discrete G) D]
    [DiscreteActionMonoidal G D] : Prop where
  /-- Braiding preservation for each action endofunctor `actionLeft D ⟨g⟩`. -/
  braided : ∀ (g : G) (X Y : D),
    Functor.LaxMonoidal.μ (actionLeft D (Discrete.mk g)) X Y ≫
      (actionLeft D (Discrete.mk g)).map (β_ X Y).hom =
    (β_ ((actionLeft D (Discrete.mk g)).obj X) ((actionLeft D (Discrete.mk g)).obj Y)).hom ≫
      Functor.LaxMonoidal.μ (actionLeft D (Discrete.mk g)) Y X

/-- Instance projection equipping `actionLeft D c` with its braided strong monoidal structure,
extending `instFunctorMonoidalOfDiscreteActionMonoidal c` without creating a data diamond. -/
instance instFunctorBraidedOfDiscreteActionBraided {G : Type w} [Group G] {D : Type u}
    [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] [MonoidalLeftAction (Discrete G) D]
    [DiscreteActionMonoidal G D] [h : DiscreteActionBraided G D] (c : Discrete G) :
    (actionLeft D c).Braided where
  braided := h.braided c.as

/-- Definitional characterization of `DiscreteActionBraided`. -/
@[simp, grind =] theorem discreteActionBraided_iff (G : Type w) [Group G] (D : Type u)
    [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] [MonoidalLeftAction (Discrete G) D]
    [DiscreteActionMonoidal G D] :
    DiscreteActionBraided G D ↔
      ∀ (g : G) (X Y : D),
        Functor.LaxMonoidal.μ (actionLeft D (Discrete.mk g)) X Y ≫
          (actionLeft D (Discrete.mk g)).map (β_ X Y).hom =
        (β_ ((actionLeft D (Discrete.mk g)).obj X) ((actionLeft D (Discrete.mk g)).obj Y)).hom ≫
          Functor.LaxMonoidal.μ (actionLeft D (Discrete.mk g)) Y X :=
  ⟨fun h ↦ h.braided, fun h ↦ ⟨h⟩⟩

/-- The trivial discrete categorical action on any braided monoidal category is braided. -/
instance instDiscreteActionBraidedTrivial (G : Type w) [Group G] (D : Type u) [Category.{v} D]
    [MonoidalCategory D] [BraidedCategory D] :
    @DiscreteActionBraided G _ D _ _ _ (MonoidalLeftAction.trivialDiscrete G D)
      (instDiscreteActionMonoidalTrivial G D) :=
  @DiscreteActionBraided.mk G _ D _ _ _ (MonoidalLeftAction.trivialDiscrete G D)
    (instDiscreteActionMonoidalTrivial G D)
    (fun _ X Y ↦ (inferInstance : (𝟭 D).Braided).braided X Y)

/-- Preadditive compatibility on a categorical group action `MonoidalLeftAction (Discrete G) D`:
every action endofunctor `actionLeft D ⟨g⟩` is additive. -/
class DiscreteActionAdditive (G : Type w) [Group G] (D : Type u) [Category.{v} D] [Preadditive D]
    [MonoidalLeftAction (Discrete G) D] : Prop where
  /-- Additivity of each action endofunctor `actionLeft D ⟨g⟩`. -/
  [functorAdditive : ∀ g : G, (actionLeft D (Discrete.mk g)).Additive]

/-- Instance projection equipping `actionLeft D c` with its additive functor structure. -/
instance instFunctorAdditiveOfDiscreteActionAdditive {G : Type w} [Group G] {D : Type u}
    [Category.{v} D] [Preadditive D] [MonoidalLeftAction (Discrete G) D]
    [h : DiscreteActionAdditive G D] (c : Discrete G) : (actionLeft D c).Additive :=
  h.functorAdditive c.as

/-- Definitional characterization of `DiscreteActionAdditive`. -/
@[simp, grind =] theorem discreteActionAdditive_iff (G : Type w) [Group G] (D : Type u)
    [Category.{v} D] [Preadditive D] [MonoidalLeftAction (Discrete G) D] :
    DiscreteActionAdditive G D ↔ ∀ g : G, (actionLeft D (Discrete.mk g)).Additive :=
  ⟨fun h ↦ h.functorAdditive, fun h ↦ { functorAdditive := h }⟩

/-- The trivial discrete categorical action on any preadditive category is additive. -/
instance instDiscreteActionAdditiveTrivial (G : Type w) [Group G] (D : Type u) [Category.{v} D]
    [Preadditive D] :
    @DiscreteActionAdditive G _ D _ _ (MonoidalLeftAction.trivialDiscrete G D) :=
  @DiscreteActionAdditive.mk G _ D _ _ (MonoidalLeftAction.trivialDiscrete G D)
    (fun _ ↦ inferInstanceAs (𝟭 D).Additive)

/-- $k$-linear compatibility on an additive categorical group action
`MonoidalLeftAction (Discrete G) D`: every action endofunctor `actionLeft D ⟨g⟩` is $k$-linear
(additive via `DiscreteActionAdditive G D` and $k$-homogeneous on morphisms). -/
class DiscreteActionLinear (k : Type*) [Semiring k] (G : Type w) [Group G] (D : Type u)
    [Category.{v} D] [Preadditive D] [CategoryTheory.Linear k D]
    [MonoidalLeftAction (Discrete G) D] [DiscreteActionAdditive G D] : Prop where
  /-- $k$-linearity of each action endofunctor `actionLeft D ⟨g⟩`. -/
  [functorLinear : ∀ g : G, (actionLeft D (Discrete.mk g)).Linear k]

/-- Instance projection equipping `actionLeft D c` with its $k$-linear functor structure. -/
instance instFunctorLinearOfDiscreteActionLinear {k : Type*} [Semiring k] {G : Type w} [Group G]
    {D : Type u} [Category.{v} D] [Preadditive D] [CategoryTheory.Linear k D]
    [MonoidalLeftAction (Discrete G) D] [DiscreteActionAdditive G D]
    [h : DiscreteActionLinear k G D] (c : Discrete G) :
    (actionLeft D c).Linear k :=
  h.functorLinear c.as

/-- Definitional characterization of `DiscreteActionLinear`. -/
@[simp, grind =] theorem discreteActionLinear_iff (k : Type*) [Semiring k] (G : Type w) [Group G]
    (D : Type u) [Category.{v} D] [Preadditive D] [CategoryTheory.Linear k D]
    [MonoidalLeftAction (Discrete G) D] [DiscreteActionAdditive G D] :
    DiscreteActionLinear k G D ↔ ∀ g : G, (actionLeft D (Discrete.mk g)).Linear k :=
  ⟨fun h ↦ h.functorLinear, fun h ↦ { functorLinear := h }⟩

/-- The trivial discrete categorical action on any $k$-linear preadditive category is $k$-linear. -/
instance instDiscreteActionLinearTrivial (k : Type*) [Semiring k] (G : Type w) [Group G]
    (D : Type u) [Category.{v} D] [Preadditive D] [CategoryTheory.Linear k D] :
    @DiscreteActionLinear k _ G _ D _ _ _ (MonoidalLeftAction.trivialDiscrete G D)
      (instDiscreteActionAdditiveTrivial G D) :=
  @DiscreteActionLinear.mk k _ G _ D _ _ _ (MonoidalLeftAction.trivialDiscrete G D)
    (instDiscreteActionAdditiveTrivial G D) (fun _ ↦ inferInstanceAs ((𝟭 D).Linear k))

end DiscreteActionCompatibility

section InducedTensorInvAction
open MonoidalLeftAction

/-- Covariant group homomorphism $G \to \mathrm{Aut}(\mathrm{Inv}(\mathcal{B}))$ induced on
isomorphism classes of tensor-invertible objects by a strong monoidal left action of `Discrete G`
on $\mathcal{B}$. -/
def tensorInvMulAutHom (G : Type w) [Group G] (B : Type u) [Category.{v} B] [MonoidalCategory B]
    [MonoidalLeftAction (Discrete G) B] [DiscreteActionMonoidal G B] :
    G →* MulAut (TensorInvGroup B) where
  toFun g :=
    { toFun := TensorInvGroup.map (actionLeft B (Discrete.mk g))
      invFun := TensorInvGroup.map (actionLeft B (Discrete.mk g⁻¹))
      left_inv := fun x ↦ by
        have hcomp : (TensorInvGroup.map (actionLeft B (Discrete.mk g⁻¹))).comp
            (TensorInvGroup.map (actionLeft B (Discrete.mk g))) =
            MonoidHom.id (TensorInvGroup B) := by
          rw [← TensorInvGroup.map_comp,
            ← TensorInvGroup.map_congr (actionLeftTensorIso B (Discrete.mk g⁻¹) (Discrete.mk g)),
            TensorInvGroup.map_congr
              ((curriedAction (Discrete G) B).mapIso
                (Discrete.eqToIso (inv_mul_cancel g) :
                  Discrete.mk g⁻¹ ⊗ Discrete.mk g ≅ 𝟙_ (Discrete G))),
            TensorInvGroup.map_congr (actionUnitNatIso (Discrete G) B),
            TensorInvGroup.map_id]
        exact DFunLike.congr_fun hcomp x
      right_inv := fun x ↦ by
        have hcomp : (TensorInvGroup.map (actionLeft B (Discrete.mk g))).comp
            (TensorInvGroup.map (actionLeft B (Discrete.mk g⁻¹))) =
            MonoidHom.id (TensorInvGroup B) := by
          rw [← TensorInvGroup.map_comp,
            ← TensorInvGroup.map_congr (actionLeftTensorIso B (Discrete.mk g) (Discrete.mk g⁻¹)),
            TensorInvGroup.map_congr
              ((curriedAction (Discrete G) B).mapIso
                (Discrete.eqToIso (mul_inv_cancel g) :
                  Discrete.mk g ⊗ Discrete.mk g⁻¹ ≅ 𝟙_ (Discrete G))),
            TensorInvGroup.map_congr (actionUnitNatIso (Discrete G) B),
            TensorInvGroup.map_id]
        exact DFunLike.congr_fun hcomp x
      map_mul' := map_mul (TensorInvGroup.map (actionLeft B (Discrete.mk g))) }
  map_one' := by
    ext x
    have h1 : TensorInvGroup.map (actionLeft B (𝟙_ (Discrete G))) =
        MonoidHom.id (TensorInvGroup B) := by
      rw [TensorInvGroup.map_congr (actionUnitNatIso (Discrete G) B), TensorInvGroup.map_id]
    exact DFunLike.congr_fun h1 x
  map_mul' g h := by
    ext x
    have hgh : TensorInvGroup.map (actionLeft B (Discrete.mk g ⊗ Discrete.mk h)) =
        (TensorInvGroup.map (actionLeft B (Discrete.mk g))).comp
          (TensorInvGroup.map (actionLeft B (Discrete.mk h))) := by
      rw [← TensorInvGroup.map_comp,
        TensorInvGroup.map_congr (actionLeftTensorIso B (Discrete.mk g) (Discrete.mk h))]
    exact DFunLike.congr_fun hgh x

/-- Definitional unfolding of `tensorInvMulAutHom`. -/
theorem tensorInvMulAutHom_def (G : Type w) [Group G] (B : Type u) [Category.{v} B]
    [MonoidalCategory B] [MonoidalLeftAction (Discrete G) B] [DiscreteActionMonoidal G B] :
    tensorInvMulAutHom G B =
      { toFun := fun g ↦
          { toFun := TensorInvGroup.map (actionLeft B (Discrete.mk g))
            invFun := TensorInvGroup.map (actionLeft B (Discrete.mk g⁻¹))
            left_inv := (tensorInvMulAutHom G B g).left_inv
            right_inv := (tensorInvMulAutHom G B g).right_inv
            map_mul' := map_mul (TensorInvGroup.map (actionLeft B (Discrete.mk g))) }
        map_one' := (tensorInvMulAutHom G B).map_one'
        map_mul' := (tensorInvMulAutHom G B).map_mul' } := rfl

/-- Forward evaluation of the automorphism `tensorInvMulAutHom G B g`. -/
@[simp, grind =]
theorem tensorInvMulAutHom_apply (G : Type w) [Group G] (B : Type u) [Category.{v} B]
    [MonoidalCategory B] [MonoidalLeftAction (Discrete G) B] [DiscreteActionMonoidal G B] (g : G)
    (x : TensorInvGroup B) :
    tensorInvMulAutHom G B g x = TensorInvGroup.map (actionLeft B (Discrete.mk g)) x := rfl

/-- Inverse evaluation of the automorphism `tensorInvMulAutHom G B g`. -/
@[simp, grind =]
theorem tensorInvMulAutHom_symm_apply (G : Type w) [Group G] (B : Type u) [Category.{v} B]
    [MonoidalCategory B] [MonoidalLeftAction (Discrete G) B] [DiscreteActionMonoidal G B] (g : G)
    (x : TensorInvGroup B) :
    (tensorInvMulAutHom G B g).symm x =
      TensorInvGroup.map (actionLeft B (Discrete.mk g⁻¹)) x := rfl

/-- The trivial discrete categorical action induces the trivial automorphism on
`TensorInvGroup B`. -/
@[simp] theorem tensorInvMulAutHom_trivial (G : Type w) [Group G] (B : Type u) [Category.{v} B]
    [MonoidalCategory B] (g : G) :
    let _ := MonoidalLeftAction.trivialDiscrete G B
    tensorInvMulAutHom G B g = MulEquiv.refl (TensorInvGroup B) := by
  let _ := MonoidalLeftAction.trivialDiscrete G B
  ext x; induction x using TensorInvGroup.ind; rfl

end InducedTensorInvAction

section TensorInvRep
variable (G : Type) [Group G] (B : Type u) [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B] [Small.{0} (TensorInvGroup B)] [MonoidalLeftAction (Discrete G) B]
  [DiscreteActionMonoidal G B]

/-- Small $\mathbb{Z}[G]$-representation on `Additive (Shrink.{0} (TensorInvGroup B))` induced by a
strong monoidal left action of `Discrete G` on a braided monoidal category $\mathcal{B}$. -/
noncomputable def tensorInvRep : Rep ℤ G :=
  let e : Shrink.{0} (TensorInvGroup B) ≃* TensorInvGroup B := Shrink.mulEquiv
  Rep.of { toFun := fun g ↦ (MulEquiv.toAdditive
             (e.trans ((tensorInvMulAutHom G B g).trans e.symm))).toAddMonoidHom.toIntLinearMap
           map_one' := by ext x; simp [e], map_mul' := fun g h ↦ by ext x; simp [e] }

/-- Definitional unfolding of `tensorInvRep`. -/
theorem tensorInvRep_def :
    tensorInvRep G B =
      let e : Shrink.{0} (TensorInvGroup B) ≃* TensorInvGroup B := Shrink.mulEquiv
      Rep.of { toFun := fun g ↦ (MulEquiv.toAdditive
                 (e.trans ((tensorInvMulAutHom G B g).trans e.symm))).toAddMonoidHom.toIntLinearMap
               map_one' := by ext x; simp [e], map_mul' := fun g h ↦ by ext x; simp [e] } := rfl

/-- Evaluation of the group action in `tensorInvRep G B`. -/
@[simp, grind =] theorem tensorInvRep_ρ_apply (g : G)
    (x : Additive (Shrink.{0} (TensorInvGroup B))) :
    (tensorInvRep G B).ρ g x =
      Additive.ofMul ((Shrink.mulEquiv (α := TensorInvGroup B)).symm
        (tensorInvMulAutHom G B g (Shrink.mulEquiv (Additive.toMul x)))) := rfl

end TensorInvRep

/-! ### 3. Shapiro vanishing and cyclic $H^3 / H^4(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times)$ -/

section ShapiroRegularPerm
variable (G A : Type) [Group G] [AddCommGroup A]

/-- Regular left-translation $\mathbb{Z}[G]$-module on $G \to A$ given by
$(g \cdot f)(x) = f(g^{-1} x)$ for any group $G$ and abelian group $A$. -/
def regularPermRep : Rep ℤ G :=
  Rep.of { toFun := fun g ↦ { toFun := fun (f : G → A) x ↦ f (g⁻¹ * x), map_add' := fun _ _ ↦ rfl
                              map_smul' := fun _ _ ↦ rfl }
           map_one' := by ext f x; simp, map_mul' := fun g h ↦ by ext f x; simp [_root_.mul_assoc] }

/-- Definitional unfolding of `regularPermRep`. -/
theorem regularPermRep_def :
    regularPermRep G A =
      Rep.of { toFun := fun g ↦ { toFun := fun (f : G → A) x ↦ f (g⁻¹ * x)
                                  map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
               map_one' := by ext f x; simp
               map_mul' := fun g h ↦ by ext f x; simp [_root_.mul_assoc] } := rfl

/-- Evaluation of the left-translation action in `regularPermRep G A`. -/
@[simp, grind =] theorem regularPermRep_ρ_apply (g : G) (f : G → A) (x : G) :
    (regularPermRep G A).ρ g f x = f (g⁻¹ * x) := rfl

private noncomputable def regularPermIsoCoind :
    regularPermRep G A ≅ Rep.coind (⊥ : Subgroup G).subtype (Rep.trivial ℤ (⊥ : Subgroup G) A) :=
  Rep.mkIso <| Representation.Equiv.mk
    { toFun := fun f ↦ ⟨fun h ↦ f h⁻¹,
        fun g h ↦ by obtain rfl : g = 1 := Subsingleton.elim g 1; simp⟩
      invFun := fun f h ↦ f.1 h⁻¹, left_inv := fun f ↦ funext fun h ↦ by simp
      right_inv := fun f ↦ Subtype.ext <| funext fun h ↦ by simp
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun g ↦ by ext f h; change f (g⁻¹ * h⁻¹) = f ((h * g)⁻¹); rw [mul_inv_rev]

/-- **Shapiro vanishing for regular permutation modules**: for every group $G$, abelian group $A$,
and degree $n \ge 0$, $H^{n+1}(G, A^G)$ is a zero object in `ModuleCat ℤ`. -/
theorem isZero_groupCohomology_succ_regularPermRep (n : ℕ) :
    Limits.IsZero (groupCohomology (regularPermRep G A) (n + 1)) :=
  (isZero_groupCohomology_succ_of_subsingleton (Rep.trivial ℤ (⊥ : Subgroup G) A) n).of_iso
    (((_root_.groupCohomology.functor ℤ G (n + 1)).mapIso (regularPermIsoCoind G A)) ≪≫
      _root_.groupCohomology.coindIso (Rep.trivial ℤ (⊥ : Subgroup G) A) (n + 1))

/-- Degree-$2$ Shapiro vanishing specialization: $H^2(G, A^G)$ is a subsingleton. -/
theorem subsingleton_H2_regularPermRep : Subsingleton (groupCohomology (regularPermRep G A) 2) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_groupCohomology_succ_regularPermRep G A 1)

/-- Degree-$3$ Shapiro vanishing specialization: $H^3(G, A^G)$ is a subsingleton. -/
theorem subsingleton_H3_regularPermRep : Subsingleton (groupCohomology (regularPermRep G A) 3) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_groupCohomology_succ_regularPermRep G A 2)
end ShapiroRegularPerm

section CyclicComplexUnitsCohomology
/-- Trivial $\mathbb{Z}[G]$-module structure on $\mathrm{Additive}(\mathbb{C}^\times)$. -/
noncomputable abbrev complexUnitsTrivRep (G : Type) [Group G] : Rep ℤ G :=
  Rep.trivial ℤ G (Additive ℂˣ)

variable (N : ℕ) [NeZero N]

/-- Every element of `Multiplicative (ZMod N)` ($N \ge 1$) lies in the cyclic subgroup generated by
`Multiplicative.ofAdd 1`. -/
theorem zpowers_gen_zmod (x : Multiplicative (ZMod N)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod N)) := by
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (1 : ZMod N) ^ ((Multiplicative.toAdd x).val : ℤ) = x
  rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- On `complexUnitsTrivRep (Multiplicative (ZMod N))`, the group norm endomorphism acts by scalar
multiplication by $N$. -/
theorem norm_complexUnitsTrivRep_apply (u : Additive ℂˣ) :
    (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap u = N • u := by
  have hsum : (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap u =
      ∑ _g : Multiplicative (ZMod N), u := by
    change (∑ g : Multiplicative (ZMod N),
      Representation.trivial ℤ (Multiplicative (ZMod N)) (Additive ℂˣ) g) u = _
    rw [LinearMap.sum_apply]; rfl
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]

/-- **Cyclic $H^4$ vanishing over $\mathbb{C}^\times$**: for every $N \ge 1$,
$H^4(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times) = 0$ by $N$-divisibility of $\mathbb{C}^\times$. -/
theorem isZero_H4_cyclic_complexUnits :
    Limits.IsZero (groupCohomology (complexUnitsTrivRep (Multiplicative (ZMod N))) 4) := by
  let A := complexUnitsTrivRep (Multiplicative (ZMod N))
  let g : Multiplicative (ZMod N) := Multiplicative.ofAdd 1
  have hg := zpowers_gen_zmod N
  have hsurj : Function.Surjective
      (Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg 4 (by decide)).hom := by
    let S := Rep.FiniteCyclicGroup.normHomCompSub A g
    let isoE := Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg 4 (by decide)
    have hepi : Epi (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ isoE.inv) :=
      epi_comp' inferInstance (epi_comp' inferInstance inferInstance)
    exact (ModuleCat.epi_iff_surjective _).mp hepi
  rw [Limits.IsZero.iff_id_eq_zero]; ext x; obtain ⟨y, rfl⟩ := hsurj x
  change Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg 4 (by decide) y = 0
  rw [Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff]
  let yAdd : Additive ℂˣ := y.1; let u : ℂˣ := Additive.toMul yAdd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (Nat.pos_of_ne_zero (NeZero.ne N))
  let zu : ℂˣ := Units.mk0 z fun h0 ↦ u.ne_zero (by rw [← hz, h0, zero_pow (NeZero.ne N)])
  refine ⟨Additive.ofMul zu, (norm_complexUnitsTrivRep_apply N _).trans ?_⟩
  change N • Additive.ofMul zu = yAdd
  rw [← ofMul_pow, show zu ^ N = u from Units.ext hz, ofMul_toMul]

/-- Subsingleton specialization of `CategoryTheory.isZero_H4_cyclic_complexUnits`. -/
theorem subsingleton_H4_cyclic_complexUnits :
    Subsingleton (groupCohomology (complexUnitsTrivRep (Multiplicative (ZMod N))) 4) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_H4_cyclic_complexUnits N)

/-- Additive group homomorphism $\mathbb{Z}/N\mathbb{Z} \to \ker(N_{\mathbb{Z}/N\mathbb{Z}})$ into
the norm kernel of $\mathrm{Additive}(\mathbb{C}^\times)$ sending $a \bmod N$ to
$e^{2\pi i a / N}$. -/
noncomputable def zmodToKerNormComplexUnits :
    ZMod N →+
      LinearMap.ker (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap :=
  let hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  let ζu : ℂˣ := hζ.toRootsOfUnity
  have hN0 : N • Additive.ofMul ζu = 0 := by
    rw [← ofMul_pow, (mem_rootsOfUnity N ζu).mp hζ.toRootsOfUnity.2, ofMul_one]
  let ζker : LinearMap.ker
      (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap :=
    ⟨Additive.ofMul ζu, LinearMap.mem_ker.mpr ((norm_complexUnitsTrivRep_apply N _).trans hN0)⟩
  { toFun := fun a ↦ a.val • ζker, map_zero' := by simp
    map_add' := fun a b ↦ Subtype.ext <| by
      change ((a + b).val : ℕ) • Additive.ofMul ζu =
        a.val • Additive.ofMul ζu + b.val • Additive.ofMul ζu
      rw [ZMod.val_add, ← add_nsmul]; conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) N]
      rw [add_nsmul, mul_nsmul, hN0, nsmul_zero, zero_add] }

/-- Bijectivity of `zmodToKerNormComplexUnits N` for every $N \ge 1$. -/
theorem zmodToKerNormComplexUnits_bijective : Function.Bijective (zmodToKerNormComplexUnits N) := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  let ζu : ℂˣ := hζ.toRootsOfUnity
  have hN0 : N • Additive.ofMul ζu = 0 := by
    rw [← ofMul_pow, (mem_rootsOfUnity N ζu).mp hζ.toRootsOfUnity.2, ofMul_one]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_, fun x ↦ ?_⟩
  · have hv : a.val • Additive.ofMul ζu = 0 := congrArg Subtype.val ha
    rw [← ofMul_pow] at hv
    have hpow : ζ ^ a.val = 1 := congrArg (fun u : ℂˣ ↦ (u : ℂ)) (Additive.ofMul.injective hv)
    exact (ZMod.val_eq_zero a).mp
      (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one a.val hpow) a.val_lt)
  · let xAdd : Additive ℂˣ := x.1; let ux : ℂˣ := Additive.toMul xAdd
    have huxN : (ux : ℂ) ^ N = 1 := by
      have hx : (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap x.1 =
          0 := LinearMap.mem_ker.mp x.2
      rw [norm_complexUnitsTrivRep_apply N x.1] at hx
      have htm := congrArg (Additive.toMul (α := ℂˣ)) (hx : N • xAdd = 0)
      rw [toMul_nsmul, toMul_zero] at htm; exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) htm
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one huxN
    refine ⟨(j : ZMod N), Subtype.ext ?_⟩
    change ((j : ZMod N).val : ℕ) • Additive.ofMul ζu = xAdd; rw [ZMod.val_natCast]
    have hmod : (j % N) • Additive.ofMul ζu = j • Additive.ofMul ζu := by
      conv_rhs => rw [← Nat.div_add_mod j N]
      rw [add_nsmul, mul_nsmul, hN0, nsmul_zero, zero_add]
    rw [hmod, ← ofMul_pow, show ζu ^ j = ux from Units.ext hj]; exact ofMul_toMul xAdd

/-- Canonical additive isomorphism between $\mathbb{Z}/N\mathbb{Z}$ and the $N$-torsion norm kernel
of $\mathrm{Additive}(\mathbb{C}^\times)$ via $a \mapsto e^{2\pi i a / N}$. -/
noncomputable def zmodEquivKerNormComplexUnits :
    ZMod N ≃+
      LinearMap.ker (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap :=
  AddEquiv.ofBijective (zmodToKerNormComplexUnits N) (zmodToKerNormComplexUnits_bijective N)

/-- Definitional unfolding of `zmodEquivKerNormComplexUnits`. -/
theorem zmodEquivKerNormComplexUnits_def :
    zmodEquivKerNormComplexUnits N =
      AddEquiv.ofBijective (zmodToKerNormComplexUnits N)
        (zmodToKerNormComplexUnits_bijective N) := rfl

/-- Complex value of `zmodEquivKerNormComplexUnits N a` as a power of $e^{2\pi i / N}$. -/
@[simp, grind =] theorem zmodEquivKerNormComplexUnits_coe_apply (a : ZMod N) :
    ((Additive.toMul ((zmodEquivKerNormComplexUnits N a).1 : Additive ℂˣ) : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / N) ^ a.val := by
  let ζu : ℂˣ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).toRootsOfUnity
  change ((Additive.toMul (a.val • Additive.ofMul ζu) : ℂˣ) : ℂ) = _
  rw [toMul_nsmul, Units.val_pow_eq_pow_val]; rfl

/-- Inverse characterization of `zmodEquivKerNormComplexUnits N`. -/
@[simp] theorem zmodEquivKerNormComplexUnits_symm_apply_eq_iff
    (x : LinearMap.ker (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap)
    (a : ZMod N) :
    (zmodEquivKerNormComplexUnits N).symm x = a ↔ x = zmodEquivKerNormComplexUnits N a :=
  (zmodEquivKerNormComplexUnits N).toEquiv.symm_apply_eq

/-- In odd degree $3$, the periodic cyclic cohomology projection `groupCohomologyπOdd` from the norm
kernel onto $H^3(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times)$ is bijective. -/
theorem groupCohomologyπOdd_complexUnits_bijective :
    Function.Bijective
      (Rep.FiniteCyclicGroup.groupCohomologyπOdd
        (complexUnitsTrivRep (Multiplicative (ZMod N)))
        (Multiplicative.ofAdd 1) (zpowers_gen_zmod N) 3 (by decide)).hom.toAddMonoidHom := by
  let A := complexUnitsTrivRep (Multiplicative (ZMod N))
  let g : Multiplicative (ZMod N) := Multiplicative.ofAdd 1
  let πOdd := Rep.FiniteCyclicGroup.groupCohomologyπOdd A g (zpowers_gen_zmod N) 3 (by decide)
  have hEpi : Epi πOdd := by
    let S := Rep.FiniteCyclicGroup.subCompNormHom A g
    let isoO := Rep.FiniteCyclicGroup.groupCohomologyIsoOdd A g (zpowers_gen_zmod N) 3 (by decide)
    exact (epi_comp' inferInstance (epi_comp' inferInstance inferInstance) :
      Epi (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ isoO.inv))
  refine ⟨fun x₁ x₂ h12 ↦ ?_, (ModuleCat.epi_iff_surjective πOdd).mp hEpi⟩
  change πOdd x₁ = πOdd x₂ at h12
  rcases (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_iff _ _ _ _ _ _ _).mp h12 with ⟨w, hw⟩
  have hw0 : (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap w = 0 := by
    change (Representation.trivial ℤ (Multiplicative (ZMod N)) (Additive ℂˣ) g) w - w = 0; simp
  rw [hw0] at hw; exact Subtype.ext (sub_eq_zero.mp hw.symm)

/-- **Cyclic $H^3$ evaluation over $\mathbb{C}^\times$**: canonical additive isomorphism
$H^3(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times) \simeq_+ \mathbb{Z}/N\mathbb{Z}$ for $N \ge 1$. -/
noncomputable def h3CyclicComplexUnitsEquivZMod :
    groupCohomology (complexUnitsTrivRep (Multiplicative (ZMod N))) 3 ≃+ ZMod N :=
  (AddEquiv.ofBijective
    (Rep.FiniteCyclicGroup.groupCohomologyπOdd
      (complexUnitsTrivRep (Multiplicative (ZMod N)))
      (Multiplicative.ofAdd 1) (zpowers_gen_zmod N) 3 (by decide)).hom.toAddMonoidHom
    (groupCohomologyπOdd_complexUnits_bijective N)).symm.trans
    (zmodEquivKerNormComplexUnits N).symm

/-- Definitional unfolding of `h3CyclicComplexUnitsEquivZMod`. -/
theorem h3CyclicComplexUnitsEquivZMod_def :
    h3CyclicComplexUnitsEquivZMod N =
      (AddEquiv.ofBijective
        (Rep.FiniteCyclicGroup.groupCohomologyπOdd
          (complexUnitsTrivRep (Multiplicative (ZMod N)))
          (Multiplicative.ofAdd 1) (zpowers_gen_zmod N) 3 (by decide)).hom.toAddMonoidHom
        (groupCohomologyπOdd_complexUnits_bijective N)).symm.trans
        (zmodEquivKerNormComplexUnits N).symm := rfl

/-- Inverse evaluation of `h3CyclicComplexUnitsEquivZMod N` via `groupCohomologyπOdd`. -/
@[simp, grind =] theorem h3CyclicComplexUnitsEquivZMod_symm_apply (a : ZMod N) :
    (h3CyclicComplexUnitsEquivZMod N).symm a =
      (Rep.FiniteCyclicGroup.groupCohomologyπOdd (complexUnitsTrivRep (Multiplicative (ZMod N)))
        (Multiplicative.ofAdd 1) (zpowers_gen_zmod N) 3 (by decide)).hom
        (zmodEquivKerNormComplexUnits N a) := rfl

/-- Evaluating `h3CyclicComplexUnitsEquivZMod N` on the cohomology class of a norm-kernel
element. -/
theorem h3CyclicComplexUnitsEquivZMod_apply_πOdd
    (x : LinearMap.ker (complexUnitsTrivRep (Multiplicative (ZMod N))).norm.asHom.hom.toLinearMap) :
    h3CyclicComplexUnitsEquivZMod N
      ((Rep.FiniteCyclicGroup.groupCohomologyπOdd (complexUnitsTrivRep (Multiplicative (ZMod N)))
        (Multiplicative.ofAdd 1) (zpowers_gen_zmod N) 3 (by decide)).hom x) =
      (zmodEquivKerNormComplexUnits N).symm x := by
  apply (h3CyclicComplexUnitsEquivZMod N).symm.injective
  rw [AddEquiv.symm_apply_apply, h3CyclicComplexUnitsEquivZMod_symm_apply,
    AddEquiv.apply_symm_apply]

/-- Exact cardinality $|H^3(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times)| = N$ for every $N \ge 1$. -/
@[simp] theorem natCard_H3_cyclic_complexUnits :
    Nat.card (groupCohomology (complexUnitsTrivRep (Multiplicative (ZMod N))) 3) = N := by
  rw [Nat.card_congr (h3CyclicComplexUnitsEquivZMod N).toEquiv, Nat.card_zmod]

/-- For every $N \ge 2$, $H^3(\mathbb{Z}/N\mathbb{Z}, \mathbb{C}^\times)$ is nontrivial. -/
theorem nontrivial_H3_cyclic_complexUnits (hN : 2 ≤ N) :
    Nontrivial (groupCohomology (complexUnitsTrivRep (Multiplicative (ZMod N))) 3) := by
  have : Fact (1 < N) := ⟨by omega⟩
  exact (h3CyclicComplexUnitsEquivZMod N).toEquiv.nontrivial
end CyclicComplexUnitsCohomology
end CategoryTheory
