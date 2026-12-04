module

public import PaperLib.Algebra.Lie.Coalgebra
public import Mathlib.LinearAlgebra.Contraction

/-!
# Corepresentations of Lie Coalgebras, Compatible Pencils, Semi-Direct Coproducts, and Duality

This module develops corepresentations of Lie coalgebras over a commutative ring `R`: the swap
equivalence on the first two factors of a threefold tensor product
(`PaperLib.TensorProduct.swapFirstTwo`), explicit cobracket and corepresentation predicates
(`PaperLib.LieCoalgebra.IsLieCobracket`, `PaperLib.LieCoalgebra.IsCorepFor`,
`PaperLib.LieCoalgebra.IsCorepresentation`) and morphisms (`PaperLib.LieCoalgebra.IsCorepHomFor`,
`PaperLib.LieCoalgebra.IsCorepHom`), compatible linear pencils of Lie cobrackets and
corepresentations (`PaperLib.LieCoalgebra.AreCompatibleCobrackets`,
`PaperLib.LieCoalgebra.isLieCobracket_pencil_iff`, `PaperLib.LieCoalgebra.AreCompatibleCoreps`,
`PaperLib.LieCoalgebra.isCorepFor_pencil_iff`), the semi-direct coproduct Lie coalgebra on `C × V`
and `PaperLib.LieCoalgebra.SemidirectCoprod C V` (`PaperLib.LieCoalgebra.semidirectCobracket`,
`PaperLib.LieCoalgebra.isLieCobracket_semidirectCobracket_iff`), duality between corepresentations
and representations (`PaperLib.LieCoalgebra.dualActionMap`, `PaperLib.LieCoalgebra.dualRepOfCorep`,
`PaperLib.LieCoalgebra.transposeCobracket`, `PaperLib.LieCoalgebra.transposeCorep`), and
`[Nontrivial R]` positive and negative witnesses on `LieCoalgebra.AffineLineDual R`.

## Main declarations

* `PaperLib.TensorProduct.swapFirstTwo`: linear equivalence on `C ⊗[R] (C ⊗[R] V)` swapping
  `a ⊗ₜ (b ⊗ₜ v)` to `b ⊗ₜ (a ⊗ₜ v)`.
* `PaperLib.LieCoalgebra.IsLieCobracket`, `PaperLib.LieCoalgebra.lieCoalgebraOfIsLieCobracket`:
  predicate and instance constructor for an explicit Lie cobracket `δ : C →ₗ[R] C ⊗[R] C`.
* `PaperLib.LieCoalgebra.IsCorepFor`, `PaperLib.LieCoalgebra.IsCorepresentation`,
  `PaperLib.LieCoalgebra.IsCorepHomFor`, `PaperLib.LieCoalgebra.IsCorepHom`: corepresentation and
  morphism predicates.
* `PaperLib.LieCoalgebra.AreCompatibleCobrackets`,
  `PaperLib.LieCoalgebra.isLieCobracket_pencil_iff`, `PaperLib.LieCoalgebra.AreCompatibleCoreps`,
  `PaperLib.LieCoalgebra.isCorepFor_pencil_iff`: linear pencils of compatible Lie cobrackets and
  corepresentations over an arbitrary commutative ring `R`.
* `PaperLib.LieCoalgebra.semidirectCobracket`,
  `PaperLib.LieCoalgebra.isLieCobracket_semidirectCobracket_iff`,
  `PaperLib.LieCoalgebra.SemidirectCoprod`: semi-direct coproduct Lie coalgebra `C ⊕ V`.
* `PaperLib.LieCoalgebra.dualActionMap`, `PaperLib.LieCoalgebra.dualRepOfCorep`,
  `PaperLib.LieCoalgebra.isCorepresentation_iff_dualActionMap_lie`,
  `PaperLib.LieCoalgebra.transposeCobracket`, `PaperLib.LieCoalgebra.transposeCorep`: duality
  between Lie coalgebra corepresentations and Lie algebra representations.
* `PaperLib.LieCoalgebra.AffineLineDual.dilationCorep`,
  `PaperLib.LieCoalgebra.AffineLineDual.translationMap`: nontrivial positive and negative
  corepresentation witnesses on `AffineLineDual R`.
-/

public section

namespace PaperLib

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w v' w'

open scoped TensorProduct

/-! ### 1. Threefold tensor swap on the first two factors -/

namespace TensorProduct

section SwapFirstTwo

variable (R : Type u) (C : Type v) (V : Type w) [CommSemiring R]
  [AddCommMonoid C] [Module R C] [AddCommMonoid V] [Module R V]

/-- The `R`-linear involution on `C ⊗[R] (C ⊗[R] V)` swapping the first two tensor factors,
sending `a ⊗ₜ (b ⊗ₜ v) ↦ b ⊗ₜ (a ⊗ₜ v)`. -/
def swapFirstTwo : C ⊗[R] (C ⊗[R] V) ≃ₗ[R] C ⊗[R] (C ⊗[R] V) :=
  (TensorProduct.assoc R C C V).symm ≪≫ₗ
    (TensorProduct.comm R C C).rTensor V ≪≫ₗ
    TensorProduct.assoc R C C V

variable {R C V}

theorem swapFirstTwo_def :
    swapFirstTwo R C V =
      (TensorProduct.assoc R C C V).symm ≪≫ₗ
        (TensorProduct.comm R C C).rTensor V ≪≫ₗ
        TensorProduct.assoc R C C V := by rfl

@[simp, grind =] theorem swapFirstTwo_tmul (a b : C) (v : V) :
    swapFirstTwo R C V (a ⊗ₜ[R] (b ⊗ₜ[R] v)) = b ⊗ₜ[R] (a ⊗ₜ[R] v) := by rfl

/-- `TensorProduct.swapFirstTwo` is an involution on `C ⊗[R] (C ⊗[R] V)`. -/
@[simp] theorem swapFirstTwo_swapFirstTwo (t : C ⊗[R] (C ⊗[R] V)) :
    swapFirstTwo R C V (swapFirstTwo R C V t) = t := by
  have h : (swapFirstTwo R C V ≪≫ₗ swapFirstTwo R C V).toLinearMap = LinearMap.id :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  exact congr($h t)

/-- `TensorProduct.swapFirstTwo` is self-inverse as a `LinearEquiv`. -/
@[simp] theorem swapFirstTwo_symm : (swapFirstTwo R C V).symm = swapFirstTwo R C V :=
  LinearEquiv.ext fun t ↦ (swapFirstTwo R C V).injective (by simp)

/-- Applying `(TensorProduct.assoc R C C V).symm` after `swapFirstTwo` swaps the left pair via
`(TensorProduct.comm R C C).toLinearMap.rTensor V`. -/
theorem assoc_symm_swapFirstTwo (t : C ⊗[R] (C ⊗[R] V)) :
    (TensorProduct.assoc R C C V).symm (swapFirstTwo R C V t) =
      (TensorProduct.comm R C C).toLinearMap.rTensor V
        ((TensorProduct.assoc R C C V).symm t) := by
  have h : (TensorProduct.assoc R C C V).symm.toLinearMap ∘ₗ (swapFirstTwo R C V).toLinearMap =
      (TensorProduct.comm R C C).toLinearMap.rTensor V ∘ₗ
        (TensorProduct.assoc R C C V).symm.toLinearMap :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  exact congr($h t)

/-- Naturality of `TensorProduct.swapFirstTwo` under `TensorProduct.map f (TensorProduct.map f g)`.
-/
theorem swapFirstTwo_map {C' : Type v'} {V' : Type w'} [AddCommMonoid C'] [Module R C']
    [AddCommMonoid V'] [Module R V'] (f : C →ₗ[R] C') (g : V →ₗ[R] V')
    (t : C ⊗[R] (C ⊗[R] V)) :
    swapFirstTwo R C' V' (TensorProduct.map f (TensorProduct.map f g) t) =
      TensorProduct.map f (TensorProduct.map f g) (swapFirstTwo R C V t) := by
  have h : (swapFirstTwo R C' V').toLinearMap ∘ₗ TensorProduct.map f (TensorProduct.map f g) =
      TensorProduct.map f (TensorProduct.map f g) ∘ₗ (swapFirstTwo R C V).toLinearMap :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  exact congr($h t)

end SwapFirstTwo

end TensorProduct

/-! ### 2. Explicit Lie cobrackets, corepresentations, and corepresentation morphisms -/

namespace LieCoalgebra

open _root_.LieCoalgebra

section IsLieCobracket

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

/-- Predicate that an explicit `R`-linear map `δ : C →ₗ[R] C ⊗[R] C` is a Lie cobracket, i.e.
satisfies coskewness (`comm ∘ δ = -δ`) and co-Jacobi (`(1 + τ + τ²) ∘ (δ ⊗ id) ∘ δ = 0`). -/
def IsLieCobracket (δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  (∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) ∧
    (∀ x : C, TensorProduct.cyclicSum R C (δ.rTensor C (δ x)) = 0)

theorem isLieCobracket_def (δ : C →ₗ[R] C ⊗[R] C) :
    IsLieCobracket δ =
      ((∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) ∧
        (∀ x : C, TensorProduct.cyclicSum R C (δ.rTensor C (δ x)) = 0)) := by rfl

@[grind =] theorem isLieCobracket_iff {δ : C →ₗ[R] C ⊗[R] C} :
    IsLieCobracket δ ↔
      (∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) ∧
        (∀ x : C, TensorProduct.cyclicSum R C (δ.rTensor C (δ x)) = 0) := Iff.rfl

/-- Right-associated characterization of `IsLieCobracket` via `TensorProduct.cyclicSumRight` on
`δ.lTensor C (δ x)`. -/
theorem isLieCobracket_iff_right {δ : C →ₗ[R] C ⊗[R] C} :
    IsLieCobracket δ ↔
      (∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) ∧
        (∀ x : C, TensorProduct.cyclicSumRight R C (δ.lTensor C (δ x)) = 0) :=
  ⟨fun ⟨hs, hj⟩ ↦ ⟨hs, fun x ↦
      (TensorProduct.cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero hs x).mp (hj x)⟩,
    fun ⟨hs, hj⟩ ↦ ⟨hs, fun x ↦
      (TensorProduct.cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero hs x).mpr (hj x)⟩⟩

/-- Coskewness projection from `IsLieCobracket`. -/
theorem IsLieCobracket.coskew {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) (x : C) :
    TensorProduct.comm R C C (δ x) = -δ x := (isLieCobracket_iff.mp h).1 x
/-- Left-associated co-Jacobi projection from `IsLieCobracket`. -/
theorem IsLieCobracket.cojacobi {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) (x : C) :
    TensorProduct.cyclicSum R C (δ.rTensor C (δ x)) = 0 := (isLieCobracket_iff.mp h).2 x
/-- Right-associated co-Jacobi projection from `IsLieCobracket`. -/
theorem IsLieCobracket.cojacobi_right {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) (x : C) :
    TensorProduct.cyclicSumRight R C (δ.lTensor C (δ x)) = 0 := (isLieCobracket_iff_right.mp h).2 x
/-- The zero linear map `0 : C →ₗ[R] C ⊗[R] C` is an abelian Lie cobracket. -/
theorem isLieCobracket_zero : IsLieCobracket (0 : C →ₗ[R] C ⊗[R] C) :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
/-- Any scalar multiple `r • δ` of a Lie cobracket `δ` is again a Lie cobracket. -/
theorem IsLieCobracket.smul {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) (r : R) :
    IsLieCobracket (r • δ) := by
  refine ⟨fun x ↦ by simp [h.coskew x], fun x ↦ ?_⟩
  have hr : (r • δ).rTensor C ((r • δ) x) = (r * r) • δ.rTensor C (δ x) := by
    simp [LinearMap.rTensor_smul, smul_smul]
  rw [hr, map_smul, h.cojacobi x, smul_zero]
/-- Negation `-δ` of a Lie cobracket `δ` is again a Lie cobracket. -/
theorem IsLieCobracket.neg {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) :
    IsLieCobracket (-δ) := by simpa using h.smul (-1 : R)

/-- The typeclass cobracket `LieCoalgebra.cobracket` of any `LieCoalgebra R C` satisfies
`IsLieCobracket`. -/
theorem isLieCobracket_cobracket [LieCoalgebra R C] :
    IsLieCobracket (cobracket (R := R) (C := C)) :=
  ⟨comm_cobracket, cyclicSum_rTensor_cobracket⟩

/-- Package an explicit linear map `δ : C →ₗ[R] C ⊗[R] C` satisfying `IsLieCobracket δ` into a
`LieCoalgebra R C` structure. -/
@[expose, instance_reducible]
def lieCoalgebraOfIsLieCobracket {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) :
    LieCoalgebra R C where
  cobracket := δ
  coskew := h.coskew
  cojacobi := h.cojacobi

theorem cobracket_lieCoalgebraOfIsLieCobracket {δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCobracket δ) :
    @cobracket R C _ _ _ (lieCoalgebraOfIsLieCobracket h).toLieCoalgebraStruct = δ := by rfl

end IsLieCobracket

section Corepresentation

variable {R : Type u} {C : Type v} {V : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]

/-- Predicate that `γ : V →ₗ[R] C ⊗[R] V` is a corepresentation of `(C, δ)`:
`assoc ((δ ⊗ id)(γ v)) = (id ⊗ γ)(γ v) - swapFirstTwo ((id ⊗ γ)(γ v))` for all `v : V`. -/
def IsCorepFor (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V) : Prop :=
  ∀ v : V,
    TensorProduct.assoc R C C V (δ.rTensor V (γ v)) =
      γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v))

theorem isCorepFor_def (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V) :
    IsCorepFor δ γ =
      ∀ v : V,
        TensorProduct.assoc R C C V (δ.rTensor V (γ v)) =
          γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v)) := by rfl
@[grind =] theorem isCorepFor_iff {δ : C →ₗ[R] C ⊗[R] C} {γ : V →ₗ[R] C ⊗[R] V} :
    IsCorepFor δ γ ↔
      ∀ v : V,
        TensorProduct.assoc R C C V (δ.rTensor V (γ v)) =
          γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v)) := Iff.rfl

/-- Left-associated formulation of `IsCorepFor` in `(C ⊗[R] C) ⊗[R] V`:
`(δ ⊗ id)(γ v) = assoc⁻¹ ((id ⊗ γ)(γ v)) - (comm ⊗ id)(assoc⁻¹ ((id ⊗ γ)(γ v)))`. -/
theorem isCorepFor_iff_rTensor {δ : C →ₗ[R] C ⊗[R] C} {γ : V →ₗ[R] C ⊗[R] V} :
    IsCorepFor δ γ ↔
      ∀ v : V,
        δ.rTensor V (γ v) =
          (TensorProduct.assoc R C C V).symm (γ.lTensor C (γ v)) -
            ((TensorProduct.comm R C C).toLinearMap.rTensor V)
              ((TensorProduct.assoc R C C V).symm (γ.lTensor C (γ v))) := by
  refine forall_congr' fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · simpa [map_sub, TensorProduct.assoc_symm_swapFirstTwo] using
      congrArg (TensorProduct.assoc R C C V).symm hv
  · apply (TensorProduct.assoc R C C V).symm.injective
    simpa [map_sub, TensorProduct.assoc_symm_swapFirstTwo] using hv

/-- Typeclass-backed corepresentation predicate for a `LieCoalgebraStruct R C`: `γ` is a
corepresentation of `(C, cobracket)`. -/
def IsCorepresentation [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V) : Prop :=
  IsCorepFor (cobracket (R := R)) γ
theorem isCorepresentation_def [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V) :
    IsCorepresentation γ = IsCorepFor (cobracket (R := R)) γ := by rfl
@[simp, grind =] theorem isCorepresentation_iff [LieCoalgebraStruct R C]
    {γ : V →ₗ[R] C ⊗[R] V} :
    IsCorepresentation γ ↔ IsCorepFor (cobracket (R := R)) γ := Iff.rfl
/-- Explicit pointwise expansion of `IsCorepresentation γ`. -/
theorem isCorepresentation_iff_forall [LieCoalgebraStruct R C] {γ : V →ₗ[R] C ⊗[R] V} :
    IsCorepresentation γ ↔
      ∀ v : V,
        TensorProduct.assoc R C C V ((cobracket (R := R)).rTensor V (γ v)) =
          γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v)) := Iff.rfl
/-- The trivial zero map `0 : V →ₗ[R] C ⊗[R] V` is a corepresentation for any `δ`. -/
theorem isCorepFor_zero (δ : C →ₗ[R] C ⊗[R] C) :
    IsCorepFor δ (0 : V →ₗ[R] C ⊗[R] V) := fun _ ↦ by simp
/-- The trivial zero map `0 : V →ₗ[R] C ⊗[R] V` is a corepresentation of any `LieCoalgebraStruct`.
-/
theorem isCorepresentation_zero [LieCoalgebraStruct R C] :
    IsCorepresentation (0 : V →ₗ[R] C ⊗[R] V) := isCorepFor_zero _

/-- Scaling both `δ` and `γ` by `r : R` preserves `IsCorepFor`. -/
theorem IsCorepFor.smul {δ : C →ₗ[R] C ⊗[R] C} {γ : V →ₗ[R] C ⊗[R] V}
    (h : IsCorepFor δ γ) (r : R) :
    IsCorepFor (r • δ) (r • γ) := by
  intro v
  have hl : TensorProduct.assoc R C C V ((r • δ).rTensor V ((r • γ) v)) =
      (r * r) • TensorProduct.assoc R C C V (δ.rTensor V (γ v)) := by
    simp [LinearMap.rTensor_smul, smul_smul]
  have hr : (r • γ).lTensor C ((r • γ) v) -
        TensorProduct.swapFirstTwo R C V ((r • γ).lTensor C ((r • γ) v)) =
      (r * r) • (γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v))) := by
    simp [LinearMap.lTensor_smul, smul_smul, smul_sub]
  rw [hl, hr, h v]

private lemma isCorepFor_self_iff_cojacobi_right {δ : C →ₗ[R] C ⊗[R] C}
    (hskew : ∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) :
    IsCorepFor δ δ ↔ ∀ x : C, TensorProduct.cyclicSumRight R C (δ.lTensor C (δ x)) = 0 := by
  have hswap_univ : ∀ t : C ⊗[R] (C ⊗[R] C),
      TensorProduct.swapFirstTwo R C C t =
        TensorProduct.cyclicPermRight R C ((TensorProduct.comm R C C).toLinearMap.lTensor C t) := by
    intro t
    have h : (TensorProduct.swapFirstTwo R C C).toLinearMap =
        (TensorProduct.cyclicPermRight R C).toLinearMap ∘ₗ
          (TensorProduct.comm R C C).toLinearMap.lTensor C :=
      TensorProduct.ext_threefold' fun _ _ _ ↦ by simp
    exact congr($h t)
  have hassoc_univ : ∀ z : C ⊗[R] C,
      TensorProduct.assoc R C C C (δ.rTensor C (TensorProduct.comm R C C z)) =
        TensorProduct.cyclicPermRight R C (TensorProduct.cyclicPermRight R C (δ.lTensor C z)) := by
    intro z
    have h : (TensorProduct.assoc R C C C).toLinearMap ∘ₗ δ.rTensor C ∘ₗ
          (TensorProduct.comm R C C).toLinearMap =
        (TensorProduct.cyclicPermRight R C).toLinearMap ∘ₗ
          (TensorProduct.cyclicPermRight R C).toLinearMap ∘ₗ δ.lTensor C := by
      refine TensorProduct.ext' fun a b ↦ ?_
      have hb : ∀ w : C ⊗[R] C,
          TensorProduct.assoc R C C C (w ⊗ₜ[R] a) =
            TensorProduct.cyclicPermRight R C (TensorProduct.cyclicPermRight R C (a ⊗ₜ[R] w)) := by
        intro w
        have hw : (TensorProduct.assoc R C C C).toLinearMap ∘ₗ
              (TensorProduct.mk R (C ⊗[R] C) C).flip a =
            (TensorProduct.cyclicPermRight R C).toLinearMap ∘ₗ
              (TensorProduct.cyclicPermRight R C).toLinearMap ∘ₗ
              TensorProduct.mk R C (C ⊗[R] C) a :=
          TensorProduct.ext' fun _ _ ↦ by simp
        exact congr($hw w)
      simpa using hb (δ b)
    exact congr($h z)
  have hcomm_comp : (TensorProduct.comm R C C).toLinearMap ∘ₗ δ = -δ := LinearMap.ext hskew
  refine forall_congr' fun x ↦ ?_
  have hswap : TensorProduct.swapFirstTwo R C C (δ.lTensor C (δ x)) =
      -TensorProduct.cyclicPermRight R C (δ.lTensor C (δ x)) := by
    rw [hswap_univ, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomm_comp,
      LinearMap.lTensor_neg, LinearMap.neg_apply, map_neg]
  have hassoc : TensorProduct.assoc R C C C (δ.rTensor C (δ x)) =
      -TensorProduct.cyclicPermRight R C
        (TensorProduct.cyclicPermRight R C (δ.lTensor C (δ x))) := by
    have hdx : δ x = -TensorProduct.comm R C C (δ x) := by rw [hskew x, neg_neg]
    conv_lhs => rw [hdx]
    rw [map_neg, map_neg, hassoc_univ]
  rw [hassoc, hswap, sub_neg_eq_add, TensorProduct.cyclicSumRight_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ eq_of_sub_eq_zero ?_⟩
  · rw [← neg_eq_zero]
    convert sub_eq_zero.mpr h using 1
    abel
  · rw [← neg_eq_zero] at h
    convert h using 1
    abel

/-- Every Lie cobracket `δ : C →ₗ[R] C ⊗[R] C` is a corepresentation of `(C, δ)` on `C` itself
(the coadjoint corepresentation). -/
theorem isCorepFor_self {δ : C →ₗ[R] C ⊗[R] C} (hδ : IsLieCobracket δ) : IsCorepFor δ δ :=
  (isCorepFor_self_iff_cojacobi_right hδ.coskew).mpr hδ.cojacobi_right

/-- The cobracket `LieCoalgebra.cobracket` of any `LieCoalgebra R C` is a corepresentation of `C`
on itself (the coadjoint corepresentation). -/
theorem isCorepresentation_cobracket [LieCoalgebra R C] :
    IsCorepresentation (cobracket (R := R) (C := C)) :=
  isCorepFor_self isLieCobracket_cobracket

end Corepresentation

section CorepHom

variable {R : Type u} {C : Type v} {V : Type w} {C' : Type v'} {V' : Type w'}
  [CommSemiring R] [AddCommMonoid C] [Module R C] [AddCommMonoid V] [Module R V]
  [AddCommMonoid C'] [Module R C'] [AddCommMonoid V'] [Module R V']

/-- Predicate that a pair `(f, g)` of `R`-linear maps `f : C →ₗ[R] C'` and `g : V →ₗ[R] V'` is a
homomorphism from `(C, δ, V, γ)` to `(C', δ', V', γ')`. -/
def IsCorepHomFor (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V)
    (δ' : C' →ₗ[R] C' ⊗[R] C') (γ' : V' →ₗ[R] C' ⊗[R] V')
    (f : C →ₗ[R] C') (g : V →ₗ[R] V') : Prop :=
  (∀ x : C, δ' (f x) = TensorProduct.map f f (δ x)) ∧
    (∀ v : V, γ' (g v) = TensorProduct.map f g (γ v))

theorem isCorepHomFor_def (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V)
    (δ' : C' →ₗ[R] C' ⊗[R] C') (γ' : V' →ₗ[R] C' ⊗[R] V')
    (f : C →ₗ[R] C') (g : V →ₗ[R] V') :
    IsCorepHomFor δ γ δ' γ' f g =
      ((∀ x : C, δ' (f x) = TensorProduct.map f f (δ x)) ∧
        (∀ v : V, γ' (g v) = TensorProduct.map f g (γ v))) := by rfl
@[grind =] theorem isCorepHomFor_iff {δ : C →ₗ[R] C ⊗[R] C} {γ : V →ₗ[R] C ⊗[R] V}
    {δ' : C' →ₗ[R] C' ⊗[R] C'} {γ' : V' →ₗ[R] C' ⊗[R] V'}
    {f : C →ₗ[R] C'} {g : V →ₗ[R] V'} :
    IsCorepHomFor δ γ δ' γ' f g ↔
      (∀ x : C, δ' (f x) = TensorProduct.map f f (δ x)) ∧
        (∀ v : V, γ' (g v) = TensorProduct.map f g (γ v)) := Iff.rfl
/-- The pair of identity maps `(id, id)` satisfies `IsCorepHomFor`. -/
theorem isCorepHomFor_id (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V) :
    IsCorepHomFor δ γ δ γ LinearMap.id LinearMap.id := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Composition of corepresentation morphisms for explicit cobrackets. -/
theorem IsCorepHomFor.comp {C'' V'' : Type*} [AddCommMonoid C''] [Module R C'']
    [AddCommMonoid V''] [Module R V'']
    {δ : C →ₗ[R] C ⊗[R] C} {γ : V →ₗ[R] C ⊗[R] V}
    {δ' : C' →ₗ[R] C' ⊗[R] C'} {γ' : V' →ₗ[R] C' ⊗[R] V'}
    {δ'' : C'' →ₗ[R] C'' ⊗[R] C''} {γ'' : V'' →ₗ[R] C'' ⊗[R] V''}
    {f : C →ₗ[R] C'} {g : V →ₗ[R] V'} {f' : C' →ₗ[R] C''} {g' : V' →ₗ[R] V''}
    (h' : IsCorepHomFor δ' γ' δ'' γ'' f' g') (h : IsCorepHomFor δ γ δ' γ' f g) :
    IsCorepHomFor δ γ δ'' γ'' (f' ∘ₗ f) (g' ∘ₗ g) :=
  ⟨fun x ↦ by rw [LinearMap.comp_apply, (isCorepHomFor_iff.mp h').1 (f x),
      (isCorepHomFor_iff.mp h).1 x, TensorProduct.map_map],
    fun v ↦ by rw [LinearMap.comp_apply, (isCorepHomFor_iff.mp h').2 (g v),
      (isCorepHomFor_iff.mp h).2 v, TensorProduct.map_map]⟩

/-- Typeclass-backed corepresentation morphism predicate between corepresentations `γ` over `C` and
`γ'` over `C'`. -/
def IsCorepHom [LieCoalgebraStruct R C] [LieCoalgebraStruct R C']
    (γ : V →ₗ[R] C ⊗[R] V) (γ' : V' →ₗ[R] C' ⊗[R] V')
    (f : C →ₗ[R] C') (g : V →ₗ[R] V') : Prop :=
  IsCorepHomFor (cobracket (R := R)) γ (cobracket (R := R)) γ' f g
theorem isCorepHom_def [LieCoalgebraStruct R C] [LieCoalgebraStruct R C']
    (γ : V →ₗ[R] C ⊗[R] V) (γ' : V' →ₗ[R] C' ⊗[R] V')
    (f : C →ₗ[R] C') (g : V →ₗ[R] V') :
    IsCorepHom γ γ' f g =
      IsCorepHomFor (cobracket (R := R)) γ (cobracket (R := R)) γ' f g := by rfl
@[simp, grind =] theorem isCorepHom_iff [LieCoalgebraStruct R C] [LieCoalgebraStruct R C']
    {γ : V →ₗ[R] C ⊗[R] V} {γ' : V' →ₗ[R] C' ⊗[R] V'}
    {f : C →ₗ[R] C'} {g : V →ₗ[R] V'} :
    IsCorepHom γ γ' f g ↔
      IsCorepHomFor (cobracket (R := R)) γ (cobracket (R := R)) γ' f g := Iff.rfl
/-- The identity pair `(id, id)` is a corepresentation morphism. -/
theorem isCorepHom_id [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V) :
    IsCorepHom γ γ LinearMap.id LinearMap.id := isCorepHomFor_id _ _

/-- Composition of typeclass-backed corepresentation morphisms. -/
theorem IsCorepHom.comp {C'' V'' : Type*} [AddCommMonoid C''] [Module R C'']
    [AddCommMonoid V''] [Module R V'']
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R C'] [LieCoalgebraStruct R C'']
    {γ : V →ₗ[R] C ⊗[R] V} {γ' : V' →ₗ[R] C' ⊗[R] V'} {γ'' : V'' →ₗ[R] C'' ⊗[R] V''}
    {f : C →ₗ[R] C'} {g : V →ₗ[R] V'} {f' : C' →ₗ[R] C''} {g' : V' →ₗ[R] V''}
    (h' : IsCorepHom γ' γ'' f' g') (h : IsCorepHom γ γ' f g) :
    IsCorepHom γ γ'' (f' ∘ₗ f) (g' ∘ₗ g) := IsCorepHomFor.comp h' h

/-- When `φ : C →ₗ⁅R⁆ᶜ C'` is a bundled Lie coalgebra homomorphism, `(φ, g)` satisfies
`IsCorepHom γ γ'` if and only if `γ' (g v) = (φ ⊗ g) (γ v)` for all `v : V`. -/
theorem isCorepHom_coe_lieCoalgHom_iff [LieCoalgebraStruct R C] [LieCoalgebraStruct R C']
    {γ : V →ₗ[R] C ⊗[R] V} {γ' : V' →ₗ[R] C' ⊗[R] V'}
    (φ : C →ₗ⁅R⁆ᶜ C') (g : V →ₗ[R] V') :
    IsCorepHom γ γ' (φ : C →ₗ[R] C') g ↔
      ∀ v : V, γ' (g v) = TensorProduct.map (φ : C →ₗ[R] C') g (γ v) :=
  ⟨fun h ↦ (isCorepHomFor_iff.mp h).2, fun hg ↦ ⟨φ.map_cobracket, hg⟩⟩

end CorepHom

/-! ### 3. Compatible pencils of Lie coalgebras and corepresentations -/

section Pencils

variable {R : Type u} {C : Type v} {V : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]

/-- Compatibility condition (mixed co-Jacobi identity) for two linear maps `δ Δ : C →ₗ[R] C ⊗[R] C`:
`(1 + τ + τ²)((id ⊗ Δ)(δ x) + (id ⊗ δ)(Δ x)) = 0` for all `x : C`. -/
def AreCompatibleCobrackets (δ Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  ∀ x : C, TensorProduct.cyclicSumRight R C (Δ.lTensor C (δ x) + δ.lTensor C (Δ x)) = 0
theorem areCompatibleCobrackets_def (δ Δ : C →ₗ[R] C ⊗[R] C) :
    AreCompatibleCobrackets δ Δ =
      ∀ x : C, TensorProduct.cyclicSumRight R C (Δ.lTensor C (δ x) + δ.lTensor C (Δ x)) = 0 := by
  rfl
@[grind =] theorem areCompatibleCobrackets_iff {δ Δ : C →ₗ[R] C ⊗[R] C} :
    AreCompatibleCobrackets δ Δ ↔
      ∀ x : C, TensorProduct.cyclicSumRight R C (Δ.lTensor C (δ x) + δ.lTensor C (Δ x)) = 0 :=
  Iff.rfl
/-- Symmetry of `AreCompatibleCobrackets`. -/
theorem AreCompatibleCobrackets.symm {δ Δ : C →ₗ[R] C ⊗[R] C}
    (h : AreCompatibleCobrackets δ Δ) : AreCompatibleCobrackets Δ δ :=
  fun x ↦ by rw [add_comm]; exact h x

private lemma cyclicSum_rTensor_eq_neg_assoc_symm_cyclicSumRight_lTensor_of_coskew
    {δ : C →ₗ[R] C ⊗[R] C} (Δ : C →ₗ[R] C ⊗[R] C)
    (hskew : ∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) (x : C) :
    TensorProduct.cyclicSum R C (Δ.rTensor C (δ x)) =
      -(TensorProduct.assoc R C C C).symm (TensorProduct.cyclicSumRight R C (Δ.lTensor C (δ x))) :=
  by
  have h1 : TensorProduct.cyclicPerm R C (Δ.rTensor C (δ x)) =
      -(TensorProduct.assoc R C C C).symm (Δ.lTensor C (δ x)) := by
    have hdx : δ x = -TensorProduct.comm R C C (δ x) := by rw [hskew x, neg_neg]
    conv_lhs => rw [hdx]
    rw [map_neg, map_neg, TensorProduct.cyclicPerm_rTensor_comm]
  rw [← TensorProduct.cyclicSum_cyclicPerm, h1, map_neg, TensorProduct.assoc_symm_cyclicSumRight]

/-- For coskew linear maps `δ, Δ : C →ₗ[R] C ⊗[R] C`, right-iterated compatibility
`AreCompatibleCobrackets δ Δ` is equivalent to left-iterated compatibility
`TensorProduct.cyclicSum R C (Δ.rTensor C (δ x) + δ.rTensor C (Δ x)) = 0`. -/
theorem areCompatibleCobrackets_iff_rTensor {δ Δ : C →ₗ[R] C ⊗[R] C}
    (hδ_skew : ∀ x : C, TensorProduct.comm R C C (δ x) = -δ x)
    (hΔ_skew : ∀ x : C, TensorProduct.comm R C C (Δ x) = -Δ x) :
    AreCompatibleCobrackets δ Δ ↔
      ∀ x : C, TensorProduct.cyclicSum R C (Δ.rTensor C (δ x) + δ.rTensor C (Δ x)) = 0 := by
  refine forall_congr' fun x ↦ ?_
  have hrel : TensorProduct.cyclicSum R C (Δ.rTensor C (δ x) + δ.rTensor C (Δ x)) =
      -(TensorProduct.assoc R C C C).symm
        (TensorProduct.cyclicSumRight R C (Δ.lTensor C (δ x) + δ.lTensor C (Δ x))) := by
    rw [map_add, map_add, map_add, neg_add,
      cyclicSum_rTensor_eq_neg_assoc_symm_cyclicSumRight_lTensor_of_coskew Δ hδ_skew x,
      cyclicSum_rTensor_eq_neg_assoc_symm_cyclicSumRight_lTensor_of_coskew δ hΔ_skew x]
  rw [hrel, neg_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Over an arbitrary commutative ring `R`, every linear combination `s • δ + t • Δ` is a Lie
cobracket if and only if `δ` and `Δ` are Lie cobrackets satisfying
`AreCompatibleCobrackets δ Δ`. -/
theorem isLieCobracket_pencil_iff {δ Δ : C →ₗ[R] C ⊗[R] C} :
    (∀ s t : R, IsLieCobracket (s • δ + t • Δ)) ↔
      IsLieCobracket δ ∧ IsLieCobracket Δ ∧ AreCompatibleCobrackets δ Δ := by
  constructor
  · intro hpencil
    have hδ : IsLieCobracket δ := by simpa using hpencil 1 0
    have hΔ : IsLieCobracket Δ := by simpa using hpencil 0 1
    have hsum : IsLieCobracket (δ + Δ) := by simpa using hpencil 1 1
    refine ⟨hδ, hΔ, fun x ↦ ?_⟩
    have h11 := hsum.cojacobi_right x
    have hexp : (δ + Δ).lTensor C ((δ + Δ) x) =
        δ.lTensor C (δ x) + (Δ.lTensor C (δ x) + δ.lTensor C (Δ x)) + Δ.lTensor C (Δ x) := by
      simp only [LinearMap.add_apply, map_add, LinearMap.lTensor_add]; abel
    rw [hexp, map_add, map_add, hδ.cojacobi_right x, hΔ.cojacobi_right x, zero_add,
      add_zero] at h11
    exact h11
  · rintro ⟨hδ, hΔ, hcomp⟩ s t
    rw [isLieCobracket_iff_right]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        hδ.coskew x, hΔ.coskew x, smul_neg, neg_add]
    · have hexp : (s • δ + t • Δ).lTensor C ((s • δ + t • Δ) x) =
          (s * s) • δ.lTensor C (δ x) +
            (s * t) • (Δ.lTensor C (δ x) + δ.lTensor C (Δ x)) +
            (t * t) • Δ.lTensor C (Δ x) := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          LinearMap.lTensor_add, LinearMap.lTensor_smul, smul_add, smul_smul, mul_comm t s]
        abel
      rw [hexp, map_add, map_add, map_smul, map_smul, map_smul,
        hδ.cojacobi_right x, hcomp x, hΔ.cojacobi_right x, smul_zero, smul_zero, smul_zero,
        add_zero, add_zero]

/-- Mixed corepresentation compatibility condition for `(δ, γ)` and `(Δ, Γ)`:
`assoc ((Δ ⊗ id)(γ v) + (δ ⊗ id)(Γ v)) = ((id ⊗ Γ)(γ v) + (id ⊗ γ)(Γ v)) -
swapFirstTwo ((id ⊗ Γ)(γ v) + (id ⊗ γ)(Γ v))` for all `v : V`. -/
def AreCompatibleCoreps (δ Δ : C →ₗ[R] C ⊗[R] C) (γ Γ : V →ₗ[R] C ⊗[R] V) : Prop :=
  ∀ v : V,
    TensorProduct.assoc R C C V (Δ.rTensor V (γ v) + δ.rTensor V (Γ v)) =
      (Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) -
        TensorProduct.swapFirstTwo R C V (Γ.lTensor C (γ v) + γ.lTensor C (Γ v))

theorem areCompatibleCoreps_def (δ Δ : C →ₗ[R] C ⊗[R] C) (γ Γ : V →ₗ[R] C ⊗[R] V) :
    AreCompatibleCoreps δ Δ γ Γ =
      ∀ v : V,
        TensorProduct.assoc R C C V (Δ.rTensor V (γ v) + δ.rTensor V (Γ v)) =
          (Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) -
            TensorProduct.swapFirstTwo R C V (Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) := by rfl

@[grind =] theorem areCompatibleCoreps_iff {δ Δ : C →ₗ[R] C ⊗[R] C}
    {γ Γ : V →ₗ[R] C ⊗[R] V} :
    AreCompatibleCoreps δ Δ γ Γ ↔
      ∀ v : V,
        TensorProduct.assoc R C C V (Δ.rTensor V (γ v) + δ.rTensor V (Γ v)) =
          (Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) -
            TensorProduct.swapFirstTwo R C V (Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) := Iff.rfl

/-- Symmetry of `AreCompatibleCoreps` under simultaneous swap of `(δ, γ)` and `(Δ, Γ)`. -/
theorem AreCompatibleCoreps.symm {δ Δ : C →ₗ[R] C ⊗[R] C} {γ Γ : V →ₗ[R] C ⊗[R] V}
    (h : AreCompatibleCoreps δ Δ γ Γ) : AreCompatibleCoreps Δ δ Γ γ := by
  intro v; rw [add_comm (δ.rTensor V (Γ v)), add_comm (γ.lTensor C (Γ v))]; exact h v

/-- Over an arbitrary commutative ring `R`, the linear pencil `s • γ + t • Γ` is a corepresentation
of `s • δ + t • Δ` for all `s, t : R` if and only if `γ` is a corepresentation of `δ`, `Γ` is a
corepresentation of `Δ`, and `AreCompatibleCoreps δ Δ γ Γ` holds. -/
theorem isCorepFor_pencil_iff {δ Δ : C →ₗ[R] C ⊗[R] C} {γ Γ : V →ₗ[R] C ⊗[R] V} :
    (∀ s t : R, IsCorepFor (s • δ + t • Δ) (s • γ + t • Γ)) ↔
      IsCorepFor δ γ ∧ IsCorepFor Δ Γ ∧ AreCompatibleCoreps δ Δ γ Γ := by
  constructor
  · intro hpencil
    have hγ : IsCorepFor δ γ := by simpa using hpencil 1 0
    have hΓ : IsCorepFor Δ Γ := by simpa using hpencil 0 1
    have hsum : IsCorepFor (δ + Δ) (γ + Γ) := by simpa using hpencil 1 1
    refine ⟨hγ, hΓ, fun v ↦ ?_⟩
    have h11 := hsum v
    have hlhs : TensorProduct.assoc R C C V ((δ + Δ).rTensor V ((γ + Γ) v)) =
        TensorProduct.assoc R C C V (δ.rTensor V (γ v)) +
          TensorProduct.assoc R C C V (Δ.rTensor V (γ v) + δ.rTensor V (Γ v)) +
          TensorProduct.assoc R C C V (Δ.rTensor V (Γ v)) := by
      simp only [LinearMap.add_apply, map_add, LinearMap.rTensor_add]; abel
    have hrhs : (γ + Γ).lTensor C ((γ + Γ) v) -
          TensorProduct.swapFirstTwo R C V ((γ + Γ).lTensor C ((γ + Γ) v)) =
        (γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v))) +
          ((Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) -
            TensorProduct.swapFirstTwo R C V (Γ.lTensor C (γ v) + γ.lTensor C (Γ v))) +
          (Γ.lTensor C (Γ v) - TensorProduct.swapFirstTwo R C V (Γ.lTensor C (Γ v))) := by
      simp only [LinearMap.add_apply, map_add, LinearMap.lTensor_add]; abel
    rw [hlhs, hrhs, hγ v, hΓ v] at h11
    exact add_left_cancel (add_right_cancel h11)
  · rintro ⟨hγ, hΓ, hcomp⟩ s t v
    have hlhs : TensorProduct.assoc R C C V ((s • δ + t • Δ).rTensor V ((s • γ + t • Γ) v)) =
        (s * s) • TensorProduct.assoc R C C V (δ.rTensor V (γ v)) +
          (s * t) • TensorProduct.assoc R C C V (Δ.rTensor V (γ v) + δ.rTensor V (Γ v)) +
          (t * t) • TensorProduct.assoc R C C V (Δ.rTensor V (Γ v)) := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        LinearMap.rTensor_add, LinearMap.rTensor_smul, smul_add, smul_smul, mul_comm t s]
      abel
    have hrhs : (s • γ + t • Γ).lTensor C ((s • γ + t • Γ) v) -
          TensorProduct.swapFirstTwo R C V ((s • γ + t • Γ).lTensor C ((s • γ + t • Γ) v)) =
        (s * s) • (γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v))) +
          (s * t) • ((Γ.lTensor C (γ v) + γ.lTensor C (Γ v)) -
            TensorProduct.swapFirstTwo R C V (Γ.lTensor C (γ v) + γ.lTensor C (Γ v))) +
          (t * t) • (Γ.lTensor C (Γ v) - TensorProduct.swapFirstTwo R C V (Γ.lTensor C (Γ v))) :=
      by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        LinearMap.lTensor_add, LinearMap.lTensor_smul, smul_add, smul_sub, smul_smul, mul_comm t s]
      abel
    rw [hlhs, hrhs, hγ v, hcomp v, hΓ v]

end Pencils

/-! ### 4. Semi-direct coproduct Lie coalgebra `C ⊕ V` -/

section SemidirectCobracket

variable {R : Type u} {C : Type v} {V : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]

/-- The semi-direct coproduct cobracket on `C × V` constructed from `δ : C →ₗ[R] C ⊗[R] C` and
`γ : V →ₗ[R] C ⊗[R] V`, sending `(x, v)` to
`(inl ⊗ inl)(δ x) + (inl ⊗ inr)(γ v) - (inr ⊗ inl)(comm (γ v))`. -/
def semidirectCobracket (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V) :
    (C × V) →ₗ[R] (C × V) ⊗[R] (C × V) :=
  TensorProduct.map (LinearMap.inl R C V) (LinearMap.inl R C V) ∘ₗ δ ∘ₗ LinearMap.fst R C V +
    TensorProduct.map (LinearMap.inl R C V) (LinearMap.inr R C V) ∘ₗ γ ∘ₗ LinearMap.snd R C V -
    TensorProduct.map (LinearMap.inr R C V) (LinearMap.inl R C V) ∘ₗ
      (TensorProduct.comm R C V).toLinearMap ∘ₗ γ ∘ₗ LinearMap.snd R C V

theorem semidirectCobracket_def (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V) :
    semidirectCobracket δ γ =
      TensorProduct.map (LinearMap.inl R C V) (LinearMap.inl R C V) ∘ₗ δ ∘ₗ LinearMap.fst R C V +
        TensorProduct.map (LinearMap.inl R C V) (LinearMap.inr R C V) ∘ₗ γ ∘ₗ
          LinearMap.snd R C V -
        TensorProduct.map (LinearMap.inr R C V) (LinearMap.inl R C V) ∘ₗ
          (TensorProduct.comm R C V).toLinearMap ∘ₗ γ ∘ₗ LinearMap.snd R C V := by rfl

@[simp, grind =] theorem semidirectCobracket_mk (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V)
    (x : C) (v : V) :
    semidirectCobracket δ γ (x, v) =
      TensorProduct.map (LinearMap.inl R C V) (LinearMap.inl R C V) (δ x) +
        TensorProduct.map (LinearMap.inl R C V) (LinearMap.inr R C V) (γ v) -
        TensorProduct.map (LinearMap.inr R C V) (LinearMap.inl R C V)
          (TensorProduct.comm R C V (γ v)) := by rfl

theorem semidirectCobracket_apply (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V) (p : C × V) :
    semidirectCobracket δ γ p =
      TensorProduct.map (LinearMap.inl R C V) (LinearMap.inl R C V) (δ p.1) +
        TensorProduct.map (LinearMap.inl R C V) (LinearMap.inr R C V) (γ p.2) -
        TensorProduct.map (LinearMap.inr R C V) (LinearMap.inl R C V)
          (TensorProduct.comm R C V (γ p.2)) := by rfl

@[grind =] theorem semidirectCobracket_zero_right (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V)
    (x : C) :
    semidirectCobracket δ γ (x, 0) =
      TensorProduct.map (LinearMap.inl R C V) (LinearMap.inl R C V) (δ x) := by simp

@[grind =] theorem semidirectCobracket_zero_left (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V)
    (v : V) :
    semidirectCobracket δ γ (0, v) =
      TensorProduct.map (LinearMap.inl R C V) (LinearMap.inr R C V) (γ v) -
        TensorProduct.map (LinearMap.inr R C V) (LinearMap.inl R C V)
          (TensorProduct.comm R C V (γ v)) := by simp

private lemma map_zero_left {A B M N : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (g : B →ₗ[R] N) (z : A ⊗[R] B) : TensorProduct.map (0 : A →ₗ[R] M) g z = 0 := by
  have h : TensorProduct.map (0 : A →ₗ[R] M) g = 0 := TensorProduct.ext' fun _ _ ↦ by simp
  exact congr($h z)

private lemma map_zero_right {A B M N : Type*} [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (f : A →ₗ[R] M) (z : A ⊗[R] B) : TensorProduct.map f (0 : B →ₗ[R] N) z = 0 := by
  have h : TensorProduct.map f (0 : B →ₗ[R] N) = 0 := TensorProduct.ext' fun _ _ ↦ by simp
  exact congr($h z)

@[simp, grind =] theorem map_fst_fst_semidirectCobracket (δ : C →ₗ[R] C ⊗[R] C)
    (γ : V →ₗ[R] C ⊗[R] V) (p : C × V) :
    TensorProduct.map (LinearMap.fst R C V) (LinearMap.fst R C V) (semidirectCobracket δ γ p) =
      δ p.1 := by
  rw [semidirectCobracket_apply, map_sub, map_add, TensorProduct.map_map, TensorProduct.map_map,
    TensorProduct.map_map, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, map_zero_right,
    map_zero_left, TensorProduct.map_id, LinearMap.id_apply, add_zero, sub_zero]
@[simp, grind =] theorem map_fst_snd_semidirectCobracket (δ : C →ₗ[R] C ⊗[R] C)
    (γ : V →ₗ[R] C ⊗[R] V) (p : C × V) :
    TensorProduct.map (LinearMap.fst R C V) (LinearMap.snd R C V) (semidirectCobracket δ γ p) =
      γ p.2 := by
  rw [semidirectCobracket_apply, map_sub, map_add, TensorProduct.map_map, TensorProduct.map_map,
    TensorProduct.map_map, LinearMap.fst_comp_inl, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
    LinearMap.fst_comp_inr, map_zero_right, map_zero_left, TensorProduct.map_id,
    LinearMap.id_apply, zero_add, sub_zero]
@[simp, grind =] theorem map_snd_fst_semidirectCobracket (δ : C →ₗ[R] C ⊗[R] C)
    (γ : V →ₗ[R] C ⊗[R] V) (p : C × V) :
    TensorProduct.map (LinearMap.snd R C V) (LinearMap.fst R C V) (semidirectCobracket δ γ p) =
      -TensorProduct.comm R C V (γ p.2) := by
  rw [semidirectCobracket_apply, map_sub, map_add, TensorProduct.map_map, TensorProduct.map_map,
    TensorProduct.map_map, LinearMap.snd_comp_inl, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
    LinearMap.snd_comp_inr, map_zero_left, map_zero_left, TensorProduct.map_id,
    LinearMap.id_apply, add_zero, zero_sub]
@[simp, grind =] theorem map_snd_snd_semidirectCobracket (δ : C →ₗ[R] C ⊗[R] C)
    (γ : V →ₗ[R] C ⊗[R] V) (p : C × V) :
    TensorProduct.map (LinearMap.snd R C V) (LinearMap.snd R C V) (semidirectCobracket δ γ p) =
      0 := by
  rw [semidirectCobracket_apply, map_sub, map_add, TensorProduct.map_map, TensorProduct.map_map,
    TensorProduct.map_map, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, map_zero_left,
    map_zero_left, map_zero_right, add_zero, sub_zero]

private lemma coskew_semidirectCobracket {δ : C →ₗ[R] C ⊗[R] C} (γ : V →ₗ[R] C ⊗[R] V)
    (hδ_skew : ∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) (p : C × V) :
    TensorProduct.comm R (C × V) (C × V) (semidirectCobracket δ γ p) =
      -semidirectCobracket δ γ p := by
  let i₁ := LinearMap.inl R C V
  let i₂ := LinearMap.inr R C V
  have hc1 : (TensorProduct.comm R (C × V) (C × V)).toLinearMap ∘ₗ TensorProduct.map i₁ i₁ =
      TensorProduct.map i₁ i₁ ∘ₗ (TensorProduct.comm R C C).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hc2 : (TensorProduct.comm R (C × V) (C × V)).toLinearMap ∘ₗ TensorProduct.map i₁ i₂ =
      TensorProduct.map i₂ i₁ ∘ₗ (TensorProduct.comm R C V).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hc3 : (TensorProduct.comm R (C × V) (C × V)).toLinearMap ∘ₗ
        TensorProduct.map i₂ i₁ ∘ₗ (TensorProduct.comm R C V).toLinearMap =
      TensorProduct.map i₁ i₂ :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [semidirectCobracket_apply, map_sub, map_add]
  have e1 := congr($hc1 (δ p.1))
  have e2 := congr($hc2 (γ p.2))
  have e3 := congr($hc3 (γ p.2))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, i₁, i₂] at e1 e2 e3
  rw [e1, hδ_skew p.1, map_neg, e2, e3]; abel

private lemma cyclicSumRight_cyclicPermRight {M : Type*} [AddCommMonoid M] [Module R M]
    (t : M ⊗[R] (M ⊗[R] M)) :
    TensorProduct.cyclicSumRight R M (TensorProduct.cyclicPermRight R M t) =
      TensorProduct.cyclicSumRight R M t := by
  simp only [TensorProduct.cyclicSumRight_apply,
    TensorProduct.cyclicPermRight_cyclicPermRight_cyclicPermRight]
  rw [add_comm _ t, ← add_assoc]

private lemma cyclicSumRight_map {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (t : M ⊗[R] (M ⊗[R] M)) :
    TensorProduct.cyclicSumRight R N (TensorProduct.map f (TensorProduct.map f f) t) =
      TensorProduct.map f (TensorProduct.map f f) (TensorProduct.cyclicSumRight R M t) := by
  have h : (TensorProduct.cyclicPermRight R N).toLinearMap ∘ₗ
        TensorProduct.map f (TensorProduct.map f f) =
      TensorProduct.map f (TensorProduct.map f f) ∘ₗ
        (TensorProduct.cyclicPermRight R M).toLinearMap :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ by simp
  have hp : ∀ z, TensorProduct.cyclicPermRight R N (TensorProduct.map f (TensorProduct.map f f) z) =
      TensorProduct.map f (TensorProduct.map f f) (TensorProduct.cyclicPermRight R M z) :=
    fun z ↦ congr($h z)
  simp only [TensorProduct.cyclicSumRight_apply, map_add, hp]

/-- Given a Lie cobracket `δ : C →ₗ[R] C ⊗[R] C` (`IsLieCobracket δ`), the semi-direct cobracket
`semidirectCobracket δ γ` on `C × V` is a Lie cobracket if and only if `γ : V →ₗ[R] C ⊗[R] V` is a
corepresentation of `(C, δ)` (`IsCorepFor δ γ`). -/
theorem isLieCobracket_semidirectCobracket_iff {δ : C →ₗ[R] C ⊗[R] C} (hδ : IsLieCobracket δ)
    (γ : V →ₗ[R] C ⊗[R] V) :
    IsLieCobracket (semidirectCobracket δ γ) ↔ IsCorepFor δ γ := by
  let D := C × V
  let i₁ : C →ₗ[R] D := LinearMap.inl R C V
  let i₂ : V →ₗ[R] D := LinearMap.inr R C V
  let p₁ : D →ₗ[R] C := LinearMap.fst R C V
  let p₂ : D →ₗ[R] V := LinearMap.snd R C V
  let δD : D →ₗ[R] D ⊗[R] D := semidirectCobracket δ γ
  let embCCV : C ⊗[R] (C ⊗[R] V) →ₗ[R] D ⊗[R] (D ⊗[R] D) :=
    TensorProduct.map i₁ (TensorProduct.map i₁ i₂)
  let projCCV : D ⊗[R] (D ⊗[R] D) →ₗ[R] C ⊗[R] (C ⊗[R] V) :=
    TensorProduct.map p₁ (TensorProduct.map p₁ p₂)
  have hcomp_inl : δD ∘ₗ i₁ = TensorProduct.map i₁ i₁ ∘ₗ δ := by
    ext x; exact semidirectCobracket_zero_right δ γ x
  have hinl_coj : ∀ x : C, TensorProduct.cyclicSumRight R D (δD.lTensor D (δD (i₁ x))) = 0 := by
    intro x
    have heq : δD.lTensor D ∘ₗ TensorProduct.map i₁ i₁ =
        TensorProduct.map i₁ (TensorProduct.map i₁ i₁) ∘ₗ δ.lTensor C :=
      TensorProduct.ext' fun a b ↦ by
        simpa [LinearMap.comp_apply] using congrArg (i₁ a ⊗ₜ[R] ·) (congr($hcomp_inl b))
    have hdx : δD (i₁ x) = TensorProduct.map i₁ i₁ (δ x) := congr($hcomp_inl x)
    have hl : δD.lTensor D (TensorProduct.map i₁ i₁ (δ x)) =
        TensorProduct.map i₁ (TensorProduct.map i₁ i₁) (δ.lTensor C (δ x)) := congr($heq (δ x))
    rw [hdx, hl, cyclicSumRight_map, hδ.cojacobi_right x, map_zero]
  have hinr_decomp : ∀ w : C ⊗[R] V,
      δD.lTensor D (TensorProduct.map i₁ i₂ w -
        TensorProduct.map i₂ i₁ (TensorProduct.comm R C V w)) =
      embCCV (γ.lTensor C w) -
        TensorProduct.cyclicPermRight R D
          (TensorProduct.cyclicPermRight R D
            (embCCV (TensorProduct.swapFirstTwo R C V (γ.lTensor C w)))) -
        TensorProduct.cyclicPermRight R D
          (embCCV (TensorProduct.assoc R C C V (δ.rTensor V w))) := by
    intro w
    let τR : D ⊗[R] (D ⊗[R] D) →ₗ[R] D ⊗[R] (D ⊗[R] D) :=
      (TensorProduct.cyclicPermRight R D).toLinearMap
    let lhsMap : C ⊗[R] V →ₗ[R] D ⊗[R] (D ⊗[R] D) :=
      δD.lTensor D ∘ₗ (TensorProduct.map i₁ i₂ -
        TensorProduct.map i₂ i₁ ∘ₗ (TensorProduct.comm R C V).toLinearMap)
    let rhsMap : C ⊗[R] V →ₗ[R] D ⊗[R] (D ⊗[R] D) :=
      embCCV ∘ₗ γ.lTensor C -
        τR ∘ₗ τR ∘ₗ embCCV ∘ₗ (TensorProduct.swapFirstTwo R C V).toLinearMap ∘ₗ γ.lTensor C -
        τR ∘ₗ embCCV ∘ₗ (TensorProduct.assoc R C C V).toLinearMap ∘ₗ δ.rTensor V
    have heq : lhsMap = rhsMap := by
      refine TensorProduct.ext' fun c u ↦ ?_
      simp only [lhsMap, rhsMap, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul, TensorProduct.comm_tmul,
        map_sub, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
      have hdu : δD (i₂ u) = TensorProduct.map i₁ i₂ (γ u) -
          TensorProduct.map i₂ i₁ (TensorProduct.comm R C V (γ u)) :=
        semidirectCobracket_zero_left δ γ u
      have hdc : δD (i₁ c) = TensorProduct.map i₁ i₁ (δ c) := congr($hcomp_inl c)
      rw [hdu, hdc, TensorProduct.tmul_sub]
      have term2_eq : ∀ z : C ⊗[R] V,
          i₁ c ⊗ₜ[R] TensorProduct.map i₂ i₁ (TensorProduct.comm R C V z) =
            τR (τR (embCCV (TensorProduct.swapFirstTwo R C V (c ⊗ₜ[R] z)))) := fun z ↦ by
        have hz : (LinearMap.lTensor D (TensorProduct.map i₂ i₁ ∘ₗ
              (TensorProduct.comm R C V).toLinearMap)) ∘ₗ TensorProduct.mk R D (C ⊗[R] V) (i₁ c) =
            τR ∘ₗ τR ∘ₗ embCCV ∘ₗ (TensorProduct.swapFirstTwo R C V).toLinearMap ∘ₗ
              TensorProduct.mk R C (C ⊗[R] V) c :=
          TensorProduct.ext' fun _ _ ↦ by simp [τR, embCCV]
        exact congr($hz z)
      have term3_eq : ∀ z : C ⊗[R] C,
          i₂ u ⊗ₜ[R] TensorProduct.map i₁ i₁ z =
            τR (embCCV (TensorProduct.assoc R C C V (z ⊗ₜ[R] u))) := fun z ↦ by
        have hz : (LinearMap.lTensor D (TensorProduct.map i₁ i₁)) ∘ₗ
              TensorProduct.mk R D (C ⊗[R] C) (i₂ u) =
            τR ∘ₗ embCCV ∘ₗ (TensorProduct.assoc R C C V).toLinearMap ∘ₗ
              (TensorProduct.mk R (C ⊗[R] C) V).flip u :=
          TensorProduct.ext' fun _ _ ↦ by simp [τR, embCCV]
        exact congr($hz z)
      rw [term2_eq (γ u), term3_eq (δ c)]; rfl
    exact congr($heq w)
  have hinr_coj : ∀ v : V,
      TensorProduct.cyclicSumRight R D (δD.lTensor D (δD (i₂ v))) =
        TensorProduct.cyclicSumRight R D
          (embCCV (γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v)) -
            TensorProduct.assoc R C C V (δ.rTensor V (γ v)))) := by
    intro v
    have hdv : δD (i₂ v) = TensorProduct.map i₁ i₂ (γ v) -
        TensorProduct.map i₂ i₁ (TensorProduct.comm R C V (γ v)) :=
      semidirectCobracket_zero_left δ γ v
    rw [hdv, hinr_decomp (γ v), map_sub, map_sub, cyclicSumRight_cyclicPermRight,
      cyclicSumRight_cyclicPermRight, cyclicSumRight_cyclicPermRight, ← map_sub, ← map_sub,
      ← map_sub, ← map_sub]
  have hretract : ∀ z : C ⊗[R] (C ⊗[R] V),
      projCCV (TensorProduct.cyclicSumRight R D (embCCV z)) = z := fun z ↦ by
    have h : projCCV ∘ₗ TensorProduct.cyclicSumRight R D ∘ₗ embCCV = LinearMap.id :=
      TensorProduct.ext_threefold' fun a b u ↦ by
        dsimp only [projCCV, embCCV, D, i₁, i₂, p₁, p₂]
        simp [TensorProduct.cyclicSumRight_apply]
    exact congr($h z)
  rw [isLieCobracket_iff_right]
  constructor
  · rintro ⟨_, hcoj⟩ v
    have hv := (hinr_coj v).symm.trans (hcoj (i₂ v))
    have hp := congrArg projCCV hv
    rw [hretract, map_zero] at hp
    exact (sub_eq_zero.mp hp).symm
  · intro hcorep
    refine ⟨coskew_semidirectCobracket γ hδ.coskew, fun p ↦ ?_⟩
    have hp_eq : p = i₁ p.1 + i₂ p.2 := by
      dsimp only [D, i₁, i₂]
      ext <;> simp
    have hlin : TensorProduct.cyclicSumRight R D (δD.lTensor D (δD p)) =
        TensorProduct.cyclicSumRight R D (δD.lTensor D (δD (i₁ p.1))) +
          TensorProduct.cyclicSumRight R D (δD.lTensor D (δD (i₂ p.2))) := by
      conv_lhs => rw [hp_eq]
      rw [map_add, map_add, map_add]
    rw [hlin, hinl_coj p.1, zero_add, hinr_coj p.2, hcorep p.2, sub_self, map_zero, map_zero]

/-- Specialization of `isLieCobracket_semidirectCobracket_iff` to a `LieCoalgebra R C`:
`semidirectCobracket cobracket γ` is a Lie cobracket if and only if `IsCorepresentation γ`. -/
theorem isLieCobracket_semidirectCobracket_cobracket_iff [LieCoalgebra R C]
    (γ : V →ₗ[R] C ⊗[R] V) :
    IsLieCobracket (semidirectCobracket (cobracket (R := R)) γ) ↔ IsCorepresentation γ :=
  isLieCobracket_semidirectCobracket_iff isLieCobracket_cobracket γ

end SemidirectCobracket

/-- Type wrapper around `C × V` representing the semi-direct coproduct `C ⊕ V` of a Lie coalgebra
`C` with a corepresentation `V`. -/
@[ext] structure SemidirectCoprod (C : Type v) (V : Type w) where
  /-- First component in `C`. -/
  left : C
  /-- Second component in `V`. -/
  right : V

namespace SemidirectCoprod

section Module

variable {R : Type u} {C : Type v} {V : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]

/-- Coordinatewise `AddCommGroup` structure on `SemidirectCoprod C V`. -/
instance instAddCommGroup : AddCommGroup (SemidirectCoprod C V) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.left + q.left, p.right + q.right⟩
  neg p := ⟨-p.left, -p.right⟩
  sub p q := ⟨p.left - q.left, p.right - q.right⟩
  nsmul n p := ⟨n • p.left, n • p.right⟩
  zsmul z p := ⟨z • p.left, z • p.right⟩
  add_assoc _ _ _ := by ext <;> apply add_assoc
  zero_add _ := by ext <;> apply zero_add
  add_zero _ := by ext <;> apply add_zero
  nsmul_zero _ := by ext <;> apply zero_smul
  nsmul_succ _ _ := by ext <;> apply succ_nsmul
  zsmul_zero' _ := by ext <;> apply zero_smul
  zsmul_succ' _ _ := by ext <;> apply SubNegMonoid.zsmul_succ'
  zsmul_neg' _ _ := by ext <;> apply SubNegMonoid.zsmul_neg'
  sub_eq_add_neg _ _ := by ext <;> apply sub_eq_add_neg
  neg_add_cancel _ := by ext <;> apply neg_add_cancel
  add_comm _ _ := by ext <;> apply add_comm

/-- Coordinatewise `Module R` structure on `SemidirectCoprod C V`. -/
instance instModule : Module R (SemidirectCoprod C V) where
  smul r p := ⟨r • p.left, r • p.right⟩
  one_smul _ := by ext <;> apply one_smul
  mul_smul _ _ _ := by ext <;> apply mul_smul
  smul_zero _ := by ext <;> apply smul_zero
  smul_add _ _ _ := by ext <;> apply smul_add
  add_smul _ _ _ := by ext <;> apply add_smul
  zero_smul _ := by ext <;> apply zero_smul

/-- Zero default element of `SemidirectCoprod C V`. -/
instance instInhabited : Inhabited (SemidirectCoprod C V) := ⟨0⟩

/-- `SemidirectCoprod C V` is nontrivial whenever `C` is nontrivial. -/
instance instNontrivial [Nontrivial C] : Nontrivial (SemidirectCoprod C V) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne C
  ⟨⟨x, 0⟩, ⟨y, 0⟩, fun h ↦ hxy (congrArg left h)⟩

@[simp, grind =] theorem left_zero : (0 : SemidirectCoprod C V).left = 0 := by rfl
@[simp, grind =] theorem right_zero : (0 : SemidirectCoprod C V).right = 0 := by rfl
@[simp, grind =] theorem left_add (p q : SemidirectCoprod C V) :
    (p + q).left = p.left + q.left := by rfl
@[simp, grind =] theorem right_add (p q : SemidirectCoprod C V) :
    (p + q).right = p.right + q.right := by rfl
@[simp, grind =] theorem left_neg (p : SemidirectCoprod C V) : (-p).left = -p.left := by rfl
@[simp, grind =] theorem right_neg (p : SemidirectCoprod C V) : (-p).right = -p.right := by rfl
@[simp, grind =] theorem left_sub (p q : SemidirectCoprod C V) :
    (p - q).left = p.left - q.left := by rfl
@[simp, grind =] theorem right_sub (p q : SemidirectCoprod C V) :
    (p - q).right = p.right - q.right := by rfl
@[simp, grind =] theorem left_smul (r : R) (p : SemidirectCoprod C V) :
    (r • p).left = r • p.left := by rfl
@[simp, grind =] theorem right_smul (r : R) (p : SemidirectCoprod C V) :
    (r • p).right = r • p.right := by rfl

variable (R C V)

/-- Canonical `R`-linear equivalence `SemidirectCoprod C V ≃ₗ[R] C × V`. -/
def equivProd : SemidirectCoprod C V ≃ₗ[R] C × V :=
  { toFun := fun p ↦ (p.left, p.right), invFun := fun p ↦ ⟨p.1, p.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Left `R`-linear inclusion `C →ₗ[R] SemidirectCoprod C V`, `x ↦ ⟨x, 0⟩`. -/
def inl : C →ₗ[R] SemidirectCoprod C V :=
  { toFun := fun x ↦ ⟨x, 0⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }
/-- Right `R`-linear inclusion `V →ₗ[R] SemidirectCoprod C V`, `v ↦ ⟨0, v⟩`. -/
def inr : V →ₗ[R] SemidirectCoprod C V :=
  { toFun := fun v ↦ ⟨0, v⟩, map_add' := fun _ _ ↦ by ext <;> simp,
    map_smul' := fun _ _ ↦ by ext <;> simp }
/-- First `R`-linear projection `SemidirectCoprod C V →ₗ[R] C`, `⟨x, v⟩ ↦ x`. -/
def fst : SemidirectCoprod C V →ₗ[R] C :=
  { toFun := left, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Second `R`-linear projection `SemidirectCoprod C V →ₗ[R] V`, `⟨x, v⟩ ↦ v`. -/
def snd : SemidirectCoprod C V →ₗ[R] V :=
  { toFun := right, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable {R C V}

@[simp, grind =] theorem equivProd_apply (p : SemidirectCoprod C V) :
    equivProd R C V p = (p.left, p.right) := by rfl
@[simp, grind =] theorem equivProd_symm_apply (p : C × V) :
    (equivProd R C V).symm p = ⟨p.1, p.2⟩ := by rfl
@[simp, grind =] theorem inl_apply (x : C) : inl R C V x = ⟨x, 0⟩ := by rfl
@[simp, grind =] theorem inr_apply (v : V) : inr R C V v = ⟨0, v⟩ := by rfl
@[simp, grind =] theorem fst_apply (p : SemidirectCoprod C V) : fst R C V p = p.left := by rfl
@[simp, grind =] theorem snd_apply (p : SemidirectCoprod C V) : snd R C V p = p.right := by rfl
@[simp] theorem fst_comp_inl : fst R C V ∘ₗ inl R C V = LinearMap.id := by ext; rfl
@[simp] theorem snd_comp_inr : snd R C V ∘ₗ inr R C V = LinearMap.id := by ext; rfl
@[simp] theorem fst_comp_inr : fst R C V ∘ₗ inr R C V = 0 := by ext; rfl
@[simp] theorem snd_comp_inl : snd R C V ∘ₗ inl R C V = 0 := by ext; rfl

end Module

section LieCoalgebra

variable {R : Type u} {C : Type v} {V : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]

/-- `LieCoalgebraStruct` on `SemidirectCoprod C V` induced by `[LieCoalgebraStruct R C]` and a
linear coaction map `γ : V →ₗ[R] C ⊗[R] V`. -/
@[expose, instance_reducible]
def lieCoalgebraStruct [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V) :
    LieCoalgebraStruct R (SemidirectCoprod C V) where
  cobracket :=
    TensorProduct.map (equivProd R C V).symm.toLinearMap (equivProd R C V).symm.toLinearMap ∘ₗ
      semidirectCobracket (cobracket (R := R)) γ ∘ₗ (equivProd R C V).toLinearMap

theorem cobracket_lieCoalgebraStruct_apply [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V)
    (p : SemidirectCoprod C V) :
    @cobracket R (SemidirectCoprod C V) _ _ _ (lieCoalgebraStruct γ) p =
      TensorProduct.map (inl R C V) (inl R C V) (cobracket p.left) +
        TensorProduct.map (inl R C V) (inr R C V) (γ p.right) -
        TensorProduct.map (inr R C V) (inl R C V) (TensorProduct.comm R C V (γ p.right)) := by
  have he1 : (equivProd R C V).symm.toLinearMap ∘ₗ LinearMap.inl R C V = inl R C V := by
    ext <;> simp
  have he2 : (equivProd R C V).symm.toLinearMap ∘ₗ LinearMap.inr R C V = inr R C V := by
    ext <;> simp
  change TensorProduct.map (equivProd R C V).symm.toLinearMap (equivProd R C V).symm.toLinearMap
    (semidirectCobracket (cobracket (R := R)) γ (equivProd R C V p)) = _
  rw [equivProd_apply, semidirectCobracket_mk, map_sub, map_add, TensorProduct.map_map,
    TensorProduct.map_map, TensorProduct.map_map, he1, he2]

/-- Semi-direct coproduct `LieCoalgebra R (SemidirectCoprod C V)` constructed from a Lie coalgebra
`[LieCoalgebra R C]` and a corepresentation `hγ : IsCorepresentation γ`. -/
@[expose, instance_reducible]
def lieCoalgebra [LieCoalgebra R C] {γ : V →ₗ[R] C ⊗[R] V} (hγ : IsCorepresentation γ) :
    LieCoalgebra R (SemidirectCoprod C V) :=
  let hprod : IsLieCobracket (semidirectCobracket (cobracket (R := R)) γ) :=
    (isLieCobracket_semidirectCobracket_cobracket_iff γ).mpr hγ
  @LieCoalgebra.ofLinearEquiv R (C × V) (SemidirectCoprod C V) _ _ _ _ _
    (lieCoalgebraOfIsLieCobracket hprod) (equivProd R C V).symm

theorem cobracket_lieCoalgebra_mk [LieCoalgebra R C] {γ : V →ₗ[R] C ⊗[R] V}
    (hγ : IsCorepresentation γ) (x : C) (v : V) :
    @cobracket R (SemidirectCoprod C V) _ _ _ (lieCoalgebra hγ).toLieCoalgebraStruct ⟨x, v⟩ =
      TensorProduct.map (inl R C V) (inl R C V) (cobracket x) +
        TensorProduct.map (inl R C V) (inr R C V) (γ v) -
        TensorProduct.map (inr R C V) (inl R C V) (TensorProduct.comm R C V (γ v)) :=
  cobracket_lieCoalgebraStruct_apply γ ⟨x, v⟩

/-- Left inclusion `inl : C → SemidirectCoprod C V` bundled as a `LieCoalgHom`. -/
def inlLieCoalgHom [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V) :
    @LieCoalgHom R C (SemidirectCoprod C V) _ _ _ _ _ _ (lieCoalgebraStruct γ) :=
  let _ := lieCoalgebraStruct γ
  { toLinearMap := inl R C V
    map_cobracket' := fun x ↦ by rw [cobracket_lieCoalgebraStruct_apply]; simp }

/-- First projection `fst : SemidirectCoprod C V → C` bundled as a `LieCoalgHom`. -/
def fstLieCoalgHom [LieCoalgebraStruct R C] (γ : V →ₗ[R] C ⊗[R] V) :
    @LieCoalgHom R (SemidirectCoprod C V) C _ _ _ _ _ (lieCoalgebraStruct γ) _ :=
  let _ := lieCoalgebraStruct γ
  { toLinearMap := fst R C V
    map_cobracket' := fun p ↦ by
      have hf : fst R C V = LinearMap.fst R C V ∘ₗ (equivProd R C V).toLinearMap := rfl
      change cobracket p.left = TensorProduct.map (fst R C V) (fst R C V)
        (TensorProduct.map (equivProd R C V).symm.toLinearMap (equivProd R C V).symm.toLinearMap
          (semidirectCobracket (cobracket (R := R)) γ (equivProd R C V p)))
      rw [TensorProduct.map_map, hf, LinearMap.comp_assoc, LinearEquiv.comp_symm,
        LinearMap.comp_id, map_fst_fst_semidirectCobracket, equivProd_apply] }

end LieCoalgebra

end SemidirectCoprod

/-! ### 5. Duality between corepresentations and representations -/

section DualRep

variable {R : Type u} {C : Type v} {V : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup V] [Module R V]

private def pairCV (α : Module.Dual R C) (f : Module.Dual R V) : C ⊗[R] V →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map α f

@[simp] private lemma pairCV_tmul (α : Module.Dual R C) (f : Module.Dual R V) (c : C) (v : V) :
    pairCV α f (c ⊗ₜ[R] v) = α c * f v := rfl

private def pairCCV (α β : Module.Dual R C) (f : Module.Dual R V) :
    C ⊗[R] (C ⊗[R] V) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map α (pairCV β f)

@[simp] private lemma pairCCV_tmul (α β : Module.Dual R C) (f : Module.Dual R V)
    (a b : C) (v : V) :
    pairCCV α β f (a ⊗ₜ[R] (b ⊗ₜ[R] v)) = α a * (β b * f v) := rfl

private lemma pairCCV_swapFirstTwo (α β : Module.Dual R C) (f : Module.Dual R V)
    (t : C ⊗[R] (C ⊗[R] V)) :
    pairCCV α β f (TensorProduct.swapFirstTwo R C V t) = pairCCV β α f t := by
  have h : pairCCV α β f ∘ₗ (TensorProduct.swapFirstTwo R C V).toLinearMap = pairCCV β α f :=
    TensorProduct.ext_threefold' fun _ _ _ ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.swapFirstTwo_tmul, pairCCV_tmul]
      ring
  exact congr($h t)

private lemma pairCCV_lTensor (α β : Module.Dual R C) (f : Module.Dual R V)
    (γ : V →ₗ[R] C ⊗[R] V) (w : C ⊗[R] V) :
    pairCCV α β f (γ.lTensor C w) = pairCV α (pairCV β f ∘ₗ γ) w := by
  have h : pairCCV α β f ∘ₗ γ.lTensor C = pairCV α (pairCV β f ∘ₗ γ) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact congr($h w)

private lemma pairCCV_assoc_rTensor (α β : Module.Dual R C) (f : Module.Dual R V)
    (δ : C →ₗ[R] C ⊗[R] C) (w : C ⊗[R] V) :
    pairCCV α β f (TensorProduct.assoc R C C V (δ.rTensor V w)) =
      pairCV (LinearMap.mul' R R ∘ₗ TensorProduct.map α β ∘ₗ δ) f w := by
  have h : pairCCV α β f ∘ₗ (TensorProduct.assoc R C C V).toLinearMap ∘ₗ δ.rTensor V =
      pairCV (LinearMap.mul' R R ∘ₗ TensorProduct.map α β ∘ₗ δ) f := by
    refine TensorProduct.ext' fun c v ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
      pairCV_tmul]
    have hz : pairCCV α β f ∘ₗ (TensorProduct.assoc R C C V).toLinearMap ∘ₗ
          (TensorProduct.mk R (C ⊗[R] C) V).flip v =
        (LinearMap.mulRight R (f v)) ∘ₗ LinearMap.mul' R R ∘ₗ TensorProduct.map α β :=
      TensorProduct.ext' fun _ _ ↦ by simp [mul_assoc]
    exact congr($hz (δ c))
  exact congr($h w)

/-- Contravariant dual action map associated to `γ : V →ₗ[R] C ⊗[R] V`, sending
`α : Module.Dual R C` and `f : Module.Dual R V` to `v ↦ (mul' ∘ (α ⊗ f))(γ v)`. -/
def dualActionMap (γ : V →ₗ[R] C ⊗[R] V) :
    Module.Dual R C →ₗ[R] Module.End R (Module.Dual R V) where
  toFun α :=
    { toFun := fun f ↦ LinearMap.mul' R R ∘ₗ TensorProduct.map α f ∘ₗ γ
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.map_add_right]
      map_smul' := fun _ _ ↦ by ext; simp [TensorProduct.map_smul_right] }
  map_add' _ _ := by ext; simp [TensorProduct.map_add_left]
  map_smul' _ _ := by ext; simp [TensorProduct.map_smul_left]

theorem dualActionMap_def (γ : V →ₗ[R] C ⊗[R] V) (α : Module.Dual R C) (f : Module.Dual R V) :
    dualActionMap γ α f = LinearMap.mul' R R ∘ₗ TensorProduct.map α f ∘ₗ γ := by rfl

@[simp, grind =] theorem dualActionMap_apply (γ : V →ₗ[R] C ⊗[R] V) (α : Module.Dual R C)
    (f : Module.Dual R V) (v : V) :
    dualActionMap γ α f v = LinearMap.mul' R R (TensorProduct.map α f (γ v)) := by rfl

private lemma pairCCV_corep_defect (δ : C →ₗ[R] C ⊗[R] C) (γ : V →ₗ[R] C ⊗[R] V)
    (α β : Module.Dual R C) (f : Module.Dual R V) (v : V) :
    pairCCV α β f (TensorProduct.assoc R C C V (δ.rTensor V (γ v)) -
        (γ.lTensor C (γ v) - TensorProduct.swapFirstTwo R C V (γ.lTensor C (γ v)))) =
      dualActionMap γ (LinearMap.mul' R R ∘ₗ TensorProduct.map α β ∘ₗ δ) f v -
        (dualActionMap γ α (dualActionMap γ β f) v -
          dualActionMap γ β (dualActionMap γ α f) v) := by
  rw [map_sub, map_sub, pairCCV_assoc_rTensor, pairCCV_lTensor, pairCCV_swapFirstTwo,
    pairCCV_lTensor]; rfl

/-- For any corepresentation `γ` of `C`, `dualActionMap γ` intertwines `dualBracket R C α β` with
the commutator of endomorphisms on `Module.Dual R V`. -/
theorem dualActionMap_dualBracket [LieCoalgebraStruct R C] {γ : V →ₗ[R] C ⊗[R] V}
    (hγ : IsCorepresentation γ) (α β : Module.Dual R C) (f : Module.Dual R V) :
    dualActionMap γ (dualBracket R C α β) f =
      dualActionMap γ α (dualActionMap γ β f) - dualActionMap γ β (dualActionMap γ α f) := by
  ext v
  have hp := pairCCV_corep_defect (cobracket (R := R)) γ α β f v
  rw [hγ v, sub_self, map_zero, ← dualBracket_def] at hp
  exact (sub_eq_zero.mp hp.symm)

/-- For an alternating Lie coalgebra `C`, every corepresentation `γ : V →ₗ[R] C ⊗[R] V` induces a
Lie algebra representation `dualActionMap γ` of `Module.Dual R C` on `Module.Dual R V`:
`dualActionMap γ ⁅α, β⁆ f = dualActionMap γ α (dualActionMap γ β f) -
dualActionMap γ β (dualActionMap γ α f)`. -/
theorem dualActionMap_lie [LieCoalgebra R C] [IsAlternating R C] {γ : V →ₗ[R] C ⊗[R] V}
    (hγ : IsCorepresentation γ) (α β : Module.Dual R C) (f : Module.Dual R V) :
    dualActionMap γ ⁅α, β⁆ f =
      dualActionMap γ α (dualActionMap γ β f) - dualActionMap γ β (dualActionMap γ α f) :=
  dualActionMap_dualBracket hγ α β f

/-- Bundled `R`-Lie algebra homomorphism `Module.Dual R C →ₗ⁅R⁆ Module.End R (Module.Dual R V)`
associated to a corepresentation `hγ : IsCorepresentation γ` of an alternating Lie coalgebra `C`. -/
def dualRepOfCorep [LieCoalgebra R C] [IsAlternating R C] {γ : V →ₗ[R] C ⊗[R] V}
    (hγ : IsCorepresentation γ) :
    Module.Dual R C →ₗ⁅R⁆ Module.End R (Module.Dual R V) where
  __ := dualActionMap γ
  map_lie' {α β} := by
    ext f v
    simpa [LieRing.of_associative_ring_bracket, mul_apply_eq_comp] using
      congr($(dualActionMap_lie hγ α β f) v)

theorem dualRepOfCorep_def [LieCoalgebra R C] [IsAlternating R C] {γ : V →ₗ[R] C ⊗[R] V}
    (hγ : IsCorepresentation γ) :
    (dualRepOfCorep hγ).toLinearMap = dualActionMap γ := by rfl

@[simp, grind =] theorem dualRepOfCorep_apply [LieCoalgebra R C] [IsAlternating R C]
    {γ : V →ₗ[R] C ⊗[R] V} (hγ : IsCorepresentation γ) (α : Module.Dual R C)
    (f : Module.Dual R V) (v : V) :
    dualRepOfCorep hγ α f v = LinearMap.mul' R R (TensorProduct.map α f (γ v)) := by rfl

end DualRep

section FieldDuality

private lemma eq_zero_of_forall_pairCCV_eq_zero {K : Type u} {C : Type v} {V : Type w}
    [Field K] [AddCommGroup C] [Module K C] [AddCommGroup V] [Module K V]
    {t : C ⊗[K] (C ⊗[K] V)}
    (h : ∀ (α β : Module.Dual K C) (f : Module.Dual K V), pairCCV α β f t = 0) :
    t = 0 := by
  classical
  let bC := Module.Basis.ofVectorSpace K C
  let bV := Module.Basis.ofVectorSpace K V
  let b3 := bC.tensorProduct (bC.tensorProduct bV)
  apply b3.repr.injective
  rw [map_zero]
  ext ⟨i, j, k⟩
  have hcoord : b3.coord (i, (j, k)) = pairCCV (bC.coord i) (bC.coord j) (bV.coord k) := by
    apply b3.ext
    rintro ⟨i', j', k'⟩
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, b3,
      Module.Basis.tensorProduct_apply, pairCCV_tmul, Finsupp.single_apply]
    by_cases hi : i' = i <;> by_cases hj : j' = j <;> by_cases hk : k' = k <;>
      simp [hi, hj, hk]
  change b3.coord (i, (j, k)) t = 0
  rw [hcoord]
  exact h _ _ _

/-- Over any field `K` (with no finite-dimensionality restriction on `C` or `V`), a linear map
`γ : V →ₗ[K] C ⊗[K] V` is a corepresentation of an alternating Lie coalgebra `C` if and only if
`dualActionMap γ` preserves Lie brackets. -/
theorem isCorepresentation_iff_dualActionMap_lie {K : Type u} {C : Type v} {V : Type w}
    [Field K] [AddCommGroup C] [Module K C] [AddCommGroup V] [Module K V]
    [LieCoalgebra K C] [IsAlternating K C] (γ : V →ₗ[K] C ⊗[K] V) :
    IsCorepresentation γ ↔
      ∀ (α β : Module.Dual K C) (f : Module.Dual K V),
        dualActionMap γ ⁅α, β⁆ f =
          dualActionMap γ α (dualActionMap γ β f) - dualActionMap γ β (dualActionMap γ α f) := by
  refine ⟨dualActionMap_lie, fun h v ↦ ?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_pairCCV_eq_zero
  intro α β f
  rw [pairCCV_corep_defect, ← dualBracket_def]
  have hv := congr($(h α β f) v)
  rw [Module.Dual.lie_def, LinearMap.sub_apply] at hv
  exact sub_eq_zero.mpr hv

end FieldDuality

/-! ### 6. Finite-dimensional transpose Lie cobracket and transpose corepresentation -/

section TransposeCorep

section ActionMap

variable (K : Type u) (L : Type v) (V : Type w) [CommRing K]
  [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- The `K`-linear action map `L ⊗[K] V →ₗ[K] V` sending `x ⊗ₜ u ↦ ⁅x, u⁆`. -/
def lieTensorAction : L ⊗[K] V →ₗ[K] V :=
  TensorProduct.lift (LieModule.toEnd K L V).toLinearMap

theorem lieTensorAction_def :
    lieTensorAction K L V = TensorProduct.lift (LieModule.toEnd K L V).toLinearMap := by rfl

@[simp, grind =] theorem lieTensorAction_tmul (x : L) (u : V) :
    lieTensorAction K L V (x ⊗ₜ[K] u) = ⁅x, u⁆ := by simp [lieTensorAction]

end ActionMap

section Cobracket

variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Transpose Lie cobracket `Module.Dual K L →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K L` of a
finite-dimensional Lie algebra `L` over a field `K`, characterized by pairing `(x, y)` to
`α ⁅x, y⁆`. -/
noncomputable def transposeCobracket :
    Module.Dual K L →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K L :=
  (TensorProduct.dualDistribEquiv K L L).symm.toLinearMap ∘ₗ (lieTensorAction K L L).dualMap

theorem transposeCobracket_def :
    transposeCobracket K L =
      (TensorProduct.dualDistribEquiv K L L).symm.toLinearMap ∘ₗ
        (lieTensorAction K L L).dualMap := by rfl

end Cobracket

section Corep

variable (K : Type u) (L : Type v) (V : Type w) [Field K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]

/-- Transpose corepresentation `Module.Dual K V →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K V` of a
finite-dimensional `L`-representation `V` over a field `K`, characterized by pairing `(x, u)` to
`vStar ⁅x, u⁆`. -/
noncomputable def transposeCorep :
    Module.Dual K V →ₗ[K] Module.Dual K L ⊗[K] Module.Dual K V :=
  (TensorProduct.dualDistribEquiv K L V).symm.toLinearMap ∘ₗ (lieTensorAction K L V).dualMap

theorem transposeCorep_def :
    transposeCorep K L V =
      (TensorProduct.dualDistribEquiv K L V).symm.toLinearMap ∘ₗ
        (lieTensorAction K L V).dualMap := by rfl

variable {K L V}

@[simp, grind =] theorem dualDistrib_transposeCorep_tmul (vStar : Module.Dual K V) (x : L)
    (u : V) :
    TensorProduct.dualDistrib K L V (transposeCorep K L V vStar) (x ⊗ₜ[K] u) = vStar ⁅x, u⁆ := by
  have heq : TensorProduct.dualDistrib K L V (transposeCorep K L V vStar) =
      (lieTensorAction K L V).dualMap vStar := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]
    exact LinearEquiv.apply_symm_apply (TensorProduct.dualDistribEquiv K L V) _
  rw [heq, LinearMap.dualMap_apply, lieTensorAction_tmul]

/-- Pairing `transposeCorep K L V vStar` against evaluation at `(x : L)` and `(u : V)` yields
`vStar ⁅x, u⁆`. -/
@[simp, grind =] theorem mul_map_eval_transposeCorep (vStar : Module.Dual K V) (x : L) (u : V) :
    LinearMap.mul' K K
      (TensorProduct.map (Module.Dual.eval K L x) (Module.Dual.eval K V u)
        (transposeCorep K L V vStar)) = vStar ⁅x, u⁆ := by
  have heq : LinearMap.mul' K K ∘ₗ
        TensorProduct.map (Module.Dual.eval K L x) (Module.Dual.eval K V u) =
      Module.Dual.eval K (L ⊗[K] V) (x ⊗ₜ[K] u) ∘ₗ TensorProduct.dualDistrib K L V :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact (congr($heq (transposeCorep K L V vStar))).trans
    (dualDistrib_transposeCorep_tmul vStar x u)

end Corep

section Laws

variable {K : Type u} {L : Type v} {V : Type w} [Field K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Specializing `transposeCorep K L V` to the adjoint `L`-module `V = L` recovers
`transposeCobracket K L`. -/
theorem transposeCorep_self : transposeCorep K L L = transposeCobracket K L := by rfl

@[simp, grind =] theorem dualDistrib_transposeCobracket_tmul (α : Module.Dual K L) (x y : L) :
    TensorProduct.dualDistrib K L L (transposeCobracket K L α) (x ⊗ₜ[K] y) = α ⁅x, y⁆ :=
  dualDistrib_transposeCorep_tmul α x y

/-- Pairing `transposeCobracket K L α` against evaluation at `x, y : L` yields `α ⁅x, y⁆`. -/
@[simp, grind =] theorem mul_map_eval_transposeCobracket (α : Module.Dual K L) (x y : L) :
    LinearMap.mul' K K
      (TensorProduct.map (Module.Dual.eval K L x) (Module.Dual.eval K L y)
        (transposeCobracket K L α)) = α ⁅x, y⁆ :=
  mul_map_eval_transposeCorep α x y

/-- For any finite-dimensional Lie algebra `L` over a field `K` and finite-dimensional `L`-module
`V`, `transposeCorep K L V` is a corepresentation for `transposeCobracket K L`. -/
theorem isCorepFor_transposeCorep [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] :
    IsCorepFor (transposeCobracket K L) (transposeCorep K L V) := by
  let C := Module.Dual K L
  let W := Module.Dual K V
  let δ := transposeCobracket K L
  let γ := transposeCorep K L V
  let e₂ : C ⊗[K] W ≃ₗ[K] Module.Dual K (L ⊗[K] V) := TensorProduct.dualDistribEquiv K L V
  let e₃ : C ⊗[K] (C ⊗[K] W) ≃ₗ[K] Module.Dual K (L ⊗[K] (L ⊗[K] V)) :=
    TensorProduct.congr (LinearEquiv.refl K C) e₂ ≪≫ₗ
      TensorProduct.dualDistribEquiv K L (L ⊗[K] V)
  have he₃_toLinearMap : e₃.toLinearMap =
      TensorProduct.dualDistrib K L (L ⊗[K] V) ∘ₗ (TensorProduct.dualDistrib K L V).lTensor C := by
    refine TensorProduct.ext_threefold' fun α β f ↦ ?_
    simp only [e₃, e₂, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearMap.lTensor_tmul]
    have h1 : TensorProduct.dualDistribEquiv K L V (β ⊗ₜ[K] f) =
        TensorProduct.dualDistrib K L V (β ⊗ₜ[K] f) :=
      congr($(TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := V)) (β ⊗ₜ[K] f))
    rw [h1]
    exact congr($(TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L ⊗[K] V)) _)
  have he₃_eq_pair : ∀ (x y : L) (u : V) (t : C ⊗[K] (C ⊗[K] W)),
      e₃ t (x ⊗ₜ[K] (y ⊗ₜ[K] u)) =
        pairCCV (Module.Dual.eval K L x) (Module.Dual.eval K L y) (Module.Dual.eval K V u) t := by
    intro x y u t
    have h : Module.Dual.eval K (L ⊗[K] (L ⊗[K] V)) (x ⊗ₜ[K] (y ⊗ₜ[K] u)) ∘ₗ e₃.toLinearMap =
        pairCCV (Module.Dual.eval K L x) (Module.Dual.eval K L y) (Module.Dual.eval K V u) := by
      rw [he₃_toLinearMap]
      exact TensorProduct.ext_threefold' fun α β f ↦ by
        dsimp only [C, W] at α β f ⊢
        simp
    exact congr($h t)
  intro vStar
  apply e₃.injective
  refine TensorProduct.ext_threefold' fun x y u ↦ ?_
  rw [map_sub, LinearMap.sub_apply, he₃_eq_pair, he₃_eq_pair, he₃_eq_pair,
    pairCCV_assoc_rTensor, pairCCV_lTensor, pairCCV_swapFirstTwo, pairCCV_lTensor]
  have h1 : LinearMap.mul' K K ∘ₗ
        TensorProduct.map (Module.Dual.eval K L x) (Module.Dual.eval K L y) ∘ₗ δ =
      Module.Dual.eval K L ⁅x, y⁆ := by
    ext α; exact mul_map_eval_transposeCobracket α x y
  have h2 : ∀ z : L,
      pairCV (Module.Dual.eval K L z) (Module.Dual.eval K V u) ∘ₗ γ =
        Module.Dual.eval K V ⁅z, u⁆ := by
    intro z; ext f; exact mul_map_eval_transposeCorep f z u
  rw [h1, h2 y, h2 x]
  have lhs_eval : pairCV (Module.Dual.eval K L ⁅x, y⁆) (Module.Dual.eval K V u) (γ vStar) =
      vStar ⁅⁅x, y⁆, u⁆ := mul_map_eval_transposeCorep vStar ⁅x, y⁆ u
  have rhs1_eval : pairCV (Module.Dual.eval K L x) (Module.Dual.eval K V ⁅y, u⁆) (γ vStar) =
      vStar ⁅x, ⁅y, u⁆⁆ := mul_map_eval_transposeCorep vStar x ⁅y, u⁆
  have rhs2_eval : pairCV (Module.Dual.eval K L y) (Module.Dual.eval K V ⁅x, u⁆) (γ vStar) =
      vStar ⁅y, ⁅x, u⁆⁆ := mul_map_eval_transposeCorep vStar y ⁅x, u⁆
  rw [lhs_eval, rhs1_eval, rhs2_eval, ← map_sub, leibniz_lie x y u, add_sub_cancel_right]

/-- For any finite-dimensional Lie algebra `L` over a field `K`, `transposeCobracket K L` satisfies
`IsLieCobracket` (making `Module.Dual K L` a Lie coalgebra). -/
theorem isLieCobracket_transposeCobracket :
    IsLieCobracket (transposeCobracket K L) := by
  let C := Module.Dual K L
  let δ := transposeCobracket K L
  have hskew : ∀ α : C, TensorProduct.comm K C C (δ α) = -δ α := by
    intro α
    apply (TensorProduct.dualDistribEquiv K L L).injective
    refine TensorProduct.ext' fun x y ↦ ?_
    have hdd : ∀ w : C ⊗[K] C,
        TensorProduct.dualDistribEquiv K L L w = TensorProduct.dualDistrib K L L w :=
      fun w ↦ congr($(TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := L) (N := L)) w)
    rw [map_neg, LinearMap.neg_apply, hdd, hdd, ← TensorProduct.dualDistrib_apply_comm,
      TensorProduct.comm_tmul, dualDistrib_transposeCobracket_tmul,
      dualDistrib_transposeCobracket_tmul, ← lie_skew y x, map_neg]
  rw [isLieCobracket_iff_right]
  exact ⟨hskew, (isCorepFor_self_iff_cojacobi_right hskew).mp
    (isCorepFor_transposeCorep (K := K) (L := L) (V := L))⟩

end Laws

end TransposeCorep

/-! ### 7. Concrete `[Nontrivial R]` positive and negative witnesses on `AffineLineDual R` -/

namespace AffineLineDual

open _root_.LieCoalgebra.AffineLineDual

section Witnesses

variable {R : Type u} [CommRing R]

variable (R) in
/-- Rank-`1` corepresentation `R →ₗ[R] AffineLineDual R ⊗[R] R` of `AffineLineDual R` sending
`r ↦ r • (e₀ ⊗ₜ 1)`, dual to the `1`-dimensional dilation weight module of
`TauCeti.LieAlgebra.AffineLine R`. -/
def dilationCorep : R →ₗ[R] AffineLineDual R ⊗[R] R :=
  LinearMap.toSpanSingleton R (AffineLineDual R ⊗[R] R) (e₀ R ⊗ₜ[R] (1 : R))

theorem dilationCorep_def :
    dilationCorep R =
      LinearMap.toSpanSingleton R (AffineLineDual R ⊗[R] R) (e₀ R ⊗ₜ[R] (1 : R)) := by rfl

@[simp, grind =] theorem dilationCorep_apply (r : R) :
    dilationCorep R r = r • (e₀ R ⊗ₜ[R] (1 : R)) := by rfl

/-- `dilationCorep R` is a valid corepresentation of `AffineLineDual R` over every commutative ring
`R`. -/
theorem isCorepresentation_dilationCorep : IsCorepresentation (dilationCorep R) := by
  intro r
  rw [dilationCorep_apply, map_smul, map_smul, LinearMap.rTensor_tmul, cobracket_apply, snd_e₀,
    zero_smul, TensorProduct.zero_tmul, map_zero, smul_zero, map_smul, LinearMap.lTensor_tmul,
    dilationCorep_apply, one_smul, map_smul, TensorProduct.swapFirstTwo_tmul, sub_self]

/-- Over any nontrivial commutative ring `R`, `dilationCorep R` is non-zero. -/
theorem dilationCorep_ne_zero [Nontrivial R] : dilationCorep R ≠ 0 := by
  intro h
  have h1 := congr($h 1)
  simp only [dilationCorep_apply, one_smul, LinearMap.zero_apply] at h1
  have hp := congrArg (LinearMap.mul' R R ∘ₗ
    TensorProduct.map (LinearMap.fst R R R) LinearMap.id) h1
  simp at hp

variable (R) in
/-- Linear map `R →ₗ[R] AffineLineDual R ⊗[R] R` sending `r ↦ r • (e₁ ⊗ₜ 1)`, which violates the
corepresentation identity on `AffineLineDual R` over every nontrivial commutative ring `R`. -/
def translationMap : R →ₗ[R] AffineLineDual R ⊗[R] R :=
  LinearMap.toSpanSingleton R (AffineLineDual R ⊗[R] R) (e₁ R ⊗ₜ[R] (1 : R))

theorem translationMap_def :
    translationMap R =
      LinearMap.toSpanSingleton R (AffineLineDual R ⊗[R] R) (e₁ R ⊗ₜ[R] (1 : R)) := by rfl

@[simp, grind =] theorem translationMap_apply (r : R) :
    translationMap R r = r • (e₁ R ⊗ₜ[R] (1 : R)) := by rfl

/-- Over any nontrivial commutative ring `R`, `translationMap R` is *not* a corepresentation of
`AffineLineDual R`. -/
theorem not_isCorepresentation_translationMap [Nontrivial R] :
    ¬ IsCorepresentation (translationMap R) := by
  intro h
  have h1 := h 1
  rw [translationMap_apply, one_smul, LinearMap.rTensor_tmul, cobracket_apply, snd_e₁, one_smul,
    TensorProduct.sub_tmul, map_sub, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul, translationMap_apply, one_smul, TensorProduct.swapFirstTwo_tmul,
    sub_self] at h1
  have hp := congrArg (pairCCV (LinearMap.fst R R R) (LinearMap.snd R R R) LinearMap.id) h1
  simp [pairCCV] at hp

/-- Consequently, over any nontrivial commutative ring `R`, the semi-direct cobracket
`semidirectCobracket cobracket (translationMap R)` is coskew yet fails `IsLieCobracket`. -/
theorem not_isLieCobracket_semidirectCobracket_translationMap [Nontrivial R] :
    ¬ IsLieCobracket (semidirectCobracket (cobracket (R := R)) (translationMap R)) := by
  rw [isLieCobracket_semidirectCobracket_cobracket_iff]
  exact not_isCorepresentation_translationMap

end Witnesses

end AffineLineDual

end LieCoalgebra

end PaperLib

end
