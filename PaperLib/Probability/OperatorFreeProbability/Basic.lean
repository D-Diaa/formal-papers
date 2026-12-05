module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.RealImaginaryPart
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.GapInverse
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Operator-Valued Noncommutative Probability Spaces, Moments, and Cauchy Transforms

Foundations of operator-valued free probability over complex algebras and unital C⋆-algebras:
bimodule and operator conditional expectations (`IsBimoduleExpectation`,
`IsOperatorConditionalExpectation`) with a two-way bridge to `TauCeti.CStarConditionalExpectation`;
operator-valued free independence (`IsFreelyIndependentOver`, `IsFreelyIndependentElementsOver`,
`IsFreelyIndependentSetsOver`) with mixed-moment factorization; operator-valued moments and moment
convergence (`opValMoment`, `opValMomentMultilinear`, `TendstoOpValMoments`); operator half-spaces
(`upperHalfSpace`, `lowerHalfSpace`), the half-space inversion theorem
`mem_upperHalfSpace_isUnit_and_norm_inv_le`, and the operator-valued Cauchy transform
`opValCauchyTransform`; and a matrix witness on `CStarMatrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

* `ProbabilityTheory.IsBimoduleExpectation`, `ProbabilityTheory.isBimoduleExpectation_iff`,
  `ProbabilityTheory.IsBimoduleExpectation.map_inclusion`,
  `ProbabilityTheory.IsBimoduleExpectation.inclusion_injective`,
  `ProbabilityTheory.IsBimoduleExpectation.map_sub_inclusion`,
  `ProbabilityTheory.IsOperatorConditionalExpectation`,
  `ProbabilityTheory.isOperatorConditionalExpectation_iff`,
  `ProbabilityTheory.instIsOperatorConditionalExpectationOfCStarConditionalExpectation`,
  `ProbabilityTheory.IsOperatorConditionalExpectation.toCStarConditionalExpectation`.
* `ProbabilityTheory.IsFreelyIndependentOver`, `ProbabilityTheory.isFreelyIndependentOver_def`,
  `ProbabilityTheory.isFreelyIndependentOver_iff`,
  `ProbabilityTheory.isFreelyIndependentOver_of_subsingleton`,
  `ProbabilityTheory.IsFreelyIndependentOver.mono`,
  `ProbabilityTheory.IsFreelyIndependentOver.comp`,
  `ProbabilityTheory.IsFreelyIndependentOver.apply_mul_of_ne`,
  `ProbabilityTheory.IsFreelyIndependentOver.apply_mul_mul_of_ne`,
  `ProbabilityTheory.IsFreelyIndependentElementsOver`,
  `ProbabilityTheory.IsFreelyIndependentSetsOver`.
* `ProbabilityTheory.opValMoment`, `ProbabilityTheory.opValMoment_def`,
  `ProbabilityTheory.opValMoment_zero`, `ProbabilityTheory.opValMoment_one`,
  `ProbabilityTheory.opValMoment_succ`, `ProbabilityTheory.opValMomentMultilinear`,
  `ProbabilityTheory.TendstoOpValMoments`, `ProbabilityTheory.tendstoOpValMoments_def`,
  `ProbabilityTheory.tendstoOpValMoments_iff`.
* `ProbabilityTheory.upperHalfSpace`, `ProbabilityTheory.lowerHalfSpace`,
  `ProbabilityTheory.mem_upperHalfSpace_iff`, `ProbabilityTheory.mem_lowerHalfSpace_iff`,
  `ProbabilityTheory.isOpen_upperHalfSpace`, `ProbabilityTheory.isOpen_lowerHalfSpace`,
  `ProbabilityTheory.convex_upperHalfSpace`, `ProbabilityTheory.convex_lowerHalfSpace`,
  `ProbabilityTheory.upperHalfSpace_nonempty`, `ProbabilityTheory.lowerHalfSpace_nonempty`,
  `ProbabilityTheory.smul_add_mem_upperHalfSpace`,
  `ProbabilityTheory.sub_selfAdjoint_mem_upperHalfSpace`,
  `ProbabilityTheory.mem_upperHalfSpace_isUnit_and_norm_inv_le`,
  `ProbabilityTheory.opValCauchyTransform`, `ProbabilityTheory.opValCauchyTransform_def`,
  `ProbabilityTheory.opValCauchyTransform_mem_lowerHalfSpace`,
  `ProbabilityTheory.norm_opValCauchyTransform_le`,
  `ProbabilityTheory.differentiableOn_opValCauchyTransform`,
  `ProbabilityTheory.hasSum_opValCauchyTransform`, `ProbabilityTheory.matrixDiagIncl`,
  `ProbabilityTheory.matrixDiagExpectation`,
  `ProbabilityTheory.instIsOperatorConditionalExpectationMatrixDiag`,
  `ProbabilityTheory.opValCauchyTransform_matrixDiag_pauliX`.
-/

public section

open scoped ComplexOrder ComplexStarModule Topology

namespace ProbabilityTheory

/-! ### Conditional expectations and `B`-valued noncommutative probability spaces -/

section ConditionalExpectation
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- Unital `B`-bimodule expectation `E : A →ₗ[ℂ] B` along an algebra inclusion `ι : B →ₐ[ℂ] A`. -/
class IsBimoduleExpectation (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) : Prop where
  /-- The expectation preserves the unit. -/
  map_one : E 1 = 1
  /-- Pulling a left `B`-factor out of `E`. -/
  map_mul_left (b : B) (a : A) : E (ι b * a) = b * E a
  /-- Pulling a right `B`-factor out of `E`. -/
  map_mul_right (a : A) (b : B) : E (a * ι b) = E a * b

attribute [simp] IsBimoduleExpectation.map_mul_left IsBimoduleExpectation.map_mul_right

/-- Characterization of `ProbabilityTheory.IsBimoduleExpectation`. -/
@[simp, grind =] theorem isBimoduleExpectation_iff (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) :
    IsBimoduleExpectation ι E ↔
      E 1 = 1 ∧ (∀ b a, E (ι b * a) = b * E a) ∧ (∀ a b, E (a * ι b) = E a * b) :=
  ⟨fun h ↦ ⟨h.map_one, h.map_mul_left, h.map_mul_right⟩, fun ⟨h1, hl, hr⟩ ↦ ⟨h1, hl, hr⟩⟩

namespace IsBimoduleExpectation
/-- A bimodule expectation retracts the inclusion `ι`. -/
@[simp] theorem map_inclusion {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E]
    (b : B) : E (ι b) = b := by
  simpa [IsBimoduleExpectation.map_one (ι := ι) (E := E)] using
    IsBimoduleExpectation.map_mul_left (ι := ι) (E := E) b 1

/-- Any algebra homomorphism admitting a bimodule expectation is injective. -/
theorem inclusion_injective (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsBimoduleExpectation ι E] :
    Function.Injective ι := Function.LeftInverse.injective (map_inclusion (ι := ι) (E := E))

/-- Subtracting `ι (E a)` centers `a` with respect to `E`. -/
@[simp] theorem map_sub_inclusion {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsBimoduleExpectation ι E]
    (a : A) : E (a - ι (E a)) = 0 := by rw [map_sub, map_inclusion, sub_self]
end IsBimoduleExpectation
end ConditionalExpectation

section OperatorConditionalExpectation
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [LE B]

/-- Operator-valued conditional expectation along `ι : B →⋆ₐ[ℂ] A`: a unital `B`-bimodule
expectation sending every `star a * a` to a nonnegative element of `B`. -/
class IsOperatorConditionalExpectation (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) : Prop
    extends IsBimoduleExpectation ι.toAlgHom E where
  /-- Positivity of `E` on elements of the form `star a * a`. -/
  map_star_mul_self_nonneg (a : A) : 0 ≤ E (star a * a)

/-- Characterization of `ProbabilityTheory.IsOperatorConditionalExpectation`. -/
@[simp, grind =] theorem isOperatorConditionalExpectation_iff (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) :
    IsOperatorConditionalExpectation ι E ↔
      IsBimoduleExpectation ι.toAlgHom E ∧ ∀ a : A, 0 ≤ E (star a * a) :=
  ⟨fun h ↦ ⟨h.toIsBimoduleExpectation, h.map_star_mul_self_nonneg⟩,
   fun ⟨h1, h2⟩ ↦ { toIsBimoduleExpectation := h1, map_star_mul_self_nonneg := h2 }⟩

namespace IsOperatorConditionalExpectation
section
variable {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B} [IsOperatorConditionalExpectation ι E]
/-- Left `B`-bimodule pull-out along a `⋆`-algebra inclusion. -/
@[simp] theorem map_mul_left_star (b : B) (a : A) : E (ι b * a) = b * E a :=
  IsBimoduleExpectation.map_mul_left (ι := ι.toAlgHom) (E := E) b a

/-- Right `B`-bimodule pull-out along a `⋆`-algebra inclusion. -/
@[simp] theorem map_mul_right_star (a : A) (b : B) : E (a * ι b) = E a * b :=
  IsBimoduleExpectation.map_mul_right (ι := ι.toAlgHom) (E := E) a b

/-- Retraction of the `⋆`-algebra inclusion `ι` under an operator conditional expectation. -/
@[simp] theorem map_inclusion_star (b : B) : E (ι b) = b :=
  IsBimoduleExpectation.map_inclusion (ι := ι.toAlgHom) (E := E) b

/-- Centering `a - ι (E a)` vanishes under an operator conditional expectation. -/
@[simp] theorem map_sub_inclusion_star (a : A) : E (a - ι (E a)) = 0 :=
  IsBimoduleExpectation.map_sub_inclusion (ι := ι.toAlgHom) (E := E) a
end
/-- A `⋆`-algebra homomorphism admitting an operator conditional expectation is injective. -/
theorem inclusion_injective_star (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] : Function.Injective ι :=
  IsBimoduleExpectation.inclusion_injective ι.toAlgHom E
end IsOperatorConditionalExpectation
end OperatorConditionalExpectation

section CStarBridge
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every `TauCeti.CStarConditionalExpectation` induces an `IsOperatorConditionalExpectation`. -/
instance instIsOperatorConditionalExpectationOfCStarConditionalExpectation
    (ι : B →⋆ₐ[ℂ] A) (E : TauCeti.CStarConditionalExpectation ι) :
    IsOperatorConditionalExpectation ι E.toLinearMap where
  map_one := E.map_one'
  map_mul_left := E.map_mul_left'
  map_mul_right := E.map_mul_right'
  map_star_mul_self_nonneg a := by
    change 0 ≤ E (star a * a); exact map_nonneg E (star_mul_self_nonneg a)

namespace IsOperatorConditionalExpectation
/-- Bundle an `IsOperatorConditionalExpectation` on C⋆-algebras as a
`TauCeti.CStarConditionalExpectation`. -/
noncomputable def toCStarConditionalExpectation (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [hE : IsOperatorConditionalExpectation ι E] : TauCeti.CStarConditionalExpectation ι where
  toPositiveLinearMap :=
    { toLinearMap := E
      monotone' := fun x y hxy ↦ by
        rw [← sub_nonneg] at hxy ⊢
        obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hxy
        change 0 ≤ E y - E x; rw [← map_sub, hc]; exact hE.map_star_mul_self_nonneg c }
  map_one' := hE.map_one
  map_mul_left' := hE.map_mul_left
  map_mul_right' := hE.map_mul_right

/-- Pointwise evaluation of `toCStarConditionalExpectation` agrees with `E`. -/
@[simp] theorem toCStarConditionalExpectation_apply (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] (a : A) :
    (toCStarConditionalExpectation ι E) a = E a := by rfl

/-- An operator conditional expectation between unital C⋆-algebras preserves nonnegativity. -/
theorem map_nonneg (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E]
    {a : A} (ha : 0 ≤ a) : 0 ≤ E a := _root_.map_nonneg (toCStarConditionalExpectation ι E) ha

/-- An operator conditional expectation between unital C⋆-algebras is monotone. -/
theorem monotone (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E] :
    Monotone E := (toCStarConditionalExpectation ι E).toPositiveLinearMap.monotone

/-- An operator conditional expectation between unital C⋆-algebras preserves `star`. -/
theorem map_star (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E]
    (a : A) : E (star a) = star (E a) :=
  StarHomClass.map_star (toCStarConditionalExpectation ι E) a

/-- An operator conditional expectation between unital C⋆-algebras commutes with `realPart`. -/
theorem map_realPart (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E]
    (a : A) : E (ℜ a : A) = (ℜ (E a) : B) :=
  _root_.map_realPart (toCStarConditionalExpectation ι E) a

/-- An operator conditional expectation between unital C⋆-algebras commutes with `imaginaryPart`. -/
theorem map_imaginaryPart (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E]
    (a : A) : E (ℑ a : A) = (ℑ (E a) : B) :=
  _root_.map_imaginaryPart (toCStarConditionalExpectation ι E) a

/-- An operator conditional expectation between unital C⋆-algebras is contractive. -/
theorem norm_map_le (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E]
    (a : A) : ‖E a‖ ≤ ‖a‖ := (toCStarConditionalExpectation ι E).norm_map_le a

/-- Continuous `ℂ`-linear map view of an operator conditional expectation. -/
noncomputable def toContinuousLinearMap (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] : A →L[ℂ] B :=
  (toCStarConditionalExpectation ι E).toContinuousLinearMap

/-- Pointwise evaluation of `toContinuousLinearMap` agrees with `E`. -/
@[simp] theorem toContinuousLinearMap_apply (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] (a : A) : toContinuousLinearMap ι E a = E a := by
  rw [toContinuousLinearMap, TauCeti.CStarConditionalExpectation.toContinuousLinearMap_apply,
    toCStarConditionalExpectation_apply]

/-- An operator conditional expectation between unital C⋆-algebras is continuous. -/
theorem continuous (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) [IsOperatorConditionalExpectation ι E] :
    Continuous E := by
  have h : ⇑E = ⇑(toContinuousLinearMap ι E) :=
    funext fun a ↦ (toContinuousLinearMap_apply ι E a).symm
  rw [h]; exact (toContinuousLinearMap ι E).continuous
end IsOperatorConditionalExpectation
end CStarBridge

/-! ### Operator-valued free independence -/

section FreeIndependenceSemiring
variable {A B κ κ' : Type*} [Semiring A] [Algebra ℂ A]

/-- Subalgebras `S : κ → Subalgebra ℂ A` are *freely independent over `E`* if
`E (a₁ * ⋯ * aₙ) = 0` for every nonempty alternating word with `aⱼ ∈ S iⱼ` and `E aⱼ = 0`. -/
def IsFreelyIndependentOver [AddCommMonoid B] [Module ℂ B]
    (E : A →ₗ[ℂ] B) (S : κ → Subalgebra ℂ A) : Prop :=
  ∀ w : List (κ × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
    (∀ x ∈ w, x.2 ∈ S x.1) → (∀ x ∈ w, E x.2 = 0) → E (w.map Prod.snd).prod = 0

/-- Definitional unfolding of `ProbabilityTheory.IsFreelyIndependentOver`. -/
theorem isFreelyIndependentOver_def [AddCommMonoid B] [Module ℂ B]
    (E : A →ₗ[ℂ] B) (S : κ → Subalgebra ℂ A) : IsFreelyIndependentOver E S =
      (∀ w : List (κ × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
        (∀ x ∈ w, x.2 ∈ S x.1) → (∀ x ∈ w, E x.2 = 0) → E (w.map Prod.snd).prod = 0) := by rfl

/-- Characterization of `ProbabilityTheory.IsFreelyIndependentOver`. -/
@[simp, grind =] theorem isFreelyIndependentOver_iff [AddCommMonoid B] [Module ℂ B]
    {E : A →ₗ[ℂ] B} {S : κ → Subalgebra ℂ A} : IsFreelyIndependentOver E S ↔
      ∀ w : List (κ × A), w ≠ [] → (w.map Prod.fst).IsChain (· ≠ ·) →
        (∀ x ∈ w, x.2 ∈ S x.1) → (∀ x ∈ w, E x.2 = 0) → E (w.map Prod.snd).prod = 0 := Iff.rfl

/-- Any family of subalgebras indexed by a subsingleton type is freely independent over `E`. -/
theorem isFreelyIndependentOver_of_subsingleton [AddCommMonoid B] [Module ℂ B]
    [Subsingleton κ] (E : A →ₗ[ℂ] B) (S : κ → Subalgebra ℂ A) : IsFreelyIndependentOver E S := by
  rintro (_ | ⟨x, _ | ⟨y, w⟩⟩) hne halt - hc
  · exact (hne rfl).elim
  · simpa using hc x (by simp)
  · simp only [List.map_cons, List.isChain_cons_cons] at halt
    exact (halt.1 (Subsingleton.elim _ _)).elim

namespace IsFreelyIndependentOver
variable [AddCommMonoid B] [Module ℂ B] {E : A →ₗ[ℂ] B} {S T : κ → Subalgebra ℂ A}
/-- Operator-valued free independence passes to smaller subalgebras. -/
theorem mono (h : IsFreelyIndependentOver E S) (hTS : ∀ i, T i ≤ S i) :
    IsFreelyIndependentOver E T :=
  fun w hne halt hw hc ↦ h w hne halt (fun x hx ↦ hTS _ (hw x hx)) hc

/-- Operator-valued free independence passes to subfamilies along an injective reindexing. -/
theorem comp (h : IsFreelyIndependentOver E S) {e : κ' → κ} (he : Function.Injective e) :
    IsFreelyIndependentOver E (S ∘ e) := by
  intro w hne halt hw hc
  simpa [List.map_map, Prod.map_snd'] using
    h (w.map (Prod.map e id)) (by simpa using hne)
      (by simpa [List.map_map, List.isChain_map, he.ne_iff] using halt)
      (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hw y hy)
      (fun _ hx ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hc y hy)
end IsFreelyIndependentOver

variable [Semiring B] [Algebra ℂ B]

/-- Elements `a : κ → A` are *freely independent over `(ι, E)`* when the unital subalgebras
`Algebra.adjoin ℂ (insert (a i) (Set.range ι))` are freely independent over `E`. -/
def IsFreelyIndependentElementsOver (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) : Prop :=
  IsFreelyIndependentOver E fun i ↦ Algebra.adjoin ℂ (insert (a i) (Set.range ι))

/-- Definitional unfolding of `ProbabilityTheory.IsFreelyIndependentElementsOver`. -/
theorem isFreelyIndependentElementsOver_def (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) :
    IsFreelyIndependentElementsOver ι E a =
      IsFreelyIndependentOver E fun i ↦ Algebra.adjoin ℂ (insert (a i) (Set.range ι)) := by rfl

/-- Characterization of `ProbabilityTheory.IsFreelyIndependentElementsOver`. -/
@[simp, grind =] theorem isFreelyIndependentElementsOver_iff {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    {a : κ → A} : IsFreelyIndependentElementsOver ι E a ↔
      IsFreelyIndependentOver E fun i ↦ Algebra.adjoin ℂ (insert (a i) (Set.range ι)) := Iff.rfl

/-- Every family of elements indexed by a subsingleton type is freely independent over `(ι, E)`. -/
theorem isFreelyIndependentElementsOver_of_subsingleton [Subsingleton κ]
    (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) : IsFreelyIndependentElementsOver ι E a :=
  isFreelyIndependentOver_of_subsingleton E _

/-- Injective reindexing preserves operator-valued free independence of elements. -/
theorem IsFreelyIndependentElementsOver.comp {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {a : κ → A}
    (h : IsFreelyIndependentElementsOver ι E a) {e : κ' → κ} (he : Function.Injective e) :
    IsFreelyIndependentElementsOver ι E (a ∘ e) := IsFreelyIndependentOver.comp h he

/-- Subsets `X : κ → Set A` are *freely independent over `(ι, E)`* when the unital subalgebras
`Algebra.adjoin ℂ (X i ∪ Set.range ι)` are freely independent over `E`. -/
def IsFreelyIndependentSetsOver (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (X : κ → Set A) : Prop :=
  IsFreelyIndependentOver E fun i ↦ Algebra.adjoin ℂ (X i ∪ Set.range ι)

/-- Definitional unfolding of `ProbabilityTheory.IsFreelyIndependentSetsOver`. -/
theorem isFreelyIndependentSetsOver_def (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (X : κ → Set A) :
    IsFreelyIndependentSetsOver ι E X =
      IsFreelyIndependentOver E fun i ↦ Algebra.adjoin ℂ (X i ∪ Set.range ι) := by rfl

/-- Characterization of `ProbabilityTheory.IsFreelyIndependentSetsOver`. -/
@[simp, grind =] theorem isFreelyIndependentSetsOver_iff {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    {X : κ → Set A} : IsFreelyIndependentSetsOver ι E X ↔
      IsFreelyIndependentOver E fun i ↦ Algebra.adjoin ℂ (X i ∪ Set.range ι) := Iff.rfl

/-- Every family of sets indexed by a subsingleton type is freely independent over `(ι, E)`. -/
theorem isFreelyIndependentSetsOver_of_subsingleton [Subsingleton κ]
    (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (X : κ → Set A) : IsFreelyIndependentSetsOver ι E X :=
  isFreelyIndependentOver_of_subsingleton E _

/-- Operator-valued free independence of sets passes to smaller subsets. -/
theorem IsFreelyIndependentSetsOver.mono {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {X Y : κ → Set A}
    (h : IsFreelyIndependentSetsOver ι E X) (hYX : ∀ i, Y i ⊆ X i) :
    IsFreelyIndependentSetsOver ι E Y :=
  IsFreelyIndependentOver.mono h fun i ↦ Algebra.adjoin_mono (Set.union_subset_union_left _ (hYX i))

/-- Injective reindexing preserves operator-valued free independence of sets. -/
theorem IsFreelyIndependentSetsOver.comp {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {X : κ → Set A}
    (h : IsFreelyIndependentSetsOver ι E X) {e : κ' → κ} (he : Function.Injective e) :
    IsFreelyIndependentSetsOver ι E (X ∘ e) := IsFreelyIndependentOver.comp h he

/-- Free independence of elements coincides with free independence of their singleton sets. -/
theorem isFreelyIndependentElementsOver_iff_sets (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : κ → A) :
    IsFreelyIndependentElementsOver ι E a ↔ IsFreelyIndependentSetsOver ι E fun i ↦ {a i} := by
  simp [isFreelyIndependentElementsOver_iff, isFreelyIndependentSetsOver_iff, Set.singleton_union]
end FreeIndependenceSemiring

section FreeIndependenceRing
variable {A B κ : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
namespace IsFreelyIndependentOver
variable {E : A →ₗ[ℂ] B} {S : κ → Subalgebra ℂ A}

/-- First mixed moment factorization for operator-valued free subalgebras. -/
theorem apply_mul_of_ne (h : IsFreelyIndependentOver E S) {ι : B →ₐ[ℂ] A}
    [IsBimoduleExpectation ι E] {i j : κ} (hij : i ≠ j)
    (hi : Set.range ι ⊆ S i) (hj : Set.range ι ⊆ S j) {x y : A} (hx : x ∈ S i) (hy : y ∈ S j) :
    E (x * y) = E x * E y := by
  have h0 := h [(i, x - ι (E x)), (j, y - ι (E y))] (by simp) (by simpa using hij)
    (fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact sub_mem hx (hi ⟨E x, rfl⟩)
      · rw [List.mem_singleton.mp hz']; exact sub_mem hy (hj ⟨E y, rfl⟩))
    (fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · simp
      · rw [List.mem_singleton.mp hz']; simp)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sub_mul,
    mul_sub, map_sub, ← map_mul ι, IsBimoduleExpectation.map_mul_left,
    IsBimoduleExpectation.map_mul_right, IsBimoduleExpectation.map_inclusion] at h0
  rwa [sub_self, sub_zero, sub_eq_zero] at h0

/-- Second-order alternating moment identity for operator-valued free subalgebras:
`E (x * y * x') = E (x * ι (E y) * x')` for `x, x' ∈ S i`, `y ∈ S j`, `i ≠ j`. -/
theorem apply_mul_mul_of_ne (h : IsFreelyIndependentOver E S) {ι : B →ₐ[ℂ] A}
    [IsBimoduleExpectation ι E] {i j : κ} (hij : i ≠ j)
    (hi : Set.range ι ⊆ S i) (hj : Set.range ι ⊆ S j)
    {x y x' : A} (hx : x ∈ S i) (hy : y ∈ S j) (hx' : x' ∈ S i) :
    E (x * y * x') = E (x * ι (E y) * x') := by
  have h0 := h [(i, x - ι (E x)), (j, y - ι (E y)), (i, x' - ι (E x'))]
    (by simp) (by simp [hij, hij.symm])
    (fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact sub_mem hx (hi ⟨E x, rfl⟩)
      · rcases List.mem_cons.mp hz' with rfl | hz''
        · exact sub_mem hy (hj ⟨E y, rfl⟩)
        · rw [List.mem_singleton.mp hz'']; exact sub_mem hx' (hi ⟨E x', rfl⟩))
    (fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · simp
      · rcases List.mem_cons.mp hz' with rfl | hz''
        · simp
        · rw [List.mem_singleton.mp hz'']; simp)
  have hxy : E (x * y) = E x * E y := h.apply_mul_of_ne hij hi hj hx hy
  have hyx' : E (y * x') = E y * E x' := h.apply_mul_of_ne hij.symm hj hi hy hx'
  have hexp : (x - ι (E x)) * (y - ι (E y)) * (x' - ι (E x')) =
      x * y * x' - x * y * ι (E x') - x * ι (E y) * x' + x * ι (E y * E x') -
        ι (E x) * (y * x') + ι (E x) * y * ι (E x') + ι (E x * E y) * x' -
          ι (E x * E y * E x') := by simp only [map_mul]; noncomm_ring
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc] at h0
  rw [hexp, map_sub, map_add, map_add, map_sub, map_add, map_sub, map_sub,
    IsBimoduleExpectation.map_mul_right, hxy, IsBimoduleExpectation.map_mul_right, mul_assoc,
    IsBimoduleExpectation.map_mul_left, hyx', mul_assoc, IsBimoduleExpectation.map_mul_right,
    IsBimoduleExpectation.map_mul_left, IsBimoduleExpectation.map_mul_left,
    IsBimoduleExpectation.map_inclusion] at h0
  have hsub : E (x * y * x') - E (x * ι (E y) * x') = 0 := by
    simp only [mul_assoc] at h0 ⊢; rw [← h0]; abel
  exact sub_eq_zero.mp hsub
end IsFreelyIndependentOver

namespace IsFreelyIndependentElementsOver
variable {ι : B →ₐ[ℂ] A} {E : A →ₗ[ℂ] B} {a : κ → A} [IsBimoduleExpectation ι E]
/-- First mixed moment factorization for freely independent elements over `(ι, E)`. -/
theorem apply_mul_of_ne (h : IsFreelyIndependentElementsOver ι E a) {i j : κ} (hij : i ≠ j) :
    E (a i * a j) = E (a i) * E (a j) :=
  IsFreelyIndependentOver.apply_mul_of_ne h hij
    (Set.Subset.trans (Set.subset_insert _ _) Algebra.subset_adjoin)
    (Set.Subset.trans (Set.subset_insert _ _) Algebra.subset_adjoin)
    (Algebra.subset_adjoin (Set.mem_insert _ _)) (Algebra.subset_adjoin (Set.mem_insert _ _))

/-- Second-order alternating moment identity for freely independent elements over `(ι, E)`. -/
theorem apply_mul_mul_of_ne (h : IsFreelyIndependentElementsOver ι E a) {i j : κ} (hij : i ≠ j) :
    E (a i * a j * a i) = E (a i * ι (E (a j)) * a i) :=
  IsFreelyIndependentOver.apply_mul_mul_of_ne h hij
    (Set.Subset.trans (Set.subset_insert _ _) Algebra.subset_adjoin)
    (Set.Subset.trans (Set.subset_insert _ _) Algebra.subset_adjoin)
    (Algebra.subset_adjoin (Set.mem_insert _ _)) (Algebra.subset_adjoin (Set.mem_insert _ _))
    (Algebra.subset_adjoin (Set.mem_insert _ _))
end IsFreelyIndependentElementsOver
end FreeIndependenceRing

/-! ### Operator-valued moments and convergence in moments -/

section Moments
variable {A B : Type*} [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B]

/-- The `(n + 1)`-th operator-valued moment `E (a * ι (b 0) * a * ⋯ * ι (b (n - 1)) * a)`. -/
def opValMoment (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (n : ℕ) (b : Fin n → B) : B :=
  E (a * (List.ofFn fun i : Fin n ↦ ι (b i) * a).prod)

/-- Definitional unfolding of `ProbabilityTheory.opValMoment`. -/
theorem opValMoment_def (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (n : ℕ) (b : Fin n → B) :
    opValMoment ι E a n b = E (a * (List.ofFn fun i : Fin n ↦ ι (b i) * a).prod) := by rfl

/-- The zeroth (first-order) operator-valued moment evaluates to `E a`. -/
@[simp] theorem opValMoment_zero (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (b : Fin 0 → B) :
    opValMoment ι E a 0 b = E a := by simp [opValMoment]

/-- The first (second-order) operator-valued moment evaluates to `E (a * ι (b 0) * a)`. -/
@[simp] theorem opValMoment_one (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (b : Fin 1 → B) :
    opValMoment ι E a 1 b = E (a * ι (b 0) * a) := by simp [opValMoment, mul_assoc]

/-- Recursive expansion of `opValMoment` at `n + 1` along index `0`. -/
theorem opValMoment_succ (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (n : ℕ) (b : Fin (n + 1) → B) :
    opValMoment ι E a (n + 1) b =
      E (a * ι (b 0) * (a * (List.ofFn fun i : Fin n ↦ ι (b i.succ) * a).prod)) := by
  simp only [opValMoment, List.ofFn_succ, List.prod_cons]; congr 1; noncomm_ring

private lemma opValWord_update_add (ι : B →ₐ[ℂ] A) (a : A) :
    ∀ (n : ℕ) [DecidableEq (Fin n)] (b : Fin n → B) (i : Fin n) (x y : B),
      (List.ofFn fun j : Fin n ↦ ι (Function.update b i (x + y) j) * a).prod =
        (List.ofFn fun j : Fin n ↦ ι (Function.update b i x j) * a).prod +
          (List.ofFn fun j : Fin n ↦ ι (Function.update b i y j) * a).prod
  | 0, _, _, i, _, _ => Fin.elim0 i
  | n + 1, _, b, i, x, y => by
    induction i using Fin.cases with
    | zero =>
      have htail (z : B) : (fun k : Fin n ↦ ι (Function.update b 0 z k.succ) * a) =
          (fun k : Fin n ↦ ι (b k.succ) * a) := funext fun k ↦ by simp
      simp only [List.ofFn_succ, List.prod_cons, Function.update_self, map_add, add_mul, htail]
    | succ j =>
      have hsub (z : B) : (fun k : Fin n ↦ ι (Function.update b j.succ z k.succ) * a) =
          (fun k : Fin n ↦ ι (Function.update (b ∘ Fin.succ) j z k) * a) :=
        funext fun k ↦ by simp only [Function.update_apply, Fin.succ_inj, Function.comp_apply]
      simp only [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        hsub, opValWord_update_add ι a n (b ∘ Fin.succ) j x y, mul_add]

private lemma opValWord_update_smul (ι : B →ₐ[ℂ] A) (a : A) :
    ∀ (n : ℕ) [DecidableEq (Fin n)] (b : Fin n → B) (i : Fin n) (c : ℂ) (x : B),
      (List.ofFn fun j : Fin n ↦ ι (Function.update b i (c • x) j) * a).prod =
        c • (List.ofFn fun j : Fin n ↦ ι (Function.update b i x j) * a).prod
  | 0, _, _, i, _, _ => Fin.elim0 i
  | n + 1, _, b, i, c, x => by
    induction i using Fin.cases with
    | zero =>
      have htail (z : B) : (fun k : Fin n ↦ ι (Function.update b 0 z k.succ) * a) =
          (fun k : Fin n ↦ ι (b k.succ) * a) := funext fun k ↦ by simp
      simp only [List.ofFn_succ, List.prod_cons, Function.update_self, map_smul, smul_mul_assoc,
        htail]
    | succ j =>
      have hsub (z : B) : (fun k : Fin n ↦ ι (Function.update b j.succ z k.succ) * a) =
          (fun k : Fin n ↦ ι (Function.update (b ∘ Fin.succ) j z k) * a) :=
        funext fun k ↦ by simp only [Function.update_apply, Fin.succ_inj, Function.comp_apply]
      simp only [List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero j).symm,
        hsub, opValWord_update_smul ι a n (b ∘ Fin.succ) j c x, mul_smul_comm]

/-- The `(n + 1)`-th operator-valued moment of `a` packaged as a `ℂ`-multilinear map `Bⁿ → B`. -/
def opValMomentMultilinear (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (n : ℕ) :
    (Fin n → B) →ₘₗ[ℂ] B where
  toFun := opValMoment ι E a n
  map_update_add' b i x y := by
    rw [opValMoment_def, opValMoment_def, opValMoment_def, opValWord_update_add ι a n b i x y,
      mul_add, map_add]
  map_update_smul' b i c x := by
    rw [opValMoment_def, opValMoment_def, opValWord_update_smul ι a n b i c x,
      mul_smul_comm, map_smul, RingHom.id_apply]

/-- Pointwise evaluation of `ProbabilityTheory.opValMomentMultilinear`. -/
@[simp] theorem opValMomentMultilinear_apply (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (n : ℕ)
    (b : Fin n → B) : opValMomentMultilinear ι E a n b = opValMoment ι E a n b := by rfl

/-- Convergence in operator-valued moments: `aSeq m` converges to `a` in moments over `(ι, E)`. -/
def TendstoOpValMoments [TopologicalSpace B] (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    (aSeq : ℕ → A) (a : A) : Prop :=
  ∀ (n : ℕ) (b : Fin n → B),
    Filter.Tendsto (fun m ↦ opValMoment ι E (aSeq m) n b) Filter.atTop (𝓝 (opValMoment ι E a n b))

/-- Definitional unfolding of `ProbabilityTheory.TendstoOpValMoments`. -/
theorem tendstoOpValMoments_def [TopologicalSpace B] (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    (aSeq : ℕ → A) (a : A) : TendstoOpValMoments ι E aSeq a = (∀ (n : ℕ) (b : Fin n → B),
      Filter.Tendsto (fun m ↦ opValMoment ι E (aSeq m) n b) Filter.atTop
        (𝓝 (opValMoment ι E a n b))) := by rfl

/-- Characterization of `ProbabilityTheory.TendstoOpValMoments`. -/
@[simp, grind =] theorem tendstoOpValMoments_iff [TopologicalSpace B] {ι : B →ₐ[ℂ] A}
    {E : A →ₗ[ℂ] B} {aSeq : ℕ → A} {a : A} : TendstoOpValMoments ι E aSeq a ↔
      ∀ (n : ℕ) (b : Fin n → B), Filter.Tendsto (fun m ↦ opValMoment ι E (aSeq m) n b)
        Filter.atTop (𝓝 (opValMoment ι E a n b)) := Iff.rfl
end Moments

section NormedMoments
variable {A B : Type*} [Semiring A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
/-- Over a normed algebra `B`, convergence in operator-valued moments is norm convergence to `0`. -/
theorem tendstoOpValMoments_iff_norm (ι : B →ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (aSeq : ℕ → A) (a : A) :
    TendstoOpValMoments ι E aSeq a ↔ ∀ (n : ℕ) (b : Fin n → B), Filter.Tendsto
      (fun m ↦ ‖opValMoment ι E (aSeq m) n b - opValMoment ι E a n b‖) Filter.atTop (𝓝 0) := by
  rw [tendstoOpValMoments_iff]; exact forall₂_congr fun _ _ ↦ tendsto_iff_norm_sub_tendsto_zero
end NormedMoments

/-! ### Operator half-spaces and the half-space inversion theorem -/

section HalfSpaceHelpers

private lemma ringInverse_eq_of_mul_eq_one {A : Type*} [Ring A] {a b : A}
    (ha : IsUnit a) (h : a * b = 1) : Ring.inverse a = b := by
  calc Ring.inverse a = Ring.inverse a * (a * b) := by rw [h, mul_one]
    _ = (Ring.inverse a * a) * b := by rw [mul_assoc]
    _ = b := by rw [Ring.inverse_mul_cancel a ha, one_mul]

private lemma isUnit_smul_one_and_inv {A : Type*} [CStarAlgebra A] {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : A)) ∧ Ring.inverse (c • (1 : A)) = c⁻¹ • (1 : A) := by
  have h1 : (c • (1 : A)) * (c⁻¹ • (1 : A)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, one_mul]
  have h2 : (c⁻¹ • (1 : A)) * (c • (1 : A)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, one_mul]
  have hu : IsUnit (c • (1 : A)) := ⟨⟨c • (1 : A), c⁻¹ • (1 : A), h1, h2⟩, rfl⟩
  exact ⟨hu, ringInverse_eq_of_mul_eq_one hu h1⟩

private lemma isSelfAdjoint_gap_of_smul_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {z : A} {c : ℝ} (hz : IsSelfAdjoint z) (hc : 0 < c)
    (hle : c • (1 : A) ≤ z) : IsUnit z ∧ ‖Ring.inverse z‖ ≤ c⁻¹ :=
  IsometricContinuousFunctionalCalculus.isUnit_and_norm_ringInverse_le (𝕜 := ℝ) hz hc fun t ht ↦ by
    have hspec : algebraMap ℝ A c ≤ z := by simpa [Algebra.algebraMap_eq_smul_one] using hle
    rw [algebraMap_le_iff_le_spectrum] at hspec
    simpa [Real.norm_eq_abs] using (hspec t ht).trans (le_abs_self t)

private lemma smul_inv_le_ringInverse {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {z : A} {c : ℝ} (hz : IsStrictlyPositive z) (hc : 0 < c)
    (hle : z ≤ c • (1 : A)) : c⁻¹ • (1 : A) ≤ Ring.inverse z := by
  have h := CStarAlgebra.ringInverse_le_ringInverse hle hz
  rwa [(isUnit_smul_one_and_inv hc.ne').2] at h

private lemma selfAdjoint_add_I_inv {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {h : A} (hh : IsSelfAdjoint h) :
    let q := h * h + 1; let q_inv := Ring.inverse q; let w_inv := (h - Complex.I • 1) * q_inv
    IsUnit (h + Complex.I • 1) ∧ Ring.inverse (h + Complex.I • 1) = w_inv ∧ ‖w_inv‖ ≤ 1 ∧
      IsStrictlyPositive q ∧ IsSelfAdjoint q_inv ∧ Commute h q_inv := by
  intro q q_inv w_inv
  have h1_le_q : (1 : A) ≤ q := by
    simpa [q] using add_le_add_right
      (by simpa [hh.star_eq] using star_mul_self_nonneg h : (0 : A) ≤ h * h) 1
  have hq_sa : IsSelfAdjoint q := by
    simp only [q, IsSelfAdjoint, star_add, star_mul, hh.star_eq, star_one]
  have hq_sp : IsStrictlyPositive q :=
    (IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩).of_le h1_le_q
  have hq_gap := isSelfAdjoint_gap_of_smul_le hq_sa zero_lt_one (by simpa using h1_le_q)
  have hq_inv_sa : IsSelfAdjoint q_inv := hq_sp.ringInverse.isSelfAdjoint
  have hcomm_hq : Commute h q := by
    simp only [Commute, SemiconjBy, q, mul_add, add_mul, mul_one, one_mul, mul_assoc]
  have hcomm_h_qinv : Commute h q_inv := by
    obtain ⟨qu, hqu⟩ := hq_gap.1
    rw [show q_inv = (↑qu⁻¹ : A) by simp only [q_inv, ← hqu, Ring.inverse_unit]]
    exact (hqu ▸ hcomm_hq).units_inv_right
  have hw_mul_conj : (h + Complex.I • 1) * (h - Complex.I • 1) = q := by
    simp only [q, mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  have hconj_mul_w : (h - Complex.I • 1) * (h + Complex.I • 1) = q := by
    simp only [q, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  have hw_mul_inv : (h + Complex.I • 1) * w_inv = 1 := by
    calc (h + Complex.I • 1) * w_inv = ((h + Complex.I • 1) * (h - Complex.I • 1)) * q_inv := by
          simp [w_inv, mul_assoc]
      _ = 1 := by rw [hw_mul_conj, Ring.mul_inverse_cancel q hq_gap.1]
  have hinv_mul_w : w_inv * (h + Complex.I • 1) = 1 := by
    have hcomm_conj : Commute (h - Complex.I • 1) q_inv :=
      hcomm_h_qinv.sub_left (by simp [Commute, SemiconjBy])
    calc w_inv * (h + Complex.I • 1) = q_inv * ((h - Complex.I • 1) * (h + Complex.I • 1)) := by
          simp only [w_inv, ← mul_assoc, hcomm_conj.eq]
      _ = 1 := by rw [hconj_mul_w, Ring.inverse_mul_cancel q hq_gap.1]
  have hw_unit : IsUnit (h + Complex.I • 1) :=
    ⟨⟨h + Complex.I • 1, w_inv, hw_mul_inv, hinv_mul_w⟩, rfl⟩
  have hw_inv_norm : ‖w_inv‖ ≤ 1 := by
    have hstar_w : star w_inv = q_inv * (h + Complex.I • 1) := by
      simp only [w_inv, star_mul, star_sub, star_smul, Complex.star_def, Complex.conj_I,
        hh.star_eq, hq_inv_sa.star_eq, star_one, neg_smul, sub_neg_eq_add]
    have hsq : ‖w_inv‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hstar_w, mul_assoc, hw_mul_inv, mul_one]
      simpa using hq_gap.2
    nlinarith [norm_nonneg w_inv]
  exact ⟨hw_unit, ringInverse_eq_of_mul_eq_one hw_unit hw_mul_inv, hw_inv_norm,
    hq_sp, hq_inv_sa, hcomm_h_qinv⟩

end HalfSpaceHelpers

section HalfSpaces
/-- The operator upper half-space $\mathbb{H}^+(A) = \{a \in A \mid \exists \varepsilon > 0,\
\varepsilon \cdot 1 \le \Im a\}$. -/
def upperHalfSpace (A : Type*) [CStarAlgebra A] [PartialOrder A] : Set A :=
  {a : A | ∃ ε : ℝ, 0 < ε ∧ ε • (1 : A) ≤ (imaginaryPart a : A)}

/-- The operator lower half-space $\mathbb{H}^-(A) = -\mathbb{H}^+(A)$. -/
def lowerHalfSpace (A : Type*) [CStarAlgebra A] [PartialOrder A] : Set A :=
  {a : A | -a ∈ upperHalfSpace A}

/-- Definitional unfolding of `ProbabilityTheory.upperHalfSpace`. -/
theorem upperHalfSpace_def (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    upperHalfSpace A = {a : A | ∃ ε : ℝ, 0 < ε ∧ ε • (1 : A) ≤ (imaginaryPart a : A)} := by rfl

/-- Definitional unfolding of `ProbabilityTheory.lowerHalfSpace`. -/
theorem lowerHalfSpace_def (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    lowerHalfSpace A = {a : A | -a ∈ upperHalfSpace A} := by rfl
section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A]
/-- Membership characterization for `ProbabilityTheory.upperHalfSpace`. -/
@[simp, grind =] theorem mem_upperHalfSpace_iff {a : A} :
    a ∈ upperHalfSpace A ↔ ∃ ε : ℝ, 0 < ε ∧ ε • (1 : A) ≤ (imaginaryPart a : A) := Iff.rfl

/-- Negating flips `lowerHalfSpace` and `upperHalfSpace`. -/
theorem neg_mem_upperHalfSpace_iff {a : A} : -a ∈ upperHalfSpace A ↔ a ∈ lowerHalfSpace A := Iff.rfl

/-- Negating flips `upperHalfSpace` and `lowerHalfSpace`. -/
theorem neg_mem_lowerHalfSpace_iff {a : A} : -a ∈ lowerHalfSpace A ↔ a ∈ upperHalfSpace A := by
  simp [lowerHalfSpace]

/-- `Complex.I • (1 : A)` always belongs to `upperHalfSpace A`. -/
theorem I_smul_one_mem_upperHalfSpace : Complex.I • (1 : A) ∈ upperHalfSpace A :=
  mem_upperHalfSpace_iff.mpr ⟨1, one_pos, by simp⟩

/-- Scalar multiples `z • 1` with `0 < z.im` lie in `upperHalfSpace A`. -/
theorem complex_smul_one_mem_upperHalfSpace {z : ℂ} (hz : 0 < z.im) :
    z • (1 : A) ∈ upperHalfSpace A :=
  mem_upperHalfSpace_iff.mpr ⟨z.im, hz, by
    simp [imaginaryPart_smul, (IsSelfAdjoint.one A).imaginaryPart]⟩

/-- Subtracting a self-adjoint element preserves membership in `upperHalfSpace A`. -/
theorem sub_selfAdjoint_mem_upperHalfSpace {a b : A}
    (ha : a ∈ upperHalfSpace A) (hb : IsSelfAdjoint b) : a - b ∈ upperHalfSpace A := by
  obtain ⟨ε, hε, haIm⟩ := mem_upperHalfSpace_iff.mp ha
  exact mem_upperHalfSpace_iff.mpr ⟨ε, hε, by simpa [hb.imaginaryPart] using haIm⟩

/-- The operator upper half-space is nonempty. -/
theorem upperHalfSpace_nonempty : (upperHalfSpace A).Nonempty :=
  ⟨Complex.I • 1, I_smul_one_mem_upperHalfSpace⟩

/-- The operator lower half-space is nonempty. -/
theorem lowerHalfSpace_nonempty : (lowerHalfSpace A).Nonempty :=
  ⟨-(Complex.I • 1), by
    rw [← neg_mem_upperHalfSpace_iff, neg_neg]; exact I_smul_one_mem_upperHalfSpace⟩
end
section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
/-- Membership characterization for `ProbabilityTheory.lowerHalfSpace`. -/
@[simp, grind =] theorem mem_lowerHalfSpace_iff {a : A} :
    a ∈ lowerHalfSpace A ↔ ∃ ε : ℝ, 0 < ε ∧ (imaginaryPart a : A) ≤ -(ε • (1 : A)) := by
  simp only [lowerHalfSpace, Set.mem_ofPred_eq, mem_upperHalfSpace_iff, map_neg,
    AddSubgroup.coe_neg, le_neg]

/-- The operator upper half-space is open in the norm topology. -/
theorem isOpen_upperHalfSpace : IsOpen (upperHalfSpace A) := by
  rw [Metric.isOpen_iff]; intro a ha
  obtain ⟨ε, hε, hIm⟩ := mem_upperHalfSpace_iff.mp ha
  refine ⟨ε / 2, half_pos hε, fun b hb ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have hnorm : ‖(imaginaryPart (b - a) : A)‖ ≤ ε / 2 := by
    have h1 : ‖(imaginaryPart (b - a) : A)‖ ≤ ‖b - a‖ := by
      rw [imaginaryPart_apply_coe, norm_smul, norm_neg, Complex.norm_I, one_mul,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc (2 : ℝ)⁻¹ * ‖(b - a) - star (b - a)‖
          ≤ (2 : ℝ)⁻¹ * (‖b - a‖ + ‖star (b - a)‖) := by gcongr; exact norm_sub_le _ _
        _ = ‖b - a‖ := by rw [norm_star]; ring
    exact h1.trans hb.le
  have hlow : -(algebraMap ℝ A (ε / 2)) ≤ (imaginaryPart (b - a) : A) :=
    (by
      rw [neg_le_neg_iff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right hnorm zero_le_one :
        -(algebraMap ℝ A (ε / 2)) ≤ -(algebraMap ℝ A ‖(imaginaryPart (b - a) : A)‖)).trans
      (imaginaryPart (b - a)).2.neg_algebraMap_norm_le_self
  refine mem_upperHalfSpace_iff.mpr ⟨ε / 2, half_pos hε, ?_⟩
  rw [show (imaginaryPart b : A) = (imaginaryPart a : A) + (imaginaryPart (b - a) : A) by
    rw [← AddSubgroup.coe_add, ← map_add, add_sub_cancel]]
  calc (ε / 2) • (1 : A) = ε • (1 : A) + -(algebraMap ℝ A (ε / 2)) := by
          rw [Algebra.algebraMap_eq_smul_one, ← neg_smul, ← add_smul]; congr 1; ring
    _ ≤ (imaginaryPart a : A) + (imaginaryPart (b - a) : A) := add_le_add hIm hlow

/-- The operator lower half-space is open in the norm topology. -/
theorem isOpen_lowerHalfSpace : IsOpen (lowerHalfSpace A) :=
  (isOpen_upperHalfSpace (A := A)).preimage continuous_neg

/-- The operator upper half-space is `ℝ`-convex. -/
theorem convex_upperHalfSpace : Convex ℝ (upperHalfSpace A) := by
  intro a ha b hb u v hu hv huv
  obtain ⟨ε₁, hε₁, haIm⟩ := mem_upperHalfSpace_iff.mp ha
  obtain ⟨ε₂, hε₂, hbIm⟩ := mem_upperHalfSpace_iff.mp hb
  have hpos : 0 < u * ε₁ + v * ε₂ := by
    rcases hu.eq_or_lt with rfl | hu'
    · rw [zero_add] at huv; subst huv; simpa using hε₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hε₁) (mul_nonneg hv hε₂.le)
  refine mem_upperHalfSpace_iff.mpr ⟨u * ε₁ + v * ε₂, hpos, ?_⟩
  rw [add_smul, mul_smul, mul_smul, map_add, map_smul, map_smul,
    AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left haIm hu) (smul_le_smul_of_nonneg_left hbIm hv)

/-- The operator lower half-space is `ℝ`-convex. -/
theorem convex_lowerHalfSpace : Convex ℝ (lowerHalfSpace A) :=
  (convex_upperHalfSpace (A := A)).linear_preimage (-LinearMap.id)

/-- Positive real scaling and adding an element with nonnegative imaginary part stays in
`upperHalfSpace A`. -/
theorem smul_add_mem_upperHalfSpace {r : ℝ} (hr : 0 < r) {a b : A}
    (ha : a ∈ upperHalfSpace A) (hb : 0 ≤ (imaginaryPart b : A)) :
    r • a + b ∈ upperHalfSpace A := by
  obtain ⟨ε, hε, haIm⟩ := mem_upperHalfSpace_iff.mp ha
  refine mem_upperHalfSpace_iff.mpr ⟨r * ε, mul_pos hr hε, ?_⟩
  rw [map_add, map_smul, AddSubgroup.coe_add, selfAdjoint.val_smul, mul_smul]
  simpa using add_le_add (smul_le_smul_of_nonneg_left haIm hr.le) hb

/-- Unital `⋆`-algebra homomorphisms preserve `upperHalfSpace`. -/
theorem starAlgHom_map_mem_upperHalfSpace {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (ι : B →⋆ₐ[ℂ] A) {b : B} (hb : b ∈ upperHalfSpace B) :
    ι b ∈ upperHalfSpace A := by
  obtain ⟨ε, hε, hbIm⟩ := mem_upperHalfSpace_iff.mp hb
  refine mem_upperHalfSpace_iff.mpr ⟨ε, hε, ?_⟩
  have hle : ι (ε • (1 : B)) ≤ ι (imaginaryPart b : B) := OrderHomClass.mono ι hbIm
  have hIm : ι (imaginaryPart b : B) = (imaginaryPart (ι b) : A) := _root_.map_imaginaryPart ι b
  have hsmul : ι (ε • (1 : B)) = ε • (1 : A) := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_one]
  rwa [hsmul, hIm] at hle

/-- **Fundamental half-space inversion theorem.** If `0 < ε` and `ε • 1 ≤ (imaginaryPart a : A)`
in a unital C⋆-algebra `A`, then `a` is invertible, `‖Ring.inverse a‖ ≤ ε⁻¹`, and
`-Ring.inverse a ∈ upperHalfSpace A`, via `a = r * (h + I • 1) * r` with
`r = CFC.sqrt (imaginaryPart a : A)` and `h = r⁻¹ * (realPart a : A) * r⁻¹`. -/
theorem mem_upperHalfSpace_isUnit_and_norm_inv_le {a : A} {ε : ℝ} (hε : 0 < ε)
    (hIm : ε • (1 : A) ≤ (imaginaryPart a : A)) :
    IsUnit a ∧ ‖Ring.inverse a‖ ≤ ε⁻¹ ∧ -Ring.inverse a ∈ upperHalfSpace A := by
  set y : A := (imaginaryPart a : A); set x : A := (realPart a : A)
  have hx_sa : IsSelfAdjoint x := (realPart a).2
  have hy_sa : IsSelfAdjoint y := (imaginaryPart a).2
  have hε1_sp : IsStrictlyPositive (ε • (1 : A)) := IsStrictlyPositive.iff_of_unital.mpr
    ⟨smul_nonneg hε.le zero_le_one, (isUnit_smul_one_and_inv hε.ne').1⟩
  have hy_sp : IsStrictlyPositive y := hε1_sp.of_le hIm
  have hy_gap := isSelfAdjoint_gap_of_smul_le hy_sa hε hIm
  set r : A := CFC.sqrt y; set r_inv : A := Ring.inverse r
  have hr_sq : r * r = y := CFC.sqrt_mul_sqrt_self y hy_sp.nonneg
  have hr_sp : IsStrictlyPositive r := hy_sp.sqrt
  have hr_inv_sa : IsSelfAdjoint r_inv := hr_sp.ringInverse.isSelfAdjoint
  have hr_mul_inv : r * r_inv = 1 := Ring.mul_inverse_cancel r hr_sp.isUnit
  have hr_inv_mul : r_inv * r = 1 := Ring.inverse_mul_cancel r hr_sp.isUnit
  have hy_inv_eq : Ring.inverse y = r_inv * r_inv :=
    ringInverse_eq_of_mul_eq_one hy_gap.1 (by
      calc y * (r_inv * r_inv) = r * (r * r_inv) * r_inv := by rw [← hr_sq]; simp only [mul_assoc]
        _ = 1 := by rw [hr_mul_inv, mul_one, hr_mul_inv])
  set h : A := r_inv * x * r_inv; set w : A := h + Complex.I • (1 : A)
  have hh_sa : IsSelfAdjoint h := by
    simp only [h, IsSelfAdjoint, star_mul, hr_inv_sa.star_eq, hx_sa.star_eq, mul_assoc]
  have ha_fac : r * w * r = a := by
    have h1 : r * w * r = (r * r_inv) * x * (r_inv * r) + Complex.I • (r * r) := by
      simp only [w, h, mul_add, add_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one]
    rw [h1, hr_mul_inv, hr_inv_mul, hr_sq, one_mul, mul_one]
    exact realPart_add_I_smul_imaginaryPart a
  obtain ⟨hw_unit, hw_inv_eq, hw_inv_norm, hq_sp, hq_inv_sa, hcomm_h_qinv⟩ :=
    selfAdjoint_add_I_inv hh_sa
  set q : A := h * h + 1; set q_inv : A := Ring.inverse q
  set w_inv : A := (h - Complex.I • (1 : A)) * q_inv
  have hw_mul_inv : w * w_inv = 1 := by
    rw [show w_inv = Ring.inverse w from hw_inv_eq.symm, Ring.mul_inverse_cancel w hw_unit]
  have ha_unit : IsUnit a := by rw [← ha_fac]; exact (hr_sp.isUnit.mul hw_unit).mul hr_sp.isUnit
  have ha_inv_eq : Ring.inverse a = r_inv * w_inv * r_inv :=
    ringInverse_eq_of_mul_eq_one ha_unit (by
      calc a * (r_inv * w_inv * r_inv)
          = r * w * (r * r_inv) * w_inv * r_inv := by rw [← ha_fac]; simp only [mul_assoc]
        _ = 1 := by rw [hr_mul_inv, mul_one, mul_assoc r w, hw_mul_inv, mul_one, hr_mul_inv])
  have hnorm_a_inv : ‖Ring.inverse a‖ ≤ ε⁻¹ := by
    have hr_sq_norm : ‖r_inv‖ ^ 2 ≤ ε⁻¹ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hr_inv_sa.star_eq, ← hy_inv_eq]; exact hy_gap.2
    calc ‖Ring.inverse a‖ = ‖r_inv * w_inv * r_inv‖ := by rw [ha_inv_eq]
      _ ≤ ‖r_inv‖ * ‖w_inv‖ * ‖r_inv‖ := by grw [norm_mul_le, norm_mul_le]
      _ ≤ ‖r_inv‖ * 1 * ‖r_inv‖ := by gcongr
      _ ≤ ε⁻¹ := by simpa [sq] using hr_sq_norm
  have hneg_mem : -Ring.inverse a ∈ upperHalfSpace A := by
    have h_neg_w_inv : -w_inv = -(h * q_inv) + Complex.I • q_inv := by
      dsimp only [w_inv]; rw [sub_mul, smul_mul_assoc, one_mul, neg_sub, sub_eq_add_neg, add_comm]
    have hq_inv_star : star q_inv = q_inv := hq_inv_sa.star_eq
    have hcomm_hq_eq : h * q_inv = q_inv * h := hcomm_h_qinv.eq
    have hhq_sa : IsSelfAdjoint (-(r_inv * (h * q_inv) * r_inv)) := by
      simp only [IsSelfAdjoint, star_neg, star_mul, hr_inv_sa.star_eq, hq_inv_star,
        hh_sa.star_eq, hcomm_hq_eq, mul_assoc]
    have hrqr_sa : IsSelfAdjoint (r_inv * q_inv * r_inv) := by
      simp only [IsSelfAdjoint, star_mul, hr_inv_sa.star_eq, hq_inv_star, mul_assoc]
    have hIm_neg_a : (imaginaryPart (-Ring.inverse a) : A) = r_inv * q_inv * r_inv := by
      have hsplit : -Ring.inverse a =
          -(r_inv * (h * q_inv) * r_inv) + Complex.I • (r_inv * q_inv * r_inv) := by
        rw [ha_inv_eq, show -(r_inv * w_inv * r_inv) = r_inv * (-w_inv) * r_inv by noncomm_ring,
          h_neg_w_inv]
        simp only [mul_add, add_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
      rw [hsplit, map_add, AddSubgroup.coe_add, hhq_sa.imaginaryPart,
        ZeroMemClass.coe_zero, zero_add, imaginaryPart_I_smul, hrqr_sa.coe_realPart]
    have hq_le : q ≤ (‖h‖ ^ 2 + 1) • (1 : A) := by
      have hsq_le : h * h ≤ (‖h‖ ^ 2) • (1 : A) := by
        simpa [hh_sa.star_eq, Algebra.algebraMap_eq_smul_one] using
          CStarAlgebra.star_mul_le_algebraMap_norm_sq h
      dsimp only [q]; rw [add_smul, one_smul]; grw [hsq_le]
    have hy_le : y ≤ (‖y‖ + 1) • (1 : A) := by
      have h1 : y ≤ ‖y‖ • (1 : A) := by
        simpa [Algebra.algebraMap_eq_smul_one] using hy_sa.le_algebraMap_norm_self
      exact h1.trans (smul_le_smul_of_nonneg_right (by linarith) zero_le_one)
    have hq_inv_low := smul_inv_le_ringInverse hq_sp (by positivity) hq_le
    have hy_inv_low : (‖y‖ + 1)⁻¹ • (1 : A) ≤ r_inv * r_inv := by
      simpa [hy_inv_eq] using smul_inv_le_ringInverse hy_sp (by positivity) hy_le
    refine mem_upperHalfSpace_iff.mpr ⟨(‖h‖ ^ 2 + 1)⁻¹ * (‖y‖ + 1)⁻¹, by positivity, ?_⟩
    rw [hIm_neg_a]
    calc ((‖h‖ ^ 2 + 1)⁻¹ * (‖y‖ + 1)⁻¹) • (1 : A)
        = (‖h‖ ^ 2 + 1)⁻¹ • ((‖y‖ + 1)⁻¹ • (1 : A)) := mul_smul _ _ _
      _ ≤ (‖h‖ ^ 2 + 1)⁻¹ • (r_inv * r_inv) :=
          smul_le_smul_of_nonneg_left hy_inv_low (by positivity)
      _ = r_inv * ((‖h‖ ^ 2 + 1)⁻¹ • (1 : A)) * r_inv := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      _ ≤ r_inv * q_inv * r_inv := by
          simpa [hr_inv_sa.star_eq] using hr_inv_sa.conjugate_le_conjugate hq_inv_low
  exact ⟨ha_unit, hnorm_a_inv, hneg_mem⟩

/-- Every element of `upperHalfSpace A` is a unit. -/
theorem mem_upperHalfSpace_isUnit {a : A} (ha : a ∈ upperHalfSpace A) : IsUnit a := by
  obtain ⟨ε, hε, hIm⟩ := mem_upperHalfSpace_iff.mp ha
  exact (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hIm).1

/-- Inversion maps `upperHalfSpace A` into `lowerHalfSpace A`. -/
theorem ringInverse_mem_lowerHalfSpace {a : A} (ha : a ∈ upperHalfSpace A) :
    Ring.inverse a ∈ lowerHalfSpace A := by
  obtain ⟨ε, hε, hIm⟩ := mem_upperHalfSpace_iff.mp ha
  exact (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hIm).2.2

/-- Every element of `lowerHalfSpace A` is a unit. -/
theorem mem_lowerHalfSpace_isUnit {a : A} (ha : a ∈ lowerHalfSpace A) : IsUnit a := by
  simpa using (mem_upperHalfSpace_isUnit (neg_mem_upperHalfSpace_iff.mpr ha)).neg

/-- Inversion maps `lowerHalfSpace A` into `upperHalfSpace A`. -/
theorem ringInverse_mem_upperHalfSpace {a : A} (ha : a ∈ lowerHalfSpace A) :
    Ring.inverse a ∈ upperHalfSpace A := by
  have hneg_unit : IsUnit (-a) := mem_upperHalfSpace_isUnit (neg_mem_upperHalfSpace_iff.mpr ha)
  have h_inv_neg : Ring.inverse (-a) = -Ring.inverse a := ringInverse_eq_of_mul_eq_one hneg_unit
    (by rw [neg_mul_neg, Ring.mul_inverse_cancel a (mem_lowerHalfSpace_isUnit ha)])
  have h := ringInverse_mem_lowerHalfSpace (neg_mem_upperHalfSpace_iff.mpr ha)
  rwa [← neg_mem_upperHalfSpace_iff, h_inv_neg, neg_neg] at h
end
end HalfSpaces

/-! ### Operator-valued Cauchy transform -/

section CauchyTransformDef
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
/-- The operator-valued Cauchy transform $G_a(b) = E ((\iota b - a)^{-1})$. -/
noncomputable def opValCauchyTransform (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (b : B) : B :=
  E (Ring.inverse (ι b - a))

/-- Definitional unfolding of `ProbabilityTheory.opValCauchyTransform`. -/
theorem opValCauchyTransform_def (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B) (a : A) (b : B) :
    opValCauchyTransform ι E a b = E (Ring.inverse (ι b - a)) := by rfl
end CauchyTransformDef

section CauchyTransformAnalytic
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
/-- The operator-valued Cauchy transform of a self-adjoint element maps `upperHalfSpace B` into
`lowerHalfSpace B`. -/
theorem opValCauchyTransform_mem_lowerHalfSpace {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsOperatorConditionalExpectation ι E] {a : A} (ha : IsSelfAdjoint a)
    {b : B} (hb : b ∈ upperHalfSpace B) : opValCauchyTransform ι E a b ∈ lowerHalfSpace B := by
  have hsub : ι b - a ∈ upperHalfSpace A :=
    sub_selfAdjoint_mem_upperHalfSpace (starAlgHom_map_mem_upperHalfSpace ι hb) ha
  obtain ⟨δ, hδ, hIm⟩ := mem_upperHalfSpace_iff.mp (ringInverse_mem_lowerHalfSpace hsub)
  refine neg_mem_upperHalfSpace_iff.mp (mem_upperHalfSpace_iff.mpr ⟨δ, hδ, ?_⟩)
  have hle : E (δ • (1 : A)) ≤ E (imaginaryPart (-Ring.inverse (ι b - a)) : A) :=
    IsOperatorConditionalExpectation.monotone ι E hIm
  have h1 : E (δ • (1 : A)) = δ • (1 : B) := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul,
      IsBimoduleExpectation.map_one (ι := ι.toAlgHom) (E := E)]
  have h2 : E (imaginaryPart (-Ring.inverse (ι b - a)) : A) =
      (imaginaryPart (-opValCauchyTransform ι E a b) : B) := by
    rw [IsOperatorConditionalExpectation.map_imaginaryPart ι E, map_neg, opValCauchyTransform_def]
  rwa [h1, h2] at hle

/-- Norm bound `‖opValCauchyTransform ι E a b‖ ≤ ε⁻¹` whenever `ε • 1 ≤ (imaginaryPart b : B)`. -/
theorem norm_opValCauchyTransform_le {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsOperatorConditionalExpectation ι E] {a : A} (ha : IsSelfAdjoint a)
    {b : B} {ε : ℝ} (hε : 0 < ε) (hb : ε • (1 : B) ≤ (imaginaryPart b : B)) :
    ‖opValCauchyTransform ι E a b‖ ≤ ε⁻¹ := by
  have hsub : ε • (1 : A) ≤ (imaginaryPart (ι b - a) : A) := by
    have hle : ι (ε • (1 : B)) ≤ ι (imaginaryPart b : B) := OrderHomClass.mono ι hb
    have hsmul : ι (ε • (1 : B)) = ε • (1 : A) := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul, map_one]
    have hIm : ι (imaginaryPart b : B) = (imaginaryPart (ι b - a) : A) := by
      rw [map_sub, AddSubgroup.coe_sub, ha.imaginaryPart, ZeroMemClass.coe_zero, sub_zero]
      exact _root_.map_imaginaryPart ι b
    rwa [hsmul, hIm] at hle
  rw [opValCauchyTransform_def]
  exact (IsOperatorConditionalExpectation.norm_map_le ι E _).trans
    (mem_upperHalfSpace_isUnit_and_norm_inv_le hε hsub).2.1

/-- The operator-valued Cauchy transform of a self-adjoint element is complex differentiable on
`upperHalfSpace B`. -/
theorem differentiableOn_opValCauchyTransform (ι : B →⋆ₐ[ℂ] A) (E : A →ₗ[ℂ] B)
    [IsOperatorConditionalExpectation ι E] {a : A} (ha : IsSelfAdjoint a) :
    DifferentiableOn ℂ (opValCauchyTransform ι E a) (upperHalfSpace B) := by
  let ιL : B →L[ℂ] A := ι.toNonUnitalStarAlgHom.toContinuousLinearMap
  let EL : A →L[ℂ] B := IsOperatorConditionalExpectation.toContinuousLinearMap ι E
  have hcomp : opValCauchyTransform ι E a = fun b ↦ EL (Ring.inverse (ιL b - a)) := by
    funext b
    rw [opValCauchyTransform_def, IsOperatorConditionalExpectation.toContinuousLinearMap_apply,
      NonUnitalStarAlgHom.toContinuousLinearMap_apply]
    rfl
  rw [hcomp]
  refine EL.differentiable.comp_differentiableOn
    (DifferentiableOn.inverse (ιL.differentiable.sub_const a).differentiableOn fun b hb ↦ ?_)
  exact mem_upperHalfSpace_isUnit
    (sub_selfAdjoint_mem_upperHalfSpace (starAlgHom_map_mem_upperHalfSpace ι hb) ha)

/-- Neumann geometric series expansion of the operator-valued Cauchy transform:
`G_a(b) = ∑' n, b⁻¹ * E ((a * ι (b⁻¹)) ^ n)` when `IsUnit b` and `‖Ring.inverse b‖ * ‖a‖ < 1`. -/
theorem hasSum_opValCauchyTransform {ι : B →⋆ₐ[ℂ] A} {E : A →ₗ[ℂ] B}
    [IsOperatorConditionalExpectation ι E] (a : A) {b : B}
    (hb : IsUnit b) (hnorm : ‖Ring.inverse b‖ * ‖a‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.inverse b * E ((a * ι (Ring.inverse b)) ^ n))
      (opValCauchyTransform ι E a b) := by
  set t : A := a * ι (Ring.inverse b)
  have ht_norm : ‖t‖ < 1 := by
    calc ‖t‖ ≤ ‖a‖ * ‖ι (Ring.inverse b)‖ := norm_mul_le _ _
      _ ≤ ‖a‖ * ‖Ring.inverse b‖ := mul_le_mul_of_nonneg_left
          (NonUnitalStarAlgHom.norm_apply_le ι.toNonUnitalStarAlgHom _) (norm_nonneg a)
      _ = ‖Ring.inverse b‖ * ‖a‖ := mul_comm _ _
      _ < 1 := hnorm
  have hgeom := hasSum_geom_series_inverse t ht_norm
  have h_fac : ι b - a = (1 - t) * ι b := by
    rw [sub_mul, one_mul]; dsimp only [t]
    rw [mul_assoc, ← map_mul, Ring.inverse_mul_cancel b hb, map_one, mul_one]
  have h_unit_1t : IsUnit (1 - t) := isUnit_one_sub_of_norm_lt_one ht_norm
  have h_inv_eq : Ring.inverse (ι b - a) = ι (Ring.inverse b) * Ring.inverse (1 - t) := by
    refine ringInverse_eq_of_mul_eq_one (h_fac ▸ h_unit_1t.mul (hb.map ι)) ?_
    calc (ι b - a) * (ι (Ring.inverse b) * Ring.inverse (1 - t))
        = (1 - t) * (ι b * ι (Ring.inverse b)) * Ring.inverse (1 - t) := by
            rw [h_fac]; simp only [mul_assoc]
      _ = (1 - t) * Ring.inverse (1 - t) := by
            rw [← map_mul, Ring.mul_inverse_cancel b hb, map_one, mul_one]
      _ = 1 := Ring.mul_inverse_cancel _ h_unit_1t
  have hE_sum := (h_inv_eq ▸ hgeom.mul_left (ι (Ring.inverse b))).map
    (IsOperatorConditionalExpectation.toContinuousLinearMap ι E)
    (IsOperatorConditionalExpectation.toContinuousLinearMap ι E).continuous
  simp only [Function.comp_def, IsOperatorConditionalExpectation.toContinuousLinearMap_apply,
    IsOperatorConditionalExpectation.map_mul_left_star] at hE_sum
  rwa [← opValCauchyTransform_def] at hE_sum
end CauchyTransformAnalytic

/-! ### Non-vacuity witnesses on $M_2(\mathbb{C})$ -/

section Witnesses
/-- Diagonal embedding of `Fin 2 → ℂ` into `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def matrixDiagIncl : (Fin 2 → ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun d := CStarMatrix.ofMatrix (Matrix.diagonal d)
  map_one' := by ext i j; simp [CStarMatrix.one_apply, Matrix.diagonal]
  map_mul' d₁ d₂ := by
    ext i j; by_cases hij : i = j <;> simp [CStarMatrix.mul_apply, Matrix.diagonal, hij]
  map_zero' := by ext i j; simp [Matrix.diagonal]
  map_add' d₁ d₂ := by ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  commutes' z := by ext i j; simp [CStarMatrix.algebraMap_apply, Matrix.diagonal]
  map_star' d := by
    ext i j; by_cases hij : i = j <;> simp [CStarMatrix.star_apply, Matrix.diagonal, hij, eq_comm]

private lemma matrixDiagIncl_apply (d : Fin 2 → ℂ) (i j : Fin 2) :
    matrixDiagIncl d i j = if i = j then d i else 0 := by
  change (CStarMatrix.ofMatrix (Matrix.diagonal d)) i j = _; simp [Matrix.diagonal]

/-- Diagonal expectation `CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ)` taking the diagonal. -/
noncomputable def matrixDiagExpectation : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M i := M i i; map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma matrixDiagExpectation_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    matrixDiagExpectation M i = M i i := by rfl

/-- The diagonal projection on $M_2(\mathbb{C})$ is a genuine operator conditional expectation. -/
instance instIsOperatorConditionalExpectationMatrixDiag :
    IsOperatorConditionalExpectation matrixDiagIncl matrixDiagExpectation where
  map_one := by ext i; rw [matrixDiagExpectation_apply]; simp
  map_mul_left d M := by
    ext i; simp [matrixDiagExpectation_apply, matrixDiagIncl_apply, CStarMatrix.mul_apply]
  map_mul_right M d := by
    ext i; simp [matrixDiagExpectation_apply, matrixDiagIncl_apply, CStarMatrix.mul_apply]
  map_star_mul_self_nonneg M i := by
    rw [matrixDiagExpectation_apply, CStarMatrix.mul_apply, Pi.zero_apply]
    exact Finset.sum_nonneg fun j _ ↦ by
      simpa [CStarMatrix.star_apply] using star_mul_self_nonneg (M j i)

/-- The Pauli-$X$ matrix in `CStarMatrix (Fin 2) (Fin 2) ℂ` is self-adjoint, lies outside the
diagonal subalgebra, and satisfies `opValCauchyTransform matrixDiagIncl matrixDiagExpectation X
(Complex.I • 1) = (-(Complex.I / 2)) • 1 ∈ lowerHalfSpace (Fin 2 → ℂ)`. -/
theorem opValCauchyTransform_matrixDiag_pauliX :
    let pauliX : CStarMatrix (Fin 2) (Fin 2) ℂ :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1)
    IsSelfAdjoint pauliX ∧ pauliX ∉ Set.range matrixDiagIncl ∧
      Complex.I • (1 : Fin 2 → ℂ) ∈ upperHalfSpace (Fin 2 → ℂ) ∧
      opValCauchyTransform matrixDiagIncl matrixDiagExpectation pauliX (Complex.I • 1) =
        (-(Complex.I / 2)) • 1 ∧
      opValCauchyTransform matrixDiagIncl matrixDiagExpectation pauliX (Complex.I • 1) ∈
        lowerHalfSpace (Fin 2 → ℂ) := by
  intro pauliX
  have hsa : IsSelfAdjoint pauliX := by
    ext i j; by_cases hij : i = j <;> simp [pauliX, CStarMatrix.star_apply, hij, eq_comm]
  have hnot : pauliX ∉ Set.range matrixDiagIncl := by
    rintro ⟨d, hd⟩; have h01 := congrFun (congrFun hd 0) 1
    simp [matrixDiagIncl_apply, pauliX] at h01
  have hup : Complex.I • (1 : Fin 2 → ℂ) ∈ upperHalfSpace (Fin 2 → ℂ) :=
    I_smul_one_mem_upperHalfSpace
  let invM : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix
    (Matrix.of fun i j : Fin 2 ↦ if i = j then -(Complex.I / 2) else -(1 / 2 : ℂ))
  have hmul : (matrixDiagIncl (Complex.I • 1) - pauliX) * invM = 1 ∧
      invM * (matrixDiagIncl (Complex.I • 1) - pauliX) = 1 := by
    constructor <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliX, invM, CStarMatrix.mul_apply, Fin.sum_univ_two] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hinv_eq : Ring.inverse (matrixDiagIncl (Complex.I • 1) - pauliX) = invM :=
    ringInverse_eq_of_mul_eq_one ⟨⟨_, invM, hmul.1, hmul.2⟩, rfl⟩ hmul.1
  have heval : opValCauchyTransform matrixDiagIncl matrixDiagExpectation pauliX (Complex.I • 1) =
      (-(Complex.I / 2)) • 1 := by
    ext i; rw [opValCauchyTransform_def, hinv_eq, matrixDiagExpectation_apply]; simp [invM]
  exact ⟨hsa, hnot, hup, heval, opValCauchyTransform_mem_lowerHalfSpace hsa hup⟩
end Witnesses
end ProbabilityTheory
