module

public import PaperLib.Algebra.Star.SelfAdjointFree
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.StarAlgebra.GNS.Bounded
public import TauCeti.Probability.FreeProbability.Cumulant.Basic

import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import TauCeti.Analysis.StarAlgebra.CauchySchwarz

/-!
# Unital Algebraic $*$-Probability Spaces, Triple Norms, and Word Cauchy–Schwarz Bounds

This module defines unital algebraic $*$-probability spaces `ProbabilityTheory.StarProbabilitySpace`
as normalized positive $\mathbb{C}$-linear functionals on unital complex $*$-algebras, connects
them to `StarAlgebra.IsState`, `TauCeti.StarPositiveFunctional` (both algebraic and Hilbert-space
GNS constructions), `TauCeti.partitionMoment`, and `TauCeti.freeCumulant`, develops traciality,
faithfulness, the GNS $L^2$-seminorm `omegaL2Seminorm`, and the triple norm `tripleNorm`,
establishes multi-factor Cauchy–Schwarz word bounds for GNS-bounded elements and $C^*$-algebras,
defines the exponential moment-growth predicate `HasMomentGrowth` and state-preserving
$*$-isomorphisms `IsStatePreservingStarEquiv`, and provides explicit witnesses over $\mathbb{C}$
and $M_2(\mathbb{C})$.

## Main declarations

* `ProbabilityTheory.StarProbabilitySpace`: unital complex $*$-algebra paired with a normalized
  positive functional (`φ 1 = 1`, `0 ≤ φ (star a * a)`), together with `FunLike`, `LinearMapClass`,
  `ext`, `isState`, `toStarPositiveFunctional`, `ofIsState`, `comp`, `ofStarAlgHom`, the algebraic
  and Hilbert-completed GNS bridges (`gns`, `classMap`, `representation`, `cyclicVector`,
  `hilbertGNS`, `hilbertClassMap`, `hilbertCyclicVector`, `boundedSubalgebra`,
  `boundedRepresentation`), and moments/cumulants (`moment`, `wordMoment`, `partitionMoment`,
  `freeCumulant`).
* `ProbabilityTheory.IsTracialFunctional`, `ProbabilityTheory.StarProbabilitySpace.IsTracial`,
  `ProbabilityTheory.IsFaithfulFunctional`, `ProbabilityTheory.StarProbabilitySpace.IsFaithful`,
  `ProbabilityTheory.isFaithfulFunctional_iff_nullSubmodule_eq_bot`,
  `ProbabilityTheory.IsFaithfulFunctional.injective_representation`: traciality and faithfulness
  predicates and GNS characterizations.
* `ProbabilityTheory.omegaL2Seminorm`, `ProbabilityTheory.tripleNorm`,
  `ProbabilityTheory.norm_map_mul_word_mul_le`,
  `ProbabilityTheory.norm_map_word_le_prod_tripleNorm`,
  `ProbabilityTheory.norm_map_mul_word_mul_le_of_cstar`,
  `ProbabilityTheory.norm_map_word_le_prod_tripleNorm_of_cstar`: the GNS $L^2$-seminorm, the
  triple norm `max ‖a‖ (max ‖φ.classMap (star a)‖ ‖φ.classMap a‖)`, and multi-factor
  Cauchy–Schwarz word estimates for GNS-bounded families and $C^*$-algebras.
* `ProbabilityTheory.HasMomentGrowth`, `ProbabilityTheory.IsStatePreservingStarEquiv`:
  exponential moment-growth bounds on generator words and state-preserving $*$-equivalences
  preserving moments, word moments, and partition moments.
* `ProbabilityTheory.complexStarProbabilitySpace`,
  `ProbabilityTheory.matrixNormalizedTraceSpace`,
  `ProbabilityTheory.matrixEntryZeroSpace`: canonical witnesses on $\mathbb{C}$ and
  $M_2(\mathbb{C})$ separating tracial faithful spaces from non-tracial non-faithful vector states.
-/

public section

noncomputable section

open Finset TauCeti
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Unital Algebraic $*$-Probability Spaces -/

section StarProbabilitySpaceDefs

universe u

/-- A unital algebraic $*$-probability space over a unital complex $*$-algebra `A`: a complex-linear
functional `toLinearMap : A →ₗ[ℂ] ℂ` that is normalized (`toLinearMap 1 = 1`) and positive on
algebraic squares (`0 ≤ toLinearMap (star a * a)` for every `a : A`). -/
@[ext]
structure StarProbabilitySpace (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] where
  /-- The underlying $\mathbb{C}$-linear expectation functional. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  /-- Unital normalization $\varphi(1) = 1$. -/
  map_one' : toLinearMap 1 = 1
  /-- Positivity on algebraic squares $0 \le \varphi(a^* a)$. -/
  square_nonneg' : ∀ a : A, 0 ≤ toLinearMap (star a * a)

namespace StarProbabilitySpace

section Basic

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

instance instFunLike : FunLike (StarProbabilitySpace A) A ℂ where
  coe φ := φ.toLinearMap
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (StarProbabilitySpace A) ℂ A ℂ where
  map_add φ := φ.toLinearMap.map_add
  map_smulₛₗ φ := φ.toLinearMap.map_smul

/-- Pointwise evaluation of a constructed `StarProbabilitySpace`. -/
@[simp, grind =]
theorem mk_apply (f : A →ₗ[ℂ] ℂ) (h1 : f 1 = 1) (hsq : ∀ a : A, 0 ≤ f (star a * a)) (a : A) :
    (StarProbabilitySpace.mk f h1 hsq) a = f a := by
  rfl

/-- Applying the underlying linear map agrees with applying the `StarProbabilitySpace`. -/
@[simp, grind =]
theorem toLinearMap_apply (φ : StarProbabilitySpace A) (a : A) : φ.toLinearMap a = φ a := by
  rfl

/-- Extensionality of `StarProbabilitySpace` at the functional level. -/
@[ext]
theorem ext_apply {φ ψ : StarProbabilitySpace A} (h : ∀ a : A, φ a = ψ a) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Unital normalization of a `StarProbabilitySpace`. -/
@[simp, grind =]
theorem map_one (φ : StarProbabilitySpace A) : φ 1 = 1 :=
  φ.map_one'

/-- Positivity of a `StarProbabilitySpace` on algebraic squares `star a * a`. -/
theorem square_nonneg (φ : StarProbabilitySpace A) (a : A) : 0 ≤ φ (star a * a) :=
  φ.square_nonneg' a

/-- The underlying linear map of a `StarProbabilitySpace` satisfies `StarAlgebra.IsState`. -/
theorem isState (φ : StarProbabilitySpace A) : StarAlgebra.IsState φ.toLinearMap :=
  (StarAlgebra.isState_iff φ.toLinearMap).mpr ⟨φ.map_one', φ.square_nonneg'⟩

/-- View a `StarProbabilitySpace` as a `TauCeti.StarPositiveFunctional`. -/
def toStarPositiveFunctional (φ : StarProbabilitySpace A) : TauCeti.StarPositiveFunctional A :=
  φ.isState.toStarPositiveFunctional

/-- Definitional unfolding of `StarProbabilitySpace.toStarPositiveFunctional`. -/
theorem toStarPositiveFunctional_def (φ : StarProbabilitySpace A) :
    φ.toStarPositiveFunctional = φ.isState.toStarPositiveFunctional := by
  rfl

/-- Evaluation of `φ.toStarPositiveFunctional` agrees with `φ`. -/
@[simp, grind =]
theorem toStarPositiveFunctional_apply (φ : StarProbabilitySpace A) (a : A) :
    φ.toStarPositiveFunctional a = φ a :=
  φ.isState.toStarPositiveFunctional_apply a

/-- Underlying linear map of `φ.toStarPositiveFunctional` equals `φ.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMap_toStarPositiveFunctional (φ : StarProbabilitySpace A) :
    φ.toStarPositiveFunctional.toLinearMap = φ.toLinearMap :=
  LinearMap.ext fun a ↦ φ.toStarPositiveFunctional_apply a

/-- Construct a `StarProbabilitySpace` from a linear functional satisfying `StarAlgebra.IsState`. -/
def ofIsState {φ : A →ₗ[ℂ] ℂ} (hφ : StarAlgebra.IsState φ) : StarProbabilitySpace A where
  toLinearMap := φ
  map_one' := hφ.map_one
  square_nonneg' := hφ.square_nonneg

/-- Definitional unfolding of `StarProbabilitySpace.ofIsState`. -/
theorem ofIsState_def {φ : A →ₗ[ℂ] ℂ} (hφ : StarAlgebra.IsState φ) :
    (ofIsState hφ).toLinearMap = φ := by
  rfl

/-- Evaluation of `StarProbabilitySpace.ofIsState hφ`. -/
@[simp, grind =]
theorem ofIsState_apply {φ : A →ₗ[ℂ] ℂ} (hφ : StarAlgebra.IsState φ) (a : A) :
    ofIsState hφ a = φ a := by
  rfl

/-- Pull back a `StarProbabilitySpace` along any unital complex $*$-algebra homomorphism. -/
def comp {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    (φ : StarProbabilitySpace B) (f : A →⋆ₐ[ℂ] B) : StarProbabilitySpace A :=
  ofIsState (φ.isState.comp f)

/-- Definitional unfolding of `StarProbabilitySpace.comp`. -/
theorem comp_def {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    (φ : StarProbabilitySpace B) (f : A →⋆ₐ[ℂ] B) :
    φ.comp f = ofIsState (φ.isState.comp f) := by
  rfl

/-- Evaluation of a pulled-back `StarProbabilitySpace`. -/
@[simp, grind =]
theorem comp_apply {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
    (φ : StarProbabilitySpace B) (f : A →⋆ₐ[ℂ] B) (a : A) :
    φ.comp f a = φ (f a) := by
  rfl

/-- Any unital $*$-algebra character `A →⋆ₐ[ℂ] ℂ` defines a `StarProbabilitySpace`. -/
def ofStarAlgHom (f : A →⋆ₐ[ℂ] ℂ) : StarProbabilitySpace A :=
  ofIsState (StarAlgebra.IsState.of_starAlgHom f)

/-- Definitional unfolding of `StarProbabilitySpace.ofStarAlgHom`. -/
theorem ofStarAlgHom_def (f : A →⋆ₐ[ℂ] ℂ) :
    ofStarAlgHom f = ofIsState (StarAlgebra.IsState.of_starAlgHom f) := by
  rfl

/-- Evaluation of `StarProbabilitySpace.ofStarAlgHom f`. -/
@[simp, grind =]
theorem ofStarAlgHom_apply (f : A →⋆ₐ[ℂ] ℂ) (a : A) : ofStarAlgHom f a = f a := by
  rfl

/-- Order-positive normalized linear functional on a $C^*$-algebra (or `StarOrderedRing`)
packaged as a `StarProbabilitySpace`. -/
def ofPositiveLinearMap [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1) : StarProbabilitySpace A where
  toLinearMap := ω.toLinearMap
  map_one' := hω
  square_nonneg' a := ω.map_nonneg (star_mul_self_nonneg a)

/-- Definitional unfolding of `StarProbabilitySpace.ofPositiveLinearMap`. -/
theorem ofPositiveLinearMap_def [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1) :
    (ofPositiveLinearMap ω hω).toLinearMap = ω.toLinearMap := by
  rfl

/-- Evaluation of `StarProbabilitySpace.ofPositiveLinearMap`. -/
@[simp, grind =]
theorem ofPositiveLinearMap_apply [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1) (a : A) :
    ofPositiveLinearMap ω hω a = ω a := by
  rfl

end Basic

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Package a `StarProbabilitySpace` on a `StarOrderedRing` as a `PositiveLinearMap` when `A`
is a $C^*$-algebra (so every nonnegative element is of the form `star b * b`). -/
def toPositiveLinearMap (φ : StarProbabilitySpace A) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ φ.toLinearMap fun _ ha ↦ by
    rcases CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha with ⟨b, rfl⟩
    exact φ.square_nonneg b

/-- Evaluation of `StarProbabilitySpace.toPositiveLinearMap`. -/
@[simp, grind =]
theorem toPositiveLinearMap_apply (φ : StarProbabilitySpace A) (a : A) :
    φ.toPositiveLinearMap a = φ a := by
  rfl

end CStar

section StarModuleOps

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Every state in a `StarProbabilitySpace` commutes with `star`. -/
@[simp, grind =]
theorem map_star (φ : StarProbabilitySpace A) (a : A) : φ (star a) = star (φ a) := by
  simpa only [toStarPositiveFunctional_apply] using φ.toStarPositiveFunctional.map_star a

/-- Conjugate symmetry of the sesquilinear pairing `(a, b) ↦ φ (star a * b)`. -/
theorem star_apply_star_mul (φ : StarProbabilitySpace A) (a b : A) :
    star (φ (star a * b)) = φ (star b * a) := by
  simpa only [toStarPositiveFunctional_apply] using
    φ.toStarPositiveFunctional.star_apply_star_mul a b

/-- Cauchy–Schwarz inequality for `φ (star a * b)`. -/
theorem norm_star_mul_sq_le (φ : StarProbabilitySpace A) (a b : A) :
    ‖φ (star a * b)‖ ^ 2 ≤ (φ (star a * a)).re * (φ (star b * b)).re := by
  have hcs := φ.toLinearMap.norm_map_star_mul_sq_le φ.square_nonneg a b
  simp only [toLinearMap_apply] at hcs
  have ha : ‖φ (star a * a)‖ = (φ (star a * a)).re :=
    (Complex.re_eq_norm.mpr (φ.square_nonneg a)).symm
  have hb : ‖φ (star b * b)‖ = (φ (star b * b)).re :=
    (Complex.re_eq_norm.mpr (φ.square_nonneg b)).symm
  rwa [ha, hb] at hcs

/-- Single-variable Cauchy–Schwarz variance bound `‖φ a‖ ^ 2 ≤ (φ (star a * a)).re`. -/
theorem norm_apply_sq_le (φ : StarProbabilitySpace A) (a : A) :
    ‖φ a‖ ^ 2 ≤ (φ (star a * a)).re := by
  simpa [φ.map_one] using φ.norm_star_mul_sq_le 1 a

/-! #### GNS Representation Bridges -/

/-- Algebraic pre-Hilbert GNS space associated to a `StarProbabilitySpace`. -/
abbrev gns (φ : StarProbabilitySpace A) : Type _ :=
  φ.toStarPositiveFunctional.GNS

/-- Canonical linear quotient map into the algebraic GNS space `φ.gns`. -/
def classMap (φ : StarProbabilitySpace A) : A →ₗ[ℂ] φ.gns :=
  φ.toStarPositiveFunctional.classMap

/-- Definitional unfolding of `StarProbabilitySpace.classMap`. -/
theorem classMap_def (φ : StarProbabilitySpace A) :
    φ.classMap = φ.toStarPositiveFunctional.classMap := by
  rfl

/-- Algebraic GNS left-multiplication representation of `A` on `φ.gns`. -/
def representation (φ : StarProbabilitySpace A) : A →ₐ[ℂ] Module.End ℂ φ.gns :=
  φ.toStarPositiveFunctional.representation

/-- Definitional unfolding of `StarProbabilitySpace.representation`. -/
theorem representation_def (φ : StarProbabilitySpace A) :
    φ.representation = φ.toStarPositiveFunctional.representation := by
  rfl

/-- Canonical unit cyclic vector in `φ.gns`. -/
def cyclicVector (φ : StarProbabilitySpace A) : φ.gns :=
  φ.toStarPositiveFunctional.cyclicVector

/-- Definitional unfolding of `StarProbabilitySpace.cyclicVector`. -/
theorem cyclicVector_def (φ : StarProbabilitySpace A) :
    φ.cyclicVector = φ.toStarPositiveFunctional.cyclicVector := by
  rfl

/-- The GNS cyclic vector of a `StarProbabilitySpace` has norm `1`. -/
@[simp, grind =]
theorem norm_cyclicVector (φ : StarProbabilitySpace A) : ‖φ.cyclicVector‖ = 1 :=
  φ.toStarPositiveFunctional.norm_cyclicVector (by simp)

/-- The GNS vector expectation reproduces `φ`. -/
@[simp, grind =]
theorem inner_cyclicVector_representation (φ : StarProbabilitySpace A) (a : A) :
    ⟪φ.cyclicVector, φ.representation a φ.cyclicVector⟫_ℂ = φ a :=
  φ.isState.inner_cyclicVector_representation a

/-- Inner product of algebraic GNS classes equals `φ (star a * b)`. -/
@[simp, grind =]
theorem inner_classMap (φ : StarProbabilitySpace A) (a b : A) :
    ⟪φ.classMap a, φ.classMap b⟫_ℂ = φ (star a * b) := by
  simpa only [classMap_def, toStarPositiveFunctional_apply] using
    φ.toStarPositiveFunctional.inner_classMap a b

/-- Completed GNS Hilbert space associated to a `StarProbabilitySpace`. -/
abbrev hilbertGNS (φ : StarProbabilitySpace A) : Type _ :=
  φ.toStarPositiveFunctional.HilbertGNS

/-- Canonical dense linear map into the completed GNS Hilbert space `φ.hilbertGNS`. -/
def hilbertClassMap (φ : StarProbabilitySpace A) : A →ₗ[ℂ] φ.hilbertGNS :=
  φ.toStarPositiveFunctional.hilbertClassMap

/-- Definitional unfolding of `StarProbabilitySpace.hilbertClassMap`. -/
theorem hilbertClassMap_def (φ : StarProbabilitySpace A) :
    φ.hilbertClassMap = φ.toStarPositiveFunctional.hilbertClassMap := by
  rfl

/-- Canonical unit cyclic vector in the completed GNS Hilbert space `φ.hilbertGNS`. -/
def hilbertCyclicVector (φ : StarProbabilitySpace A) : φ.hilbertGNS :=
  φ.toStarPositiveFunctional.hilbertCyclicVector

/-- Definitional unfolding of `StarProbabilitySpace.hilbertCyclicVector`. -/
theorem hilbertCyclicVector_def (φ : StarProbabilitySpace A) :
    φ.hilbertCyclicVector = φ.toStarPositiveFunctional.hilbertCyclicVector := by
  rfl

/-- The completed GNS cyclic vector has norm `1`. -/
@[simp, grind =]
theorem norm_hilbertCyclicVector (φ : StarProbabilitySpace A) : ‖φ.hilbertCyclicVector‖ = 1 :=
  φ.toStarPositiveFunctional.norm_hilbertCyclicVector (by simp)

/-- Pairing the completed GNS cyclic vector with `φ.hilbertClassMap a` recovers `φ a`. -/
@[simp, grind =]
theorem inner_hilbertCyclicVector_hilbertClassMap (φ : StarProbabilitySpace A) (a : A) :
    ⟪φ.hilbertCyclicVector, φ.hilbertClassMap a⟫_ℂ = φ a := by
  simpa only [hilbertCyclicVector_def, hilbertClassMap_def, toStarPositiveFunctional_apply] using
    φ.toStarPositiveFunctional.inner_hilbertCyclicVector_hilbertClassMap a

/-- Unital $*$-subalgebra of elements acting continuously by left multiplication on `φ.gns`. -/
def boundedSubalgebra (φ : StarProbabilitySpace A) : StarSubalgebra ℂ A :=
  φ.toStarPositiveFunctional.boundedSubalgebra

/-- Definitional unfolding of `StarProbabilitySpace.boundedSubalgebra`. -/
theorem boundedSubalgebra_def (φ : StarProbabilitySpace A) :
    φ.boundedSubalgebra = φ.toStarPositiveFunctional.boundedSubalgebra := by
  rfl

/-- Bounded GNS $*$-representation of `A` on `φ.hilbertGNS` when every element acts continuously. -/
def boundedRepresentation (φ : StarProbabilitySpace A)
    (hA : ∀ a : A, Continuous (φ.toStarPositiveFunctional.leftMul a)) :
    A →⋆ₐ[ℂ] (φ.hilbertGNS →L[ℂ] φ.hilbertGNS) :=
  φ.toStarPositiveFunctional.boundedRepresentation hA

/-- Definitional unfolding of `StarProbabilitySpace.boundedRepresentation`. -/
theorem boundedRepresentation_def (φ : StarProbabilitySpace A)
    (hA : ∀ a : A, Continuous (φ.toStarPositiveFunctional.leftMul a)) :
    φ.boundedRepresentation hA = φ.toStarPositiveFunctional.boundedRepresentation hA := by
  rfl

end StarModuleOps

/-! #### Moments, Word Moments, Partition Moments, and Free Cumulants -/

section Moments

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

/-- The $n$-th algebraic moment $\varphi(a^n)$ of `a : A` in `φ : StarProbabilitySpace A`. -/
def moment (φ : StarProbabilitySpace A) (a : A) (n : ℕ) : ℂ :=
  φ (a ^ n)

/-- Definitional unfolding of `StarProbabilitySpace.moment`. -/
theorem moment_def (φ : StarProbabilitySpace A) (a : A) (n : ℕ) :
    φ.moment a n = φ (a ^ n) := by
  rfl

/-- The zeroth moment of any element is `1`. -/
@[simp, grind =]
theorem moment_zero (φ : StarProbabilitySpace A) (a : A) : φ.moment a 0 = 1 := by
  simp [moment_def]

/-- The first moment of `a` is `φ a`. -/
@[simp, grind =]
theorem moment_one (φ : StarProbabilitySpace A) (a : A) : φ.moment a 1 = φ a := by
  simp [moment_def]

/-- The ordered word moment $\varphi(w_1 \cdots w_k)$ of a list `w : List A`. -/
def wordMoment (φ : StarProbabilitySpace A) (w : List A) : ℂ :=
  φ w.prod

/-- Definitional unfolding of `StarProbabilitySpace.wordMoment`. -/
theorem wordMoment_def (φ : StarProbabilitySpace A) (w : List A) :
    φ.wordMoment w = φ w.prod := by
  rfl

/-- The empty word moment equals `1`. -/
@[simp, grind =]
theorem wordMoment_nil (φ : StarProbabilitySpace A) : φ.wordMoment [] = 1 := by
  simp [wordMoment_def]

/-- Word moment of a cons list `a :: w`. -/
@[simp, grind =]
theorem wordMoment_cons (φ : StarProbabilitySpace A) (a : A) (w : List A) :
    φ.wordMoment (a :: w) = φ (a * w.prod) := by
  simp [wordMoment_def]

/-- Block partition moment `TauCeti.partitionMoment φ a P` in a `StarProbabilitySpace`. -/
def partitionMoment (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (a : α → A) {s : Finset α} (P : Finpartition s) : ℂ :=
  TauCeti.partitionMoment φ a P

/-- Definitional unfolding of `StarProbabilitySpace.partitionMoment`. -/
theorem partitionMoment_def (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (a : α → A) {s : Finset α} (P : Finpartition s) :
    φ.partitionMoment a P = TauCeti.partitionMoment φ a P := by
  rfl

/-- Partition moment of the discrete partition `⊥` is the product of individual expectations. -/
@[simp, grind =]
theorem partitionMoment_bot (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (a : α → A) (s : Finset α) :
    φ.partitionMoment a (⊥ : Finpartition s) = ∏ i ∈ s, φ (a i) :=
  TauCeti.partitionMoment_bot φ a

/-- Partition moment of the indiscrete partition `⊤` on a nonempty finite set. -/
@[simp, grind =]
theorem partitionMoment_top (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (a : α → A) {s : Finset α} (hs : s.Nonempty) :
    φ.partitionMoment a (⊤ : Finpartition s) = φ ((s.sort.map a).prod) :=
  TauCeti.partitionMoment_top φ a hs

/-- Partition moment of a constant family evaluates to the product of power moments. -/
@[simp]
theorem partitionMoment_const (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (x : A) {s : Finset α} (P : Finpartition s) :
    φ.partitionMoment (fun _ ↦ x) P = ∏ B ∈ P.parts, φ (x ^ #B) :=
  TauCeti.partitionMoment_const φ x P

/-- Joint free cumulant `TauCeti.freeCumulant φ a s` in a `StarProbabilitySpace`. -/
def freeCumulant (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (a : α → A) (s : Finset α) : ℂ :=
  TauCeti.freeCumulant φ a s

/-- Definitional unfolding of `StarProbabilitySpace.freeCumulant`. -/
theorem freeCumulant_def (φ : StarProbabilitySpace A) {α : Type*} [LinearOrder α]
    (a : α → A) (s : Finset α) :
    φ.freeCumulant a s = TauCeti.freeCumulant φ a s := by
  rfl

end Moments

end StarProbabilitySpace

end StarProbabilitySpaceDefs

/-! ### Traciality and Faithfulness -/

section TracialAndFaithful

section Tracial

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A complex-linear functional `φ : A →ₗ[ℂ] ℂ` is *tracial* if `φ (a * b) = φ (b * a)` for all
`a, b : A`. -/
def IsTracialFunctional (φ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ a b : A, φ (a * b) = φ (b * a)

/-- Definitional unfolding of `IsTracialFunctional`. -/
theorem isTracialFunctional_def (φ : A →ₗ[ℂ] ℂ) :
    IsTracialFunctional φ = ∀ a b : A, φ (a * b) = φ (b * a) := by
  rfl

/-- Characterization of `IsTracialFunctional`. -/
@[simp, grind =]
theorem isTracialFunctional_iff (φ : A →ₗ[ℂ] ℂ) :
    IsTracialFunctional φ ↔ ∀ a b : A, φ (a * b) = φ (b * a) :=
  Iff.rfl

/-- Tracial functionals satisfy `φ (a * b) = φ (b * a)`. -/
theorem IsTracialFunctional.apply_mul_comm {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsTracialFunctional φ) (a b : A) :
    φ (a * b) = φ (b * a) :=
  hφ a b

/-- Pulling back a tracial functional along a unital algebra homomorphism preserves traciality. -/
theorem IsTracialFunctional.comp {B : Type*} [Ring B] [Algebra ℂ B]
    {φ : B →ₗ[ℂ] ℂ} (hφ : IsTracialFunctional φ) (f : A →ₐ[ℂ] B) :
    IsTracialFunctional (φ.comp f.toLinearMap) := by
  intro a b
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  exact hφ (f a) (f b)

/-- A `StarProbabilitySpace` is *tracial* when its underlying linear map is tracial. -/
def StarProbabilitySpace.IsTracial [StarRing A] (φ : StarProbabilitySpace A) : Prop :=
  IsTracialFunctional φ.toLinearMap

/-- Characterization of `StarProbabilitySpace.IsTracial`. -/
@[simp, grind =]
theorem StarProbabilitySpace.isTracial_iff [StarRing A] (φ : StarProbabilitySpace A) :
    φ.IsTracial ↔ ∀ a b : A, φ (a * b) = φ (b * a) :=
  Iff.rfl

/-- Cyclic commutativity of multiplication under a tracial `StarProbabilitySpace`. -/
theorem StarProbabilitySpace.IsTracial.apply_mul_comm [StarRing A]
    {φ : StarProbabilitySpace A} (hφ : φ.IsTracial) (a b : A) :
    φ (a * b) = φ (b * a) :=
  hφ a b

end Tracial

section Faithful

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

/-- A complex-linear functional `φ : A →ₗ[ℂ] ℂ` on a $*$-algebra is *faithful* if
`φ (star a * a) = 0` forces `a = 0`. -/
def IsFaithfulFunctional (φ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ a : A, φ (star a * a) = 0 → a = 0

/-- Definitional unfolding of `IsFaithfulFunctional`. -/
theorem isFaithfulFunctional_def (φ : A →ₗ[ℂ] ℂ) :
    IsFaithfulFunctional φ = ∀ a : A, φ (star a * a) = 0 → a = 0 := by
  rfl

/-- Characterization of `IsFaithfulFunctional`. -/
@[simp, grind =]
theorem isFaithfulFunctional_iff (φ : A →ₗ[ℂ] ℂ) :
    IsFaithfulFunctional φ ↔ ∀ a : A, φ (star a * a) = 0 → a = 0 :=
  Iff.rfl

/-- A `StarProbabilitySpace` is *faithful* when its underlying linear map is faithful. -/
def StarProbabilitySpace.IsFaithful (φ : StarProbabilitySpace A) : Prop :=
  IsFaithfulFunctional φ.toLinearMap

/-- Characterization of `StarProbabilitySpace.IsFaithful`. -/
@[simp, grind =]
theorem StarProbabilitySpace.isFaithful_iff (φ : StarProbabilitySpace A) :
    φ.IsFaithful ↔ ∀ a : A, φ (star a * a) = 0 → a = 0 :=
  Iff.rfl

/-- A `TauCeti.StarPositiveFunctional` is faithful if and only if its GNS null submodule is
trivial. -/
theorem isFaithfulFunctional_iff_nullSubmodule_eq_bot [StarModule ℂ A]
    (φ : TauCeti.StarPositiveFunctional A) :
    IsFaithfulFunctional φ.toLinearMap ↔ φ.nullSubmodule = ⊥ := by
  constructor
  · intro hφ
    rw [eq_bot_iff]
    intro a ha
    rw [φ.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero] at ha
    exact (Submodule.mem_bot ℂ).mpr (hφ a ha)
  · intro hbot a ha
    exact (φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hbot a).mp ha

/-- A faithful `TauCeti.StarPositiveFunctional` has an injective algebraic GNS representation. -/
theorem IsFaithfulFunctional.injective_representation [StarModule ℂ A]
    {φ : TauCeti.StarPositiveFunctional A} (hφ : IsFaithfulFunctional φ.toLinearMap) :
    Function.Injective φ.representation := by
  have hbot : φ.nullSubmodule = ⊥ :=
    (isFaithfulFunctional_iff_nullSubmodule_eq_bot φ).mp hφ
  exact φ.representation_injective_of_classMap_injective (φ.classMap_injective_iff.mpr hbot)

/-- A faithful `StarProbabilitySpace` has trivial GNS null submodule. -/
theorem StarProbabilitySpace.IsFaithful.nullSubmodule_eq_bot [StarModule ℂ A]
    {φ : StarProbabilitySpace A} (hφ : φ.IsFaithful) :
    φ.toStarPositiveFunctional.nullSubmodule = ⊥ := by
  have h' : IsFaithfulFunctional φ.toStarPositiveFunctional.toLinearMap := by
    rw [StarProbabilitySpace.toLinearMap_toStarPositiveFunctional]
    exact hφ
  exact (isFaithfulFunctional_iff_nullSubmodule_eq_bot φ.toStarPositiveFunctional).mp h'

/-- A faithful `StarProbabilitySpace` has an injective algebraic GNS representation. -/
theorem StarProbabilitySpace.IsFaithful.injective_representation [StarModule ℂ A]
    {φ : StarProbabilitySpace A} (hφ : φ.IsFaithful) :
    Function.Injective φ.representation := by
  have h' : IsFaithfulFunctional φ.toStarPositiveFunctional.toLinearMap := by
    rw [StarProbabilitySpace.toLinearMap_toStarPositiveFunctional]
    exact hφ
  exact IsFaithfulFunctional.injective_representation (φ := φ.toStarPositiveFunctional) h'

end Faithful

end TracialAndFaithful

/-! ### GNS $L^2$-Seminorm, Triple Norm, and Multi-Factor Word Cauchy–Schwarz Bounds -/

section SeminormsAndCauchySchwarz

section OmegaSeminorm

variable {A : Type*} [NonUnitalRing A] [Module ℂ A] [StarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A]

/-- The GNS $L^2$-seminorm
$\Vert a \Vert_\varphi = \varphi(a^* a)^{1/2} = \Vert [a] \Vert_{\mathrm{GNS}}$
for a positive linear functional `φ : TauCeti.StarPositiveFunctional A`. -/
def omegaL2Seminorm (φ : TauCeti.StarPositiveFunctional A) (a : A) : ℝ :=
  ‖φ.classMap a‖

/-- Definitional unfolding of `omegaL2Seminorm`. -/
theorem omegaL2Seminorm_def (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    omegaL2Seminorm φ a = ‖φ.classMap a‖ := by
  rfl

/-- The GNS $L^2$-seminorm is nonnegative. -/
theorem omegaL2Seminorm_nonneg (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    0 ≤ omegaL2Seminorm φ a :=
  norm_nonneg _

/-- Squared GNS $L^2$-seminorm equals `(φ (star a * a)).re`. -/
theorem omegaL2Seminorm_sq (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    omegaL2Seminorm φ a ^ 2 = (φ (star a * a)).re :=
  φ.norm_classMap_sq a

/-- Subadditivity (triangle inequality) of `omegaL2Seminorm`. -/
theorem omegaL2Seminorm_add_le (φ : TauCeti.StarPositiveFunctional A) (a b : A) :
    omegaL2Seminorm φ (a + b) ≤ omegaL2Seminorm φ a + omegaL2Seminorm φ b := by
  simpa [omegaL2Seminorm_def, map_add] using norm_add_le (φ.classMap a) (φ.classMap b)

/-- Absolute homogeneity of `omegaL2Seminorm`. -/
@[simp, grind =]
theorem omegaL2Seminorm_smul (φ : TauCeti.StarPositiveFunctional A) (c : ℂ) (a : A) :
    omegaL2Seminorm φ (c • a) = ‖c‖ * omegaL2Seminorm φ a := by
  simp [omegaL2Seminorm_def, norm_smul]

end OmegaSeminorm

section OmegaSeminormUnital

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- For a tracial positive functional, `omegaL2Seminorm φ (star a) = omegaL2Seminorm φ a`. -/
theorem omegaL2Seminorm_star_eq_of_isTracial (φ : TauCeti.StarPositiveFunctional A)
    (htr : IsTracialFunctional φ.toLinearMap) (a : A) :
    omegaL2Seminorm φ (star a) = omegaL2Seminorm φ a := by
  rw [← sq_eq_sq₀ (omegaL2Seminorm_nonneg φ _) (omegaL2Seminorm_nonneg φ _),
    omegaL2Seminorm_sq, omegaL2Seminorm_sq, star_star]
  exact congrArg Complex.re (htr a (star a))

end OmegaSeminormUnital

section TripleNorm

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- The triple norm `|||a||| = max ‖a‖ (max ‖φ.classMap (star a)‖ ‖φ.classMap a‖)` combining the
algebra norm with both GNS $L^2$-seminorms $\varphi(a a^*)^{1/2}$ and $\varphi(a^* a)^{1/2}$. -/
def tripleNorm (φ : TauCeti.StarPositiveFunctional A) (a : A) : ℝ :=
  max ‖a‖ (max ‖φ.classMap (star a)‖ ‖φ.classMap a‖)

/-- Definitional unfolding of `tripleNorm`. -/
theorem tripleNorm_def (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    tripleNorm φ a = max ‖a‖ (max ‖φ.classMap (star a)‖ ‖φ.classMap a‖) := by
  rfl

/-- `tripleNorm` is nonnegative. -/
theorem tripleNorm_nonneg (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    0 ≤ tripleNorm φ a :=
  le_max_of_le_left (norm_nonneg a)

/-- The algebra norm is bounded by `tripleNorm`. -/
theorem norm_le_tripleNorm (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    ‖a‖ ≤ tripleNorm φ a :=
  le_max_left _ _

/-- The GNS $L^2$-seminorm of `a` is bounded by `tripleNorm`. -/
theorem omegaL2Seminorm_le_tripleNorm (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    omegaL2Seminorm φ a ≤ tripleNorm φ a :=
  le_max_of_le_right (le_max_right _ _)

/-- The GNS $L^2$-seminorm of `star a` is bounded by `tripleNorm`. -/
theorem omegaL2Seminorm_star_le_tripleNorm (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    omegaL2Seminorm φ (star a) ≤ tripleNorm φ a :=
  le_max_of_le_right (le_max_left _ _)

/-- `tripleNorm` is invariant under involution `star` for isometric star algebras
(`‖star a‖ = ‖a‖`). -/
theorem tripleNorm_star_eq [NormedStarGroup A] (φ : TauCeti.StarPositiveFunctional A) (a : A) :
    tripleNorm φ (star a) = tripleNorm φ a := by
  simp [tripleNorm_def, norm_star, star_star, max_comm ‖φ.classMap a‖]

end TripleNorm

section WordCauchySchwarz

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- Two-factor GNS Cauchy–Schwarz inequality:
`‖φ (x * z)‖ ≤ ‖φ.classMap (star x)‖ * ‖φ.classMap z‖`. -/
theorem norm_map_mul_le_norm_classMap (φ : TauCeti.StarPositiveFunctional A) (x z : A) :
    ‖φ (x * z)‖ ≤ ‖φ.classMap (star x)‖ * ‖φ.classMap z‖ := by
  have hinner : ⟪φ.classMap (star x), φ.classMap z⟫_ℂ = φ (x * z) := by
    rw [φ.inner_classMap, star_star]
  calc
    ‖φ (x * z)‖ = ‖⟪φ.classMap (star x), φ.classMap z⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖φ.classMap (star x)‖ * ‖φ.classMap z‖ := norm_inner_le_norm _ _

/-- One-step contraction of the GNS norm under bounded left multiplication:
if `0 ≤ R` and `∀ b, φ (star b * star y * y * b) ≤ (R : ℂ) ^ 2 * φ (star b * b)`, then
`‖φ.classMap (y * z)‖ ≤ R * ‖φ.classMap z‖`. -/
private theorem norm_classMap_mul_le_of_bound (φ : TauCeti.StarPositiveFunctional A)
    {y : A} {R : ℝ} (hR : 0 ≤ R)
    (hy : ∀ b : A, φ (star b * star y * y * b) ≤ (R : ℂ) ^ 2 * φ (star b * b)) (z : A) :
    ‖φ.classMap (y * z)‖ ≤ R * ‖φ.classMap z‖ := by
  have h := (φ.forall_norm_leftMul_le_iff hR).mpr hy (φ.classMap z)
  simpa only [φ.leftMul_classMap] using h

/-- Inductive product bound on GNS classes along a finite tuple `y : Fin n → A`. -/
private theorem norm_classMap_listProd_mul_le (φ : TauCeti.StarPositiveFunctional A) :
    ∀ {n : ℕ} (y : Fin n → A) (R : Fin n → ℝ),
      (∀ i, 0 ≤ R i) →
      (∀ i b, φ (star b * star (y i) * y i * b) ≤ (R i : ℂ) ^ 2 * φ (star b * b)) →
      ∀ z : A, ‖φ.classMap ((List.ofFn y).prod * z)‖ ≤ (∏ i, R i) * ‖φ.classMap z‖
  | 0, _, _, _, _, z => by simp
  | n + 1, y, R, hR, hy, z => by
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, Fin.prod_univ_succ, mul_assoc]
    have hstep := norm_classMap_mul_le_of_bound φ (hR 0) (hy 0)
      ((List.ofFn (fun i : Fin n ↦ y i.succ)).prod * z)
    have htail := norm_classMap_listProd_mul_le φ (fun i : Fin n ↦ y i.succ)
      (fun i : Fin n ↦ R i.succ) (fun i ↦ hR i.succ) (fun i ↦ hy i.succ) z
    exact hstep.trans (mul_le_mul_of_nonneg_left htail (hR 0))

/-- **Multi-factor Cauchy–Schwarz word estimate (GNS-bounded version)**:
if `0 ≤ R i` and `φ (star b * star (y i) * y i * b) ≤ (R i : ℂ) ^ 2 * φ (star b * b)` for all
`i : Fin n` and `b : A`, then
`‖φ (x * (List.ofFn y).prod * z)‖ ≤ ‖φ.classMap (star x)‖ * (∏ i, R i) * ‖φ.classMap z‖`. -/
theorem norm_map_mul_word_mul_le (φ : TauCeti.StarPositiveFunctional A)
    (x : A) {n : ℕ} (y : Fin n → A) (R : Fin n → ℝ)
    (hR : ∀ i, 0 ≤ R i)
    (hy : ∀ i b, φ (star b * star (y i) * y i * b) ≤ (R i : ℂ) ^ 2 * φ (star b * b))
    (z : A) :
    ‖φ (x * (List.ofFn y).prod * z)‖ ≤
      ‖φ.classMap (star x)‖ * (∏ i : Fin n, R i) * ‖φ.classMap z‖ := by
  rw [mul_assoc x (List.ofFn y).prod z]
  have h1 := norm_map_mul_le_norm_classMap φ x ((List.ofFn y).prod * z)
  have h2 := norm_classMap_listProd_mul_le φ y R hR hy z
  have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg (φ.classMap (star x)))
  exact (h1.trans hmul).trans_eq (mul_assoc _ _ _).symm

/-- **$C^*$-algebra multi-factor Cauchy–Schwarz word estimate**:
for any `StarProbabilitySpace` on a unital $C^*$-algebra `A`,
`‖φ (x * (List.ofFn y).prod * z)‖ ≤ ‖φ.classMap (star x)‖ * (∏ i, ‖y i‖) * ‖φ.classMap z‖`. -/
theorem norm_map_mul_word_mul_le_of_cstar {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : StarProbabilitySpace A)
    (x : A) {n : ℕ} (y : Fin n → A) (z : A) :
    ‖φ (x * (List.ofFn y).prod * z)‖ ≤
      ‖φ.classMap (star x)‖ * (∏ i : Fin n, ‖y i‖) * ‖φ.classMap z‖ := by
  have hy : ∀ (i : Fin n) (b : A),
      φ.toStarPositiveFunctional (star b * star (y i) * y i * b) ≤
        (‖y i‖ : ℂ) ^ 2 * φ.toStarPositiveFunctional (star b * b) := by
    intro i b
    exact φ.toStarPositiveFunctional.apply_star_mul_self_le_of_cstar
      φ.toPositiveLinearMap (StarAlgHom.id ℂ A) (fun _ ↦ by simp) (le_rfl) b
  simpa only [StarProbabilitySpace.toStarPositiveFunctional_apply,
    StarProbabilitySpace.classMap_def] using
    norm_map_mul_word_mul_le φ.toStarPositiveFunctional x y (fun i ↦ ‖y i‖)
      (fun _ ↦ norm_nonneg _) hy z

end WordCauchySchwarz

section WordCauchySchwarzNormed

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- **Multi-factor triple-norm word estimate (general GNS-bounded form)**:
for any word `w : Fin (n + 2) → A` whose interior letters `w (Fin.succ i).castSucc` satisfy
the GNS operator bound with constant `‖w (Fin.succ i).castSucc‖`,
`‖φ (List.ofFn w).prod‖ ≤ ∏ i : Fin (n + 2), tripleNorm φ (w i)`. -/
theorem norm_map_word_le_prod_tripleNorm
    (φ : TauCeti.StarPositiveFunctional A) {n : ℕ} (w : Fin (n + 2) → A)
    (hy : ∀ (i : Fin n) (b : A),
      φ (star b * star (w i.succ.castSucc) * w i.succ.castSucc * b) ≤
        (‖w i.succ.castSucc‖ : ℂ) ^ 2 * φ (star b * b)) :
    ‖φ (List.ofFn w).prod‖ ≤ ∏ i : Fin (n + 2), tripleNorm φ (w i) := by
  have hprod : (List.ofFn w).prod =
      w 0 * (List.ofFn (fun i : Fin n ↦ w i.succ.castSucc)).prod * w (Fin.last (n + 1)) := by
    rw [List.ofFn_succ, List.prod_cons,
      List.ofFn_succ' (fun i : Fin (n + 1) ↦ w i.succ), List.prod_concat, mul_assoc]
    rfl
  rw [hprod]
  have hcs := norm_map_mul_word_mul_le φ (w 0) (fun i : Fin n ↦ w i.succ.castSucc)
    (fun i : Fin n ↦ ‖w i.succ.castSucc‖) (fun _ ↦ norm_nonneg _) hy (w (Fin.last (n + 1)))
  have h1 : ‖φ.classMap (star (w 0))‖ ≤ tripleNorm φ (w 0) :=
    omegaL2Seminorm_star_le_tripleNorm φ (w 0)
  have h2 : (∏ i : Fin n, ‖w i.succ.castSucc‖) ≤
      ∏ i : Fin n, tripleNorm φ (w i.succ.castSucc) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ norm_le_tripleNorm φ _)
  have h3 : ‖φ.classMap (w (Fin.last (n + 1)))‖ ≤ tripleNorm φ (w (Fin.last (n + 1))) :=
    omegaL2Seminorm_le_tripleNorm φ (w (Fin.last (n + 1)))
  have hprod_split :
      tripleNorm φ (w 0) * (∏ i : Fin n, tripleNorm φ (w i.succ.castSucc)) *
        tripleNorm φ (w (Fin.last (n + 1))) =
      ∏ i : Fin (n + 2), tripleNorm φ (w i) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (n := n) (f := fun i : Fin (n + 1) ↦
      tripleNorm φ (w i.succ)), mul_assoc]
    rfl
  refine hcs.trans ?_
  rw [← hprod_split]
  have hbound12 :
      ‖φ.classMap (star (w 0))‖ * (∏ i : Fin n, ‖w i.succ.castSucc‖) ≤
        tripleNorm φ (w 0) * (∏ i : Fin n, tripleNorm φ (w i.succ.castSucc)) :=
    mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (tripleNorm_nonneg φ _)
  exact mul_le_mul hbound12 h3 (norm_nonneg _)
    (mul_nonneg (tripleNorm_nonneg φ _) (Finset.prod_nonneg fun _ _ ↦ tripleNorm_nonneg φ _))

/-- **$C^*$-algebra triple-norm word estimate**:
for any `StarProbabilitySpace` on a unital $C^*$-algebra `A` and any word `w : Fin (n + 2) → A`,
`‖φ (List.ofFn w).prod‖ ≤ ∏ i : Fin (n + 2), tripleNorm φ.toStarPositiveFunctional (w i)`. -/
theorem norm_map_word_le_prod_tripleNorm_of_cstar {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : StarProbabilitySpace A) {n : ℕ} (w : Fin (n + 2) → A) :
    ‖φ (List.ofFn w).prod‖ ≤ ∏ i : Fin (n + 2), tripleNorm φ.toStarPositiveFunctional (w i) := by
  have hy : ∀ (i : Fin n) (b : A),
      φ.toStarPositiveFunctional (star b * star (w i.succ.castSucc) * w i.succ.castSucc * b) ≤
        (‖w i.succ.castSucc‖ : ℂ) ^ 2 * φ.toStarPositiveFunctional (star b * b) := by
    intro i b
    exact φ.toStarPositiveFunctional.apply_star_mul_self_le_of_cstar
      φ.toPositiveLinearMap (StarAlgHom.id ℂ A) (fun _ ↦ by simp) (le_rfl) b
  simpa only [StarProbabilitySpace.toStarPositiveFunctional_apply] using
    norm_map_word_le_prod_tripleNorm φ.toStarPositiveFunctional w hy

end WordCauchySchwarzNormed

end SeminormsAndCauchySchwarz

/-! ### Moment Growth Predicate and State-Preserving $*$-Equivalences -/

section MomentGrowthAndEquiv

section MomentGrowth

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Exponential/super-exponential moment growth bound with weight function `ℓ : ι → ℝ` for a
family `g : ι → A` under `φ : A →ₗ[ℂ] ℂ`: `∀ i, 0 < ℓ i` and there exists `C > 0` such that
`‖φ (List.ofFn (fun k ↦ g (w k))).prod‖ ≤ C * (n : ℝ) ^ n * ∏ k, ℓ (w k)` for all `n` and
words `w : Fin n → ι`. -/
def HasMomentGrowth (φ : A →ₗ[ℂ] ℂ) {ι : Type*} (g : ι → A) (ℓ : ι → ℝ) : Prop :=
  (∀ i : ι, 0 < ℓ i) ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (w : Fin n → ι),
      ‖φ (List.ofFn (fun k ↦ g (w k))).prod‖ ≤ C * (n : ℝ) ^ n * ∏ k : Fin n, ℓ (w k)

/-- Definitional unfolding of `HasMomentGrowth`. -/
theorem hasMomentGrowth_def (φ : A →ₗ[ℂ] ℂ) {ι : Type*} (g : ι → A) (ℓ : ι → ℝ) :
    HasMomentGrowth φ g ℓ =
      ((∀ i : ι, 0 < ℓ i) ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (w : Fin n → ι),
          ‖φ (List.ofFn (fun k ↦ g (w k))).prod‖ ≤ C * (n : ℝ) ^ n * ∏ k : Fin n, ℓ (w k)) := by
  rfl

/-- Characterization of `HasMomentGrowth`. -/
@[simp, grind =]
theorem hasMomentGrowth_iff (φ : A →ₗ[ℂ] ℂ) {ι : Type*} (g : ι → A) (ℓ : ι → ℝ) :
    HasMomentGrowth φ g ℓ ↔
      (∀ i : ι, 0 < ℓ i) ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (w : Fin n → ι),
          ‖φ (List.ofFn (fun k ↦ g (w k))).prod‖ ≤ C * (n : ℝ) ^ n * ∏ k : Fin n, ℓ (w k) :=
  Iff.rfl

/-- Pure product growth bounds (without the `(n : ℝ) ^ n` factor) imply `HasMomentGrowth`. -/
theorem hasMomentGrowth_of_prod_bound (φ : A →ₗ[ℂ] ℂ) {ι : Type*} (g : ι → A) (ℓ : ι → ℝ)
    (hℓ : ∀ i : ι, 0 < ℓ i) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ (n : ℕ) (w : Fin n → ι),
      ‖φ (List.ofFn (fun k ↦ g (w k))).prod‖ ≤ C * ∏ k : Fin n, ℓ (w k)) :
    HasMomentGrowth φ g ℓ := by
  refine ⟨hℓ, C, hC, fun n w ↦ (hbound n w).trans ?_⟩
  have hprod_nonneg : 0 ≤ ∏ k : Fin n, ℓ (w k) := Finset.prod_nonneg fun k _ ↦ (hℓ (w k)).le
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ n := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact one_le_pow₀ hm
  calc
    C * ∏ k : Fin n, ℓ (w k) = (C * 1) * ∏ k : Fin n, ℓ (w k) := by ring
    _ ≤ (C * (n : ℝ) ^ n) * ∏ k : Fin n, ℓ (w k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hprod_nonneg

end MomentGrowth

section StatePreservingStarEquiv

variable {A B C : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]
  [Ring C] [Algebra ℂ C] [StarRing C]

/-- A unital $*$-algebra isomorphism `e : A ≃⋆ₐ[ℂ] B` is *state-preserving* between
`φ : StarProbabilitySpace A` and `ψ : StarProbabilitySpace B` when `ψ (e a) = φ a` for all
`a : A`. -/
def IsStatePreservingStarEquiv (φ : StarProbabilitySpace A) (ψ : StarProbabilitySpace B)
    (e : A ≃⋆ₐ[ℂ] B) : Prop :=
  ∀ a : A, ψ (e a) = φ a

/-- Definitional unfolding of `IsStatePreservingStarEquiv`. -/
theorem isStatePreservingStarEquiv_def (φ : StarProbabilitySpace A) (ψ : StarProbabilitySpace B)
    (e : A ≃⋆ₐ[ℂ] B) :
    IsStatePreservingStarEquiv φ ψ e = ∀ a : A, ψ (e a) = φ a := by
  rfl

/-- Characterization of `IsStatePreservingStarEquiv`. -/
@[simp, grind =]
theorem isStatePreservingStarEquiv_iff (φ : StarProbabilitySpace A) (ψ : StarProbabilitySpace B)
    (e : A ≃⋆ₐ[ℂ] B) :
    IsStatePreservingStarEquiv φ ψ e ↔ ∀ a : A, ψ (e a) = φ a :=
  Iff.rfl

/-- The identity $*$-equivalence is state-preserving on any `StarProbabilitySpace`. -/
theorem IsStatePreservingStarEquiv.refl (φ : StarProbabilitySpace A) :
    IsStatePreservingStarEquiv φ φ (StarAlgEquiv.refl ℂ A) := fun _ ↦ rfl

/-- Symmetry of `IsStatePreservingStarEquiv`. -/
theorem IsStatePreservingStarEquiv.symm {φ : StarProbabilitySpace A} {ψ : StarProbabilitySpace B}
    {e : A ≃⋆ₐ[ℂ] B} (he : IsStatePreservingStarEquiv φ ψ e) :
    IsStatePreservingStarEquiv ψ φ e.symm := by
  intro b
  simpa only [StarAlgEquiv.apply_symm_apply] using (he (e.symm b)).symm

/-- Transitivity of `IsStatePreservingStarEquiv`. -/
theorem IsStatePreservingStarEquiv.trans {φ : StarProbabilitySpace A} {ψ : StarProbabilitySpace B}
    {χ : StarProbabilitySpace C} {e₁ : A ≃⋆ₐ[ℂ] B} {e₂ : B ≃⋆ₐ[ℂ] C}
    (h₁ : IsStatePreservingStarEquiv φ ψ e₁) (h₂ : IsStatePreservingStarEquiv ψ χ e₂) :
    IsStatePreservingStarEquiv φ χ (e₁.trans e₂) := by
  intro a
  simp only [StarAlgEquiv.trans_apply]
  exact (h₂ (e₁ a)).trans (h₁ a)

/-- State-preserving $*$-equivalences preserve moments. -/
theorem IsStatePreservingStarEquiv.moment_eq {φ : StarProbabilitySpace A}
    {ψ : StarProbabilitySpace B} {e : A ≃⋆ₐ[ℂ] B}
    (he : IsStatePreservingStarEquiv φ ψ e) (a : A) (n : ℕ) :
    ψ.moment (e a) n = φ.moment a n := by
  rw [StarProbabilitySpace.moment_def, StarProbabilitySpace.moment_def, ← map_pow e a n]
  exact he (a ^ n)

/-- State-preserving $*$-equivalences preserve word moments. -/
theorem IsStatePreservingStarEquiv.wordMoment_eq {φ : StarProbabilitySpace A}
    {ψ : StarProbabilitySpace B} {e : A ≃⋆ₐ[ℂ] B}
    (he : IsStatePreservingStarEquiv φ ψ e) (w : List A) :
    ψ.wordMoment (w.map e) = φ.wordMoment w := by
  rw [StarProbabilitySpace.wordMoment_def, StarProbabilitySpace.wordMoment_def, ← map_list_prod e]
  exact he w.prod

/-- State-preserving $*$-equivalences preserve partition moments. -/
theorem IsStatePreservingStarEquiv.partitionMoment_eq {φ : StarProbabilitySpace A}
    {ψ : StarProbabilitySpace B} {e : A ≃⋆ₐ[ℂ] B}
    (he : IsStatePreservingStarEquiv φ ψ e) {α : Type*} [LinearOrder α]
    (a : α → A) {s : Finset α} (P : Finpartition s) :
    ψ.partitionMoment (fun i ↦ e (a i)) P = φ.partitionMoment a P := by
  rw [StarProbabilitySpace.partitionMoment_def, StarProbabilitySpace.partitionMoment_def,
    TauCeti.partitionMoment_def, TauCeti.partitionMoment_def]
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  have hmap : (B.sort.map fun i ↦ e (a i)).prod = e (B.sort.map a).prod := by
    change (B.sort.map (⇑e ∘ a)).prod = e (B.sort.map a).prod
    rw [← List.map_map, map_list_prod]
  rw [hmap]
  exact he _

end StatePreservingStarEquiv

end MomentGrowthAndEquiv

/-! ### Non-Vacuity and Separation Witnesses on `ℂ` and $M_2(\mathbb{C})$ -/

section Witnesses

/-- The canonical unital algebraic $*$-probability space on `ℂ` given by `LinearMap.id`. -/
def complexStarProbabilitySpace : StarProbabilitySpace ℂ where
  toLinearMap := LinearMap.id
  map_one' := rfl
  square_nonneg' z := by
    simpa only [LinearMap.id_apply] using star_mul_self_nonneg z

/-- Evaluation of `complexStarProbabilitySpace`. -/
@[simp, grind =]
theorem complexStarProbabilitySpace_apply (z : ℂ) : complexStarProbabilitySpace z = z := by
  rfl

/-- `complexStarProbabilitySpace` is tracial. -/
theorem isTracial_complexStarProbabilitySpace : complexStarProbabilitySpace.IsTracial := by
  intro a b
  exact mul_comm a b

/-- `complexStarProbabilitySpace` is faithful. -/
theorem isFaithful_complexStarProbabilitySpace : complexStarProbabilitySpace.IsFaithful := by
  intro a ha
  simp only [StarProbabilitySpace.toLinearMap_apply, complexStarProbabilitySpace_apply,
    mul_eq_zero, star_eq_zero, or_self] at ha
  exact ha

/-- Normalized trace state $M \mapsto \frac{1}{2}\mathrm{tr}(M)$ on $M_2(\mathbb{C})$ as a
`StarProbabilitySpace`. -/
def matrixNormalizedTraceSpace : StarProbabilitySpace (Matrix (Fin 2) (Fin 2) ℂ) where
  toLinearMap := ((1 / 2 : ℂ) • Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  map_one' := by
    simp only [LinearMap.smul_apply, Matrix.traceLinearMap_apply, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    norm_num
  square_nonneg' M := by
    simp only [LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul,
      Matrix.star_eq_conjTranspose]
    have hpos : (0 : ℂ) ≤ (Mᴴ * M).trace :=
      (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      have hr : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
      have hcast : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      rw [← hcast]
      exact Complex.zero_le_real.mpr hr
    exact mul_nonneg hhalf hpos

/-- Evaluation of `matrixNormalizedTraceSpace`. -/
@[simp, grind =]
theorem matrixNormalizedTraceSpace_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixNormalizedTraceSpace M = (1 / 2 : ℂ) * M.trace := by
  rfl

/-- The normalized trace on $M_2(\mathbb{C})$ is tracial. -/
theorem isTracial_matrixNormalizedTraceSpace : matrixNormalizedTraceSpace.IsTracial := by
  intro A B
  simp only [StarProbabilitySpace.toLinearMap_apply, matrixNormalizedTraceSpace_apply,
    Matrix.trace_mul_comm A B]

/-- The normalized trace on $M_2(\mathbb{C})$ is faithful. -/
theorem isFaithful_matrixNormalizedTraceSpace : matrixNormalizedTraceSpace.IsFaithful := by
  intro M hM
  simp only [StarProbabilitySpace.toLinearMap_apply, matrixNormalizedTraceSpace_apply,
    Matrix.star_eq_conjTranspose, mul_eq_zero] at hM
  have htr : (Mᴴ * M).trace = 0 := hM.resolve_left (by norm_num)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr

/-- The pure $(0, 0)$-entry vector state $M \mapsto M_{0,0}$ on $M_2(\mathbb{C})$. -/
def matrixEntryZeroSpace : StarProbabilitySpace (Matrix (Fin 2) (Fin 2) ℂ) where
  toLinearMap := Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)
  map_one' := rfl
  square_nonneg' M := by
    simp only [Matrix.entryLinearMap_apply, Matrix.star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self M).diag_nonneg

/-- Evaluation of `matrixEntryZeroSpace`. -/
@[simp, grind =]
theorem matrixEntryZeroSpace_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixEntryZeroSpace M = M 0 0 := by
  rfl

/-- The $(0, 0)$-entry state on $M_2(\mathbb{C})$ is not tracial. -/
theorem not_isTracial_matrixEntryZeroSpace : ¬ matrixEntryZeroSpace.IsTracial := by
  intro htr
  have hcomm := htr (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  simp only [StarProbabilitySpace.toLinearMap_apply, matrixEntryZeroSpace_apply,
    Matrix.single_mul_single_same, Matrix.single_apply, Fin.reduceEq, and_self, ↓reduceIte,
    mul_one] at hcomm
  exact one_ne_zero hcomm

/-- The $(0, 0)$-entry state on $M_2(\mathbb{C})$ is not faithful. -/
theorem not_isFaithful_matrixEntryZeroSpace : ¬ matrixEntryZeroSpace.IsFaithful := by
  intro hfaith
  have hzero : matrixEntryZeroSpace
      (star (Matrix.single 1 1 (1 : ℂ)) * Matrix.single 1 1 (1 : ℂ)) = 0 := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
  have heq := congrFun (congrFun (hfaith _ hzero) 1) 1
  simp at heq

end Witnesses

end ProbabilityTheory
