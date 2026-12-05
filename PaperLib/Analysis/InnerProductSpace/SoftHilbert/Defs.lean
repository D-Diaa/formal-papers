module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Foundational Soft Normed Spaces, Soft Inner Product Spaces, and Soft Hilbert Spaces

Foundational theory of soft sets, soft real and complex numbers/sets, soft vector spaces, soft
normed spaces, the Thakur–Samanta fiber decomposition theorem, soft metric convergence and
completeness, soft inner product spaces (linear in the first argument, conjugate-linear in the
second), soft Hilbert spaces, and canonical constant and parameter-varying models.

## Main declarations

* Soft sets & vector spaces (`PaperLib.InnerProductSpace`): `SoftSet`, `IsNullSoftSet`,
  `IsNonNullSoftSet`, `absSoftSet`, `softMem`, `softElements`, `IsSoftVectorSpace`.
* Soft real/complex sets & numbers: `SoftRealSet`, `SoftComplexSet`, `softConst`, `SoftLe`,
  `SoftGe`, `SoftLt`, `SoftGt`, `toSoftRealSet`, `toSoftComplexSet`, `exists_lt_not_softLt`.
* Soft normed spaces & Thakur–Samanta decomposition: `SoftNormedSpace`, `SoftFiber`,
  `SoftFiber.of`, `SoftFiber.equiv`, `softNorm_eq_of_apply_eq`, `SoftFiber.instNormedAddCommGroup`,
  `SoftFiber.instNormedSpace`, `SoftFiber.norm_of`.
* Soft convergence & completeness: `IsSoftCauchy`, `SoftTendsto`, `SoftHasSum`, `SoftRealHasSum`,
  `IsSoftComplete`, `completeSpace_softFiber_of_isSoftComplete`,
  `isSoftComplete_iff_forall_completeSpace`, `softHasSum_iff_forall_hasSum`,
  `softRealHasSum_iff_forall_hasSum`.
* Soft inner product & soft Hilbert spaces: `SoftInnerProductCore`, `SoftInnerProductSpace`,
  `SoftInnerProductSpace.ofCore`, `SoftFiber.instInnerProductSpace`, `softInner_eq_fiberInner`,
  `norm_softInner_le`.
* Canonical models: `instSoftInnerProductSpaceSelf`, `instIsSoftCompleteSelf`, `ConstSoftHilbert`,
  `ConstSoftHilbert.instSoftInnerProductSpace`, `ConstSoftHilbert.instIsSoftComplete`,
  `ConstSoftHilbert.softInner_lp_apply`, `ConstSoftHilbert.isSoftComplete_lp`,
  `weightedEuclideanSoftInnerCore`, `weightedSoftWeight`, `WeightedSoftHilbert`,
  `WeightedSoftHilbert.instSoftInnerProductSpace`, `WeightedSoftHilbert.instIsSoftComplete`,
  `WeightedSoftHilbert.norm_fiber_zero_ne_one`.

## References

* D. Molodtsov, *Soft set theory—First results*, Computers & Mathematics with Applications
  37(4–5) (1999), 19–31, doi:10.1016/S0898-1221(99)00056-5.
* M. I. Yazar, T. Bilgin, S. Bayramov, and Ç. Gündüz Aras, *A new view on soft normed spaces*,
  International Mathematical Forum 9 (2014), 1149–1159, doi:10.12988/imf.2014.4470.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  doi:10.1007/978-1-4757-3828-5.
* K. Yosida, *Functional Analysis*, Springer, 1965, doi:10.1007/978-3-642-52814-9.
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace lp

namespace PaperLib.InnerProductSpace

/-! ### Soft sets, soft elements, and soft vector spaces -/

section SoftSet

variable {X A : Type*}

/-- A soft set on `X` parametrized by `A` is a map `A → Set X`. -/
abbrev SoftSet (X A : Type*) : Type _ := A → Set X

/-- A soft set `F : SoftSet X A` is null if every fiber `F a` is empty. -/
def IsNullSoftSet (F : SoftSet X A) : Prop := ∀ a : A, F a = ∅

lemma isNullSoftSet_def (F : SoftSet X A) : IsNullSoftSet F ↔ ∀ a : A, F a = ∅ := Iff.rfl

@[grind =]
lemma isNullSoftSet_iff (F : SoftSet X A) : IsNullSoftSet F ↔ ∀ a : A, F a = ∅ := Iff.rfl

/-- A soft set `F : SoftSet X A` is non-null if some fiber `F a` is nonempty. -/
def IsNonNullSoftSet (F : SoftSet X A) : Prop := ∃ a : A, (F a).Nonempty

lemma isNonNullSoftSet_def (F : SoftSet X A) :
    IsNonNullSoftSet F ↔ ∃ a : A, (F a).Nonempty := Iff.rfl

@[grind =]
lemma isNonNullSoftSet_iff (F : SoftSet X A) :
    IsNonNullSoftSet F ↔ ∃ a : A, (F a).Nonempty := Iff.rfl

/-- A soft set is non-null if and only if it is not null. -/
lemma not_isNullSoftSet_iff (F : SoftSet X A) : ¬ IsNullSoftSet F ↔ IsNonNullSoftSet F := by
  simp [IsNullSoftSet, IsNonNullSoftSet, Set.nonempty_iff_ne_empty]

variable (X A) in
/-- The absolute soft set on `X` parametrized by `A`, taking every parameter to `Set.univ`. -/
def absSoftSet : SoftSet X A := fun _ ↦ Set.univ

lemma absSoftSet_def : absSoftSet X A = fun _ ↦ Set.univ := by funext _; rw [absSoftSet]

@[simp, grind =] lemma absSoftSet_apply (a : A) : absSoftSet X A a = Set.univ := by
  rw [absSoftSet]

/-- When both `A` and `X` are nonempty, the absolute soft set is non-null. -/
lemma isNonNullSoftSet_absSoftSet [Nonempty A] [Nonempty X] :
    IsNonNullSoftSet (absSoftSet X A) := ⟨Classical.arbitrary A, Set.univ_nonempty⟩

/-- Membership of a soft element `x : A → X` in a soft set `F : SoftSet X A`. -/
def softMem (x : A → X) (F : SoftSet X A) : Prop := ∀ a : A, x a ∈ F a

lemma softMem_def (x : A → X) (F : SoftSet X A) : softMem x F ↔ ∀ a : A, x a ∈ F a := Iff.rfl

@[grind =]
lemma softMem_iff (x : A → X) (F : SoftSet X A) : softMem x F ↔ ∀ a : A, x a ∈ F a := Iff.rfl

lemma softMem_absSoftSet (x : A → X) : softMem x (absSoftSet X A) := fun _ ↦ Set.mem_univ _

/-- The collection `SE(F, A)` of all soft elements belonging to `F : SoftSet X A`. -/
def softElements (F : SoftSet X A) : Set (A → X) := { x : A → X | softMem x F }

lemma softElements_def (F : SoftSet X A) : softElements F = { x : A → X | softMem x F } := by
  rw [softElements]

@[simp, grind =]
lemma mem_softElements_iff (x : A → X) (F : SoftSet X A) :
    x ∈ softElements F ↔ softMem x F := Iff.rfl

@[simp, grind =]
lemma softElements_absSoftSet : softElements (absSoftSet X A) = Set.univ := by
  ext x; simp [softMem_iff]

/-- When every fiber `F b` is nonempty, evaluating all soft elements of `F` at `a` recovers
`F a`. -/
lemma eval_softElements_eq {F : SoftSet X A} (hF : ∀ b : A, (F b).Nonempty) (a : A) :
    { y : X | ∃ x ∈ softElements F, x a = y } = F a := by
  classical
  ext y
  refine ⟨fun ⟨_, hx, hxa⟩ ↦ hxa ▸ hx a, fun hy ↦ ?_⟩
  choose g hg using hF
  refine ⟨fun b ↦ if b = a then y else g b, fun b ↦ ?_, by simp⟩
  by_cases hb : b = a <;> simp [hb, hy, hg b]

end SoftSet

section SoftVectorSpace

/-- A soft set `F : SoftSet X A` is a soft `𝕜`-vector space if every fiber `F a` is a
`𝕜`-linear subspace of `X`. -/
def IsSoftVectorSpace (𝕜 : Type*) {X A : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    (F : SoftSet X A) : Prop :=
  ∀ a : A, ∃ V : Submodule 𝕜 X, F a = (V : Set X)

lemma isSoftVectorSpace_def (𝕜 : Type*) {X A : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (F : SoftSet X A) :
    IsSoftVectorSpace 𝕜 F ↔ ∀ a : A, ∃ V : Submodule 𝕜 X, F a = (V : Set X) := Iff.rfl

/-- Characterization of a soft vector space via fiberwise closure under zero, addition, and
scalar multiplication. -/
lemma isSoftVectorSpace_iff_closure (𝕜 : Type*) {X A : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (F : SoftSet X A) :
    IsSoftVectorSpace 𝕜 F ↔
      ∀ a : A, (0 : X) ∈ F a ∧ (∀ x ∈ F a, ∀ y ∈ F a, x + y ∈ F a) ∧
        (∀ (c : 𝕜) x, x ∈ F a → c • x ∈ F a) := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨V, hV⟩ := h a; rw [hV]
    exact ⟨V.zero_mem, fun _ hx _ hy ↦ V.add_mem hx hy, fun c _ hx ↦ V.smul_mem c hx⟩
  · obtain ⟨h0, hadd, hsmul⟩ := h a
    refine ⟨{
      carrier := F a
      zero_mem' := h0
      add_mem' := fun hx hy ↦ hadd _ hx _ hy
      smul_mem' := fun c _ hx ↦ hsmul c _ hx }, rfl⟩

/-- The absolute soft set on any `𝕜`-module is a soft `𝕜`-vector space. -/
@[simp]
lemma isSoftVectorSpace_absSoftSet (𝕜 X A : Type*) [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] :
    IsSoftVectorSpace 𝕜 (absSoftSet X A) := fun _ ↦ ⟨⊤, rfl⟩

section SoftVectorSpaceClosure
variable {𝕜 X A : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] {F : SoftSet X A}

/-- The null soft vector `0 : A → X` belongs to every soft vector space. -/
lemma IsSoftVectorSpace.zero_mem (hF : IsSoftVectorSpace 𝕜 F) : softMem (0 : A → X) F := fun a ↦
  let ⟨V, hV⟩ := hF a; by rw [hV]; exact V.zero_mem

/-- Soft vector spaces are closed under pointwise addition of soft elements. -/
lemma IsSoftVectorSpace.add_mem (hF : IsSoftVectorSpace 𝕜 F) {x y : A → X}
    (hx : softMem x F) (hy : softMem y F) : softMem (x + y) F := fun a ↦ by
  obtain ⟨V, hV⟩ := hF a
  have hxa := hx a; have hya := hy a; rw [hV] at hxa hya ⊢; exact V.add_mem hxa hya

/-- Soft vector spaces are closed under pointwise scaling by arbitrary soft scalars `α : A → 𝕜`. -/
lemma IsSoftVectorSpace.smul_mem (hF : IsSoftVectorSpace 𝕜 F) (α : A → 𝕜) {x : A → X}
    (hx : softMem x F) : softMem (α • x) F := fun a ↦ by
  obtain ⟨V, hV⟩ := hF a
  have hxa := hx a; rw [hV] at hxa ⊢; exact V.smul_mem (α a) hxa

end SoftVectorSpaceClosure

/-- Over a ring, soft vector spaces are closed under pointwise subtraction. -/
lemma IsSoftVectorSpace.sub_mem {𝕜 X A : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {F : SoftSet X A} (hF : IsSoftVectorSpace 𝕜 F) {x y : A → X}
    (hx : softMem x F) (hy : softMem y F) : softMem (x - y) F := fun a ↦ by
  obtain ⟨V, hV⟩ := hF a
  have hxa := hx a; have hya := hy a; rw [hV] at hxa hya ⊢; exact V.sub_mem hxa hya

end SoftVectorSpace

/-! ### Soft real and complex sets, soft scalars, and pointwise inequalities -/

section SoftScalars

/-- A soft real set parametrized by `A` is a map from `A` to nonempty bounded subsets of `ℝ`. -/
@[ext]
structure SoftRealSet (A : Type*) where
  /-- The underlying map assigning a subset of `ℝ` to each parameter. -/
  toFun : A → Set ℝ
  /-- Every fiber is nonempty. -/
  nonempty' : ∀ a : A, (toFun a).Nonempty
  /-- Every fiber is bounded in `ℝ`. -/
  bounded' : ∀ a : A, Bornology.IsBounded (toFun a)

namespace SoftRealSet
/-- Function coercion for `SoftRealSet A`. -/
instance {A : Type*} : FunLike (SoftRealSet A) A (Set ℝ) where
  coe := SoftRealSet.toFun
  coe_injective _ _ h := SoftRealSet.ext h

@[simp, grind =]
lemma coe_mk {A : Type*} (f : A → Set ℝ) (hne : ∀ a, (f a).Nonempty)
    (hb : ∀ a, Bornology.IsBounded (f a)) : ⇑(mk f hne hb) = f := rfl

/-- Every fiber of a soft real set is nonempty. -/
lemma nonempty {A : Type*} (F : SoftRealSet A) (a : A) : (F a).Nonempty := F.nonempty' a

/-- Every fiber of a soft real set is bounded. -/
lemma isBounded {A : Type*} (F : SoftRealSet A) (a : A) : Bornology.IsBounded (F a) := F.bounded' a
end SoftRealSet

/-- Embed a soft real number `α : A → ℝ` as a singleton-valued soft real set. -/
def toSoftRealSet {A : Type*} (α : A → ℝ) : SoftRealSet A where
  toFun a := {α a}
  nonempty' a := Set.singleton_nonempty (α a)
  bounded' _ := Bornology.isBounded_singleton

lemma toSoftRealSet_def {A : Type*} (α : A → ℝ) :
    (toSoftRealSet α : A → Set ℝ) = fun a ↦ {α a} := by
  rw [toSoftRealSet]; rfl

@[simp, grind =]
lemma toSoftRealSet_apply {A : Type*} (α : A → ℝ) (a : A) : toSoftRealSet α a = {α a} := by
  rw [toSoftRealSet]; rfl

/-- The singleton embedding of soft real numbers into soft real sets is injective. -/
lemma toSoftRealSet_injective {A : Type*} : Function.Injective (toSoftRealSet (A := A)) :=
  fun _ _ h ↦ funext fun a ↦ by simpa using congrArg (fun F : SoftRealSet A ↦ F a) h

/-- A soft complex set parametrized by `A` is a map from `A` to nonempty bounded subsets of `ℂ`. -/
@[ext]
structure SoftComplexSet (A : Type*) where
  /-- The underlying map assigning a subset of `ℂ` to each parameter. -/
  toFun : A → Set ℂ
  /-- Every fiber is nonempty. -/
  nonempty' : ∀ a : A, (toFun a).Nonempty
  /-- Every fiber is bounded in `ℂ`. -/
  bounded' : ∀ a : A, Bornology.IsBounded (toFun a)

namespace SoftComplexSet
/-- Function coercion for `SoftComplexSet A`. -/
instance {A : Type*} : FunLike (SoftComplexSet A) A (Set ℂ) where
  coe := SoftComplexSet.toFun
  coe_injective _ _ h := SoftComplexSet.ext h

@[simp, grind =]
lemma coe_mk {A : Type*} (f : A → Set ℂ) (hne : ∀ a, (f a).Nonempty)
    (hb : ∀ a, Bornology.IsBounded (f a)) : ⇑(mk f hne hb) = f := rfl

/-- Every fiber of a soft complex set is nonempty. -/
lemma nonempty {A : Type*} (F : SoftComplexSet A) (a : A) : (F a).Nonempty := F.nonempty' a

/-- Every fiber of a soft complex set is bounded. -/
lemma isBounded {A : Type*} (F : SoftComplexSet A) (a : A) : Bornology.IsBounded (F a) :=
  F.bounded' a
end SoftComplexSet

/-- Embed a soft complex number `α : A → ℂ` as a singleton-valued soft complex set. -/
def toSoftComplexSet {A : Type*} (α : A → ℂ) : SoftComplexSet A where
  toFun a := {α a}
  nonempty' a := Set.singleton_nonempty (α a)
  bounded' _ := Bornology.isBounded_singleton

lemma toSoftComplexSet_def {A : Type*} (α : A → ℂ) :
    (toSoftComplexSet α : A → Set ℂ) = fun a ↦ {α a} := by
  rw [toSoftComplexSet]; rfl

@[simp, grind =]
lemma toSoftComplexSet_apply {A : Type*} (α : A → ℂ) (a : A) :
    toSoftComplexSet α a = {α a} := by
  rw [toSoftComplexSet]; rfl

/-- The singleton embedding of soft complex numbers into soft complex sets is injective. -/
lemma toSoftComplexSet_injective {A : Type*} :
    Function.Injective (toSoftComplexSet (A := A)) :=
  fun _ _ h ↦ funext fun a ↦ by simpa using congrArg (fun F : SoftComplexSet A ↦ F a) h

/-- The constant soft element `a ↦ c` associated to a scalar or vector `c`. -/
@[expose] def softConst (A : Type*) {α : Type*} (c : α) : A → α := fun _ ↦ c

lemma softConst_def (A : Type*) {α : Type*} (c : α) : softConst A c = fun _ ↦ c := rfl

@[simp, grind =]
lemma softConst_apply (A : Type*) {α : Type*} (c : α) (a : A) : softConst A c a = c := rfl

/-- Soft non-strict inequality `α ≤̃ β`, holding pointwise at every parameter `a : A`. -/
def SoftLe {A : Type*} (α β : A → ℝ) : Prop := ∀ a : A, α a ≤ β a

lemma softLe_def {A : Type*} (α β : A → ℝ) : SoftLe α β ↔ ∀ a : A, α a ≤ β a := Iff.rfl

@[grind =]
lemma softLe_iff {A : Type*} (α β : A → ℝ) : SoftLe α β ↔ ∀ a : A, α a ≤ β a := Iff.rfl

/-- Soft non-strict reverse inequality `α ≥̃ β`, holding pointwise at every parameter `a : A`. -/
def SoftGe {A : Type*} (α β : A → ℝ) : Prop := ∀ a : A, β a ≤ α a

lemma softGe_def {A : Type*} (α β : A → ℝ) : SoftGe α β ↔ ∀ a : A, β a ≤ α a := Iff.rfl

@[grind =]
lemma softGe_iff {A : Type*} (α β : A → ℝ) : SoftGe α β ↔ ∀ a : A, β a ≤ α a := Iff.rfl

/-- Soft strict inequality `α <̃ β`, requiring `α a < β a` at every parameter `a : A`.
This is strictly stronger than the product order `α < β` when `A` has at least two elements. -/
def SoftLt {A : Type*} (α β : A → ℝ) : Prop := ∀ a : A, α a < β a

lemma softLt_def {A : Type*} (α β : A → ℝ) : SoftLt α β ↔ ∀ a : A, α a < β a := Iff.rfl

@[grind =]
lemma softLt_iff {A : Type*} (α β : A → ℝ) : SoftLt α β ↔ ∀ a : A, α a < β a := Iff.rfl

/-- Soft strict reverse inequality `α >̃ β`, requiring `β a < α a` at every parameter `a : A`. -/
def SoftGt {A : Type*} (α β : A → ℝ) : Prop := ∀ a : A, β a < α a

lemma softGt_def {A : Type*} (α β : A → ℝ) : SoftGt α β ↔ ∀ a : A, β a < α a := Iff.rfl

@[grind =]
lemma softGt_iff {A : Type*} (α β : A → ℝ) : SoftGt α β ↔ ∀ a : A, β a < α a := Iff.rfl

/-- Every strict soft inequality implies the corresponding non-strict soft inequality. -/
lemma SoftLt.softLe {A : Type*} {α β : A → ℝ} (h : SoftLt α β) : SoftLe α β := fun a ↦ (h a).le

/-- On a nonempty parameter set, strict soft inequality implies the product strict order. -/
lemma SoftLt.lt {A : Type*} [Nonempty A] {α β : A → ℝ} (h : SoftLt α β) : α < β :=
  Pi.lt_def.mpr ⟨fun a ↦ (h a).le, ⟨Classical.arbitrary A, h _⟩⟩

/-- Separation witness showing that the product strict order `α < β` on `Fin 2 → ℝ` does not
imply `SoftLt α β`. -/
theorem exists_lt_not_softLt : ∃ α β : Fin 2 → ℝ, α < β ∧ ¬ SoftLt α β := by
  refine ⟨![0, 0], ![1, 0], Pi.lt_def.mpr ⟨?_, ⟨0, by norm_num⟩⟩, fun h ↦ ?_⟩
  · intro i; fin_cases i <;> norm_num
  · have h1 := h 1; norm_num at h1

end SoftScalars

/-! ### Soft normed spaces and the Thakur–Samanta decomposition theorem -/

section SoftNormedSpace

/-- A soft normed space over `𝕜` (`[RCLike 𝕜]`) parametrized by `A` equips soft vectors `A → X`
with a soft norm `softNorm : (A → X) → (A → ℝ)` satisfying pointwise nonnegativity, global
definiteness, homogeneity under arbitrary soft scalars `α : A → 𝕜`, and the soft triangle
inequality. -/
class SoftNormedSpace (𝕜 : outParam Type*) (X A : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] where
  /-- The soft norm assigning a soft real number to each soft vector `x : A → X`. -/
  softNorm : (A → X) → (A → ℝ)
  /-- Nonnegativity of the soft norm at every parameter. -/
  softNorm_nonneg : ∀ (x : A → X) (a : A), 0 ≤ softNorm x a
  /-- Global definiteness: `softNorm x = 0` (at all parameters) if and only if `x = 0`. -/
  softNorm_eq_zero_iff : ∀ (x : A → X), (∀ a : A, softNorm x a = 0) ↔ x = 0
  /-- Homogeneity under multiplication by arbitrary soft scalars `α : A → 𝕜`. -/
  softNorm_smul : ∀ (α : A → 𝕜) (x : A → X) (a : A), softNorm (α • x) a = ‖α a‖ * softNorm x a
  /-- Soft triangle inequality at every parameter. -/
  softNorm_add_le : ∀ (x y : A → X) (a : A), softNorm (x + y) a ≤ softNorm x a + softNorm y a

export SoftNormedSpace (softNorm softNorm_nonneg softNorm_eq_zero_iff softNorm_smul
  softNorm_add_le)

attribute [grind .] softNorm_nonneg

section BasicSoftNorm

variable {𝕜 X A : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [SoftNormedSpace 𝕜 X A]

@[simp, grind =]
lemma softNorm_zero (a : A) : softNorm (0 : A → X) a = 0 :=
  (softNorm_eq_zero_iff (0 : A → X)).mpr rfl a

@[simp]
lemma softNorm_neg (x : A → X) (a : A) : softNorm (-x) a = softNorm x a := by
  have h : -x = (softConst A (-1 : 𝕜)) • x := by ext b; simp
  rw [h, softNorm_smul, softConst_apply, norm_neg, norm_one, one_mul]

/-- Homogeneity of `softNorm` for constant scalars `c : 𝕜`. -/
lemma softNorm_smul_const (c : 𝕜) (x : A → X) (a : A) :
    softNorm (c • x) a = ‖c‖ * softNorm x a := softNorm_smul (softConst A c) x a

/-- **Locality of the soft norm (Thakur–Samanta)**: `softNorm x a` depends only on `x a`, proved
by multiplying by the indicator soft scalar `Pi.single a 1`. -/
theorem softNorm_eq_of_apply_eq {x y : A → X} {a : A} (h : x a = y a) :
    softNorm x a = softNorm y a := by
  classical
  let α : A → 𝕜 := Pi.single a 1
  have hsingle : α • x = α • y := by ext b; by_cases hb : b = a <;> simp [α, hb, h]
  have hx := softNorm_smul α x a
  have hy := softNorm_smul α y a
  simp only [α, Pi.single_eq_same, norm_one, one_mul] at hx hy
  rw [← hx, hsingle, hy]

/-- Reverse triangle inequality for the soft norm at each parameter. -/
lemma abs_softNorm_sub_softNorm_le (x y : A → X) (a : A) :
    |softNorm x a - softNorm y a| ≤ softNorm (x - y) a := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h1 := softNorm_add_le y (x - y) a; rw [add_sub_cancel] at h1; linarith
  · have h2 := softNorm_add_le x (y - x) a
    rw [add_sub_cancel, ← neg_sub x y, softNorm_neg] at h2; linarith

end BasicSoftNorm

/-- The parameter fiber of `X` at `a : A`, carrying the induced norm (and inner product) at `a`
without creating typeclass diamonds on `X`. -/
@[ext]
structure SoftFiber {A : Type*} (X : Type*) (a : A) where
  /-- The underlying vector in `X`. -/
  val : X

namespace SoftFiber

section Algebra

variable {A : Type*} (X : Type*) (a : A)

/-- Canonical inclusion of a vector `v : X` into the parameter fiber `SoftFiber X a`. -/
@[expose] def of (v : X) : SoftFiber X a := ⟨v⟩

lemma of_def (v : X) : of X a v = ⟨v⟩ := rfl

@[simp, grind =] lemma val_of (v : X) : (of X a v).val = v := rfl

@[simp, grind =] lemma of_val (u : SoftFiber X a) : of X a u.val = u := rfl

variable {X a}

/-- Fiber zero element. -/
instance instZero [Zero X] : Zero (SoftFiber X a) := ⟨⟨0⟩⟩

/-- Fiber addition. -/
instance instAdd [Add X] : Add (SoftFiber X a) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Fiber negation. -/
instance instNeg [Neg X] : Neg (SoftFiber X a) := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Fiber subtraction. -/
instance instSub [Sub X] : Sub (SoftFiber X a) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Fiber scalar multiplication. -/
instance instSMul {R : Type*} [SMul R X] : SMul R (SoftFiber X a) := ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp] lemma val_zero [Zero X] : (0 : SoftFiber X a).val = 0 := rfl

@[simp] lemma val_add [Add X] (u v : SoftFiber X a) : (u + v).val = u.val + v.val := rfl

@[simp] lemma val_neg [Neg X] (u : SoftFiber X a) : (-u).val = -u.val := rfl

@[simp] lemma val_sub [Sub X] (u v : SoftFiber X a) : (u - v).val = u.val - v.val := rfl

@[simp] lemma val_smul {R : Type*} [SMul R X] (c : R) (u : SoftFiber X a) :
    (c • u).val = c • u.val := rfl

@[simp] lemma of_zero [Zero X] : of X a (0 : X) = 0 := rfl

@[simp] lemma of_add [Add X] (u v : X) : of X a (u + v) = of X a u + of X a v := rfl

@[simp] lemma of_neg [Neg X] (u : X) : of X a (-u) = -of X a u := rfl

@[simp] lemma of_sub [Sub X] (u v : X) : of X a (u - v) = of X a u - of X a v := rfl

@[simp] lemma of_smul {R : Type*} [SMul R X] (c : R) (u : X) :
    of X a (c • u) = c • of X a u := rfl

/-- Additive commutative monoid structure on `SoftFiber X a`. -/
instance instAddCommMonoid [AddCommMonoid X] : AddCommMonoid (SoftFiber X a) :=
  Function.Injective.addCommMonoid SoftFiber.val (fun _ _ h ↦ SoftFiber.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive commutative group structure on `SoftFiber X a`. -/
instance instAddCommGroup [AddCommGroup X] : AddCommGroup (SoftFiber X a) :=
  Function.Injective.addCommGroup SoftFiber.val (fun _ _ h ↦ SoftFiber.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `SoftFiber X a`. -/
instance instModule {R : Type*} [Semiring R] [AddCommMonoid X] [Module R X] :
    Module R (SoftFiber X a) :=
  Function.Injective.module R ⟨⟨SoftFiber.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ SoftFiber.ext h) (fun _ _ ↦ rfl)

@[simp]
lemma val_sum [AddCommMonoid X] {ι : Type*} (s : Finset ι) (f : ι → SoftFiber X a) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (⟨⟨SoftFiber.val, rfl⟩, fun _ _ ↦ rfl⟩ : SoftFiber X a →+ X) f s

variable (𝕜 : Type*) in
/-- Linear equivalence identifying the parameter fiber `SoftFiber X a` with `X`. -/
def equiv [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] : SoftFiber X a ≃ₗ[𝕜] X where
  toFun := SoftFiber.val
  invFun := SoftFiber.of X a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma equiv_apply (𝕜 : Type*) [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (u : SoftFiber X a) : equiv 𝕜 u = u.val := by
  rw [equiv]; rfl

@[simp] lemma equiv_symm_apply (𝕜 : Type*) [Semiring 𝕜] [AddCommGroup X] [Module 𝕜 X] (v : X) :
    (equiv 𝕜).symm v = of X a v := by
  rw [equiv]; rfl

end Algebra

section Normed

variable {𝕜 X A : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [SoftNormedSpace 𝕜 X A]
  {a : A}

/-- **Thakur–Samanta Decomposition Theorem (normed group part)**: for every parameter `a : A`,
evaluating the soft norm at `a` makes `SoftFiber X a` a `NormedAddCommGroup`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SoftFiber X a) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ softNorm (fun _ ↦ u.val) a
      map_zero' := softNorm_zero (X := X) a
      add_le' := fun u v ↦ softNorm_add_le _ _ a
      neg' := fun u ↦ softNorm_neg (fun _ ↦ u.val) a
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        classical
        have hpi : ∀ b : A, softNorm (Pi.single a u.val) b = 0 := by
          intro b
          by_cases hb : b = a
          · subst hb
            rw [softNorm_eq_of_apply_eq (x := Pi.single b u.val) (y := fun _ ↦ u.val) (by simp)]
            exact hu
          · rw [softNorm_eq_of_apply_eq (x := Pi.single a u.val) (y := 0) (by simp [hb])]
            exact softNorm_zero b
        have h0 := congrFun ((softNorm_eq_zero_iff _).mp hpi) a
        simp only [Pi.single_eq_same, Pi.zero_apply] at h0
        exact SoftFiber.ext h0 }

/-- Definitional unfolding of the fiber norm on `SoftFiber X a`. -/
lemma norm_def (u : SoftFiber X a) : ‖u‖ = softNorm (fun _ ↦ u.val) a := rfl

/-- **Thakur–Samanta Decomposition Theorem (normed space part)**: for every parameter `a : A`,
`SoftFiber X a` is a `NormedSpace 𝕜`. -/
instance instNormedSpace : NormedSpace 𝕜 (SoftFiber X a) where
  norm_smul_le c u := by
    change softNorm (fun _ ↦ c • u.val) a ≤ ‖c‖ * softNorm (fun _ ↦ u.val) a
    rw [show (fun _ : A ↦ c • u.val) = c • (fun _ : A ↦ u.val) from rfl, softNorm_smul_const]

/-- Evaluating the fiber norm at `SoftFiber.of X a (x a)` recovers `softNorm x a`. -/
@[simp, grind =_]
lemma norm_of (x : A → X) (a : A) : ‖SoftFiber.of X a (x a)‖ = softNorm x a :=
  softNorm_eq_of_apply_eq (x := fun _ ↦ x a) (y := x) rfl

/-- Evaluating the fiber distance between `SoftFiber.of X a (x a)` and `SoftFiber.of X a (y a)`
recovers `softNorm (x - y) a`. -/
@[simp, grind =_]
lemma dist_of (x y : A → X) (a : A) :
    dist (SoftFiber.of X a (x a)) (SoftFiber.of X a (y a)) = softNorm (x - y) a := by
  rw [dist_eq_norm, ← of_sub]; exact norm_of (x - y) a

end Normed

end SoftFiber

end SoftNormedSpace

/-! ### Soft metric convergence, soft series, and completeness -/

section SoftConvergence

variable {𝕜 X A : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [SoftNormedSpace 𝕜 X A]

/-- A sequence `u : ℕ → A → X` is soft Cauchy if for every strictly positive soft real number
`ε` (`SoftLt (softConst A 0) ε`), `softNorm (u m - u n)` is eventually strictly below `ε`
uniformly across all parameters `a : A`. -/
def IsSoftCauchy (u : ℕ → A → X) : Prop :=
  ∀ ε : A → ℝ, SoftLt (softConst A 0) ε →
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, SoftLt (softNorm (u m - u n)) ε

lemma isSoftCauchy_def (u : ℕ → A → X) :
    IsSoftCauchy u ↔ ∀ ε : A → ℝ, SoftLt (softConst A 0) ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, SoftLt (softNorm (u m - u n)) ε := Iff.rfl

/-- Soft convergence of a net `u : ι → A → X` along a filter `l : Filter ι` to `x : A → X`:
for every strictly positive soft real `ε`, `softNorm (u i - x) <̃ ε` eventually along `l`. -/
def SoftTendsto {ι : Type*} (u : ι → A → X) (l : Filter ι) (x : A → X) : Prop :=
  ∀ ε : A → ℝ, SoftLt (softConst A 0) ε → ∀ᶠ i in l, SoftLt (softNorm (u i - x)) ε

lemma softTendsto_def {ι : Type*} (u : ι → A → X) (l : Filter ι) (x : A → X) :
    SoftTendsto u l x ↔
      ∀ ε : A → ℝ, SoftLt (softConst A 0) ε → ∀ᶠ i in l, SoftLt (softNorm (u i - x)) ε :=
  Iff.rfl

/-- Unconditional soft convergence of a soft vector series `∑ i, f i = x`. -/
def SoftHasSum {ι : Type*} (f : ι → A → X) (x : A → X) : Prop :=
  SoftTendsto (fun s : Finset ι ↦ ∑ i ∈ s, f i) atTop x

lemma softHasSum_def {ι : Type*} (f : ι → A → X) (x : A → X) :
    SoftHasSum f x ↔ SoftTendsto (fun s : Finset ι ↦ ∑ i ∈ s, f i) atTop x := Iff.rfl

/-- Unconditional soft convergence of a soft real series `∑ i, f i = s`. -/
def SoftRealHasSum {ι : Type*} (f : ι → A → ℝ) (s : A → ℝ) : Prop :=
  ∀ ε : A → ℝ, SoftLt (softConst A 0) ε →
    ∀ᶠ t : Finset ι in atTop, SoftLt (fun a ↦ |(∑ i ∈ t, f i) a - s a|) ε

lemma softRealHasSum_def {ι : Type*} (f : ι → A → ℝ) (s : A → ℝ) :
    SoftRealHasSum f s ↔
      ∀ ε : A → ℝ, SoftLt (softConst A 0) ε →
        ∀ᶠ t : Finset ι in atTop, SoftLt (fun a ↦ |(∑ i ∈ t, f i) a - s a|) ε := Iff.rfl

variable (𝕜 X A) in
/-- A soft normed space is soft complete if every soft Cauchy sequence `u : ℕ → A → X`
soft-converges to some `x : A → X`. -/
class IsSoftComplete : Prop where
  /-- Every soft Cauchy sequence soft-converges. -/
  complete : ∀ u : ℕ → A → X, IsSoftCauchy u → ∃ x : A → X, SoftTendsto u atTop x

lemma isSoftComplete_def :
    IsSoftComplete 𝕜 X A ↔
      ∀ u : ℕ → A → X, IsSoftCauchy u → ∃ x : A → X, SoftTendsto u atTop x :=
  ⟨fun h ↦ h.complete, fun h ↦ ⟨h⟩⟩

/-- **Completeness descent (arbitrary parameter set `A`)**: if `(X, A)` is soft complete, then
every fiber `SoftFiber X a` is a `CompleteSpace`. -/
theorem completeSpace_softFiber_of_isSoftComplete [IsSoftComplete 𝕜 X A] (a : A) :
    CompleteSpace (SoftFiber X a) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
  rw [Metric.cauchySeq_iff] at hv
  let u : ℕ → A → X := fun n ↦ Pi.single a (v n).val
  have hu : IsSoftCauchy u := by
    intro ε hε
    obtain ⟨N, hN⟩ := hv (ε a) (hε a)
    refine ⟨N, fun m hm n hn b ↦ ?_⟩
    by_cases hb : b = a
    · subst hb
      have hdist : softNorm (u m - u n) b = dist (v m) (v n) := by
        rw [← SoftFiber.dist_of (u m) (u n) b]; simp [u]
      exact hdist ▸ hN m hm n hn
    · have hzero : (u m - u n) b = 0 := by simp [u, hb]
      rw [softNorm_eq_of_apply_eq (y := 0) hzero, softNorm_zero]
      exact hε b
  obtain ⟨x, hx⟩ := IsSoftComplete.complete u hu
  refine ⟨SoftFiber.of X a (x a), Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx (softConst A δ) (fun _ ↦ hδ))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : dist (v n) (SoftFiber.of X a (x a)) = softNorm (u n - x) a := by
    rw [← SoftFiber.dist_of (u n) x a]; simp [u]
  exact hdist ▸ hN n hn a

/-- **Completeness equivalence for finite parameter sets**: when `[Finite A]`, soft completeness
is equivalent to completeness of every fiber `SoftFiber X a`. -/
theorem isSoftComplete_iff_forall_completeSpace [Finite A] :
    IsSoftComplete 𝕜 X A ↔ ∀ a : A, CompleteSpace (SoftFiber X a) := by
  classical
  refine ⟨fun _ a ↦ completeSpace_softFiber_of_isSoftComplete a, fun hcomp ↦ ⟨fun u hu ↦ ?_⟩⟩
  have hfib : ∀ a : A, ∃ y : SoftFiber X a,
      Tendsto (fun n ↦ SoftFiber.of X a (u n a)) atTop (𝓝 y) := fun a ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := hu (softConst A δ) (fun _ ↦ hδ)
      exact ⟨N, fun m hm n hn ↦ (SoftFiber.dist_of (u m) (u n) a).symm ▸ hN m hm n hn a⟩
  choose y hy using hfib
  refine ⟨fun a ↦ (y a).val, fun ε hε ↦ ?_⟩
  rw [Filter.eventually_atTop]
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨0, fun _ _ a ↦ (IsEmpty.false a).elim⟩
  · have hN : ∀ a : A, ∃ N : ℕ, ∀ n ≥ N, softNorm (u n - fun b ↦ (y b).val) a < ε a := by
      intro a
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hy a) (ε a) (hε a)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : dist (SoftFiber.of X a (u n a)) (SoftFiber.of X a ((fun b ↦ (y b).val) a)) < ε a :=
        hN n hn
      rwa [SoftFiber.dist_of (u n) (fun b ↦ (y b).val) a] at h1
    choose N hN using hN
    let _ := Fintype.ofFinite A
    exact ⟨Finset.univ.sup N, fun n hn a ↦ hN a n ((Finset.le_sup (Finset.mem_univ a)).trans hn)⟩

/-- **Soft series characterization for finite parameter sets**: when `[Finite A]`, unconditional
soft convergence of `∑ i, f i = x` is equivalent to unconditional convergence in every fiber
`SoftFiber X a`. -/
theorem softHasSum_iff_forall_hasSum [Finite A] {ι : Type*} (f : ι → A → X) (x : A → X) :
    SoftHasSum f x ↔
      ∀ a : A, HasSum (fun i ↦ SoftFiber.of X a (f i a)) (SoftFiber.of X a (x a)) := by
  classical
  constructor
  · intro hx a
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hx (softConst A δ) (fun _ ↦ hδ))
    refine ⟨s₀, fun s hs ↦ ?_⟩
    have hsum : (∑ i ∈ s, SoftFiber.of X a (f i a)) = SoftFiber.of X a ((∑ i ∈ s, f i) a) :=
      SoftFiber.ext (by simp [Finset.sum_apply])
    rw [hsum, SoftFiber.dist_of]; exact hs₀ s hs a
  · intro hsum ε hε
    rw [Filter.eventually_atTop]
    let _ := Fintype.ofFinite A
    have hfa : ∀ a : A, ∃ s₀ : Finset ι,
        ∀ s : Finset ι, s₀ ⊆ s → softNorm ((∑ i ∈ s, f i) - x) a < ε a := by
      intro a
      obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp (hsum a) (ε a) (hε a)
      refine ⟨s₀, fun s hs ↦ ?_⟩
      have h1 : dist (∑ i ∈ s, SoftFiber.of X a (f i a)) (SoftFiber.of X a (x a)) < ε a :=
        hs₀ s hs
      have hsum_eq : (∑ i ∈ s, SoftFiber.of X a (f i a)) = SoftFiber.of X a ((∑ i ∈ s, f i) a) :=
        SoftFiber.ext (by simp [Finset.sum_apply])
      rwa [hsum_eq, SoftFiber.dist_of (∑ i ∈ s, f i) x a] at h1
    choose s₀ hs₀ using hfa
    exact ⟨Finset.univ.biUnion s₀, fun s hs a ↦
      hs₀ a s ((Finset.subset_biUnion_of_mem s₀ (Finset.mem_univ a)).trans hs)⟩

end SoftConvergence

section SoftRealSeries

/-- **Soft real series characterization for finite parameter sets**: when `[Finite A]`,
`SoftRealHasSum f s` is equivalent to `HasSum (fun i ↦ f i a) (s a)` for every `a : A`. -/
theorem softRealHasSum_iff_forall_hasSum {A ι : Type*} [Finite A]
    (f : ι → A → ℝ) (s : A → ℝ) :
    SoftRealHasSum f s ↔ ∀ a : A, HasSum (fun i ↦ f i a) (s a) := by
  classical
  constructor
  · intro hs a
    refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hs (softConst A δ) (fun _ ↦ hδ))
    exact ⟨t₀, fun t ht ↦ by simpa [Real.dist_eq, Finset.sum_apply] using ht₀ t ht a⟩
  · intro hs ε hε
    rw [Filter.eventually_atTop]
    let _ := Fintype.ofFinite A
    have hfa : ∀ a : A, ∃ t₀ : Finset ι,
        ∀ t : Finset ι, t₀ ⊆ t → |(∑ i ∈ t, f i) a - s a| < ε a := by
      intro a
      obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp (hs a) (ε a) (hε a)
      exact ⟨t₀, fun t ht ↦ by simpa [Real.dist_eq, Finset.sum_apply] using ht₀ t ht⟩
    choose t₀ ht₀ using hfa
    exact ⟨Finset.univ.biUnion t₀, fun t ht a ↦
      ht₀ a t ((Finset.subset_biUnion_of_mem t₀ (Finset.mem_univ a)).trans ht)⟩

end SoftRealSeries

/-! ### Soft inner product spaces and soft Hilbert spaces -/

section SoftInnerProduct

/-- Core axioms for a soft inner product space (linear in the first argument, conjugate-linear
in the second) whose soft norm is induced by `√(RCLike.re (softInner x x a))`. -/
structure SoftInnerProductCore (𝕜 X A : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The soft inner product assigning a soft scalar to each pair of soft vectors. -/
  softInner : (A → X) → (A → X) → (A → 𝕜)
  /-- Positive semidefiniteness of the real part at every parameter. -/
  re_softInner_nonneg : ∀ (x : A → X) (a : A), 0 ≤ RCLike.re (softInner x x a)
  /-- Global positive definiteness: `softInner x x = 0` implies `x = 0`. -/
  softInner_definite : ∀ (x : A → X), (∀ a : A, softInner x x a = 0) → x = 0
  /-- Conjugate symmetry at every parameter. -/
  conj_softInner_symm : ∀ (x y : A → X) (a : A), starRingEnd 𝕜 (softInner y x a) = softInner x y a
  /-- Additivity in the first argument. -/
  softInner_add_left : ∀ (x y z : A → X) (a : A),
    softInner (x + y) z a = softInner x z a + softInner y z a
  /-- Homogeneity in the first argument under arbitrary soft scalars `α : A → 𝕜`. -/
  softInner_smul_left : ∀ (α : A → 𝕜) (x y : A → X) (a : A),
    softInner (α • x) y a = α a * softInner x y a

/-- A soft inner product space over `𝕜` (`[RCLike 𝕜]`) parametrized by `A`, extending
`SoftNormedSpace 𝕜 X A` with a soft inner product `softInner` that is **linear in the first
argument** and conjugate-linear in the second, inducing the soft norm via
`softNorm x a ^ 2 = RCLike.re (softInner x x a)`. -/
class SoftInnerProductSpace (𝕜 : outParam Type*) (X A : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] extends SoftNormedSpace 𝕜 X A where
  /-- The soft inner product assigning a soft scalar `A → 𝕜` to a pair of soft vectors. -/
  softInner : (A → X) → (A → X) → (A → 𝕜)
  /-- Compatibility of the soft norm with the soft inner product. -/
  softNorm_sq_eq_re_softInner : ∀ (x : A → X) (a : A),
    softNorm x a ^ 2 = RCLike.re (softInner x x a)
  /-- Conjugate symmetry at every parameter. -/
  conj_softInner_symm : ∀ (x y : A → X) (a : A),
    starRingEnd 𝕜 (softInner y x a) = softInner x y a
  /-- Additivity in the first argument. -/
  softInner_add_left : ∀ (x y z : A → X) (a : A),
    softInner (x + y) z a = softInner x z a + softInner y z a
  /-- Homogeneity in the first argument under arbitrary soft scalars `α : A → 𝕜`. -/
  softInner_smul_left : ∀ (α : A → 𝕜) (x y : A → X) (a : A),
    softInner (α • x) y a = α a * softInner x y a

export SoftInnerProductSpace (softInner softNorm_sq_eq_re_softInner conj_softInner_symm
  softInner_add_left softInner_smul_left)

private lemma softInner_eq_of_smul_conj {𝕜 X A : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (ip : (A → X) → (A → X) → (A → 𝕜))
    (hconj : ∀ x y a, starRingEnd 𝕜 (ip y x a) = ip x y a)
    (hsmul : ∀ (α : A → 𝕜) x y a, ip (α • x) y a = α a * ip x y a)
    {x₁ x₂ y₁ y₂ : A → X} {a : A} (hx : x₁ a = x₂ a) (hy : y₁ a = y₂ a) :
    ip x₁ y₁ a = ip x₂ y₂ a := by
  classical
  let α : A → 𝕜 := Pi.single a 1
  have hsingle_x : α • x₁ = α • x₂ := by ext b; by_cases hb : b = a <;> simp [α, hb, hx]
  have hsingle_y : α • y₁ = α • y₂ := by ext b; by_cases hb : b = a <;> simp [α, hb, hy]
  have h1 : ip x₁ y₁ a = ip x₂ y₁ a := by
    have hl := hsmul α x₁ y₁ a; have hr := hsmul α x₂ y₁ a
    simp only [α, Pi.single_eq_same, one_mul] at hl hr
    rw [← hl, hsingle_x, hr]
  have h2 : ip x₂ y₁ a = ip x₂ y₂ a := by
    have h1' := congrArg (starRingEnd 𝕜) (hsmul α y₁ x₂ a)
    have h2' := congrArg (starRingEnd 𝕜) (hsmul α y₂ x₂ a)
    simp only [hconj, α, Pi.single_eq_same, one_mul] at h1' h2'
    rw [← h1', hsingle_y, h2']
  exact h1.trans h2

/-- Construct a `SoftInnerProductSpace 𝕜 X A` from a `SoftInnerProductCore 𝕜 X A` by setting
`softNorm x a := Real.sqrt (RCLike.re (c.softInner x x a))`. -/
@[instance_reducible]
def SoftInnerProductSpace.ofCore {𝕜 X A : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (c : SoftInnerProductCore 𝕜 X A) : SoftInnerProductSpace 𝕜 X A where
  softNorm x a := Real.sqrt (RCLike.re (c.softInner x x a))
  softNorm_nonneg _ _ := Real.sqrt_nonneg _
  softNorm_eq_zero_iff x := by
    constructor
    · intro h
      refine c.softInner_definite x fun a ↦ ?_
      have hre : RCLike.re (c.softInner x x a) = 0 :=
        (Real.sqrt_eq_zero (c.re_softInner_nonneg x a)).mp (h a)
      have him : RCLike.im (c.softInner x x a) = 0 := by
        rw [← @RCLike.ofReal_inj 𝕜, RCLike.im_eq_conj_sub]; simp [c.conj_softInner_symm]
      exact RCLike.ext (by simp [hre]) (by simp [him])
    · rintro rfl a
      have h0 : c.softInner (0 : A → X) (0 : A → X) a = 0 := by
        simpa using c.softInner_smul_left (0 : A → 𝕜) 0 0 a
      rw [h0, map_zero, Real.sqrt_zero]
  softNorm_smul α x a := by
    have hsmul : c.softInner (α • x) (α • x) a =
        ((‖α a‖ ^ 2 : ℝ) : 𝕜) * c.softInner x x a := by
      calc c.softInner (α • x) (α • x) a
          = α a * c.softInner x (α • x) a := c.softInner_smul_left _ _ _ _
        _ = α a * starRingEnd 𝕜 (c.softInner (α • x) x a) := by rw [c.conj_softInner_symm]
        _ = α a * starRingEnd 𝕜 (α a * c.softInner x x a) := by rw [c.softInner_smul_left]
        _ = (α a * starRingEnd 𝕜 (α a)) * c.softInner x x a := by
            rw [map_mul, c.conj_softInner_symm]; ring
        _ = ((‖α a‖ ^ 2 : ℝ) : 𝕜) * c.softInner x x a := by
            rw [RCLike.mul_conj, RCLike.ofReal_pow]
    rw [hsmul, RCLike.re_ofReal_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  softNorm_add_le x y a := by
    let p : PreInnerProductSpace.Core 𝕜 X :=
      { inner := fun u v ↦ c.softInner (fun _ ↦ v) (fun _ ↦ u) a
        conj_inner_symm := fun _ _ ↦ c.conj_softInner_symm _ _ a
        re_inner_nonneg := fun _ ↦ c.re_softInner_nonneg _ a
        add_left := fun u v w ↦ by
          have h := congrArg (starRingEnd 𝕜)
            (c.softInner_add_left (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ w) a)
          simpa [c.conj_softInner_symm,
            show (fun _ : A ↦ u) + (fun _ : A ↦ v) = fun _ ↦ u + v from rfl] using h
        smul_left := fun u v r ↦ by
          have h := congrArg (starRingEnd 𝕜)
            (c.softInner_smul_left (softConst A r) (fun _ ↦ u) (fun _ ↦ v) a)
          simpa [c.conj_softInner_symm,
            show softConst A r • (fun _ : A ↦ u) = fun _ ↦ r • u from rfl] using h }
    let instSemi : SeminormedAddCommGroup X :=
      @InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 X _ _ _ p
    have htri := @norm_add_le X instSemi.toSeminormedAddGroup (x a) (y a)
    change Real.sqrt (RCLike.re (c.softInner (fun _ ↦ x a + y a) (fun _ ↦ x a + y a) a)) ≤
      Real.sqrt (RCLike.re (c.softInner (fun _ ↦ x a) (fun _ ↦ x a) a)) +
        Real.sqrt (RCLike.re (c.softInner (fun _ ↦ y a) (fun _ ↦ y a) a)) at htri
    have hx_eq := softInner_eq_of_smul_conj c.softInner c.conj_softInner_symm c.softInner_smul_left
      (x₁ := x) (x₂ := fun _ ↦ x a) (y₁ := x) (y₂ := fun _ ↦ x a) rfl rfl
    have hy_eq := softInner_eq_of_smul_conj c.softInner c.conj_softInner_symm c.softInner_smul_left
      (x₁ := y) (x₂ := fun _ ↦ y a) (y₁ := y) (y₂ := fun _ ↦ y a) rfl rfl
    have hxy_eq := softInner_eq_of_smul_conj c.softInner c.conj_softInner_symm c.softInner_smul_left
      (x₁ := x + y) (x₂ := fun _ ↦ x a + y a) (y₁ := x + y) (y₂ := fun _ ↦ x a + y a) rfl rfl
    rwa [← hx_eq, ← hy_eq, ← hxy_eq] at htri
  softInner := c.softInner
  softNorm_sq_eq_re_softInner x a := Real.sq_sqrt (c.re_softInner_nonneg x a)
  conj_softInner_symm := c.conj_softInner_symm
  softInner_add_left := c.softInner_add_left
  softInner_smul_left := c.softInner_smul_left

end SoftInnerProduct

section SoftInnerFiber

variable {𝕜 X A : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [SoftInnerProductSpace 𝕜 X A]

namespace SoftFiber

/-- On every fiber `SoftFiber X a`, setting `⟪u, v⟫_𝕜 = softInner (fun _ ↦ v.val) (fun _ ↦ u.val) a`
produces an `InnerProductSpace 𝕜 (SoftFiber X a)` matching Mathlib's convention (conjugate-linear
in the first argument, linear in the second) with zero `NormedAddCommGroup` diamonds. -/
instance instInnerProductSpace {a : A} : InnerProductSpace 𝕜 (SoftFiber X a) where
  inner u v := softInner (fun _ ↦ v.val) (fun _ ↦ u.val) a
  norm_sq_eq_re_inner u := by
    rw [SoftFiber.norm_def]; exact softNorm_sq_eq_re_softInner (fun _ ↦ u.val) a
  conj_inner_symm u v := conj_softInner_symm _ _ a
  add_left u v w := by
    have h := congrArg (starRingEnd 𝕜)
      (softInner_add_left (fun _ ↦ u.val) (fun _ ↦ v.val) (fun _ ↦ w.val) a)
    simpa [conj_softInner_symm,
      show (fun _ : A ↦ u.val) + (fun _ : A ↦ v.val) = fun _ ↦ u.val + v.val from rfl] using h
  smul_left u v r := by
    have h := congrArg (starRingEnd 𝕜)
      (softInner_smul_left (softConst A r) (fun _ ↦ u.val) (fun _ ↦ v.val) a)
    simpa [conj_softInner_symm,
      show softConst A r • (fun _ : A ↦ u.val) = fun _ ↦ r • u.val from rfl] using h

/-- Definitional unfolding of the fiber inner product on `SoftFiber X a`. -/
lemma inner_def {a : A} (u v : SoftFiber X a) :
    ⟪u, v⟫_𝕜 = softInner (fun _ ↦ v.val) (fun _ ↦ u.val) a := rfl

end SoftFiber

/-- Locality of the soft inner product: `softInner x y a` depends only on `x a` and `y a`. -/
theorem softInner_eq_of_apply_eq {x₁ x₂ y₁ y₂ : A → X} {a : A}
    (hx : x₁ a = x₂ a) (hy : y₁ a = y₂ a) :
    softInner x₁ y₁ a = softInner x₂ y₂ a :=
  softInner_eq_of_smul_conj softInner conj_softInner_symm softInner_smul_left hx hy

/-- Fundamental fiber identity: `softInner x y a` equals the swapped Mathlib inner product
`⟪SoftFiber.of X a (y a), SoftFiber.of X a (x a)⟫_𝕜`. -/
@[simp]
lemma softInner_eq_fiberInner (x y : A → X) (a : A) :
    softInner x y a = ⟪SoftFiber.of X a (y a), SoftFiber.of X a (x a)⟫_𝕜 :=
  softInner_eq_of_apply_eq (x₁ := x) (x₂ := fun _ ↦ x a) (y₁ := y) (y₂ := fun _ ↦ y a) rfl rfl

/-- Additivity of `softInner` in the second argument. -/
lemma softInner_add_right (x y z : A → X) (a : A) :
    softInner x (y + z) a = softInner x y a + softInner x z a := by simp [inner_add_left]

/-- Conjugate-linearity of `softInner` in the second argument under arbitrary soft scalars. -/
lemma softInner_smul_right (α : A → 𝕜) (x y : A → X) (a : A) :
    softInner x (α • y) a = starRingEnd 𝕜 (α a) * softInner x y a := by
  rw [softInner_eq_fiberInner]; dsimp only [Pi.smul_apply']
  rw [SoftFiber.of_smul, inner_smul_left, softInner_eq_fiberInner]

/-- **Soft Cauchy–Schwarz inequality**: `‖softInner x y a‖ ≤ softNorm x a * softNorm y a` at every
parameter `a : A`. -/
theorem norm_softInner_le (x y : A → X) (a : A) :
    ‖softInner x y a‖ ≤ softNorm x a * softNorm y a := by
  rw [softInner_eq_fiberInner, ← SoftFiber.norm_of x a, ← SoftFiber.norm_of y a, mul_comm]
  exact norm_inner_le_norm (𝕜 := 𝕜) (SoftFiber.of X a (y a)) (SoftFiber.of X a (x a))

end SoftInnerFiber

/-! ### Canonical models of soft Hilbert spaces -/

private lemma completeSpace_of_linearEquiv_norm_bounds {𝕜 H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (e : H ≃ₗ[𝕜] E) (c₁ c₂ : ℝ) (hc₁ : ∀ v : H, ‖v‖ ≤ c₁ * ‖e v‖)
    (hc₂ : ∀ v : H, ‖e v‖ ≤ c₂ * ‖v‖) : CompleteSpace E :=
  let heq : H ≃ᵤ E :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := uniformContinuous_addMonoidHom_of_continuous
        (f := e.toAddMonoidHom) (LinearMap.mkContinuous e.toLinearMap c₂ hc₂).continuous
      uniformContinuous_invFun := uniformContinuous_addMonoidHom_of_continuous
        (f := e.symm.toAddMonoidHom)
        (LinearMap.mkContinuous e.symm.toLinearMap c₁ fun u ↦ by
          simpa using hc₁ (e.symm u)).continuous }
  heq.completeSpace_iff.mp inferInstance

section SelfModel

variable {𝕜 A : Type*} [RCLike 𝕜]

/-- Canonical soft inner product space structure on the ground field `𝕜` parametrized by `A`,
with `softNorm x a = ‖x a‖` and `softInner x y a = x a * starRingEnd 𝕜 (y a)`. -/
instance instSoftInnerProductSpaceSelf : SoftInnerProductSpace 𝕜 𝕜 A where
  softNorm x a := ‖x a‖
  softNorm_nonneg _ _ := norm_nonneg _
  softNorm_eq_zero_iff x := ⟨fun h ↦ funext fun a ↦ norm_eq_zero.mp (h a), fun h a ↦ by simp [h]⟩
  softNorm_smul α x a := norm_smul (α a) (x a)
  softNorm_add_le x y a := norm_add_le _ _
  softInner x y a := x a * starRingEnd 𝕜 (y a)
  softNorm_sq_eq_re_softInner x a := by
    have hre := congrArg RCLike.re (RCLike.mul_conj (x a))
    simpa [RCLike.ofReal_re, RCLike.star_def, sq] using hre.symm
  conj_softInner_symm x y a := by simp [mul_comm]
  softInner_add_left x y z a := by simp [add_mul]
  softInner_smul_left α x y a := by simp [mul_assoc]

@[simp, grind =]
lemma softNorm_self_apply (x : A → 𝕜) (a : A) : softNorm x a = ‖x a‖ := rfl

@[grind =]
lemma softInner_self_apply (x y : A → 𝕜) (a : A) :
    softInner x y a = x a * starRingEnd 𝕜 (y a) := rfl

/-- When `[Finite A]`, the ground field `𝕜` is a soft Hilbert space (`IsSoftComplete 𝕜 𝕜 A`). -/
instance instIsSoftCompleteSelf [Finite A] : IsSoftComplete 𝕜 𝕜 A :=
  (isSoftComplete_iff_forall_completeSpace (𝕜 := 𝕜) (X := 𝕜) (A := A)).mpr fun _ ↦
    completeSpace_of_linearEquiv_norm_bounds (SoftFiber.equiv 𝕜).symm 1 1
      (fun _ ↦ by simp [SoftFiber.norm_def]) (fun _ ↦ by simp [SoftFiber.norm_def])

end SelfModel

/-- Wrapper equipping any inner product space `H` with the constant soft inner product and norm
across parameters `A`, avoiding instance diamonds with `H` itself. -/
@[ext]
structure ConstSoftHilbert (H A : Type*) where
  /-- The underlying vector in `H`. -/
  val : H

namespace ConstSoftHilbert

section Alg

variable (H A : Type*)

/-- Embed `v : H` into `ConstSoftHilbert H A`. -/
@[expose] def of (v : H) : ConstSoftHilbert H A := ⟨v⟩

@[simp, grind =] lemma val_of (v : H) : (of H A v).val = v := rfl

@[simp, grind =] lemma of_val (u : ConstSoftHilbert H A) : of H A u.val = u := rfl

variable {H A}

/-- Zero element of `ConstSoftHilbert H A`. -/
instance instZero [Zero H] : Zero (ConstSoftHilbert H A) := ⟨⟨0⟩⟩

/-- Addition on `ConstSoftHilbert H A`. -/
instance instAdd [Add H] : Add (ConstSoftHilbert H A) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Negation on `ConstSoftHilbert H A`. -/
instance instNeg [Neg H] : Neg (ConstSoftHilbert H A) := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Subtraction on `ConstSoftHilbert H A`. -/
instance instSub [Sub H] : Sub (ConstSoftHilbert H A) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Scalar multiplication on `ConstSoftHilbert H A`. -/
instance instSMul {R : Type*} [SMul R H] : SMul R (ConstSoftHilbert H A) :=
  ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp] lemma val_zero [Zero H] : (0 : ConstSoftHilbert H A).val = 0 := rfl

@[simp] lemma val_add [Add H] (u v : ConstSoftHilbert H A) :
    (u + v).val = u.val + v.val := rfl

@[simp] lemma val_neg [Neg H] (u : ConstSoftHilbert H A) : (-u).val = -u.val := rfl

@[simp] lemma val_sub [Sub H] (u v : ConstSoftHilbert H A) :
    (u - v).val = u.val - v.val := rfl

@[simp] lemma val_smul {R : Type*} [SMul R H] (c : R) (u : ConstSoftHilbert H A) :
    (c • u).val = c • u.val := rfl

/-- Additive commutative group structure on `ConstSoftHilbert H A`. -/
instance instAddCommGroup [AddCommGroup H] : AddCommGroup (ConstSoftHilbert H A) :=
  Function.Injective.addCommGroup ConstSoftHilbert.val (fun _ _ h ↦ ConstSoftHilbert.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `ConstSoftHilbert H A`. -/
instance instModule {R : Type*} [Semiring R] [AddCommGroup H] [Module R H] :
    Module R (ConstSoftHilbert H A) :=
  Function.Injective.module R ⟨⟨ConstSoftHilbert.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ ConstSoftHilbert.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `ConstSoftHilbert H A` with `H`. -/
def equiv (𝕜 : Type*) [Semiring 𝕜] [AddCommGroup H] [Module 𝕜 H] :
    ConstSoftHilbert H A ≃ₗ[𝕜] H where
  toFun := ConstSoftHilbert.val
  invFun := ConstSoftHilbert.of H A
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma equiv_apply (𝕜 : Type*) [Semiring 𝕜] [AddCommGroup H] [Module 𝕜 H]
    (u : ConstSoftHilbert H A) : equiv 𝕜 u = u.val := by
  rw [equiv]; rfl

@[simp] lemma equiv_symm_apply (𝕜 : Type*) [Semiring 𝕜] [AddCommGroup H] [Module 𝕜 H] (v : H) :
    (equiv 𝕜).symm v = of H A v := by
  rw [equiv]; rfl

end Alg

section Inner

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Constant soft inner product space structure on `ConstSoftHilbert H A` induced by an ordinary
inner product space `H`, with `softInner x y a = ⟪(y a).val, (x a).val⟫_𝕜`. -/
instance instSoftInnerProductSpace : SoftInnerProductSpace 𝕜 (ConstSoftHilbert H A) A where
  softNorm x a := ‖(x a).val‖
  softNorm_nonneg _ _ := norm_nonneg _
  softNorm_eq_zero_iff x := ⟨fun h ↦ funext fun a ↦ ConstSoftHilbert.ext (norm_eq_zero.mp (h a)),
    fun h a ↦ by simp [h]⟩
  softNorm_smul α x a := norm_smul (α a) (x a).val
  softNorm_add_le x y a := norm_add_le _ _
  softInner x y a := ⟪(y a).val, (x a).val⟫_𝕜
  softNorm_sq_eq_re_softInner x a := norm_sq_eq_re_inner _
  conj_softInner_symm x y a := inner_conj_symm _ _
  softInner_add_left x y z a := inner_add_right _ _ _
  softInner_smul_left α x y a := inner_smul_right _ _ _

@[simp, grind =]
lemma softNorm_apply (x : A → ConstSoftHilbert H A) (a : A) : softNorm x a = ‖(x a).val‖ := rfl

@[grind =]
lemma softInner_apply (x y : A → ConstSoftHilbert H A) (a : A) :
    softInner x y a = ⟪(y a).val, (x a).val⟫_𝕜 := rfl

/-- Completeness of each fiber `SoftFiber (ConstSoftHilbert H A) a` from `[CompleteSpace H]`. -/
instance instCompleteSpaceSoftFiber [CompleteSpace H] (a : A) :
    CompleteSpace (SoftFiber (ConstSoftHilbert H A) a) :=
  completeSpace_of_linearEquiv_norm_bounds
    ((ConstSoftHilbert.equiv 𝕜).symm.trans (SoftFiber.equiv 𝕜).symm) 1 1
    (fun _ ↦ by simp [SoftFiber.norm_def]) (fun _ ↦ by simp [SoftFiber.norm_def])

/-- When `[Finite A]` and `[CompleteSpace H]`, `ConstSoftHilbert H A` is a soft Hilbert space. -/
instance instIsSoftComplete [Finite A] [CompleteSpace H] :
    IsSoftComplete 𝕜 (ConstSoftHilbert H A) A :=
  (isSoftComplete_iff_forall_completeSpace (𝕜 := 𝕜) (X := ConstSoftHilbert H A) (A := A)).mpr
    fun _ ↦ inferInstance

/-- Explicit series formula for the soft inner product on the Hilbert sum `lp V 2`:
`softInner x y a = ∑' j, ⟪(y a).val j, (x a).val j⟫_𝕜`. -/
lemma softInner_lp_apply {J : Type*} {V : J → Type*} [∀ j, NormedAddCommGroup (V j)]
    [∀ j, InnerProductSpace 𝕜 (V j)] (x y : A → ConstSoftHilbert (lp V 2) A) (a : A) :
    softInner x y a = ∑' j : J, ⟪(y a).val j, (x a).val j⟫_𝕜 := by
  rw [softInner_apply, lp.inner_eq_tsum]

/-- For any family of Hilbert spaces `V` and finite parameter set `A`,
`ConstSoftHilbert (lp V 2) A` is a soft Hilbert space. -/
lemma isSoftComplete_lp [Finite A] {J : Type*} {V : J → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]
    [∀ j, CompleteSpace (V j)] :
    IsSoftComplete 𝕜 (ConstSoftHilbert (lp V 2) A) A := inferInstance

end Inner

end ConstSoftHilbert

section GeneralWeighted

variable (𝕜 : Type*) {A ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Construct a `SoftInnerProductCore` on `EuclideanSpace 𝕜 ι` with strictly positive
parameter-dependent coordinate weights `w : A → ι → ℝ`. -/
def weightedEuclideanSoftInnerCore (w : A → ι → ℝ) (hw : ∀ a i, 0 < w a i) :
    SoftInnerProductCore 𝕜 (EuclideanSpace 𝕜 ι) A where
  softInner x y a := ∑ i : ι, ((w a i : ℝ) : 𝕜) * ⟪(y a).ofLp i, (x a).ofLp i⟫_𝕜
  re_softInner_nonneg x a := by
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]
    exact mul_nonneg (hw a i).le (sq_nonneg _)
  softInner_definite x hx := by
    ext a i
    have hre := congrArg RCLike.re (hx a)
    rw [map_sum, map_zero] at hre
    have hterm : RCLike.re (((w a i : ℝ) : 𝕜) * ⟪(x a).ofLp i, (x a).ofLp i⟫_𝕜) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
        rw [RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]
        exact mul_nonneg (hw a j).le (sq_nonneg _)).mp hre i (Finset.mem_univ i)
    rw [RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner] at hterm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (hw a i).ne'))
  conj_softInner_symm x y a := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, RCLike.conj_ofReal, inner_conj_symm]
  softInner_add_left x y z a := by
    simp only [Pi.add_apply, PiLp.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  softInner_smul_left α x y a := by
    simp only [Pi.smul_apply', PiLp.smul_apply, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

end GeneralWeighted

/-- Parameter-varying coordinate weights on `Fin 2 × Fin 2`: `w 0 = ![1, 2]` and `w 1 = ![3, 1]`. -/
def weightedSoftWeight (a : Fin 2) : Fin 2 → ℝ := if a = 0 then ![1, 2] else ![3, 1]

@[simp, grind =] lemma weightedSoftWeight_zero : weightedSoftWeight 0 = ![1, 2] := by
  simp [weightedSoftWeight]

@[simp, grind =] lemma weightedSoftWeight_one : weightedSoftWeight 1 = ![3, 1] := by
  simp [weightedSoftWeight]

/-- Every coordinate weight `weightedSoftWeight a i` is strictly positive. -/
lemma weightedSoftWeight_pos (a i : Fin 2) : 0 < weightedSoftWeight a i := by
  fin_cases a <;> fin_cases i <;> norm_num [weightedSoftWeight]

/-- Uniform lower bound `1 ≤ weightedSoftWeight a i`. -/
lemma one_le_weightedSoftWeight (a i : Fin 2) : 1 ≤ weightedSoftWeight a i := by
  fin_cases a <;> fin_cases i <;> norm_num [weightedSoftWeight]

/-- Uniform upper bound `weightedSoftWeight a i ≤ 3`. -/
lemma weightedSoftWeight_le_three (a i : Fin 2) : weightedSoftWeight a i ≤ 3 := by
  fin_cases a <;> fin_cases i <;> norm_num [weightedSoftWeight]

/-- Concrete parameter-varying soft Hilbert space on `EuclideanSpace ℂ (Fin 2)` over `A = Fin 2`
with distinct coordinate weights `![1, 2]` at `0` and `![3, 1]` at `1`. -/
@[ext]
structure WeightedSoftHilbert where
  /-- The underlying vector in `EuclideanSpace ℂ (Fin 2)`. -/
  val : EuclideanSpace ℂ (Fin 2)

namespace WeightedSoftHilbert

/-- Embed `v : EuclideanSpace ℂ (Fin 2)` into `WeightedSoftHilbert`. -/
@[expose] def of (v : EuclideanSpace ℂ (Fin 2)) : WeightedSoftHilbert := ⟨v⟩

@[simp, grind =] lemma val_of (v : EuclideanSpace ℂ (Fin 2)) : (of v).val = v := rfl

@[simp, grind =] lemma of_val (u : WeightedSoftHilbert) : of u.val = u := rfl

/-- Zero element of `WeightedSoftHilbert`. -/
instance instZero : Zero WeightedSoftHilbert := ⟨⟨0⟩⟩

/-- Addition on `WeightedSoftHilbert`. -/
instance instAdd : Add WeightedSoftHilbert := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Negation on `WeightedSoftHilbert`. -/
instance instNeg : Neg WeightedSoftHilbert := ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Subtraction on `WeightedSoftHilbert`. -/
instance instSub : Sub WeightedSoftHilbert := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- Scalar multiplication on `WeightedSoftHilbert`. -/
instance instSMul {R : Type*} [SMul R (EuclideanSpace ℂ (Fin 2))] : SMul R WeightedSoftHilbert :=
  ⟨fun c u ↦ ⟨c • u.val⟩⟩

@[simp] lemma val_zero : (0 : WeightedSoftHilbert).val = 0 := rfl

@[simp] lemma val_add (u v : WeightedSoftHilbert) : (u + v).val = u.val + v.val := rfl

@[simp] lemma val_neg (u : WeightedSoftHilbert) : (-u).val = -u.val := rfl

@[simp] lemma val_sub (u v : WeightedSoftHilbert) : (u - v).val = u.val - v.val := rfl

@[simp] lemma val_smul {R : Type*} [SMul R (EuclideanSpace ℂ (Fin 2))] (c : R)
    (u : WeightedSoftHilbert) : (c • u).val = c • u.val := rfl

/-- Additive commutative group structure on `WeightedSoftHilbert`. -/
instance instAddCommGroup : AddCommGroup WeightedSoftHilbert :=
  Function.Injective.addCommGroup WeightedSoftHilbert.val (fun _ _ h ↦ WeightedSoftHilbert.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `WeightedSoftHilbert`. -/
instance instModule {R : Type*} [Semiring R] [Module R (EuclideanSpace ℂ (Fin 2))] :
    Module R WeightedSoftHilbert :=
  Function.Injective.module R ⟨⟨WeightedSoftHilbert.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ WeightedSoftHilbert.ext h) (fun _ _ ↦ rfl)

/-- `ℂ`-linear equivalence identifying `WeightedSoftHilbert` with `EuclideanSpace ℂ (Fin 2)`. -/
def equiv : WeightedSoftHilbert ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun := WeightedSoftHilbert.val
  invFun := WeightedSoftHilbert.of
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma equiv_apply (u : WeightedSoftHilbert) : equiv u = u.val := by
  rw [equiv]; rfl

@[simp] lemma equiv_symm_apply (v : EuclideanSpace ℂ (Fin 2)) : equiv.symm v = of v := by
  rw [equiv]; rfl

/-- Core soft inner product on `WeightedSoftHilbert` induced by `weightedSoftWeight`. -/
@[instance_reducible]
def softInnerCore : SoftInnerProductCore ℂ WeightedSoftHilbert (Fin 2) :=
  let base := weightedEuclideanSoftInnerCore ℂ weightedSoftWeight weightedSoftWeight_pos
  { softInner := fun x y a ↦ base.softInner (fun b ↦ (x b).val) (fun b ↦ (y b).val) a
    re_softInner_nonneg := fun x a ↦ base.re_softInner_nonneg (fun b ↦ (x b).val) a
    softInner_definite := fun x hx ↦ funext fun b ↦
      WeightedSoftHilbert.ext (congrFun (base.softInner_definite (fun c ↦ (x c).val) hx) b)
    conj_softInner_symm := fun x y a ↦
      base.conj_softInner_symm (fun b ↦ (x b).val) (fun b ↦ (y b).val) a
    softInner_add_left := fun x y z a ↦
      base.softInner_add_left (fun b ↦ (x b).val) (fun b ↦ (y b).val) (fun b ↦ (z b).val) a
    softInner_smul_left := fun α x y a ↦
      base.softInner_smul_left α (fun b ↦ (x b).val) (fun b ↦ (y b).val) a }

/-- Parameter-varying complex soft inner product space structure on `WeightedSoftHilbert`. -/
instance instSoftInnerProductSpace : SoftInnerProductSpace ℂ WeightedSoftHilbert (Fin 2) :=
  SoftInnerProductSpace.ofCore softInnerCore

@[simp]
lemma softNorm_sq_apply (x : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    softNorm x a ^ 2 = ∑ i : Fin 2, weightedSoftWeight a i * ‖(x a).val.ofLp i‖ ^ 2 := by
  rw [softNorm_sq_eq_re_softInner]
  change RCLike.re (∑ i : Fin 2,
    RCLike.ofReal (weightedSoftWeight a i) * ⟪(x a).val.ofLp i, (x a).val.ofLp i⟫_ℂ) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.re_ofReal_mul, ← norm_sq_eq_re_inner]

@[grind =]
lemma softInner_apply (x y : Fin 2 → WeightedSoftHilbert) (a : Fin 2) :
    softInner x y a =
      ∑ i : Fin 2, ((weightedSoftWeight a i : ℝ) : ℂ) *
        ⟪(y a).val.ofLp i, (x a).val.ofLp i⟫_ℂ := by
  simp only [softInner, softInnerCore, weightedEuclideanSoftInnerCore]; rfl

/-- Completeness of each fiber `SoftFiber WeightedSoftHilbert a`, obtained from uniform equivalence
with `EuclideanSpace ℂ (Fin 2)` using `1 ≤ weightedSoftWeight a i ≤ 3`. -/
instance instCompleteSpaceSoftFiber (a : Fin 2) :
    CompleteSpace (SoftFiber WeightedSoftHilbert a) :=
  completeSpace_of_linearEquiv_norm_bounds
    (WeightedSoftHilbert.equiv.symm.trans (SoftFiber.equiv ℂ).symm) 1 (Real.sqrt 3)
    (fun v ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [one_mul, EuclideanSpace.norm_sq_eq, SoftFiber.norm_def]
      change _ ≤ softNorm (fun _ ↦ of v) a ^ 2
      rw [softNorm_sq_apply]
      exact Finset.sum_le_sum fun i _ ↦ by
        calc ‖v.ofLp i‖ ^ 2 = 1 * ‖v.ofLp i‖ ^ 2 := (one_mul _).symm
          _ ≤ weightedSoftWeight a i * ‖v.ofLp i‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (one_le_weightedSoftWeight a i) (sq_nonneg _))
    (fun v ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Finset.mul_sum,
        SoftFiber.norm_def]
      change softNorm (fun _ ↦ of v) a ^ 2 ≤ _
      rw [softNorm_sq_apply]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (weightedSoftWeight_le_three a i) (sq_nonneg _))

/-- `WeightedSoftHilbert` is a soft Hilbert space (`IsSoftComplete`). -/
instance instIsSoftComplete : IsSoftComplete ℂ WeightedSoftHilbert (Fin 2) :=
  (isSoftComplete_iff_forall_completeSpace (𝕜 := ℂ) (X := WeightedSoftHilbert)
    (A := Fin 2)).mpr fun _ ↦ inferInstance

/-- The first standard basis vector `of !₂[1, 0]` has distinct fiber norms `1` at `0` and
`√3` at `1`. -/
theorem norm_fiber_zero_ne_one :
    ‖SoftFiber.of WeightedSoftHilbert (0 : Fin 2) (of !₂[1, 0])‖ = 1 ∧
    ‖SoftFiber.of WeightedSoftHilbert (1 : Fin 2) (of !₂[1, 0])‖ = Real.sqrt 3 ∧
    ‖SoftFiber.of WeightedSoftHilbert (0 : Fin 2) (of !₂[1, 0])‖ ≠
      ‖SoftFiber.of WeightedSoftHilbert (1 : Fin 2) (of !₂[1, 0])‖ := by
  have h0sq : ‖SoftFiber.of WeightedSoftHilbert (0 : Fin 2) (of !₂[1, 0])‖ ^ 2 = 1 := by
    rw [SoftFiber.norm_of (fun _ ↦ of !₂[1, 0]) 0, softNorm_sq_apply]; simp [Fin.sum_univ_two]
  have h1sq : ‖SoftFiber.of WeightedSoftHilbert (1 : Fin 2) (of !₂[1, 0])‖ ^ 2 = 3 := by
    rw [SoftFiber.norm_of (fun _ ↦ of !₂[1, 0]) 1, softNorm_sq_apply]; simp [Fin.sum_univ_two]
  have h0 : ‖SoftFiber.of WeightedSoftHilbert (0 : Fin 2) (of !₂[1, 0])‖ = 1 := by
    have := congrArg Real.sqrt h0sq; rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at this
  have h1 : ‖SoftFiber.of WeightedSoftHilbert (1 : Fin 2) (of !₂[1, 0])‖ = Real.sqrt 3 := by
    have := congrArg Real.sqrt h1sq; rwa [Real.sqrt_sq (norm_nonneg _)] at this
  refine ⟨h0, h1, fun heq ↦ ?_⟩
  have hsq := congrArg (· ^ 2) heq; rw [h0sq, h1sq] at hsq; norm_num at hsq

end WeightedSoftHilbert

end PaperLib.InnerProductSpace
