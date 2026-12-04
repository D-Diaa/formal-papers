module

public import Mathlib.Algebra.GradedMulAction
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Order Topology on Posets, Graded Linear Categories, and Shift Additive Hulls

This module develops two foundational components used in stratified and cellular category theory:

1. **Order topology on a poset**:
   For a partially ordered set `(Λ, ≤)`, order-closed (`IsOrderClosed`, lower sets), order-open
   (`IsOrderOpen`, upper sets), order-locally closed (`IsOrderLocallyClosed`), and order-closure
   (`orderClosure`) predicates, together with lattice properties and the canonical
   closed-difference decomposition `I = orderClosure I \ (orderClosure I \ I)`.
2. **Graded linear categories, shift categories, and additive hulls**:
   `GradedLinearCategory` packages a `ℤ`-grading on Hom spaces of an `R`-linear category
   compatible with composition and a `ℤ`-graded commutative ring `𝒜`. The shift category
   `ShiftObj 𝒜 C` (objects `X(n)` with degree `m - n` homogeneous morphisms) carries `Category`,
   `Preadditive`, and `HasShift ... ℤ`. Any additive `ℤ`-shift on a preadditive category `D` lifts
   to `Mat_ D` (`matHasShift`); in particular, the additive hull
   `GradedAdditiveHull 𝒜 C := Mat_ (ShiftObj 𝒜 C)` carries finite biproducts and an internal
   `ℤ`-shift.

All results are proved under standard Lean axioms with zero `sorry`.

## Main declarations

* `CategoryTheory.IsOrderClosed`, `CategoryTheory.IsOrderOpen`,
  `CategoryTheory.IsOrderLocallyClosed`, `CategoryTheory.orderClosure`,
  `CategoryTheory.isOrderLocallyClosed_iff_sdiff_closed`.
* `CategoryTheory.GradedLinearCategory`, `CategoryTheory.ShiftObj`,
  `CategoryTheory.ShiftObj.Hom`, `CategoryTheory.ShiftObj.shiftEndo`,
  `CategoryTheory.ShiftObj.instHasShift`.
* `CategoryTheory.matHasShift`, `CategoryTheory.GradedAdditiveHull`,
  `CategoryTheory.GradedAdditiveHull.embedding`, `CategoryTheory.GradedAdditiveHull.ofObj`,
  `CategoryTheory.GradedAdditiveHull.instHasShift`.
-/

public section

universe uR uC vC u₁ v₁

namespace CategoryTheory

/-! ### 1. Order topology on a partially ordered set -/

section OrderTopology

variable {Λ : Type*} [PartialOrder Λ]

/-- A subset of a poset is order-closed if it is a lower set. -/
def IsOrderClosed (I : Set Λ) : Prop :=
  IsLowerSet I

/-- A subset of a poset is order-open if it is an upper set. -/
def IsOrderOpen (I : Set Λ) : Prop :=
  IsUpperSet I

/-- A subset of a poset is order-locally closed if it is the intersection of an order-closed set
and an order-open set. -/
def IsOrderLocallyClosed (I : Set Λ) : Prop :=
  ∃ J K : Set Λ, IsOrderClosed J ∧ IsOrderOpen K ∧ I = J ∩ K

/-- The order-closure of a subset `K` of a poset is the smallest lower set containing `K`. -/
def orderClosure (K : Set Λ) : Set Λ :=
  {lam | ∃ mu ∈ K, lam ≤ mu}

theorem isOrderClosed_def (I : Set Λ) : IsOrderClosed I = IsLowerSet I := by rfl

theorem isOrderOpen_def (I : Set Λ) : IsOrderOpen I = IsUpperSet I := by rfl

theorem isOrderLocallyClosed_def (I : Set Λ) :
    IsOrderLocallyClosed I = ∃ J K : Set Λ, IsOrderClosed J ∧ IsOrderOpen K ∧ I = J ∩ K := by rfl

theorem orderClosure_def (K : Set Λ) : orderClosure K = {lam | ∃ mu ∈ K, lam ≤ mu} := by rfl

@[simp]
theorem mem_orderClosure_iff {K : Set Λ} {lam : Λ} :
    lam ∈ orderClosure K ↔ ∃ mu ∈ K, lam ≤ mu := by
  rw [orderClosure_def]
  rfl

theorem isOrderClosed_iff_lowerSet (I : Set Λ) : IsOrderClosed I ↔ IsLowerSet I := by
  rw [isOrderClosed_def]

theorem isOrderOpen_iff_upperSet (I : Set Λ) : IsOrderOpen I ↔ IsUpperSet I := by
  rw [isOrderOpen_def]

/-- An order-closed subset is closed downwards under `≤`. -/
theorem IsOrderClosed.mem_of_le {I : Set Λ} (hI : IsOrderClosed I) {a b : Λ}
    (hab : a ≤ b) (hb : b ∈ I) : a ∈ I :=
  (isOrderClosed_iff_lowerSet I).mp hI hab hb

/-- An order-open subset is closed upwards under `≤`. -/
theorem IsOrderOpen.mem_of_ge {I : Set Λ} (hI : IsOrderOpen I) {a b : Λ}
    (hab : a ≤ b) (ha : a ∈ I) : b ∈ I :=
  (isOrderOpen_iff_upperSet I).mp hI hab ha

theorem isOrderClosed_empty : IsOrderClosed (∅ : Set Λ) := isLowerSet_empty

theorem isOrderClosed_univ : IsOrderClosed (Set.univ : Set Λ) := isLowerSet_univ

theorem isOrderOpen_empty : IsOrderOpen (∅ : Set Λ) := isUpperSet_empty

theorem isOrderOpen_univ : IsOrderOpen (Set.univ : Set Λ) := isUpperSet_univ

theorem isOrderClosed_inter {I J : Set Λ} (hI : IsOrderClosed I) (hJ : IsOrderClosed J) :
    IsOrderClosed (I ∩ J) :=
  hI.inter hJ

theorem isOrderClosed_union {I J : Set Λ} (hI : IsOrderClosed I) (hJ : IsOrderClosed J) :
    IsOrderClosed (I ∪ J) :=
  hI.union hJ

theorem isOrderOpen_inter {I J : Set Λ} (hI : IsOrderOpen I) (hJ : IsOrderOpen J) :
    IsOrderOpen (I ∩ J) :=
  hI.inter hJ

theorem isOrderOpen_union {I J : Set Λ} (hI : IsOrderOpen I) (hJ : IsOrderOpen J) :
    IsOrderOpen (I ∪ J) :=
  hI.union hJ

/-- A subset is order-open if and only if its complement is order-closed. -/
theorem isOrderOpen_iff_compl_closed (I : Set Λ) : IsOrderOpen I ↔ IsOrderClosed Iᶜ := by
  rw [isOrderOpen_def, isOrderClosed_def, isLowerSet_compl]

/-- A subset is order-closed if and only if its complement is order-open. -/
theorem isOrderClosed_iff_compl_open (I : Set Λ) : IsOrderClosed I ↔ IsOrderOpen Iᶜ := by
  rw [isOrderOpen_def, isOrderClosed_def, isUpperSet_compl]

theorem isOrderClosed_Iic (lam : Λ) : IsOrderClosed (Set.Iic lam) :=
  IsLowerSet.Iic lam

theorem isOrderClosed_Iio (lam : Λ) : IsOrderClosed (Set.Iio lam) :=
  IsLowerSet.Iio lam

theorem isOrderOpen_Ici (lam : Λ) : IsOrderOpen (Set.Ici lam) :=
  IsUpperSet.Ici lam

/-- Every order-closed subset is order-locally closed. -/
theorem isOrderLocallyClosed_of_closed {I : Set Λ} (hI : IsOrderClosed I) :
    IsOrderLocallyClosed I :=
  ⟨I, Set.univ, hI, isOrderOpen_univ, by simp⟩

/-- Every order-open subset is order-locally closed. -/
theorem isOrderLocallyClosed_of_open {I : Set Λ} (hI : IsOrderOpen I) :
    IsOrderLocallyClosed I :=
  ⟨Set.univ, I, isOrderClosed_univ, hI, by simp⟩

/-- Every singleton subset of a poset is order-locally closed. -/
theorem isOrderLocallyClosed_singleton (lam : Λ) :
    IsOrderLocallyClosed ({lam} : Set Λ) := by
  refine ⟨Set.Iic lam, Set.Ici lam, isOrderClosed_Iic lam, isOrderOpen_Ici lam, ?_⟩
  ext x
  simp [le_antisymm_iff]

/-- The order-closure of any subset is order-closed. -/
theorem isOrderClosed_orderClosure (K : Set Λ) : IsOrderClosed (orderClosure K) := by
  intro a b hba ⟨mu, hmu, ha⟩
  exact ⟨mu, hmu, le_trans hba ha⟩

/-- Every subset is contained in its order-closure. -/
theorem subset_orderClosure (K : Set Λ) : K ⊆ orderClosure K :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Order-closure is monotone with respect to inclusion. -/
theorem orderClosure_mono {K L : Set Λ} (hKL : K ⊆ L) : orderClosure K ⊆ orderClosure L :=
  fun _ ⟨mu, hmu, hle⟩ ↦ ⟨mu, hKL hmu, hle⟩

/-- The order-closure of `K` is the smallest order-closed subset containing `K`. -/
theorem orderClosure_minimal {K I : Set Λ} (hKI : K ⊆ I) (hI : IsOrderClosed I) :
    orderClosure K ⊆ I :=
  fun _ ⟨_, hmu, hle⟩ ↦ hI hle (hKI hmu)

/-- An order-closed subset equals its own order-closure. -/
theorem orderClosure_eq_self_of_closed {I : Set Λ} (hI : IsOrderClosed I) :
    orderClosure I = I :=
  Set.Subset.antisymm (orderClosure_minimal Set.Subset.rfl hI) (subset_orderClosure I)

/-- The order-closure of a singleton `{lam}` is the principal lower set `Set.Iic lam`. -/
theorem orderClosure_singleton (lam : Λ) : orderClosure ({lam} : Set Λ) = Set.Iic lam := by
  ext x
  simp

/-- If `lam ∈ I`, the order-closure of `I ∩ Set.Iic lam` equals `Set.Iic lam`. -/
theorem orderClosure_inter_Iic {I : Set Λ} {lam : Λ} (hlam : lam ∈ I) :
    orderClosure (I ∩ Set.Iic lam) = Set.Iic lam := by
  apply Set.Subset.antisymm
  · exact orderClosure_minimal Set.inter_subset_right (isOrderClosed_Iic lam)
  · intro x hx
    exact ⟨lam, ⟨hlam, le_rfl⟩, hx⟩

/-- The intersection of two order-locally closed subsets is order-locally closed. -/
theorem isOrderLocallyClosed_inter {I J : Set Λ}
    (hI : IsOrderLocallyClosed I) (hJ : IsOrderLocallyClosed J) :
    IsOrderLocallyClosed (I ∩ J) := by
  rcases hI with ⟨I₁, I₂, hI₁, hI₂, rfl⟩
  rcases hJ with ⟨J₁, J₂, hJ₁, hJ₂, rfl⟩
  refine ⟨I₁ ∩ J₁, I₂ ∩ J₂, hI₁.inter hJ₁, hI₂.inter hJ₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff]
  tauto

/-- For an order-locally closed subset `I`, the boundary `orderClosure I \ I` is order-closed. -/
theorem isOrderClosed_orderClosure_sdiff {I : Set Λ} (hI : IsOrderLocallyClosed I) :
    IsOrderClosed (orderClosure I \ I) := by
  rcases hI with ⟨J, K, hJ, hK, rfl⟩
  intro a b hba ⟨⟨mu, ⟨hmuJ, hmuK⟩, hmu⟩, ha⟩
  refine ⟨⟨mu, ⟨hmuJ, hmuK⟩, le_trans hba hmu⟩, ?_⟩
  intro hb
  exact ha ⟨hJ hmu hmuJ, hK hba hb.2⟩

/-- Every subset `I` equals the set difference `orderClosure I \ (orderClosure I \ I)`. -/
theorem eq_orderClosure_sdiff_of_locallyClosed (I : Set Λ) :
    I = orderClosure I \ (orderClosure I \ I) := by
  ext x
  constructor
  · intro hx
    exact ⟨subset_orderClosure I hx, fun h ↦ h.2 hx⟩
  · rintro ⟨hx, hnot⟩
    by_contra h
    exact hnot ⟨hx, h⟩

/-- A subset is order-locally closed if and only if it is the difference `I₀ \ I₁` of two
order-closed subsets with `I₁ ⊆ I₀`. -/
theorem isOrderLocallyClosed_iff_sdiff_closed {I : Set Λ} :
    IsOrderLocallyClosed I ↔
      ∃ I₀ I₁ : Set Λ, IsOrderClosed I₀ ∧ IsOrderClosed I₁ ∧ I₁ ⊆ I₀ ∧ I = I₀ \ I₁ := by
  constructor
  · intro hI
    exact ⟨orderClosure I, orderClosure I \ I, isOrderClosed_orderClosure I,
      isOrderClosed_orderClosure_sdiff hI, Set.sdiff_subset,
      eq_orderClosure_sdiff_of_locallyClosed I⟩
  · rintro ⟨I₀, I₁, hI₀, hI₁, -, rfl⟩
    exact ⟨I₀, I₁ᶜ, hI₀, (isOrderClosed_iff_compl_open I₁).mp hI₁, rfl⟩

end OrderTopology

/-! ### 2. Graded linear categories, shift categories, and additive hulls -/

section GradedLinear

/-- A `ℤ`-graded `R`-linear category over a `ℤ`-graded commutative ring `(R, 𝒜)`.
Every Hom space decomposes as a direct sum of homogeneous additive subgroups compatible with
scalar multiplication from `𝒜` and categorical composition. -/
class GradedLinearCategory {R : Type uR} [CommRing R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]
    (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear R C] where
  /-- The degree-`n` homogeneous component of `X ⟶ Y`. -/
  homPiece (X Y : C) : ℤ → AddSubgroup (X ⟶ Y)
  /-- Internal direct-sum decomposition of `X ⟶ Y` into its homogeneous components. -/
  homDecomposition (X Y : C) : DirectSum.Decomposition (homPiece X Y)
  /-- Compatibility of `R`-scalar multiplication with the gradings on `R` and `X ⟶ Y`. -/
  gradedSMul (X Y : C) : SetLike.GradedSMul 𝒜 (homPiece X Y)
  /-- Every identity morphism is homogeneous of degree `0`. -/
  id_mem (X : C) : 𝟙 X ∈ homPiece X X 0
  /-- Composition of homogeneous morphisms adds degrees. -/
  comp_mem {X Y Z : C} {m n : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} :
    f ∈ homPiece X Y m → g ∈ homPiece Y Z n → f ≫ g ∈ homPiece X Z (m + n)

attribute [instance_reducible, instance] GradedLinearCategory.homDecomposition
attribute [instance] GradedLinearCategory.gradedSMul

/-- Objects of the graded shift category `C^∘`: formal grading shifts `X(n)` of objects `X : C`.
The parameter `𝒜` tracks the grading on the base ring so the category structure depends on it. -/
@[ext]
structure ShiftObj {R : Type uR} [CommRing R] (𝒜 : ℤ → AddSubgroup R) (C : Type uC) where
  /-- The underlying object in `C`. -/
  obj : C
  /-- The integer grading shift. -/
  shift : ℤ

namespace ShiftObj

variable {R : Type uR} [CommRing R] {𝒜 : ℤ → AddSubgroup R} [GradedRing 𝒜]
variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear R C]
variable [GradedLinearCategory 𝒜 C]

/-- Morphisms `X(m) ⟶ Y(n)` in `ShiftObj 𝒜 C` are homogeneous morphisms `X ⟶ Y` of degree
`n - m`. -/
@[ext]
structure Hom (X Y : ShiftObj 𝒜 C) : Type vC where
  /-- The underlying homogeneous morphism in `C`. -/
  val : X.obj ⟶ Y.obj
  /-- Homogeneity in degree `Y.shift - X.shift`. -/
  mem : val ∈ GradedLinearCategory.homPiece 𝒜 X.obj Y.obj (Y.shift - X.shift)

/-- Category structure on `ShiftObj 𝒜 C` with homogeneous morphisms of degree
`Y.shift - X.shift`. -/
instance instCategory : Category.{vC} (ShiftObj 𝒜 C) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by simpa using GradedLinearCategory.id_mem (𝒜 := 𝒜) X.obj⟩
  comp {X Y Z} f g :=
    ⟨f.val ≫ g.val, by
      have hdeg : (Y.shift - X.shift) + (Z.shift - Y.shift) = Z.shift - X.shift := by ring
      simpa [hdeg] using GradedLinearCategory.comp_mem (𝒜 := 𝒜) f.mem g.mem⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- Extensionality for morphisms in `ShiftObj 𝒜 C`: two morphisms are equal iff their underlying
morphisms in `C` are equal. -/
@[ext]
theorem hom_ext {X Y : ShiftObj 𝒜 C} {f g : X ⟶ Y} (h : f.val = g.val) : f = g :=
  Hom.ext h

@[simp]
theorem id_val (X : ShiftObj 𝒜 C) : (𝟙 X : X ⟶ X).val = 𝟙 X.obj := by rfl

@[simp]
theorem comp_val {X Y Z : ShiftObj 𝒜 C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val := by rfl

/-- Additive group structure on homogeneous morphisms in `ShiftObj 𝒜 C`. -/
instance instAddCommGroupHom (X Y : ShiftObj 𝒜 C) : AddCommGroup (X ⟶ Y) where
  add f g := ⟨f.val + g.val, (GradedLinearCategory.homPiece 𝒜 _ _ _).add_mem f.mem g.mem⟩
  zero := ⟨0, (GradedLinearCategory.homPiece 𝒜 _ _ _).zero_mem⟩
  neg f := ⟨-f.val, (GradedLinearCategory.homPiece 𝒜 _ _ _).neg_mem f.mem⟩
  sub f g := ⟨f.val - g.val, (GradedLinearCategory.homPiece 𝒜 _ _ _).sub_mem f.mem g.mem⟩
  nsmul n f := ⟨n • f.val, (GradedLinearCategory.homPiece 𝒜 _ _ _).nsmul_mem f.mem n⟩
  zsmul n f := ⟨n • f.val, (GradedLinearCategory.homPiece 𝒜 _ _ _).zsmul_mem f.mem n⟩
  add_assoc f g h := by ext; exact add_assoc f.val g.val h.val
  zero_add f := by ext; exact zero_add f.val
  add_zero f := by ext; exact add_zero f.val
  add_comm f g := by ext; exact add_comm f.val g.val
  neg_add_cancel f := by ext; exact neg_add_cancel f.val
  sub_eq_add_neg f g := by ext; exact sub_eq_add_neg f.val g.val
  nsmul_zero f := by ext; exact zero_nsmul f.val
  nsmul_succ n f := by ext; exact succ_nsmul f.val n
  zsmul_zero' f := by ext; exact SubNegMonoid.zsmul_zero' f.val
  zsmul_succ' n f := by ext; exact SubNegMonoid.zsmul_succ' n f.val
  zsmul_neg' n f := by ext; exact SubNegMonoid.zsmul_neg' n f.val

@[simp]
theorem zero_val (X Y : ShiftObj 𝒜 C) : (0 : X ⟶ Y).val = 0 := by rfl

@[simp]
theorem add_val {X Y : ShiftObj 𝒜 C} (f g : X ⟶ Y) : (f + g).val = f.val + g.val := by rfl

@[simp]
theorem neg_val {X Y : ShiftObj 𝒜 C} (f : X ⟶ Y) : (-f).val = -f.val := by rfl

@[simp]
theorem sub_val {X Y : ShiftObj 𝒜 C} (f g : X ⟶ Y) : (f - g).val = f.val - g.val := by rfl

/-- Preadditive structure on `ShiftObj 𝒜 C`. -/
instance instPreadditive : Preadditive (ShiftObj 𝒜 C) where
  add_comp _ _ _ _ _ _ := by ext; exact Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := by ext; exact Preadditive.comp_add _ _ _ _ _ _

/-- The grading shift endofunctor `(k)` on `ShiftObj 𝒜 C`, sending `X(n)` to `X(n + k)`. -/
@[expose]
def shiftEndo (k : ℤ) : ShiftObj 𝒜 C ⥤ ShiftObj 𝒜 C where
  obj X := ⟨X.obj, X.shift + k⟩
  map {X Y} f :=
    ⟨f.val, by
      have hdeg : (Y.shift + k) - (X.shift + k) = Y.shift - X.shift := by ring
      simpa [hdeg] using f.mem⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
theorem shiftEndo_obj_obj (k : ℤ) (X : ShiftObj 𝒜 C) :
    ((shiftEndo (𝒜 := 𝒜) k).obj X).obj = X.obj := by rfl

@[simp]
theorem shiftEndo_obj_shift (k : ℤ) (X : ShiftObj 𝒜 C) :
    ((shiftEndo (𝒜 := 𝒜) k).obj X).shift = X.shift + k := by rfl

@[simp]
theorem shiftEndo_map_val (k : ℤ) {X Y : ShiftObj 𝒜 C} (f : X ⟶ Y) :
    ((shiftEndo (𝒜 := 𝒜) k).map f).val = f.val := by rfl

/-- Additivity of the grading shift endofunctor `(k)` on `ShiftObj 𝒜 C`. -/
instance instAdditiveShiftEndo (k : ℤ) : (shiftEndo (𝒜 := 𝒜) (C := C) k).Additive where
  map_add := by intros; ext; rfl

private theorem eqToHom_val {X Y : ShiftObj 𝒜 C} (h : X = Y) :
    (eqToHom h : X ⟶ Y).val = eqToHom (congrArg ShiftObj.obj h) := by
  cases h; rfl

/-- The canonical `ℤ`-shift structure on `ShiftObj 𝒜 C` induced by `shiftEndo`. -/
instance instHasShift : HasShift (ShiftObj 𝒜 C) ℤ :=
  hasShiftMk (ShiftObj 𝒜 C) ℤ
    { F := shiftEndo (𝒜 := 𝒜)
      zero := NatIso.ofComponents
        (fun X ↦
          { hom := ⟨𝟙 X.obj, by
              change 𝟙 X.obj ∈ GradedLinearCategory.homPiece 𝒜 X.obj X.obj (X.shift - (X.shift + 0))
              simpa using GradedLinearCategory.id_mem (𝒜 := 𝒜) X.obj⟩
            inv := ⟨𝟙 X.obj, by
              change 𝟙 X.obj ∈ GradedLinearCategory.homPiece 𝒜 X.obj X.obj ((X.shift + 0) - X.shift)
              simpa using GradedLinearCategory.id_mem (𝒜 := 𝒜) X.obj⟩
            hom_inv_id := by ext; change 𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj; simp
            inv_hom_id := by ext; change 𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj; simp })
        (fun f ↦ by ext; change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val; simp)
      add := fun m n ↦ NatIso.ofComponents
        (fun X ↦
          { hom := ⟨𝟙 X.obj, by
              change 𝟙 X.obj ∈ GradedLinearCategory.homPiece 𝒜 X.obj X.obj
                ((X.shift + m + n) - (X.shift + (m + n)))
              have hdeg : (X.shift + m + n) - (X.shift + (m + n)) = 0 := by ring
              simpa [hdeg] using GradedLinearCategory.id_mem (𝒜 := 𝒜) X.obj⟩
            inv := ⟨𝟙 X.obj, by
              change 𝟙 X.obj ∈ GradedLinearCategory.homPiece 𝒜 X.obj X.obj
                ((X.shift + (m + n)) - (X.shift + m + n))
              have hdeg : (X.shift + (m + n)) - (X.shift + m + n) = 0 := by ring
              simpa [hdeg] using GradedLinearCategory.id_mem (𝒜 := 𝒜) X.obj⟩
            hom_inv_id := by ext; change 𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj; simp
            inv_hom_id := by ext; change 𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj; simp })
        (fun f ↦ by ext; change f.val ≫ 𝟙 _ = 𝟙 _ ≫ f.val; simp)
      assoc_hom_app := fun m₁ m₂ m₃ X ↦ by
        ext
        simp only [NatIso.ofComponents_hom_app, comp_val, shiftEndo_map_val, eqToHom_val]
        change 𝟙 X.obj ≫ 𝟙 X.obj = eqToHom rfl ≫ 𝟙 X.obj ≫ 𝟙 X.obj
        simp
      zero_add_hom_app := fun n X ↦ by
        ext
        simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, comp_val,
          shiftEndo_map_val, eqToHom_val]
        change 𝟙 X.obj = eqToHom rfl ≫ 𝟙 X.obj
        simp
      add_zero_hom_app := fun n X ↦ by
        ext
        simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, comp_val,
          eqToHom_val]
        change 𝟙 X.obj = eqToHom rfl ≫ 𝟙 X.obj
        simp }

@[simp]
theorem shiftFunctor_obj_obj (k : ℤ) (X : ShiftObj 𝒜 C) :
    ((CategoryTheory.shiftFunctor (ShiftObj 𝒜 C) k).obj X).obj = X.obj := by rfl

@[simp]
theorem shiftFunctor_obj_shift (k : ℤ) (X : ShiftObj 𝒜 C) :
    ((CategoryTheory.shiftFunctor (ShiftObj 𝒜 C) k).obj X).shift = X.shift + k := by rfl

@[simp]
theorem shiftFunctor_map_val (k : ℤ) {X Y : ShiftObj 𝒜 C} (f : X ⟶ Y) :
    ((CategoryTheory.shiftFunctor (ShiftObj 𝒜 C) k).map f).val = f.val := by rfl

/-- Additivity of the shift functor on `ShiftObj 𝒜 C`. -/
instance instAdditiveShiftFunctor (k : ℤ) :
    (CategoryTheory.shiftFunctor (ShiftObj 𝒜 C) k).Additive :=
  instAdditiveShiftEndo k

end ShiftObj

theorem mat_eqToHom_shift_comp_apply {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    [HasShift D ℤ] [∀ k : ℤ, (CategoryTheory.shiftFunctor D k).Additive]
    {a b : ℤ} (h : a = b) (M P : Mat_ D)
    (g : (CategoryTheory.shiftFunctor D b).mapMat_.obj M ⟶ P) (i : M.ι) (j : P.ι) :
    (eqToHom (congrArg (fun k ↦ (CategoryTheory.shiftFunctor D k).mapMat_.obj M) h) ≫ g) i j =
      eqToHom (congrArg (fun k ↦ (M.X i)⟦k⟧) h) ≫ g i j := by
  cases h
  simp only [eqToHom_refl]
  rw [Category.id_comp]
  exact (Category.id_comp (X := (M.X i)⟦a⟧) (Y := P.X j) (g i j)).symm

/-- Lift an additive `ℤ`-shift on a preadditive category `D` to its finite-biproduct additive hull
`Mat_ D`. -/
@[expose, instance_reducible]
noncomputable def matHasShift {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasShift D ℤ]
    [∀ k : ℤ, (CategoryTheory.shiftFunctor D k).Additive] : HasShift (Mat_ D) ℤ :=
  hasShiftMk (Mat_ D) ℤ
    { F := fun k ↦ (CategoryTheory.shiftFunctor D k).mapMat_
      zero :=
        NatIso.ofComponents
          (fun M ↦
            Mat_.isoOfEquiv (Equiv.refl _) fun i ↦ (shiftFunctorZero D ℤ).app (M.X i))
          (fun {X Y} f ↦ by
            rw [← Iso.eq_comp_inv]
            ext (i : X.ι) (j : Y.ι)
            let φX := Mat_.isoOfEquiv (M := (shiftFunctor D (0 : ℤ)).mapMat_.obj X) (N := X)
              (Equiv.refl _) fun k ↦ (shiftFunctorZero D ℤ).app (X.X k)
            let φY := Mat_.isoOfEquiv (M := (shiftFunctor D (0 : ℤ)).mapMat_.obj Y) (N := Y)
              (Equiv.refl _) fun k ↦ (shiftFunctorZero D ℤ).app (Y.X k)
            have h1 : ((φX.hom ≫ f) ≫ φY.inv) i j =
                (φX.hom ≫ f) i j ≫ ((shiftFunctorZero D ℤ).app (Y.X j)).inv :=
              Mat_.comp_isoOfEquiv_inv_apply
                (M := (shiftFunctor D (0 : ℤ)).mapMat_.obj Y) (N := Y)
                (Equiv.refl _) (fun k ↦ (shiftFunctorZero D ℤ).app (Y.X k)) (φX.hom ≫ f) i j
            have h2 : (φX.hom ≫ f) i j =
                ((shiftFunctorZero D ℤ).app (X.X i)).hom ≫ f i j :=
              Mat_.isoOfEquiv_hom_comp_apply
                (M := (shiftFunctor D (0 : ℤ)).mapMat_.obj X) (N := X)
                (Equiv.refl _) (fun k ↦ (shiftFunctorZero D ℤ).app (X.X k)) f i j
            have h3 : (shiftFunctor D (0 : ℤ)).map (f i j) =
                ((shiftFunctorZero D ℤ).app (X.X i)).hom ≫ f i j ≫
                  ((shiftFunctorZero D ℤ).app (Y.X j)).inv := by
              calc
                (shiftFunctor D (0 : ℤ)).map (f i j)
                    = ((shiftFunctor D (0 : ℤ)).map (f i j) ≫
                        ((shiftFunctorZero D ℤ).app (Y.X j)).hom) ≫
                        ((shiftFunctorZero D ℤ).app (Y.X j)).inv := by
                      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
                _ = (((shiftFunctorZero D ℤ).app (X.X i)).hom ≫
                        (𝟭 D).map (f i j)) ≫
                        ((shiftFunctorZero D ℤ).app (Y.X j)).inv :=
                      congrArg (· ≫ _) ((shiftFunctorZero D ℤ).hom.naturality (f i j))
                _ = ((shiftFunctorZero D ℤ).app (X.X i)).hom ≫ f i j ≫
                        ((shiftFunctorZero D ℤ).app (Y.X j)).inv := by
                      simp only [Category.assoc, Functor.id_map]
            have h12 :
                ((shiftFunctorZero D ℤ).app (X.X i)).hom ≫ f i j ≫
                  ((shiftFunctorZero D ℤ).app (Y.X j)).inv =
                ((φX.hom ≫ f) ≫ φY.inv) i j := by
              rw [h1, h2]
              exact (Category.assoc _ _ _).symm
            exact h3.trans h12)
      add := fun m n ↦
        NatIso.ofComponents
          (fun M ↦
            Mat_.isoOfEquiv (Equiv.refl _) fun i ↦ (shiftFunctorAdd D m n).app (M.X i))
          (fun {X Y} f ↦ by
            rw [← Iso.eq_comp_inv]
            ext (i : X.ι) (j : Y.ι)
            let φX := Mat_.isoOfEquiv
              (M := (shiftFunctor D (m + n)).mapMat_.obj X)
              (N := ((shiftFunctor D m).mapMat_ ⋙ (shiftFunctor D n).mapMat_).obj X)
              (Equiv.refl _) fun k ↦ (shiftFunctorAdd D m n).app (X.X k)
            let φY := Mat_.isoOfEquiv
              (M := (shiftFunctor D (m + n)).mapMat_.obj Y)
              (N := ((shiftFunctor D m).mapMat_ ⋙ (shiftFunctor D n).mapMat_).obj Y)
              (Equiv.refl _) fun k ↦ (shiftFunctorAdd D m n).app (Y.X k)
            let f' := ((shiftFunctor D m).mapMat_ ⋙ (shiftFunctor D n).mapMat_).map f
            have h1 : ((φX.hom ≫ f') ≫ φY.inv) i j =
                (φX.hom ≫ f') i j ≫ ((shiftFunctorAdd D m n).app (Y.X j)).inv :=
              Mat_.comp_isoOfEquiv_inv_apply
                (M := (shiftFunctor D (m + n)).mapMat_.obj Y)
                (N := ((shiftFunctor D m).mapMat_ ⋙ (shiftFunctor D n).mapMat_).obj Y)
                (Equiv.refl _) (fun k ↦ (shiftFunctorAdd D m n).app (Y.X k)) (φX.hom ≫ f') i j
            have h2 : (φX.hom ≫ f') i j =
                ((shiftFunctorAdd D m n).app (X.X i)).hom ≫ f' i j :=
              Mat_.isoOfEquiv_hom_comp_apply
                (M := (shiftFunctor D (m + n)).mapMat_.obj X)
                (N := ((shiftFunctor D m).mapMat_ ⋙ (shiftFunctor D n).mapMat_).obj X)
                (Equiv.refl _) (fun k ↦ (shiftFunctorAdd D m n).app (X.X k)) f' i j
            have h3 : (shiftFunctor D (m + n)).map (f i j) =
                ((shiftFunctorAdd D m n).app (X.X i)).hom ≫
                  ((shiftFunctor D m ⋙ shiftFunctor D n).map (f i j)) ≫
                  ((shiftFunctorAdd D m n).app (Y.X j)).inv := by
              calc
                (shiftFunctor D (m + n)).map (f i j)
                    = ((shiftFunctor D (m + n)).map (f i j) ≫
                        ((shiftFunctorAdd D m n).app (Y.X j)).hom) ≫
                        ((shiftFunctorAdd D m n).app (Y.X j)).inv := by
                      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
                _ = (((shiftFunctorAdd D m n).app (X.X i)).hom ≫
                        (shiftFunctor D m ⋙ shiftFunctor D n).map (f i j)) ≫
                        ((shiftFunctorAdd D m n).app (Y.X j)).inv :=
                      congrArg (· ≫ _) ((shiftFunctorAdd D m n).hom.naturality (f i j))
                _ = ((shiftFunctorAdd D m n).app (X.X i)).hom ≫
                        ((shiftFunctor D m ⋙ shiftFunctor D n).map (f i j)) ≫
                        ((shiftFunctorAdd D m n).app (Y.X j)).inv := by
                      simp only [Category.assoc]
            have h12 :
                ((shiftFunctorAdd D m n).app (X.X i)).hom ≫
                  ((shiftFunctor D m ⋙ shiftFunctor D n).map (f i j)) ≫
                  ((shiftFunctorAdd D m n).app (Y.X j)).inv =
                ((φX.hom ≫ f') ≫ φY.inv) i j := by
              rw [h1, h2]
              exact (Category.assoc _ _ _).symm
            exact h3.trans h12)
      assoc_hom_app := fun m₁ m₂ m₃ M ↦ by
        classical
        ext (i : M.ι) (j : M.ι)
        simp only [NatIso.ofComponents_hom_app]
        have heq := mat_eqToHom_shift_comp_apply (add_assoc m₁ m₂ m₃) M
          (((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
            (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
            ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
          ((Mat_.isoOfEquiv
              (M := (CategoryTheory.shiftFunctor D (m₁ + (m₂ + m₃))).mapMat_.obj M)
              (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
              (Equiv.refl _)
              fun k ↦ (shiftFunctorAdd D m₁ (m₂ + m₃)).app (M.X k)).hom ≫
            (Mat_.isoOfEquiv
              (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
              (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
              (Equiv.refl _)
              fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom) i j
        have hLcomp :
            ((Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (m₁ + m₂ + m₃)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₃).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D (m₁ + m₂) m₃).app (M.X k)).hom ≫
              (CategoryTheory.shiftFunctor D m₃).mapMat_.map
                (Mat_.isoOfEquiv
                  (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                  (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                    (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom) i j =
            (shiftFunctorAdd D (m₁ + m₂) m₃).hom.app (M.X i) ≫
              ((Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom i j)⟦m₃⟧' :=
          Mat_.isoOfEquiv_hom_comp_apply
            (M := (CategoryTheory.shiftFunctor D (m₁ + m₂ + m₃)).mapMat_.obj M)
            (N := ((CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_ ⋙
              (CategoryTheory.shiftFunctor D m₃).mapMat_).obj M)
            (Equiv.refl _)
            (fun k ↦ (shiftFunctorAdd D (m₁ + m₂) m₃).app (M.X k))
            ((CategoryTheory.shiftFunctor D m₃).mapMat_.map
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom) i j
        have hRcomp :
            ((Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (m₁ + (m₂ + m₃))).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₁ (m₂ + m₃)).app (M.X k)).hom ≫
              (Mat_.isoOfEquiv
                (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                  ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom) i j =
            (shiftFunctorAdd D m₁ (m₂ + m₃)).hom.app (M.X i) ≫
              (Mat_.isoOfEquiv
                (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                  ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom i j :=
          Mat_.isoOfEquiv_hom_comp_apply
            (M := (CategoryTheory.shiftFunctor D (m₁ + (m₂ + m₃))).mapMat_.obj M)
            (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
              (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
            (Equiv.refl _)
            (fun k ↦ (shiftFunctorAdd D m₁ (m₂ + m₃)).app (M.X k))
            (Mat_.isoOfEquiv
              (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
              (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
              (Equiv.refl _)
              fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom i j
        have hL :
            (Mat_.isoOfEquiv
              (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
              (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
              (Equiv.refl _)
              fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom i j =
            if h : i = j then
              ((shiftFunctorAdd D m₁ m₂).app (M.X i)).hom ≫ eqToHom (by subst h; rfl)
            else 0 :=
          Mat_.isoOfEquiv_hom_apply
            (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
            (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
              (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
            (Equiv.refl _)
            (fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)) i j
        have hR :
            (Mat_.isoOfEquiv
              (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
              (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
              (Equiv.refl _)
              fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom i j =
            if h : i = j then
              ((shiftFunctorAdd D m₂ m₃).app ((M.X i)⟦m₁⟧)).hom ≫ eqToHom (by subst h; rfl)
            else 0 :=
          Mat_.isoOfEquiv_hom_apply
            (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
              (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
            (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
              (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
              ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
            (Equiv.refl _)
            (fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)) i j
        refine Eq.trans (hLcomp.trans ?_)
          (heq.trans (congrArg (eqToHom (congrArg (fun k ↦ (M.X i)⟦k⟧)
            (add_assoc m₁ m₂ m₃)) ≫ ·) hRcomp)).symm
        by_cases h : i = j
        · subst h
          have hL :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom i i =
              ((shiftFunctorAdd D m₁ m₂).app (M.X i)).hom :=
            Mat_.isoOfEquiv_hom_apply_self
              (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
              (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
              (Equiv.refl _)
              (fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)) i
          have hR :
              (Mat_.isoOfEquiv
                (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                  ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom i i =
              ((shiftFunctorAdd D m₂ m₃).app ((M.X i)⟦m₁⟧)).hom :=
            Mat_.isoOfEquiv_hom_apply_self
              (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
              (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
              (Equiv.refl _)
              (fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)) i
          rw [hL, hR]
          have ha := shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ (M.X i)
          dsimp [shiftFunctorAdd'] at ha
          rw [Category.assoc] at ha
          simp only [eqToHom_app] at ha
          exact ha
        · have hL :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom i j = 0 := by
            have h0 :
                (Mat_.isoOfEquiv
                  (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                  (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                    (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)).hom i j =
                if h' : i = j then
                  ((shiftFunctorAdd D m₁ m₂).app (M.X i)).hom ≫ eqToHom (by subst h'; rfl)
                else 0 :=
              Mat_.isoOfEquiv_hom_apply
                (M := (CategoryTheory.shiftFunctor D (m₁ + m₂)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₂).mapMat_).obj M)
                (Equiv.refl _)
                (fun k ↦ (shiftFunctorAdd D m₁ m₂).app (M.X k)) i j
            exact h0.trans (dite_eq_right fun h' ↦ (h h').elim)
          have hR :
              (Mat_.isoOfEquiv
                (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                  ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom i j = 0 := by
            have h0 :
                (Mat_.isoOfEquiv
                  (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                    (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                  (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                    (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                    ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)).hom i j =
                if h' : i = j then
                  ((shiftFunctorAdd D m₂ m₃).app ((M.X i)⟦m₁⟧)).hom ≫
                    eqToHom (by subst h'; rfl)
                else 0 :=
              Mat_.isoOfEquiv_hom_apply
                (M := ((CategoryTheory.shiftFunctor D m₁).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (m₂ + m₃)).mapMat_).obj M)
                (N := ((CategoryTheory.shiftFunctor D m₂).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D m₃).mapMat_).obj
                  ((CategoryTheory.shiftFunctor D m₁).mapMat_.obj M))
                (Equiv.refl _)
                (fun k ↦ (shiftFunctorAdd D m₂ m₃).app ((M.X k)⟦m₁⟧)) i j
            exact h0.trans (dite_eq_right fun h' ↦ (h h').elim)
          rw [hL, hR]
          change (shiftFunctorAdd D (m₁ + m₂) m₃).hom.app (M.X i) ≫
            (CategoryTheory.shiftFunctor D m₃).map 0 = _
          rw [Functor.map_zero, Limits.comp_zero]
          exact Limits.comp_zero.symm.trans (congrArg _ Limits.comp_zero.symm)
      zero_add_hom_app := fun n M ↦ by
        classical
        ext (i : M.ι) (j : M.ι)
        simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app]
        have heq := mat_eqToHom_shift_comp_apply (zero_add n) M
          ((CategoryTheory.shiftFunctor D n).mapMat_.obj
            ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M))
          ((CategoryTheory.shiftFunctor D n).mapMat_.map
            (Mat_.isoOfEquiv
              (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M)
              (N := (𝟭 (Mat_ D)).obj M)
              (Equiv.refl _)
              fun k ↦ (shiftFunctorZero D ℤ).app (M.X k)).inv) i j
        refine Eq.trans ?_ heq.symm
        by_cases h : i = j
        · subst h
          have hL :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (0 + n)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D n).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D 0 n).app (M.X k)).hom i i =
              ((shiftFunctorAdd D 0 n).app (M.X i)).hom :=
            Mat_.isoOfEquiv_hom_apply_self
              (M := (CategoryTheory.shiftFunctor D (0 + n)).mapMat_.obj M)
              (N := ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D n).mapMat_).obj M)
              (Equiv.refl _)
              (fun k ↦ (shiftFunctorAdd D 0 n).app (M.X k)) i
          have hR :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M)
                (N := (𝟭 (Mat_ D)).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorZero D ℤ).app (M.X k)).inv i i =
              ((shiftFunctorZero D ℤ).app (M.X i)).inv :=
            Mat_.isoOfEquiv_inv_apply_self
              (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M)
              (N := (𝟭 (Mat_ D)).obj M)
              (Equiv.refl _)
              (fun k ↦ (shiftFunctorZero D ℤ).app (M.X k)) i
          refine Eq.trans hL (Eq.trans (shiftFunctorAdd_zero_add_hom_app n (M.X i))
            (congrArg (fun g ↦ eqToHom (congrArg (fun k ↦ (M.X i)⟦k⟧)
              (zero_add n)) ≫ g⟦n⟧') hR).symm)
        · have hL :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (0 + n)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D n).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D 0 n).app (M.X k)).hom i j = 0 := by
            have h0 :
                (Mat_.isoOfEquiv
                  (M := (CategoryTheory.shiftFunctor D (0 + n)).mapMat_.obj M)
                  (N := ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_ ⋙
                    (CategoryTheory.shiftFunctor D n).mapMat_).obj M)
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorAdd D 0 n).app (M.X k)).hom i j =
                if h' : i = j then
                  ((shiftFunctorAdd D 0 n).app (M.X i)).hom ≫ eqToHom (by subst h'; rfl)
                else 0 :=
              Mat_.isoOfEquiv_hom_apply
                (M := (CategoryTheory.shiftFunctor D (0 + n)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D n).mapMat_).obj M)
                (Equiv.refl _)
                (fun k ↦ (shiftFunctorAdd D 0 n).app (M.X k)) i j
            exact h0.trans (dite_eq_right fun h' ↦ (h h').elim)
          have hR :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M)
                (N := (𝟭 (Mat_ D)).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorZero D ℤ).app (M.X k)).inv i j = 0 := by
            have h0 :
                (Mat_.isoOfEquiv
                  (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M)
                  (N := (𝟭 (Mat_ D)).obj M)
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorZero D ℤ).app (M.X k)).inv i j =
                if h' : j = i then
                  eqToHom (by subst h'; rfl) ≫ ((shiftFunctorZero D ℤ).app (M.X j)).inv
                else 0 :=
              Mat_.isoOfEquiv_inv_apply
                (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj M)
                (N := (𝟭 (Mat_ D)).obj M)
                (Equiv.refl _)
                (fun k ↦ (shiftFunctorZero D ℤ).app (M.X k)) i j
            exact h0.trans (dite_eq_right fun h' ↦ (h h'.symm).elim)
          refine Eq.trans hL (Eq.trans ?_
            (congrArg (fun g ↦ eqToHom (congrArg (fun k ↦ (M.X i)⟦k⟧)
              (zero_add n)) ≫ g⟦n⟧') hR).symm)
          rw [Functor.map_zero, Limits.comp_zero]
          rfl
      add_zero_hom_app := fun n M ↦ by
        classical
        ext (i : M.ι) (j : M.ι)
        simp only [NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app]
        have heq := mat_eqToHom_shift_comp_apply (add_zero n) M
          ((CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
            ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
          (Mat_.isoOfEquiv
            (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
              ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
            (N := (𝟭 (Mat_ D)).obj ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
            (Equiv.refl _)
            fun k ↦ (shiftFunctorZero D ℤ).app ((M.X k)⟦n⟧)).inv i j
        refine Eq.trans ?_ heq.symm
        by_cases h : i = j
        · subst h
          have hL :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (n + 0)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D n).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D n 0).app (M.X k)).hom i i =
              ((shiftFunctorAdd D n 0).app (M.X i)).hom :=
            Mat_.isoOfEquiv_hom_apply_self
              (M := (CategoryTheory.shiftFunctor D (n + 0)).mapMat_.obj M)
              (N := ((CategoryTheory.shiftFunctor D n).mapMat_ ⋙
                (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_).obj M)
              (Equiv.refl _)
              (fun k ↦ (shiftFunctorAdd D n 0).app (M.X k)) i
          have hR :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
                  ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                (N := (𝟭 (Mat_ D)).obj ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                (Equiv.refl _)
                fun k ↦ (shiftFunctorZero D ℤ).app ((M.X k)⟦n⟧)).inv i i =
              ((shiftFunctorZero D ℤ).app ((M.X i)⟦n⟧)).inv :=
            Mat_.isoOfEquiv_inv_apply_self
              (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
                ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
              (N := (𝟭 (Mat_ D)).obj ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
              (Equiv.refl _)
              (fun k ↦ (shiftFunctorZero D ℤ).app ((M.X k)⟦n⟧)) i
          refine Eq.trans hL (Eq.trans (shiftFunctorAdd_add_zero_hom_app n (M.X i))
            (congrArg (eqToHom (congrArg (fun k ↦ (M.X i)⟦k⟧)
              (add_zero n)) ≫ ·) hR).symm)
        · have hL :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (n + 0)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D n).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_).obj M)
                (Equiv.refl _)
                fun k ↦ (shiftFunctorAdd D n 0).app (M.X k)).hom i j = 0 := by
            have h0 :
                (Mat_.isoOfEquiv
                  (M := (CategoryTheory.shiftFunctor D (n + 0)).mapMat_.obj M)
                  (N := ((CategoryTheory.shiftFunctor D n).mapMat_ ⋙
                    (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_).obj M)
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorAdd D n 0).app (M.X k)).hom i j =
                if h' : i = j then
                  ((shiftFunctorAdd D n 0).app (M.X i)).hom ≫ eqToHom (by subst h'; rfl)
                else 0 :=
              Mat_.isoOfEquiv_hom_apply
                (M := (CategoryTheory.shiftFunctor D (n + 0)).mapMat_.obj M)
                (N := ((CategoryTheory.shiftFunctor D n).mapMat_ ⋙
                  (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_).obj M)
                (Equiv.refl _)
                (fun k ↦ (shiftFunctorAdd D n 0).app (M.X k)) i j
            exact h0.trans (dite_eq_right fun h' ↦ (h h').elim)
          have hR :
              (Mat_.isoOfEquiv
                (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
                  ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                (N := (𝟭 (Mat_ D)).obj ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                (Equiv.refl _)
                fun k ↦ (shiftFunctorZero D ℤ).app ((M.X k)⟦n⟧)).inv i j = 0 := by
            have h0 :
                (Mat_.isoOfEquiv
                  (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
                    ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                  (N := (𝟭 (Mat_ D)).obj ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                  (Equiv.refl _)
                  fun k ↦ (shiftFunctorZero D ℤ).app ((M.X k)⟦n⟧)).inv i j =
                if h' : j = i then
                  eqToHom (by subst h'; rfl) ≫ ((shiftFunctorZero D ℤ).app ((M.X j)⟦n⟧)).inv
                else 0 :=
              Mat_.isoOfEquiv_inv_apply
                (M := (CategoryTheory.shiftFunctor D (0 : ℤ)).mapMat_.obj
                  ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                (N := (𝟭 (Mat_ D)).obj ((CategoryTheory.shiftFunctor D n).mapMat_.obj M))
                (Equiv.refl _)
                (fun k ↦ (shiftFunctorZero D ℤ).app ((M.X k)⟦n⟧)) i j
            exact h0.trans (dite_eq_right fun h' ↦ (h h'.symm).elim)
          refine Eq.trans hL (Eq.trans ?_
            (congrArg (eqToHom (congrArg (fun k ↦ (M.X i)⟦k⟧)
              (add_zero n)) ≫ ·) hR).symm)
          exact Limits.comp_zero.symm }

variable {R : Type uR} [CommRing R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]
variable (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear R C]
variable [GradedLinearCategory 𝒜 C]

/-- The additive hull `C^{∘,⊕}` of the shift category `ShiftObj 𝒜 C`, realized via Mathlib's
matrix category `Mat_ (ShiftObj 𝒜 C)`. -/
abbrev GradedAdditiveHull := Mat_ (ShiftObj 𝒜 C)

namespace GradedAdditiveHull

variable {𝒜 C}

/-- The canonical embedding `C^∘ ⥤ C^{∘,⊕}`. -/
noncomputable abbrev embedding : ShiftObj 𝒜 C ⥤ GradedAdditiveHull 𝒜 C :=
  Mat_.embedding (ShiftObj 𝒜 C)

/-- Embed an object `X : C` at internal shift `n : ℤ` into `C^{∘,⊕}`. -/
noncomputable def ofObj (X : C) (n : ℤ := 0) : GradedAdditiveHull 𝒜 C :=
  (embedding (𝒜 := 𝒜) (C := C)).obj ⟨X, n⟩

theorem ofObj_def (X : C) (n : ℤ := 0) :
    ofObj (𝒜 := 𝒜) X n = (Mat_.embedding (ShiftObj 𝒜 C)).obj ⟨X, n⟩ := by rfl

/-- The lifted `ℤ`-shift structure on `GradedAdditiveHull 𝒜 C`. -/
@[instance_reducible]
noncomputable instance instHasShift : HasShift (GradedAdditiveHull 𝒜 C) ℤ :=
  matHasShift

/-- Additivity of the lifted shift functor on `GradedAdditiveHull 𝒜 C`. -/
instance instAdditiveShiftFunctor (k : ℤ) :
    (CategoryTheory.shiftFunctor (GradedAdditiveHull 𝒜 C) k).Additive :=
  { map_add := fun {M N f g} ↦ by
      refine Mat_.hom_ext _ _ fun i j ↦ ?_
      have hi : (M⟦k⟧).ι = M.ι := rfl
      have hj : (N⟦k⟧).ι = N.ι := rfl
      exact (CategoryTheory.shiftFunctor (ShiftObj 𝒜 C) k).map_add
        (f := f (hi ▸ i) (hj ▸ j)) (g := g (hi ▸ i) (hj ▸ j)) }

end GradedAdditiveHull

end GradedLinear

end CategoryTheory
