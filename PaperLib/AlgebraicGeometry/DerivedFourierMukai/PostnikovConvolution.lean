module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Homology.SingleHomology

/-!
# Postnikov Convolutions in Pretriangulated Categories

This module develops finite Postnikov complexes, iterated Postnikov convolution towers, and the
existence, functorial isomorphism uniqueness, triangulated-functor transport, and negative-shift
orthogonality sharpness theorems of Orlov, Kawamata, Huybrechts, and Olander in pretriangulated
categories:

1. **Finite Postnikov complexes and Postnikov convolution towers**:
   `PostnikovComplex C n` packages an `(n + 1)`-term sequence
   `X₀ ⟶[d₀] X₁ ⟶[d₁] ⋯ ⟶[d_{n-1}] Xₙ` in a category `C`, with chain condition
   `IsChainPostnikov` (`dᵢ ≫ d_{i+1} = 0`) and negative-shift morphism orthogonality
   `IsNegHomOrthogonal` (`Subsingleton (Xᵢ ⟶ Xⱼ⟦m⟧)` for all `i < j` and `m < 0`).
   `PostnikovTower K` packages partial convolutions `T₀, …, Tₙ`, base inverse morphisms
   `X₀ ⇄ T₀`, and step triangle morphisms `Tᵢ ⟶ X_{i+1} ⟶ T_{i+1} ⟶ Tᵢ⟦1⟧`, validated by
   `IsPostnikovConvolution`.
2. **Shifted-Hom vanishing and Kawamata–Orlov convolution existence**:
   `subsingleton_shift_hom_of_forall_term` and `subsingleton_negShiftHom_of_orthogonal`
   propagate negative-shift orthogonality from the terms `Xᵢ` to all partial convolutions `Tᵣ`.
   `exists_postnikovConvolution_of_le_one` constructs Postnikov convolutions unconditionally for
   `n ≤ 1`, and `exists_postnikovConvolution` constructs a Postnikov convolution tower for every
   chain complex `K : PostnikovComplex C n` satisfying `IsNegHomOrthogonal`.
3. **Functorial isomorphism uniqueness and triangulated / Fourier–Mukai transport**:
   `exists_levelwiseIso_conv` and `nonempty_iso_conv_unique` prove that levelwise isomorphisms
   between complexes lift across all partial convolutions `T₁.conv r ≅ T₂.conv r` under
   `IsNegHomOrthogonal` (and unconditionally for `n ≤ 1` via `nonempty_iso_conv_of_le_one`).
   `PostnikovTower.mapFunctor` and `isPostnikovConvolution_mapFunctor` transport Postnikov
   convolutions along any triangulated functor `F : C ⥤ D`, and `nonempty_iso_map_conv_of_natIso`
   deduces `F₁(Conv(K)) ≅ F₂(Conv(K))` from any ungraded natural isomorphism `η : F₁ ≅ F₂` when
   `F₂` is full.
4. **Ground witnesses and negative-shift orthogonality sharpness over `ℚ`**:
   Closed ground complexes and towers on `HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`
   witness positive existence/uniqueness (`ratIdentityComplex`, `ratTwoStepComplex`) and establish
   that dropping `IsNegHomOrthogonal` at a single pair `(0, 2)` of shift `-1` destroys uniqueness
   of convolutions up to isomorphism (`isEmpty_iso_ratSharpnessConvolutions`).

## Main declarations

* `CategoryTheory.Triangulated.PostnikovConvolution.PostnikovComplex`,
  `CategoryTheory.Triangulated.PostnikovConvolution.IsChainPostnikov`,
  `CategoryTheory.Triangulated.PostnikovConvolution.IsNegHomOrthogonal`,
  `CategoryTheory.Triangulated.PostnikovConvolution.PostnikovTower`,
  `CategoryTheory.Triangulated.PostnikovConvolution.IsPostnikovConvolution`.
* `CategoryTheory.Triangulated.PostnikovConvolution.subsingleton_shift_hom_of_forall_term`,
  `CategoryTheory.Triangulated.PostnikovConvolution.subsingleton_negShiftHom_of_orthogonal`,
  `CategoryTheory.Triangulated.PostnikovConvolution.exists_postnikovConvolution_of_le_one`,
  `CategoryTheory.Triangulated.PostnikovConvolution.exists_postnikovConvolution`.
* `CategoryTheory.Triangulated.PostnikovConvolution.exists_levelwiseIso_conv`,
  `CategoryTheory.Triangulated.PostnikovConvolution.nonempty_iso_conv_unique`,
  `CategoryTheory.Triangulated.PostnikovConvolution.nonempty_iso_conv_of_le_one`,
  `CategoryTheory.Triangulated.PostnikovConvolution.isPostnikovConvolution_mapFunctor`,
  `CategoryTheory.Triangulated.PostnikovConvolution.isNegHomOrthogonal_mapFunctor`,
  `CategoryTheory.Triangulated.PostnikovConvolution.nonempty_iso_map_conv_of_natIso`.
* `CategoryTheory.Triangulated.PostnikovConvolution.ratSingleObj`,
  `CategoryTheory.Triangulated.PostnikovConvolution.ratIdentityComplex`,
  `CategoryTheory.Triangulated.PostnikovConvolution.ratTwoStepComplex`,
  `CategoryTheory.Triangulated.PostnikovConvolution.ratSharpnessComplex`,
  `CategoryTheory.Triangulated.PostnikovConvolution.ratIdentityTower`,
  `CategoryTheory.Triangulated.PostnikovConvolution.ratSharpnessContractibleTower`,
  `CategoryTheory.Triangulated.PostnikovConvolution.ratSharpnessSplitTower`,
  `CategoryTheory.Triangulated.PostnikovConvolution.isEmpty_iso_ratSharpnessConvolutions`.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.Triangulated.PostnikovConvolution

open Category Limits Preadditive Pretriangulated ZeroObject

/-! ### 1. Finite Postnikov complexes and Postnikov convolution towers -/

/-- An `(n + 1)`-term sequence of composable morphisms
`term 0 ⟶[diff 0] term 1 ⟶[diff 1] ⋯ ⟶[diff (n - 1)] term n` in a category `C`. -/
structure PostnikovComplex (C : Type u) [Category.{v} C] (n : ℕ) : Type (max u v) where
  /-- The `(n + 1)` objects `X₀, X₁, …, Xₙ` of the sequence. -/
  term : Fin (n + 1) → C
  /-- The `n` transition morphisms `dᵢ : Xᵢ ⟶ X_{i+1}`. -/
  diff : (i : Fin n) → term i.castSucc ⟶ term i.succ

/-- Initial `n`-step truncation `X₀ ⟶ ⋯ ⟶ Xₙ` of an `(n + 1)`-step `PostnikovComplex`. -/
def PostnikovComplex.init {C : Type u} [Category.{v} C] {n : ℕ}
    (K : PostnikovComplex C (n + 1)) : PostnikovComplex C n where
  term i := K.term i.castSucc
  diff i := K.diff i.castSucc

@[scoped simp]
theorem PostnikovComplex.init_term {C : Type u} [Category.{v} C] {n : ℕ}
    (K : PostnikovComplex C (n + 1)) (i : Fin (n + 1)) :
    K.init.term i = K.term i.castSucc := rfl

@[scoped simp]
theorem PostnikovComplex.init_diff {C : Type u} [Category.{v} C] {n : ℕ}
    (K : PostnikovComplex C (n + 1)) (i : Fin n) :
    K.init.diff i = K.diff i.castSucc := rfl

/-- Image of a `PostnikovComplex` under any functor `F : C ⥤ D`. -/
def PostnikovComplex.mapFunctor {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) {n : ℕ} (K : PostnikovComplex C n) : PostnikovComplex D n where
  term i := F.obj (K.term i)
  diff i := F.map (K.diff i)

@[scoped simp]
theorem PostnikovComplex.mapFunctor_term {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {n : ℕ}
    (K : PostnikovComplex C n) (i : Fin (n + 1)) :
    (K.mapFunctor F).term i = F.obj (K.term i) := rfl

@[scoped simp]
theorem PostnikovComplex.mapFunctor_diff {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) {n : ℕ}
    (K : PostnikovComplex C n) (i : Fin n) :
    (K.mapFunctor F).diff i = F.map (K.diff i) := rfl

/-- Chain condition `dᵢ ≫ d_{i+1} = 0` for all adjacent morphisms of `K : PostnikovComplex C n`. -/
def IsChainPostnikov {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {n : ℕ} (K : PostnikovComplex C n) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    K.diff ⟨i, Nat.lt_of_succ_lt hi⟩ ≫ K.diff ⟨i + 1, hi⟩ = 0

/-- Definitional unfolding of `IsChainPostnikov`. -/
theorem isChainPostnikov_def {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {n : ℕ} (K : PostnikovComplex C n) :
    IsChainPostnikov K =
      ∀ (i : ℕ) (hi : i + 1 < n),
        K.diff ⟨i, Nat.lt_of_succ_lt hi⟩ ≫ K.diff ⟨i + 1, hi⟩ = 0 := rfl

/-- Truncating an `(n + 1)`-step chain complex to its initial `n` steps preserves
`IsChainPostnikov`. -/
theorem IsChainPostnikov.init {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (hK : IsChainPostnikov K) :
    IsChainPostnikov K.init :=
  fun i hi ↦ hK i (Nat.lt_succ_of_lt hi)

/-- Any zero-preserving functor `F : C ⥤ D` preserves `IsChainPostnikov`. -/
theorem IsChainPostnikov.mapFunctor {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {n : ℕ} {K : PostnikovComplex C n}
    (hK : IsChainPostnikov K) :
    IsChainPostnikov (K.mapFunctor F) := fun i hi ↦
  (F.map_comp (K.diff ⟨i, Nat.lt_of_succ_lt hi⟩) (K.diff ⟨i + 1, hi⟩)).symm.trans
    ((congrArg F.map (hK i hi)).trans (F.map_zero _ _))

/-- Orlov's negative-shift morphism orthogonality condition on `K : PostnikovComplex C n`:
for all indices `i < j` and all negative shifts `m < 0`, `K.term i ⟶ (K.term j)⟦m⟧` is a
subsingleton. -/
def IsNegHomOrthogonal {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} (K : PostnikovComplex C n) : Prop :=
  ∀ ⦃i j : Fin (n + 1)⦄, i < j → ∀ ⦃m : ℤ⦄, m < 0 → Subsingleton (K.term i ⟶ (K.term j)⟦m⟧)

/-- Definitional unfolding of `IsNegHomOrthogonal`. -/
theorem isNegHomOrthogonal_def {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} (K : PostnikovComplex C n) :
    IsNegHomOrthogonal K =
      ∀ ⦃i j : Fin (n + 1)⦄, i < j → ∀ ⦃m : ℤ⦄, m < 0 →
        Subsingleton (K.term i ⟶ (K.term j)⟦m⟧) := rfl

/-- Initial truncation preserves `IsNegHomOrthogonal`. -/
theorem IsNegHomOrthogonal.init {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (hK : IsNegHomOrthogonal K) :
    IsNegHomOrthogonal K.init :=
  fun _ _ hij _ hm ↦ hK (Fin.castSucc_lt_castSucc_iff.mpr hij) hm

/-- Candidate iterated Postnikov tower over `K : PostnikovComplex C n`, consisting of partial
convolutions `conv 0, …, conv n`, mutually inverse base comparison morphisms `X₀ ⇄ conv 0`, and
step triangle morphisms `conv i ⟶ X_{i+1} ⟶ conv (i + 1) ⟶ (conv i)⟦1⟧`. -/
structure PostnikovTower {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} (K : PostnikovComplex C n) : Type (max u v) where
  /-- The partial convolution objects `T₀, T₁, …, Tₙ`. -/
  conv : Fin (n + 1) → C
  /-- Forward base comparison morphism `X₀ ⟶ T₀`. -/
  baseHom : K.term 0 ⟶ conv 0
  /-- Inverse base comparison morphism `T₀ ⟶ X₀`. -/
  baseInv : conv 0 ⟶ K.term 0
  /-- First morphism `jᵢ : Tᵢ ⟶ X_{i+1}` of the `i`-th step triangle. -/
  stepMor₁ : (i : Fin n) → conv i.castSucc ⟶ K.term i.succ
  /-- Second morphism `pᵢ : X_{i+1} ⟶ T_{i+1}` of the `i`-th step triangle. -/
  stepMor₂ : (i : Fin n) → K.term i.succ ⟶ conv i.succ
  /-- Connecting morphism `qᵢ : T_{i+1} ⟶ Tᵢ⟦1⟧` of the `i`-th step triangle. -/
  stepMor₃ : (i : Fin n) → conv i.succ ⟶ (conv i.castSucc)⟦(1 : ℤ)⟧

/-- The `i`-th step triangle `Tᵢ ⟶ X_{i+1} ⟶ T_{i+1} ⟶ Tᵢ⟦1⟧` of a `PostnikovTower`. -/
def PostnikovTower.stepTriangle {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) : Triangle C :=
  Triangle.mk (T.stepMor₁ i) (T.stepMor₂ i) (T.stepMor₃ i)

@[scoped simp]
theorem PostnikovTower.stepTriangle_obj₁ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) :
    (T.stepTriangle i).obj₁ = T.conv i.castSucc := rfl

@[scoped simp]
theorem PostnikovTower.stepTriangle_obj₂ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) :
    (T.stepTriangle i).obj₂ = K.term i.succ := rfl

@[scoped simp]
theorem PostnikovTower.stepTriangle_obj₃ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) :
    (T.stepTriangle i).obj₃ = T.conv i.succ := rfl

@[scoped simp]
theorem PostnikovTower.stepTriangle_mor₁ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) :
    (T.stepTriangle i).mor₁ = T.stepMor₁ i := rfl

@[scoped simp]
theorem PostnikovTower.stepTriangle_mor₂ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) :
    (T.stepTriangle i).mor₂ = T.stepMor₂ i := rfl

@[scoped simp]
theorem PostnikovTower.stepTriangle_mor₃ {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) (i : Fin n) :
    (T.stepTriangle i).mor₃ = T.stepMor₃ i := rfl

/-- Total Kawamata–Orlov convolution object `T.conv (Fin.last n)` at the top of `T`. -/
def PostnikovTower.totalConv {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) : C :=
  T.conv (Fin.last n)

@[scoped simp]
theorem PostnikovTower.totalConv_eq {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) :
    T.totalConv = T.conv (Fin.last n) := rfl

/-- Initial `n`-step truncation of an `(n + 1)`-step `PostnikovTower`. -/
def PostnikovTower.init {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T : PostnikovTower K) :
    PostnikovTower K.init where
  conv i := T.conv i.castSucc
  baseHom := T.baseHom
  baseInv := T.baseInv
  stepMor₁ i := T.stepMor₁ i.castSucc
  stepMor₂ i := T.stepMor₂ i.castSucc
  stepMor₃ i := T.stepMor₃ i.castSucc

/-- Validity predicate for a Kawamata–Orlov Postnikov convolution tower `T` over `K` in a
pretriangulated category `C`:
1. `K` satisfies `IsChainPostnikov`;
2. `baseHom` and `baseInv` form mutually inverse isomorphisms `K.term 0 ≅ T.conv 0`;
3. `baseHom ≫ stepMor₁ 0 = diff 0` (when `0 < n`) and `stepMor₂ i ≫ stepMor₁ (i + 1) = diff (i + 1)`
   for all `i + 1 < n`;
4. every step triangle `T.stepTriangle i` is distinguished in `C`. -/
def IsPostnikovConvolution {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C]
    {n : ℕ} {K : PostnikovComplex C n} (T : PostnikovTower K) : Prop :=
  IsChainPostnikov K ∧
    (T.baseHom ≫ T.baseInv = 𝟙 (K.term 0) ∧ T.baseInv ≫ T.baseHom = 𝟙 (T.conv 0)) ∧
    (∀ h0 : 0 < n, T.baseHom ≫ T.stepMor₁ ⟨0, h0⟩ = K.diff ⟨0, h0⟩) ∧
    (∀ (i : ℕ) (hi : i + 1 < n),
      T.stepMor₂ ⟨i, Nat.lt_of_succ_lt hi⟩ ≫ T.stepMor₁ ⟨i + 1, hi⟩ = K.diff ⟨i + 1, hi⟩) ∧
    (∀ i : Fin n, T.stepTriangle i ∈ distTriang C)

/-- Bundled base isomorphism `K.term 0 ≅ T.conv 0` extracted from `IsPostnikovConvolution T`. -/
def IsPostnikovConvolution.baseIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C]
    {n : ℕ} {K : PostnikovComplex C n} {T : PostnikovTower K} (hT : IsPostnikovConvolution T) :
    K.term 0 ≅ T.conv 0 where
  hom := T.baseHom
  inv := T.baseInv
  hom_inv_id := hT.2.1.1
  inv_hom_id := hT.2.1.2

/-- Initial truncation of a valid `(n + 1)`-step Postnikov convolution tower is a valid `n`-step
Postnikov convolution tower over `K.init`. -/
theorem IsPostnikovConvolution.init {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} {T : PostnikovTower K}
    (hT : IsPostnikovConvolution T) :
    IsPostnikovConvolution T.init :=
  ⟨hT.1.init, hT.2.1,
    fun h0 ↦ hT.2.2.1 (Nat.lt_succ_of_lt h0),
    fun i hi ↦ hT.2.2.2.1 i (Nat.lt_succ_of_lt hi),
    fun i ↦ hT.2.2.2.2 i.castSucc⟩

/-! ### 2. Shifted-Hom vanishing and Kawamata–Orlov convolution existence -/

private lemma subsingleton_pos_shift_hom_of_neg {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {A B : C} {k : ℕ} (h : Subsingleton (A ⟶ B⟦-(k : ℤ)⟧)) :
    Subsingleton (A⟦(k : ℤ)⟧ ⟶ B) := by
  refine ⟨fun f g ↦ ?_⟩
  let u : A ⟶ (A⟦(k : ℤ)⟧)⟦-(k : ℤ)⟧ :=
    (shiftFunctorCompIsoId C (k : ℤ) (-(k : ℤ)) (add_neg_cancel (k : ℤ))).inv.app A
  have hu : u ≫ f⟦-(k : ℤ)⟧' = u ≫ g⟦-(k : ℤ)⟧' := h.elim _ _
  have hfg : f⟦-(k : ℤ)⟧' = g⟦-(k : ℤ)⟧' := (cancel_epi u).mp hu
  exact (shiftFunctor C (-(k : ℤ))).map_injective hfg

private lemma subsingleton_neg_shift_hom_of_pos {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {A B : C} {m : ℤ} (hm : m < 0)
    (h : ∀ k : ℕ, 1 ≤ k → Subsingleton (A⟦(k : ℤ)⟧ ⟶ B)) :
    Subsingleton (A ⟶ B⟦m⟧) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) :=
    ⟨(-m - 1).toNat, by omega⟩
  have hk : Subsingleton (A⟦((k + 1 : ℕ) : ℤ)⟧ ⟶ B) := h (k + 1) (Nat.le_add_left 1 k)
  refine ⟨fun f g ↦ ?_⟩
  let v : (B⟦-((k + 1 : ℕ) : ℤ)⟧)⟦((k + 1 : ℕ) : ℤ)⟧ ⟶ B :=
    (shiftFunctorCompIsoId C (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
      (neg_add_cancel ((k + 1 : ℕ) : ℤ))).hom.app B
  have hv : f⟦((k + 1 : ℕ) : ℤ)⟧' ≫ v = g⟦((k + 1 : ℕ) : ℤ)⟧' ≫ v := hk.elim _ _
  have hfg : f⟦((k + 1 : ℕ) : ℤ)⟧' = g⟦((k + 1 : ℕ) : ℤ)⟧' := (cancel_mono v).mp hv
  exact (shiftFunctor C ((k + 1 : ℕ) : ℤ)).map_injective hfg

private lemma subsingleton_shift_hom_of_distTriang {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {T₀ : Triangle C} (hT₀ : T₀ ∈ distTriang C) {Y : C} {k : ℕ}
    (h₂ : Subsingleton ((T₀.obj₂)⟦(k : ℤ)⟧ ⟶ Y))
    (h₁ : Subsingleton ((T₀.obj₁)⟦((k + 1 : ℕ) : ℤ)⟧ ⟶ Y)) :
    Subsingleton ((T₀.obj₃)⟦(k : ℤ)⟧ ⟶ Y) := by
  have hzero : ∀ f : (T₀.obj₃)⟦(k : ℤ)⟧ ⟶ Y, f = 0 := fun f ↦ by
    let Tk : Triangle C := (Triangle.shiftFunctor C (k : ℤ)).obj T₀
    have hTk : Tk ∈ distTriang C := Triangle.shift_distinguished T₀ hT₀ (k : ℤ)
    have hmf : Tk.mor₂ ≫ f = 0 := h₂.elim (Tk.mor₂ ≫ f) 0
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ Tk hTk f hmf
    let e : (T₀.obj₁)⟦((k + 1 : ℕ) : ℤ)⟧ ≅ ((T₀.obj₁)⟦(k : ℤ)⟧)⟦(1 : ℤ)⟧ :=
      (shiftFunctorAdd' C (k : ℤ) (1 : ℤ) ((k + 1 : ℕ) : ℤ) (by omega)).app T₀.obj₁
    have heg : e.hom ≫ g = 0 := h₁.elim (e.hom ≫ g) 0
    have hg : g = 0 := (IsIso.comp_left_eq_zero e.hom g).mp heg
    exact (congrArg (Tk.mor₃ ≫ ·) hg).trans comp_zero
  exact ⟨fun f₁ f₂ ↦ (hzero f₁).trans (hzero f₂).symm⟩

/-- **Inductive Postnikov Shifted-Hom Vanishing**: if `T : PostnikovTower K` is a valid Postnikov
convolution tower and an object `Y : C` satisfies `Subsingleton (K.term i ⟶ Y⟦m⟧)` for all indices
`i ≤ r` and all negative shifts `m < 0`, then `Subsingleton ((T.conv r)⟦(k : ℤ)⟧ ⟶ Y)` holds for
every `k ≥ 1`. -/
theorem subsingleton_shift_hom_of_forall_term {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {n : ℕ} {K : PostnikovComplex C n} {T : PostnikovTower K} (hT : IsPostnikovConvolution T)
    {Y : C} (r : Fin (n + 1))
    (hY : ∀ (i : Fin (n + 1)), i ≤ r → ∀ ⦃m : ℤ⦄, m < 0 → Subsingleton (K.term i ⟶ Y⟦m⟧))
    {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton ((T.conv r)⟦(k : ℤ)⟧ ⟶ Y) := by
  have aux : ∀ (rVal : ℕ) (hrLt : rVal < n + 1),
      (∀ (i : Fin (n + 1)), i ≤ ⟨rVal, hrLt⟩ →
        ∀ ⦃m : ℤ⦄, m < 0 → Subsingleton (K.term i ⟶ Y⟦m⟧)) →
      ∀ (k₀ : ℕ), 1 ≤ k₀ → Subsingleton ((T.conv ⟨rVal, hrLt⟩)⟦(k₀ : ℤ)⟧ ⟶ Y) := by
    intro rVal
    induction rVal with
    | zero =>
      intro hrLt hY₀ k₀ hk₀
      have h0 : Subsingleton ((K.term 0)⟦(k₀ : ℤ)⟧ ⟶ Y) :=
        subsingleton_pos_shift_hom_of_neg (hY₀ 0 (Fin.zero_le _) (by omega))
      let e0 : (K.term 0)⟦(k₀ : ℤ)⟧ ≅ (T.conv ⟨0, hrLt⟩)⟦(k₀ : ℤ)⟧ :=
        (shiftFunctor C (k₀ : ℤ)).mapIso hT.baseIso
      refine ⟨fun f₁ f₂ ↦ ?_⟩
      exact (cancel_epi e0.hom).mp (h0.elim (e0.hom ≫ f₁) (e0.hom ≫ f₂))
    | succ rVal ih =>
      intro hrLt hY₀ k₀ hk₀
      have hrn : rVal < n := Nat.lt_of_succ_lt_succ hrLt
      let idx : Fin n := ⟨rVal, hrn⟩
      have hstep : T.stepTriangle idx ∈ distTriang C := hT.2.2.2.2 idx
      have h₂ : Subsingleton ((K.term idx.succ)⟦(k₀ : ℤ)⟧ ⟶ Y) :=
        subsingleton_pos_shift_hom_of_neg (hY₀ idx.succ le_rfl (by omega))
      have h₁ : Subsingleton ((T.conv idx.castSucc)⟦((k₀ + 1 : ℕ) : ℤ)⟧ ⟶ Y) :=
        ih (Nat.lt_succ_of_lt hrn)
          (fun i hi m hm ↦ hY₀ i (le_trans hi (Fin.le_of_lt (Fin.castSucc_lt_succ (i := idx)))) hm)
          (k₀ + 1) (Nat.le_add_left 1 k₀)
      exact subsingleton_shift_hom_of_distTriang hstep h₂ h₁
  exact aux r.val r.isLt hY k hk

/-- Negative-shift `Hom` vanishing from partial convolutions `T.conv r` to later terms `K.term s`
(`r < s`) for any valid Postnikov convolution tower over a negative-shift orthogonal complex `K`. -/
theorem subsingleton_negShiftHom_of_orthogonal {C : Type u} [Category.{v} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
    [Pretriangulated C] {n : ℕ} {K : PostnikovComplex C n} {T : PostnikovTower K}
    (hT : IsPostnikovConvolution T) (hOrth : IsNegHomOrthogonal K)
    {r s : Fin (n + 1)} (hrs : r < s) {m : ℤ} (hm : m < 0) :
    Subsingleton (T.conv r ⟶ (K.term s)⟦m⟧) :=
  subsingleton_neg_shift_hom_of_pos hm fun _ hk ↦
    subsingleton_shift_hom_of_forall_term hT r
      (fun _ hi _ hm' ↦ hOrth (lt_of_le_of_lt hi hrs) hm') hk

private def extendConvIsoCast {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (r₀ : Fin (n + 1)) :
    Fin.lastCases W T₀.conv r₀.castSucc ≅ T₀.conv r₀ :=
  eqToIso (Fin.lastCases_castSucc r₀)

private def extendConvIsoTop {C : Type u} [Category.{v} C]
    {n : ℕ} (conv₀ : Fin (n + 1) → C) (W : C) :
    Fin.lastCases W conv₀ (Fin.last (n + 1)) ≅ W :=
  eqToIso Fin.lastCases_last

/-- Extending an `n`-step `PostnikovTower` `T₀ : PostnikovTower K.init` by one final cocone step
`T₀.conv (Fin.last n) ⟶[j] K.term (Fin.last n).succ ⟶[p] W ⟶[q] ⋯`. -/
private def extendPostnikovTower {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W)
    (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) :
    PostnikovTower K :=
  let convFn : Fin (n + 2) → C := Fin.lastCases W T₀.conv
  let eCast := extendConvIsoCast T₀ W
  let eTop := extendConvIsoTop T₀.conv W
  { conv := convFn
    baseHom := T₀.baseHom ≫ (eCast 0).inv
    baseInv := (eCast 0).hom ≫ T₀.baseInv
    stepMor₁ := fun i ↦
      Fin.lastCases (motive := fun i ↦ convFn i.castSucc ⟶ K.term i.succ)
        ((eCast (Fin.last n)).hom ≫ j)
        (fun i₀ ↦ (eCast i₀.castSucc).hom ≫ T₀.stepMor₁ i₀) i
    stepMor₂ := fun i ↦
      Fin.lastCases (motive := fun i ↦ K.term i.succ ⟶ convFn i.succ)
        (p ≫ eTop.inv)
        (fun i₀ ↦ T₀.stepMor₂ i₀ ≫ (eCast i₀.succ).inv) i
    stepMor₃ := fun i ↦
      Fin.lastCases (motive := fun i ↦ convFn i.succ ⟶ (convFn i.castSucc)⟦(1 : ℤ)⟧)
        (eTop.hom ≫ q ≫ ((eCast (Fin.last n)).inv)⟦(1 : ℤ)⟧')
        (fun i₀ ↦ (eCast i₀.succ).hom ≫ T₀.stepMor₃ i₀ ≫
          ((eCast i₀.castSucc).inv)⟦(1 : ℤ)⟧') i }

private lemma extendPostnikovTower_stepMor₁_last {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W) (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) :
    (extendPostnikovTower T₀ W j p q).stepMor₁ (Fin.last n) =
      (extendConvIsoCast T₀ W (Fin.last n)).hom ≫ j := by
  dsimp only [extendPostnikovTower]
  exact Fin.lastCases_last

private lemma extendPostnikovTower_stepMor₁_castSucc {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W) (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) (i₀ : Fin n) :
    (extendPostnikovTower T₀ W j p q).stepMor₁ i₀.castSucc =
      (extendConvIsoCast T₀ W i₀.castSucc).hom ≫ T₀.stepMor₁ i₀ := by
  dsimp only [extendPostnikovTower]
  exact Fin.lastCases_castSucc i₀

private lemma extendPostnikovTower_stepMor₂_last {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W) (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) :
    (extendPostnikovTower T₀ W j p q).stepMor₂ (Fin.last n) =
      p ≫ (extendConvIsoTop T₀.conv W).inv := by
  dsimp only [extendPostnikovTower]
  exact Fin.lastCases_last

private lemma extendPostnikovTower_stepMor₂_castSucc {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W) (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) (i₀ : Fin n) :
    (extendPostnikovTower T₀ W j p q).stepMor₂ i₀.castSucc =
      T₀.stepMor₂ i₀ ≫ (extendConvIsoCast T₀ W i₀.succ).inv := by
  dsimp only [extendPostnikovTower]
  exact Fin.lastCases_castSucc i₀

private lemma extendPostnikovTower_stepMor₃_last {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W) (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) :
    (extendPostnikovTower T₀ W j p q).stepMor₃ (Fin.last n) =
      (extendConvIsoTop T₀.conv W).hom ≫ q ≫
        ((extendConvIsoCast T₀ W (Fin.last n)).inv)⟦(1 : ℤ)⟧' := by
  dsimp only [extendPostnikovTower]
  exact Fin.lastCases_last

private lemma extendPostnikovTower_stepMor₃_castSucc {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {n : ℕ} {K : PostnikovComplex C (n + 1)} (T₀ : PostnikovTower K.init)
    (W : C) (j : T₀.conv (Fin.last n) ⟶ K.term (Fin.last n).succ)
    (p : K.term (Fin.last n).succ ⟶ W) (q : W ⟶ (T₀.conv (Fin.last n))⟦(1 : ℤ)⟧) (i₀ : Fin n) :
    (extendPostnikovTower T₀ W j p q).stepMor₃ i₀.castSucc =
      (extendConvIsoCast T₀ W i₀.succ).hom ≫ T₀.stepMor₃ i₀ ≫
        ((extendConvIsoCast T₀ W i₀.castSucc).inv)⟦(1 : ℤ)⟧' := by
  dsimp only [extendPostnikovTower]
  exact Fin.lastCases_castSucc i₀

private lemma comp_inv_hom_mid {C : Type u} [Category.{v} C]
    {X Y Z W : C} (f : X ⟶ Y) (e : Z ≅ Y) (g : Y ⟶ W) :
    (f ≫ e.inv) ≫ (e.hom ≫ g) = f ≫ g := by
  rw [assoc, Iso.inv_hom_id_assoc]

private lemma comp_inv_hom_eq_id_comp {C : Type u} [Category.{v} C]
    {X Y Z : C} (f : X ⟶ Y) (e : Z ≅ Y) :
    (f ≫ e.inv) ≫ e.hom = 𝟙 X ≫ f := by
  rw [assoc, e.inv_hom_id, comp_id, id_comp]

private lemma comp_shift_inv_hom_cancel {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z⟦(1 : ℤ)⟧) (e : W ≅ Z) :
    (f ≫ g ≫ (e.inv)⟦(1 : ℤ)⟧') ≫ (e.hom)⟦(1 : ℤ)⟧' = f ≫ g := by
  rw [assoc, assoc, ← Functor.map_comp, e.inv_hom_id, Functor.map_id, comp_id]

/-- **Unconditional 0- and 1-Step Postnikov Convolution Existence**: every `PostnikovComplex C n`
of length `n ≤ 1` admits a valid Postnikov convolution tower in any pretriangulated category `C`
(without any `Hom`-vanishing hypothesis). -/
theorem exists_postnikovConvolution_of_le_one {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {n : ℕ} (K : PostnikovComplex C n) (hn : n ≤ 1) :
    ∃ T : PostnikovTower K, IsPostnikovConvolution T := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine ⟨{
      conv := fun _ ↦ K.term 0
      baseHom := 𝟙 (K.term 0)
      baseInv := 𝟙 (K.term 0)
      stepMor₁ := fun i ↦ Fin.elim0 i
      stepMor₂ := fun i ↦ Fin.elim0 i
      stepMor₃ := fun i ↦ Fin.elim0 i }, ?_⟩
    exact ⟨fun _ hi ↦ absurd hi (by omega), ⟨comp_id _, comp_id _⟩,
      fun h0 ↦ absurd h0 (by omega), fun _ hi ↦ absurd hi (by omega), fun i ↦ Fin.elim0 i⟩
  · obtain ⟨W, p, q, hTri⟩ := distinguished_cocone_triangle (K.diff 0)
    refine ⟨{
      conv := fun r ↦ if r.val = 0 then K.term 0 else W
      baseHom := 𝟙 (K.term 0)
      baseInv := 𝟙 (K.term 0)
      stepMor₁ := fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        exact K.diff 0
      stepMor₂ := fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        exact p
      stepMor₃ := fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        exact q }, ?_⟩
    refine ⟨fun _ hi ↦ absurd hi (by omega), ⟨comp_id _, comp_id _⟩, ?_,
      fun _ hi ↦ absurd hi (by omega), ?_⟩
    · intro _
      exact id_comp (K.diff 0)
    · intro i
      obtain rfl : i = 0 := Fin.eq_zero i
      exact hTri

/-- **Kawamata–Orlov–Huybrechts Postnikov Convolution Existence Theorem** (Orlov 1997, Lemma 2.6;
Kawamata 2002, Lemma 4.2; Huybrechts 2006, Lemma 2.45): in any pretriangulated category `C`, every
chain complex `K : PostnikovComplex C n` satisfying `IsNegHomOrthogonal K` admits a Postnikov
convolution tower `T : PostnikovTower K` with `IsPostnikovConvolution T`. -/
theorem exists_postnikovConvolution {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {n : ℕ} (K : PostnikovComplex C n) (hChain : IsChainPostnikov K)
    (hOrth : IsNegHomOrthogonal K) :
    ∃ T : PostnikovTower K, IsPostnikovConvolution T := by
  induction n with
  | zero =>
    exact exists_postnikovConvolution_of_le_one K (Nat.zero_le 1)
  | succ n ih =>
    obtain ⟨T₀, hT₀⟩ := ih K.init hChain.init hOrth.init
    rcases n with _ | m
    · let d₀ : K.init.term 0 ⟶ K.term (Fin.succ 0) := K.diff 0
      obtain ⟨W, p, q, hTri⟩ := distinguished_cocone_triangle (T₀.baseInv ≫ d₀)
      refine ⟨{
        conv := fun r ↦ if r.val = 0 then T₀.conv 0 else W
        baseHom := T₀.baseHom
        baseInv := T₀.baseInv
        stepMor₁ := fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i
          exact T₀.baseInv ≫ d₀
        stepMor₂ := fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i
          exact p
        stepMor₃ := fun i ↦ by
          obtain rfl : i = 0 := Fin.eq_zero i
          exact q }, ?_⟩
      refine ⟨hChain, hT₀.2.1, ?_, fun _ hi ↦ absurd hi (by omega), ?_⟩
      · intro _
        change T₀.baseHom ≫ T₀.baseInv ≫ d₀ = d₀
        rw [← assoc, hT₀.2.1.1, id_comp]
      · intro i
        obtain rfl : i = 0 := Fin.eq_zero i
        exact hTri
    · let dLast : K.init.term (Fin.last (m + 1)) ⟶ K.term (Fin.last (m + 2)) :=
        K.diff (Fin.last (m + 1))
      have hPrevTri : T₀.stepTriangle (Fin.last m) ∈ distTriang C := hT₀.2.2.2.2 (Fin.last m)
      have hCompZero : T₀.stepMor₁ (Fin.last m) ≫ dLast = 0 := by
        rcases m with _ | m'
        · have hBase : T₀.baseHom ≫ T₀.stepMor₁ 0 = K.init.diff 0 := hT₀.2.2.1 Nat.zero_lt_one
          have hStep₀ : T₀.stepMor₁ 0 = T₀.baseInv ≫ K.init.diff 0 := by
            rw [← hBase, ← assoc, hT₀.2.1.2, id_comp]
          have hChain₀ : K.init.diff 0 ≫ dLast = 0 := hChain 0 (Nat.lt_succ_self 1)
          change T₀.stepMor₁ 0 ≫ dLast = 0
          rw [hStep₀, assoc, hChain₀, comp_zero]
        · let prevIdx : Fin (m' + 2) := ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m')⟩
          have hStepPrev :
              T₀.stepMor₂ prevIdx ≫ T₀.stepMor₁ (Fin.last (m' + 1)) =
                K.init.diff (Fin.last (m' + 1)) :=
            hT₀.2.2.2.1 m' (Nat.lt_succ_self (m' + 1))
          have hPre :
              T₀.stepMor₂ prevIdx ≫ (T₀.stepMor₁ (Fin.last (m' + 1)) ≫ dLast) = 0 := by
            rw [← assoc, hStepPrev]
            exact hChain (m' + 1) (Nat.lt_succ_self (m' + 2))
          have hSubPrev : T₀.stepTriangle prevIdx ∈ distTriang C := hT₀.2.2.2.2 prevIdx
          obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hSubPrev _ hPre
          have hSubShift :
              Subsingleton ((T₀.conv prevIdx.castSucc)⟦((1 : ℕ) : ℤ)⟧ ⟶
                K.term (Fin.last (m' + 3))) :=
            subsingleton_shift_hom_of_forall_term hT₀ prevIdx.castSucc
              (fun i _ m₀ hm₀ ↦ hOrth (Fin.castSucc_lt_last i) hm₀) le_rfl
          have hg0 : g = 0 := hSubShift.elim g 0
          exact hg.trans ((congrArg (_ ≫ ·) hg0).trans comp_zero)
      obtain ⟨jLastRaw, hjLastRaw⟩ := Triangle.yoneda_exact₂ _ hPrevTri dLast hCompZero
      let jLast : T₀.conv (Fin.last (m + 1)) ⟶ K.term (Fin.last (m + 1)).succ := jLastRaw
      have hjLast : T₀.stepMor₂ (Fin.last m) ≫ jLast = dLast := hjLastRaw.symm
      obtain ⟨W, pLast, qLast, hTriLast⟩ := distinguished_cocone_triangle jLast
      let convFn : Fin (m + 3) → C := Fin.lastCases W T₀.conv
      let eCast := extendConvIsoCast T₀ W
      let eTop := extendConvIsoTop T₀.conv W
      let T : PostnikovTower K := extendPostnikovTower T₀ W jLast pLast qLast
      refine ⟨T, hChain, ?_, ?_, ?_, ?_⟩
      · constructor
        · exact (comp_inv_hom_mid T₀.baseHom (eCast 0) T₀.baseInv).trans hT₀.2.1.1
        · change ((eCast 0).hom ≫ T₀.baseInv) ≫ (T₀.baseHom ≫ (eCast 0).inv) =
            𝟙 (convFn (0 : Fin (m + 2)).castSucc)
          rw [assoc, ← assoc T₀.baseInv, hT₀.2.1.2, id_comp, Iso.hom_inv_id]
      · intro h0
        have h₁ := extendPostnikovTower_stepMor₁_castSucc T₀ W jLast pLast qLast 0
        exact (congrArg (T.baseHom ≫ ·) h₁).trans
          ((comp_inv_hom_mid T₀.baseHom (eCast 0) (T₀.stepMor₁ 0)).trans
            (hT₀.2.2.1 (Nat.succ_pos m)))
      · intro i hi
        by_cases him : i < m
        · have hi' : i + 1 < m + 1 := Nat.succ_lt_succ him
          let a₀ : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt hi'⟩
          let b₀ : Fin (m + 1) := ⟨i + 1, hi'⟩
          have h₂ := extendPostnikovTower_stepMor₂_castSucc T₀ W jLast pLast qLast a₀
          have h₁ := extendPostnikovTower_stepMor₁_castSucc T₀ W jLast pLast qLast b₀
          exact (congrArg₂ CategoryStruct.comp h₂ h₁).trans
            ((comp_inv_hom_mid (T₀.stepMor₂ a₀) (eCast a₀.succ) (T₀.stepMor₁ b₀)).trans
              (hT₀.2.2.2.1 i hi'))
        · have him_eq : i = m := by omega
          subst i
          have h₂ := extendPostnikovTower_stepMor₂_castSucc T₀ W jLast pLast qLast (Fin.last m)
          have h₁ := extendPostnikovTower_stepMor₁_last T₀ W jLast pLast qLast
          exact (congrArg₂ CategoryStruct.comp h₂ h₁).trans
            ((comp_inv_hom_mid (T₀.stepMor₂ (Fin.last m)) (eCast (Fin.last (m + 1))) jLast).trans
              hjLast)
      · intro idx
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) idx
        · have hIsoLast :
              T.stepTriangle (Fin.last (m + 1)) ≅ Triangle.mk jLast pLast qLast := by
            refine Triangle.isoMk _ _ (eCast (Fin.last (m + 1))) (Iso.refl _) eTop ?_ ?_ ?_
            · exact (comp_id _).trans
                (extendPostnikovTower_stepMor₁_last T₀ W jLast pLast qLast)
            · exact (congrArg (· ≫ eTop.hom)
                (extendPostnikovTower_stepMor₂_last T₀ W jLast pLast qLast)).trans
                (comp_inv_hom_eq_id_comp pLast eTop)
            · exact (congrArg (· ≫ ((eCast (Fin.last (m + 1))).hom)⟦(1 : ℤ)⟧')
                (extendPostnikovTower_stepMor₃_last T₀ W jLast pLast qLast)).trans
                (comp_shift_inv_hom_cancel eTop.hom qLast (eCast (Fin.last (m + 1))))
          exact isomorphic_distinguished _ hTriLast _ hIsoLast
        · have hIsoCast :
              T.stepTriangle i₀.castSucc ≅ T₀.stepTriangle i₀ := by
            refine Triangle.isoMk _ _ (eCast i₀.castSucc) (Iso.refl _) (eCast i₀.succ) ?_ ?_ ?_
            · exact (comp_id _).trans
                (extendPostnikovTower_stepMor₁_castSucc T₀ W jLast pLast qLast i₀)
            · exact (congrArg (· ≫ (eCast i₀.succ).hom)
                (extendPostnikovTower_stepMor₂_castSucc T₀ W jLast pLast qLast i₀)).trans
                (comp_inv_hom_eq_id_comp (T₀.stepMor₂ i₀) (eCast i₀.succ))
            · exact (congrArg (· ≫ ((eCast i₀.castSucc).hom)⟦(1 : ℤ)⟧')
                (extendPostnikovTower_stepMor₃_castSucc T₀ W jLast pLast qLast i₀)).trans
                (comp_shift_inv_hom_cancel (eCast i₀.succ).hom (T₀.stepMor₃ i₀)
                  (eCast i₀.castSucc))
          exact isomorphic_distinguished _ (hT₀.2.2.2.2 i₀) _ hIsoCast

/-! ### 3. Functorial isomorphism uniqueness and triangulated transport -/

/-- **Olander–Orlov Levelwise Isomorphism Lifting for Postnikov Convolutions** (Orlov 1997,
Lemma 2.6; Huybrechts 2006, Lemma 2.45; Olander 2024, Lemma 2): given Postnikov convolution towers
`T₁ : PostnikovTower K₁` and `T₂ : PostnikovTower K₂` where `K₂` satisfies `IsNegHomOrthogonal K₂`,
any family of object isomorphisms `φ : ∀ i, K₁.term i ≅ K₂.term i` commuting with the differentials
lifts to a family of partial-convolution isomorphisms `e : ∀ r, T₁.conv r ≅ T₂.conv r` compatible
with the base and step morphisms. -/
theorem exists_levelwiseIso_conv {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {n : ℕ} {K₁ K₂ : PostnikovComplex C n} {T₁ : PostnikovTower K₁} {T₂ : PostnikovTower K₂}
    (hT₁ : IsPostnikovConvolution T₁) (hT₂ : IsPostnikovConvolution T₂)
    (hOrth₂ : IsNegHomOrthogonal K₂)
    (φ : ∀ i : Fin (n + 1), K₁.term i ≅ K₂.term i)
    (hφ : ∀ i : Fin n, (φ i.castSucc).hom ≫ K₂.diff i = K₁.diff i ≫ (φ i.succ).hom) :
    ∃ e : ∀ r : Fin (n + 1), T₁.conv r ≅ T₂.conv r,
      T₁.baseHom ≫ (e 0).hom = (φ 0).hom ≫ T₂.baseHom ∧
        ∀ i : Fin n, T₁.stepMor₂ i ≫ (e i.succ).hom = (φ i.succ).hom ≫ T₂.stepMor₂ i := by
  induction n with
  | zero =>
    let e0 : T₁.conv 0 ≅ T₂.conv 0 := hT₁.baseIso.symm ≪≫ φ 0 ≪≫ hT₂.baseIso
    refine ⟨fun r ↦ (Fin.eq_zero r) ▸ e0, ?_, fun i ↦ Fin.elim0 i⟩
    dsimp [e0, IsPostnikovConvolution.baseIso]
    rw [← assoc, hT₁.2.1.1, id_comp]
  | succ n ih =>
    obtain ⟨e₀, heBase, heStep⟩ :=
      ih hT₁.init hT₂.init hOrth₂.init (fun i ↦ φ i.castSucc) (fun i ↦ hφ i.castSucc)
    dsimp only [PostnikovTower.init, PostnikovComplex.init] at e₀ heBase heStep
    have hCommLast :
        T₁.stepMor₁ (Fin.last n) ≫ (φ (Fin.last n).succ).hom =
          (e₀ (Fin.last n)).hom ≫ T₂.stepMor₁ (Fin.last n) := by
      rcases n with _ | m
      · have h₁ : T₁.baseHom ≫ T₁.stepMor₁ 0 = K₁.diff 0 := hT₁.2.2.1 Nat.zero_lt_one
        have h₂ : T₂.baseHom ≫ T₂.stepMor₁ 0 = K₂.diff 0 := hT₂.2.2.1 Nat.zero_lt_one
        have he0 : T₁.baseHom ≫ (e₀ 0).hom = (φ 0).hom ≫ T₂.baseHom := heBase
        apply (cancel_epi hT₁.baseIso.hom).mp
        change T₁.baseHom ≫ T₁.stepMor₁ 0 ≫ (φ 1).hom =
          T₁.baseHom ≫ (e₀ 0).hom ≫ T₂.stepMor₁ 0
        rw [← assoc, h₁, ← assoc, he0, assoc, h₂]
        exact (hφ 0).symm
      · let prevIdx : Fin (m + 2) := ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
        let diffMor : T₁.conv (Fin.last (m + 1)).castSucc ⟶ K₂.term (Fin.last (m + 1)).succ :=
          T₁.stepMor₁ (Fin.last (m + 1)) ≫ (φ (Fin.last (m + 1)).succ).hom -
            (e₀ (Fin.last (m + 1))).hom ≫ T₂.stepMor₁ (Fin.last (m + 1))
        have hPreZero : T₁.stepMor₂ prevIdx ≫ diffMor = 0 := by
          have hStep₁ : T₁.stepMor₂ prevIdx ≫ T₁.stepMor₁ (Fin.last (m + 1)) =
              K₁.diff (Fin.last (m + 1)) := hT₁.2.2.2.1 m (Nat.lt_succ_self (m + 1))
          have hStep₂ : T₂.stepMor₂ prevIdx ≫ T₂.stepMor₁ (Fin.last (m + 1)) =
              K₂.diff (Fin.last (m + 1)) := hT₂.2.2.2.1 m (Nat.lt_succ_self (m + 1))
          dsimp only [diffMor]
          rw [comp_sub, ← assoc, hStep₁]
          have hStepM :
              T₁.stepMor₂ prevIdx ≫ (e₀ (Fin.last (m + 1))).hom =
                (φ (Fin.last (m + 1)).castSucc).hom ≫ T₂.stepMor₂ prevIdx :=
            heStep (Fin.last m)
          rw [← assoc, hStepM, assoc, hStep₂, ← hφ (Fin.last (m + 1)), sub_self]
        have hPrevDist : T₁.stepTriangle prevIdx ∈ distTriang C := hT₁.2.2.2.2 prevIdx
        obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hPrevDist diffMor hPreZero
        have hSubTarget :
            ∀ (i : Fin (m + 2)), i ≤ prevIdx → ∀ ⦃m₀ : ℤ⦄, m₀ < 0 →
              Subsingleton (K₁.init.term i ⟶ (K₂.term (Fin.last (m + 1)).succ)⟦m₀⟧) := by
          intro i _ m₀ hm₀
          have hSub₂ :
              Subsingleton (K₂.term i.castSucc ⟶ (K₂.term (Fin.last (m + 1)).succ)⟦m₀⟧) :=
            hOrth₂ (Fin.lt_def.mpr i.isLt) hm₀
          refine ⟨fun u₁ u₂ ↦ ?_⟩
          exact (cancel_epi (φ i.castSucc).inv).mp
            (hSub₂.elim ((φ i.castSucc).inv ≫ u₁) ((φ i.castSucc).inv ≫ u₂))
        have hSubShift :
            Subsingleton ((T₁.init.conv prevIdx)⟦((1 : ℕ) : ℤ)⟧ ⟶
              K₂.term (Fin.last (m + 1)).succ) :=
          subsingleton_shift_hom_of_forall_term hT₁.init prevIdx hSubTarget le_rfl
        have hg0 : g = 0 := hSubShift.elim g 0
        have hDiffZero : diffMor = 0 :=
          hg.trans ((congrArg (_ ≫ ·) hg0).trans comp_zero)
        dsimp only [diffMor] at hDiffZero
        exact sub_eq_zero.mp hDiffZero
    let triIso : T₁.stepTriangle (Fin.last n) ≅ T₂.stepTriangle (Fin.last n) :=
      isoTriangleOfIso₁₂ (T₁.stepTriangle (Fin.last n)) (T₂.stepTriangle (Fin.last n))
        (hT₁.2.2.2.2 (Fin.last n)) (hT₂.2.2.2.2 (Fin.last n))
        (e₀ (Fin.last n)) (φ (Fin.last n).succ) hCommLast
    let eLast : T₁.conv (Fin.last (n + 1)) ≅ T₂.conv (Fin.last (n + 1)) :=
      Triangle.π₃.mapIso triIso
    let eFn (r : Fin (n + 2)) : T₁.conv r ≅ T₂.conv r :=
      Fin.lastCases (motive := fun r ↦ T₁.conv r ≅ T₂.conv r) eLast e₀ r
    have heFnCast (r₀ : Fin (n + 1)) : eFn r₀.castSucc = e₀ r₀ :=
      Fin.lastCases_castSucc r₀
    have heFnLast : eFn (Fin.last (n + 1)) = eLast :=
      Fin.lastCases_last
    refine ⟨eFn, ?_, ?_⟩
    · change T₁.baseHom ≫ (eFn (0 : Fin (n + 1)).castSucc).hom =
        (φ (0 : Fin (n + 1)).castSucc).hom ≫ T₂.baseHom
      rw [heFnCast 0]
      exact heBase
    · intro i
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · have hcomm₂ : T₁.stepMor₂ (Fin.last n) ≫ eLast.hom =
            triIso.hom.hom₂ ≫ T₂.stepMor₂ (Fin.last n) := triIso.hom.comm₂
        have hhom₂ : triIso.hom.hom₂ = (φ (Fin.last n).succ).hom :=
          isoTriangleOfIso₁₂_hom_hom₂ _ _ _ _ _ _ hCommLast
        change T₁.stepMor₂ (Fin.last n) ≫ (eFn (Fin.last (n + 1))).hom =
          (φ (Fin.last n).succ).hom ≫ T₂.stepMor₂ (Fin.last n)
        rw [heFnLast, hcomm₂, hhom₂]
        rfl
      · change T₁.stepMor₂ i₀.castSucc ≫ (eFn i₀.succ.castSucc).hom =
          (φ i₀.succ.castSucc).hom ≫ T₂.stepMor₂ i₀.castSucc
        rw [heFnCast i₀.succ]
        exact heStep i₀

/-- **Uniqueness of Kawamata–Orlov Postnikov Convolutions up to Isomorphism**: if `K` satisfies
`IsNegHomOrthogonal K`, any two valid Postnikov convolution towers `T₁, T₂ : PostnikovTower K` have
isomorphic total convolutions `Nonempty (T₁.totalConv ≅ T₂.totalConv)`. -/
theorem nonempty_iso_conv_unique {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {n : ℕ} {K : PostnikovComplex C n} {T₁ T₂ : PostnikovTower K}
    (hT₁ : IsPostnikovConvolution T₁) (hT₂ : IsPostnikovConvolution T₂)
    (hOrth : IsNegHomOrthogonal K) :
    Nonempty (T₁.totalConv ≅ T₂.totalConv) := by
  obtain ⟨e, -, -⟩ :=
    exists_levelwiseIso_conv hT₁ hT₂ hOrth (fun i ↦ Iso.refl (K.term i))
      (fun i ↦ (id_comp (K.diff i)).trans (comp_id (K.diff i)).symm)
  exact ⟨e (Fin.last n)⟩

/-- Unconditional isomorphism uniqueness of Postnikov convolutions for complexes of length `n ≤ 1`
(mapping cones of single morphisms). -/
theorem nonempty_iso_conv_of_le_one {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {n : ℕ} {K : PostnikovComplex C n} {T₁ T₂ : PostnikovTower K}
    (hT₁ : IsPostnikovConvolution T₁) (hT₂ : IsPostnikovConvolution T₂) (hn : n ≤ 1) :
    Nonempty (T₁.totalConv ≅ T₂.totalConv) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact ⟨hT₁.baseIso.symm ≪≫ hT₂.baseIso⟩
  · have hComm : T₁.stepMor₁ 0 ≫ (Iso.refl (K.term (0 : Fin 1).succ)).hom =
        (hT₁.baseIso.symm ≪≫ hT₂.baseIso).hom ≫ T₂.stepMor₁ 0 := by
      have h₁ : T₁.baseHom ≫ T₁.stepMor₁ 0 = K.diff 0 := hT₁.2.2.1 Nat.zero_lt_one
      have h₂ : T₂.baseHom ≫ T₂.stepMor₁ 0 = K.diff 0 := hT₂.2.2.1 Nat.zero_lt_one
      dsimp only [Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, IsPostnikovConvolution.baseIso]
      rw [comp_id, assoc, h₂]
      apply (cancel_epi hT₁.baseIso.hom).mp
      change T₁.baseHom ≫ T₁.stepMor₁ 0 = T₁.baseHom ≫ T₁.baseInv ≫ K.diff 0
      rw [h₁, ← assoc, hT₁.2.1.1, id_comp]
    let triIso := isoTriangleOfIso₁₂ (T₁.stepTriangle 0) (T₂.stepTriangle 0)
      (hT₁.2.2.2.2 0) (hT₂.2.2.2.2 0) (hT₁.baseIso.symm ≪≫ hT₂.baseIso) (Iso.refl _) hComm
    exact ⟨Triangle.π₃.mapIso triIso⟩

/-- Image of a `PostnikovTower` under any shift-commuting functor `F : C ⥤ D`. -/
def PostnikovTower.mapFunctor {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
    (F : C ⥤ D) [F.CommShift ℤ] {n : ℕ} {K : PostnikovComplex C n}
    (T : PostnikovTower K) : PostnikovTower (K.mapFunctor F) where
  conv i := F.obj (T.conv i)
  baseHom := F.map T.baseHom
  baseInv := F.map T.baseInv
  stepMor₁ i := F.map (T.stepMor₁ i)
  stepMor₂ i := F.map (T.stepMor₂ i)
  stepMor₃ i := F.map (T.stepMor₃ i) ≫ (F.commShiftIso (1 : ℤ)).hom.app (T.conv i.castSucc)

@[scoped simp]
theorem PostnikovTower.mapFunctor_totalConv {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
    (F : C ⥤ D) [F.CommShift ℤ] {n : ℕ} {K : PostnikovComplex C n}
    (T : PostnikovTower K) :
    (T.mapFunctor F).totalConv = F.obj T.totalConv := rfl

/-- **Triangulated Functor Transport of Postnikov Convolutions**: every triangulated functor
`F : C ⥤ D` carries a valid Postnikov convolution tower `T` over `K` to a valid Postnikov
convolution tower `T.mapFunctor F` over `K.mapFunctor F`. -/
theorem isPostnikovConvolution_mapFunctor {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ m : ℤ, (shiftFunctor D m).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {n : ℕ} {K : PostnikovComplex C n} {T : PostnikovTower K}
    (hT : IsPostnikovConvolution T) :
    IsPostnikovConvolution (T.mapFunctor F) := by
  refine ⟨hT.1.mapFunctor F, ?_, ?_, ?_, ?_⟩
  · exact ⟨(F.map_comp T.baseHom T.baseInv).symm.trans
        ((congrArg F.map hT.2.1.1).trans (F.map_id _)),
      (F.map_comp T.baseInv T.baseHom).symm.trans
        ((congrArg F.map hT.2.1.2).trans (F.map_id _))⟩
  · intro h0
    exact (F.map_comp T.baseHom (T.stepMor₁ ⟨0, h0⟩)).symm.trans
      (congrArg F.map (hT.2.2.1 h0))
  · intro i hi
    exact (F.map_comp (T.stepMor₂ ⟨i, Nat.lt_of_succ_lt hi⟩)
      (T.stepMor₁ ⟨i + 1, hi⟩)).symm.trans (congrArg F.map (hT.2.2.2.1 i hi))
  · intro i
    exact F.map_distinguished (T.stepTriangle i) (hT.2.2.2.2 i)

/-- Any full shift-commuting functor `F : C ⥤ D` preserves `IsNegHomOrthogonal`. -/
theorem isNegHomOrthogonal_mapFunctor {C : Type u} [Category.{v} C]
    [HasShift C ℤ] {D : Type u'} [Category.{v'} D] [HasShift D ℤ]
    (F : C ⥤ D) [F.CommShift ℤ] [F.Full]
    {n : ℕ} {K : PostnikovComplex C n} (hOrth : IsNegHomOrthogonal K) :
    IsNegHomOrthogonal (K.mapFunctor F) := by
  intro i j hij m hm
  dsimp only [PostnikovComplex.mapFunctor]
  have hSub : Subsingleton (K.term i ⟶ (K.term j)⟦m⟧) := hOrth hij hm
  let eShift : F.obj ((K.term j)⟦m⟧) ≅ (F.obj (K.term j))⟦m⟧ :=
    (F.commShiftIso m).app (K.term j)
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  have hPre : F.preimage (f₁ ≫ eShift.inv) = F.preimage (f₂ ≫ eShift.inv) :=
    hSub.elim _ _
  have hInv : f₁ ≫ eShift.inv = f₂ ≫ eShift.inv := by
    have hMap := congrArg F.map hPre
    simpa only [F.map_preimage] using hMap
  exact (cancel_mono eShift.inv).mp hInv

/-- **Ungraded Natural-Isomorphism Determination on Postnikov Convolutions** (Olander 2024,
Lemma 2): if `F₁, F₂ : C ⥤ D` are triangulated functors with `F₂` full and `η : F₁ ≅ F₂` is any
natural isomorphism of underlying functors (requiring no `CommShift` compatibility on `η`), then
for every valid Postnikov convolution tower `T` over a negative-shift orthogonal complex `K`,
`F₁.obj T.totalConv` and `F₂.obj T.totalConv` are isomorphic in `D`. -/
theorem nonempty_iso_map_conv_of_natIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ m : ℤ, (shiftFunctor D m).Additive] [Pretriangulated D]
    {F₁ F₂ : C ⥤ D} [Functor.CommShift F₁ ℤ] [Functor.IsTriangulated F₁]
    [Functor.CommShift F₂ ℤ] [Functor.IsTriangulated F₂] [Functor.Full F₂]
    (η : F₁ ≅ F₂) {n : ℕ} {K : PostnikovComplex C n} {T : PostnikovTower K}
    (hT : IsPostnikovConvolution T) (hOrth : IsNegHomOrthogonal K) :
    Nonempty (F₁.obj T.totalConv ≅ F₂.obj T.totalConv) := by
  have hMap₁ : IsPostnikovConvolution (T.mapFunctor F₁) := isPostnikovConvolution_mapFunctor F₁ hT
  have hMap₂ : IsPostnikovConvolution (T.mapFunctor F₂) := isPostnikovConvolution_mapFunctor F₂ hT
  have hOrth₂ : IsNegHomOrthogonal (K.mapFunctor F₂) :=
    isNegHomOrthogonal_mapFunctor F₂ hOrth
  obtain ⟨e, -, -⟩ :=
    exists_levelwiseIso_conv hMap₁ hMap₂ hOrth₂
      (fun i ↦ η.app (K.term i))
      (fun i ↦ (η.hom.naturality (K.diff i)).symm)
  exact ⟨e (Fin.last n)⟩

/-! ### 4. Ground producers and sharpness counterexample on `K(Mod_ℚ)` -/

section RatWitnesses

/-- Single-degree `ℚ`-vector space complex `ℚ[d]` in the cochain homotopy category over `ℚ`. -/
noncomputable def ratSingleObj (d : ℤ) :
    HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) :=
  (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ)

private lemma not_isZero_ratSingleObj (d : ℤ) : ¬ IsZero (ratSingleObj d) := by
  intro hZero
  let H : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) ⥤ ModuleCat.{0} ℚ :=
    HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d
  have hHZero : IsZero (H.obj (ratSingleObj d)) := H.map_isZero hZero
  let e₁ : H.obj (ratSingleObj d) ≅
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d).obj
        ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ))) :=
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d).app _
  let e₂ :
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d).obj
        ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ))) ≅
      ModuleCat.of ℚ ℚ :=
    (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d).app _
  have hModZero : IsZero (ModuleCat.of ℚ ℚ) := hHZero.of_iso (e₁ ≪≫ e₂).symm
  exact not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.mp hModZero)

private lemma subsingleton_hom_ratSingleObj_of_ne {a b : ℤ} (hab : a ≠ b) :
    Subsingleton (ratSingleObj a ⟶ ratSingleObj b) := by
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ :=
    (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map_surjective f₁
  obtain ⟨g₂, rfl⟩ :=
    (HomotopyCategory.quotient (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)).map_surjective f₂
  congr 1
  exact HomologicalComplex.from_single_hom_ext
    ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) b
      (ModuleCat.of ℚ ℚ) a hab).eq_of_tgt _ _)

private lemma subsingleton_shift_hom_ratSingleObj {a b m : ℤ} (hab : a ≠ b - m) :
    Subsingleton (ratSingleObj a ⟶ (ratSingleObj b)⟦m⟧) := by
  let e : (ratSingleObj b)⟦m⟧ ≅ ratSingleObj (b - m) :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso m (b - m) b (by omega)).app
      (ModuleCat.of ℚ ℚ)
  have hSub : Subsingleton (ratSingleObj a ⟶ ratSingleObj (b - m)) :=
    subsingleton_hom_ratSingleObj_of_ne hab
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  exact (cancel_mono e.hom).mp (hSub.elim (f₁ ≫ e.hom) (f₂ ≫ e.hom))

/-- Closed 1-step ground `PostnikovComplex` `ℚ[0] ⟶[𝟙] ℚ[0]` in `K(Mod_ℚ)`. -/
noncomputable def ratIdentityComplex :
    PostnikovComplex (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) 1 where
  term
    | ⟨0, _⟩ => ratSingleObj 0
    | ⟨1, _⟩ => ratSingleObj 0
  diff
    | ⟨0, _⟩ => 𝟙 (ratSingleObj 0)

/-- Closed 2-step negative-shift orthogonal ground `PostnikovComplex`
`ℚ[0] ⟶[𝟙] ℚ[0] ⟶[0] ℚ[2]` in `K(Mod_ℚ)`. -/
noncomputable def ratTwoStepComplex :
    PostnikovComplex (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) 2 where
  term r :=
    if r.val = 0 then ratSingleObj 0
    else if r.val = 1 then ratSingleObj 0
    else ratSingleObj 2
  diff
    | ⟨0, _⟩ => 𝟙 (ratSingleObj 0)
    | ⟨1, _⟩ => 0

/-- Closed 2-step sharpness `PostnikovComplex` `ℚ[0] ⟶[0] 0 ⟶[0] (ℚ[0])⟦1⟧` in `K(Mod_ℚ)`, where
`IsNegHomOrthogonal` fails at `(0, 2)` of shift `-1`. -/
noncomputable def ratSharpnessComplex :
    PostnikovComplex (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) 2 where
  term r :=
    if r.val = 0 then ratSingleObj 0 else if r.val = 1 then 0 else (ratSingleObj 0)⟦(1 : ℤ)⟧
  diff
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0

/-- Concrete ground witness: `ratIdentityComplex` satisfies `IsChainPostnikov`. -/
theorem isChainPostnikov_ratIdentityComplex : IsChainPostnikov ratIdentityComplex :=
  fun _ hi ↦ absurd hi (by omega)

/-- Concrete ground witness: `ratTwoStepComplex` satisfies `IsChainPostnikov`. -/
theorem isChainPostnikov_ratTwoStepComplex : IsChainPostnikov ratTwoStepComplex := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  change (𝟙 (ratSingleObj 0) : ratSingleObj 0 ⟶ ratSingleObj 0) ≫ (0 : _ ⟶ ratSingleObj 2) = 0
  exact comp_zero

/-- Concrete ground witness: `ratSharpnessComplex` satisfies `IsChainPostnikov`. -/
theorem isChainPostnikov_ratSharpnessComplex : IsChainPostnikov ratSharpnessComplex := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  change (0 : ratSingleObj 0 ⟶ 0) ≫ (0 : 0 ⟶ (ratSingleObj 0)⟦(1 : ℤ)⟧) = 0
  exact zero_comp

/-- Concrete ground witness: `ratIdentityComplex` satisfies `IsNegHomOrthogonal`. -/
theorem isNegHomOrthogonal_ratIdentityComplex : IsNegHomOrthogonal ratIdentityComplex := by
  intro i j hij m hm
  fin_cases i
  · fin_cases j
    · exact absurd hij (lt_irrefl 0)
    · exact subsingleton_shift_hom_ratSingleObj (by omega)
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl 1)

/-- Concrete ground witness: `ratTwoStepComplex` satisfies `IsNegHomOrthogonal`. -/
theorem isNegHomOrthogonal_ratTwoStepComplex : IsNegHomOrthogonal ratTwoStepComplex := by
  intro i j hij m hm
  fin_cases i
  · fin_cases j
    · exact absurd hij (lt_irrefl 0)
    · exact subsingleton_shift_hom_ratSingleObj (by omega)
    · exact subsingleton_shift_hom_ratSingleObj (by omega)
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl 1)
    · exact subsingleton_shift_hom_ratSingleObj (by omega)
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl 2)

/-- `ratSharpnessComplex` violates `IsNegHomOrthogonal` at `i = 0 < 2 = j` and shift `m = -1`. -/
theorem not_isNegHomOrthogonal_ratSharpnessComplex : ¬ IsNegHomOrthogonal ratSharpnessComplex := by
  intro hOrth
  have h02 : (0 : Fin 3) < 2 := by decide
  have hm1 : (-1 : ℤ) < 0 := by omega
  have hSub : Subsingleton (ratSingleObj 0 ⟶ ((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
    hOrth h02 hm1
  let u : ratSingleObj 0 ≅ ((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ :=
    (shiftEquiv (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) (1 : ℤ)).unitIso.app
      (ratSingleObj 0)
  have hu0 : u.hom = 0 := hSub.elim u.hom 0
  have hid0 : 𝟙 (ratSingleObj 0) = 0 := by
    rw [← u.hom_inv_id, hu0, zero_comp]
  exact not_isZero_ratSingleObj 0 ((IsZero.iff_id_eq_zero _).mpr hid0)

/-- Closed ground `PostnikovTower` over `ratIdentityComplex` with contractible cone `0`. -/
noncomputable def ratIdentityTower : PostnikovTower ratIdentityComplex where
  conv r := if r.val = 0 then ratSingleObj 0 else 0
  baseHom := 𝟙 (ratSingleObj 0)
  baseInv := 𝟙 (ratSingleObj 0)
  stepMor₁
    | ⟨0, _⟩ => 𝟙 (ratSingleObj 0)
  stepMor₂
    | ⟨0, _⟩ => 0
  stepMor₃
    | ⟨0, _⟩ => 0

/-- Concrete ground witness: `ratIdentityTower` satisfies `IsPostnikovConvolution`. -/
theorem isPostnikovConvolution_ratIdentityTower : IsPostnikovConvolution ratIdentityTower := by
  refine ⟨isChainPostnikov_ratIdentityComplex, ⟨comp_id _, comp_id _⟩, ?_,
    fun _ hi ↦ absurd hi (by omega), ?_⟩
  · intro _
    exact id_comp _
  · intro i
    obtain rfl : i = 0 := Fin.eq_zero i
    exact contractible_distinguished (ratSingleObj 0)

/-- First closed ground `PostnikovTower` over `ratSharpnessComplex`, using the contractible cone of
`𝟙 ((ℚ[0])⟦1⟧)` at step `1` so that its total convolution vanishes (`totalConv = 0`). -/
noncomputable def ratSharpnessContractibleTower : PostnikovTower ratSharpnessComplex where
  conv r :=
    if r.val = 0 then ratSingleObj 0
    else if r.val = 1 then (ratSingleObj 0)⟦(1 : ℤ)⟧
    else 0
  baseHom := 𝟙 (ratSingleObj 0)
  baseInv := 𝟙 (ratSingleObj 0)
  stepMor₁
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 𝟙 ((ratSingleObj 0)⟦(1 : ℤ)⟧)
  stepMor₂
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
  stepMor₃
    | ⟨0, _⟩ => 𝟙 ((ratSingleObj 0)⟦(1 : ℤ)⟧)
    | ⟨1, _⟩ => 0

/-- Second closed ground `PostnikovTower` over `ratSharpnessComplex`, choosing `stepMor₁ 1 = 0` and
its distinguished cocone so that its total convolution is nonzero (`¬ IsZero totalConv`), varying
every tower field relative to `ratSharpnessContractibleTower` via the shift unit isomorphism at
step `0`. -/
noncomputable def ratSharpnessSplitTower : PostnikovTower ratSharpnessComplex :=
  let u :=
    (shiftEquiv (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) (1 : ℤ)).unitIso.app
      (ratSingleObj 0)
  let hCocone :=
    distinguished_cocone_triangle
      (0 : (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ (ratSingleObj 0)⟦(1 : ℤ)⟧)
  { conv := fun r ↦
      if r.val = 0 then ((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧
      else if r.val = 1 then (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧
      else hCocone.choose
    baseHom := u.hom
    baseInv := u.inv
    stepMor₁ := fun
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
    stepMor₂ := fun
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => hCocone.choose_spec.choose
    stepMor₃ := fun
      | ⟨0, _⟩ => 𝟙 ((((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧)
      | ⟨1, _⟩ => hCocone.choose_spec.choose_spec.choose }

/-- Both `ratSharpnessContractibleTower` and `ratSharpnessSplitTower` are valid Postnikov
convolution towers over `ratSharpnessComplex`. -/
theorem isPostnikovConvolution_ratSharpnessTowers :
    IsPostnikovConvolution ratSharpnessContractibleTower ∧
      IsPostnikovConvolution ratSharpnessSplitTower := by
  constructor
  · refine ⟨isChainPostnikov_ratSharpnessComplex, ⟨comp_id _, comp_id _⟩, ?_, ?_, ?_⟩
    · intro _
      exact comp_zero
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact zero_comp
    · intro i
      fin_cases i
      · exact contractible_distinguished₂ (ratSingleObj 0)
      · exact contractible_distinguished ((ratSingleObj 0)⟦(1 : ℤ)⟧)
  · let u :=
      (shiftEquiv (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) (1 : ℤ)).unitIso.app
        (ratSingleObj 0)
    refine ⟨isChainPostnikov_ratSharpnessComplex, ⟨u.hom_inv_id, u.inv_hom_id⟩, ?_, ?_, ?_⟩
    · intro _
      exact comp_zero
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact zero_comp
    · intro i
      fin_cases i
      · exact contractible_distinguished₂ (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)
      · have hC := distinguished_cocone_triangle
          (0 : (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ (ratSingleObj 0)⟦(1 : ℤ)⟧)
        exact hC.choose_spec.choose_spec.choose_spec

/-- **Sharpness of `IsNegHomOrthogonal` for Convolution Uniqueness**: on `ratSharpnessComplex` in
`K(Mod_ℚ)`, the two valid Postnikov convolution towers `ratSharpnessContractibleTower` and
`ratSharpnessSplitTower` have non-isomorphic total convolutions (`0` versus a nonzero cocone). -/
theorem isEmpty_iso_ratSharpnessConvolutions :
    IsEmpty (ratSharpnessContractibleTower.totalConv ≅ ratSharpnessSplitTower.totalConv) := by
  refine ⟨fun e ↦ ?_⟩
  have hZero₁ : IsZero ratSharpnessContractibleTower.totalConv := isZero_zero _
  have hZero₂ : IsZero ratSharpnessSplitTower.totalConv := hZero₁.of_iso e.symm
  have hStep₁ : ratSharpnessSplitTower.stepTriangle 1 ∈
      distTriang (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :=
    isPostnikovConvolution_ratSharpnessTowers.2.2.2.2.2 1
  have hIsoMor₁ : IsIso (ratSharpnessSplitTower.stepTriangle 1).mor₁ :=
    (Triangle.isZero₃_iff_isIso₁ (ratSharpnessSplitTower.stepTriangle 1) hStep₁).mp hZero₂
  have hIsoZeroMor :
      IsIso (0 : (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ (ratSingleObj 0)⟦(1 : ℤ)⟧) :=
    hIsoMor₁
  have hidShift : 𝟙 ((ratSingleObj 0)⟦(1 : ℤ)⟧) = 0 := by
    have hinv := @IsIso.inv_hom_id _ _ _ _
      (0 : (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ⟶ (ratSingleObj 0)⟦(1 : ℤ)⟧)
      hIsoZeroMor
    rw [comp_zero] at hinv
    exact hinv.symm
  have hShiftZero : IsZero ((ratSingleObj 0)⟦(1 : ℤ)⟧) :=
    (IsZero.iff_id_eq_zero _).mpr hidShift
  let u : ratSingleObj 0 ≅ ((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ :=
    (shiftEquiv (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) (1 : ℤ)).unitIso.app
      (ratSingleObj 0)
  have hZeroShiftNeg : IsZero (((ratSingleObj 0)⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
    (shiftFunctor _ (-1 : ℤ)).map_isZero hShiftZero
  exact not_isZero_ratSingleObj 0 (hZeroShiftNeg.of_iso u)

end RatWitnesses

end CategoryTheory.Triangulated.PostnikovConvolution
