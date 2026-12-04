module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import PaperLib.AlgebraicGeometry.PerverseSheaves.DecompositionTheorem.FormallySplit
public import PaperLib.AlgebraicGeometry.PerverseSheaves.Recollement
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Truncation Compatibility, Obstruction Lowering, Ext-Vanishing, and Diagonal Multiplicativity

This module develops (under standard Lean axioms) categorical machinery for `$t$`-structure
truncation compatibility
across functors between pretriangulated and triangulated categories, together with
split-monomorphism uniqueness for formally split complexes, faithful triangulated functor descent,
iterative Rees/filtered-tower obstruction lowering, recollement and bounded `$t$`-truncation
Ext-vanishing induction, and monoidal diagonal-to-multiplicativity transfer (with `$\ell$`-fold
iteration):

* **Truncation factorization and compatibility (`HasTruncationFactorization`,
  `IsTruncationCompatibleWithDefect`, `IsTruncationCompatible`)**:
  Given `$t$`-structures `tC` on `C` and `tD` on `D`, a functor `F : C ⥤ D`, and a comparison
  morphism `β : F.obj K_Y ⟶ K_X`, `HasTruncationFactorization tC tD F β m n` asserts that
  `F.map ((tC.truncLEι m).app K_Y) ≫ β` factors through `(tD.truncLEι n).app K_X`. We establish
  the lifting-obstruction characterization via `tD.truncGTπ n`, degree and defect monotonicity,
  trivial factorization when `tD.IsLE K_X n`, identity compatibility, the additive-defect
  composition law, and preservation of the induced cohomological truncation-image filtration for
  arbitrary covariant functors into `Type*` and `ModuleCat R`.
* **Split-monomorphism uniqueness and formal splitting**:
  Whenever `Mono ((tD.truncLEι n).app K_X)` holds, the truncation factorization morphism is unique
  and commutes strictly with the canonical transition maps `natTransTruncLEOfLE`. Moreover, for
  every formally split object (`t.IsFormallySplit K`), every truncation inclusion
  `(t.truncLEι n).app K` is a split monomorphism (hence a monomorphism).
* **Faithful triangulated functor descent**:
  If a triangulated functor `R : D ⥤ D'` is `$t$`-exact from `tD` to `tD'` and is injective on
  morphisms `F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncGT n).obj K_X` (in particular, if `R` is
  faithful), then `HasTruncationFactorization` for `(F, β)` is equivalent to
  `HasTruncationFactorization` for `(F ⋙ R, R.map β)`.
* **Iterative filtered-tower (Rees) obstruction lowering**:
  For a `ℤ`-indexed tower `N : ℤ → T` with transition morphisms `step s : N (s - 1) ⟶ N s` and
  distinguished triangles `N (s - 1) ⟶ N s ⟶ gr s ⟶ (N (s - 1))⟦1⟧`, single-step lifting is
  characterized by vanishing of the projection to `gr s`, and vanishing of `M ⟶ gr s` for all
  `s₀ < s ≤ s₁` inductively lowers any morphism `M ⟶ N s₁` through the iterated composite
  `towerTransition step s₀ s₁ : N s₀ ⟶ N s₁`.
* **Recollement and bounded `$t$`-truncation Ext-vanishing induction (`HasExtVanishingBelow`)**:
  We define `HasExtVanishingBelow X Y c := ∀ e < c, Subsingleton (X ⟶ Y⟦e⟧)`, establish
  two-out-of-three closure along distinguished triangles in both arguments, glue Ext-vanishing
  across a triangulated `Recollement`, and prove bounded `$t$`-truncation induction reducing
  `HasExtVanishingBelow X Y c` to `t.heartCohomology` Ext-vanishing on `[a, b] × [a', b']`.
* **Monoidal diagonal-to-multiplicativity and `$\ell$`-fold iteration**:
  In a monoidal pretriangulated category where `t.IsLE` is subadditive under tensor products,
  diagonal truncation compatibility of a multiplication `μ : K ⊗ K ⟶ K` yields binary and
  `$\ell$`-fold (`ℓ ≥ 1`) multiplicativity of the truncation inclusions.
* **Non-vacuous derived-category witnesses over `ℚ`**:
  On `DerivedCategory (ModuleCat.{0} ℚ)`, `ℚ[0]` is formally split, has split-mono truncation
  inclusions, satisfies identity truncation compatibility at shifts `(0, 0)` and negative-Ext
  vanishing below `0`, while `HasTruncationFactorization` at `(m, n) = (0, -1)` fails.

## Main declarations

* `CategoryTheory.Triangulated.TStructure.HasTruncationFactorization`,
  `hasTruncationFactorization_def`, `hasTruncationFactorization_iff`,
  `hasTruncationFactorization_iff_comp_truncGTπ_eq_zero`,
  `HasTruncationFactorization.mono_target`, `HasTruncationFactorization.mono_source`,
  `hasTruncationFactorization_of_isLE`, `HasTruncationFactorization.id`,
  `HasTruncationFactorization.comp`, `IsTruncationCompatibleWithDefect`,
  `isTruncationCompatibleWithDefect_def`, `isTruncationCompatibleWithDefect_iff`,
  `IsTruncationCompatibleWithDefect.mono_defect`, `IsTruncationCompatibleWithDefect.id`,
  `IsTruncationCompatibleWithDefect.comp`, `IsTruncationCompatible`, `isTruncationCompatible_def`,
  `isTruncationCompatible_iff`, `isTruncationCompatible_iff_defect_zero`,
  `IsTruncationCompatible.id`, `IsTruncationCompatible.comp`, `truncationFiltrationSet`,
  `truncationFiltrationSubmodule`, `HasTruncationFactorization.mapsTo_truncationFiltrationSet`,
  `IsTruncationCompatibleWithDefect.mapsTo_truncationFiltrationSet`,
  `HasTruncationFactorization.map_truncationFiltrationSubmodule_le`,
  `IsTruncationCompatibleWithDefect.map_truncationFiltrationSubmodule_le`.
* `CategoryTheory.Triangulated.TStructure.HasTruncationFactorization.unique_of_mono`,
  `HasTruncationFactorization.natTransTruncLEOfLE_comm_of_mono`,
  `IsFormallySplit.isSplitMono_truncLEι_app`, `IsFormallySplit.mono_truncLEι_app`.
* `CategoryTheory.Triangulated.TStructure.hasTruncationFactorization_iff_of_tExact_injective`,
  `hasTruncationFactorization_iff_of_tExact_faithful`,
  `isTruncationCompatibleWithDefect_iff_of_tExact_faithful`,
  `isTruncationCompatible_iff_of_tExact_faithful`.
* `CategoryTheory.Triangulated.towerTransitionAux`, `towerTransition`, `towerTransition_refl`,
  `towerTransition_step_right`, `exists_comp_step_eq_iff`, `exists_comp_step_of_subsingleton`,
  `exists_comp_towerTransition_of_subsingleton`.
* `CategoryTheory.Triangulated.HasExtVanishingBelow`, `hasExtVanishingBelow_def`,
  `hasExtVanishingBelow_iff`, `HasExtVanishingBelow.mono`,
  `HasExtVanishingBelow.of_iso_left`, `HasExtVanishingBelow.of_iso_right`,
  `HasExtVanishingBelow.of_distTriang_left`, `HasExtVanishingBelow.of_distTriang_right`,
  `Recollement.hasExtVanishingBelow_of_recollement`,
  `TStructure.hasExtVanishingBelow_of_heartCohomology`.
* `CategoryTheory.Triangulated.TStructure.exists_truncLE_tensor_mul_factorization`,
  `iteratedTensorSelf`, `iteratedTensorObj`, `iteratedTensorTruncLEι`, `iteratedMul`,
  `exists_iteratedMul_truncLE_factorization`.
* `CategoryTheory.Triangulated.TStructure.derivedCategory_rat_truncation_positive_witness`,
  `derivedCategory_rat_not_hasTruncationFactorization_zero_neg_one`.
-/

@[expose] public section

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive

/-! ### 1. Truncation factorization, compatibility with defect, and cohomological filtrations -/

namespace CategoryTheory.Triangulated.TStructure

section TruncationCompatibility

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A comparison morphism `β : F.obj K_Y ⟶ K_X` has a `(m, n)`-truncation factorization with
respect to `$t$`-structures `tC` on `C` and `tD` on `D` if the composition
`F.map ((tC.truncLEι m).app K_Y) ≫ β` factors through `(tD.truncLEι n).app K_X`. -/
def HasTruncationFactorization (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ) : Prop :=
  ∃ φ : F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncLE n).obj K_X,
    φ ≫ (tD.truncLEι n).app K_X = F.map ((tC.truncLEι m).app K_Y) ≫ β

/-- Definitional expansion of `HasTruncationFactorization`. -/
lemma hasTruncationFactorization_def (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ) :
    HasTruncationFactorization tC tD F β m n =
      (∃ φ : F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncLE n).obj K_X,
        φ ≫ (tD.truncLEι n).app K_X = F.map ((tC.truncLEι m).app K_Y) ≫ β) := rfl

/-- Characterization of `HasTruncationFactorization` as existence of a lift across
`(tD.truncLEι n).app K_X`. -/
@[grind =]
lemma hasTruncationFactorization_iff (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ) :
    HasTruncationFactorization tC tD F β m n ↔
      ∃ φ : F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncLE n).obj K_X,
        φ ≫ (tD.truncLEι n).app K_X = F.map ((tC.truncLEι m).app K_Y) ≫ β := Iff.rfl

/-- **Obstruction characterization of truncation factorization**: `β : F.obj K_Y ⟶ K_X` admits a
`(m, n)`-truncation factorization if and only if the composite obstruction morphism
`F.map ((tC.truncLEι m).app K_Y) ≫ β ≫ (tD.truncGTπ n).app K_X` vanishes. -/
theorem hasTruncationFactorization_iff_comp_truncGTπ_eq_zero
    (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ) :
    HasTruncationFactorization tC tD F β m n ↔
      F.map ((tC.truncLEι m).app K_Y) ≫ β ≫ (tD.truncGTπ n).app K_X = 0 := by
  have hT : (tD.triangleLEGT n).obj K_X ∈ distTriang D := tD.triangleLEGT_distinguished n K_X
  constructor
  · rintro ⟨φ, hφ⟩
    have h12 : (tD.truncLEι n).app K_X ≫ (tD.truncGTπ n).app K_X = 0 :=
      comp_distTriang_mor_zero₁₂ _ hT
    rw [← assoc, ← hφ, assoc, h12, comp_zero]
  · intro hzero
    obtain ⟨φ, hφ⟩ := Triangle.coyoneda_exact₂ _ hT (F.map ((tC.truncLEι m).app K_Y) ≫ β)
      (by
        change (F.map ((tC.truncLEι m).app K_Y) ≫ β) ≫ (tD.truncGTπ n).app K_X = 0
        rw [assoc]
        exact hzero)
    exact ⟨φ, hφ.symm⟩

/-- Monotonicity of truncation factorization in the target truncation degree: if `n ≤ n'`, then an
`(m, n)`-truncation factorization induces an `(m, n')`-truncation factorization via
`tD.natTransTruncLEOfLE`. -/
theorem HasTruncationFactorization.mono_target {tC : TStructure C} {tD : TStructure D}
    {F : C ⥤ D} {K_Y : C} {K_X : D} {β : F.obj K_Y ⟶ K_X} {m n n' : ℤ}
    (h : HasTruncationFactorization tC tD F β m n) (hnn' : n ≤ n') :
    HasTruncationFactorization tC tD F β m n' := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ ≫ (tD.natTransTruncLEOfLE n n' hnn').app K_X, ?_⟩
  rw [assoc, tD.natTransTruncLEOfLE_ι_app n n' hnn' K_X, hφ]

/-- Monotonicity of truncation factorization in the source truncation degree: if `m' ≤ m`, then an
`(m, n)`-truncation factorization restricts to an `(m', n)`-truncation factorization. -/
theorem HasTruncationFactorization.mono_source {tC : TStructure C} {tD : TStructure D}
    {F : C ⥤ D} {K_Y : C} {K_X : D} {β : F.obj K_Y ⟶ K_X} {m' m n : ℤ}
    (h : HasTruncationFactorization tC tD F β m n) (hm : m' ≤ m) :
    HasTruncationFactorization tC tD F β m' n := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨F.map ((tC.natTransTruncLEOfLE m' m hm).app K_Y) ≫ φ, ?_⟩
  rw [assoc, hφ, ← F.map_comp_assoc, tC.natTransTruncLEOfLE_ι_app m' m hm K_Y]

/-- Whenever `tD.IsLE K_X n` holds, `(tD.truncLEι n).app K_X` is an isomorphism and every morphism
`β : F.obj K_Y ⟶ K_X` admits an `(m, n)`-truncation factorization. -/
theorem hasTruncationFactorization_of_isLE (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ) [tD.IsLE K_X n] :
    HasTruncationFactorization tC tD F β m n := by
  refine ⟨F.map ((tC.truncLEι m).app K_Y) ≫ β ≫ inv ((tD.truncLEι n).app K_X), ?_⟩
  simp

/-- The identity functor `𝟭 C` and identity morphism `𝟙 K` admit an `(m, n)`-truncation
factorization whenever `m ≤ n`. -/
theorem HasTruncationFactorization.id (tC : TStructure C) (K : C) {m n : ℤ} (hmn : m ≤ n) :
    HasTruncationFactorization tC tC (𝟭 C) (𝟙 K) m n := by
  refine ⟨(tC.natTransTruncLEOfLE m n hmn).app K, ?_⟩
  simp

/-- **Composition law for truncation factorizations**: if `(F, β₁)` factors from `m` to `n` and
`(G, β₂)` factors from `n` to `p`, then `(F ⋙ G, G.map β₁ ≫ β₂)` factors from `m` to `p`. -/
theorem HasTruncationFactorization.comp
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
    [∀ k : ℤ, (shiftFunctor E k).Additive] [Pretriangulated E]
    {tC : TStructure C} {tD : TStructure D} {tE : TStructure E}
    {F : C ⥤ D} {G : D ⥤ E} {K_Z : C} {K_Y : D} {K_X : E}
    {β₁ : F.obj K_Z ⟶ K_Y} {β₂ : G.obj K_Y ⟶ K_X} {m n p : ℤ}
    (h₁ : HasTruncationFactorization tC tD F β₁ m n)
    (h₂ : HasTruncationFactorization tD tE G β₂ n p) :
    HasTruncationFactorization tC tE (F ⋙ G) (G.map β₁ ≫ β₂) m p := by
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  refine ⟨G.map φ₁ ≫ φ₂, ?_⟩
  rw [assoc, hφ₂, ← G.map_comp_assoc, hφ₁, G.map_comp, assoc]
  rfl

/-- A comparison morphism `β : F.obj K_Y ⟶ K_X` is truncation-compatible with shifts `(d_Y, d_X)`
and defect `κ` if for every `k : ℤ`, `HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k + κ)`
holds. -/
def IsTruncationCompatibleWithDefect (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X κ : ℤ) : Prop :=
  ∀ k : ℤ, HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k + κ)

/-- Definitional expansion of `IsTruncationCompatibleWithDefect`. -/
lemma isTruncationCompatibleWithDefect_def (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X κ : ℤ) :
    IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ =
      (∀ k : ℤ, HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k + κ)) := rfl

/-- Characterization of `IsTruncationCompatibleWithDefect` via degreewise truncation
factorizations. -/
@[grind =]
lemma isTruncationCompatibleWithDefect_iff (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X κ : ℤ) :
    IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ ↔
      ∀ k : ℤ, HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k + κ) := Iff.rfl

/-- Monotonicity of truncation compatibility in the defect parameter `κ ≤ κ'`. -/
theorem IsTruncationCompatibleWithDefect.mono_defect {tC : TStructure C} {tD : TStructure D}
    {F : C ⥤ D} {K_Y : C} {K_X : D} {β : F.obj K_Y ⟶ K_X} {d_Y d_X κ κ' : ℤ}
    (h : IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ) (hκ : κ ≤ κ') :
    IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ' :=
  fun k ↦ (h k).mono_target (by lia)

/-- The identity comparison `(𝟭 C, 𝟙 K)` is truncation-compatible with equal shifts `d` and any
non-negative defect `0 ≤ κ`. -/
theorem IsTruncationCompatibleWithDefect.id (tC : TStructure C) (K : C) (d : ℤ) {κ : ℤ}
    (hκ : 0 ≤ κ) :
    IsTruncationCompatibleWithDefect tC tC (𝟭 C) (𝟙 K) d d κ :=
  fun k ↦ HasTruncationFactorization.id tC K (by lia)

/-- **Composition law with additive defects**: if `(F, β₁)` is truncation-compatible with shifts
`(d_Z, d_Y)` and defect `κ₁`, and `(G, β₂)` is truncation-compatible with shifts `(d_Y, d_X)` and
defect `κ₂`, then `(F ⋙ G, G.map β₁ ≫ β₂)` is truncation-compatible with shifts `(d_Z, d_X)` and
defect `κ₁ + κ₂`. -/
theorem IsTruncationCompatibleWithDefect.comp
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
    [∀ k : ℤ, (shiftFunctor E k).Additive] [Pretriangulated E]
    {tC : TStructure C} {tD : TStructure D} {tE : TStructure E}
    {F : C ⥤ D} {G : D ⥤ E} {K_Z : C} {K_Y : D} {K_X : E}
    {β₁ : F.obj K_Z ⟶ K_Y} {β₂ : G.obj K_Y ⟶ K_X} {d_Z d_Y d_X κ₁ κ₂ : ℤ}
    (h₁ : IsTruncationCompatibleWithDefect tC tD F β₁ d_Z d_Y κ₁)
    (h₂ : IsTruncationCompatibleWithDefect tD tE G β₂ d_Y d_X κ₂) :
    IsTruncationCompatibleWithDefect tC tE (F ⋙ G) (G.map β₁ ≫ β₂) d_Z d_X (κ₁ + κ₂) := by
  intro k
  have h1k := h₁ k
  have h2k := h₂ (k + κ₁)
  have hdeg₁ : d_Y + (k + κ₁) = d_Y + k + κ₁ := by lia
  have hdeg₂ : d_X + (k + κ₁) + κ₂ = d_X + k + (κ₁ + κ₂) := by lia
  rw [hdeg₁, hdeg₂] at h2k
  exact h1k.comp h2k

/-- Zero-defect truncation compatibility of `β : F.obj K_Y ⟶ K_X` with shifts `(d_Y, d_X)`:
for every `k : ℤ`, `F.map ((tC.truncLEι (d_Y + k)).app K_Y) ≫ β` factors through
`(tD.truncLEι (d_X + k)).app K_X`. -/
def IsTruncationCompatible (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X : ℤ) : Prop :=
  ∀ k : ℤ, HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k)

/-- Definitional expansion of `IsTruncationCompatible`. -/
lemma isTruncationCompatible_def (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X : ℤ) :
    IsTruncationCompatible tC tD F β d_Y d_X =
      (∀ k : ℤ, HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k)) := rfl

/-- Characterization of `IsTruncationCompatible` via degreewise truncation factorizations. -/
@[grind =]
lemma isTruncationCompatible_iff (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X : ℤ) :
    IsTruncationCompatible tC tD F β d_Y d_X ↔
      ∀ k : ℤ, HasTruncationFactorization tC tD F β (d_Y + k) (d_X + k) := Iff.rfl

/-- Zero-defect truncation compatibility is equivalent to `IsTruncationCompatibleWithDefect` with
defect `κ = 0`. -/
@[simp, grind =]
theorem isTruncationCompatible_iff_defect_zero (tC : TStructure C) (tD : TStructure D) (F : C ⥤ D)
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X : ℤ) :
    IsTruncationCompatible tC tD F β d_Y d_X ↔
      IsTruncationCompatibleWithDefect tC tD F β d_Y d_X 0 := by
  simp only [IsTruncationCompatible, IsTruncationCompatibleWithDefect, add_zero]

/-- The identity comparison `(𝟭 C, 𝟙 K)` is zero-defect truncation-compatible for any shift `d`. -/
theorem IsTruncationCompatible.id (tC : TStructure C) (K : C) (d : ℤ) :
    IsTruncationCompatible tC tC (𝟭 C) (𝟙 K) d d :=
  fun _ ↦ HasTruncationFactorization.id tC K le_rfl

/-- Composition of zero-defect truncation-compatible comparisons is zero-defect
truncation-compatible. -/
theorem IsTruncationCompatible.comp
    {E : Type u₃} [Category.{v₃} E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
    [∀ k : ℤ, (shiftFunctor E k).Additive] [Pretriangulated E]
    {tC : TStructure C} {tD : TStructure D} {tE : TStructure E}
    {F : C ⥤ D} {G : D ⥤ E} {K_Z : C} {K_Y : D} {K_X : E}
    {β₁ : F.obj K_Z ⟶ K_Y} {β₂ : G.obj K_Y ⟶ K_X} {d_Z d_Y d_X : ℤ}
    (h₁ : IsTruncationCompatible tC tD F β₁ d_Z d_Y)
    (h₂ : IsTruncationCompatible tD tE G β₂ d_Y d_X) :
    IsTruncationCompatible tC tE (F ⋙ G) (G.map β₁ ≫ β₂) d_Z d_X :=
  fun k ↦ (h₁ k).comp (h₂ k)

/-! #### Cohomological truncation-image filtrations -/

/-- The degree-`k` truncation-image filtration subset `P_k H(K) ⊆ H(K)` induced by a covariant
functor `H : D ⥤ Type w`, a `$t$`-structure `tD` on `D`, and shift `d : ℤ`. -/
noncomputable def truncationFiltrationSet (tD : TStructure D) (H : D ⥤ Type w)
    (K : D) (d k : ℤ) : Set (H.obj K) :=
  Set.range (H.map ((tD.truncLEι (d + k)).app K))

/-- Definitional expansion of `truncationFiltrationSet`. -/
lemma truncationFiltrationSet_def (tD : TStructure D) (H : D ⥤ Type w) (K : D) (d k : ℤ) :
    truncationFiltrationSet tD H K d k =
      Set.range (H.map ((tD.truncLEι (d + k)).app K)) := rfl

/-- Membership characterization for `truncationFiltrationSet`. -/
@[simp, grind =]
lemma mem_truncationFiltrationSet_iff (tD : TStructure D) (H : D ⥤ Type w) (K : D) (d k : ℤ)
    (x : H.obj K) :
    x ∈ truncationFiltrationSet tD H K d k ↔
      ∃ y : H.obj ((tD.truncLE (d + k)).obj K), H.map ((tD.truncLEι (d + k)).app K) y = x :=
  Iff.rfl

/-- An `(m, n)`-truncation factorization for `(F, β)` sends the `tC`-truncation image at degree `m`
into the `tD`-truncation image at degree `n` under `H.map β` for any covariant functor
`H : D ⥤ Type w`. -/
theorem HasTruncationFactorization.mapsTo_truncationFiltrationSet
    {tC : TStructure C} {tD : TStructure D} {F : C ⥤ D} {K_Y : C} {K_X : D}
    {β : F.obj K_Y ⟶ K_X} {m n : ℤ}
    (h : HasTruncationFactorization tC tD F β m n) (H : D ⥤ Type w) :
    Set.MapsTo (H.map β)
      (Set.range ((F ⋙ H).map ((tC.truncLEι m).app K_Y)))
      (Set.range (H.map ((tD.truncLEι n).app K_X))) := by
  obtain ⟨φ, hφ⟩ := h
  rintro _ ⟨y, rfl⟩
  refine ⟨H.map φ y, ?_⟩
  have hcomp := congrArg (fun f : H.obj (F.obj ((tC.truncLE m).obj K_Y)) ⟶ H.obj K_X ↦ f y)
    (H.congr_map hφ)
  simpa [Functor.map_comp, types_comp_apply] using hcomp

/-- A truncation-compatible comparison `β : F.obj K_Y ⟶ K_X` with defect `κ` maps the shifted
cohomological filtration `P_k ((F ⋙ H)(K_Y))` into `P_{k + κ} (H(K_X))` for every `k : ℤ`. -/
theorem IsTruncationCompatibleWithDefect.mapsTo_truncationFiltrationSet
    {tC : TStructure C} {tD : TStructure D} {F : C ⥤ D} {K_Y : C} {K_X : D}
    {β : F.obj K_Y ⟶ K_X} {d_Y d_X κ : ℤ}
    (h : IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ) (H : D ⥤ Type w) (k : ℤ) :
    Set.MapsTo (H.map β)
      (truncationFiltrationSet tC (F ⋙ H) K_Y d_Y k)
      (truncationFiltrationSet tD H K_X d_X (k + κ)) := by
  have hdeg : d_X + (k + κ) = d_X + k + κ := by lia
  rw [truncationFiltrationSet_def, truncationFiltrationSet_def, hdeg]
  exact (h k).mapsTo_truncationFiltrationSet H

/-- The degree-`k` truncation-image filtration submodule `P_k H(K) ≤ H(K)` induced by a covariant
functor `H : D ⥤ ModuleCat.{w} R`, a `$t$`-structure `tD` on `D`, and shift `d : ℤ`. -/
noncomputable def truncationFiltrationSubmodule {R : Type u} [Ring R]
    (tD : TStructure D) (H : D ⥤ ModuleCat.{w} R) (K : D) (d k : ℤ) :
    Submodule R (H.obj K) :=
  LinearMap.range (H.map ((tD.truncLEι (d + k)).app K)).hom

/-- Definitional expansion of `truncationFiltrationSubmodule`. -/
lemma truncationFiltrationSubmodule_def {R : Type u} [Ring R]
    (tD : TStructure D) (H : D ⥤ ModuleCat.{w} R) (K : D) (d k : ℤ) :
    truncationFiltrationSubmodule tD H K d k =
      LinearMap.range (H.map ((tD.truncLEι (d + k)).app K)).hom := rfl

/-- Membership characterization for `truncationFiltrationSubmodule`. -/
@[simp, grind =]
lemma mem_truncationFiltrationSubmodule_iff {R : Type u} [Ring R]
    (tD : TStructure D) (H : D ⥤ ModuleCat.{w} R) (K : D) (d k : ℤ) (x : H.obj K) :
    x ∈ truncationFiltrationSubmodule tD H K d k ↔
      ∃ y : H.obj ((tD.truncLE (d + k)).obj K),
        H.map ((tD.truncLEι (d + k)).app K) y = x :=
  Iff.rfl

/-- An `(m, n)`-truncation factorization for `(F, β)` sends the `R`-linear truncation-image
submodule at degree `m` into the truncation-image submodule at degree `n` under `(H.map β).hom`. -/
theorem HasTruncationFactorization.map_truncationFiltrationSubmodule_le {R : Type u} [Ring R]
    {tC : TStructure C} {tD : TStructure D} {F : C ⥤ D} {K_Y : C} {K_X : D}
    {β : F.obj K_Y ⟶ K_X} {m n : ℤ}
    (h : HasTruncationFactorization tC tD F β m n) (H : D ⥤ ModuleCat.{w} R) :
    Submodule.map (H.map β).hom
        (LinearMap.range ((F ⋙ H).map ((tC.truncLEι m).app K_Y)).hom) ≤
      LinearMap.range (H.map ((tD.truncLEι n).app K_X)).hom := by
  obtain ⟨φ, hφ⟩ := h
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  refine ⟨H.map φ y, ?_⟩
  have hcomp := congrArg (fun f : H.obj (F.obj ((tC.truncLE m).obj K_Y)) ⟶ H.obj K_X ↦ f y)
    (H.congr_map hφ)
  simpa [Functor.map_comp, ModuleCat.hom_comp] using hcomp

/-- A truncation-compatible comparison `β : F.obj K_Y ⟶ K_X` with defect `κ` maps the `R`-linear
filtration submodule `P_k ((F ⋙ H)(K_Y))` into `P_{k + κ} (H(K_X))` for every `k : ℤ`. -/
theorem IsTruncationCompatibleWithDefect.map_truncationFiltrationSubmodule_le {R : Type u} [Ring R]
    {tC : TStructure C} {tD : TStructure D} {F : C ⥤ D} {K_Y : C} {K_X : D}
    {β : F.obj K_Y ⟶ K_X} {d_Y d_X κ : ℤ}
    (h : IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ)
    (H : D ⥤ ModuleCat.{w} R) (k : ℤ) :
    Submodule.map (H.map β).hom (truncationFiltrationSubmodule tC (F ⋙ H) K_Y d_Y k) ≤
      truncationFiltrationSubmodule tD H K_X d_X (k + κ) := by
  have hdeg : d_X + (k + κ) = d_X + k + κ := by lia
  rw [truncationFiltrationSubmodule_def, truncationFiltrationSubmodule_def, hdeg]
  exact (h k).map_truncationFiltrationSubmodule_le H

/-! ### 2. Monomorphism uniqueness, transition commutativity, and formal splitting -/

/-- Whenever `(tD.truncLEι n).app K_X` is a monomorphism, any two `(m, n)`-truncation
factorizations of `β : F.obj K_Y ⟶ K_X` coincide. -/
theorem HasTruncationFactorization.unique_of_mono {tC : TStructure C} {tD : TStructure D}
    {F : C ⥤ D} {K_Y : C} {K_X : D} {β : F.obj K_Y ⟶ K_X} {m n : ℤ}
    [Mono ((tD.truncLEι n).app K_X)]
    {φ₁ φ₂ : F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncLE n).obj K_X}
    (h₁ : φ₁ ≫ (tD.truncLEι n).app K_X = F.map ((tC.truncLEι m).app K_Y) ≫ β)
    (h₂ : φ₂ ≫ (tD.truncLEι n).app K_X = F.map ((tC.truncLEι m).app K_Y) ≫ β) :
    φ₁ = φ₂ := by
  rw [← cancel_mono ((tD.truncLEι n).app K_X), h₁, h₂]

/-- Whenever `(tD.truncLEι n₂).app K_X` is a monomorphism, truncation factorizations at degrees
`(m₁, n₁)` and `(m₂, n₂)` with `m₁ ≤ m₂` and `n₁ ≤ n₂` commute strictly with the canonical
truncation transition morphisms `natTransTruncLEOfLE`. -/
theorem HasTruncationFactorization.natTransTruncLEOfLE_comm_of_mono
    {tC : TStructure C} {tD : TStructure D}
    {F : C ⥤ D} {K_Y : C} {K_X : D} {β : F.obj K_Y ⟶ K_X} {m₁ m₂ n₁ n₂ : ℤ}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) [Mono ((tD.truncLEι n₂).app K_X)]
    {φ₁ : F.obj ((tC.truncLE m₁).obj K_Y) ⟶ (tD.truncLE n₁).obj K_X}
    {φ₂ : F.obj ((tC.truncLE m₂).obj K_Y) ⟶ (tD.truncLE n₂).obj K_X}
    (h₁ : φ₁ ≫ (tD.truncLEι n₁).app K_X = F.map ((tC.truncLEι m₁).app K_Y) ≫ β)
    (h₂ : φ₂ ≫ (tD.truncLEι n₂).app K_X = F.map ((tC.truncLEι m₂).app K_Y) ≫ β) :
    φ₁ ≫ (tD.natTransTruncLEOfLE n₁ n₂ hn).app K_X =
      F.map ((tC.natTransTruncLEOfLE m₁ m₂ hm).app K_Y) ≫ φ₂ := by
  rw [← cancel_mono ((tD.truncLEι n₂).app K_X), assoc,
    tD.natTransTruncLEOfLE_ι_app n₁ n₂ hn K_X, h₁, assoc, h₂,
    ← F.map_comp_assoc, tC.natTransTruncLEOfLE_ι_app m₁ m₂ hm K_Y]

end TruncationCompatibility

section FormallySplitMono

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

private lemma isSplitMono_truncLEι_shift_heart (A : t.heart.FullSubcategory) (i n : ℤ) :
    IsSplitMono ((t.truncLEι n).app ((t.heart.ι.obj A)⟦-i⟧)) := by
  have hmem := (t.mem_heart_iff A.obj).1 A.2
  have : t.IsLE (t.heart.ι.obj A) 0 := hmem.1
  have : t.IsGE (t.heart.ι.obj A) 0 := hmem.2
  by_cases hin : i ≤ n
  · have : t.IsLE ((t.heart.ι.obj A)⟦-i⟧) i := t.isLE_shift _ 0 (-i) i (by lia)
    have : t.IsLE ((t.heart.ι.obj A)⟦-i⟧) n := t.isLE_of_le _ i n hin
    exact IsSplitMono.of_iso ((t.truncLEι n).app ((t.heart.ι.obj A)⟦-i⟧))
  · have : t.IsGE ((t.heart.ι.obj A)⟦-i⟧) i := t.isGE_shift _ 0 (-i) i (by lia)
    have : t.IsGE ((t.heart.ι.obj A)⟦-i⟧) (n + 1) := t.isGE_of_ge _ (n + 1) i (by lia)
    have hZ : IsZero ((t.truncLE n).obj ((t.heart.ι.obj A)⟦-i⟧)) :=
      t.isZero_truncLE_obj_of_isGE n (n + 1) rfl _
    exact ⟨⟨{ retraction := 0, id := hZ.eq_of_src _ _ }⟩⟩

/-- For any formally split object `K` (`t.IsFormallySplit K`), every truncation inclusion
`(t.truncLEι n).app K` is a split monomorphism. -/
theorem IsFormallySplit.isSplitMono_truncLEι_app [IsTriangulated C]
    {K : C} (hK : t.IsFormallySplit K) (n : ℤ) :
    IsSplitMono ((t.truncLEι n).app K) := by
  obtain ⟨S, ⟨e⟩⟩ := hK
  let G : S → C := fun i ↦ (t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧
  have hcomp : ∀ i : S, IsSplitMono ((t.truncLEι n).app (G i)) := fun i ↦
    t.isSplitMono_truncLEι_shift_heart ((t.heartCohomology i.1).obj K) i.1 n
  let m : (⨁ G) ⟶ (⨁ ((t.truncLE n).obj ∘ G)) :=
    biproduct.map (f := G) (g := (t.truncLE n).obj ∘ G)
      (fun i ↦ retraction ((t.truncLEι n).app (G i)))
  let r : (⨁ G) ⟶ (t.truncLE n).obj (⨁ G) := m ≫ ((t.truncLE n).mapBiproduct G).inv
  have hr : (t.truncLEι n).app (⨁ G) ≫ r = 𝟙 ((t.truncLE n).obj (⨁ G)) := by
    rw [← cancel_mono ((t.truncLE n).mapBiproduct G).hom, assoc, assoc, Iso.inv_hom_id, comp_id,
      id_comp]
    apply biproduct.hom_ext
    intro i
    have hnat : (t.truncLE n).map (biproduct.π G i) ≫ (t.truncLEι n).app (G i) =
        (t.truncLEι n).app (⨁ G) ≫ biproduct.π G i := by
      simp
    have hproj : ((t.truncLE n).mapBiproduct G).hom ≫
        biproduct.π ((t.truncLE n).obj ∘ G) i =
        (t.truncLE n).map (biproduct.π G i) :=
      biproduct.lift_π _ i
    have hmap : m ≫ biproduct.π ((t.truncLE n).obj ∘ G) i =
        biproduct.π G i ≫ retraction ((t.truncLEι n).app (G i)) :=
      biproduct.map_π _ i
    rw [assoc, hmap, ← assoc, ← hnat, assoc, IsSplitMono.id, comp_id, hproj]
  refine ⟨⟨{ retraction := e.hom ≫ r ≫ (t.truncLE n).map e.inv, id := ?_ }⟩⟩
  have hnat : (t.truncLE n).map e.hom ≫ (t.truncLEι n).app (⨁ G) =
      (t.truncLEι n).app K ≫ e.hom := by
    simp [G]
  rw [← assoc, ← hnat, assoc, ← assoc ((t.truncLEι n).app (⨁ G)), hr, id_comp,
    ← (t.truncLE n).map_comp, e.hom_inv_id, (t.truncLE n).map_id]

/-- For any formally split object `K` (`t.IsFormallySplit K`), every truncation inclusion
`(t.truncLEι n).app K` is a monomorphism. -/
theorem IsFormallySplit.mono_truncLEι_app [IsTriangulated C]
    {K : C} (hK : t.IsFormallySplit K) (n : ℤ) :
    Mono ((t.truncLEι n).app K) := by
  have := hK.isSplitMono_truncLEι_app t n
  infer_instance

end FormallySplitMono

/-! ### 3. Faithful triangulated functor descent of truncation compatibility -/

section FaithfulDescent

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₃} [Category.{v₃} D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']

private lemma tExact_truncGTπ_iso (tD : TStructure D) (tD' : TStructure D')
    (R : D ⥤ D') [R.CommShift ℤ] [R.IsTriangulated] [R.TExact tD tD']
    (n : ℤ) (K : D) :
    ∃ e : R.obj ((tD.truncGT n).obj K) ≅ (tD'.truncGT n).obj (R.obj K),
      R.map ((tD.truncGTπ n).app K) ≫ e.hom = (tD'.truncGTπ n).app (R.obj K) := by
  have h1 : tD'.IsLE (R.obj ((tD.truncLE n).obj K)) n :=
    Functor.RightTExact.isLE_obj R tD tD' ((tD.truncLE n).obj K) n
  have h3 : tD'.IsGE (R.obj ((tD.truncGT n).obj K)) (n + 1) :=
    Functor.LeftTExact.isGE_obj R tD tD' ((tD.truncGT n).obj K) (n + 1)
  have hTR : R.mapTriangle.obj ((tD.triangleLEGT n).obj K) ∈ distTriang D' :=
    R.map_distinguished _ (tD.triangleLEGT_distinguished n K)
  have hTD' : (tD'.triangleLEGT n).obj (R.obj K) ∈ distTriang D' :=
    tD'.triangleLEGT_distinguished n (R.obj K)
  have h1' : tD'.IsLE ((tD'.triangleLEGT n).obj (R.obj K)).obj₁ n :=
    inferInstanceAs (tD'.IsLE ((tD'.truncLE n).obj (R.obj K)) n)
  have h3' : tD'.IsGE ((tD'.triangleLEGT n).obj (R.obj K)).obj₃ (n + 1) :=
    inferInstanceAs (tD'.IsGE ((tD'.truncGT n).obj (R.obj K)) (n + 1))
  obtain ⟨eT, heT₂⟩ := tD'.triangle_iso_exists hTR hTD' (Iso.refl (R.obj K)) n (n + 1)
    h1 h3 h1' h3' (by lia)
  let e : R.obj ((tD.truncGT n).obj K) ≅ (tD'.truncGT n).obj (R.obj K) :=
    { hom := eT.hom.hom₃
      inv := eT.inv.hom₃
      hom_inv_id := congrArg TriangleMorphism.hom₃ eT.hom_inv_id
      inv_hom_id := congrArg TriangleMorphism.hom₃ eT.inv_hom_id }
  refine ⟨e, ?_⟩
  have hcomm := eT.hom.comm₂
  rw [heT₂] at hcomm
  have hcomm' : R.map ((tD.truncGTπ n).app K) ≫ e.hom =
      𝟙 (R.obj K) ≫ (tD'.truncGTπ n).app (R.obj K) := hcomm
  rwa [id_comp] at hcomm'

/-- **Triangulated descent of truncation factorization**: if `R : D ⥤ D'` is a `$t$`-exact
triangulated functor that is injective on morphisms
`F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncGT n).obj K_X`, then `(F, β)` admits an
`(m, n)`-truncation factorization if and only if `(F ⋙ R, R.map β)` does. -/
theorem hasTruncationFactorization_iff_of_tExact_injective
    (tC : TStructure C) (tD : TStructure D) (tD' : TStructure D')
    (F : C ⥤ D) (R : D ⥤ D') [R.CommShift ℤ] [R.IsTriangulated] [R.TExact tD tD']
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ)
    (hR : Function.Injective
      (R.map : (F.obj ((tC.truncLE m).obj K_Y) ⟶ (tD.truncGT n).obj K_X) → _)) :
    HasTruncationFactorization tC tD F β m n ↔
      HasTruncationFactorization tC tD' (F ⋙ R) (R.map β) m n := by
  rw [hasTruncationFactorization_iff_comp_truncGTπ_eq_zero,
    hasTruncationFactorization_iff_comp_truncGTπ_eq_zero]
  obtain ⟨e, he⟩ := tExact_truncGTπ_iso tD tD' R n K_X
  have hobs :
      (F ⋙ R).map ((tC.truncLEι m).app K_Y) ≫ R.map β ≫ (tD'.truncGTπ n).app (R.obj K_X) =
        R.map (F.map ((tC.truncLEι m).app K_Y) ≫ β ≫ (tD.truncGTπ n).app K_X) ≫ e.hom := by
    rw [← he, Functor.comp_map, ← R.map_comp_assoc, ← R.map_comp_assoc, assoc]
  rw [hobs]
  have h1 : R.map (F.map ((tC.truncLEι m).app K_Y) ≫ β ≫ (tD.truncGTπ n).app K_X) ≫ e.hom = 0 ↔
      R.map (F.map ((tC.truncLEι m).app K_Y) ≫ β ≫ (tD.truncGTπ n).app K_X) = 0 :=
    IsIso.comp_right_eq_zero _ e.hom
  rw [h1, ← R.map_zero, hR.eq_iff]

/-- **Faithful `$t$`-exact descent of truncation factorization**: if `R : D ⥤ D'` is a faithful
`$t$`-exact triangulated functor, then `(F, β)` admits an `(m, n)`-truncation factorization if and
only if `(F ⋙ R, R.map β)` does. -/
theorem hasTruncationFactorization_iff_of_tExact_faithful
    (tC : TStructure C) (tD : TStructure D) (tD' : TStructure D')
    (F : C ⥤ D) (R : D ⥤ D') [R.CommShift ℤ] [R.IsTriangulated] [R.TExact tD tD'] [R.Faithful]
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (m n : ℤ) :
    HasTruncationFactorization tC tD F β m n ↔
      HasTruncationFactorization tC tD' (F ⋙ R) (R.map β) m n :=
  hasTruncationFactorization_iff_of_tExact_injective tC tD tD' F R β m n
    fun _ _ h ↦ R.map_injective h

/-- **Faithful `$t$`-exact descent of truncation compatibility with defect**: a faithful `$t$`-exact
triangulated functor `R : D ⥤ D'` reflects and preserves `IsTruncationCompatibleWithDefect`. -/
theorem isTruncationCompatibleWithDefect_iff_of_tExact_faithful
    (tC : TStructure C) (tD : TStructure D) (tD' : TStructure D')
    (F : C ⥤ D) (R : D ⥤ D') [R.CommShift ℤ] [R.IsTriangulated] [R.TExact tD tD'] [R.Faithful]
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X κ : ℤ) :
    IsTruncationCompatibleWithDefect tC tD F β d_Y d_X κ ↔
      IsTruncationCompatibleWithDefect tC tD' (F ⋙ R) (R.map β) d_Y d_X κ := by
  simp only [IsTruncationCompatibleWithDefect,
    hasTruncationFactorization_iff_of_tExact_faithful tC tD tD' F R β]

/-- **Faithful `$t$`-exact descent of zero-defect truncation compatibility**: a faithful `$t$`-exact
triangulated functor `R : D ⥤ D'` reflects and preserves `IsTruncationCompatible`. -/
theorem isTruncationCompatible_iff_of_tExact_faithful
    (tC : TStructure C) (tD : TStructure D) (tD' : TStructure D')
    (F : C ⥤ D) (R : D ⥤ D') [R.CommShift ℤ] [R.IsTriangulated] [R.TExact tD tD'] [R.Faithful]
    {K_Y : C} {K_X : D} (β : F.obj K_Y ⟶ K_X) (d_Y d_X : ℤ) :
    IsTruncationCompatible tC tD F β d_Y d_X ↔
      IsTruncationCompatible tC tD' (F ⋙ R) (R.map β) d_Y d_X := by
  rw [isTruncationCompatible_iff_defect_zero, isTruncationCompatible_iff_defect_zero]
  exact isTruncationCompatibleWithDefect_iff_of_tExact_faithful tC tD tD' F R β d_Y d_X 0

end FaithfulDescent

end CategoryTheory.Triangulated.TStructure

/-! ### 4. Iterative Rees / filtered-tower obstruction lowering -/

namespace CategoryTheory.Triangulated

section TowerDef

variable {T : Type u} [Category.{v} T]

/-- Auxiliary `ℕ`-step transition composition along a `ℤ`-indexed tower `N : ℤ → T`. -/
def towerTransitionAux {N : ℤ → T} (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (s₀ : ℤ) :
    ∀ k : ℕ, N s₀ ⟶ N (s₀ + k)
  | 0 => eqToHom (by simp)
  | k + 1 =>
    towerTransitionAux step s₀ k ≫
      eqToHom (by congr 1; lia) ≫ step (s₀ + (k + 1 : ℕ))

/-- Iterated transition morphism `N s₀ ⟶ N s₁` along a `ℤ`-indexed tower `N : ℤ → T` with steps
`step s : N (s - 1) ⟶ N s`, defined for any `s₀ ≤ s₁` by composing `(s₁ - s₀).toNat` consecutive
step morphisms. -/
def towerTransition {N : ℤ → T} (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (s₀ s₁ : ℤ) (h : s₀ ≤ s₁) :
    N s₀ ⟶ N s₁ :=
  towerTransitionAux step s₀ (s₁ - s₀).toNat ≫ eqToHom (by congr 1; lia)

private lemma towerTransitionAux_eq {N : ℤ → T} (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (s₀ : ℤ)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {s₁ : ℤ} (h₁ : N (s₀ + k₁) = N s₁) (h₂ : N (s₀ + k₂) = N s₁) :
    towerTransitionAux step s₀ k₁ ≫ eqToHom h₁ = towerTransitionAux step s₀ k₂ ≫ eqToHom h₂ := by
  subst hk
  rfl

/-- At `s₀ = s₁`, the iterated tower transition `towerTransition step s₀ s₀ le_rfl` is
`𝟙 (N s₀)`. -/
@[simp]
lemma towerTransition_refl {N : ℤ → T} (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (s₀ : ℤ) :
    towerTransition step s₀ s₀ le_rfl = 𝟙 (N s₀) := by
  unfold towerTransition
  rw [towerTransitionAux_eq step s₀ (k₂ := 0) (by simp) _ (by simp)]
  simp [towerTransitionAux]

/-- Right one-step recurrence for `towerTransition`: composing `towerTransition step s₀ (s₁ - 1)`
with `step s₁` equals `towerTransition step s₀ s₁`. -/
lemma towerTransition_step_right {N : ℤ → T} (step : ∀ s : ℤ, N (s - 1) ⟶ N s)
    {s₀ s₁ : ℤ} (h : s₀ ≤ s₁ - 1) :
    towerTransition step s₀ (s₁ - 1) h ≫ step s₁ =
      towerTransition step s₀ s₁ (by lia) := by
  have hk : (s₁ - s₀).toNat = (s₁ - 1 - s₀).toNat + 1 := by lia
  have hstep : ∀ (a b : ℤ) (hab : a = b),
      eqToHom (congrArg (fun x ↦ N (x - 1)) hab.symm) ≫ step a =
        step b ≫ eqToHom (congrArg N hab.symm) := by
    intro a b hab
    subst hab
    simp
  unfold towerTransition
  rw [towerTransitionAux_eq step s₀ hk _ (by congr 1; lia)]
  simp only [towerTransitionAux, assoc]
  have h1 : s₀ + ↑((s₁ - 1 - s₀).toNat + 1) = s₁ := by lia
  have h2 := hstep (s₀ + ↑((s₁ - 1 - s₀).toNat + 1)) s₁ h1
  have h3 : eqToHom (by congr 1; lia :
        N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₀ + ↑((s₁ - 1 - s₀).toNat + 1) - 1)) ≫
      step (s₀ + ↑((s₁ - 1 - s₀).toNat + 1)) ≫ eqToHom (congrArg N h1) =
      eqToHom (by congr 1; lia : N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₁ - 1)) ≫ step s₁ := by
    calc eqToHom (by congr 1; lia :
            N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₀ + ↑((s₁ - 1 - s₀).toNat + 1) - 1)) ≫
          step (s₀ + ↑((s₁ - 1 - s₀).toNat + 1)) ≫ eqToHom (congrArg N h1)
        = (eqToHom (by congr 1; lia : N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₁ - 1)) ≫
            eqToHom (congrArg (fun x ↦ N (x - 1)) h1.symm)) ≫
          step (s₀ + ↑((s₁ - 1 - s₀).toNat + 1)) ≫ eqToHom (congrArg N h1) := by
          rw [eqToHom_trans]
      _ = eqToHom (by congr 1; lia : N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₁ - 1)) ≫
          (eqToHom (congrArg (fun x ↦ N (x - 1)) h1.symm) ≫
            step (s₀ + ↑((s₁ - 1 - s₀).toNat + 1))) ≫ eqToHom (congrArg N h1) := by
          simp only [assoc]
      _ = eqToHom (by congr 1; lia : N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₁ - 1)) ≫
          step s₁ ≫ eqToHom (congrArg N h1.symm) ≫ eqToHom (congrArg N h1) := by
          rw [h2, assoc]
      _ = eqToHom (by congr 1; lia : N (s₀ + ↑(s₁ - 1 - s₀).toNat) = N (s₁ - 1)) ≫ step s₁ := by
          rw [eqToHom_trans, eqToHom_refl, comp_id]
  rw [h3]

end TowerDef

section ReesTower

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- **Single-step lifting characterization**: in a distinguished triangle
`N (s - 1) ⟶ N s ⟶ gr s ⟶ (N (s - 1))⟦1⟧`, a morphism `φ : M ⟶ N s` lifts along `step s` if and
only if its obstruction `φ ≫ proj s : M ⟶ gr s` vanishes. -/
theorem exists_comp_step_eq_iff {N gr : ℤ → T}
    (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (proj : ∀ s : ℤ, N s ⟶ gr s)
    (conn : ∀ s : ℤ, gr s ⟶ (N (s - 1))⟦(1 : ℤ)⟧)
    (hdist : ∀ s : ℤ, Triangle.mk (step s) (proj s) (conn s) ∈ distTriang T)
    {M : T} (s : ℤ) (φ : M ⟶ N s) :
    (∃ ψ : M ⟶ N (s - 1), ψ ≫ step s = φ) ↔ φ ≫ proj s = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    have h12 : step s ≫ proj s = 0 := comp_distTriang_mor_zero₁₂ _ (hdist s)
    rw [assoc, h12, comp_zero]
  · intro hzero
    obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₂ _ (hdist s) φ hzero
    exact ⟨ψ, hψ.symm⟩

/-- **Single-step obstruction lowering**: if `Subsingleton (M ⟶ gr s)` holds in a distinguished
triangle `N (s - 1) ⟶ N s ⟶ gr s ⟶ (N (s - 1))⟦1⟧`, then every morphism `φ : M ⟶ N s` lifts along
`step s : N (s - 1) ⟶ N s`. -/
theorem exists_comp_step_of_subsingleton {N gr : ℤ → T}
    (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (proj : ∀ s : ℤ, N s ⟶ gr s)
    (conn : ∀ s : ℤ, gr s ⟶ (N (s - 1))⟦(1 : ℤ)⟧)
    (hdist : ∀ s : ℤ, Triangle.mk (step s) (proj s) (conn s) ∈ distTriang T)
    {M : T} (s : ℤ) [Subsingleton (M ⟶ gr s)] (φ : M ⟶ N s) :
    ∃ ψ : M ⟶ N (s - 1), ψ ≫ step s = φ :=
  (exists_comp_step_eq_iff step proj conn hdist s φ).2 (Subsingleton.elim _ _)

/-- **Multi-step inductive Rees obstruction lowering**: for any `s₀ ≤ s₁`, if
`Subsingleton (M ⟶ gr s)` holds for every integer `s` with `s₀ < s ≤ s₁`, then every morphism
`φ : M ⟶ N s₁` factors through `towerTransition step s₀ s₁ : N s₀ ⟶ N s₁`. -/
theorem exists_comp_towerTransition_of_subsingleton {N gr : ℤ → T}
    (step : ∀ s : ℤ, N (s - 1) ⟶ N s) (proj : ∀ s : ℤ, N s ⟶ gr s)
    (conn : ∀ s : ℤ, gr s ⟶ (N (s - 1))⟦(1 : ℤ)⟧)
    (hdist : ∀ s : ℤ, Triangle.mk (step s) (proj s) (conn s) ∈ distTriang T)
    {M : T} {s₀ s₁ : ℤ} (h : s₀ ≤ s₁)
    (hvan : ∀ s : ℤ, s₀ < s → s ≤ s₁ → Subsingleton (M ⟶ gr s))
    (φ : M ⟶ N s₁) :
    ∃ ψ : M ⟶ N s₀, ψ ≫ towerTransition step s₀ s₁ h = φ := by
  have main : ∀ (k : ℕ) (t : ℤ) (ht : s₀ ≤ t) (_ : t - s₀ = k)
      (_ : ∀ s : ℤ, s₀ < s → s ≤ t → Subsingleton (M ⟶ gr s)) (f : M ⟶ N t),
      ∃ ψ : M ⟶ N s₀, ψ ≫ towerTransition step s₀ t ht = f := by
    intro k
    induction k with
    | zero =>
      intro t ht hlen _ f
      have hts : t = s₀ := by lia
      subst hts
      exact ⟨f, by rw [towerTransition_refl, comp_id]⟩
    | succ k ih =>
      intro t ht hlen hvt f
      have hlt : s₀ < t := by lia
      have hle' : s₀ ≤ t - 1 := by lia
      have := hvt t hlt le_rfl
      obtain ⟨f₁, hf₁⟩ := exists_comp_step_of_subsingleton step proj conn hdist t f
      obtain ⟨ψ, hψ⟩ := ih (t - 1) hle' (by lia) (fun s hs₁ hs₂ ↦ hvt s hs₁ (by lia)) f₁
      refine ⟨ψ, ?_⟩
      rw [← towerTransition_step_right step hle', ← assoc, hψ, hf₁]
  exact main (s₁ - s₀).toNat s₁ h (by lia) hvan φ

end ReesTower

/-! ### 5. Ext-vanishing below a threshold, recollement glueing, and bounded $t$-induction -/

section ExtVanishingDef

variable {D : Type u} [Category.{v} D] [HasShift D ℤ]

/-- Ext-vanishing below `c : ℤ` between objects `X` and `Y` in a category with `ℤ`-shift:
for every integer `e < c`, `Hom_D(X, Y⟦e⟧)` is a subsingleton (i.e. vanishes). -/
def HasExtVanishingBelow (X Y : D) (c : ℤ) : Prop :=
  ∀ e : ℤ, e < c → Subsingleton (X ⟶ Y⟦e⟧)

/-- Definitional expansion of `HasExtVanishingBelow`. -/
lemma hasExtVanishingBelow_def (X Y : D) (c : ℤ) :
    HasExtVanishingBelow X Y c = (∀ e : ℤ, e < c → Subsingleton (X ⟶ Y⟦e⟧)) := rfl

/-- Characterization of `HasExtVanishingBelow` via subsingleton shifted Hom-sets. -/
@[grind =]
lemma hasExtVanishingBelow_iff (X Y : D) (c : ℤ) :
    HasExtVanishingBelow X Y c ↔ ∀ e : ℤ, e < c → Subsingleton (X ⟶ Y⟦e⟧) := Iff.rfl

/-- Lowering the Ext-vanishing threshold preserves `HasExtVanishingBelow`. -/
theorem HasExtVanishingBelow.mono {X Y : D} {c₁ c₂ : ℤ}
    (h : HasExtVanishingBelow X Y c₂) (hc : c₁ ≤ c₂) :
    HasExtVanishingBelow X Y c₁ :=
  fun e he ↦ h e (lt_of_lt_of_le he hc)

end ExtVanishingDef

section ExtVanishingBasic

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]

/-- Equivalent elementwise zero characterization of `HasExtVanishingBelow`. -/
lemma hasExtVanishingBelow_iff_forall_eq_zero (X Y : D) (c : ℤ) :
    HasExtVanishingBelow X Y c ↔ ∀ e : ℤ, e < c → ∀ f : X ⟶ Y⟦e⟧, f = 0 := by
  refine ⟨fun h e he f ↦ (h e he).elim f 0, fun h e he ↦ ⟨fun f g ↦ ?_⟩⟩
  rw [h e he f, h e he g]

/-- Ext-vanishing below `c` is invariant under isomorphism in the first argument. -/
theorem HasExtVanishingBelow.of_iso_left {X₁ X₂ Y : D} {c : ℤ} (e : X₁ ≅ X₂)
    (h : HasExtVanishingBelow X₁ Y c) : HasExtVanishingBelow X₂ Y c := by
  rw [hasExtVanishingBelow_iff_forall_eq_zero] at h ⊢
  intro k hk f
  have h0 : e.hom ≫ f = 0 := h k hk (e.hom ≫ f)
  rw [← cancel_epi e.hom, h0, comp_zero]

/-- Ext-vanishing below `c` is invariant under isomorphism in the second argument. -/
theorem HasExtVanishingBelow.of_iso_right {X Y₁ Y₂ : D} {c : ℤ} (e : Y₁ ≅ Y₂)
    (h : HasExtVanishingBelow X Y₁ c) : HasExtVanishingBelow X Y₂ c := by
  rw [hasExtVanishingBelow_iff_forall_eq_zero] at h ⊢
  intro k hk f
  have h0 : f ≫ ((shiftFunctor D k).mapIso e).inv = 0 := h k hk _
  rw [← cancel_mono ((shiftFunctor D k).mapIso e).inv, h0, zero_comp]

/-- Zero objects in the first argument satisfy `HasExtVanishingBelow` for every threshold `c`. -/
theorem hasExtVanishingBelow_of_isZero_left {X Y : D} (hX : IsZero X) (c : ℤ) :
    HasExtVanishingBelow X Y c :=
  (hasExtVanishingBelow_iff_forall_eq_zero X Y c).2 fun _ _ f ↦ hX.eq_of_src f 0

/-- Zero objects in the second argument satisfy `HasExtVanishingBelow` for every threshold `c`. -/
theorem hasExtVanishingBelow_of_isZero_right [∀ n : ℤ, (shiftFunctor D n).Additive]
    {X Y : D} (hY : IsZero Y) (c : ℤ) :
    HasExtVanishingBelow X Y c :=
  (hasExtVanishingBelow_iff_forall_eq_zero X Y c).2 fun e _ f ↦
    ((shiftFunctor D e).map_isZero hY).eq_of_tgt f 0

end ExtVanishingBasic

section ExtVanishingTriang

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Distinguished-triangle closure in the first argument**: if `T ∈ distTriang D` and both
`T.obj₁` and `T.obj₃` have Ext-vanishing below `c` against `Y`, then so does `T.obj₂`. -/
theorem HasExtVanishingBelow.of_distTriang_left {T : Triangle D} (hT : T ∈ distTriang D)
    {Y : D} {c : ℤ}
    (h₁ : HasExtVanishingBelow T.obj₁ Y c) (h₃ : HasExtVanishingBelow T.obj₃ Y c) :
    HasExtVanishingBelow T.obj₂ Y c := by
  rw [hasExtVanishingBelow_iff_forall_eq_zero] at h₁ h₃ ⊢
  intro e he f
  obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT f (h₁ e he (T.mor₁ ≫ f))
  rw [hg, h₃ e he g, comp_zero]

/-- **Distinguished-triangle closure in the second argument**: if `T ∈ distTriang D` and `X` has
Ext-vanishing below `c` against both `T.obj₁` and `T.obj₃`, then `X` has Ext-vanishing below `c`
against `T.obj₂`. -/
theorem HasExtVanishingBelow.of_distTriang_right {T : Triangle D} (hT : T ∈ distTriang D)
    {X : D} {c : ℤ}
    (h₁ : HasExtVanishingBelow X T.obj₁ c) (h₃ : HasExtVanishingBelow X T.obj₃ c) :
    HasExtVanishingBelow X T.obj₂ c := by
  rw [hasExtVanishingBelow_iff_forall_eq_zero] at h₁ h₃ ⊢
  intro e he f
  have hTe := Triangle.shift_distinguished T hT e
  have hf2 : f ≫ (T⟦e⟧).mor₂ = 0 := h₃ e he (f ≫ (T⟦e⟧).mor₂)
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hTe f hf2
  have hg0 : g = 0 := h₁ e he g
  rw [hg, hg0, zero_comp]
  rfl

end ExtVanishingTriang

section RecollementExt

variable {D_Z : Type u₁} [Category.{v₁} D_Z] [Preadditive D_Z] [HasZeroObject D_Z]
  [HasShift D_Z ℤ] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [Pretriangulated D_Z]
  {D_X : Type u₂} [Category.{v₂} D_X] [Preadditive D_X] [HasZeroObject D_X]
  [HasShift D_X ℤ] [∀ n : ℤ, (shiftFunctor D_X n).Additive] [Pretriangulated D_X]
  {D_U : Type u₃} [Category.{v₃} D_U] [Preadditive D_U] [HasZeroObject D_U]
  [HasShift D_U ℤ] [∀ n : ℤ, (shiftFunctor D_U n).Additive] [Pretriangulated D_U]

/-- **Recollement glueing of Ext-vanishing**: in a triangulated recollement
`R : Recollement D_Z D_X D_U`, if `HasExtVanishingBelow (R.jStar.obj X) (R.jStar.obj Y) c` and
`HasExtVanishingBelow (R.iStar.obj X) (R.iShriek.obj Y) c`, then `HasExtVanishingBelow X Y c`. -/
theorem Recollement.hasExtVanishingBelow_of_recollement (R : Recollement D_Z D_X D_U)
    {X Y : D_X} {c : ℤ}
    (hU : HasExtVanishingBelow (R.jStar.obj X) (R.jStar.obj Y) c)
    (hZ : HasExtVanishingBelow (R.iStar.obj X) (R.iShriek.obj Y) c) :
    HasExtVanishingBelow X Y c := by
  have h1 : HasExtVanishingBelow (R.jShriek.obj (R.jStar.obj X)) Y c := by
    rw [hasExtVanishingBelow_iff_forall_eq_zero] at hU ⊢
    intro e he f
    apply (R.adjJShriekJStar.homEquiv _ _).injective
    have hzero : R.adjJShriekJStar.homEquiv _ _ (0 : R.jShriek.obj (R.jStar.obj X) ⟶ Y⟦e⟧) = 0 := by
      simp [Adjunction.homEquiv_unit]
    rw [hzero]
    have h0 : R.adjJShriekJStar.homEquiv _ _ f ≫ (R.jStar.commShiftIso e).hom.app Y = 0 :=
      hU e he _
    rw [← cancel_mono ((R.jStar.commShiftIso e).hom.app Y), h0, zero_comp]
  have h3 : HasExtVanishingBelow (R.iLowerStar.obj (R.iStar.obj X)) Y c := by
    rw [hasExtVanishingBelow_iff_forall_eq_zero] at hZ ⊢
    intro e he f
    apply (R.adjILowerStarIShriek.homEquiv _ _).injective
    have hzero :
        R.adjILowerStarIShriek.homEquiv _ _ (0 : R.iLowerStar.obj (R.iStar.obj X) ⟶ Y⟦e⟧) = 0 := by
      simp [Adjunction.homEquiv_unit]
    rw [hzero]
    have h0 : R.adjILowerStarIShriek.homEquiv _ _ f ≫ (R.iShriek.commShiftIso e).hom.app Y = 0 :=
      hZ e he _
    rw [← cancel_mono ((R.iShriek.commShiftIso e).hom.app Y), h0, zero_comp]
  exact HasExtVanishingBelow.of_distTriang_left (R.distTriang₁ X) h1 h3

end RecollementExt

section BoundedTInduction

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

private lemma truncGE_iso_shifted_heartCohomology (t : TStructure D) (X : D) (b : ℤ) [t.IsLE X b] :
    Nonempty ((t.truncGE b).obj X ≅ (t.heart.ι.obj ((t.heartCohomology b).obj X))⟦-b⟧) := by
  have : t.IsLE (X⟦b⟧) 0 := t.isLE_shift X b b 0 (by lia)
  have eH : (t.truncGE 0).obj (X⟦b⟧) ≅ t.heart.ι.obj ((t.heartCohomology b).obj X) :=
    ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (X⟦b⟧)))).symm
  let Tsh := (Triangle.shiftFunctor D b).obj ((t.triangleLEGE (b - 1) b (by lia)).obj X)
  have hTsh : Tsh ∈ distTriang D :=
    Triangle.shift_distinguished _ (t.triangleLEGE_distinguished (b - 1) b (by lia) X) b
  have hLE1 : t.IsLE Tsh.obj₁ (-1) :=
    t.isLE_shift ((t.truncLE (b - 1)).obj X) (b - 1) b (-1) (by lia)
  have hGE3 : t.IsGE Tsh.obj₃ 0 :=
    t.isGE_shift ((t.truncGE b).obj X) b b 0 (by lia)
  obtain ⟨eT, _⟩ := t.triangle_iso_exists hTsh (t.triangleLTGE_distinguished 0 (X⟦b⟧))
    (Iso.refl (X⟦b⟧)) (-1) 0 hLE1 hGE3
    (t.isLE_truncLT_obj (X⟦b⟧) 0 (-1) (by lia)) inferInstance (by lia)
  have eGE : ((t.truncGE b).obj X)⟦b⟧ ≅ t.heart.ι.obj ((t.heartCohomology b).obj X) :=
    Triangle.π₃.mapIso eT ≪≫ eH
  exact ⟨(shiftEquiv D b).unitIso.app ((t.truncGE b).obj X) ≪≫ (shiftFunctor D (-b)).mapIso eGE⟩

private lemma isIso_heartCohomology_truncLEι_of_le (t : TStructure D) (X : D) {b u : ℤ}
    (hub : u ≤ b - 1) :
    IsIso ((t.heartCohomology u).map ((t.truncLEι (b - 1)).app X)) := by
  have hT := t.triangleLEGE_distinguished (b - 1) b (by lia) X
  have hTsh := Triangle.shift_distinguished _ hT u
  have h3ge : t.IsGE (((t.truncGE b).obj X)⟦u⟧) 1 := by
    have := t.isGE_shift ((t.truncGE b).obj X) b u (b - u) (by lia)
    exact t.isGE_of_ge _ 1 (b - u) (by lia)
  have hIsoLE : IsIso ((t.truncLE 0).map (((t.truncLEι (b - 1)).app X)⟦u⟧')) := by
    have h := t.isIso₁_truncLE_map_of_isGE _ hTsh 0 1 rfl h3ge
    change IsIso ((t.truncLE 0).map (u.negOnePow • (((t.truncLEι (b - 1)).app X)⟦u⟧'))) at h
    rw [Units.smul_def, Functor.map_zsmul] at h
    rcases Int.units_eq_one_or u.negOnePow with hu | hu
    · rwa [hu, Units.val_one, one_zsmul] at h
    · rw [hu, Units.val_neg, Units.val_one, neg_one_zsmul] at h
      exact ⟨⟨-inv (-((t.truncLE 0).map (((t.truncLEι (b - 1)).app X)⟦u⟧'))),
        by rw [Preadditive.comp_neg, ← Preadditive.neg_comp, IsIso.hom_inv_id],
        by rw [Preadditive.neg_comp, ← Preadditive.comp_neg, IsIso.inv_hom_id]⟩⟩
  exact (ObjectProperty.isIso_hom_iff _).1 ((t.truncGE 0).map_isIso _)

private lemma hasExtVanishingBelow_left_induction (t : TStructure D) (Y : D) (c : ℤ) :
    ∀ (k : ℕ) (a b : ℤ) (X : D) [t.IsGE X a] [t.IsLE X b],
      b - a < k →
      (∀ u : ℤ, a ≤ u → u ≤ b →
        HasExtVanishingBelow ((t.heart.ι.obj ((t.heartCohomology u).obj X))⟦-u⟧) Y c) →
      HasExtVanishingBelow X Y c := by
  intro k
  induction k with
  | zero =>
    intro a b X _ _ hlen _
    exact hasExtVanishingBelow_of_isZero_left (t.isZero X b a (by lia)) c
  | succ k ih =>
    intro a b X _ _ hlen hH
    by_cases hba : b < a
    · exact hasExtVanishingBelow_of_isZero_left (t.isZero X b a hba) c
    · have hT := t.triangleLEGE_distinguished (b - 1) b (by lia) X
      obtain ⟨eGE⟩ := truncGE_iso_shifted_heartCohomology t X b
      have h3 : HasExtVanishingBelow ((t.truncGE b).obj X) Y c :=
        (hH b (by lia) le_rfl).of_iso_left eGE.symm
      have h1 : HasExtVanishingBelow ((t.truncLE (b - 1)).obj X) Y c := by
        refine ih a (b - 1) ((t.truncLE (b - 1)).obj X) (by lia) fun u hau hub ↦ ?_
        have hIso : IsIso ((t.heartCohomology u).map ((t.truncLEι (b - 1)).app X)) :=
          isIso_heartCohomology_truncLEι_of_le t X hub
        let eCoh : (t.heart.ι.obj ((t.heartCohomology u).obj ((t.truncLE (b - 1)).obj X)))⟦-u⟧ ≅
            (t.heart.ι.obj ((t.heartCohomology u).obj X))⟦-u⟧ :=
          (shiftFunctor D (-u)).mapIso (t.heart.ι.mapIso
            (asIso ((t.heartCohomology u).map ((t.truncLEι (b - 1)).app X))))
        exact (hH u hau (by lia)).of_iso_left eCoh.symm
      exact HasExtVanishingBelow.of_distTriang_left hT h1 h3

private lemma hasExtVanishingBelow_right_induction (t : TStructure D) (X : D) (c : ℤ) :
    ∀ (k : ℕ) (a b : ℤ) (Y : D) [t.IsGE Y a] [t.IsLE Y b],
      b - a < k →
      (∀ v : ℤ, a ≤ v → v ≤ b →
        HasExtVanishingBelow X ((t.heart.ι.obj ((t.heartCohomology v).obj Y))⟦-v⟧) c) →
      HasExtVanishingBelow X Y c := by
  intro k
  induction k with
  | zero =>
    intro a b Y _ _ hlen _
    exact hasExtVanishingBelow_of_isZero_right (t.isZero Y b a (by lia)) c
  | succ k ih =>
    intro a b Y _ _ hlen hH
    by_cases hba : b < a
    · exact hasExtVanishingBelow_of_isZero_right (t.isZero Y b a hba) c
    · have hT := t.triangleLEGE_distinguished (b - 1) b (by lia) Y
      obtain ⟨eGE⟩ := truncGE_iso_shifted_heartCohomology t Y b
      have h3 : HasExtVanishingBelow X ((t.truncGE b).obj Y) c :=
        (hH b (by lia) le_rfl).of_iso_right eGE.symm
      have h1 : HasExtVanishingBelow X ((t.truncLE (b - 1)).obj Y) c := by
        refine ih a (b - 1) ((t.truncLE (b - 1)).obj Y) (by lia) fun v hav hvb ↦ ?_
        have hIso : IsIso ((t.heartCohomology v).map ((t.truncLEι (b - 1)).app Y)) :=
          isIso_heartCohomology_truncLEι_of_le t Y hvb
        let eCoh : (t.heart.ι.obj ((t.heartCohomology v).obj ((t.truncLE (b - 1)).obj Y)))⟦-v⟧ ≅
            (t.heart.ι.obj ((t.heartCohomology v).obj Y))⟦-v⟧ :=
          (shiftFunctor D (-v)).mapIso (t.heart.ι.mapIso
            (asIso ((t.heartCohomology v).map ((t.truncLEι (b - 1)).app Y))))
        exact (hH v hav (by lia)).of_iso_right eCoh.symm
      exact HasExtVanishingBelow.of_distTriang_right hT h1 h3

/-- **Bounded `$t$`-truncation Ext-vanishing induction**: if `X ∈ D^{≥ a} ∩ D^{≤ b}` and
`Y ∈ D^{≥ a'} ∩ D^{≤ b'}`, and every pair of shifted `$t$`-cohomology objects
`(ι (H^u_t X))⟦-u⟧` (`a ≤ u ≤ b`) and `(ι (H^v_t Y))⟦-v⟧` (`a' ≤ v ≤ b'`) satisfies
`HasExtVanishingBelow ... c`, then `HasExtVanishingBelow X Y c`. -/
theorem TStructure.hasExtVanishingBelow_of_heartCohomology (t : TStructure D)
    {X Y : D} (a b a' b' c : ℤ) [t.IsGE X a] [t.IsLE X b] [t.IsGE Y a'] [t.IsLE Y b']
    (hH : ∀ u : ℤ, a ≤ u → u ≤ b → ∀ v : ℤ, a' ≤ v → v ≤ b' →
      HasExtVanishingBelow
        ((t.heart.ι.obj ((t.heartCohomology u).obj X))⟦-u⟧)
        ((t.heart.ι.obj ((t.heartCohomology v).obj Y))⟦-v⟧) c) :
    HasExtVanishingBelow X Y c := by
  refine hasExtVanishingBelow_left_induction t Y c (b - a + 1).toNat a b X (by lia)
    fun u hau hub ↦ ?_
  exact hasExtVanishingBelow_right_induction t
    ((t.heart.ι.obj ((t.heartCohomology u).obj X))⟦-u⟧) c (b' - a' + 1).toNat a' b' Y (by lia)
    fun v hav hvb ↦ hH u hau hub v hav hvb

end BoundedTInduction

end CategoryTheory.Triangulated

/-! ### 6. Monoidal diagonal compatibility, multiplicativity, and `ℓ`-fold iteration -/

namespace CategoryTheory.Triangulated.TStructure

section MonoidalBasic

open MonoidalCategory

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- Left-associated iterated tensor power of `K` matching the parenthesization of
`iteratedTensorObj`. -/
def iteratedTensorSelf (K : D) : List ℤ → D
  | [] => K
  | _ :: rest => iteratedTensorSelf K rest ⊗ K

/-- Left-associated iterated multiplication `iteratedTensorSelf K rs ⟶ K` induced by a binary
multiplication `μ : K ⊗ K ⟶ K`. -/
def iteratedMul {K : D} (μ : K ⊗ K ⟶ K) : (rs : List ℤ) → iteratedTensorSelf K rs ⟶ K
  | [] => 𝟙 K
  | _ :: rest => (iteratedMul μ rest ⊗ₘ 𝟙 K) ≫ μ

/-- **Base evaluation** of `iteratedMul` on an empty tail. -/
@[simp]
lemma iteratedMul_nil {K : D} (μ : K ⊗ K ⟶ K) :
    iteratedMul μ [] = 𝟙 K := rfl

/-- **Cons evaluation** of `iteratedMul`. -/
@[simp]
lemma iteratedMul_cons {K : D} (μ : K ⊗ K ⟶ K) (s : ℤ) (rest : List ℤ) :
    iteratedMul μ (s :: rest) = (iteratedMul μ rest ⊗ₘ 𝟙 K) ≫ μ := rfl

end MonoidalBasic

section TruncLEEqToHom

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

private lemma eqToHom_truncLEι (t : TStructure D) (K : D) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg (fun n : ℤ ↦ (t.truncLE n).obj K) h) ≫ (t.truncLEι b).app K =
      (t.truncLEι a).app K := by
  subst h
  simp

end TruncLEEqToHom

section MonoidalMultiplicativity

open MonoidalCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]

/-- **Binary diagonal-to-multiplicativity transfer**: in a monoidal pretriangulated category `D`
with `$t$`-structure `t`, if `(t.truncLE r).obj K ⊗ (t.truncLE s).obj K` lies in `D^{≤ r + s}` and
the binary multiplication `μ : K ⊗ K ⟶ K` admits a truncation factorization
`(r + s, r + s - d + κ)` along the identity functor, then the restricted multiplication
`((t.truncLEι r).app K ⊗ₘ (t.truncLEι s).app K) ≫ μ` factors through
`(t.truncLEι (r + s - d + κ)).app K`. -/
theorem exists_truncLE_tensor_mul_factorization (t : TStructure D) {K : D}
    (μ : K ⊗ K ⟶ K) (r s d κ : ℤ)
    [t.IsLE ((t.truncLE r).obj K ⊗ (t.truncLE s).obj K) (r + s)]
    (hdiag : HasTruncationFactorization t t (𝟭 D) μ (r + s) (r + s - d + κ)) :
    ∃ ψ : (t.truncLE r).obj K ⊗ (t.truncLE s).obj K ⟶ (t.truncLE (r + s - d + κ)).obj K,
      ψ ≫ (t.truncLEι (r + s - d + κ)).app K =
        ((t.truncLEι r).app K ⊗ₘ (t.truncLEι s).app K) ≫ μ := by
  obtain ⟨φ, hφ⟩ := hdiag
  let f : (t.truncLE r).obj K ⊗ (t.truncLE s).obj K ⟶ K ⊗ K :=
    (t.truncLEι r).app K ⊗ₘ (t.truncLEι s).app K
  refine ⟨t.liftTruncLE f (r + s) ≫ φ, ?_⟩
  have hlift : t.liftTruncLE f (r + s) ≫ (t.truncLEι (r + s)).app (K ⊗ K) = f :=
    t.liftTruncLE_ι f (r + s)
  calc (t.liftTruncLE f (r + s) ≫ φ) ≫ (t.truncLEι (r + s - d + κ)).app K
      = t.liftTruncLE f (r + s) ≫ (φ ≫ (t.truncLEι (r + s - d + κ)).app K) := assoc _ _ _
    _ = t.liftTruncLE f (r + s) ≫ ((t.truncLEι (r + s)).app (K ⊗ K) ≫ μ) := by
        rw [hφ, Functor.id_map]
    _ = (t.liftTruncLE f (r + s) ≫ (t.truncLEι (r + s)).app (K ⊗ K)) ≫ μ := (assoc _ _ _).symm
    _ = f ≫ μ := by rw [hlift]

/-- Left-associated iterated tensor power `K_0 ⊗ K_1 ⊗ ⋯ ⊗ K_{ℓ-1}` for a non-empty list
`r :: rs : List ℤ` of truncation degrees. -/
noncomputable def iteratedTensorObj (t : TStructure D) (K : D) : ℤ → List ℤ → D
  | r, [] => (t.truncLE r).obj K
  | r, s :: rest => iteratedTensorObj t K r rest ⊗ (t.truncLE s).obj K

/-- Iterated tensor product of truncation inclusions
`iteratedTensorObj t K r rs ⟶ iteratedTensorSelf K rs`. -/
noncomputable def iteratedTensorTruncLEι (t : TStructure D) (K : D) :
    (r : ℤ) → (rs : List ℤ) → iteratedTensorObj t K r rs ⟶ iteratedTensorSelf K rs
  | r, [] => (t.truncLEι r).app K
  | r, s :: rest => iteratedTensorTruncLEι t K r rest ⊗ₘ (t.truncLEι s).app K

/-- **Base evaluation** of `iteratedTensorObj` on a singleton degree list. -/
@[simp]
lemma iteratedTensorObj_nil (t : TStructure D) (K : D) (r : ℤ) :
    iteratedTensorObj t K r [] = (t.truncLE r).obj K := rfl

/-- **Cons evaluation** of `iteratedTensorObj`. -/
@[simp]
lemma iteratedTensorObj_cons (t : TStructure D) (K : D) (r s : ℤ) (rest : List ℤ) :
    iteratedTensorObj t K r (s :: rest) = iteratedTensorObj t K r rest ⊗ (t.truncLE s).obj K := rfl

/-- **Base evaluation** of `iteratedTensorTruncLEι` on a singleton degree list. -/
@[simp]
lemma iteratedTensorTruncLEι_nil (t : TStructure D) (K : D) (r : ℤ) :
    iteratedTensorTruncLEι t K r [] = (t.truncLEι r).app K := rfl

/-- **ℓ-fold monoidal multiplicativity (`ℓ = rest.length + 1 ≥ 1`)**: suppose the tensor product
is right `$t$`-exact (`t.IsLE X a → t.IsLE Y b → t.IsLE (X ⊗ Y) (a + b)`) and `μ : K ⊗ K ⟶ K`
is truncation-compatible with shifts `(2 * d, d)` and defect `κ` (equivalently, every `n` factors
into `n - d + κ`). Then for any non-empty degree sequence `r :: rest`, the iterated multiplication
`iteratedTensorTruncLEι t K r rest ≫ iteratedMul μ rest` factors through
`(t.truncLEι (r + rest.sum - rest.length * (d - κ))).app K`. -/
theorem exists_iteratedMul_truncLE_factorization (t : TStructure D) {K : D}
    (μ : K ⊗ K ⟶ K) (d κ : ℤ)
    (htensor : ∀ (X Y : D) (a b : ℤ), t.IsLE X a → t.IsLE Y b → t.IsLE (X ⊗ Y) (a + b))
    (hdiag : IsTruncationCompatibleWithDefect t t (𝟭 D) μ (2 * d) d κ)
    (r : ℤ) (rest : List ℤ) :
    ∃ ψ : iteratedTensorObj t K r rest ⟶
        (t.truncLE (r + rest.sum - (rest.length : ℤ) * (d - κ))).obj K,
      ψ ≫ (t.truncLEι (r + rest.sum - (rest.length : ℤ) * (d - κ))).app K =
        iteratedTensorTruncLEι t K r rest ≫ iteratedMul μ rest := by
  induction rest with
  | nil =>
    have h0 : r = r + ([] : List ℤ).sum - (([] : List ℤ).length : ℤ) * (d - κ) := by simp
    refine ⟨eqToHom (congrArg (fun n : ℤ ↦ (t.truncLE n).obj K) h0), ?_⟩
    have hι := eqToHom_truncLEι t K h0
    have hcomp : ((t.truncLEι r).app K : (t.truncLE r).obj K ⟶ K) ≫ 𝟙 K =
        (t.truncLEι r).app K := comp_id _
    exact hι.trans hcomp.symm
  | cons s rest ih =>
    obtain ⟨ψ₀, hψ₀⟩ := ih
    let m₀ : ℤ := r + rest.sum - (rest.length : ℤ) * (d - κ)
    have hIsLE : t.IsLE ((t.truncLE m₀).obj K ⊗ (t.truncLE s).obj K) (m₀ + s) :=
      htensor _ _ m₀ s inferInstance inferInstance
    have hdiagStep : HasTruncationFactorization t t (𝟭 D) μ (m₀ + s) (m₀ + s - d + κ) := by
      have hk := hdiag (m₀ + s - 2 * d)
      have h1 : 2 * d + (m₀ + s - 2 * d) = m₀ + s := by lia
      have h2 : d + (m₀ + s - 2 * d) + κ = m₀ + s - d + κ := by lia
      rwa [h1, h2] at hk
    obtain ⟨ψ₁, hψ₁⟩ := exists_truncLE_tensor_mul_factorization t μ m₀ s d κ hdiagStep
    have hdeg : m₀ + s - d + κ = r + (s :: rest).sum - ((s :: rest).length : ℤ) * (d - κ) := by
      simp only [m₀, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨(ψ₀ ⊗ₘ 𝟙 ((t.truncLE s).obj K)) ≫ ψ₁ ≫
      eqToHom (congrArg (fun n : ℤ ↦ (t.truncLE n).obj K) hdeg), ?_⟩
    have hι := eqToHom_truncLEι t K hdeg
    let ιs : (t.truncLE s).obj K ⟶ K := (t.truncLEι s).app K
    have hcomp : ιs ≫ 𝟙 K = ιs := comp_id _
    have hcalc : ((ψ₀ ⊗ₘ 𝟙 ((t.truncLE s).obj K)) ≫ ψ₁ ≫
            eqToHom (congrArg (fun n : ℤ ↦ (t.truncLE n).obj K) hdeg)) ≫
            (t.truncLEι (r + (s :: rest).sum - ((s :: rest).length : ℤ) * (d - κ))).app K =
        (iteratedTensorTruncLEι t K r rest ⊗ₘ ιs) ≫ ((iteratedMul μ rest ⊗ₘ 𝟙 K) ≫ μ) := by
      calc ((ψ₀ ⊗ₘ 𝟙 ((t.truncLE s).obj K)) ≫ ψ₁ ≫
              eqToHom (congrArg (fun n : ℤ ↦ (t.truncLE n).obj K) hdeg)) ≫
              (t.truncLEι (r + (s :: rest).sum - ((s :: rest).length : ℤ) * (d - κ))).app K
          = (ψ₀ ⊗ₘ 𝟙 ((t.truncLE s).obj K)) ≫ ψ₁ ≫ (t.truncLEι (m₀ + s - d + κ)).app K := by
            rw [assoc, assoc, hι]
        _ = (ψ₀ ⊗ₘ 𝟙 ((t.truncLE s).obj K)) ≫
              (((t.truncLEι m₀).app K ⊗ₘ ιs) ≫ μ) := by
            rw [hψ₁]
        _ = ((ψ₀ ≫ (t.truncLEι m₀).app K) ⊗ₘ ιs) ≫ μ := by
            rw [← assoc, tensorHom_comp_tensorHom, id_comp]
        _ = ((iteratedTensorTruncLEι t K r rest ≫ iteratedMul μ rest) ⊗ₘ (ιs ≫ 𝟙 K)) ≫ μ := by
            rw [hψ₀, hcomp]
        _ = ((iteratedTensorTruncLEι t K r rest ⊗ₘ ιs) ≫
              (iteratedMul μ rest ⊗ₘ 𝟙 K)) ≫ μ := by
            rw [tensorHom_comp_tensorHom]
        _ = (iteratedTensorTruncLEι t K r rest ⊗ₘ ιs) ≫ ((iteratedMul μ rest ⊗ₘ 𝟙 K) ≫ μ) :=
            assoc _ _ _
    exact hcalc

end MonoidalMultiplicativity

/-! ### 7. Non-vacuous derived-category witnesses over `ℚ` -/

section DerivedCategoryWitnesses

/-- **Positive witness on `DerivedCategory (ModuleCat.{0} ℚ)`**: the degree-`0` single complex
`ℚ[0]` is non-zero and formally split, every truncation inclusion `(t.truncLEι n).app ℚ[0]` is a
split monomorphism, the identity comparison is truncation-compatible at shifts `(0, 0)`, and
`HasExtVanishingBelow ℚ[0] ℚ[0] 0` holds. -/
theorem derivedCategory_rat_truncation_positive_witness :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ¬ IsZero Q₀ ∧
      t.IsFormallySplit Q₀ ∧
      (∀ n : ℤ, IsSplitMono ((t.truncLEι n).app Q₀)) ∧
      IsTruncationCompatible t t (𝟭 (DerivedCategory (ModuleCat.{0} ℚ))) (𝟙 Q₀) 0 0 ∧
      HasExtVanishingBelow Q₀ Q₀ 0 := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
    HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
  let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hmem : t.heart Q₀ := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  have hsplit : t.IsFormallySplit Q₀ := t.isFormallySplit_of_mem_heart hmem
  have hext : HasExtVanishingBelow Q₀ Q₀ 0 := by
    rw [hasExtVanishingBelow_iff_forall_eq_zero]
    intro e he f
    exact t.heart_hom_shift_neg_eq_zero (X := ⟨Q₀, hmem⟩) (Y := ⟨Q₀, hmem⟩) f he
  exact ⟨derivedCategory_singleFunctor_zero_self_not_isZero ℚ, hsplit,
    fun n ↦ hsplit.isSplitMono_truncLEι_app t n, IsTruncationCompatible.id t Q₀ 0, hext⟩

/-- **Sharpness / negative witness on `DerivedCategory (ModuleCat.{0} ℚ)`**: for `ℚ[0]`, the
identity comparison `𝟙 ℚ[0]` does *not* admit a `(0, -1)`-truncation factorization, confirming that
the degree bound in `HasTruncationFactorization` is sharp and non-vacuous. -/
theorem derivedCategory_rat_not_hasTruncationFactorization_zero_neg_one :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) :=
      HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    let Q₀ : DerivedCategory (ModuleCat.{0} ℚ) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
    ¬ HasTruncationFactorization t t (𝟭 (DerivedCategory (ModuleCat.{0} ℚ))) (𝟙 Q₀) 0 (-1) := by
  intro _ t Q₀ hfac
  obtain ⟨φ, hφ⟩ := hfac
  have hZ : IsZero ((t.truncLE (-1)).obj Q₀) :=
    t.isZero_truncLE_obj_of_isGE (-1) 0 (by lia) Q₀
  have hφ0 : φ = 0 := hZ.eq_of_tgt φ 0
  rw [hφ0, zero_comp, Functor.id_map] at hφ
  let ι₀ : (t.truncLE 0).obj Q₀ ⟶ Q₀ := (t.truncLEι 0).app Q₀
  have hφ' : (0 : (t.truncLE 0).obj Q₀ ⟶ Q₀) = ι₀ ≫ 𝟙 Q₀ := hφ
  rw [comp_id] at hφ'
  have hIso : IsIso ι₀ := inferInstanceAs (IsIso ((t.truncLEι 0).app Q₀))
  have hid : 𝟙 Q₀ = 0 := by
    rw [← cancel_epi ι₀, comp_id, comp_zero, ← hφ']
  exact derivedCategory_singleFunctor_zero_self_not_isZero ℚ ((IsZero.iff_id_eq_zero Q₀).2 hid)

end DerivedCategoryWitnesses

end CategoryTheory.Triangulated.TStructure
