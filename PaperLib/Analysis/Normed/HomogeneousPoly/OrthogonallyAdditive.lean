module

public import PaperLib.Algebra.VectorLattice.RieszDecomposition
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive
public import PaperLib.Analysis.Normed.HomogeneousPoly.Derivative

import PaperLib.Analysis.Normed.BanachLattice.Basic

/-!
# Orthosymmetric Multilinear Maps and Orthogonally Additive Homogeneous Polynomials

Theory of orthosymmetric multilinear maps, positive and regular continuous homogeneous polynomials,
and orthogonally additive continuous homogeneous polynomials on normed Riesz spaces in Lean with
standard Lean axioms:

1. **Orthosymmetric multilinear maps** (`PaperLib.MultilinearMap.IsOrthosymmetric` and
   `PaperLib.ContinuousMultilinearMap.IsOrthosymmetric`): vanishing on tuples with distinct
   lattice-disjoint entries (`|x i| ⊓ |x j| = 0` for `i ≠ j`), algebraic and permutation closure,
   post-composition with linear/continuous linear maps, and partial evaluation (`extendDom`,
   `of_injective_eval`, `curryConstLeft`).
2. **Positive and regular homogeneous polynomials** (`PaperLib.ContinuousHomogeneousPoly.IsPositive`
   and `PaperLib.ContinuousHomogeneousPoly.IsRegular`): cone and subspace closure, polarization of
   rank-one monomials `polarize_ofFunctional`, and positivity of `ofFunctional`.
3. **The Benyamini--Llavona--Lassalle / Bu--Buskes theorem and derivative stability**
   (`PaperLib.ContinuousHomogeneousPoly.isOrthogonallyAdditive_iff_isOrthosymmetric_polarize`,
   `PaperLib.ContinuousHomogeneousPoly.isOrthogonallyAdditive_polyDeriv`): for `0 < m`, a
   continuous `m`-homogeneous polynomial `P : E → F` from a real normed Riesz space `E` into a real
   normed space `F` is orthogonally additive iff `polarize P` is orthosymmetric (with `m = 0`
   characterization `P = 0` and sharpness witness on `ℝ`), whence every positive-degree polynomial
   Fréchet derivative `polyDeriv k P x` (`0 < k ≤ m`) remains orthogonally additive.
4. **The Boyd--Ryan--Snigireva single-power theorem**
   (`PaperLib.ContinuousHomogeneousPoly.isOrthogonallyAdditive_ofFunctional_one_iff`): for `1 < m`
   and `φ : StrongDual ℝ E` on a real normed Riesz space `E`, `ofFunctional m φ (1 : ℝ)` is
   orthogonally additive iff `φ` or `-φ` is a Riesz homomorphism, with its nonzero scalar multiple
   corollary and an `m = 1` sharpness witness on `Fin 2 → ℝ`.

## Main declarations

- `PaperLib.MultilinearMap`: `extendDom`, `extendDom_def`, `extendDom_apply`, `IsOrthosymmetric`,
  `isOrthosymmetric_def`, `isOrthosymmetric_iff`, `IsOrthosymmetric.apply_eq_zero_of_disjoint`,
  `isOrthosymmetric_of_subsingleton`, `isOrthosymmetric_zero`, `IsOrthosymmetric.add`,
  `isOrthosymmetric_sum`, `IsOrthosymmetric.smul`, `IsOrthosymmetric.domDomCongr`,
  `isOrthosymmetric_domDomCongr_iff`, `IsOrthosymmetric.compLinearMap_left`,
  `IsOrthosymmetric.of_injective_eval`, `IsOrthosymmetric.extendDom`, `IsOrthosymmetric.neg`,
  `isOrthosymmetric_neg_iff`, `IsOrthosymmetric.sub`.
- `PaperLib.ContinuousMultilinearMap`: `extendDom`, `extendDom_def`, `extendDom_apply`,
  `toMultilinearMap_extendDom`, `IsOrthosymmetric`, `isOrthosymmetric_def`, `isOrthosymmetric_iff`,
  `toMultilinearMap_isOrthosymmetric_iff`, `IsOrthosymmetric.apply_eq_zero_of_disjoint`,
  `isOrthosymmetric_of_subsingleton`, `isOrthosymmetric_zero`, `IsOrthosymmetric.add`,
  `isOrthosymmetric_sum`, `IsOrthosymmetric.smul`, `IsOrthosymmetric.domDomCongr`,
  `isOrthosymmetric_domDomCongr_iff`, `IsOrthosymmetric.compContinuousLinearMap_left`,
  `IsOrthosymmetric.of_injective_eval`, `IsOrthosymmetric.extendDom`, `IsOrthosymmetric.neg`,
  `isOrthosymmetric_neg_iff`, `IsOrthosymmetric.sub`, `IsOrthosymmetric.curryConstLeft`.
- `PaperLib.ContinuousHomogeneousPoly`: `polarize_ofFunctional`, `polarize_ofFunctional_apply`,
  `IsPositive`, `isPositive_def`, `isPositive_iff`, `IsPositive.polarize_nonneg`,
  `IsPositive.apply_nonneg`, `isPositive_zero`, `IsRegular`, `isRegular_def`, `isRegular_iff`,
  `IsPositive.isRegular`, `isRegular_zero`, `IsRegular.neg`, `isRegular_neg_iff`, `IsPositive.add`,
  `isPositive_sum`, `IsRegular.add`, `IsRegular.sub`, `isRegular_sum`, `IsPositive.smul`,
  `IsRegular.smul`, `isPositive_ofFunctional`,
  `ofMultilinear_isOrthogonallyAdditive_of_isOrthosymmetric`,
  `isOrthogonallyAdditive_zero_deg_iff`,
  `isOrthogonallyAdditive_iff_isOrthosymmetric_polarize`,
  `exists_zero_deg_isOrthosymmetric_not_isOrthogonallyAdditive`,
  `isOrthogonallyAdditive_polyDeriv_of_le`, `isOrthogonallyAdditive_polyDeriv`,
  `isOrthogonallyAdditive_ofFunctional_of_isRieszHom`,
  `isOrthogonallyAdditive_ofFunctional_one_iff`,
  `isOrthogonallyAdditive_smul_ofFunctional_one_iff`,
  `exists_deg_one_isOrthogonallyAdditive_not_isRieszHom`.
-/

public section
noncomputable section

namespace PaperLib

open Filter Finset Metric Set Topology
open scoped BigOperators

/-! ### Part 1: Orthosymmetric Multilinear Maps -/

namespace MultilinearMap

open _root_.MultilinearMap

private lemma extend_update_of_injective {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ]
    {f : κ → ι} (hf : Function.Injective f) (y : κ → α) (x₀ : ι → α) (r : κ) (v : α) :
    Function.extend f (Function.update y r v) x₀ =
      Function.update (Function.extend f y x₀) (f r) v := by
  ext i; by_cases hi : i = f r
  · subst hi; simp [hf.extend_apply]
  · rw [Function.update_of_ne hi]
    by_cases hmem : ∃ s : κ, f s = i
    · obtain ⟨s, rfl⟩ := hmem
      simp [hf.extend_apply, Function.update_of_ne (fun h : s = r ↦ hi (congrArg f h))]
    · simp [Function.extend_apply' _ _ _ hmem]

section ExtendDom
variable {R ι κ E F : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F]
/-- Partial evaluation of a multilinear map `A : (ι → E) →ₘₗ[R] F` along an injective map
`f : κ → ι`, fixing coordinates outside `Set.range f` to `x₀`. -/
def extendDom (A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F) {f : κ → ι}
    (hf : Function.Injective f) (x₀ : ι → E) :
    MultilinearMap (RingHom.id R) (fun _ : κ ↦ E) F where
  toFun y := A (Function.extend f y x₀)
  map_update_add' y r u v := by
    classical
    rw [extend_update_of_injective hf, extend_update_of_injective hf,
      extend_update_of_injective hf]
    exact A.map_update_add _ (f r) u v
  map_update_smul' y r c u := by
    classical
    rw [extend_update_of_injective hf, extend_update_of_injective hf]
    exact A.map_update_smul _ (f r) c u

/-- Function coercion of `PaperLib.MultilinearMap.extendDom`. -/
lemma extendDom_def (A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F) {f : κ → ι}
    (hf : Function.Injective f) (x₀ : ι → E) :
    ⇑(extendDom A hf x₀) = fun y ↦ A (Function.extend f y x₀) := by rfl

/-- Evaluation formula for `PaperLib.MultilinearMap.extendDom`. -/
@[simp, grind =] lemma extendDom_apply (A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F)
    {f : κ → ι} (hf : Function.Injective f) (x₀ : ι → E) (y : κ → E) :
    extendDom A hf x₀ y = A (Function.extend f y x₀) := by rfl
end ExtendDom

section SemiringMonoid
variable {R ι κ E F G : Type*} [Semiring R] [AddCommGroup E] [Lattice E] [Module R E]
  [AddCommMonoid F] [Module R F] [AddCommMonoid G] [Module R G]
/-- An `R`-multilinear map `A : (ι → E) →ₘₗ[R] F` on a lattice-ordered abelian group `E` is
*orthosymmetric* if `A x = 0` whenever two distinct coordinates `x i` and `x j` (`i ≠ j`) are
lattice-disjoint (`|x i| ⊓ |x j| = 0`). -/
def IsOrthosymmetric (A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F) : Prop :=
  ∀ ⦃x : ι → E⦄ ⦃i j : ι⦄, i ≠ j → VectorLattice.Disjoint (x i) (x j) → A x = 0

/-- Definitional unfolding of `PaperLib.MultilinearMap.IsOrthosymmetric`. -/
lemma isOrthosymmetric_def (A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F) :
    IsOrthosymmetric A =
      (∀ ⦃x : ι → E⦄ ⦃i j : ι⦄, i ≠ j → VectorLattice.Disjoint (x i) (x j) → A x = 0) := by rfl

/-- Characterization of `PaperLib.MultilinearMap.IsOrthosymmetric`. -/
@[grind =] lemma isOrthosymmetric_iff {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F} :
    IsOrthosymmetric A ↔
      ∀ ⦃x : ι → E⦄ ⦃i j : ι⦄, i ≠ j → VectorLattice.Disjoint (x i) (x j) → A x = 0 := by rfl

/-- Applying orthosymmetry of `A` to a tuple with distinct disjoint entries `x i` and `x j`. -/
theorem IsOrthosymmetric.apply_eq_zero_of_disjoint
    {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F} (hA : IsOrthosymmetric A) {x : ι → E}
    {i j : ι} (hij : i ≠ j) (hdisj : VectorLattice.Disjoint (x i) (x j)) : A x = 0 := hA hij hdisj

/-- Every multilinear map indexed by a subsingleton type is vacuously orthosymmetric. -/
theorem isOrthosymmetric_of_subsingleton [Subsingleton ι]
    (A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F) : IsOrthosymmetric A :=
  fun _ _ _ hij _ ↦ (hij (Subsingleton.elim _ _)).elim

/-- The zero multilinear map is orthosymmetric. -/
@[simp] theorem isOrthosymmetric_zero :
    IsOrthosymmetric (0 : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F) := fun _ _ _ _ _ ↦ rfl

/-- The sum of two orthosymmetric multilinear maps is orthosymmetric. -/
theorem IsOrthosymmetric.add {A B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (hB : IsOrthosymmetric B) : IsOrthosymmetric (A + B) :=
  fun _ _ _ hij hdisj ↦ by simp [hA hij hdisj, hB hij hdisj]

/-- A finite sum of orthosymmetric multilinear maps is orthosymmetric. -/
theorem isOrthosymmetric_sum {α : Type*} (s : Finset α)
    {f : α → MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hf : ∀ a ∈ s, IsOrthosymmetric (f a)) : IsOrthosymmetric (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isOrthosymmetric_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Scalar multiplication preserves orthosymmetry of multilinear maps. -/
theorem IsOrthosymmetric.smul {S : Type*} [Monoid S] [DistribMulAction S F] [SMulCommClass R S F]
    {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F} (c : S) (hA : IsOrthosymmetric A) :
    IsOrthosymmetric (c • A) := fun _ _ _ hij hdisj ↦ by simp [hA hij hdisj]

/-- Reindexing coordinates along an equivalence `σ : ι ≃ κ` preserves orthosymmetry. -/
theorem IsOrthosymmetric.domDomCongr {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (σ : ι ≃ κ) : IsOrthosymmetric (A.domDomCongr σ) :=
  fun _ _ _ hij hdisj ↦ by
    rw [domDomCongr_apply]; exact hA (σ.symm.injective.ne hij) (by simpa using hdisj)

/-- Equivalence invariance of `PaperLib.MultilinearMap.IsOrthosymmetric` under `domDomCongr`. -/
@[simp] theorem isOrthosymmetric_domDomCongr_iff
    {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F} (σ : ι ≃ κ) :
    IsOrthosymmetric (A.domDomCongr σ) ↔ IsOrthosymmetric A :=
  ⟨fun h _ _ _ hij hdisj ↦ by simpa using (h.domDomCongr σ.symm) hij hdisj,
    fun h ↦ h.domDomCongr σ⟩

/-- Post-composition with a linear map preserves orthosymmetry. -/
theorem IsOrthosymmetric.compLinearMap_left {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (L : F →ₗ[R] G) : IsOrthosymmetric (L.compMultilinearMap A) :=
  fun _ _ _ hij hdisj ↦ by simp [hA hij hdisj]

/-- Any multilinear map `B` obtained from an orthosymmetric map `A` by varying coordinates along
an injective map `f : κ → ι` (with arbitrary values in the remaining slots) is orthosymmetric. -/
theorem IsOrthosymmetric.of_injective_eval {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) {B : MultilinearMap (RingHom.id R) (fun _ : κ ↦ E) F} {f : κ → ι}
    (hf : Function.Injective f)
    (hB : ∀ y : κ → E, ∃ x : ι → E, (∀ r : κ, x (f r) = y r) ∧ B y = A x) :
    IsOrthosymmetric B := fun y _ _ hrs hdisj ↦ by
  obtain ⟨x, hx, hBy⟩ := hB y
  rw [hBy]; exact hA (hf.ne hrs) (by rwa [hx, hx])

/-- Partial evaluation `extendDom A hf x₀` along an injective map preserves orthosymmetry. -/
theorem IsOrthosymmetric.extendDom {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) {f : κ → ι} (hf : Function.Injective f) (x₀ : ι → E) :
    IsOrthosymmetric (extendDom A hf x₀) :=
  hA.of_injective_eval hf fun y ↦ ⟨Function.extend f y x₀, hf.extend_apply y x₀, rfl⟩
end SemiringMonoid

section RingGroup
variable {R ι E F : Type*} [Ring R] [AddCommGroup E] [Lattice E] [Module R E]
  [AddCommGroup F] [Module R F]
/-- Negation preserves orthosymmetry of multilinear maps. -/
theorem IsOrthosymmetric.neg {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) : IsOrthosymmetric (-A) :=
  fun _ _ _ hij hdisj ↦ by simp [hA hij hdisj]

/-- Negation invariance of `PaperLib.MultilinearMap.IsOrthosymmetric`. -/
@[simp] theorem isOrthosymmetric_neg_iff {A : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F} :
    IsOrthosymmetric (-A) ↔ IsOrthosymmetric A :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsOrthosymmetric.neg⟩

/-- Subtraction preserves orthosymmetry of multilinear maps. -/
theorem IsOrthosymmetric.sub {A B : MultilinearMap (RingHom.id R) (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (hB : IsOrthosymmetric B) : IsOrthosymmetric (A - B) :=
  sub_eq_add_neg A B ▸ hA.add hB.neg
end RingGroup

end MultilinearMap

namespace ContinuousMultilinearMap

open _root_.ContinuousMultilinearMap

private lemma continuous_extend_of_injective {ι κ α : Type*} [TopologicalSpace α] {f : κ → ι}
    (hf : Function.Injective f) (x₀ : ι → α) :
    Continuous (fun y : κ → α ↦ Function.extend f y x₀) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : ∃ r : κ, f r = i
  · obtain ⟨r, rfl⟩ := h; simpa only [hf.extend_apply] using continuous_apply r
  · simpa only [Function.extend_apply' _ _ _ h] using continuous_const

section ExtendDom
variable {𝕜 ι κ E F : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
/-- Continuous partial evaluation of `A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F` along
an injective map `f : κ → ι`, fixing coordinates outside `Set.range f` to `x₀`. -/
def extendDom (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) {f : κ → ι}
    (hf : Function.Injective f) (x₀ : ι → E) :
    ContinuousMultilinearMap 𝕜 (fun _ : κ ↦ E) F where
  toMultilinearMap := MultilinearMap.extendDom A.toMultilinearMap hf x₀
  cont := A.cont.comp (continuous_extend_of_injective hf x₀)

/-- Function coercion of `PaperLib.ContinuousMultilinearMap.extendDom`. -/
lemma extendDom_def (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) {f : κ → ι}
    (hf : Function.Injective f) (x₀ : ι → E) :
    ⇑(extendDom A hf x₀) = fun y ↦ A (Function.extend f y x₀) := by rfl

/-- Evaluation formula for `PaperLib.ContinuousMultilinearMap.extendDom`. -/
@[simp, grind =] lemma extendDom_apply (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F)
    {f : κ → ι} (hf : Function.Injective f) (x₀ : ι → E) (y : κ → E) :
    extendDom A hf x₀ y = A (Function.extend f y x₀) := by rfl

/-- Underlying multilinear map of `PaperLib.ContinuousMultilinearMap.extendDom`. -/
@[simp] lemma toMultilinearMap_extendDom (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F)
    {f : κ → ι} (hf : Function.Injective f) (x₀ : ι → E) :
    (extendDom A hf x₀).toMultilinearMap = MultilinearMap.extendDom A.toMultilinearMap hf x₀ := by
  rfl
end ExtendDom

section SemiringMonoid
variable {𝕜 ι κ E F G : Type*} [Semiring 𝕜]
  [AddCommGroup E] [Lattice E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommMonoid G] [Module 𝕜 G] [TopologicalSpace G]
/-- A continuous `𝕜`-multilinear map `A` on a topological lattice-ordered module `E` is
*orthosymmetric* if its underlying multilinear map is orthosymmetric (`A x = 0` whenever
`i ≠ j` and `|x i| ⊓ |x j| = 0`). -/
def IsOrthosymmetric (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) : Prop :=
  MultilinearMap.IsOrthosymmetric A.toMultilinearMap

/-- Definitional unfolding of `PaperLib.ContinuousMultilinearMap.IsOrthosymmetric`. -/
lemma isOrthosymmetric_def (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    IsOrthosymmetric A = MultilinearMap.IsOrthosymmetric A.toMultilinearMap := by rfl

/-- Pointwise characterization of `PaperLib.ContinuousMultilinearMap.IsOrthosymmetric`. -/
@[grind =] lemma isOrthosymmetric_iff {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} :
    IsOrthosymmetric A ↔
      ∀ ⦃x : ι → E⦄ ⦃i j : ι⦄, i ≠ j → VectorLattice.Disjoint (x i) (x j) → A x = 0 := by rfl

/-- Compatibility of `IsOrthosymmetric` with `ContinuousMultilinearMap.toMultilinearMap`. -/
@[simp, grind =] lemma toMultilinearMap_isOrthosymmetric_iff
    {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} :
    MultilinearMap.IsOrthosymmetric A.toMultilinearMap ↔ IsOrthosymmetric A := by rfl

/-- Applying orthosymmetry of `A` to a tuple with distinct disjoint entries `x i` and `x j`. -/
theorem IsOrthosymmetric.apply_eq_zero_of_disjoint
    {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} (hA : IsOrthosymmetric A) {x : ι → E}
    {i j : ι} (hij : i ≠ j) (hdisj : VectorLattice.Disjoint (x i) (x j)) : A x = 0 := hA hij hdisj

/-- Every continuous multilinear map indexed by a subsingleton type is vacuously
orthosymmetric. -/
theorem isOrthosymmetric_of_subsingleton [Subsingleton ι]
    (A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) : IsOrthosymmetric A :=
  MultilinearMap.isOrthosymmetric_of_subsingleton A.toMultilinearMap

/-- The zero continuous multilinear map is orthosymmetric. -/
@[simp] theorem isOrthosymmetric_zero :
    IsOrthosymmetric (0 : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :=
  MultilinearMap.isOrthosymmetric_zero

/-- The sum of two orthosymmetric continuous multilinear maps is orthosymmetric. -/
theorem IsOrthosymmetric.add [ContinuousAdd F]
    {A B : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (hB : IsOrthosymmetric B) : IsOrthosymmetric (A + B) :=
  MultilinearMap.IsOrthosymmetric.add hA hB

/-- A finite sum of orthosymmetric continuous multilinear maps is orthosymmetric. -/
theorem isOrthosymmetric_sum [ContinuousAdd F] {α : Type*} (s : Finset α)
    {f : α → ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hf : ∀ a ∈ s, IsOrthosymmetric (f a)) : IsOrthosymmetric (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isOrthosymmetric_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Scalar multiplication preserves orthosymmetry of continuous multilinear maps. -/
theorem IsOrthosymmetric.smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass 𝕜 S F]
    {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} (c : S) (hA : IsOrthosymmetric A) :
    IsOrthosymmetric (c • A) := MultilinearMap.IsOrthosymmetric.smul c hA

/-- Reindexing coordinates along an equivalence `σ : ι ≃ κ` preserves orthosymmetry. -/
theorem IsOrthosymmetric.domDomCongr {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (σ : ι ≃ κ) : IsOrthosymmetric (A.domDomCongr σ) :=
  MultilinearMap.IsOrthosymmetric.domDomCongr hA σ

/-- Equivalence invariance of `PaperLib.ContinuousMultilinearMap.IsOrthosymmetric` under
`domDomCongr`. -/
@[simp] theorem isOrthosymmetric_domDomCongr_iff
    {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} (σ : ι ≃ κ) :
    IsOrthosymmetric (A.domDomCongr σ) ↔ IsOrthosymmetric A :=
  MultilinearMap.isOrthosymmetric_domDomCongr_iff σ

/-- Post-composition with a continuous linear map preserves orthosymmetry. -/
theorem IsOrthosymmetric.compContinuousLinearMap_left
    {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} (hA : IsOrthosymmetric A) (L : F →L[𝕜] G) :
    IsOrthosymmetric (L.compContinuousMultilinearMap A) :=
  MultilinearMap.IsOrthosymmetric.compLinearMap_left hA L.toLinearMap

/-- Any continuous multilinear map `B` obtained from an orthosymmetric map `A` by varying
coordinates along an injective map `f : κ → ι` (with arbitrary fixed values in the remaining
slots) is orthosymmetric. -/
theorem IsOrthosymmetric.of_injective_eval {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) {B : ContinuousMultilinearMap 𝕜 (fun _ : κ ↦ E) F} {f : κ → ι}
    (hf : Function.Injective f)
    (hB : ∀ y : κ → E, ∃ x : ι → E, (∀ r : κ, x (f r) = y r) ∧ B y = A x) :
    IsOrthosymmetric B := MultilinearMap.IsOrthosymmetric.of_injective_eval hA hf hB

/-- Partial evaluation `extendDom A hf x₀` along an injective map preserves orthosymmetry. -/
theorem IsOrthosymmetric.extendDom {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) {f : κ → ι} (hf : Function.Injective f) (x₀ : ι → E) :
    IsOrthosymmetric (extendDom A hf x₀) :=
  MultilinearMap.IsOrthosymmetric.extendDom hA hf x₀
end SemiringMonoid

section RingGroup
variable {𝕜 ι E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [Lattice E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
/-- Negation preserves orthosymmetry of continuous multilinear maps. -/
theorem IsOrthosymmetric.neg {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) : IsOrthosymmetric (-A) := MultilinearMap.IsOrthosymmetric.neg hA

/-- Negation invariance of `PaperLib.ContinuousMultilinearMap.IsOrthosymmetric`. -/
@[simp] theorem isOrthosymmetric_neg_iff {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F} :
    IsOrthosymmetric (-A) ↔ IsOrthosymmetric A := MultilinearMap.isOrthosymmetric_neg_iff

/-- Subtraction preserves orthosymmetry of continuous multilinear maps. -/
theorem IsOrthosymmetric.sub {A B : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F}
    (hA : IsOrthosymmetric A) (hB : IsOrthosymmetric B) : IsOrthosymmetric (A - B) :=
  MultilinearMap.IsOrthosymmetric.sub hA hB
end RingGroup

/-- Left-constant partial evaluation `curryConstLeft hkm A x` (`k ≤ m`) preserves orthosymmetry of
continuous multilinear maps. -/
theorem IsOrthosymmetric.curryConstLeft {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Lattice E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {k m : ℕ} (hkm : k ≤ m)
    {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F} (hA : IsOrthosymmetric A) (x : E) :
    IsOrthosymmetric (curryConstLeft hkm A x) := by
  rw [isOrthosymmetric_iff] at hA ⊢
  intro y a b hab hdisj
  exact curryConstLeft_eq_zero_of_pair hkm A x
    (fun _ ⟨i, j, hij, hw⟩ ↦ hA hij hw) ⟨a, b, hab, hdisj⟩

end ContinuousMultilinearMap

/-! ### Part 2: Positive and Regular Continuous Homogeneous Polynomials -/

namespace ContinuousHomogeneousPoly

section PolarizeOfFunctional
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- The symmetric polarization of the rank-one monomial `ofFunctional m φ v` is the multilinear
tensor `(x_1, …, x_m) ↦ (∏ i, φ (x_i)) • v`. -/
theorem polarize_ofFunctional (m : ℕ) (φ : StrongDual 𝕜 E) (v : F) :
    polarize (ofFunctional m φ v) =
      ((_root_.ContinuousMultilinearMap.mkPiAlgebra 𝕜 (Fin m) 𝕜).compContinuousLinearMap
        fun _ ↦ φ).smulRight v := by
  symm
  refine polarize_unique (fun σ ↦ ?_) (fun _ ↦ by simp [Finset.prod_const])
  ext x
  simp only [_root_.ContinuousMultilinearMap.domDomCongr_apply,
    _root_.ContinuousMultilinearMap.smulRight_apply,
    _root_.ContinuousMultilinearMap.compContinuousLinearMap_apply,
    _root_.ContinuousMultilinearMap.mkPiAlgebra_apply]
  exact congrArg (· • v) (Equiv.prod_comp σ (fun i : Fin m ↦ φ (x i)))

/-- Pointwise evaluation of `polarize (ofFunctional m φ v)`. -/
@[simp, grind =] theorem polarize_ofFunctional_apply (m : ℕ) (φ : StrongDual 𝕜 E) (v : F)
    (x : Fin m → E) : polarize (ofFunctional m φ v) x = (∏ i : Fin m, φ (x i)) • v := by
  rw [polarize_ofFunctional]; simp
end PolarizeOfFunctional

section PositiveAndRegularDefs
variable {m : ℕ} {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
/-- A real continuous `m`-homogeneous polynomial `P : E → F` between preordered seminormed spaces
is *positive* if its symmetric polarization satisfies `0 ≤ polarize P x` whenever `0 ≤ x i` for
all `i : Fin m`. -/
def IsPositive (P : ContinuousHomogeneousPoly ℝ m E F) : Prop :=
  ∀ ⦃x : Fin m → E⦄, (∀ i, 0 ≤ x i) → 0 ≤ polarize P x

/-- Definitional unfolding of `PaperLib.ContinuousHomogeneousPoly.IsPositive`. -/
lemma isPositive_def (P : ContinuousHomogeneousPoly ℝ m E F) :
    IsPositive P = (∀ ⦃x : Fin m → E⦄, (∀ i, 0 ≤ x i) → 0 ≤ polarize P x) := by rfl

/-- Characterization of `PaperLib.ContinuousHomogeneousPoly.IsPositive`. -/
@[grind =] lemma isPositive_iff {P : ContinuousHomogeneousPoly ℝ m E F} :
    IsPositive P ↔ ∀ ⦃x : Fin m → E⦄, (∀ i, 0 ≤ x i) → 0 ≤ polarize P x := by rfl

/-- A positive homogeneous polynomial has nonnegative polarization on nonnegative tuples. -/
theorem IsPositive.polarize_nonneg {P : ContinuousHomogeneousPoly ℝ m E F} (hP : IsPositive P)
    {x : Fin m → E} (hx : ∀ i, 0 ≤ x i) : 0 ≤ polarize P x := hP hx

/-- Every positive homogeneous polynomial maps nonnegative vectors to nonnegative vectors. -/
theorem IsPositive.apply_nonneg {P : ContinuousHomogeneousPoly ℝ m E F} (hP : IsPositive P)
    {x : E} (hx : 0 ≤ x) : 0 ≤ P x := by rw [← polarize_diag P x]; exact hP fun _ ↦ hx

/-- The zero homogeneous polynomial is positive. -/
@[simp] theorem isPositive_zero : IsPositive (0 : ContinuousHomogeneousPoly ℝ m E F) :=
  fun _ _ ↦ by rw [polarize_zero]; exact le_rfl

/-- A real continuous `m`-homogeneous polynomial `P : E → F` is *regular* if it is the difference
`P₁ - P₂` of two positive continuous `m`-homogeneous polynomials. -/
def IsRegular (P : ContinuousHomogeneousPoly ℝ m E F) : Prop :=
  ∃ P₁ P₂ : ContinuousHomogeneousPoly ℝ m E F, IsPositive P₁ ∧ IsPositive P₂ ∧ P = P₁ - P₂

/-- Definitional unfolding of `PaperLib.ContinuousHomogeneousPoly.IsRegular`. -/
lemma isRegular_def (P : ContinuousHomogeneousPoly ℝ m E F) :
    IsRegular P = (∃ P₁ P₂ : ContinuousHomogeneousPoly ℝ m E F,
      IsPositive P₁ ∧ IsPositive P₂ ∧ P = P₁ - P₂) := by rfl

/-- Characterization of `PaperLib.ContinuousHomogeneousPoly.IsRegular`. -/
@[grind =] lemma isRegular_iff {P : ContinuousHomogeneousPoly ℝ m E F} :
    IsRegular P ↔ ∃ P₁ P₂ : ContinuousHomogeneousPoly ℝ m E F,
      IsPositive P₁ ∧ IsPositive P₂ ∧ P = P₁ - P₂ := by rfl

/-- Every positive homogeneous polynomial is regular (`P = P - 0`). -/
theorem IsPositive.isRegular {P : ContinuousHomogeneousPoly ℝ m E F} (hP : IsPositive P) :
    IsRegular P := ⟨P, 0, hP, isPositive_zero, (sub_zero P).symm⟩

/-- The zero homogeneous polynomial is regular. -/
@[simp] theorem isRegular_zero : IsRegular (0 : ContinuousHomogeneousPoly ℝ m E F) :=
  isPositive_zero.isRegular

/-- Negation preserves regularity of homogeneous polynomials (`-(P₁ - P₂) = P₂ - P₁`). -/
theorem IsRegular.neg {P : ContinuousHomogeneousPoly ℝ m E F} (hP : IsRegular P) :
    IsRegular (-P) := by
  obtain ⟨P₁, P₂, hP₁, hP₂, rfl⟩ := hP; exact ⟨P₂, P₁, hP₂, hP₁, neg_sub P₁ P₂⟩

/-- Negation invariance of `PaperLib.ContinuousHomogeneousPoly.IsRegular`. -/
@[simp] theorem isRegular_neg_iff {P : ContinuousHomogeneousPoly ℝ m E F} :
    IsRegular (-P) ↔ IsRegular P := ⟨fun h ↦ neg_neg P ▸ h.neg, IsRegular.neg⟩
end PositiveAndRegularDefs

section PositiveAndRegularAdd
variable {m : ℕ} {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [AddLeftMono F]
/-- Sums of positive homogeneous polynomials are positive. -/
theorem IsPositive.add {P Q : ContinuousHomogeneousPoly ℝ m E F}
    (hP : IsPositive P) (hQ : IsPositive Q) : IsPositive (P + Q) :=
  fun _ hx ↦ by rw [polarize_add]; exact add_nonneg (hP hx) (hQ hx)

/-- Finite sums of positive homogeneous polynomials are positive. -/
theorem isPositive_sum {α : Type*} (s : Finset α) {f : α → ContinuousHomogeneousPoly ℝ m E F}
    (hf : ∀ a ∈ s, IsPositive (f a)) : IsPositive (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isPositive_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Sums of regular homogeneous polynomials are regular. -/
theorem IsRegular.add {P Q : ContinuousHomogeneousPoly ℝ m E F}
    (hP : IsRegular P) (hQ : IsRegular Q) : IsRegular (P + Q) := by
  obtain ⟨P₁, P₂, hP₁, hP₂, rfl⟩ := hP; obtain ⟨Q₁, Q₂, hQ₁, hQ₂, rfl⟩ := hQ
  exact ⟨P₁ + Q₁, P₂ + Q₂, hP₁.add hQ₁, hP₂.add hQ₂, by abel⟩

/-- Differences of regular homogeneous polynomials are regular. -/
theorem IsRegular.sub {P Q : ContinuousHomogeneousPoly ℝ m E F}
    (hP : IsRegular P) (hQ : IsRegular Q) : IsRegular (P - Q) :=
  sub_eq_add_neg P Q ▸ hP.add hQ.neg

/-- Finite sums of regular homogeneous polynomials are regular. -/
theorem isRegular_sum {α : Type*} (s : Finset α) {f : α → ContinuousHomogeneousPoly ℝ m E F}
    (hf : ∀ a ∈ s, IsRegular (f a)) : IsRegular (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isRegular_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
end PositiveAndRegularAdd

section PositiveAndRegularSMul
variable {m : ℕ} {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] [PosSMulMono ℝ F]
/-- Nonnegative real scalar multiples of positive homogeneous polynomials are positive. -/
theorem IsPositive.smul {c : ℝ} (hc : 0 ≤ c) {P : ContinuousHomogeneousPoly ℝ m E F}
    (hP : IsPositive P) : IsPositive (c • P) :=
  fun _ hx ↦ by rw [polarize_smul]; exact smul_nonneg hc (hP hx)

/-- Arbitrary real scalar multiples of regular homogeneous polynomials are regular. -/
theorem IsRegular.smul (c : ℝ) {P : ContinuousHomogeneousPoly ℝ m E F} (hP : IsRegular P) :
    IsRegular (c • P) := by
  obtain ⟨P₁, P₂, hP₁, hP₂, rfl⟩ := hP
  rcases le_total 0 c with hc | hc
  · exact ⟨c • P₁, c • P₂, hP₁.smul hc, hP₂.smul hc, smul_sub c P₁ P₂⟩
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    refine ⟨(-c) • P₂, (-c) • P₁, hP₂.smul hnc, hP₁.smul hnc, ?_⟩
    rw [neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub, smul_sub]

/-- A rank-one monomial `ofFunctional m φ v` is positive whenever `φ` is positive on the positive
cone of `E` and `0 ≤ v`. -/
theorem isPositive_ofFunctional (m : ℕ) {φ : StrongDual ℝ E} (hφ : ∀ x : E, 0 ≤ x → 0 ≤ φ x)
    {v : F} (hv : 0 ≤ v) : IsPositive (ofFunctional m φ v) := fun x hx ↦ by
  rw [polarize_ofFunctional_apply]
  exact smul_nonneg (Finset.prod_nonneg fun i _ ↦ hφ (x i) (hx i)) hv
end PositiveAndRegularSMul

/-! ### Part 3: The Benyamini--Lassalle--Llavona / Bu--Buskes Theorem -/

section EasyDirection
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Lattice E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
/-- For `0 < m`, the diagonal polynomial `ofMultilinear A` of any orthosymmetric continuous
`m`-multilinear map `A` is orthogonally additive. -/
theorem ofMultilinear_isOrthogonallyAdditive_of_isOrthosymmetric {m : ℕ} (hm : 0 < m)
    {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F}
    (hA : ContinuousMultilinearMap.IsOrthosymmetric A) :
    VectorLattice.IsOrthogonallyAdditive (ofMultilinear A) := by
  rw [VectorLattice.isOrthogonallyAdditive_iff]; intro x y hxy; simp only [ofMultilinear_apply]
  have hsum : A (fun _ : Fin m ↦ x + y) =
      ∑ s : Finset (Fin m), A (s.piecewise (fun _ ↦ x) (fun _ ↦ y)) :=
    A.toMultilinearMap.map_add_univ (fun _ ↦ x) (fun _ ↦ y)
  have huniv_ne : (Finset.univ : Finset (Fin m)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin m))),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huniv_ne.symm, Finset.mem_univ ∅⟩)]
  have hzero : ∀ s ∈ (Finset.univ.erase (Finset.univ : Finset (Fin m))).erase ∅,
      A (s.piecewise (fun _ ↦ x) (fun _ ↦ y)) = 0 := fun s hs ↦ by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
    have hs_ne_univ : s ≠ Finset.univ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ∉ s := by
      by_contra! hall; exact hs_ne_univ (Finset.eq_univ_of_forall hall)
    have hpi : s.piecewise (fun _ ↦ x) (fun _ ↦ y) i = x := s.piecewise_eq_of_mem _ _ hi
    have hpj : s.piecewise (fun _ ↦ x) (fun _ ↦ y) j = y := s.piecewise_eq_of_notMem _ _ hj
    exact hA (fun h : i = j ↦ hj (h ▸ hi)) (by rwa [hpi, hpj])
  rw [Finset.sum_eq_zero hzero, add_zero, Finset.piecewise_univ, Finset.piecewise_empty]
end EasyDirection

section ZeroDegree
variable {E F : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
/-- A continuous `0`-homogeneous polynomial `P : E → F` on a real seminormed Riesz space is
orthogonally additive if and only if `P = 0`. -/
theorem isOrthogonallyAdditive_zero_deg_iff (P : ContinuousHomogeneousPoly ℝ 0 E F) :
    VectorLattice.IsOrthogonallyAdditive P ↔ P = 0 := by
  refine ⟨fun hP ↦ ext fun x ↦ ?_, ?_⟩
  · obtain ⟨A, hA⟩ := P.exists_multilinear
    have hconst : P x = P 0 := by
      change P.toFun x = P.toFun 0; rw [hA x, hA 0]; exact congrArg A (Subsingleton.elim _ _)
    rw [hconst, hP.map_zero, ContinuousHomogeneousPoly.zero_apply]
  · rintro rfl; exact VectorLattice.isOrthogonallyAdditive_zero
end ZeroDegree

section BuBuskes

private lemma poly_coeffs_eq_zero_of_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {n : ℕ} {c : ℕ → F},
      (∀ t : ℝ, 0 ≤ t → ∑ j ∈ Finset.range n, (t ^ j) • c j = 0) → ∀ j < n, c j = 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, c, h, j, hj => by
    have hc0 : c 0 = 0 := by
      have h0 := h 0 le_rfl; rw [Finset.sum_range_succ'] at h0
      have htail : ∑ k ∈ Finset.range n, ((0 : ℝ) ^ (k + 1)) • c (k + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      simpa [htail] using h0
    have hpos : ∀ t : ℝ, 0 < t → ∑ k ∈ Finset.range n, (t ^ k) • c (k + 1) = 0 := fun t ht ↦ by
      have ht0 := h t ht.le; rw [Finset.sum_range_succ', hc0, smul_zero, add_zero] at ht0
      have hfac : (∑ k ∈ Finset.range n, (t ^ (k + 1)) • c (k + 1)) =
          t • ∑ k ∈ Finset.range n, (t ^ k) • c (k + 1) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', mul_smul]
      rw [hfac] at ht0; simpa [inv_smul_smul₀ ht.ne'] using congrArg (t⁻¹ • ·) ht0
    have hall : ∀ t : ℝ, 0 ≤ t → ∑ k ∈ Finset.range n, (t ^ k) • c (k + 1) = 0 := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | ht_pos
      · let g : ℝ → F := fun s ↦ ∑ k ∈ Finset.range n, (s ^ k) • c (k + 1)
        have hg_cont : Continuous g := by
          dsimp [g]; clear h hc0 hpos hj
          induction n with
          | zero => simpa only [Finset.sum_range_zero] using continuous_const
          | succ r ih =>
            have hfn : (fun s : ℝ ↦ ∑ k ∈ Finset.range (r + 1), s ^ k • c (k + 1)) =
                (fun s ↦ ∑ k ∈ Finset.range r, s ^ k • c (k + 1)) +
                  (fun a : ℝ ↦ a ^ r) • fun _ ↦ c (r + 1) := by
              ext s; simp [Finset.sum_range_succ]
            rw [hfn]; exact ih.add ((continuous_pow r).smul continuous_const)
        have hseq : (fun m : ℕ ↦ g (((m : ℝ) + 1)⁻¹)) = fun _ ↦ 0 :=
          funext fun m ↦ hpos _ (inv_pos.mpr (by positivity))
        exact tendsto_nhds_unique
          (hg_cont.continuousAt.tendsto.comp
            (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (hseq ▸ tendsto_const_nhds)
      · exact hpos t ht_pos
    rcases j with _ | k
    · exact hc0
    · exact poly_coeffs_eq_zero_of_nonneg hall k (Nat.lt_of_succ_lt_succ hj)

private lemma piecewise_add_smul_expand {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F)
    (t : Finset (Fin m)) (u w : E) (z : Fin m → E) (s : ℝ) :
    A (t.piecewise (fun _ ↦ u + s • w) z) =
      ∑ j ∈ Finset.range (#t + 1),
        (s ^ j) • ∑ R ∈ t.powersetCard j,
          A (R.piecewise (fun _ ↦ w) (t.piecewise (fun _ ↦ u) z)) := by
  let m₀ : Fin m → E := fun _ ↦ u
  let m₁ : Fin m → E := t.piecewise (fun _ ↦ s • w) z
  have hinput : t.piecewise (fun _ ↦ u + s • w) z = t.piecewise (m₀ + m₁) m₁ := by
    ext i; by_cases hi : i ∈ t <;> simp [m₀, m₁, hi]
  have hmap : A (t.piecewise (m₀ + m₁) m₁) = ∑ S ∈ t.powerset, A (S.piecewise m₀ m₁) :=
    A.toMultilinearMap.map_piecewise_add m₀ m₁ t
  rw [hinput, hmap]
  have hbij : (∑ S ∈ t.powerset, A (S.piecewise m₀ m₁)) =
      ∑ R ∈ t.powerset, (s ^ #R) • A (R.piecewise (fun _ ↦ w) (t.piecewise (fun _ ↦ u) z)) := by
    refine Finset.sum_bij (fun S _ ↦ t \ S) (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
        rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₁), hEq,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS₂)])
      (fun R hR ↦ ⟨t \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩)
      (fun S hS ↦ ?_)
    have hSt : S ⊆ t := Finset.mem_powerset.mp hS
    set R := t \ S
    let z' : Fin m → E := R.piecewise (fun _ ↦ w) (t.piecewise (fun _ ↦ u) z)
    have hpw : S.piecewise m₀ m₁ = R.piecewise (fun i ↦ s • z' i) z' := by
      ext i; by_cases hiS : i ∈ S
      · simp [z', m₀, hiS, show i ∉ R from fun h ↦ (Finset.mem_sdiff.mp h).2 hiS, hSt hiS]
      · by_cases hit : i ∈ t
        · simp [z', m₁, hiS, hit, show i ∈ R from Finset.mem_sdiff.mpr ⟨hit, hiS⟩]
        · simp [z', m₁, hiS, hit, show i ∉ R from fun h ↦ hit (Finset.mem_sdiff.mp h).1]
    rw [hpw, A.map_piecewise_smul (fun _ ↦ s) z' R, Finset.prod_const]
  rw [hbij]
  refine (congrArg (Finset.sum · _) (Finset.powerset_card_disjiUnion t)).trans
    ((Finset.sum_disjiUnion _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun R hR ↦ by rw [(Finset.mem_powersetCard.mp hR).2]

private lemma apply_update_eq_zero_of_piecewise_add_smul {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F}
    (hsym : ∀ σ : Equiv.Perm (Fin m), A.domDomCongr σ = A)
    {t : Finset (Fin m)} {r₀ : Fin m} (hr₀ : r₀ ∈ t) (u w : E) (z : Fin m → E)
    (hzero : ∀ s : ℝ, 0 ≤ s → A (t.piecewise (fun _ ↦ u + s • w) z) = 0) :
    A (Function.update (t.piecewise (fun _ ↦ u) z) r₀ w) = 0 := by
  have ht_pos : 0 < #t := Finset.card_pos.mpr ⟨r₀, hr₀⟩
  have hc1 : ∑ R ∈ t.powersetCard 1,
      A (R.piecewise (fun _ ↦ w) (t.piecewise (fun _ ↦ u) z)) = 0 := by
    refine poly_coeffs_eq_zero_of_nonneg (n := #t + 1)
      (c := fun j ↦ ∑ R ∈ t.powersetCard j,
        A (R.piecewise (fun _ ↦ w) (t.piecewise (fun _ ↦ u) z)))
      (fun s hs ↦ ?_) 1 (by omega)
    rw [← piecewise_add_smul_expand A t u w z s]; exact hzero s hs
  rw [Finset.powersetCard_one, Finset.sum_map] at hc1
  let z₀ : Fin m → E := t.piecewise (fun _ ↦ u) z
  have hterm : ∀ r ∈ t,
      A (({r} : Finset (Fin m)).piecewise (fun _ ↦ w) z₀) = A (Function.update z₀ r₀ w) := by
    intro r hr; rw [Finset.piecewise_singleton]
    have hperm := DFunLike.congr_fun (hsym (Equiv.swap r r₀)) (Function.update z₀ r₀ w)
    rw [_root_.ContinuousMultilinearMap.domDomCongr_apply] at hperm
    refine (congrArg A ?_).trans hperm
    ext i; by_cases hir : i = r
    · subst hir; simp
    · by_cases hir₀ : i = r₀
      · subst hir₀
        simp [z₀, Function.update_of_ne hir, Function.update_of_ne (Ne.symm hir),
          t.piecewise_eq_of_mem _ _ hr, t.piecewise_eq_of_mem _ _ hr₀]
      · simp [Equiv.swap_apply_of_ne_of_ne hir hir₀, Function.update_of_ne hir,
          Function.update_of_ne hir₀]
  change ∑ r ∈ t, A (({r} : Finset (Fin m)).piecewise (fun _ ↦ w) z₀) = 0 at hc1
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at hc1
  exact (smul_eq_zero.mp hc1).resolve_left (Nat.cast_ne_zero.mpr ht_pos.ne')

private lemma polarize_piecewise_eq_of_card_eq {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (P : ContinuousHomogeneousPoly ℝ m E F) {R S : Finset (Fin m)} (hcard : #R = #S) (u v : E) :
    polarize P (R.piecewise (fun _ ↦ v) (fun _ ↦ u)) =
      polarize P (S.piecewise (fun _ ↦ v) (fun _ ↦ u)) := by
  let e₁ : {x : Fin m // x ∈ R} ≃ {x : Fin m // x ∈ S} := Fintype.equivOfCardEq (by simp [hcard])
  let e₂ : {x : Fin m // x ∉ R} ≃ {x : Fin m // x ∉ S} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype_compl] using congrArg (m - ·) hcard)
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ if hi : i ∈ R then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, hi⟩).1
      invFun := fun j ↦ if hj : j ∈ S then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, hj⟩).1
      left_inv := fun i ↦ by by_cases hi : i ∈ R <;> simp [hi, (e₁ _).2, (e₂ _).2]
      right_inv := fun j ↦ by by_cases hj : j ∈ S <;> simp [hj, (e₁.symm _).2, (e₂.symm _).2] }
  have hperm := DFunLike.congr_fun (polarize_domDomCongr P σ)
    (S.piecewise (fun _ ↦ v) (fun _ ↦ u))
  rw [_root_.ContinuousMultilinearMap.domDomCongr_apply] at hperm
  refine (congrArg (polarize P) ?_).trans hperm
  ext i; by_cases hi : i ∈ R <;> simp [σ, hi, (e₁ _).2, (e₂ _).2]

private lemma polarize_piecewise_eq_zero_of_disjoint_base {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ContinuousHomogeneousPoly ℝ m E F} (hOA : VectorLattice.IsOrthogonallyAdditive P)
    {u v : E} (huv : VectorLattice.Disjoint u v)
    {T : Finset (Fin m)} (hT_ne : T.Nonempty) (hT_lt : #T < m) :
    polarize P (T.piecewise (fun _ ↦ v) (fun _ ↦ u)) = 0 := by
  have hT_pos : 0 < #T := Finset.card_pos.mpr hT_ne
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 2 := ⟨m - 2, by omega⟩
  let d : ℕ → F := fun j ↦ if j = 0 ∨ j = n + 2 then 0
    else ∑ R ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard j,
      polarize P (R.piecewise (fun _ ↦ v) (fun _ ↦ u))
  have hd_poly : ∀ s : ℝ, 0 ≤ s → ∑ j ∈ Finset.range (n + 3), (s ^ j) • d j = 0 := fun s _ ↦ by
    have hexp := piecewise_add_smul_expand (polarize P) Finset.univ u v 0 s
    rw [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin, polarize_diag,
      hOA (VectorLattice.disjoint_smul_right s huv), P.map_smul,
      Finset.sum_range_succ, Finset.sum_range_succ'] at hexp
    have hj0 : (∑ R ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard 0,
        polarize P (R.piecewise (fun _ ↦ v) (Finset.univ.piecewise (fun _ ↦ u) 0))) = P u := by
      rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.piecewise_empty,
        Finset.piecewise_univ, polarize_diag]
    have hjm : (∑ R ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard (n + 2),
        polarize P (R.piecewise (fun _ ↦ v) (Finset.univ.piecewise (fun _ ↦ u) 0))) = P v := by
      have hps : (Finset.univ : Finset (Fin (n + 2))).powersetCard (n + 2) = {Finset.univ} := by
        convert Finset.powersetCard_self (Finset.univ : Finset (Fin (n + 2))); simp
      rw [hps, Finset.sum_singleton, Finset.piecewise_univ, polarize_diag]
    rw [hj0, hjm, pow_zero, one_smul] at hexp
    have hmid : ∑ k ∈ Finset.range (n + 1),
        (s ^ (k + 1)) • ∑ R ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard (k + 1),
          polarize P (R.piecewise (fun _ ↦ v) (Finset.univ.piecewise (fun _ ↦ u) 0)) = 0 := by
      have hexp' : (∑ k ∈ Finset.range (n + 1),
            (s ^ (k + 1)) • ∑ R ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard (k + 1),
              polarize P (R.piecewise (fun _ ↦ v) (Finset.univ.piecewise (fun _ ↦ u) 0))) +
            (P u + (s ^ (n + 2)) • P v) = P u + (s ^ (n + 2)) • P v := by
        simpa [add_assoc, add_comm, add_left_comm] using hexp.symm
      simpa using congrArg (· - (P u + (s ^ (n + 2)) • P v)) hexp'
    rw [show n + 3 = (n + 2) + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ',
      show d 0 = 0 by simp [d], show d (n + 2) = 0 by simp [d],
      smul_zero, smul_zero, add_zero, add_zero]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hmid
    rw [Finset.mem_range] at hk
    have hk_ne : ¬ (k + 1 = 0 ∨ k + 1 = n + 2) := by omega
    simp only [d, Finset.piecewise_univ, hk_ne, ↓reduceIte]
  have hdT := poly_coeffs_eq_zero_of_nonneg hd_poly #T (by omega)
  have hT_ne_ends : ¬ (#T = 0 ∨ #T = n + 2) := by omega
  simp only [d, hT_ne_ends, ↓reduceIte] at hdT
  have hterm : ∀ R ∈ (Finset.univ : Finset (Fin (n + 2))).powersetCard #T,
      polarize P (R.piecewise (fun _ ↦ v) (fun _ ↦ u)) =
        polarize P (T.piecewise (fun _ ↦ v) (fun _ ↦ u)) :=
    fun R hR ↦ polarize_piecewise_eq_of_card_eq P (Finset.mem_powersetCard.mp hR).2 u v
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at hdT
  exact (smul_eq_zero.mp hdT).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos hT_lt.le).ne')

private lemma riesz_perturbation_disjoint {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {u v w₀ : E} {ε : ℝ}
    (hu : 0 ≤ u) (hw₀ : 0 ≤ w₀) (huv : VectorLattice.Disjoint u v) (hε : 0 < ε) :
    0 ≤ (u - ε • w₀)⁺ ∧ 0 ≤ w₀ ⊓ (ε⁻¹ • u) ∧ 0 ≤ w₀ - (w₀ ⊓ (ε⁻¹ • u)) ∧
      VectorLattice.Disjoint (u - ε • w₀)⁺ v ∧
      VectorLattice.Disjoint (w₀ ⊓ (ε⁻¹ • u)) v ∧
      VectorLattice.Disjoint (u - ε • w₀)⁺ (w₀ - (w₀ ⊓ (ε⁻¹ • u))) := by
  have hu_ε : 0 ≤ (u - ε • w₀)⁺ := posPart_nonneg _
  have hu_ε_le : (u - ε • w₀)⁺ ≤ u := sup_le (sub_le_self u (smul_nonneg hε.le hw₀)) hu
  have hu_ε_v : VectorLattice.Disjoint (u - ε • w₀)⁺ v :=
    VectorLattice.disjoint_of_abs_le_left
      (by rw [abs_of_nonneg hu_ε, abs_of_nonneg hu]; exact hu_ε_le) huv
  have hw₁ : 0 ≤ w₀ ⊓ (ε⁻¹ • u) := le_inf hw₀ (smul_nonneg (inv_nonneg.mpr hε.le) hu)
  have hw₁_v : VectorLattice.Disjoint (w₀ ⊓ (ε⁻¹ • u)) v :=
    VectorLattice.disjoint_of_abs_le_left
      (by rw [abs_of_nonneg hw₁, abs_of_nonneg (smul_nonneg (inv_nonneg.mpr hε.le) hu)]
          exact inf_le_right)
      (VectorLattice.disjoint_smul_left ε⁻¹ huv)
  have hw₂_eq : w₀ - (w₀ ⊓ (ε⁻¹ • u)) = ε⁻¹ • (u - ε • w₀)⁻ := by
    rw [sub_inf, sub_self, ← VectorLattice.negPart_smul_of_nonneg (inv_nonneg.mpr hε.le),
      negPart_def, smul_sub, inv_smul_smul₀ hε.ne', neg_sub, sup_comm]
  exact ⟨hu_ε, hw₁, hw₂_eq ▸ smul_nonneg (inv_nonneg.mpr hε.le) (negPart_nonneg _),
    hu_ε_v, hw₁_v, hw₂_eq ▸ VectorLattice.disjoint_smul_right ε⁻¹
      (VectorLattice.disjoint_posPart_negPart (u - ε • w₀))⟩

private lemma tendsto_posPart_sub_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] {u w₀ : E}
    (hu : 0 ≤ u) (hw₀ : 0 ≤ w₀) :
    Tendsto (fun n : ℕ ↦ (u - (((n : ℝ) + 1)⁻¹) • w₀)⁺) atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖w₀‖)
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hle1 : (u - (((n : ℝ) + 1)⁻¹) • w₀)⁺ ≤ u := sup_le (sub_le_self u (smul_nonneg hε.le hw₀)) hu
  have hle2 : u - (u - (((n : ℝ) + 1)⁻¹) • w₀)⁺ ≤ (((n : ℝ) + 1)⁻¹) • w₀ :=
    sub_le_comm.mp (le_posPart _)
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr hle1) hle2).trans_eq
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε])

private lemma piecewise_comm_of_disjoint {α β : Type*} [DecidableEq α] {S T : Finset α}
    (hST : _root_.Disjoint S T) (f g h : α → β) :
    S.piecewise f (T.piecewise g h) = T.piecewise g (S.piecewise f h) := by
  ext i; by_cases hiS : i ∈ S
  · simp [hiS, Finset.disjoint_left.mp hST hiS]
  · by_cases hiT : i ∈ T <;> simp [hiS, hiT]

private lemma polarize_piecewise_eq_zero_of_disjoint_nonneg {m : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ContinuousHomogeneousPoly ℝ m E F} (hOA : VectorLattice.IsOrthogonallyAdditive P) :
    ∀ (k : ℕ) {S T : Finset (Fin m)},
      _root_.Disjoint S T → S.Nonempty → T.Nonempty → #((S ∪ T)ᶜ) = k →
      ∀ {u v : E}, 0 ≤ u → 0 ≤ v → VectorLattice.Disjoint u v →
      ∀ {z : Fin m → E}, (∀ i, 0 ≤ z i) →
        polarize P (S.piecewise (fun _ ↦ u) (T.piecewise (fun _ ↦ v) z)) = 0
  | 0, S, T, hST, hS, hT, hk, u, v, _, _, huv, z, _ => by
    have hcompl_empty : (S ∪ T)ᶜ = ∅ := Finset.card_eq_zero.mp hk
    have hunion : S ∪ T = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]; by_contra hi
      have hmem : i ∈ (S ∪ T)ᶜ := Finset.mem_compl.mpr hi; simp [hcompl_empty] at hmem
    have hpw : S.piecewise (fun _ ↦ u) (T.piecewise (fun _ ↦ v) z) =
        T.piecewise (fun _ ↦ v) (fun _ ↦ u) := by
      ext i; by_cases hiS : i ∈ S
      · simp [hiS, Finset.disjoint_left.mp hST hiS]
      · have hiT : i ∈ T := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ i)).resolve_left hiS
        simp [hiS, hiT]
    obtain ⟨i₀, hi₀⟩ := hS
    have hT_lt : #T < m := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hEq ↦
      Finset.disjoint_left.mp hST hi₀ (by rw [hEq]; exact Finset.mem_univ i₀))).trans_eq (by simp)
    rw [hpw]; exact polarize_piecewise_eq_zero_of_disjoint_base hOA huv hT hT_lt
  | k + 1, S, T, hST, hS, hT, hk, u, v, hu, hv, huv, z, hz => by
    obtain ⟨r₀, hr₀⟩ : ((S ∪ T)ᶜ).Nonempty := Finset.card_pos.mp (by omega)
    have hr₀S : r₀ ∉ S := fun h ↦ Finset.mem_compl.mp hr₀ (Finset.mem_union_left T h)
    have hr₀T : r₀ ∉ T := fun h ↦ Finset.mem_compl.mp hr₀ (Finset.mem_union_right S h)
    set w₀ : E := z r₀
    have heps_zero : ∀ {ε : ℝ}, 0 < ε →
        polarize P (S.piecewise (fun _ ↦ (u - ε • w₀)⁺) (T.piecewise (fun _ ↦ v) z)) = 0 := by
      intro ε hε
      obtain ⟨hu_ε, hw₁, hw₂, hu_ε_v, hw₁_v, hu_ε_w₂⟩ :=
        riesz_perturbation_disjoint hu (hz r₀) huv hε
      set u_ε : E := (u - ε • w₀)⁺
      set w₁ : E := w₀ ⊓ (ε⁻¹ • u)
      set w₂ : E := w₀ - w₁
      let z_base : Fin m → E := S.piecewise (fun _ ↦ u_ε) (T.piecewise (fun _ ↦ v) z)
      have hpart {A B : Finset (Fin m)} (hAB : _root_.Disjoint A B) (hrA : r₀ ∉ A) (hrB : r₀ ∉ B)
          (hB : B.Nonempty) (hkAB : #((insert r₀ A ∪ B)ᶜ) = k) {x₀ y₀ d : E}
          (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hd : 0 ≤ d) (hx₀y₀ : VectorLattice.Disjoint x₀ y₀)
          (hdy₀ : VectorLattice.Disjoint d y₀) :
          polarize P (Function.update (A.piecewise (fun _ ↦ x₀) (B.piecewise (fun _ ↦ y₀) z))
            r₀ d) = 0 := by
        have hstep := apply_update_eq_zero_of_piecewise_add_smul (polarize_domDomCongr P)
          (Finset.mem_insert_self r₀ A) x₀ d (B.piecewise (fun _ ↦ y₀) z) fun s hs ↦
            polarize_piecewise_eq_zero_of_disjoint_nonneg hOA k
              (Finset.disjoint_insert_left.mpr ⟨hrB, hAB⟩) (Finset.insert_nonempty r₀ A) hB hkAB
              (add_nonneg hx₀ (smul_nonneg hs hd)) hy₀
              (VectorLattice.disjoint_add_left hx₀y₀ (VectorLattice.disjoint_smul_left s hdy₀)) hz
        have hupd : Function.update ((insert r₀ A).piecewise (fun _ ↦ x₀)
              (B.piecewise (fun _ ↦ y₀) z)) r₀ d =
            Function.update (A.piecewise (fun _ ↦ x₀) (B.piecewise (fun _ ↦ y₀) z)) r₀ d := by
          ext i; by_cases hi : i = r₀
          · subst hi; simp
          · simp [hi]
        rwa [hupd] at hstep
      have hkS' : #((insert r₀ S ∪ T)ᶜ) = k := by
        have hEq : (insert r₀ S ∪ T)ᶜ = ((S ∪ T)ᶜ).erase r₀ := by
          ext i; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
            Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem hr₀, hk]; rfl
      have hkT' : #((insert r₀ T ∪ S)ᶜ) = k := by
        rw [Finset.insert_union, Finset.union_comm T S, ← Finset.insert_union]; exact hkS'
      have ha1 : polarize P (Function.update z_base r₀ w₁) = 0 :=
        hpart hST hr₀S hr₀T hT hkS' hu_ε hv hw₁ hu_ε_v hw₁_v
      have hb1 : polarize P (Function.update z_base r₀ w₂) = 0 := by
        rw [show z_base = T.piecewise (fun _ ↦ v) (S.piecewise (fun _ ↦ u_ε) z) from
          piecewise_comm_of_disjoint hST _ _ _]
        exact hpart hST.symm hr₀T hr₀S hS hkT' hv hu_ε hw₂ hu_ε_v.symm hu_ε_w₂.symm
      have hbase_eq : z_base = Function.update z_base r₀ (w₁ + w₂) := by
        ext i; by_cases hi : i = r₀
        · subst hi; simp [z_base, hr₀S, hr₀T, w₂, w₀]
        · simp [Function.update_of_ne hi]
      change polarize P z_base = 0
      rw [hbase_eq, (polarize P).map_update_add, ha1, hb1, add_zero]
    let zSeq : ℕ → Fin m → E := fun n ↦
      S.piecewise (fun _ ↦ (u - (((n : ℝ) + 1)⁻¹) • w₀)⁺) (T.piecewise (fun _ ↦ v) z)
    have hzSeq_lim : Tendsto zSeq atTop
        (𝓝 (S.piecewise (fun _ ↦ u) (T.piecewise (fun _ ↦ v) z))) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        by_cases hiS : i ∈ S
        · simpa [zSeq, hiS] using tendsto_posPart_sub_inv_smul hu (hz r₀)
        · simp [zSeq, hiS]
    have hlim1 : Tendsto (fun n ↦ polarize P (zSeq n)) atTop
        (𝓝 (polarize P (S.piecewise (fun _ ↦ u) (T.piecewise (fun _ ↦ v) z)))) :=
      (polarize P).cont.continuousAt.tendsto.comp hzSeq_lim
    have hlim2 : Tendsto (fun n ↦ polarize P (zSeq n)) atTop (𝓝 0) :=
      (funext fun n : ℕ ↦ heps_zero (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))) ▸
        tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Benyamini--Lassalle--Llavona / Bu--Buskes Theorem**: for `0 < m`, a continuous
`m`-homogeneous polynomial `P : E → F` from a real normed Riesz space `E` into a real normed space
`F` is orthogonally additive if and only if its symmetric polarization `polarize P` is
orthosymmetric. -/
theorem isOrthogonallyAdditive_iff_isOrthosymmetric_polarize {m : ℕ} (hm : 0 < m)
    (P : ContinuousHomogeneousPoly ℝ m E F) :
    VectorLattice.IsOrthogonallyAdditive P ↔
      ContinuousMultilinearMap.IsOrthosymmetric (polarize P) := by
  refine ⟨fun hOA ↦ ?_, fun hOS ↦ ?_⟩
  · rw [ContinuousMultilinearMap.isOrthosymmetric_iff]
    intro x i j hij hdisj
    let p : Fin m → E := fun r ↦ (x r)⁺
    let q : Fin m → E := fun r ↦ (x r)⁻
    have hx_eq : x = p + (-q) := by
      ext r; exact (posPart_sub_negPart (x r)).symm.trans (sub_eq_add_neg _ _)
    have hadd : polarize P (p + (-q)) = ∑ U : Finset (Fin m), polarize P (U.piecewise p (-q)) :=
      (polarize P).toMultilinearMap.map_add_univ p (-q)
    rw [hx_eq, hadd]
    refine Finset.sum_eq_zero fun U _ ↦ ?_
    let z : Fin m → E := U.piecewise p q
    have hUpw : U.piecewise p (-q) = Uᶜ.piecewise (fun r ↦ (-1 : ℝ) • z r) z := by
      ext r; by_cases hr : r ∈ U <;> simp [z, p, q, hr]
    rw [hUpw, (polarize P).map_piecewise_smul (fun _ ↦ (-1 : ℝ)) z Uᶜ]
    have hz_nonneg : ∀ r : Fin m, 0 ≤ z r := fun r ↦ by
      by_cases hr : r ∈ U <;> simp [z, p, q, hr, posPart_nonneg, negPart_nonneg]
    have hz_abs : ∀ r : Fin m, |z r| ≤ |x r| := fun r ↦ by
      by_cases hr : r ∈ U
      · simp only [z, p, U.piecewise_eq_of_mem _ _ hr, abs_of_nonneg (posPart_nonneg _)]
        exact sup_le (le_abs_self _) (abs_nonneg _)
      · simp only [z, q, U.piecewise_eq_of_notMem _ _ hr, abs_of_nonneg (negPart_nonneg _)]
        exact sup_le (neg_le_abs _) (abs_nonneg _)
    have hz_disj : VectorLattice.Disjoint (z i) (z j) :=
      VectorLattice.disjoint_of_abs_le_left (hz_abs i)
        (VectorLattice.disjoint_of_abs_le_right (hz_abs j) hdisj)
    have hz_id : ({i} : Finset (Fin m)).piecewise (fun _ ↦ z i)
        (({j} : Finset (Fin m)).piecewise (fun _ ↦ z j) z) = z := by
      ext r; by_cases hri : r = i
      · subst hri; simp
      · by_cases hrj : r = j
        · subst hrj; simp [hri]
        · simp [hri, hrj]
    have hAz : polarize P z = 0 := by
      rw [← hz_id]
      exact polarize_piecewise_eq_zero_of_disjoint_nonneg hOA
        #((({i} : Finset (Fin m)) ∪ {j})ᶜ)
        (Finset.disjoint_singleton.mpr hij) (Finset.singleton_nonempty i)
        (Finset.singleton_nonempty j) rfl (hz_nonneg i) (hz_nonneg j) hz_disj hz_nonneg
    rw [hAz, smul_zero]
  · have hP : P = ofMultilinear (polarize P) := ext fun x ↦ by
      rw [ofMultilinear_apply, polarize_diag]
    rw [hP]; exact ofMultilinear_isOrthogonallyAdditive_of_isOrthosymmetric hm hOS

/-- Sharpness of `hm : 0 < m` in `isOrthogonallyAdditive_iff_isOrthosymmetric_polarize`: on `ℝ`
in degree `m = 0`, the constant polynomial `x ↦ 1` (`ofFunctional 0 0 1`) has vacuously
orthosymmetric polarization yet is not orthogonally additive. -/
theorem exists_zero_deg_isOrthosymmetric_not_isOrthogonallyAdditive :
    ∃ P : ContinuousHomogeneousPoly ℝ 0 ℝ ℝ,
      ContinuousMultilinearMap.IsOrthosymmetric (polarize P) ∧
        ¬ VectorLattice.IsOrthogonallyAdditive P := by
  refine ⟨ofFunctional 0 (0 : StrongDual ℝ ℝ) (1 : ℝ),
    ContinuousMultilinearMap.isOrthosymmetric_of_subsingleton (polarize _), ?_⟩
  rw [isOrthogonallyAdditive_zero_deg_iff]
  intro h0; have h1 := DFunLike.congr_fun h0 (0 : ℝ); simp at h1

/-- For `0 < k` and `k ≤ m`, if a continuous `m`-homogeneous polynomial `P : E → F` on a real
normed Riesz space `E` is orthogonally additive, then for every `x : E` its `k`-th polynomial
Fréchet derivative `polyDeriv k P x` is an orthogonally additive continuous `k`-homogeneous
polynomial. -/
theorem isOrthogonallyAdditive_polyDeriv_of_le {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    {P : ContinuousHomogeneousPoly ℝ m E F} (hP : VectorLattice.IsOrthogonallyAdditive P)
    (x : E) : VectorLattice.IsOrthogonallyAdditive (polyDeriv k P x) := by
  have hOS : ContinuousMultilinearMap.IsOrthosymmetric (polarize P) :=
    (isOrthogonallyAdditive_iff_isOrthosymmetric_polarize (hk.trans_le hkm) P).mp hP
  rw [isOrthogonallyAdditive_iff_isOrthosymmetric_polarize hk (polyDeriv k P x),
    polarize_polyDeriv_eq_descFactorial_smul hkm P x]
  exact (hOS.curryConstLeft hkm x).smul (Nat.descFactorial m k : ℝ)

/-- For `0 < k < m`, if a continuous `m`-homogeneous polynomial `P : E → F` on a real normed Riesz
space `E` is orthogonally additive, then for every `x : E` its `k`-th polynomial Fréchet
derivative `polyDeriv k P x` is an orthogonally additive continuous `k`-homogeneous polynomial. -/
theorem isOrthogonallyAdditive_polyDeriv {k m : ℕ} (hk : 0 < k) (hkm : k < m)
    {P : ContinuousHomogeneousPoly ℝ m E F} (hP : VectorLattice.IsOrthogonallyAdditive P)
    (x : E) : VectorLattice.IsOrthogonallyAdditive (polyDeriv k P x) :=
  isOrthogonallyAdditive_polyDeriv_of_le hk hkm.le hP x

end BuBuskes

/-! ### Part 4: Boyd--Ryan--Snigireva Single-Power Theorem -/

section SinglePower

/-- For `0 < m`, if either `φ` or `-φ` is a Riesz homomorphism, then the rank-one monomial
`ofFunctional m φ v` is orthogonally additive for any target vector `v`. -/
theorem isOrthogonallyAdditive_ofFunctional_of_isRieszHom {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (hm : 0 < m)
    {φ : StrongDual ℝ E}
    (hφ : PaperLib.LinearMap.IsRieszHom φ.toLinearMap ∨
      PaperLib.LinearMap.IsRieszHom (-φ).toLinearMap) (v : F) :
    VectorLattice.IsOrthogonallyAdditive (ofFunctional m φ v) := by
  rw [VectorLattice.isOrthogonallyAdditive_iff]; intro x y hxy
  have hzero : φ x = 0 ∨ φ y = 0 := by
    rcases hφ with hpos | hneg
    · have hinf : |φ x| ⊓ |φ y| = 0 := by
        change |φ.toLinearMap x| ⊓ |φ.toLinearMap y| = 0
        rw [← hpos.map_abs, ← hpos.map_abs, ← hpos.map_inf,
          (VectorLattice.disjoint_iff x y).mp hxy, _root_.map_zero]
      rcases min_choice |φ x| |φ y| with h | h
      · exact Or.inl (abs_eq_zero.mp (h.symm.trans hinf))
      · exact Or.inr (abs_eq_zero.mp (h.symm.trans hinf))
    · have hinf : |(-φ) x| ⊓ |(-φ) y| = 0 := by
        change |(-φ).toLinearMap x| ⊓ |(-φ).toLinearMap y| = 0
        rw [← hneg.map_abs, ← hneg.map_abs, ← hneg.map_inf,
          (VectorLattice.disjoint_iff x y).mp hxy, _root_.map_zero]
      simp only [_root_.neg_apply, abs_neg] at hinf
      rcases min_choice |φ x| |φ y| with h | h
      · exact Or.inl (abs_eq_zero.mp (h.symm.trans hinf))
      · exact Or.inr (abs_eq_zero.mp (h.symm.trans hinf))
  simp only [ofFunctional_apply, _root_.map_add]
  rcases hzero with hx0 | hy0
  · rw [hx0, zero_add, zero_pow hm.ne', zero_smul, zero_add]
  · rw [hy0, add_zero, zero_pow hm.ne', zero_smul, add_zero]

private lemma continuous_posPart_of_hasSolidNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] : Continuous (fun x : E ↦ x⁺) := by
  refine (LipschitzWith.of_dist_le_mul fun a b ↦ ?_).continuous (K := 1)
  have hle : ∀ x y : E, x⁺ - y⁺ ≤ |x - y| := fun x y ↦ by
    have hx : x ≤ y⁺ + |x - y| :=
      (add_sub_cancel y x).symm.trans_le (add_le_add (le_posPart y) (le_abs_self (x - y)))
    exact sub_le_iff_le_add'.mpr (sup_le hx (add_nonneg (posPart_nonneg y) (abs_nonneg (x - y))))
  have habs : |a⁺ - b⁺| ≤ |a - b| :=
    abs_le'.mpr ⟨hle a b, (neg_sub a⁺ b⁺).trans_le ((hle b a).trans_eq (abs_sub_comm b a))⟩
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using HasSolidNorm.solid habs

private lemma isRieszHom_of_nonneg_of_disjoint_zero {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] {T : E →ₗ[ℝ] ℝ} (hpos : ∀ u : E, 0 ≤ u → 0 ≤ T u)
    (hdisj : ∀ ⦃u v : E⦄, VectorLattice.Disjoint u v → T u = 0 ∨ T v = 0) :
    PaperLib.LinearMap.IsRieszHom T := by
  rw [PaperLib.LinearMap.isRieszHom_iff_inf_posPart_negPart_eq_zero]; intro x
  rcases hdisj (VectorLattice.disjoint_posPart_negPart x) with hx1 | hx2
  · rw [hx1, inf_eq_left.mpr (hpos x⁻ (negPart_nonneg x))]
  · rw [hx2, inf_eq_right.mpr (hpos x⁺ (posPart_nonneg x))]

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [PosSMulMono ℝ E] [HasSolidNorm E]

/-- **Boyd--Ryan--Snigireva Single-Power Theorem**: for `1 < m` and a continuous linear functional
`φ : StrongDual ℝ E` on a real normed Riesz space `E`, the `m`-homogeneous monomial
`ofFunctional m φ (1 : ℝ)` (`x ↦ (φ x) ^ m`) is orthogonally additive if and only if `φ` or `-φ`
is a Riesz homomorphism. -/
theorem isOrthogonallyAdditive_ofFunctional_one_iff {m : ℕ} (hm : 1 < m) (φ : StrongDual ℝ E) :
    VectorLattice.IsOrthogonallyAdditive (ofFunctional m φ (1 : ℝ)) ↔
      PaperLib.LinearMap.IsRieszHom φ.toLinearMap ∨
        PaperLib.LinearMap.IsRieszHom (-φ).toLinearMap := by
  refine ⟨fun hOA ↦ ?_, fun hR ↦
    isOrthogonallyAdditive_ofFunctional_of_isRieszHom (Nat.zero_lt_of_lt hm) hR (1 : ℝ)⟩
  have hOS :=
    (isOrthogonallyAdditive_iff_isOrthosymmetric_polarize (Nat.zero_lt_of_lt hm) _).mp hOA
  have hdisj_zero : ∀ ⦃u v : E⦄, VectorLattice.Disjoint u v → φ u = 0 ∨ φ v = 0 := by
    intro u v huv
    let i₀ : Fin m := ⟨0, Nat.zero_lt_of_lt hm⟩
    let i₁ : Fin m := ⟨1, hm⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    let z : Fin m → E := Function.update (fun _ : Fin m ↦ v) i₀ u
    have hz : polarize (ofFunctional m φ (1 : ℝ)) z = 0 :=
      hOS hi₀₁ (by simpa [z, i₀, i₁, Function.update_of_ne hi₀₁.symm] using huv)
    rw [polarize_ofFunctional_apply, smul_eq_mul, mul_one,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)] at hz
    have herase : ∏ i ∈ Finset.univ.erase i₀, φ (z i) = (φ v) ^ (m - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase i₀, φ (z i) = ∏ _ ∈ Finset.univ.erase i₀, φ v :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [z, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [herase] at hz; dsimp [z] at hz; rw [Function.update_self] at hz
    rcases mul_eq_zero.mp hz with hu0 | hv0
    · exact Or.inl hu0
    · exact Or.inr (eq_zero_of_pow_eq_zero hv0)
  by_contra hnot; push Not at hnot; obtain ⟨hnot_pos, hnot_neg⟩ := hnot
  have hex_neg : ∃ v : E, 0 ≤ v ∧ φ v < 0 := by
    by_contra! hall_nonneg
    exact hnot_pos (isRieszHom_of_nonneg_of_disjoint_zero hall_nonneg hdisj_zero)
  have hex_pos : ∃ u : E, 0 ≤ u ∧ 0 < φ u := by
    by_contra! hall_nonpos
    exact hnot_neg (isRieszHom_of_nonneg_of_disjoint_zero
      (fun u hu ↦ by simpa using hall_nonpos u hu) fun _ _ huv ↦ by simpa using hdisj_zero huv)
  obtain ⟨u₀, hu₀, hφu₀⟩ := hex_pos; obtain ⟨v₀, hv₀, hφv₀⟩ := hex_neg
  let u : E := (φ u₀)⁻¹ • u₀
  let v : E := (-φ v₀)⁻¹ • v₀
  have hu : 0 ≤ u := smul_nonneg (inv_nonneg.mpr hφu₀.le) hu₀
  have hv : 0 ≤ v := smul_nonneg (inv_nonneg.mpr (neg_nonneg.mpr hφv₀.le)) hv₀
  have hφu : φ u = 1 := by rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hφu₀.ne']
  have hφv : φ v = -1 := by
    rw [φ.map_smul, smul_eq_mul]
    calc (-φ v₀)⁻¹ * φ v₀ = -((-φ v₀)⁻¹ * (-φ v₀)) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ (neg_pos.mpr hφv₀).ne']
  let T : ℝ := ‖φ‖ * ‖v‖ + 1
  have hT_nonneg : 0 ≤ T := by positivity
  let α : ℝ → ℝ := fun t ↦ φ ((t • u - v)⁺)
  let β : ℝ → ℝ := fun t ↦ φ ((t • u - v)⁻)
  have hα_cont : Continuous α := φ.cont.comp (continuous_posPart_of_hasSolidNorm.comp
    ((continuous_id.smul continuous_const).sub continuous_const))
  have hα0 : α 0 = 0 := by simp [α, show (-v)⁺ = 0 from sup_eq_right.mpr (neg_nonpos.mpr hv)]
  have hdiff_s (s : ℝ) : α s - β s = s + 1 := by
    dsimp [α, β]; rw [← φ.map_sub, posPart_sub_negPart, φ.map_sub, φ.map_smul, smul_eq_mul,
      hφu, hφv]; ring
  have hαT : 2 ≤ α T := by
    have hneg_le : (T • u - v)⁻ ≤ v := by
      rw [negPart_def, neg_sub]; exact sup_le (sub_le_self v (smul_nonneg hT_nonneg hu)) hv
    have hβ_le : |β T| ≤ ‖φ‖ * ‖v‖ := by
      simpa only [β, Real.norm_eq_abs] using (φ.le_opNorm ((T • u - v)⁻)).trans
        (mul_le_mul_of_nonneg_left (norm_le_norm_of_nonneg_of_le (negPart_nonneg _) hneg_le)
          (norm_nonneg φ))
    have hβ_neg : -(‖φ‖ * ‖v‖) ≤ β T := neg_le_of_abs_le hβ_le
    have hT1 := hdiff_s T; dsimp [T] at hT1; linarith
  obtain ⟨t, htIcc, ht_eq⟩ := intermediate_value_Icc hT_nonneg hα_cont.continuousOn
    (⟨by linarith, by linarith⟩ : (1 / 2 : ℝ) ∈ Set.Icc (α 0) (α T))
  have hβt : β t = 0 :=
    (hdisj_zero (VectorLattice.disjoint_posPart_negPart (t • u - v))).resolve_left
      (by linarith : α t ≠ 0)
  have ht1 := hdiff_s t; have ht_nonneg : 0 ≤ t := htIcc.1; linarith

/-- Nonzero scalar multiple version of `isOrthogonallyAdditive_ofFunctional_one_iff`: for `c ≠ 0`
and `1 < m`, `c • ofFunctional m φ (1 : ℝ)` is orthogonally additive if and only if `φ` or `-φ` is
a Riesz homomorphism. -/
theorem isOrthogonallyAdditive_smul_ofFunctional_one_iff {c : ℝ} (hc : c ≠ 0) {m : ℕ} (hm : 1 < m)
    (φ : StrongDual ℝ E) :
    VectorLattice.IsOrthogonallyAdditive (c • ofFunctional m φ (1 : ℝ)) ↔
      PaperLib.LinearMap.IsRieszHom φ.toLinearMap ∨
        PaperLib.LinearMap.IsRieszHom (-φ).toLinearMap := by
  rw [← isOrthogonallyAdditive_ofFunctional_one_iff hm φ]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul c⟩
  have h' := h.smul c⁻¹
  have hfn : (c⁻¹ • ⇑(c • ofFunctional m φ (1 : ℝ))) = ⇑(ofFunctional m φ (1 : ℝ)) := by
    ext x
    simp [ContinuousHomogeneousPoly.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hc]
  rwa [hfn] at h'

/-- Sharpness of `hm : 1 < m` in `isOrthogonallyAdditive_ofFunctional_one_iff`: on the Banach
lattice `Fin 2 → ℝ` in degree `m = 1`, the functional `φ x = x 0 + x 1` defines an orthogonally
additive `1`-homogeneous polynomial `ofFunctional 1 φ 1`, yet neither `φ` nor `-φ` is a Riesz
homomorphism. -/
theorem exists_deg_one_isOrthogonallyAdditive_not_isRieszHom :
    ∃ φ : StrongDual ℝ (Fin 2 → ℝ),
      VectorLattice.IsOrthogonallyAdditive (ofFunctional 1 φ (1 : ℝ)) ∧
        ¬ PaperLib.LinearMap.IsRieszHom φ.toLinearMap ∧
          ¬ PaperLib.LinearMap.IsRieszHom (-φ).toLinearMap := by
  let φ : StrongDual ℝ (Fin 2 → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [VectorLattice.isOrthogonallyAdditive_iff]; intro x y _
    simp [ofFunctional_apply, _root_.map_add]
  · intro hpos
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have h1 : φ (e₀ ⊔ e₁) = φ e₀ ⊔ φ e₁ := hpos e₀ e₁
    have hsup : (e₀ ⊔ e₁) = fun _ : Fin 2 ↦ (1 : ℝ) := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hsup] at h1; simp [φ, e₀, e₁] at h1
  · intro hneg
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have h1 : (-φ) (e₀ ⊔ e₁) = (-φ) e₀ ⊔ (-φ) e₁ := hneg e₀ e₁
    have hsup : (e₀ ⊔ e₁) = fun _ : Fin 2 ↦ (1 : ℝ) := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hsup] at h1; simp [φ, e₀, e₁] at h1

end SinglePower

end ContinuousHomogeneousPoly

end PaperLib

end
