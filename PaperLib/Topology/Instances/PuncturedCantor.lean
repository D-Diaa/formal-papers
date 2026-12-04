module

public import PaperLib.Order.BooleanAlgebra.GeneralizedBoolean.StoneDuality
public import PaperLib.Topology.Instances.BrouwerCantor
public import Mathlib.Order.Atoms
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Topology.Separation.Regular

/-!
# Locally Compact Stone Spaces and the Punctured Cantor Space

This module develops the topological dictionary between Boolean spaces (locally compact Stone
spaces) and their generalized Boolean algebras `TopologicalSpace.CompactOpens X` of compact-open
subsets, establishes the Stone-space permanence of the Alexandroff one-point compactification
`OnePoint X` together with topological homogeneity of Cantor space, and proves the topological
characterization of the punctured Cantor space (`cantorSet \ {0}` and
`{x : ℕ → Bool // x ≠ fun _ ↦ false}`):

1. **Topological dictionary for Boolean spaces**: proves that a topological space `X` satisfies
   `IsBooleanSpace X` if and only if `X` is Hausdorff, locally compact, and totally disconnected
   (equivalently, zero-dimensional), and establishes for Boolean spaces:
   - `SecondCountableTopology X ↔ Countable (CompactOpens X)`;
   - `Nonempty X ↔ Nontrivial (CompactOpens X)`;
   - `CompactSpace X ↔ ∃ T : CompactOpens X, ∀ K : CompactOpens X, K ≤ T` (equivalently
     `Nonempty (OrderTop (CompactOpens X))`);
   - `IsAtom K ↔ ∃ x : X, IsOpen ({x} : Set X) ∧ (K : Set X) = {x}` and atomlessness of
     `CompactOpens X` if and only if `X` has no isolated points.
2. **Homogeneity of Cantor spaces and Stone structure of `OnePoint X`**: constructs involutive
   coordinatewise addition-modulo-2 homeomorphisms `TopologicalSpace.natBoolXorHomeomorph` on
   `ℕ → Bool`, deduces topological homogeneity of `ℕ → Bool` and `cantorSet` along with basepoint
   independence of punctured Cantor spaces, and shows that for any Boolean space `X` the family
   `TopologicalSpace.onePointClopenBasis X` of images and complements of `CompactOpens X` in
   `OnePoint X` is a clopen topological basis (countable whenever `X` is second-countable), while
   characterizing isolated points of `OnePoint X` in terms of isolated points and compactness of
   `X`.
3. **Topological characterization of the punctured Cantor space**: combines `OnePoint X`,
   Brouwer's theorem (`PaperLib.Topology.Instances.BrouwerCantor`), and homogeneity of
   `cantorSet` to prove that a topological space `X` is homeomorphic to
   `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` (equivalently `↥(cantorSet \ {0})` or
   `{x : ℕ → Bool // x ≠ fun _ ↦ false}`) if and only if `X` is Hausdorff, locally compact,
   second-countable, totally disconnected, nonempty, non-compact, and has no isolated points.
4. **Positive and separating witnesses**: proves that `ℕ × (ℕ → Bool)` (with discrete `ℕ`) is
   homeomorphic to the punctured Cantor space, whereas `cantorSet` (compact), `ℕ` (isolated
   points), and `ℝ` (connected and nontrivial) are not.

## Main declarations

- `TopologicalSpace.zeroDimensionalSpace_of_isBooleanSpace`
- `TopologicalSpace.isBooleanSpace_of_totallyDisconnected`
- `TopologicalSpace.isBooleanSpace_iff_t2_locallyCompact_totallyDisconnected`
- `TopologicalSpace.isBooleanSpace_iff_t2_locallyCompact_zeroDimensional`
- `TopologicalSpace.countable_compactOpens_of_secondCountable`
- `TopologicalSpace.secondCountableTopology_iff_countable_compactOpens`
- `TopologicalSpace.nonempty_iff_nontrivial_compactOpens`
- `TopologicalSpace.compactSpace_iff_exists_top_compactOpens`
- `TopologicalSpace.compactSpace_iff_nonempty_orderTop_compactOpens`
- `TopologicalSpace.isAtom_compactOpens_iff`
- `TopologicalSpace.forall_not_isAtom_compactOpens_iff`
- `TopologicalSpace.natBoolXorHomeomorph`
- `TopologicalSpace.exists_homeomorph_nat_bool_apply_eq`
- `TopologicalSpace.exists_homeomorph_cantorSet_apply_eq`
- `TopologicalSpace.cantorSetHomeomorphNatToBool_symm_false`
- `TopologicalSpace.cantorSetHomeomorphNatToBool_zero`
- `TopologicalSpace.puncturedHomeomorph`
- `TopologicalSpace.puncturedCantorHomeomorphComplZero`
- `TopologicalSpace.puncturedCantorHomeomorphPuncturedNatBool`
- `TopologicalSpace.nonempty_homeomorph_punctured_cantorSet_of_pt`
- `TopologicalSpace.nonempty_homeomorph_punctured_nat_bool_of_pt`
- `TopologicalSpace.onePointClopenBasis`
- `TopologicalSpace.isClopen_of_mem_onePointClopenBasis`
- `TopologicalSpace.isTopologicalBasis_onePointClopenBasis`
- `TopologicalSpace.zeroDimensionalSpace_onePoint_of_isBooleanSpace`
- `TopologicalSpace.isBooleanSpace_onePoint`
- `TopologicalSpace.secondCountableTopology_onePoint_of_isBooleanSpace`
- `TopologicalSpace.isOpen_singleton_coe_onePoint_iff`
- `TopologicalSpace.isOpen_singleton_infty_onePoint_iff`
- `TopologicalSpace.forall_not_isOpen_singleton_onePoint_iff`
- `TopologicalSpace.onePointComplInftyHomeomorph`
- `TopologicalSpace.locallyCompactSpace_punctured_nat_bool`
- `TopologicalSpace.locallyCompactSpace_punctured_cantorSet`
- `TopologicalSpace.not_compactSpace_punctured_nat_bool`
- `TopologicalSpace.not_compactSpace_punctured_cantorSet`
- `TopologicalSpace.not_isOpen_singleton_punctured_nat_bool`
- `TopologicalSpace.not_isOpen_singleton_punctured_cantorSet`
- `TopologicalSpace.nonempty_homeomorph_punctured_cantorSet_of_no_isolated`
- `TopologicalSpace.nonempty_homeomorph_punctured_nat_bool_of_no_isolated`
- `TopologicalSpace.nonempty_homeomorph_punctured_cantorSet_iff`
- `TopologicalSpace.nonempty_homeomorph_punctured_nat_bool_iff`
- `TopologicalSpace.nonempty_homeomorph_cantorSet_diff_zero_iff`
- `TopologicalSpace.nonempty_homeomorph_punctured_cantorSet_iff_isBooleanSpace`
- `TopologicalSpace.nonempty_homeomorph_punctured_cantorSet_iff_compactOpens`
- `TopologicalSpace.not_compactSpace_nat_prod_nat_bool`
- `TopologicalSpace.not_isOpen_singleton_nat_prod_nat_bool`
- `TopologicalSpace.nonempty_homeomorph_nat_prod_nat_bool_punctured_cantorSet`
- `TopologicalSpace.nonempty_homeomorph_nat_prod_nat_bool_punctured_nat_bool`
- `TopologicalSpace.not_nonempty_homeomorph_cantorSet_punctured_cantorSet`
- `TopologicalSpace.not_nonempty_homeomorph_nat_punctured_cantorSet`
- `TopologicalSpace.not_nonempty_homeomorph_real_punctured_cantorSet`
-/

@[expose] public section

open Function Set Topology
open PaperLib (IsBooleanSpace)
open scoped OnePoint PaperLib

namespace TopologicalSpace

/-! ### Topological dictionary for Boolean spaces and compact-open algebras -/

section BooleanSpaceDictionary

/-- Every Boolean space is zero-dimensional, since every compact-open subset of a Hausdorff space
is clopen and compact-open subsets form a topological basis. Together with Hausdorff separation,
this yields `TotallySeparatedSpace X` and `TotallyDisconnectedSpace X`. -/
theorem zeroDimensionalSpace_of_isBooleanSpace
    (X : Type*) [TopologicalSpace X] [IsBooleanSpace X] : ZeroDimensionalSpace X :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (u := {s : Set X | IsCompact s ∧ IsOpen s}) (fun _ h ↦ ⟨h.1.isClosed, h.2⟩)
    IsBooleanSpace.isTopologicalBasis_isCompact_isOpen

/-- Every locally compact Hausdorff totally disconnected space is a Boolean space: inside any open
neighborhood `U` of `x`, local compactness provides a compact set `M ⊆ U` with `x ∈ interior M`,
and zero-dimensionality furnishes a clopen set `C ⊆ interior M` containing `x`, which is closed in
`M` and hence compact as well as open. -/
theorem isBooleanSpace_of_totallyDisconnected
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] : IsBooleanSpace X where
  t2Space := inferInstance
  isTopologicalBasis_isCompact_isOpen := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2) fun x U hxU hU ↦ ?_
    obtain ⟨M, hMc, hxM, hMU⟩ := exists_compact_subset hU hxU
    obtain ⟨C, hCc, hxC, hCM⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hxM
    have hCsub : C ⊆ M := hCM.trans interior_subset
    exact ⟨C, ⟨hMc.of_isClosed_subset hCc.isClosed hCsub, hCc.isOpen⟩, hxC, hCsub.trans hMU⟩

/-- A topological space is a Boolean space if and only if it is Hausdorff, locally compact, and
totally disconnected. -/
theorem isBooleanSpace_iff_t2_locallyCompact_totallyDisconnected
    (X : Type*) [TopologicalSpace X] :
    IsBooleanSpace X ↔ T2Space X ∧ LocallyCompactSpace X ∧ TotallyDisconnectedSpace X :=
  ⟨fun _ ↦
    have _ : ZeroDimensionalSpace X := zeroDimensionalSpace_of_isBooleanSpace X
    ⟨inferInstance, inferInstance, inferInstance⟩,
   fun ⟨_, _, _⟩ ↦ isBooleanSpace_of_totallyDisconnected X⟩

/-- A topological space is a Boolean space if and only if it is Hausdorff, locally compact, and
zero-dimensional. -/
theorem isBooleanSpace_iff_t2_locallyCompact_zeroDimensional
    (X : Type*) [TopologicalSpace X] :
    IsBooleanSpace X ↔ T2Space X ∧ LocallyCompactSpace X ∧ ZeroDimensionalSpace X :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance, zeroDimensionalSpace_of_isBooleanSpace X⟩,
   fun ⟨_, _, _⟩ ↦ isBooleanSpace_of_totallyDisconnected X⟩

/-- Every second-countable topological space has at most countably many compact-open subsets,
because each compact-open subset is a finite union of members of `countableBasis X`. -/
theorem countable_compactOpens_of_secondCountable
    (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    Countable (CompactOpens X) := by
  have hcov : ∀ K : CompactOpens X,
      ∃ t : Finset (countableBasis X), (K : Set X) = (SetLike.coe t).sUnion :=
    fun K ↦ eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open (countableBasis X)
      (isBasis_countableBasis X) (K : Set X) K.isCompact K.isOpen
  let f : CompactOpens X → Finset (countableBasis X) := fun K ↦ (hcov K).choose
  have hf : Injective f := by
    intro K L hKL
    ext1
    rw [(hcov K).choose_spec, (hcov L).choose_spec, show (hcov K).choose = (hcov L).choose from hKL]
  exact hf.countable

/-- A Boolean space `X` is second-countable if and only if its generalized Boolean algebra
`CompactOpens X` of compact-open subsets is countable. -/
theorem secondCountableTopology_iff_countable_compactOpens
    {X : Type*} [TopologicalSpace X] [IsBooleanSpace X] :
    SecondCountableTopology X ↔ Countable (CompactOpens X) where
  mp _ := countable_compactOpens_of_secondCountable X
  mpr _ := by
    have hEq : {s : Set X | IsCompact s ∧ IsOpen s} =
        range (fun K : CompactOpens X ↦ (K : Set X)) := by
      ext s
      exact ⟨fun ⟨hsc, hso⟩ ↦ ⟨⟨⟨s, hsc⟩, hso⟩, rfl⟩,
        fun ⟨K, hK⟩ ↦ hK ▸ ⟨K.isCompact, K.isOpen⟩⟩
    refine IsBooleanSpace.isTopologicalBasis_isCompact_isOpen.secondCountableTopology ?_
    rw [hEq]
    exact countable_range _

/-- A Boolean space `X` is nonempty if and only if `CompactOpens X` is nontrivial. -/
theorem nonempty_iff_nontrivial_compactOpens
    {X : Type*} [TopologicalSpace X] [IsBooleanSpace X] :
    Nonempty X ↔ Nontrivial (CompactOpens X) where
  mp := fun ⟨x⟩ ↦ by
    obtain ⟨K, hxK, _⟩ := IsBooleanSpace.exists_compactOpens_subset isOpen_univ (mem_univ x)
    refine ⟨⟨K, ⊥, fun hbot ↦ ?_⟩⟩
    have hxempty : x ∈ (⊥ : CompactOpens X) := hbot ▸ hxK
    exact notMem_empty x hxempty
  mpr := fun ⟨K, L, hKL⟩ ↦ by
    by_contra! hemp
    exact hKL (CompactOpens.ext <| (eq_empty_of_isEmpty (K : Set X)).trans
      (eq_empty_of_isEmpty (L : Set X)).symm)

/-- A Boolean space `X` is compact if and only if its generalized Boolean algebra `CompactOpens X`
possesses a greatest element. -/
theorem compactSpace_iff_exists_top_compactOpens
    {X : Type*} [TopologicalSpace X] [IsBooleanSpace X] :
    CompactSpace X ↔ ∃ T : CompactOpens X, ∀ K : CompactOpens X, K ≤ T where
  mp _ := ⟨⊤, fun _ ↦ subset_univ _⟩
  mpr := fun ⟨T, hT⟩ ↦ by
    have hT_univ : (T : Set X) = univ := eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨K, hxK, _⟩ := IsBooleanSpace.exists_compactOpens_subset isOpen_univ (mem_univ x)
      exact hT K hxK
    exact isCompact_univ_iff.mp (hT_univ ▸ T.isCompact)

/-- Order-theoretic restatement of `compactSpace_iff_exists_top_compactOpens`: a Boolean space `X`
is compact if and only if `CompactOpens X` admits an `OrderTop` structure. -/
theorem compactSpace_iff_nonempty_orderTop_compactOpens
    {X : Type*} [TopologicalSpace X] [IsBooleanSpace X] :
    CompactSpace X ↔ Nonempty (OrderTop (CompactOpens X)) :=
  compactSpace_iff_exists_top_compactOpens.trans
    ⟨fun ⟨T, hT⟩ ↦ ⟨{ top := T, le_top := hT }⟩, fun ⟨inst⟩ ↦ ⟨inst.top, inst.le_top⟩⟩

/-- In a Boolean space `X`, an element `K : CompactOpens X` is an atom if and only if `K` is an
open singleton `{x}` (that is, `x` is an isolated point of `X` and `(K : Set X) = {x}`). -/
theorem isAtom_compactOpens_iff
    {X : Type*} [TopologicalSpace X] [IsBooleanSpace X] {K : CompactOpens X} :
    IsAtom K ↔ ∃ x : X, IsOpen ({x} : Set X) ∧ (K : Set X) = {x} where
  mp hK := by
    have hne : (K : Set X).Nonempty := nonempty_iff_ne_empty.mpr fun he ↦
      hK.ne_bot (CompactOpens.ext he)
    obtain ⟨x, hxK⟩ := hne
    have hEq : (K : Set X) = {x} := by
      refine Subset.antisymm (fun y hyK ↦ ?_) (singleton_subset_iff.mpr hxK)
      by_contra hyx
      change y ≠ x at hyx
      obtain ⟨U, _, hUo, _, hxU, hyV, hdisj⟩ := t2_separation hyx.symm
      obtain ⟨L, hxL, hLU⟩ :=
        IsBooleanSpace.exists_compactOpens_subset (hUo.inter K.isOpen) ⟨hxU, hxK⟩
      have hLK_le : L ≤ K := fun _ hz ↦ (hLU hz).2
      have hLK_ne : L ≠ K := fun hLK_eq ↦
        Set.disjoint_left.mp hdisj (hLU (hLK_eq.symm ▸ hyK : y ∈ L)).1 hyV
      have hLbot : L = ⊥ := hK.2 L (lt_of_le_of_ne hLK_le hLK_ne)
      exact notMem_empty x (show x ∈ (⊥ : CompactOpens X) from hLbot ▸ hxL)
    exact ⟨x, hEq ▸ K.isOpen, hEq⟩
  mpr := fun ⟨x, _, hEq⟩ ↦ by
    refine ⟨fun hbot ↦ singleton_ne_empty x (hEq.symm.trans (congrArg SetLike.coe hbot)),
      fun L hLK ↦ CompactOpens.ext ?_⟩
    have hssub : (L : Set X) ⊂ {x} := hEq ▸ (SetLike.coe_ssubset_coe.mpr hLK)
    exact ssubset_singleton_iff.mp hssub

/-- For a Boolean space `X`, the generalized Boolean algebra `CompactOpens X` is atomless if and
only if `X` has no isolated points. -/
theorem forall_not_isAtom_compactOpens_iff
    {X : Type*} [TopologicalSpace X] [IsBooleanSpace X] :
    (∀ K : CompactOpens X, ¬ IsAtom K) ↔ ∀ x : X, ¬ IsOpen ({x} : Set X) where
  mp hno x hx :=
    hno ⟨⟨{x}, isCompact_singleton⟩, hx⟩ (isAtom_compactOpens_iff.mpr ⟨x, hx, rfl⟩)
  mpr hno K hK := by
    obtain ⟨x, hx, _⟩ := isAtom_compactOpens_iff.mp hK
    exact hno x hx

end BooleanSpaceDictionary

/-! ### Topological homogeneity of Cantor spaces and punctured carriers -/

section HomogeneityAndPuncturedCarriers

/-- Coordinatewise Boolean XOR translation `x ↦ (n ↦ xor (d n) (x n))` as an involutive
homeomorphism of Cantor space `ℕ → Bool`. -/
def natBoolXorHomeomorph (d : ℕ → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := xor (d n) (x n)
  invFun x n := xor (d n) (x n)
  left_inv x := funext fun n ↦ by
    change xor (d n) (xor (d n) (x n)) = x n
    cases d n <;> cases x n <;> rfl
  right_inv x := funext fun n ↦ by
    change xor (d n) (xor (d n) (x n)) = x n
    cases d n <;> cases x n <;> rfl
  continuous_toFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := xor (d n))).comp (continuous_apply n)
  continuous_invFun := continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := xor (d n))).comp (continuous_apply n)

/-- Definitional unfolding of `natBoolXorHomeomorph` at a sequence and coordinate. -/
theorem natBoolXorHomeomorph_def (d x : ℕ → Bool) (n : ℕ) :
    natBoolXorHomeomorph d x n = xor (d n) (x n) := rfl

@[simp, grind =]
lemma natBoolXorHomeomorph_apply (d x : ℕ → Bool) (n : ℕ) :
    natBoolXorHomeomorph d x n = xor (d n) (x n) := rfl

@[simp, grind =]
lemma natBoolXorHomeomorph_symm (d : ℕ → Bool) :
    (natBoolXorHomeomorph d).symm = natBoolXorHomeomorph d := rfl

/-- Cantor space `ℕ → Bool` is topologically homogeneous: for any `a b : ℕ → Bool`, there exists a
homeomorphism `h : (ℕ → Bool) ≃ₜ (ℕ → Bool)` satisfying `h a = b`. -/
theorem exists_homeomorph_nat_bool_apply_eq (a b : ℕ → Bool) :
    ∃ h : (ℕ → Bool) ≃ₜ (ℕ → Bool), h a = b :=
  ⟨natBoolXorHomeomorph (fun n ↦ xor (a n) (b n)), funext fun n ↦ by
    simp only [natBoolXorHomeomorph_apply]
    cases a n <;> cases b n <;> rfl⟩

/-- The ternary Cantor set `cantorSet` is topologically homogeneous: for any `a b : cantorSet`,
there exists a homeomorphism `h : cantorSet ≃ₜ cantorSet` satisfying `h a = b`. -/
theorem exists_homeomorph_cantorSet_apply_eq (a b : cantorSet) :
    ∃ h : cantorSet ≃ₜ cantorSet, h a = b := by
  obtain ⟨h₀, hh₀⟩ := exists_homeomorph_nat_bool_apply_eq
    (cantorSetHomeomorphNatToBool a) (cantorSetHomeomorphNatToBool b)
  refine ⟨cantorSetHomeomorphNatToBool.trans (h₀.trans cantorSetHomeomorphNatToBool.symm), ?_⟩
  simp [hh₀]

/-- The inverse ternary-digit homeomorphism sends the constant-`false` sequence to `0 ∈ cantorSet`.
-/
theorem cantorSetHomeomorphNatToBool_symm_false :
    cantorSetHomeomorphNatToBool.symm (fun _ ↦ false) = ⟨0, zero_mem_cantorSet⟩ := by
  apply Subtype.ext
  change Real.ofDigits (fun _ : ℕ ↦ (0 : Fin 3)) = 0
  simp [Real.ofDigits, Real.ofDigitsTerm]

/-- The canonical ternary-digit homeomorphism `cantorSetHomeomorphNatToBool` maps
`0 ∈ cantorSet` to `fun _ ↦ false`. -/
theorem cantorSetHomeomorphNatToBool_zero :
    cantorSetHomeomorphNatToBool ⟨0, zero_mem_cantorSet⟩ = fun _ ↦ false := by
  rw [← cantorSetHomeomorphNatToBool_symm_false, Homeomorph.apply_symm_apply]

/-- Restricting a homeomorphism `e : X ≃ₜ Y` sending `x₀` to `y₀` yields a homeomorphism between
the punctured spaces `{x : X // x ≠ x₀}` and `{y : Y // y ≠ y₀}`. -/
def puncturedHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (hxy : e x₀ = y₀) :
    {x : X // x ≠ x₀} ≃ₜ {y : Y // y ≠ y₀} where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective (h.trans hxy.symm))⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 (by rw [← e.apply_symm_apply y.1, h, hxy])⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Definitional unfolding of `puncturedHomeomorph` on underlying values. -/
theorem puncturedHomeomorph_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (hxy : e x₀ = y₀) (x : {x : X // x ≠ x₀}) :
    (puncturedHomeomorph e hxy x : Y) = e x.1 := rfl

@[simp, grind =]
lemma coe_puncturedHomeomorph_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (hxy : e x₀ = y₀) (x : {x : X // x ≠ x₀}) :
    (puncturedHomeomorph e hxy x : Y) = e x.1 := rfl

@[simp, grind =]
lemma coe_puncturedHomeomorph_symm_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x₀ : X} {y₀ : Y} (hxy : e x₀ = y₀) (y : {y : Y // y ≠ y₀}) :
    ((puncturedHomeomorph e hxy).symm y : X) = e.symm y.1 := rfl

/-- Canonical homeomorphism between the punctured Cantor subtype
`{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` and the real subset `↥(cantorSet \ {0})`. -/
def puncturedCantorHomeomorphComplZero :
    {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩} ≃ₜ ↥(cantorSet \ {0}) where
  toFun x := ⟨x.1.1, ⟨x.1.2, fun h0 : x.1.1 = 0 ↦ x.2 (Subtype.ext h0)⟩⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Definitional unfolding of `puncturedCantorHomeomorphComplZero` on real coordinates. -/
theorem puncturedCantorHomeomorphComplZero_def
    (x : {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) :
    (puncturedCantorHomeomorphComplZero x : ℝ) = x.1.1 := rfl

@[simp, grind =]
lemma coe_puncturedCantorHomeomorphComplZero_apply
    (x : {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) :
    (puncturedCantorHomeomorphComplZero x : ℝ) = x.1.1 := rfl

@[simp, grind =]
lemma coe_puncturedCantorHomeomorphComplZero_symm_apply (y : ↥(cantorSet \ {0})) :
    (((puncturedCantorHomeomorphComplZero.symm y : cantorSet) : ℝ)) = y.1 := rfl

/-- Canonical homeomorphism between `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` and the
punctured binary sequence space `{x : ℕ → Bool // x ≠ fun _ ↦ false}`. -/
noncomputable def puncturedCantorHomeomorphPuncturedNatBool :
    {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩} ≃ₜ {x : ℕ → Bool // x ≠ fun _ ↦ false} :=
  puncturedHomeomorph cantorSetHomeomorphNatToBool cantorSetHomeomorphNatToBool_zero

/-- Definitional unfolding of `puncturedCantorHomeomorphPuncturedNatBool`. -/
theorem puncturedCantorHomeomorphPuncturedNatBool_def
    (x : {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) :
    (puncturedCantorHomeomorphPuncturedNatBool x : ℕ → Bool) =
      cantorSetHomeomorphNatToBool x.1 := rfl

@[simp, grind =]
lemma coe_puncturedCantorHomeomorphPuncturedNatBool_apply
    (x : {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) :
    (puncturedCantorHomeomorphPuncturedNatBool x : ℕ → Bool) =
      cantorSetHomeomorphNatToBool x.1 := rfl

@[simp, grind =]
lemma coe_puncturedCantorHomeomorphPuncturedNatBool_symm_apply
    (y : {x : ℕ → Bool // x ≠ fun _ ↦ false}) :
    (puncturedCantorHomeomorphPuncturedNatBool.symm y : cantorSet) =
      cantorSetHomeomorphNatToBool.symm y.1 := rfl

/-- Puncturing `cantorSet` at any point `p` yields a space homeomorphic to `cantorSet` punctured at
`0`. -/
theorem nonempty_homeomorph_punctured_cantorSet_of_pt (p : cantorSet) :
    Nonempty ({x : cantorSet // x ≠ p} ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) := by
  obtain ⟨h, hp⟩ := exists_homeomorph_cantorSet_apply_eq p ⟨0, zero_mem_cantorSet⟩
  exact ⟨puncturedHomeomorph h hp⟩

/-- Puncturing `ℕ → Bool` at any sequence `s` yields a space homeomorphic to `ℕ → Bool` punctured
at `fun _ ↦ false`. -/
theorem nonempty_homeomorph_punctured_nat_bool_of_pt (s : ℕ → Bool) :
    Nonempty ({x : ℕ → Bool // x ≠ s} ≃ₜ {x : ℕ → Bool // x ≠ fun _ ↦ false}) := by
  obtain ⟨h, hs⟩ := exists_homeomorph_nat_bool_apply_eq s (fun _ ↦ false)
  exact ⟨puncturedHomeomorph h hs⟩

end HomogeneityAndPuncturedCarriers

/-! ### Clopen basis and Stone-space structure of the one-point compactification -/

section OnePointBooleanSpace

/-- The canonical family of subsets of `OnePoint X` consisting of the embedded images `(↑) '' K`
and their complements `((↑) '' K)ᶜ` as `K` ranges over `CompactOpens X`. -/
def onePointClopenBasis (X : Type*) [TopologicalSpace X] : Set (Set (OnePoint X)) :=
  (range fun K : CompactOpens X ↦ ((↑) '' (K : Set X) : Set (OnePoint X))) ∪
    (range fun K : CompactOpens X ↦ (((↑) '' (K : Set X) : Set (OnePoint X))ᶜ))

/-- Definitional unfolding of `onePointClopenBasis`. -/
theorem onePointClopenBasis_def (X : Type*) [TopologicalSpace X] :
    onePointClopenBasis X =
      (range fun K : CompactOpens X ↦ ((↑) '' (K : Set X) : Set (OnePoint X))) ∪
        (range fun K : CompactOpens X ↦ (((↑) '' (K : Set X) : Set (OnePoint X))ᶜ)) := rfl

/-- When `X` is Hausdorff, every member of `onePointClopenBasis X` is clopen in `OnePoint X`. -/
theorem isClopen_of_mem_onePointClopenBasis {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set (OnePoint X)} (hs : s ∈ onePointClopenBasis X) : IsClopen s := by
  have himg (K : CompactOpens X) : IsClopen ((↑) '' (K : Set X) : Set (OnePoint X)) :=
    ⟨OnePoint.isClosed_image_coe.mpr ⟨K.isCompact.isClosed, K.isCompact⟩,
      OnePoint.isOpen_image_coe.mpr K.isOpen⟩
  rcases hs with ⟨K, rfl⟩ | ⟨K, rfl⟩
  · exact himg K
  · exact (himg K).compl

/-- For any Boolean space `X`, `onePointClopenBasis X` is a topological basis for `OnePoint X`. -/
theorem isTopologicalBasis_onePointClopenBasis {X : Type*} [TopologicalSpace X]
    [IsBooleanSpace X] : IsTopologicalBasis (onePointClopenBasis X) := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hs ↦ (isClopen_of_mem_onePointClopenBasis hs).isOpen) fun z U hzU hU ↦ ?_
  induction z using OnePoint.rec with
  | coe x =>
    obtain ⟨K, hxK, hKU⟩ := IsBooleanSpace.exists_compactOpens_subset
      (hU.preimage OnePoint.continuous_coe) hzU
    exact ⟨(↑) '' (K : Set X), Or.inl ⟨K, rfl⟩, ⟨x, hxK, rfl⟩,
      image_subset_iff.mpr hKU⟩
  | infty =>
    obtain ⟨_, hcomp⟩ := (OnePoint.isOpen_iff_of_mem hzU).mp hU
    have hcov : ((↑) ⁻¹' U : Set X)ᶜ ⊆ ⋃ K : CompactOpens X, (K : Set X) := fun x _ ↦ by
      obtain ⟨K, hxK, _⟩ := IsBooleanSpace.exists_compactOpens_subset isOpen_univ (mem_univ x)
      exact mem_iUnion.mpr ⟨K, hxK⟩
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun K : CompactOpens X ↦ (K : Set X))
      (fun K ↦ K.isOpen) hcov
    let K₀ : CompactOpens X := t.sup id
    have hsub : ((↑) ⁻¹' U : Set X)ᶜ ⊆ (K₀ : Set X) := by
      simpa [K₀, CompactOpens.coe_finsetSup] using ht
    refine ⟨(((↑) '' (K₀ : Set X) : Set (OnePoint X))ᶜ), Or.inr ⟨K₀, rfl⟩,
      OnePoint.infty_notMem_image_coe, fun w hw ↦ ?_⟩
    induction w using OnePoint.rec with
    | infty => exact hzU
    | coe y =>
      by_contra hyU
      exact hw ⟨y, hsub hyU, rfl⟩

/-- The one-point compactification of any Boolean space is zero-dimensional. -/
theorem zeroDimensionalSpace_onePoint_of_isBooleanSpace
    (X : Type*) [TopologicalSpace X] [IsBooleanSpace X] :
    ZeroDimensionalSpace (OnePoint X) :=
  ZeroDimensionalSpace.of_isTopologicalBasis
    (fun _ hs ↦ isClopen_of_mem_onePointClopenBasis hs)
    isTopologicalBasis_onePointClopenBasis

/-- The one-point compactification of any Boolean space is a compact Boolean space. -/
theorem isBooleanSpace_onePoint
    (X : Type*) [TopologicalSpace X] [IsBooleanSpace X] : IsBooleanSpace (OnePoint X) :=
  have _ : ZeroDimensionalSpace (OnePoint X) := zeroDimensionalSpace_onePoint_of_isBooleanSpace X
  isBooleanSpace_of_totallyDisconnected (OnePoint X)

/-- The one-point compactification of any second-countable Boolean space is second-countable,
because `onePointClopenBasis X` is a union of two ranges indexed by the countable type
`CompactOpens X`. -/
theorem secondCountableTopology_onePoint_of_isBooleanSpace
    (X : Type*) [TopologicalSpace X] [IsBooleanSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (OnePoint X) := by
  have _ : Countable (CompactOpens X) := countable_compactOpens_of_secondCountable X
  exact isTopologicalBasis_onePointClopenBasis.secondCountableTopology
    ((countable_range _).union (countable_range _))

/-- A finite point `(x : OnePoint X)` is isolated in `OnePoint X` if and only if `x` is isolated
in `X`. -/
theorem isOpen_singleton_coe_onePoint_iff {X : Type*} [TopologicalSpace X] (x : X) :
    IsOpen ({(x : OnePoint X)} : Set (OnePoint X)) ↔ IsOpen ({x} : Set X) := by
  rw [← image_singleton, OnePoint.isOpen_image_coe]

/-- The point at infinity `∞` is isolated in `OnePoint X` if and only if `X` is compact. -/
theorem isOpen_singleton_infty_onePoint_iff {X : Type*} [TopologicalSpace X] :
    IsOpen ({(∞ : OnePoint X)} : Set (OnePoint X)) ↔ CompactSpace X := by
  have hEq : ({(∞ : OnePoint X)} : Set (OnePoint X)) = ((↑) '' (univ : Set X))ᶜ := by
    rw [image_univ, OnePoint.compl_range_coe]
  rw [hEq, OnePoint.isOpen_compl_image_coe, and_iff_right isClosed_univ, isCompact_univ_iff]

/-- The one-point compactification `OnePoint X` has no isolated points if and only if `X` is
non-compact and has no isolated points. -/
theorem forall_not_isOpen_singleton_onePoint_iff {X : Type*} [TopologicalSpace X] :
    (∀ z : OnePoint X, ¬ IsOpen ({z} : Set (OnePoint X))) ↔
      ¬ CompactSpace X ∧ ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [OnePoint.forall, isOpen_singleton_infty_onePoint_iff]
  exact and_congr_right' (forall_congr' fun x ↦ not_congr (isOpen_singleton_coe_onePoint_iff x))

/-- Canonical homeomorphism from any topological space `X` onto the complement
`{z : OnePoint X // z ≠ ∞}` of the point at infinity in `OnePoint X`. -/
def onePointComplInftyHomeomorph (X : Type*) [TopologicalSpace X] :
    X ≃ₜ {z : OnePoint X // z ≠ ∞} where
  toFun x := ⟨x, OnePoint.coe_ne_infty x⟩
  invFun z := OnePoint.rec (fun h : (∞ : OnePoint X) ≠ ∞ ↦ (h rfl).elim) (fun x _ ↦ x) z.1 z.2
  left_inv _ := rfl
  right_inv := fun ⟨z, hz⟩ ↦ by
    induction z using OnePoint.rec with
    | infty => exact (hz rfl).elim
    | coe x => rfl
  continuous_toFun := OnePoint.continuous_coe.subtype_mk _
  continuous_invFun := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_
    refine continuous_subtype_val.congr fun ⟨z, hz⟩ ↦ ?_
    induction z using OnePoint.rec with
    | infty => exact (hz rfl).elim
    | coe x => rfl

/-- Definitional unfolding of `onePointComplInftyHomeomorph` on underlying points of `OnePoint X`.
-/
theorem onePointComplInftyHomeomorph_def (X : Type*) [TopologicalSpace X] (x : X) :
    (onePointComplInftyHomeomorph X x : OnePoint X) = x := rfl

@[simp, grind =]
lemma coe_onePointComplInftyHomeomorph_apply (X : Type*) [TopologicalSpace X] (x : X) :
    (onePointComplInftyHomeomorph X x : OnePoint X) = x := rfl

@[simp, grind =]
lemma onePointComplInftyHomeomorph_symm_coe (X : Type*) [TopologicalSpace X] (x : X)
    (hx : (x : OnePoint X) ≠ ∞) :
    (onePointComplInftyHomeomorph X).symm ⟨x, hx⟩ = x := rfl

end OnePointBooleanSpace

/-! ### Topological characterization of the punctured Cantor space -/

section PuncturedCantorCharacterization

/-- The punctured sequence space `{x : ℕ → Bool // x ≠ fun _ ↦ false}` is locally compact as an
open subspace of the compact Hausdorff space `ℕ → Bool`. -/
theorem locallyCompactSpace_punctured_nat_bool :
    LocallyCompactSpace {x : ℕ → Bool // x ≠ fun _ ↦ false} :=
  (isClosed_singleton (x := (fun _ : ℕ ↦ false))).isOpen_compl.locallyCompactSpace

/-- The punctured ternary Cantor set `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` is locally
compact as an open subspace of `cantorSet`. -/
theorem locallyCompactSpace_punctured_cantorSet :
    LocallyCompactSpace {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩} :=
  have _ : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  (isClosed_singleton (x := (⟨0, zero_mem_cantorSet⟩ : cantorSet))).isOpen_compl.locallyCompactSpace

/-- The punctured sequence space `{x : ℕ → Bool // x ≠ fun _ ↦ false}` is not compact, because
compactness would close its range `{fun _ ↦ false}ᶜ` and render `fun _ ↦ false` isolated in
`ℕ → Bool`. -/
theorem not_compactSpace_punctured_nat_bool :
    ¬ CompactSpace {x : ℕ → Bool // x ≠ fun _ ↦ false} := by
  intro hcomp
  have hcl : IsClosed (range (Subtype.val : {x : ℕ → Bool // x ≠ fun _ ↦ false} → (ℕ → Bool))) :=
    (isCompact_range continuous_subtype_val).isClosed
  have heq : (range (Subtype.val : {x : ℕ → Bool // x ≠ fun _ ↦ false} → (ℕ → Bool)))ᶜ =
      {fun _ ↦ false} := by
    ext y
    simp
  exact not_isOpen_singleton_nat_bool (fun _ ↦ false) (heq ▸ hcl.isOpen_compl)

/-- The punctured ternary Cantor set `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` is not
compact. -/
theorem not_compactSpace_punctured_cantorSet :
    ¬ CompactSpace {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩} :=
  fun _ ↦ not_compactSpace_punctured_nat_bool
    puncturedCantorHomeomorphPuncturedNatBool.compactSpace

/-- The punctured sequence space `{x : ℕ → Bool // x ≠ fun _ ↦ false}` has no isolated points. -/
theorem not_isOpen_singleton_punctured_nat_bool
    (x : {x : ℕ → Bool // x ≠ fun _ ↦ false}) :
    ¬ IsOpen ({x} : Set {x : ℕ → Bool // x ≠ fun _ ↦ false}) := by
  intro hx
  have ho : IsOpen {y : ℕ → Bool | y ≠ fun _ ↦ false} := isClosed_singleton.isOpen_compl
  have himg : IsOpen ((Subtype.val : {y : ℕ → Bool // y ≠ fun _ ↦ false} → (ℕ → Bool)) '' {x}) :=
    ho.isOpenEmbedding_subtypeVal.isOpenMap _ hx
  rw [image_singleton] at himg
  exact not_isOpen_singleton_nat_bool x.1 himg

/-- The punctured ternary Cantor set `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` has no
isolated points. -/
theorem not_isOpen_singleton_punctured_cantorSet
    (x : {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) :
    ¬ IsOpen ({x} : Set {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) := by
  intro hx
  have himg := puncturedCantorHomeomorphPuncturedNatBool.isOpenMap _ hx
  rw [image_singleton] at himg
  exact not_isOpen_singleton_punctured_nat_bool _ himg

/-- Every Hausdorff, locally compact, second-countable, totally disconnected,
non-compact topological space without isolated points is homeomorphic to the punctured ternary
Cantor set `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}`. -/
theorem nonempty_homeomorph_punctured_cantorSet_of_no_isolated
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    (hnc : ¬ CompactSpace X) (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (X ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) := by
  have _ : IsBooleanSpace X := isBooleanSpace_of_totallyDisconnected X
  have _ : ZeroDimensionalSpace (OnePoint X) := zeroDimensionalSpace_onePoint_of_isBooleanSpace X
  have _ : SecondCountableTopology (OnePoint X) :=
    secondCountableTopology_onePoint_of_isBooleanSpace X
  have hno_op : ∀ z : OnePoint X, ¬ IsOpen ({z} : Set (OnePoint X)) :=
    forall_not_isOpen_singleton_onePoint_iff.mpr ⟨hnc, hno⟩
  obtain ⟨e₀⟩ := nonempty_homeomorph_cantorSet_of_no_isolated (OnePoint X) hno_op
  obtain ⟨h, hh⟩ := exists_homeomorph_cantorSet_apply_eq (e₀ ∞) ⟨0, zero_mem_cantorSet⟩
  let e : OnePoint X ≃ₜ cantorSet := e₀.trans h
  have he : e ∞ = ⟨0, zero_mem_cantorSet⟩ := hh
  exact ⟨(onePointComplInftyHomeomorph X).trans (puncturedHomeomorph e he)⟩

/-- Sequence-space form of the punctured Cantor theorem: every Hausdorff, locally
compact, second-countable, totally disconnected, non-compact topological space without isolated
points is homeomorphic to `{x : ℕ → Bool // x ≠ fun _ ↦ false}`. -/
theorem nonempty_homeomorph_punctured_nat_bool_of_no_isolated
    (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    (hnc : ¬ CompactSpace X) (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    Nonempty (X ≃ₜ {x : ℕ → Bool // x ≠ fun _ ↦ false}) :=
  let ⟨e⟩ := nonempty_homeomorph_punctured_cantorSet_of_no_isolated X hnc hno
  ⟨e.trans puncturedCantorHomeomorphPuncturedNatBool⟩

private lemma totallyDisconnectedSpace_of_homeomorph' {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace Y] (e : X ≃ₜ Y) :
    TotallyDisconnectedSpace X where
  isTotallyDisconnected_univ := by
    intro s _ hs x hx y hy
    have himg : IsPreconnected (e '' s) := hs.image e e.continuous.continuousOn
    have hsub : (e '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) himg
    exact e.injective (hsub (mem_image_of_mem e hx) (mem_image_of_mem e hy))

/-- Complete topological characterization of the punctured binary sequence space
`{x : ℕ → Bool // x ≠ fun _ ↦ false}`: a topological space `X` is homeomorphic to
`{x : ℕ → Bool // x ≠ fun _ ↦ false}` if and only if `X` is Hausdorff, locally compact,
second-countable, totally disconnected, nonempty, non-compact, and has no isolated points. -/
theorem nonempty_homeomorph_punctured_nat_bool_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ {x : ℕ → Bool // x ≠ fun _ ↦ false}) ↔
      T2Space X ∧ LocallyCompactSpace X ∧ SecondCountableTopology X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ¬ CompactSpace X ∧
          ∀ x : X, ¬ IsOpen ({x} : Set X) where
  mp := fun ⟨e⟩ ↦ by
    have _ : LocallyCompactSpace {x : ℕ → Bool // x ≠ fun _ ↦ false} :=
      locallyCompactSpace_punctured_nat_bool
    have _ : SecondCountableTopology {x : ℕ → Bool // x ≠ fun _ ↦ false} :=
      IsEmbedding.subtypeVal.secondCountableTopology
    exact ⟨e.isEmbedding.t2Space,
      e.isClosedEmbedding.locallyCompactSpace,
      e.isEmbedding.secondCountableTopology,
      totallyDisconnectedSpace_of_homeomorph' e,
      ⟨e.symm ⟨fun _ ↦ true, fun h ↦ Bool.noConfusion (congrFun h 0)⟩⟩,
      fun _ ↦ not_compactSpace_punctured_nat_bool e.compactSpace,
      fun x hx ↦ by
        have himg := e.isOpenMap _ hx
        rw [image_singleton] at himg
        exact not_isOpen_singleton_punctured_nat_bool (e x) himg⟩
  mpr := fun ⟨_, _, _, _, _, hnc, hno⟩ ↦
    nonempty_homeomorph_punctured_nat_bool_of_no_isolated X hnc hno

/-- Complete topological characterization of the punctured ternary Cantor set
`{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}`: a topological space `X` is homeomorphic to
`{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` if and only if `X` is Hausdorff, locally compact,
second-countable, totally disconnected, nonempty, non-compact, and has no isolated points. -/
theorem nonempty_homeomorph_punctured_cantorSet_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) ↔
      T2Space X ∧ LocallyCompactSpace X ∧ SecondCountableTopology X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ¬ CompactSpace X ∧
          ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  ⟨fun ⟨e⟩ ↦ (nonempty_homeomorph_punctured_nat_bool_iff X).mp
      ⟨e.trans puncturedCantorHomeomorphPuncturedNatBool⟩,
    fun h ↦ let ⟨e⟩ := (nonempty_homeomorph_punctured_nat_bool_iff X).mpr h
      ⟨e.trans puncturedCantorHomeomorphPuncturedNatBool.symm⟩⟩

/-- Real-subset form of the punctured Cantor characterization for `↥(cantorSet \ {0})`. -/
theorem nonempty_homeomorph_cantorSet_diff_zero_iff (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ ↥(cantorSet \ {0})) ↔
      T2Space X ∧ LocallyCompactSpace X ∧ SecondCountableTopology X ∧
        TotallyDisconnectedSpace X ∧ Nonempty X ∧ ¬ CompactSpace X ∧
          ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  ⟨fun ⟨e⟩ ↦ (nonempty_homeomorph_punctured_cantorSet_iff X).mp
      ⟨e.trans puncturedCantorHomeomorphComplZero.symm⟩,
    fun h ↦ let ⟨e⟩ := (nonempty_homeomorph_punctured_cantorSet_iff X).mpr h
      ⟨e.trans puncturedCantorHomeomorphComplZero⟩⟩

/-- Boolean-space form of the punctured Cantor characterization: `X` is homeomorphic to
`{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` if and only if `X` is a nonempty,
second-countable, non-compact Boolean space without isolated points. -/
theorem nonempty_homeomorph_punctured_cantorSet_iff_isBooleanSpace
    (X : Type*) [TopologicalSpace X] :
    Nonempty (X ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) ↔
      IsBooleanSpace X ∧ SecondCountableTopology X ∧ Nonempty X ∧ ¬ CompactSpace X ∧
        ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  rw [nonempty_homeomorph_punctured_cantorSet_iff,
    isBooleanSpace_iff_t2_locallyCompact_totallyDisconnected]
  tauto

/-- Stone–Doctor algebraic characterization of the punctured Cantor space among Boolean spaces:
a Boolean space `X` is homeomorphic to `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}` if and
only if its generalized Boolean algebra `CompactOpens X` is countable, nontrivial, has no greatest
element, and is atomless. -/
theorem nonempty_homeomorph_punctured_cantorSet_iff_compactOpens
    (X : Type*) [TopologicalSpace X] [IsBooleanSpace X] :
    Nonempty (X ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) ↔
      Countable (CompactOpens X) ∧ Nontrivial (CompactOpens X) ∧
        (¬ ∃ T : CompactOpens X, ∀ K : CompactOpens X, K ≤ T) ∧
          ∀ K : CompactOpens X, ¬ IsAtom K := by
  rw [nonempty_homeomorph_punctured_cantorSet_iff_isBooleanSpace,
    and_iff_right ‹IsBooleanSpace X›, secondCountableTopology_iff_countable_compactOpens,
    nonempty_iff_nontrivial_compactOpens, compactSpace_iff_exists_top_compactOpens,
    forall_not_isAtom_compactOpens_iff]

end PuncturedCantorCharacterization

/-! ### Positive and negative `[Nontrivial]` witnesses -/

section Witnesses

/-- `ℕ × (ℕ → Bool)` (with discrete `ℕ`) is not compact, since projecting onto the first factor
surjects continuously onto non-compact discrete `ℕ`. -/
theorem not_compactSpace_nat_prod_nat_bool : ¬ CompactSpace (ℕ × (ℕ → Bool)) := by
  intro hcomp
  have huniv : IsCompact (range (Prod.fst : ℕ × (ℕ → Bool) → ℕ)) :=
    isCompact_range continuous_fst
  have hsurj : range (Prod.fst : ℕ × (ℕ → Bool) → ℕ) = univ :=
    eq_univ_iff_forall.mpr fun n ↦ ⟨(n, fun _ ↦ false), rfl⟩
  rw [hsurj] at huniv
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℕ)
    (isCompact_univ_iff.mp huniv)

/-- `ℕ × (ℕ → Bool)` has no isolated points, since for each `(n, x)` the slice map `y ↦ (n, y)` is
continuous and `{x}` is not open in `ℕ → Bool`. -/
theorem not_isOpen_singleton_nat_prod_nat_bool (p : ℕ × (ℕ → Bool)) :
    ¬ IsOpen ({p} : Set (ℕ × (ℕ → Bool))) := by
  intro hp
  have hpre : IsOpen ((fun y : ℕ → Bool ↦ (p.1, y)) ⁻¹' ({p} : Set (ℕ × (ℕ → Bool)))) :=
    hp.preimage (continuous_const.prodMk continuous_id)
  have hEq : (fun y : ℕ → Bool ↦ (p.1, y)) ⁻¹' ({p} : Set (ℕ × (ℕ → Bool))) = {p.2} := by
    ext y
    rcases p with ⟨n, x⟩
    simp
  rw [hEq] at hpre
  exact not_isOpen_singleton_nat_bool p.2 hpre

/-- Positive witness: `ℕ × (ℕ → Bool)` (a countable disjoint union of Cantor spaces) satisfies all
hypotheses of the punctured Cantor characterization and is homeomorphic to
`{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}`. -/
theorem nonempty_homeomorph_nat_prod_nat_bool_punctured_cantorSet :
    Nonempty ((ℕ × (ℕ → Bool)) ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) :=
  nonempty_homeomorph_punctured_cantorSet_of_no_isolated (ℕ × (ℕ → Bool))
    not_compactSpace_nat_prod_nat_bool not_isOpen_singleton_nat_prod_nat_bool

/-- Positive witness: `ℕ × (ℕ → Bool)` is homeomorphic to `{x : ℕ → Bool // x ≠ fun _ ↦ false}`.
-/
theorem nonempty_homeomorph_nat_prod_nat_bool_punctured_nat_bool :
    Nonempty ((ℕ × (ℕ → Bool)) ≃ₜ {x : ℕ → Bool // x ≠ fun _ ↦ false}) :=
  nonempty_homeomorph_punctured_nat_bool_of_no_isolated (ℕ × (ℕ → Bool))
    not_compactSpace_nat_prod_nat_bool not_isOpen_singleton_nat_prod_nat_bool

/-- Negative witness: `cantorSet` is nonempty, Hausdorff, locally compact, second-countable,
totally disconnected, and has no isolated points, yet is compact and is therefore not homeomorphic
to `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}`. -/
theorem not_nonempty_homeomorph_cantorSet_punctured_cantorSet :
    ¬ Nonempty (cantorSet ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) := fun h ↦
  ((nonempty_homeomorph_punctured_cantorSet_iff cantorSet).mp h).2.2.2.2.2.1
    (isCompact_iff_compactSpace.mp isCompact_cantorSet)

/-- Negative witness: discrete `ℕ` is nonempty, Hausdorff, locally compact, second-countable,
totally disconnected, and non-compact, yet has isolated points and is therefore not homeomorphic
to `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}`. -/
theorem not_nonempty_homeomorph_nat_punctured_cantorSet :
    ¬ Nonempty (ℕ ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) := fun h ↦
  ((nonempty_homeomorph_punctured_cantorSet_iff ℕ).mp h).2.2.2.2.2.2 0 (isOpen_discrete {0})

/-- Negative witness: `ℝ` is nonempty, Hausdorff, locally compact, second-countable, non-compact,
and has no isolated points, yet is connected and nontrivial (hence not totally disconnected) and
is therefore not homeomorphic to `{x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}`. -/
theorem not_nonempty_homeomorph_real_punctured_cantorSet :
    ¬ Nonempty (ℝ ≃ₜ {x : cantorSet // x ≠ ⟨0, zero_mem_cantorSet⟩}) := by
  intro h
  have htd := ((nonempty_homeomorph_punctured_cantorSet_iff ℝ).mp h).2.2.2.1
  have hsub : (univ : Set ℝ).Subsingleton :=
    htd.isTotallyDisconnected_univ _ subset_rfl isPreconnected_univ
  exact zero_ne_one (hsub (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)))

end Witnesses

end TopologicalSpace
