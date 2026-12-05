module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Basic

import TauCeti.Algebra.Group.Submonoid.Telescoping

/-!
# Indivisible and Unmultipliable Roots and the Non-Reduced Root System `BC_n`
We classify collinear root multiples in finite crystallographic root pairings in characteristic
zero, extract the ambient reduced pairings `P.indivisiblePairing` and `P.unmultipliablePairing`
with canonical Weyl group isomorphisms, and construct `bcRootPairing n` (`BC_n`) over `ℚ`.

## Main declarations (`RootPairing`)
- `IsDivisibleRoot`, `IsIndivisibleRoot`, `indivisibleRoots`, `IsMultipliableRoot`,
  `IsUnmultipliableRoot`, `unmultipliableRoots`: divisibility/multipliability predicates and sets.
- `not_linearIndependent_root_iff`, `four_smul_root_notMem_range`,
  `not_isDivisibleRoot_and_isMultipliableRoot`, `isMultipliableRoot_iff_flip_isDivisibleRoot`,
  `isReduced_iff_indivisibleRoots_eq_univ`, `isReduced_iff_unmultipliableRoots_eq_univ`.
- `indivisiblePairing`, `unmultipliablePairing`, `indivisibleWeylGroupEquiv`,
  `unmultipliableWeylGroupEquiv`: ambient reduced pairings and Weyl group isomorphisms.
- `IsBCRoot`, `bcRootSet`, `bcRootFinset`, `bcRootPairing`, `bcDualIndexEquiv`, `bcSelfDualEquiv`,
  `bcIndSimpleVec`, `bcIndSimpleIdx`, `bcIndivisibleBase`, `bcIndivisibleBase_support`,
  `hasCartanType_bcIndivisibleBase`, `instIsEmptyBaseBcRootPairing`: `BC_n` (`2 * n ^ 2 + 2 * n`).
- `instNontrivialBcRootSubtype`, `exists_isBCRoot_and_not_isBCRoot`,
  `exists_divisible_indivisible_multipliable_unmultipliable_bcRootPairing`: nontrivial witnesses.
-/
public section
open Function Set Submodule Matrix
namespace RootPairing
/-! ### 1. Divisible, Indivisible, Multipliable, and Unmultipliable Roots -/
section Definitions
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)
/-- A root index `i` of `P` is divisible if `P.root i = (2 : R) • P.root j` for some `j : ι`. -/
def IsDivisibleRoot (i : ι) : Prop := ∃ j : ι, P.root i = (2 : R) • P.root j

/-- Characterization of `P.IsDivisibleRoot i` as `∃ j, P.root i = (2 : R) • P.root j`. -/
@[simp, grind =] lemma isDivisibleRoot_iff {i} :
    P.IsDivisibleRoot i ↔ ∃ j, P.root i = (2 : R) • P.root j := (Iff.rfl)

/-- A root index `i` of `P` is indivisible if it is not twice any root of `P`. -/
def IsIndivisibleRoot (i : ι) : Prop := ¬ P.IsDivisibleRoot i

/-- Definitional characterization of `P.IsIndivisibleRoot i` as `¬ P.IsDivisibleRoot i`. -/
lemma isIndivisibleRoot_def (i) : P.IsIndivisibleRoot i ↔ ¬ P.IsDivisibleRoot i := (Iff.rfl)

/-- Characterization of `P.IsIndivisibleRoot i` as `∀ j, P.root i ≠ (2 : R) • P.root j`. -/
@[simp, grind =] lemma isIndivisibleRoot_iff {i} :
    P.IsIndivisibleRoot i ↔ ∀ j, P.root i ≠ (2 : R) • P.root j := by
  simp [IsIndivisibleRoot, IsDivisibleRoot]

/-- The set of indivisible root indices of `P`. -/
def indivisibleRoots : Set ι := {i | P.IsIndivisibleRoot i}

/-- Definitional characterization of `P.indivisibleRoots`. -/
lemma indivisibleRoots_def : P.indivisibleRoots = {i | P.IsIndivisibleRoot i} := (rfl)

/-- Membership characterization for `P.indivisibleRoots`. -/
@[simp, grind =] lemma mem_indivisibleRoots {i} :
    i ∈ P.indivisibleRoots ↔ P.IsIndivisibleRoot i := (Iff.rfl)

/-- A root index `i` of `P` is multipliable if `(2 : R) • P.root i ∈ Set.range P.root`. -/
def IsMultipliableRoot (i : ι) : Prop := (2 : R) • P.root i ∈ range P.root

/-- Characterization of `P.IsMultipliableRoot i` as `∃ j, P.root j = (2 : R) • P.root i`. -/
@[simp, grind =] lemma isMultipliableRoot_iff {i} :
    P.IsMultipliableRoot i ↔ ∃ j, P.root j = (2 : R) • P.root i := (Iff.rfl)

/-- A root index `i` of `P` is unmultipliable if `(2 : R) • P.root i` is not a root of `P`. -/
def IsUnmultipliableRoot (i : ι) : Prop := ¬ P.IsMultipliableRoot i

/-- Definitional characterization of `P.IsUnmultipliableRoot i` as `¬ P.IsMultipliableRoot i`. -/
lemma isUnmultipliableRoot_def (i) : P.IsUnmultipliableRoot i ↔ ¬ P.IsMultipliableRoot i :=
  (Iff.rfl)

/-- Characterization of `P.IsUnmultipliableRoot i` as `∀ j, P.root j ≠ (2 : R) • P.root i`. -/
@[simp, grind =] lemma isUnmultipliableRoot_iff {i} :
    P.IsUnmultipliableRoot i ↔ ∀ j, P.root j ≠ (2 : R) • P.root i := by simp [IsUnmultipliableRoot]

/-- The set of unmultipliable root indices of `P`. -/
def unmultipliableRoots : Set ι := {i | P.IsUnmultipliableRoot i}

/-- Definitional characterization of `P.unmultipliableRoots`. -/
lemma unmultipliableRoots_def : P.unmultipliableRoots = {i | P.IsUnmultipliableRoot i} := (rfl)

/-- Membership characterization for `P.unmultipliableRoots`. -/
@[simp, grind =] lemma mem_unmultipliableRoots {i} :
    i ∈ P.unmultipliableRoots ↔ P.IsUnmultipliableRoot i := (Iff.rfl)

/-- A root index is not indivisible iff it is divisible. -/
@[grind =] lemma not_isIndivisibleRoot_iff {i} :
    ¬ P.IsIndivisibleRoot i ↔ P.IsDivisibleRoot i := not_not

/-- A root index is not unmultipliable iff it is multipliable. -/
@[grind =] lemma not_isUnmultipliableRoot_iff {i} :
    ¬ P.IsUnmultipliableRoot i ↔ P.IsMultipliableRoot i := not_not

/-- Reflection permutations preserve divisibility globally across all `k : ι`. -/
@[grind =] theorem isDivisibleRoot_reflectionPerm_iff (k i : ι) :
    P.IsDivisibleRoot (P.reflectionPerm k i) ↔ P.IsDivisibleRoot i :=
  have aux (a b) : P.IsDivisibleRoot a → P.IsDivisibleRoot (P.reflectionPerm b a) := fun ⟨j, hj⟩ ↦
    ⟨P.reflectionPerm b j, by rw [root_reflectionPerm, root_reflectionPerm, hj, map_smul]⟩
  ⟨fun h ↦ by simpa using aux _ k h, aux i k⟩

/-- Reflection permutations preserve indivisibility globally across all `k : ι`. -/
@[grind =] theorem isIndivisibleRoot_reflectionPerm_iff (k i : ι) :
    P.IsIndivisibleRoot (P.reflectionPerm k i) ↔ P.IsIndivisibleRoot i :=
  not_congr (P.isDivisibleRoot_reflectionPerm_iff k i)

/-- Reflection permutations preserve multipliability globally across all `k : ι`. -/
@[grind =] theorem isMultipliableRoot_reflectionPerm_iff (k i : ι) :
    P.IsMultipliableRoot (P.reflectionPerm k i) ↔ P.IsMultipliableRoot i :=
  have aux (a b) : P.IsMultipliableRoot a → P.IsMultipliableRoot (P.reflectionPerm b a) :=
    fun ⟨j, hj⟩ ↦ ⟨P.reflectionPerm b j, by
      rw [root_reflectionPerm, hj, map_smul, ← root_reflectionPerm]⟩
  ⟨fun h ↦ by simpa using aux _ k h, aux i k⟩

/-- Reflection permutations preserve unmultipliability globally across all `k : ι`. -/
@[grind =] theorem isUnmultipliableRoot_reflectionPerm_iff (k i : ι) :
    P.IsUnmultipliableRoot (P.reflectionPerm k i) ↔ P.IsUnmultipliableRoot i :=
  not_congr (P.isMultipliableRoot_reflectionPerm_iff k i)

private def subtypePairing (s : Set ι) (hs : ∀ k i, P.reflectionPerm k i ∈ s ↔ i ∈ s) :
    RootPairing s R M N :=
  ⟨P.toLinearMap, (Embedding.subtype _).trans P.root, (Embedding.subtype _).trans P.coroot,
    fun i ↦ P.root_coroot_two i.1, fun i ↦ ⟨fun j ↦ ⟨_, (hs i.1 j.1).mpr j.2⟩,
      fun j ↦ ⟨_, (hs i.1 j.1).mpr j.2⟩, fun j ↦ Subtype.ext (P.reflectionPerm_self i.1 j.1),
      fun j ↦ Subtype.ext (P.reflectionPerm_self i.1 j.1)⟩,
    fun i j ↦ P.reflectionPerm_root i.1 j.1, fun i j ↦ P.reflectionPerm_coroot i.1 j.1⟩

/-- Restricting `P` to its indivisible root indices directly on the ambient modules `(M, N)`. -/
def indivisiblePairing : RootPairing P.indivisibleRoots R M N :=
  P.subtypePairing P.indivisibleRoots P.isIndivisibleRoot_reflectionPerm_iff

/-- The underlying bilinear pairing of `P.indivisiblePairing` equals `P.toLinearMap`. -/
@[simp, grind =] lemma indivisiblePairing_toLinearMap :
    P.indivisiblePairing.toLinearMap = P.toLinearMap := (rfl)

/-- The root of `P.indivisiblePairing` at `i` is `P.root i.1`. -/
@[simp, grind =] lemma indivisiblePairing_root (i) :
    P.indivisiblePairing.root i = P.root i.1 := (rfl)

/-- The coroot of `P.indivisiblePairing` at `i` is `P.coroot i.1`. -/
@[simp, grind =] lemma indivisiblePairing_coroot (i) :
    P.indivisiblePairing.coroot i = P.coroot i.1 := (rfl)

/-- Coercing the reflection permutation of `P.indivisiblePairing` to `ι` yields `P.reflectionPerm`.
-/
@[simp, grind =] lemma coe_indivisiblePairing_reflectionPerm (i j) :
    (P.indivisiblePairing.reflectionPerm i j : ι) = P.reflectionPerm i.1 j.1 := (rfl)

/-- Pairings in `P.indivisiblePairing` agree with pairings in `P`. -/
@[simp, grind =] lemma indivisiblePairing_pairing (i j) :
    P.indivisiblePairing.pairing i j = P.pairing i.1 j.1 := (rfl)

/-- Linear reflections of `P.indivisiblePairing` agree with those of `P`. -/
@[simp, grind =] lemma indivisiblePairing_reflection (i) :
    P.indivisiblePairing.reflection i = P.reflection i.1 := by ext x; rfl

/-- Linear coreflections of `P.indivisiblePairing` agree with those of `P`. -/
@[simp, grind =] lemma indivisiblePairing_coreflection (i) :
    P.indivisiblePairing.coreflection i = P.coreflection i.1 := by ext x; rfl

/-- Restricting `P` to its unmultipliable root indices directly on the ambient modules `(M, N)`. -/
def unmultipliablePairing : RootPairing P.unmultipliableRoots R M N :=
  P.subtypePairing P.unmultipliableRoots P.isUnmultipliableRoot_reflectionPerm_iff

/-- The underlying bilinear pairing of `P.unmultipliablePairing` equals `P.toLinearMap`. -/
@[simp, grind =] lemma unmultipliablePairing_toLinearMap :
    P.unmultipliablePairing.toLinearMap = P.toLinearMap := (rfl)

/-- The root of `P.unmultipliablePairing` at `i` is `P.root i.1`. -/
@[simp, grind =] lemma unmultipliablePairing_root (i) :
    P.unmultipliablePairing.root i = P.root i.1 := (rfl)

/-- The coroot of `P.unmultipliablePairing` at `i` is `P.coroot i.1`. -/
@[simp, grind =] lemma unmultipliablePairing_coroot (i) :
    P.unmultipliablePairing.coroot i = P.coroot i.1 := (rfl)

/-- Coercing the reflection permutation of `P.unmultipliablePairing` to `ι` yields
`P.reflectionPerm`. -/
@[simp, grind =] lemma coe_unmultipliablePairing_reflectionPerm (i j) :
    (P.unmultipliablePairing.reflectionPerm i j : ι) = P.reflectionPerm i.1 j.1 := (rfl)

/-- Pairings in `P.unmultipliablePairing` agree with pairings in `P`. -/
@[simp, grind =] lemma unmultipliablePairing_pairing (i j) :
    P.unmultipliablePairing.pairing i j = P.pairing i.1 j.1 := (rfl)

/-- Linear reflections of `P.unmultipliablePairing` agree with those of `P`. -/
@[simp, grind =] lemma unmultipliablePairing_reflection (i) :
    P.unmultipliablePairing.reflection i = P.reflection i.1 := by ext x; rfl

/-- Linear coreflections of `P.unmultipliablePairing` agree with those of `P`. -/
@[simp, grind =] lemma unmultipliablePairing_coreflection (i) :
    P.unmultipliablePairing.coreflection i = P.coreflection i.1 := by ext x; rfl

/-- The indivisible subsystem inherits `IsValuedIn S` (in particular `IsCrystallographic`). -/
instance instIsValuedInIndivisiblePairing (S : Type*) [CommRing S] [Algebra S R] [P.IsValuedIn S] :
    P.indivisiblePairing.IsValuedIn S := ⟨fun i j ↦ P.exists_value i.1 j.1⟩

/-- The unmultipliable subsystem inherits `IsValuedIn S` (in particular `IsCrystallographic`). -/
instance instIsValuedInUnmultipliablePairing (S : Type*) [CommRing S] [Algebra S R]
    [P.IsValuedIn S] : P.unmultipliablePairing.IsValuedIn S := ⟨fun i j ↦ P.exists_value i.1 j.1⟩

/-- `S`-valued pairings in `P.indivisiblePairing` agree with those in `P`. -/
@[simp, grind =] lemma indivisiblePairing_pairingIn (S : Type*) [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [P.IsValuedIn S] (i j) :
    P.indivisiblePairing.pairingIn S i j = P.pairingIn S i.1 j.1 :=
  FaithfulSMul.algebraMap_injective S R <| by simp

/-- `S`-valued pairings in `P.unmultipliablePairing` agree with those in `P`. -/
@[simp, grind =] lemma unmultipliablePairing_pairingIn (S : Type*) [CommRing S] [Algebra S R]
    [FaithfulSMul S R] [P.IsValuedIn S] (i j) :
    P.unmultipliablePairing.pairingIn S i j = P.pairingIn S i.1 j.1 :=
  FaithfulSMul.algebraMap_injective S R <| by simp

private noncomputable def weylGroupEquivOfRangeReflectionEq {κ : Type*} (Q : RootPairing κ R M N)
    (hr : range Q.reflection = range P.reflection) : Q.weylGroup ≃* P.weylGroup :=
  (Subgroup.equivMapOfInjective _ _ (Equiv.weightHom_injective Q)).trans <|
    (MulEquiv.subgroupCongr (by rw [← MonoidHom.domRestrict_range, range_weylGroup_weightHom, hr,
        ← range_weylGroup_weightHom, MonoidHom.domRestrict_range])).trans
    (Subgroup.equivMapOfInjective _ _ (Equiv.weightHom_injective P)).symm

private lemma weylGroupEquiv_weightEquiv {κ : Type*} (Q : RootPairing κ R M N)
    (hr : range Q.reflection = range P.reflection) (w : Q.weylGroup) :
    ((weylGroupEquivOfRangeReflectionEq P Q hr w : P.Aut).weightEquiv : M ≃ₗ[R] M) =
      (w : Q.Aut).weightEquiv := by
  let e := Subgroup.equivMapOfInjective P.weylGroup _ (Equiv.weightHom_injective P)
  exact show (e (e.symm _) : M ≃ₗ[R] M) = _ by rw [e.apply_symm_apply]; rfl

private lemma weylGroupEquiv_coweightEquiv {κ : Type*} (Q : RootPairing κ R M N)
    (ht : Q.toLinearMap = P.toLinearMap) (hr : range Q.reflection = range P.reflection) (w) :
    ((weylGroupEquivOfRangeReflectionEq P Q hr w : P.Aut).coweightEquiv : N ≃ₗ[R] N) =
      (w : Q.Aut).coweightEquiv := by
  let wP : P.Aut := weylGroupEquivOfRangeReflectionEq P Q hr w
  have hw : wP.weightMap = (w : Q.Aut).weightMap :=
    congrArg LinearEquiv.toLinearMap (weylGroupEquiv_weightEquiv P Q hr w)
  have hfp : Q.flip.toPerfPair.toLinearMap = P.flip.toPerfPair.toLinearMap := by ext y x; simp [ht]
  refine LinearEquiv.toLinearMap_injective ((LinearMap.cancel_left P.flip.toPerfPair.injective).mp
    (show P.flip.toPerfPair.toLinearMap ∘ₗ wP.toHom.coweightMap =
      P.flip.toPerfPair.toLinearMap ∘ₗ (w : Q.Aut).toHom.coweightMap by
      rw [← wP.toHom.weight_coweight_transpose, hw, ← hfp,
        (w : Q.Aut).toHom.weight_coweight_transpose]))
end Definitions
/-! ### 2. Collinearity Classification and Reduced Subsystem Extractions -/
section Domain
variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N)
private lemma coroot_eq_two_smul_iff {i j : ι} :
    P.root j = (2 : R) • P.root i ↔ P.coroot i = (2 : R) • P.coroot j := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M; have : HasUniqueDiv N := .of_isTorsionFree R N
  exact P.coroot_eq_smul_coroot_iff.symm

/-- Over a char-`0` domain, `i` is multipliable in `P` iff divisible in `P.flip`. -/
theorem isMultipliableRoot_iff_flip_isDivisibleRoot {i} :
    P.IsMultipliableRoot i ↔ P.flip.IsDivisibleRoot i := by
  simpa only [isMultipliableRoot_iff, isDivisibleRoot_iff, flip_root] using
    exists_congr fun _ ↦ P.coroot_eq_two_smul_iff

/-- Over a char-`0` domain, `i` is unmultipliable in `P` iff indivisible in `P.flip`. -/
theorem isUnmultipliableRoot_iff_flip_isIndivisibleRoot {i} :
    P.IsUnmultipliableRoot i ↔ P.flip.IsIndivisibleRoot i :=
  not_congr P.isMultipliableRoot_iff_flip_isDivisibleRoot

/-- The unmultipliable root indices of `P` equal the indivisible root indices of `P.flip`. -/
theorem unmultipliableRoots_eq_flip_indivisibleRoots :
    P.unmultipliableRoots = P.flip.indivisibleRoots :=
  Set.ext fun _ ↦ P.isUnmultipliableRoot_iff_flip_isIndivisibleRoot

/-- Proportional roots `P.root i = (2 : R) • P.root j` induce equal linear reflections on `M`. -/
theorem reflection_eq_of_root_eq_two_smul {i j} (h : P.root i = (2 : R) • P.root j) :
    P.reflection i = P.reflection j := by
  have hc := P.coroot_eq_two_smul_iff.mp h; ext x
  simp only [reflection_apply, coroot', LinearMap.flip_apply, h, hc, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_comm]

/-- Proportional roots `P.root i = (2 : R) • P.root j` induce equal linear coreflections on `N`. -/
theorem coreflection_eq_of_root_eq_two_smul {i j} (h : P.root i = (2 : R) • P.root j) :
    P.coreflection i = P.coreflection j :=
  (P.flip.reflection_eq_of_root_eq_two_smul (P.coroot_eq_two_smul_iff.mp h)).symm
end Domain
section Crystallographic
variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) [P.IsCrystallographic]
/-- **Six-case collinearity**: over a char-`0` domain, two roots of a finite crystallographic
root pairing are `R`-linearly dependent iff one is `±1` or `±2` times the other. -/
theorem not_linearIndependent_root_iff {i j : ι} :
    ¬ LinearIndependent R ![P.root i, P.root j] ↔
      P.root j = P.root i ∨ P.root j = -P.root i ∨ P.root j = (2 : R) • P.root i ∨
      P.root j = (-2 : R) • P.root i ∨ P.root i = (2 : R) • P.root j ∨
      P.root i = (-2 : R) • P.root j := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  rw [← P.coxeterWeightIn_eq_four_iff_not_linearIndependent ℤ, coxeterWeightIn,
    ← P.pairingIn_one_four_iff ℤ i j, ← P.pairingIn_neg_one_neg_four_iff ℤ i j,
    ← P.pairingIn_one_four_iff ℤ j i, ← P.pairingIn_neg_one_neg_four_iff ℤ j i,
    show P.root j = -P.root i ↔ P.root i = -P.root j from ⟨neg_eq_iff_eq_neg.mp ∘ Eq.symm,
      neg_eq_iff_eq_neg.mp ∘ Eq.symm⟩,
    ← P.pairingIn_neg_two_neg_two_iff ℤ i j, P.root.injective.eq_iff, eq_comm (a := j),
    ← P.pairingIn_two_two_iff ℤ i j]; refine ⟨fun h4 ↦ ?_, fun h ↦ ?_⟩
  · have hm := P.pairingIn_pairingIn_mem_set_of_isCrystallographic i j
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h.1, h.2] at h4 <;> norm_num at h4 <;> omega
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num

/-- Four times a root is never a root in a finite crystallographic root pairing (char `0`). -/
theorem four_smul_root_notMem_range (i : ι) : (4 : R) • P.root i ∉ range P.root := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap; rintro ⟨k, hk⟩
  have h8 : P.pairingIn ℤ k i = 8 := FaithfulSMul.algebraMap_injective ℤ R <| by
    rw [algebraMap_pairingIn, ← root_coroot_eq_pairing, hk]; simp; norm_num
  have hm := P.pairingIn_pairingIn_mem_set_of_isCrystallographic i k
  simp only [h8, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hm; omega

/-- No root index is simultaneously divisible and multipliable. -/
theorem not_isDivisibleRoot_and_isMultipliableRoot (i : ι) :
    ¬ (P.IsDivisibleRoot i ∧ P.IsMultipliableRoot i) := fun ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ ↦
  P.four_smul_root_notMem_range j ⟨k, by rw [hk, hj, ← mul_smul]; norm_num⟩

/-- If `P.root i = (2 : R) • P.root j`, then `j` is indivisible. -/
lemma isIndivisibleRoot_of_root_eq_two_smul {i j} (h : P.root i = (2 : R) • P.root j) :
    P.IsIndivisibleRoot j := fun hj ↦ P.not_isDivisibleRoot_and_isMultipliableRoot j ⟨hj, ⟨i, h⟩⟩

/-- If `P.root i = (2 : R) • P.root j`, then `i` is unmultipliable. -/
lemma isUnmultipliableRoot_of_root_eq_two_smul {i j} (h : P.root i = (2 : R) • P.root j) :
    P.IsUnmultipliableRoot i := fun hi ↦ P.not_isDivisibleRoot_and_isMultipliableRoot i ⟨⟨j, h⟩, hi⟩

private lemma eq_or_eq_neg_of_not_two_smul {i j : ι}
    (hdep : ¬ LinearIndependent R ![P.root i, P.root j])
    (h1 : P.root j ≠ (2 : R) • P.root i) (h2 : P.root (P.reflectionPerm j j) ≠ (2 : R) • P.root i)
    (h3 : P.root i ≠ (2 : R) • P.root j) (h4 : P.root (P.reflectionPerm i i) ≠ (2 : R) • P.root j) :
    P.root i = P.root j ∨ P.root i = -P.root j := by
  rcases P.not_linearIndependent_root_iff.mp hdep with h | h | h | h | h | h <;>
    [exact .inl h.symm; exact .inr (neg_eq_iff_eq_neg.mp h.symm); exact absurd h h1;
     exact absurd (by rw [root_reflectionPerm, reflection_apply_self, h, neg_smul, neg_neg]) h2;
     exact absurd h h3;
     exact absurd (by rw [root_reflectionPerm, reflection_apply_self, h, neg_smul, neg_neg]) h4]

/-- A finite crystallographic root pairing is reduced iff every root is indivisible. -/
theorem isReduced_iff_indivisibleRoots_eq_univ : P.IsReduced ↔ P.indivisibleRoots = univ := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M; rw [eq_univ_iff_forall]
  refine ⟨fun _ i ↦ (isIndivisibleRoot_iff P).mpr fun j hj ↦
    P.nsmul_notMem_range_root (n := 2) (i := j) ⟨i, by rw [two_smul, ← two_smul R]; exact hj⟩,
    fun hind ↦ ⟨fun i j hdep ↦ P.eq_or_eq_neg_of_not_two_smul hdep
      ((isIndivisibleRoot_iff P).mp (hind j) i) ((isIndivisibleRoot_iff P).mp (hind _) i)
      ((isIndivisibleRoot_iff P).mp (hind i) j) ((isIndivisibleRoot_iff P).mp (hind _) j)⟩⟩

/-- A finite crystallographic root pairing is reduced iff every root is unmultipliable. -/
theorem isReduced_iff_unmultipliableRoots_eq_univ : P.IsReduced ↔ P.unmultipliableRoots = univ := by
  simp only [P.isReduced_iff_indivisibleRoots_eq_univ, eq_univ_iff_forall, mem_indivisibleRoots,
    isIndivisibleRoot_iff, mem_unmultipliableRoots, isUnmultipliableRoot_iff]
  exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- The `ℤ`-span of the indivisible roots equals the full root lattice `P.rootSpan ℤ`. -/
theorem span_int_indivisibleRoots : span ℤ (P.root '' P.indivisibleRoots) = P.rootSpan ℤ := by
  refine le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr ?_)
  rintro - ⟨i, rfl⟩; by_cases hi : P.IsIndivisibleRoot i; · exact subset_span ⟨i, hi, rfl⟩
  obtain ⟨j, hj⟩ := (not_isIndivisibleRoot_iff P).mp hi
  exact (show P.root i = (2 : ℤ) • P.root j by simpa [two_smul] using hj) ▸
    smul_mem _ (2 : ℤ) (subset_span ⟨j, P.isIndivisibleRoot_of_root_eq_two_smul hj, rfl⟩)

/-- The `ℤ`-span of the coroots of unmultipliable roots equals `P.corootSpan ℤ`. -/
theorem span_int_coroot_unmultipliableRoots :
    span ℤ (P.coroot '' P.unmultipliableRoots) = P.corootSpan ℤ :=
  P.unmultipliableRoots_eq_flip_indivisibleRoots ▸ P.flip.span_int_indivisibleRoots

/-- Over `[Invertible (2 : R)]`, the `R`-span of the unmultipliable roots equals `P.rootSpan R`. -/
theorem span_unmultipliableRoots [Invertible (2 : R)] :
    span R (P.root '' P.unmultipliableRoots) = P.rootSpan R := by
  refine le_antisymm (span_mono (image_subset_range _ _)) (span_le.mpr ?_)
  rintro - ⟨i, rfl⟩; by_cases hi : P.IsUnmultipliableRoot i; · exact subset_span ⟨i, hi, rfl⟩
  obtain ⟨j, hj⟩ := (isMultipliableRoot_iff P).mp ((not_isUnmultipliableRoot_iff P).mp hi)
  exact (show P.root i = (⅟(2 : R)) • P.root j by rw [hj, smul_smul, invOf_mul_self, one_smul]) ▸
    smul_mem _ (⅟(2 : R)) (subset_span ⟨j, P.isUnmultipliableRoot_of_root_eq_two_smul hj, rfl⟩)

/-- Over `[Invertible (2 : R)]`, the `R`-span of indivisible coroots equals `P.corootSpan R`. -/
theorem span_coroot_indivisibleRoots [Invertible (2 : R)] :
    span R (P.coroot '' P.indivisibleRoots) = P.corootSpan R := by
  rw [show P.indivisibleRoots = P.flip.unmultipliableRoots by
    rw [P.flip.unmultipliableRoots_eq_flip_indivisibleRoots, flip_flip]]
  exact P.flip.span_unmultipliableRoots

/-- The ambient indivisible root pairing `P.indivisiblePairing` is reduced. -/
instance instIsReducedIndivisiblePairing : P.indivisiblePairing.IsReduced :=
  ⟨fun i j hdep ↦ P.eq_or_eq_neg_of_not_two_smul hdep ((isIndivisibleRoot_iff P).mp j.2 i.1)
    ((isIndivisibleRoot_iff P).mp ((P.isIndivisibleRoot_reflectionPerm_iff _ _).mpr j.2) i.1)
    ((isIndivisibleRoot_iff P).mp i.2 j.1)
    ((isIndivisibleRoot_iff P).mp ((P.isIndivisibleRoot_reflectionPerm_iff _ _).mpr i.2) j.1)⟩

/-- The ambient unmultipliable root pairing `P.unmultipliablePairing` is reduced. -/
instance instIsReducedUnmultipliablePairing : P.unmultipliablePairing.IsReduced :=
  ⟨fun i j hdep ↦ P.eq_or_eq_neg_of_not_two_smul hdep ((isUnmultipliableRoot_iff P).mp i.2 j.1)
    ((isUnmultipliableRoot_iff P).mp i.2 (P.reflectionPerm j.1 j.1))
    ((isUnmultipliableRoot_iff P).mp j.2 i.1)
    ((isUnmultipliableRoot_iff P).mp j.2 (P.reflectionPerm i.1 i.1))⟩

/-- When `2` is invertible in `R` and `P` is a root system, `P.indivisiblePairing` is one. -/
instance instIsRootSystemIndivisiblePairing [Invertible (2 : R)] [P.IsRootSystem] :
    P.indivisiblePairing.IsRootSystem :=
  ⟨by rw [show range P.indivisiblePairing.root = P.root '' P.indivisibleRoots by ext x; simp,
        ← span_span_of_tower (R := ℤ), P.span_int_indivisibleRoots, span_span_of_tower]
      exact IsRootSystem.span_root_eq_top (P := P),
   by rw [show range P.indivisiblePairing.coroot = P.coroot '' P.indivisibleRoots by ext x; simp,
        P.span_coroot_indivisibleRoots]; exact IsRootSystem.span_coroot_eq_top (P := P)⟩

/-- When `2` is invertible in `R` and `P` is a root system, `P.unmultipliablePairing` is one. -/
instance instIsRootSystemUnmultipliablePairing [Invertible (2 : R)] [P.IsRootSystem] :
    P.unmultipliablePairing.IsRootSystem :=
  ⟨by rw [show range P.unmultipliablePairing.root = P.root '' P.unmultipliableRoots by ext x; simp,
        P.span_unmultipliableRoots]; exact IsRootSystem.span_root_eq_top (P := P),
   by rw [show range P.unmultipliablePairing.coroot = P.coroot '' P.unmultipliableRoots by
          ext x; simp,
        ← span_span_of_tower (R := ℤ), P.span_int_coroot_unmultipliableRoots, span_span_of_tower]
      exact IsRootSystem.span_coroot_eq_top (P := P)⟩

/-- The set of linear reflections of `P.indivisiblePairing` equals `Set.range P.reflection`. -/
theorem range_reflection_indivisiblePairing :
    range P.indivisiblePairing.reflection = range P.reflection := by
  ext r; refine ⟨by rintro ⟨i, rfl⟩; exact ⟨i.1, (P.indivisiblePairing_reflection i).symm⟩, ?_⟩
  rintro ⟨i, rfl⟩; by_cases hi : P.IsIndivisibleRoot i
  · exact ⟨⟨i, hi⟩, P.indivisiblePairing_reflection ⟨i, hi⟩⟩
  · obtain ⟨j, hj⟩ := (not_isIndivisibleRoot_iff P).mp hi; exact ⟨⟨j,
      P.isIndivisibleRoot_of_root_eq_two_smul hj⟩, (P.indivisiblePairing_reflection _).trans
      (P.reflection_eq_of_root_eq_two_smul hj).symm⟩

/-- The set of linear reflections of `P.unmultipliablePairing` equals `Set.range P.reflection`. -/
theorem range_reflection_unmultipliablePairing :
    range P.unmultipliablePairing.reflection = range P.reflection := by
  ext r; refine ⟨by rintro ⟨i, rfl⟩; exact ⟨i.1, (P.unmultipliablePairing_reflection i).symm⟩, ?_⟩
  rintro ⟨i, rfl⟩; by_cases hi : P.IsUnmultipliableRoot i
  · exact ⟨⟨i, hi⟩, P.unmultipliablePairing_reflection ⟨i, hi⟩⟩
  · obtain ⟨j, hj⟩ := (isMultipliableRoot_iff P).mp ((not_isUnmultipliableRoot_iff P).mp hi)
    exact ⟨⟨j, P.isUnmultipliableRoot_of_root_eq_two_smul hj⟩,
      (P.unmultipliablePairing_reflection _).trans (P.reflection_eq_of_root_eq_two_smul hj)⟩

/-- Canonical Weyl group isomorphism `W(P_ind) ≃* W(P)` induced by the image in `M ≃ₗ[R] M`. -/
noncomputable def indivisibleWeylGroupEquiv : P.indivisiblePairing.weylGroup ≃* P.weylGroup :=
  weylGroupEquivOfRangeReflectionEq P P.indivisiblePairing P.range_reflection_indivisiblePairing

/-- Canonical Weyl group isomorphism `W(P_unm) ≃* W(P)` induced by the image in `M ≃ₗ[R] M`. -/
noncomputable def unmultipliableWeylGroupEquiv : P.unmultipliablePairing.weylGroup ≃* P.weylGroup :=
  weylGroupEquivOfRangeReflectionEq P P.unmultipliablePairing
    P.range_reflection_unmultipliablePairing

/-- `P.indivisibleWeylGroupEquiv` preserves the linear action on the ambient weight module `M`. -/
@[simp, grind =] theorem indivisibleWeylGroupEquiv_smul (w) (x : M) :
    P.indivisibleWeylGroupEquiv w • x = w • x := congr($(weylGroupEquiv_weightEquiv P
      P.indivisiblePairing P.range_reflection_indivisiblePairing w) x)

/-- `P.unmultipliableWeylGroupEquiv` preserves the linear action on the weight module `M`. -/
@[simp, grind =] theorem unmultipliableWeylGroupEquiv_smul (w) (x : M) :
    P.unmultipliableWeylGroupEquiv w • x = w • x := congr($(weylGroupEquiv_weightEquiv P
      P.unmultipliablePairing P.range_reflection_unmultipliablePairing w) x)

/-- The inverse of `P.indivisibleWeylGroupEquiv` preserves the linear action on `M`. -/
@[simp, grind =] lemma indivisibleWeylGroupEquiv_symm_smul (w) (x : M) :
    P.indivisibleWeylGroupEquiv.symm w • x = w • x := by
  simpa using (P.indivisibleWeylGroupEquiv_smul (P.indivisibleWeylGroupEquiv.symm w) x).symm

/-- The inverse of `P.unmultipliableWeylGroupEquiv` preserves the linear action on `M`. -/
@[simp, grind =] lemma unmultipliableWeylGroupEquiv_symm_smul (w) (x : M) :
    P.unmultipliableWeylGroupEquiv.symm w • x = w • x := by
  simpa using (P.unmultipliableWeylGroupEquiv_smul (P.unmultipliableWeylGroupEquiv.symm w) x).symm

/-- `P.indivisibleWeylGroupEquiv` preserves the linear action on the ambient coweight module `N`. -/
@[simp, grind =] theorem indivisibleWeylGroupEquiv_coweightEquiv (w) :
    (P.indivisibleWeylGroupEquiv w : P.Aut).coweightEquiv =
      (w : P.indivisiblePairing.Aut).coweightEquiv :=
  weylGroupEquiv_coweightEquiv P P.indivisiblePairing rfl P.range_reflection_indivisiblePairing w

/-- `P.unmultipliableWeylGroupEquiv` preserves the linear action on the coweight module `N`. -/
@[simp, grind =] theorem unmultipliableWeylGroupEquiv_coweightEquiv (w) :
    (P.unmultipliableWeylGroupEquiv w : P.Aut).coweightEquiv =
      (w : P.unmultipliablePairing.Aut).coweightEquiv :=
  weylGroupEquiv_coweightEquiv P P.unmultipliablePairing rfl
    P.range_reflection_unmultipliablePairing w
end Crystallographic
/-! ### 3. The Canonical Non-Reduced Root System `BC_n` -/
section TypeBC
/-- Vectors in `Fin n → ℚ` belonging to `BC_n`: `± e_a`, `± e_a ± e_b` (`a < b`), and `± 2 e_a`. -/
def IsBCRoot (n : ℕ) (v : Fin n → ℚ) : Prop :=
  (∃ a : Fin n, v = Pi.single a 1 ∨ v = Pi.single a (-1)) ∨
  (∃ a b : Fin n, a < b ∧ (v = Pi.single a 1 + Pi.single b 1 ∨ v = Pi.single a 1 - Pi.single b 1 ∨
    v = -Pi.single a 1 + Pi.single b 1 ∨ v = -Pi.single a 1 - Pi.single b 1)) ∨
  (∃ a : Fin n, v = Pi.single a 2 ∨ v = Pi.single a (-2))

/-- Explicit three-case characterization of `IsBCRoot n v`. -/
@[simp, grind =] lemma isBCRoot_iff {n : ℕ} {v : Fin n → ℚ} : IsBCRoot n v ↔
    (∃ a, v = Pi.single a 1 ∨ v = Pi.single a (-1)) ∨ (∃ a b, a < b ∧ (v = Pi.single a 1 +
      Pi.single b 1 ∨ v = Pi.single a 1 - Pi.single b 1 ∨ v = -Pi.single a 1 + Pi.single b 1 ∨
      v = -Pi.single a 1 - Pi.single b 1)) ∨
    (∃ a, v = Pi.single a 2 ∨ v = Pi.single a (-2)) := (Iff.rfl)

/-- The set of `BC_n` root vectors in `Fin n → ℚ`. -/
def bcRootSet (n : ℕ) : Set (Fin n → ℚ) := {v | IsBCRoot n v}

/-- Definitional characterization of `bcRootSet n`. -/
lemma bcRootSet_def (n : ℕ) : bcRootSet n = {v | IsBCRoot n v} := (rfl)

/-- Membership characterization for `bcRootSet n`. -/
@[simp, grind =] lemma mem_bcRootSet {n : ℕ} {v} : v ∈ bcRootSet n ↔ IsBCRoot n v := (Iff.rfl)

private def bcShortFinset (n : ℕ) : Finset (Fin n → ℚ) :=
  Finset.univ.biUnion fun a : Fin n ↦ {Pi.single a 1, Pi.single a (-1)}

private def bcMiddleFinset (n : ℕ) : Finset (Fin n → ℚ) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 < p.2).biUnion fun p ↦
    {Pi.single p.1 1 + Pi.single p.2 1, Pi.single p.1 1 - Pi.single p.2 1,
     -Pi.single p.1 1 + Pi.single p.2 1, -Pi.single p.1 1 - Pi.single p.2 1}

private def bcDoubleFinset (n : ℕ) : Finset (Fin n → ℚ) :=
  Finset.univ.biUnion fun a : Fin n ↦ {Pi.single a 2, Pi.single a (-2)}

/-- The explicit `Finset` of `BC_n` root vectors in `Fin n → ℚ`. -/
def bcRootFinset (n : ℕ) : Finset (Fin n → ℚ) :=
  bcShortFinset n ∪ bcMiddleFinset n ∪ bcDoubleFinset n

/-- Definitional expansion of `bcRootFinset n` as the union of short, middle, and double roots. -/
lemma bcRootFinset_def (n : ℕ) : bcRootFinset n =
    (Finset.univ.biUnion fun a : Fin n ↦ {Pi.single a 1, Pi.single a (-1)}) ∪
      (((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 < p.2).biUnion fun p ↦
        {Pi.single p.1 1 + Pi.single p.2 1, Pi.single p.1 1 - Pi.single p.2 1,
         -Pi.single p.1 1 + Pi.single p.2 1, -Pi.single p.1 1 - Pi.single p.2 1}) ∪
      (Finset.univ.biUnion fun a : Fin n ↦ {Pi.single a 2, Pi.single a (-2)}) := (rfl)

/-- Membership in `bcRootFinset n` is equivalent to `IsBCRoot n`. -/
@[simp, grind =] lemma mem_bcRootFinset {n : ℕ} {v} : v ∈ bcRootFinset n ↔ IsBCRoot n v := by
  simp only [bcRootFinset, bcShortFinset, bcMiddleFinset, bcDoubleFinset, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_product, Prod.exists, IsBCRoot, or_assoc]

/-- Coercing `bcRootFinset n` to a `Set` recovers `bcRootSet n`. -/
@[simp, grind =] lemma coe_bcRootFinset (n : ℕ) : ↑(bcRootFinset n) = bcRootSet n := by ext v; simp

/-- Canonical `Fintype` instance on `{v : Fin n → ℚ // IsBCRoot n v}` via `bcRootFinset n`. -/
instance instFintypeBcRootSubtype (n : ℕ) : Fintype {v : Fin n → ℚ // IsBCRoot n v} :=
  Fintype.ofEquiv (bcRootFinset n) ⟨fun v ↦ ⟨v.1, mem_bcRootFinset.mp v.2⟩,
    fun v ↦ ⟨v.1, mem_bcRootFinset.mpr v.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma dotProduct_of_middle_shape {n : ℕ} {a b : Fin n} {v : Fin n → ℚ} (hab : a < b)
    (h : v = Pi.single a 1 + Pi.single b 1 ∨ v = Pi.single a 1 - Pi.single b 1 ∨
      v = -Pi.single a 1 + Pi.single b 1 ∨ v = -Pi.single a 1 - Pi.single b 1) : v ⬝ᵥ v = 2 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [hab.ne, hab.ne'] <;> norm_num

private lemma dotProduct_of_double_shape {n} {a : Fin n} {v : Fin n → ℚ}
    (h : v = Pi.single a 2 ∨ v = Pi.single a (-2)) : v ⬝ᵥ v = 4 := by
  rcases h with rfl | rfl <;> simp <;> norm_num

/-- Norm-squared and integrality characterization of `IsBCRoot n v`. -/
theorem isBCRoot_iff_int_and_dotProduct {n : ℕ} {v : Fin n → ℚ} :
    IsBCRoot n v ↔ (∀ a : Fin n, ∃ z : ℤ, v a = z) ∧ (v ⬝ᵥ v = 1 ∨ v ⬝ᵥ v = 2 ∨
      (v ⬝ᵥ v = 4 ∧ ∃ a : Fin n, v = Pi.single a 2 ∨ v = Pi.single a (-2))) := by
  have sc (a : Fin n) (k : ℤ) (i : Fin n) : ∃ z : ℤ, (Pi.single a (k : ℚ) : Fin n → ℚ) i = z := by
    by_cases h : i = a <;> [exact ⟨k, by simp [h]⟩; exact ⟨0, by simp [h]⟩]
  refine ⟨?_, fun ⟨hint, hdot⟩ ↦ ?_⟩
  · rintro (⟨a, rfl | rfl⟩ | ⟨a, b, hab, hmid⟩ | ⟨a, hdbl⟩)
    · exact ⟨by simpa using sc a 1, .inl (by simp)⟩
    · exact ⟨by simpa using sc a (-1), .inl (by simp)⟩
    · refine ⟨fun i ↦ ?_, .inr (.inl (dotProduct_of_middle_shape hab hmid))⟩
      obtain ⟨za, hza⟩ := sc a 1 i; obtain ⟨zb, hzb⟩ := sc b 1 i
      simp only [Int.cast_one] at hza hzb; rcases hmid with rfl | rfl | rfl | rfl <;>
        [exact ⟨za + zb, by simp [hza, hzb]⟩; exact ⟨za - zb, by simp [hza, hzb]⟩;
         exact ⟨-za + zb, by simp [hza, hzb]⟩; exact ⟨-za - zb, by simp [hza, hzb]⟩]
    · refine ⟨?_, .inr (.inr ⟨dotProduct_of_double_shape hdbl, a, hdbl⟩)⟩
      rcases hdbl with rfl | rfl <;> [simpa using sc a 2; simpa using sc a (-2)]
  · choose z hz using hint
    have hsum : v ⬝ᵥ v = ((∑ a : Fin n, z a ^ 2 : ℤ) : ℚ) := by simp [funext hz, dotProduct, sq]
    have card_aux (c : ℤ) (hzsum : ∑ a : Fin n, z a ^ 2 = c) (hc2 : c ≤ 2) :
        (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card = c.toNat ∧
        ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ z i ≠ 0), z i = 1 ∨ z i = -1 := by
      have h1 (i : Fin n) (hi : z i ≠ 0) : z i ^ 2 = 1 := Int.sq_eq_one_of_sq_le_three
        (((Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq hzsum).trans
          (hc2.trans (by norm_num))) hi
      have hcard : ((Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card : ℤ) = c := by
        rw [Finset.card_filter, Nat.cast_sum, ← hzsum]; exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : z i = 0 <;> [simp [hi]; simp [hi, h1 i hi]]
      exact ⟨by lia, fun i hi ↦ sq_eq_one_iff.mp (h1 i (Finset.mem_filter.mp hi).2)⟩
    have sum_eq {s : Finset (Fin n)} (hs : Finset.univ.filter (fun i ↦ z i ≠ 0) = s) :
        v = ∑ a ∈ s, Pi.single a (z a : ℚ) := by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single i (fun _ _ h ↦ Pi.single_eq_of_ne' h _)
        (fun hi ↦ by simp [show z i = 0 by simpa [← hs] using hi]), hz, Pi.single_eq_same]
    rcases hdot with h1 | h2 | ⟨_, a, ha⟩
    · obtain ⟨hcard, hpm⟩ := card_aux 1 (by exact_mod_cast hsum.symm.trans h1) (by norm_num)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rcases hpm a (ha ▸ Finset.mem_singleton_self a) with hza | hza <;>
        [exact .inl ⟨a, .inl (by simpa [hza] using sum_eq ha)⟩;
         exact .inl ⟨a, .inr (by simpa [hza] using sum_eq ha)⟩]
    · obtain ⟨hcard, hpm⟩ := card_aux 2 (by exact_mod_cast hsum.symm.trans h2) le_rfl
      obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hcard; wlog hlt : a < b generalizing a b
      · exact this b a hab.symm (by simpa [Finset.pair_comm] using hsupp)
          (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
      have hv_eq : v = Pi.single a (z a : ℚ) + Pi.single b (z b : ℚ) := by
        simpa [Finset.sum_pair hab] using sum_eq hsupp
      refine .inr (.inl ⟨a, b, hlt, ?_⟩)
      rcases hpm a (hsupp ▸ Finset.mem_insert_self a _) with hza | hza <;>
        rcases hpm b (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) with
          hzb | hzb <;> simp [hv_eq, hza, hzb, Pi.single_neg, sub_eq_add_neg]
    · exact .inr (.inr ⟨a, ha⟩)

private lemma dotProduct_pos_of_isBCRoot {n : ℕ} {v} (hv : IsBCRoot n v) : 0 < v ⬝ᵥ v := by
  rcases (isBCRoot_iff_int_and_dotProduct.mp hv).2 with h1 | h2 | ⟨h4, -⟩ <;> linarith

private lemma isBCRoot_single_one {n} (a : Fin n) : IsBCRoot n (Pi.single a 1) := .inl ⟨a, .inl rfl⟩

private lemma isBCRoot_single_two {n} (a : Fin n) : IsBCRoot n (Pi.single a 2) :=
  .inr (.inr ⟨a, .inl rfl⟩)

private lemma isBCRoot_corootVec {n : ℕ} {v} (hv : IsBCRoot n v) :
    IsBCRoot n ((2 / (v ⬝ᵥ v)) • v) := by
  rcases hv with ⟨a, rfl | rfl⟩ | ⟨a, b, hab, hmid⟩ | ⟨a, rfl | rfl⟩ <;>
    [exact .inr (.inr ⟨a, .inl (by simp [← Pi.single_smul'])⟩);
     exact .inr (.inr ⟨a, .inr (by simp [← Pi.single_smul'])⟩);
     exact (by rw [dotProduct_of_middle_shape hab hmid, div_self two_ne_zero, one_smul]
               exact .inr (.inl ⟨a, b, hab, hmid⟩));
     exact .inl ⟨a, .inl (by simp [← Pi.single_smul'])⟩;
     exact .inl ⟨a, .inr (by simp [← Pi.single_smul'])⟩]

private lemma bc_pairing_int {n : ℕ} {v w} (hv : IsBCRoot n v) (hw : IsBCRoot n w) :
    ∃ z : ℤ, (z : ℚ) = w ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v) := by
  choose zw hzw using (isBCRoot_iff_int_and_dotProduct.mp hw).1
  choose zc hzc using (isBCRoot_iff_int_and_dotProduct.mp (isBCRoot_corootVec hv)).1
  exact ⟨∑ i : Fin n, zw i * zc i, by rw [funext hzw, funext hzc]; simp [dotProduct]⟩

private lemma isBCRoot_reflection {n : ℕ} {v w} (hv : IsBCRoot n v) (hw : IsBCRoot n w) :
    IsBCRoot n (w - (w ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v)) • v) := by
  let f (u : Fin n → ℚ) : Fin n → ℚ := u - (u ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v)) • v
  obtain ⟨hv_int, _⟩ := isBCRoot_iff_int_and_dotProduct.mp hv
  obtain ⟨_, hw_dot⟩ := isBCRoot_iff_int_and_dotProduct.mp hw
  have hne := (dotProduct_pos_of_isBCRoot hv).ne'
  have hf_dot (u : Fin n → ℚ) : f u ⬝ᵥ f u = u ⬝ᵥ u := by
    simp only [f, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u]; field_simp; ring
  have hf_int {u} (hu : IsBCRoot n u) (i : Fin n) : ∃ z : ℤ, f u i = z := by
    obtain ⟨ku, hku⟩ := bc_pairing_int hv hu
    obtain ⟨zu, hzu⟩ := (isBCRoot_iff_int_and_dotProduct.mp hu).1 i; obtain ⟨zv, hzv⟩ := hv_int i
    exact ⟨zu - ku * zv, by dsimp [f]; rw [← hku, hzu, hzv]; push_cast; rfl⟩
  change IsBCRoot n (f w); rw [isBCRoot_iff_int_and_dotProduct]; refine ⟨hf_int hw, ?_⟩
  rcases hw_dot with h1 | h2 | ⟨h4, a, hwa⟩; · exact .inl ((hf_dot w).trans h1)
  · exact .inr (.inl ((hf_dot w).trans h2))
  · refine .inr (.inr ⟨(hf_dot w).trans h4, ?_⟩); let u := (2⁻¹ : ℚ) • w
    have hu : IsBCRoot n u ∧ u ⬝ᵥ u = 1 := by rcases hwa with rfl | rfl <;>
      [exact ⟨.inl ⟨a, .inl (by simp [u, ← Pi.single_smul'])⟩, by simp [u, ← Pi.single_smul']⟩;
       exact ⟨.inl ⟨a, .inr (by simp [u, ← Pi.single_smul'])⟩, by simp [u, ← Pi.single_smul']⟩]
    have hru : f w = (2 : ℚ) • f u := by
      nth_rw 1 [show w = (2 : ℚ) • u by simp [u, smul_smul]]
      simp only [f, smul_dotProduct, smul_eq_mul, smul_sub, mul_smul]
    rcases isBCRoot_iff_int_and_dotProduct.mpr ⟨hf_int hu.1, .inl ((hf_dot u).trans hu.2)⟩ with
      ⟨b, hu_eq | hu_eq⟩ | ⟨b, c, hbc, hmid⟩ | ⟨b, hdbl⟩ <;>
      [exact ⟨b, .inl (by rw [hru, hu_eq, ← Pi.single_smul']; norm_num)⟩;
       exact ⟨b, .inr (by rw [hru, hu_eq, ← Pi.single_smul']; norm_num)⟩;
       linarith [dotProduct_of_middle_shape hbc hmid, (hf_dot u).trans hu.2];
       linarith [dotProduct_of_double_shape hdbl, (hf_dot u).trans hu.2]]

private lemma coroot_norm_sq {n : ℕ} {v : Fin n → ℚ} (hne : v ⬝ᵥ v ≠ 0) :
    ((2 / (v ⬝ᵥ v)) • v) ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v) = 4 / (v ⬝ᵥ v) := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; field_simp; ring

/-- The rank-`n` non-reduced crystallographic root pairing `BC_n` over `ℚ` on `Fin n → ℚ`. -/
noncomputable def bcRootPairing (n : ℕ) :
    RootPairing {v : Fin n → ℚ // IsBCRoot n v} ℚ (Fin n → ℚ) (Fin n → ℚ) :=
  RootPairing.mk'' (dotProductBilin ℚ ℚ) (Embedding.subtype (IsBCRoot n))
    ⟨fun v ↦ (2 / (v.1 ⬝ᵥ v.1)) • v.1, by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ h; dsimp at h
      have hv_ne := (dotProduct_pos_of_isBCRoot hv).ne'
      have hw_ne := (dotProduct_pos_of_isBCRoot hw).ne'
      have hlen : 4 / (v ⬝ᵥ v) = 4 / (w ⬝ᵥ w) := by
        rw [← coroot_norm_sq hv_ne, ← coroot_norm_sq hw_ne, h]
      have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by field_simp at hlen; linarith
      exact Subtype.ext (smul_right_injective _ (div_ne_zero two_ne_zero hw_ne) (hvv ▸ h))⟩
    (fun v ↦ by change v.1 ⬝ᵥ ((2 / (v.1 ⬝ᵥ v.1)) • v.1) = 2
                have := (dotProduct_pos_of_isBCRoot v.2).ne'
                rw [dotProduct_smul, smul_eq_mul]; field_simp)
    (by rintro v - ⟨w, rfl⟩; refine ⟨⟨_, isBCRoot_reflection v.2 w.2⟩, ?_⟩
        simp only [Embedding.coe_subtype, Module.preReflection_apply, LinearMap.flip_apply,
          dotProductBilin_apply_apply]; rfl) (eq_top_iff'.mpr fun x ↦ by
      rw [show x = ∑ a : Fin n, x a • Pi.single a (1 : ℚ) by ext b; simp [Pi.single_apply]]
      exact sum_mem fun a _ ↦ smul_mem _ (x a) (subset_span ⟨⟨_, isBCRoot_single_one a⟩, rfl⟩))

/-- The bilinear pairing of `bcRootPairing n` is the standard dot product on `Fin n → ℚ`. -/
@[simp, grind =] lemma bcRootPairing_toLinearMap (n : ℕ) :
    (bcRootPairing n).toLinearMap = dotProductBilin ℚ ℚ := (rfl)

/-- The root embedding of `bcRootPairing n` is subtype coercion to `Fin n → ℚ`. -/
@[simp, grind =] lemma bcRootPairing_root {n : ℕ} (v) : (bcRootPairing n).root v = v.1 := (rfl)

/-- The coroot of `v` in `bcRootPairing n` is `(2 / (v ⬝ᵥ v)) • v`. -/
@[simp, grind =] lemma bcRootPairing_coroot {n : ℕ} (v) :
    (bcRootPairing n).coroot v = (2 / (v.1 ⬝ᵥ v.1)) • v.1 := (rfl)

/-- The pairing of `v` and `w` in `bcRootPairing n` is `v ⬝ᵥ ((2 / (w ⬝ᵥ w)) • w)`. -/
@[simp, grind =] lemma bcRootPairing_pairing {n : ℕ} (v w) :
    (bcRootPairing n).pairing v w = v.1 ⬝ᵥ ((2 / (w.1 ⬝ᵥ w.1)) • w.1) := (rfl)

/-- The reflection at `v` in `bcRootPairing n` acts by `x ↦ x - (x ⬝ᵥ v^∨) • v`. -/
@[simp, grind =] lemma bcRootPairing_reflection_apply {n : ℕ} (v) (x : Fin n → ℚ) :
    (bcRootPairing n).reflection v x = x - (x ⬝ᵥ ((2 / (v.1 ⬝ᵥ v.1)) • v.1)) • v.1 := by
  simp [reflection_apply, coroot']

/-- `bcRootPairing n` is crystallographic for every `n : ℕ`. -/
instance instIsCrystallographicBcRootPairing (n : ℕ) :
    (bcRootPairing n).IsCrystallographic := ⟨fun v w ↦ bc_pairing_int w.2 v.2⟩

/-- `bcRootPairing n` is a root system on `Fin n → ℚ` for every `n : ℕ`. -/
instance instIsRootSystemBcRootPairing (n : ℕ) : (bcRootPairing n).IsRootSystem :=
  isRootSystem_mk'' fun v w ↦ bc_pairing_int w.2 v.2

/-- Involutive coroot bijection on `{v : Fin n → ℚ // IsBCRoot n v}` sending `v` to `v^∨`. -/
noncomputable def bcDualIndexEquiv (n : ℕ) :
    {v : Fin n → ℚ // IsBCRoot n v} ≃ {v : Fin n → ℚ // IsBCRoot n v} :=
  have hinv {v} (hv : IsBCRoot n v) :
      (2 / (((2 / (v ⬝ᵥ v)) • v) ⬝ᵥ ((2 / (v ⬝ᵥ v)) • v))) • ((2 / (v ⬝ᵥ v)) • v) = v := by
    have := (dotProduct_pos_of_isBCRoot hv).ne'; rw [coroot_norm_sq this, smul_smul,
      show (2 / (4 / (v ⬝ᵥ v))) * (2 / (v ⬝ᵥ v)) = 1 by field_simp; norm_num, one_smul]
  ⟨fun v ↦ ⟨_, isBCRoot_corootVec v.2⟩, fun v ↦ ⟨_, isBCRoot_corootVec v.2⟩,
   fun v ↦ Subtype.ext (hinv v.2), fun v ↦ Subtype.ext (hinv v.2)⟩

/-- Coercing `bcDualIndexEquiv n v` to `Fin n → ℚ` yields `(2 / (v ⬝ᵥ v)) • v`. -/
@[simp, grind =] lemma coe_bcDualIndexEquiv {n : ℕ} (v) :
    (bcDualIndexEquiv n v : Fin n → ℚ) = (2 / (v.1 ⬝ᵥ v.1)) • v.1 := (rfl)

/-- `bcDualIndexEquiv n` is its own inverse. -/
@[simp, grind =] lemma bcDualIndexEquiv_symm (n : ℕ) :
    (bcDualIndexEquiv n).symm = bcDualIndexEquiv n := (rfl)

/-- Applying `bcDualIndexEquiv n` twice returns the original root index. -/
@[simp, grind =] lemma bcDualIndexEquiv_apply_apply {n : ℕ} (v) :
    bcDualIndexEquiv n (bcDualIndexEquiv n v) = v := (bcDualIndexEquiv n).left_inv v

/-- Canonical self-duality `(bcRootPairing n).flip ≃ bcRootPairing n` sending `v^∨` to itself. -/
noncomputable def bcSelfDualEquiv (n : ℕ) : (bcRootPairing n).flip.Equiv (bcRootPairing n) :=
  Equiv.mk' (bcRootPairing n).flip (bcRootPairing n)
    (LinearEquiv.refl ℚ (Fin n → ℚ)) (bcDualIndexEquiv n) (fun _ ↦ rfl)

/-- The weight-space equivalence of `bcSelfDualEquiv n` is the identity on `Fin n → ℚ`. -/
@[simp, grind =] lemma bcSelfDualEquiv_weightEquiv (n : ℕ) :
    (bcSelfDualEquiv n).weightEquiv = LinearEquiv.refl ℚ (Fin n → ℚ) := by ext x; rfl

/-- The root-index bijection of `bcSelfDualEquiv n` is `bcDualIndexEquiv n`. -/
@[simp, grind =] lemma bcSelfDualEquiv_indexEquiv (n : ℕ) :
    (bcSelfDualEquiv n).indexEquiv = bcDualIndexEquiv n := (rfl)

/-- For `n ≥ 1` (`[NeZero n]`), `bcRootPairing n` is irreducible. -/
instance instIsIrreducibleBcRootPairing (n : ℕ) [NeZero n] : (bcRootPairing n).IsIrreducible := by
  refine IsIrreducible.mk' (bcRootPairing n) fun q hq hne_bot ↦ eq_top_iff'.mpr fun y ↦ ?_
  obtain ⟨x, hx_mem, hx_ne⟩ := exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨a, ha⟩ : ∃ a : Fin n, x a ≠ 0 := by by_contra! h0; exact hx_ne (funext h0)
  let ea : {v : Fin n → ℚ // IsBCRoot n v} := ⟨Pi.single a 1, isBCRoot_single_one a⟩
  have hdiff : x - (bcRootPairing n).reflection ea x = (2 * x a) • Pi.single a (1 : ℚ) := by
    rw [bcRootPairing_reflection_apply, show ea.1 ⬝ᵥ ea.1 = 1 by simp [ea]]; norm_num
    ext k; simp [ea, dotProduct_single]
  have hea_mem : (Pi.single a 1 : Fin n → ℚ) ∈ q := by
    have hsm := q.smul_mem (2 * x a)⁻¹ (hdiff ▸ q.sub_mem hx_mem (hq ea hx_mem))
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero ha), one_smul] at hsm
  have hall (b : Fin n) : (Pi.single b 1 : Fin n → ℚ) ∈ q := by
    rcases eq_or_ne b a with rfl | hba; · exact hea_mem
    let eab : {v : Fin n → ℚ // IsBCRoot n v} := ⟨Pi.single a 1 - Pi.single b 1, by
      rcases lt_or_gt_of_ne hba with hlt | hgt <;>
        [exact .inr (.inl ⟨b, a, hlt, .inr (.inr (.inl (by abel)))⟩);
         exact .inr (.inl ⟨a, b, hgt, .inr (.inl rfl)⟩)]⟩
    have heval : (bcRootPairing n).reflection eab (Pi.single a 1) = Pi.single b 1 := by
      rw [bcRootPairing_reflection_apply,
        show eab.1 ⬝ᵥ eab.1 = 2 by simp [eab, hba, hba.symm]; norm_num]; norm_num
      rw [show eab.1 a = 1 by simp [eab, hba.symm], one_smul]; dsimp [eab]; abel
    exact heval ▸ hq eab hea_mem
  rw [show y = ∑ b : Fin n, y b • Pi.single b (1 : ℚ) by ext c; simp [Pi.single_apply]]
  exact sum_mem fun b _ ↦ q.smul_mem (y b) (hall b)

/-- For `n ≥ 1` (`[NeZero n]`), `bcRootPairing n` is **not** reduced: `2 e_0 = 2 • e_0`. -/
theorem not_isReduced_bcRootPairing (n : ℕ) [NeZero n] : ¬ (bcRootPairing n).IsReduced := by
  rw [(bcRootPairing n).isReduced_iff_indivisibleRoots_eq_univ]; intro huniv
  let a0 : Fin n := ⟨0, NeZero.pos n⟩
  let v2 : {v : Fin n → ℚ // IsBCRoot n v} := ⟨Pi.single a0 2, isBCRoot_single_two a0⟩
  exact (isIndivisibleRoot_iff _).mp (huniv ▸ mem_univ v2)
    ⟨Pi.single a0 1, isBCRoot_single_one a0⟩ (by simp [v2, ← Pi.single_smul'])

/-- Divisible roots in `bcRootPairing n` are precisely those with `v ⬝ᵥ v = 4` (`± 2 e_a`). -/
theorem isDivisibleRoot_bcRootPairing_iff {n : ℕ} (v) :
    (bcRootPairing n).IsDivisibleRoot v ↔ v.1 ⬝ᵥ v.1 = 4 := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h4 ↦ ?_⟩
  · have hvw : v.1 ⬝ᵥ v.1 = 4 * (w.1 ⬝ᵥ w.1) := by
      change v.1 = (2 : ℚ) • w.1 at hw; rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rcases (isBCRoot_iff_int_and_dotProduct.mp v.2).2 with h1 | h2 | ⟨h4, -⟩ <;>
      rcases (isBCRoot_iff_int_and_dotProduct.mp w.2).2 with hw1 | hw2 | ⟨hw4, -⟩ <;> linarith
  · rcases (isBCRoot_iff_int_and_dotProduct.mp v.2).2 with h1 | h2 | ⟨-, a, ha | ha⟩ <;>
      [linarith; linarith;
       exact ⟨⟨Pi.single a 1, isBCRoot_single_one a⟩, by simp [ha, ← Pi.single_smul']⟩;
       exact ⟨⟨Pi.single a (-1), .inl ⟨a, .inr rfl⟩⟩,
         by change v.1 = (2 : ℚ) • Pi.single a (-1); rw [ha, ← Pi.single_smul']; norm_num⟩]

/-- Indivisible roots in `bcRootPairing n` are those with `v ⬝ᵥ v = 1 ∨ v ⬝ᵥ v = 2` (type `B_n`). -/
theorem isIndivisibleRoot_bcRootPairing_iff {n : ℕ} (v) :
    (bcRootPairing n).IsIndivisibleRoot v ↔ v.1 ⬝ᵥ v.1 = 1 ∨ v.1 ⬝ᵥ v.1 = 2 := by
  rw [isIndivisibleRoot_def, isDivisibleRoot_bcRootPairing_iff]
  rcases (isBCRoot_iff_int_and_dotProduct.mp v.2).2 with h1 | h2 | ⟨h4, -⟩ <;>
    [exact ⟨fun _ ↦ .inl h1, fun _ ↦ by linarith⟩; exact ⟨fun _ ↦ .inr h2, fun _ ↦ by linarith⟩;
     exact ⟨fun h ↦ absurd h4 h, fun h ↦ by rcases h with h | h <;> linarith⟩]

private lemma isMultipliableRoot_iff_bcDualIndexEquiv {n : ℕ} (v) :
    (bcRootPairing n).IsMultipliableRoot v ↔
      (bcRootPairing n).IsDivisibleRoot (bcDualIndexEquiv n v) := by
  rw [(bcRootPairing n).isMultipliableRoot_iff_flip_isDivisibleRoot]
  simp only [isDivisibleRoot_iff, flip_root, bcRootPairing_coroot, bcRootPairing_root]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨bcDualIndexEquiv n w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨bcDualIndexEquiv n w, ?_⟩⟩
  rw [← coe_bcDualIndexEquiv, hw, ← coe_bcDualIndexEquiv, bcDualIndexEquiv_apply_apply]

/-- Multipliable roots in `bcRootPairing n` are precisely those with `v ⬝ᵥ v = 1` (`± e_a`). -/
theorem isMultipliableRoot_bcRootPairing_iff {n : ℕ} (v) :
    (bcRootPairing n).IsMultipliableRoot v ↔ v.1 ⬝ᵥ v.1 = 1 := by
  have hne := (dotProduct_pos_of_isBCRoot v.2).ne'
  rw [isMultipliableRoot_iff_bcDualIndexEquiv, isDivisibleRoot_bcRootPairing_iff,
    coe_bcDualIndexEquiv, coroot_norm_sq hne]
  exact ⟨fun h ↦ by field_simp at h; linarith, fun h ↦ by rw [h]; norm_num⟩

/-- Unmultipliable roots in `bcRootPairing n` have `v ⬝ᵥ v = 2 ∨ v ⬝ᵥ v = 4` (type `C_n`). -/
theorem isUnmultipliableRoot_bcRootPairing_iff {n : ℕ} (v) :
    (bcRootPairing n).IsUnmultipliableRoot v ↔ v.1 ⬝ᵥ v.1 = 2 ∨ v.1 ⬝ᵥ v.1 = 4 := by
  rw [isUnmultipliableRoot_def, isMultipliableRoot_bcRootPairing_iff]
  rcases (isBCRoot_iff_int_and_dotProduct.mp v.2).2 with h1 | h2 | ⟨h4, -⟩ <;>
    [exact ⟨fun h ↦ absurd h1 h, fun h ↦ by rcases h with h | h <;> linarith⟩;
     exact ⟨fun _ ↦ .inl h2, fun _ ↦ by linarith⟩; exact ⟨fun _ ↦ .inr h4, fun _ ↦ by linarith⟩]

private lemma card_bcSignedSingleFinset (n : ℕ) {c : ℚ} (hc : c ≠ -c) :
    (Finset.univ.biUnion fun a : Fin n ↦ ({Pi.single a c, Pi.single a (-c)} : Finset _)).card =
      2 * n := by
  rw [Finset.card_biUnion]
  · have hp (a : Fin n) : ({(Pi.single a c : Fin n → ℚ), Pi.single a (-c)} : Finset _).card = 2 :=
      Finset.card_pair fun h ↦ hc (by simpa using congrFun h a)
    simp [hp, mul_comm]
  · intro a _ b _ hab; have hc0 : c ≠ 0 := fun h0 ↦ hc (by simp [h0])
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl) (h | h) <;> { have := congrFun h a; simp [hab.symm, hc0] at this }

private def bcMidParam {n : ℕ} (x : (Fin n × Fin n) × ℚ) : Fin n → ℚ :=
  Pi.single x.1.1 x.2 + Pi.single x.1.2 (if x.1.1 < x.1.2 then x.2 else -x.2)

private lemma card_bcMiddleFinset (n : ℕ) : (bcMiddleFinset n).card = 2 * (n * n - n) := by
  have himg : bcMiddleFinset n =
      ((Finset.univ : Finset (Fin n)).offDiag ×ˢ ({1, -1} : Finset ℚ)).image bcMidParam := by
    ext v; simp only [bcMiddleFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.exists,
      Finset.mem_image, Finset.mem_offDiag, bcMidParam]
    exact ⟨by rintro ⟨a, b, h, rfl | rfl | rfl | rfl⟩ <;>
        [exact ⟨a, b, 1, ⟨h.ne, .inl rfl⟩, by simp [h]⟩;
         exact ⟨b, a, -1, ⟨h.ne', .inr rfl⟩, by simp [asymm h, Pi.single_neg]; abel⟩;
         exact ⟨b, a, 1, ⟨h.ne', .inl rfl⟩, by simp [asymm h, Pi.single_neg]; abel⟩;
         exact ⟨a, b, -1, ⟨h.ne, .inr rfl⟩, by simp [h, Pi.single_neg]; abel⟩],
      by rintro ⟨a, b, s, ⟨hab, rfl | rfl⟩, rfl⟩ <;> rcases lt_or_gt_of_ne hab with h | h <;>
        [exact ⟨a, b, h, .inl (by simp [h])⟩;
         exact ⟨b, a, h, .inr (.inr (.inl (by simp [asymm h, Pi.single_neg]; abel)))⟩;
         exact ⟨a, b, h, .inr (.inr (.inr (by simp [h, Pi.single_neg]; abel)))⟩;
         exact ⟨b, a, h, .inr (.inl (by simp [asymm h, Pi.single_neg]; abel))⟩]⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_product, Finset.offDiag_card, Finset.card_fin,
    Finset.card_pair (by norm_num : (1 : ℚ) ≠ -1), mul_comm]
  rintro ⟨⟨a₁, b₁⟩, s₁⟩ h₁ ⟨⟨a₂, b₂⟩, s₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  have hs₁ : s₁ ≠ 0 := by rcases h₁.2 with rfl | rfl <;> norm_num
  have h1 : a₁ = a₂ ∨ a₁ = b₂ := by
    by_contra! hn; exact hs₁ (by simpa [bcMidParam, h₁.1, hn.1, hn.2] using congrFun heq a₁)
  have h2 : b₁ = a₂ ∨ b₁ = b₂ := by by_contra! hn; have := congrFun heq b₁; simp [bcMidParam,
    h₁.1.symm, hn.1, hn.2] at this; split_ifs at this <;> exact hs₁ (by simpa)
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    [exact absurd rfl h₁.1; exact Prod.ext rfl (by simpa [bcMidParam, h₁.1] using congrFun heq a₁);
     skip; exact absurd rfl h₁.1]
  exfalso; have hva := congrFun heq a₁; have hvb := congrFun heq b₁
  rcases lt_or_gt_of_ne h₁.1 with h | h <;>
    simp [bcMidParam, h₁.1, h₁.1.symm, h, asymm h] at hva hvb <;> exact hs₁ (by linarith)

private lemma dotProduct_of_mem_bcShortFinset {n} {v} (h : v ∈ bcShortFinset n) : v ⬝ᵥ v = 1 := by
  simp only [bcShortFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at h; rcases h with ⟨a, rfl | rfl⟩ <;> simp

private lemma dotProduct_of_mem_bcMiddleFinset {n} {v} (h : v ∈ bcMiddleFinset n) : v ⬝ᵥ v = 2 := by
  simp only [bcMiddleFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Prod.exists] at h
  obtain ⟨a, b, hab, hmid⟩ := h; exact dotProduct_of_middle_shape hab hmid

private lemma dotProduct_of_mem_bcDoubleFinset {n} {v} (h : v ∈ bcDoubleFinset n) : v ⬝ᵥ v = 4 := by
  simp only [bcDoubleFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at h; obtain ⟨a, hdbl⟩ := h; exact dotProduct_of_double_shape hdbl

private lemma card_bcShortUnionMiddle (n : ℕ) :
    (bcShortFinset n ∪ bcMiddleFinset n).card = 2 * n ^ 2 := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      linarith [dotProduct_of_mem_bcShortFinset h1, dotProduct_of_mem_bcMiddleFinset h2]),
    bcShortFinset, card_bcSignedSingleFinset n (by norm_num), card_bcMiddleFinset]
  have := Nat.le_mul_self n; rw [sq]; omega

/-- Exact cardinality `|Φ_{BC_n}| = 2 * n ^ 2 + 2 * n` of `bcRootFinset n`. -/
@[simp, grind =] theorem card_bcRootFinset (n : ℕ) : (bcRootFinset n).card = 2 * n ^ 2 + 2 * n := by
  have hd13 : Disjoint (bcShortFinset n ∪ bcMiddleFinset n) (bcDoubleFinset n) :=
    Finset.disjoint_left.mpr fun _ hv12 hv3 ↦ by
      have := dotProduct_of_mem_bcDoubleFinset hv3
      rcases Finset.mem_union.mp hv12 with hv1 | hv2 <;>
        [linarith [dotProduct_of_mem_bcShortFinset hv1];
         linarith [dotProduct_of_mem_bcMiddleFinset hv2]]
  rw [bcRootFinset, Finset.card_union_of_disjoint hd13, card_bcShortUnionMiddle, bcDoubleFinset,
    card_bcSignedSingleFinset n (by norm_num)]

/-- Exact `Fintype.card` of `{v : Fin n → ℚ // IsBCRoot n v}`. -/
theorem card_bcRootSubtype (n : ℕ) : Fintype.card {v // IsBCRoot n v} = 2 * n ^ 2 + 2 * n := by
  rw [Fintype.card_of_subtype (bcRootFinset n) fun _ ↦ mem_bcRootFinset, card_bcRootFinset]

/-- Exact `Nat.card` of `{v : Fin n → ℚ // IsBCRoot n v}`. -/
@[grind =] theorem natCard_bcRootSubtype (n : ℕ) :
    Nat.card {v : Fin n → ℚ // IsBCRoot n v} = 2 * n ^ 2 + 2 * n := by
  rw [Nat.card_eq_fintype_card, card_bcRootSubtype]

/-- Exact `Nat.card` of `(bcRootPairing n).indivisibleRoots`: `2 * n ^ 2`. -/
@[grind =] theorem natCard_indivisibleRoots_bcRootPairing (n : ℕ) :
    Nat.card (bcRootPairing n).indivisibleRoots = 2 * n ^ 2 := by
  have himg : Subtype.val '' (bcRootPairing n).indivisibleRoots =
      ((bcShortFinset n ∪ bcMiddleFinset n : Finset _) : Set (Fin n → ℚ)) := by
    ext x; simp only [mem_image, Subtype.exists, mem_indivisibleRoots,
      isIndivisibleRoot_bcRootPairing_iff, exists_and_right, exists_eq_right, Finset.mem_coe,
      Finset.mem_union]; refine ⟨fun ⟨hbc, hdot⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases Finset.mem_union.mp (mem_bcRootFinset.mpr hbc) with h12 | h3
      · exact Finset.mem_union.mp h12
      · have := dotProduct_of_mem_bcDoubleFinset h3; rcases hdot with h1 | h2 <;> linarith
    · refine ⟨mem_bcRootFinset.mp (Finset.mem_union_left _ (Finset.mem_union.mpr hx)), ?_⟩
      rcases hx with h1 | h2 <;> [exact .inl (dotProduct_of_mem_bcShortFinset h1);
        exact .inr (dotProduct_of_mem_bcMiddleFinset h2)]
  rw [← Nat.card_image_of_injective Subtype.val_injective, himg, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, card_bcShortUnionMiddle]

/-- Exact `Nat.card` of `(bcRootPairing n).unmultipliableRoots`: `2 * n ^ 2`. -/
@[grind =] theorem natCard_unmultipliableRoots_bcRootPairing (n : ℕ) :
    Nat.card (bcRootPairing n).unmultipliableRoots = 2 * n ^ 2 := by
  have heq : (bcRootPairing n).unmultipliableRoots =
      bcDualIndexEquiv n '' (bcRootPairing n).indivisibleRoots := by
    ext v; simp only [mem_unmultipliableRoots, isUnmultipliableRoot_def,
      isMultipliableRoot_iff_bcDualIndexEquiv, ← isIndivisibleRoot_def, mem_image,
      mem_indivisibleRoots]
    exact ⟨fun hv ↦ ⟨bcDualIndexEquiv n v, hv, bcDualIndexEquiv_apply_apply v⟩,
      by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [heq, Nat.card_image_of_injective (bcDualIndexEquiv n).injective,
    natCard_indivisibleRoots_bcRootPairing]

/-- The `i`-th Bourbaki simple root vector of `(bcRootPairing n).indivisiblePairing`. -/
def bcIndSimpleVec {n : ℕ} (i : Fin n) : Fin n → ℚ :=
  if h : (i : ℕ) + 1 < n then Pi.single i 1 - Pi.single ⟨(i : ℕ) + 1, h⟩ 1 else Pi.single i 1

/-- Definitional expansion of `bcIndSimpleVec i`. -/
lemma bcIndSimpleVec_def {n : ℕ} (i : Fin n) : bcIndSimpleVec i = if h : (i : ℕ) + 1 < n then
    Pi.single i 1 - Pi.single (⟨(i : ℕ) + 1, h⟩ : Fin n) 1 else Pi.single i 1 := (rfl)

/-- Coordinate evaluation of the `i`-th Bourbaki simple root vector `bcIndSimpleVec i`. -/
@[simp, grind =] lemma bcIndSimpleVec_apply {n : ℕ} (i k : Fin n) :
    bcIndSimpleVec i k = if h : (i : ℕ) + 1 < n then
      (Pi.single i 1 : Fin n → ℚ) k - (Pi.single (⟨(i : ℕ) + 1, h⟩ : Fin n) 1 : Fin n → ℚ) k
    else (Pi.single i 1 : Fin n → ℚ) k := by rw [bcIndSimpleVec]; split_ifs <;> rfl

private lemma isBCRoot_bcIndSimpleVec {n : ℕ} (i : Fin n) : IsBCRoot n (bcIndSimpleVec i) := by
  rw [bcIndSimpleVec]; split_ifs with h <;> [exact .inr (.inl ⟨i, ⟨_, h⟩, by simp [Fin.lt_def],
    .inr (.inl rfl)⟩); exact isBCRoot_single_one i]

private lemma bcIndSimpleVec_dotProduct_self {n : ℕ} (i : Fin n) :
    bcIndSimpleVec i ⬝ᵥ bcIndSimpleVec i = if (i : ℕ) + 1 < n then 2 else 1 := by
  rw [bcIndSimpleVec]; split_ifs with h; swap; · simp
  have hne : i ≠ ⟨(i : ℕ) + 1, h⟩ := fun he ↦ by have := congrArg Fin.val he; dsimp at this; omega
  simp [hne, hne.symm]; norm_num

/-- The `i`-th Bourbaki simple root index of `(bcRootPairing n).indivisiblePairing`. -/
def bcIndSimpleIdx {n : ℕ} (i : Fin n) : (bcRootPairing n).indivisibleRoots :=
  ⟨⟨bcIndSimpleVec i, isBCRoot_bcIndSimpleVec i⟩, by
    rw [mem_indivisibleRoots, isIndivisibleRoot_bcRootPairing_iff]
    change bcIndSimpleVec i ⬝ᵥ bcIndSimpleVec i = 1 ∨ bcIndSimpleVec i ⬝ᵥ bcIndSimpleVec i = 2
    rw [bcIndSimpleVec_dotProduct_self]; split_ifs <;> simp⟩

/-- Coercing `bcIndSimpleIdx i` to `Fin n → ℚ` recovers `bcIndSimpleVec i`. -/
@[simp, grind =] lemma coe_bcIndSimpleIdx {n : ℕ} (i : Fin n) :
    ((bcIndSimpleIdx i : (bcRootPairing n).indivisibleRoots).1 : Fin n → ℚ) =
      bcIndSimpleVec i := (rfl)

private lemma bcIndSimpleVec_linearIndependent (n : ℕ) :
    LinearIndependent ℚ (bcIndSimpleVec (n := n)) :=
  TauCeti.linearIndependent_of_dotProduct_diagonal (w := fun j k : Fin n ↦ if k ≤ j then 1 else 0)
    (c := fun _ ↦ 1) (fun _ _ _ h ↦ by simpa using h) (fun i ↦ by
      rw [bcIndSimpleVec]; split_ifs <;> simp only [sub_dotProduct, single_dotProduct, one_mul,
        Fin.le_def] <;> split_ifs <;> norm_num <;> omega) (fun i j hij ↦ by
      rw [bcIndSimpleVec]; have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij
      split_ifs <;> simp only [sub_dotProduct, single_dotProduct, one_mul, Fin.le_def] <;>
        split_ifs <;> norm_num <;> omega)

/-- The Bourbaki simple root indexing `bcIndSimpleIdx` is injective. -/
lemma bcIndSimpleIdx_injective (n : ℕ) : Injective (bcIndSimpleIdx (n := n)) :=
  fun _ _ hij ↦ (bcIndSimpleVec_linearIndependent n).injective (congrArg (fun x ↦ x.1.1) hij)

private lemma bcIndSimpleVec_coroot {n : ℕ} (j : Fin n) :
    (2 / (bcIndSimpleVec j ⬝ᵥ bcIndSimpleVec j)) • bcIndSimpleVec j =
      if h : (j : ℕ) + 1 < n then Pi.single j 1 - Pi.single (⟨(j : ℕ) + 1, h⟩ : Fin n) 1
      else (2 : ℚ) • Pi.single j 1 := by
  rw [bcIndSimpleVec_dotProduct_self, bcIndSimpleVec]; split_ifs <;> norm_num

private lemma closure_single_all {n : ℕ} {cl : AddSubmonoid (Fin n → ℚ)} {k₀ : ℚ}
    (hk₀ : k₀ = 1 ∨ k₀ = 2)
    (hconsec : ∀ a b : Fin n, (a : ℕ) + 1 = b → (Pi.single a 1 : Fin n → ℚ) - Pi.single b 1 ∈ cl)
    (hlast : ∀ c : Fin n, (c : ℕ) + 1 = n → k₀ • (Pi.single c 1 : Fin n → ℚ) ∈ cl) :
    (∀ a : Fin n, k₀ • (Pi.single a 1 : Fin n → ℚ) ∈ cl) ∧ (∀ (a b : Fin n), a < b →
      ∀ v : Fin n → ℚ, (v = Pi.single a 1 + Pi.single b 1 ∨ v = Pi.single a 1 - Pi.single b 1 ∨
        v = -Pi.single a 1 + Pi.single b 1 ∨ v = -Pi.single a 1 - Pi.single b 1) →
      v ∈ cl ∨ -v ∈ cl) := by
  have hlast2 (c : Fin n) (hc : (c : ℕ) + 1 = n) :
      (Pi.single c 1 : Fin n → ℚ) + Pi.single c 1 ∈ cl := by
    rcases hk₀ with rfl | rfl <;> [simpa using add_mem (hlast c hc) (hlast c hc);
      simpa [two_smul] using hlast c hc]
  have hsum := TauCeti.add_mem_of_consecutive_sub_mem_fin
    (fun k : Fin n ↦ (Pi.single k 1 : Fin n → ℚ)) hconsec hlast2
  have hsub {a b : Fin n} (hab : a ≤ b) := TauCeti.sub_mem_of_consecutive_sub_mem_fin
    (fun k : Fin n ↦ (Pi.single k 1 : Fin n → ℚ)) hconsec hab
  refine ⟨fun a ↦ ?_, fun a b hab v hmid ↦ ?_⟩
  · rcases hk₀ with rfl | rfl
    · let c : Fin n := ⟨n - 1, by have := a.isLt; omega⟩
      simpa using add_mem (hsub (Fin.le_def.mpr (Nat.le_sub_one_of_lt a.isLt) : a ≤ c))
        (hlast c (by dsimp [c]; have := a.isLt; omega))
    · simpa [two_smul] using hsum a a
  · rcases hmid with rfl | rfl | rfl | rfl <;>
      [exact .inl (hsum a b); exact .inl (hsub hab.le);
       exact .inr (by rw [show -(-(Pi.single a 1 : Fin n → ℚ) + Pi.single b 1) =
         Pi.single a 1 - Pi.single b 1 by abel]; exact hsub hab.le);
       exact .inr (by rw [show -(-(Pi.single a 1 : Fin n → ℚ) - Pi.single b 1) =
         Pi.single a 1 + Pi.single b 1 by abel]; exact hsum a b)]

/-- The standard type-`B_n` base of `(bcRootPairing n).indivisiblePairing`. -/
noncomputable def bcIndivisibleBase (n : ℕ) : (bcRootPairing n).indivisiblePairing.Base :=
  let s := TauCeti.simpleSupport (bcIndSimpleIdx_injective n)
  have hmem (i : Fin n) : bcIndSimpleIdx i ∈ (s : Set _) :=
    (TauCeti.mem_simpleSupport (bcIndSimpleIdx_injective n)).mpr ⟨i, rfl⟩
  have hr := closure_single_all (cl := AddSubmonoid.closure
    ((bcRootPairing n).indivisiblePairing.root '' (s : Set _))) (.inl rfl)
    (fun a b hab ↦ AddSubmonoid.subset_closure ⟨bcIndSimpleIdx a, hmem a, by
      have h : (a : ℕ) + 1 < n := hab.symm ▸ b.isLt
      simp [bcIndSimpleIdx, bcIndSimpleVec, h, show b = ⟨_, h⟩ from Fin.ext hab.symm]⟩)
    (fun c hc ↦ AddSubmonoid.subset_closure ⟨bcIndSimpleIdx c, hmem c,
      by simp [bcIndSimpleIdx, bcIndSimpleVec, show ¬ (c : ℕ) + 1 < n by omega]⟩)
  have hc := closure_single_all (cl := AddSubmonoid.closure
    ((bcRootPairing n).indivisiblePairing.coroot '' (s : Set _))) (.inr rfl)
    (fun a b hab ↦ AddSubmonoid.subset_closure ⟨bcIndSimpleIdx a, hmem a, by
      have h : (a : ℕ) + 1 < n := hab.symm ▸ b.isLt
      simp [bcIndSimpleIdx, bcIndSimpleVec_coroot, h, show b = ⟨_, h⟩ from Fin.ext hab.symm]⟩)
    (fun c hc ↦ AddSubmonoid.subset_closure ⟨bcIndSimpleIdx c, hmem c,
      by simp [bcIndSimpleIdx, bcIndSimpleVec_coroot, show ¬ (c : ℕ) + 1 < n by omega]⟩)
  have hlin : LinearIndepOn ℚ (bcRootPairing n).indivisiblePairing.root (s : Set _) :=
    TauCeti.linearIndepOn_simpleSupport (bcIndSimpleIdx_injective n) _
      (bcIndSimpleVec_linearIndependent n)
  { support := s, linearIndepOn_root := hlin, linearIndepOn_coroot := by
      have : Fintype (bcRootPairing n).indivisibleRoots := Fintype.ofFinite _
      exact ((bcRootPairing n).indivisiblePairing.linearIndepOn_coroot_iff).mpr hlin
    root_mem_or_neg_mem := fun ⟨⟨v, hv⟩, hu⟩ ↦ by
      have hdot := (isIndivisibleRoot_bcRootPairing_iff ⟨v, hv⟩).mp hu
      rcases hv with ⟨a, rfl | rfl⟩ | ⟨a, b, hab, hmid⟩ | ⟨a, hdbl⟩ <;>
        [exact .inl (by simpa using hr.1 a); exact .inr (by simpa [Pi.single_neg] using hr.1 a);
         exact hr.2 a b hab v hmid;
         (exfalso; have := dotProduct_of_double_shape hdbl; rcases hdot with h | h <;> linarith)]
    coroot_mem_or_neg_mem := fun ⟨⟨v, hv⟩, hu⟩ ↦ by
      have hdot := (isIndivisibleRoot_bcRootPairing_iff ⟨v, hv⟩).mp hu
      rcases hv with ⟨a, rfl | rfl⟩ | ⟨a, b, hab, hmid⟩ | ⟨a, hdbl⟩ <;>
        [exact .inl (by simpa using hc.1 a);
         exact .inr (by simpa [Pi.single_neg, smul_neg] using hc.1 a);
         (change (2 / (v ⬝ᵥ v)) • v ∈ _ ∨ -((2 / (v ⬝ᵥ v)) • v) ∈ _
          rw [dotProduct_of_middle_shape hab hmid, div_self two_ne_zero, one_smul]
          exact hc.2 a b hab v hmid);
         (exfalso; have := dotProduct_of_double_shape hdbl; rcases hdot with h | h <;> linarith)] }

/-- The support of `bcIndivisibleBase n` is `TauCeti.simpleSupport (bcIndSimpleIdx_injective n)`. -/
@[simp, grind =] lemma bcIndivisibleBase_support (n : ℕ) :
    (bcIndivisibleBase n).support = TauCeti.simpleSupport (bcIndSimpleIdx_injective n) := (rfl)

/-- `bcIndivisibleBase n` on `(bcRootPairing n).indivisiblePairing` has Cartan type `.B n`. -/
theorem hasCartanType_bcIndivisibleBase (n : ℕ) :
    TauCeti.HasCartanType (bcRootPairing n).indivisiblePairing (bcIndivisibleBase n) (.B n) := by
  refine TauCeti.hasCartanType_of_pairing_eq (t := .B n) (e := bcIndSimpleIdx (n := n))
    (bcIndSimpleIdx_injective n) (bcIndivisibleBase_support n) fun (i : Fin n) (j : Fin n) ↦ ?_
  rw [TauCeti.DynkinType.cartanMatrix_B]; rcases eq_or_ne i j with rfl | hij
  · rw [CartanMatrix.B_diag]; exact (bcRootPairing n).indivisiblePairing.root_coroot_two _
  · rw [indivisiblePairing_pairing, bcRootPairing_pairing, CartanMatrix.B, Matrix.of_apply,
      ite_eq_right hij]
    change bcIndSimpleVec i ⬝ᵥ ((2 / (bcIndSimpleVec j ⬝ᵥ bcIndSimpleVec j)) • bcIndSimpleVec j) = _
    rw [bcIndSimpleVec, bcIndSimpleVec_coroot]
    have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij
    split_ifs <;> simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one,
      Pi.sub_apply, Pi.single_apply, Fin.ext_iff, smul_eq_mul, algebraMap_int_eq,
      Int.coe_castRingHom] <;> split_ifs <;> norm_num <;> omega

/-- For `n ≥ 1` (`[NeZero n]`), `bcRootPairing n` admits **no** strict `RootPairing.Base`. -/
instance instIsEmptyBaseBcRootPairing (n : ℕ) [NeZero n] : IsEmpty (bcRootPairing n).Base := by
  refine ⟨fun B ↦ ?_⟩; have hmid (v) (hv : v ∈ B.support) : v.1 ⬝ᵥ v.1 = 2 := by
    rcases (isBCRoot_iff_int_and_dotProduct.mp v.2).2 with h1 | h2 | ⟨h4, -⟩
    · rcases B.eq_one_or_neg_one_of_mem_support_of_smul_mem v hv 2
        ((isMultipliableRoot_bcRootPairing_iff v).mpr h1) with h | h <;> norm_num at h
    · exact h2
    · obtain ⟨w, hw⟩ := (isDivisibleRoot_bcRootPairing_iff v).mpr h4
      rcases B.eq_one_or_neg_one_of_mem_support_of_smul_mem v hv 2⁻¹
        ⟨w, by rw [hw, smul_smul]; norm_num⟩ with h | h <;> norm_num at h
  let e0 : {v // IsBCRoot n v} := ⟨Pi.single ⟨0, NeZero.pos n⟩ 1, isBCRoot_single_one _⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∑ i : Fin n, ((bcRootPairing n).root e0) i = 2 * (k : ℚ) := by
    refine span_induction ?_ ⟨0, by simp⟩ ?_ ?_ (B.root_mem_span_int e0)
    · rintro - ⟨⟨v, hbc⟩, hv, rfl⟩; have hv2 := hmid ⟨v, hbc⟩ hv
      rcases hbc with ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩ | ⟨a, hdbl⟩ <;>
        [simp at hv2; simp at hv2;
         exact ⟨1, by simp [bcRootPairing_root, Finset.sum_add_distrib]; norm_num⟩;
         exact ⟨0, by simp [bcRootPairing_root]⟩;
         exact ⟨0, by simp [bcRootPairing_root, Finset.sum_add_distrib]⟩;
         exact ⟨-1, by simp [bcRootPairing_root]; norm_num⟩;
         linarith [dotProduct_of_double_shape hdbl]]
    · rintro _ _ - - ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by simp [Finset.sum_add_distrib, ha, hb]; ring⟩
    · rintro c x - ⟨kx, hkx⟩; exact ⟨c * kx, by simp [zsmul_eq_mul, ← Finset.mul_sum, hkx]; ring⟩
  rw [show (∑ i : Fin n, ((bcRootPairing n).root e0) i) = 1 by simp [e0]] at hk
  have : (1 : ℤ) = 2 * k := mod_cast hk; omega
end TypeBC
/-! ### 4. Domain-Authentic Nontrivial Witnesses -/
section Witnesses
/-- For `n ≥ 1` (`[NeZero n]`), `{v : Fin n → ℚ // IsBCRoot n v}` is `Nontrivial`. -/
instance instNontrivialBcRootSubtype (n : ℕ) [NeZero n] : Nontrivial {v // IsBCRoot n v} :=
  ⟨⟨_, isBCRoot_single_one ⟨0, NeZero.pos n⟩⟩, ⟨_, isBCRoot_single_two ⟨0, NeZero.pos n⟩⟩,
   fun h ↦ by have := congrFun (congrArg Subtype.val h) ⟨0, NeZero.pos n⟩; norm_num at this⟩

/-- Positive and negative witnesses for `IsBCRoot` on `Fin n → ℚ` (`n ≥ 1`). -/
theorem exists_isBCRoot_and_not_isBCRoot (n : ℕ) [NeZero n] :
    Nontrivial (Fin n → ℚ) ∧ (∃ v, IsBCRoot n v) ∧ (∃ v, ¬ IsBCRoot n v) :=
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩; ⟨inferInstance,
    ⟨_, isBCRoot_single_one ⟨0, NeZero.pos n⟩⟩,
    ⟨0, fun h ↦ by have := dotProduct_pos_of_isBCRoot h; simp at this⟩⟩

/-- Nontrivial positive and negative witnesses for divisibility and multipliability on `BC_n`. -/
theorem exists_divisible_indivisible_multipliable_unmultipliable_bcRootPairing (n : ℕ) [NeZero n] :
    Nontrivial {v : Fin n → ℚ // IsBCRoot n v} ∧
      (∃ v, (bcRootPairing n).IsDivisibleRoot v) ∧ (∃ v, ¬ (bcRootPairing n).IsDivisibleRoot v) ∧
      (∃ v, (bcRootPairing n).IsIndivisibleRoot v) ∧
      (∃ v, ¬ (bcRootPairing n).IsIndivisibleRoot v) ∧
      (∃ v, (bcRootPairing n).IsMultipliableRoot v) ∧
      (∃ v, ¬ (bcRootPairing n).IsMultipliableRoot v) ∧
      (∃ v, (bcRootPairing n).IsUnmultipliableRoot v) ∧
      (∃ v, ¬ (bcRootPairing n).IsUnmultipliableRoot v) := by
  let v1 : {v // IsBCRoot n v} := ⟨Pi.single ⟨0, NeZero.pos n⟩ 1, isBCRoot_single_one _⟩
  let v2 : {v // IsBCRoot n v} := ⟨Pi.single ⟨0, NeZero.pos n⟩ 2, isBCRoot_single_two _⟩
  have hd2 := (isDivisibleRoot_bcRootPairing_iff v2).mpr (by simp [v2]; norm_num)
  have hi1 := (isIndivisibleRoot_bcRootPairing_iff v1).mpr (.inl (by simp [v1]))
  have hm1 := (isMultipliableRoot_bcRootPairing_iff v1).mpr (by simp [v1])
  have hu2 := (isUnmultipliableRoot_bcRootPairing_iff v2).mpr (.inr (by simp [v2]; norm_num))
  exact ⟨inferInstance, ⟨v2, hd2⟩, ⟨v1, hi1⟩, ⟨v1, hi1⟩,
    ⟨v2, (not_isIndivisibleRoot_iff _).mpr hd2⟩, ⟨v1, hm1⟩, ⟨v2, hu2⟩, ⟨v2, hu2⟩,
    ⟨v1, (not_isUnmultipliableRoot_iff _).mpr hm1⟩⟩
end Witnesses
end RootPairing
