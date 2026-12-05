module

public import PaperLib.LinearAlgebra.RootSystem.Subsystem
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import Mathlib.Data.ZMod.Defs

import PaperLib.LinearAlgebra.RootSystem.Prod

/-!
# Levi Characteristic Vectors, Canonical Dominant Representatives, and Classical Closed Subsystems

Constructs Levi characteristic vectors separating `P.leviSet J` from roots outside it, defines the
canonical Weyl-chamber projection `RootPairing.dominantRep` onto `P.dominantChamber b` with orbit,
translation, and scaling equivariance, and develops the classical root subsets `Dₙ`, `Bₙ`, `Cₙ` in
`Fin n → R` with sharp closure laws, orthogonality obstructions, exact cardinalities, and witnesses.

## Main declarations
* Levi vectors: `root'_eq_zero_of_mem_leviSet`, `Base.IsLeviCharacteristic` (and sign `iff` API),
  `Base.exists_leviCharacteristic`, `Base.exists_leviCharacteristic_empty`,
  `Base.exists_leviCharacteristic_coroot`, `Base.exists_leviCharacteristic_coroot_flip`.
* Weyl projection: `forall_weylGroup_smul_eq_self_iff_forall_coroot'_eq_zero`, `dominantRep`
  (orbit, chamber, invariance, idempotence, Weyl-fixed translation, nonneg scaling, regularity).
* Classical subsets: `IsClosedRootSubset`, `isClosedRootSubset_image_iff_isAddClosed`, `rootsD`,
  `shortRootsB`, `longRootsC`, `rootsB`, `rootsC`, `signedPairSumSet`, disjointness, negation
  symmetry, sharp closure `iff` laws, orthogonality obstruction, `ncard_*` cardinalities.
* Witnesses: `exists_isLeviCharacteristic_and_not_a2`,
  `exists_nontrivial_dominantRep_translation_witness`, `classical_root_subsets_witnesses`.
-/

@[expose] public section
open Function Set Submodule

namespace RootPairing

/-! ### 1. Levi Characteristic Vectors -/
theorem root'_eq_zero_of_mem_leviSet {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {J : Set ι} {x : N}
    (hx : ∀ i ∈ J, P.root' i x = 0) {j : ι} (hj : j ∈ P.leviSet J) : P.root' j x = 0 := by
  suffices ∀ y ∈ span ℤ (P.root '' J), P.toLinearMap y x = 0 from this _ (P.mem_leviSet_iff.mp hj)
  intro y hy; induction hy using Submodule.span_induction with
  | mem _ hz => rcases hz with ⟨i, hi, rfl⟩; exact hx i hi
  | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ hy => simp [hy]

namespace Base
section LeviCharDef
variable {ι R M N : Type*} [CommRing R] [Preorder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
/-- A coweight `x : N` is a **Levi characteristic vector** for `J ⊆ b.support` if simple roots
in `J` vanish on `x` and simple roots outside `J` are strictly positive on `x`. -/
def IsLeviCharacteristic (J : Set ι) (x : N) : Prop :=
  (∀ i ∈ b.support, i ∈ J → P.root' i x = 0) ∧ (∀ i ∈ b.support, i ∉ J → 0 < P.root' i x)

@[simp, grind =] theorem isLeviCharacteristic_iff {J : Set ι} {x : N} :
    b.IsLeviCharacteristic J x ↔ (∀ i ∈ b.support, i ∈ J → P.root' i x = 0) ∧
      (∀ i ∈ b.support, i ∉ J → 0 < P.root' i x) := Iff.rfl

theorem isLeviCharacteristic_empty_iff {x : N} :
    b.IsLeviCharacteristic ∅ x ↔ ∀ i ∈ b.support, 0 < P.root' i x := by simp

theorem isLeviCharacteristic_support_iff {x : N} :
    b.IsLeviCharacteristic b.support x ↔ ∀ i ∈ b.support, P.root' i x = 0 :=
  ⟨fun h i hi ↦ h.1 i hi hi, fun h ↦ ⟨fun i hi _ ↦ h i hi, fun _ hi hni ↦ (hni hi).elim⟩⟩

theorem IsLeviCharacteristic.root'_nonneg_of_mem_support {b : P.Base} {J : Set ι} {x : N}
    (hx : b.IsLeviCharacteristic J x) {i : ι} (hi : i ∈ b.support) : 0 ≤ P.root' i x := by
  by_cases hiJ : i ∈ J <;> [exact (hx.1 i hi hiJ).ge; exact (hx.2 i hi hiJ).le]
end LeviCharDef

section LeviCharSign
variable {ι R M N : Type*} [CommRing R] [CharZero R] [PartialOrder R] [IsOrderedAddMonoid R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} {b : P.Base} {J : Set ι} {x : N}
theorem IsLeviCharacteristic.root'_nonneg_of_isPos (hx : b.IsLeviCharacteristic J x)
    {j : ι} (hj : b.IsPos j) : 0 ≤ P.root' j x := by
  obtain ⟨f, -, hf⟩ :=
    TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b j).mpr hj)
  simp only [root', hf, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_nonneg fun i hi ↦ nsmul_nonneg (hx.root'_nonneg_of_mem_support hi) _

theorem IsLeviCharacteristic.root'_nonpos_of_not_isPos (hx : b.IsLeviCharacteristic J x)
    {j : ι} (hj : ¬ b.IsPos j) : P.root' j x ≤ 0 := by
  let := P.indexNeg
  simpa [root', root_neg_index] using hx.root'_nonneg_of_isPos ((Base.IsPos.neg_iff_not b j).mpr hj)

theorem IsLeviCharacteristic.root'_pos_of_isPos_of_notMem_leviSet
    (hx : b.IsLeviCharacteristic J x) {j : ι} (hj : b.IsPos j) (hjJ : j ∉ P.leviSet J) :
    0 < P.root' j x := by
  obtain ⟨f, -, hf⟩ :=
    TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b j).mpr hj)
  obtain ⟨k, hk, hkJ, hfk⟩ : ∃ k ∈ b.support, k ∉ J ∧ f k ≠ 0 := by
    by_contra! hall; refine hjJ (P.mem_leviSet_iff.mpr (hf ▸ sum_mem fun i hi ↦ ?_))
    by_cases hiJ : i ∈ J
    · exact natCast_zsmul (P.root i) (f i) ▸
        zsmul_mem (subset_span (mem_image_of_mem P.root hiJ)) (f i : ℤ)
    · simp [hall i hi hiJ]
  simp only [root', hf, map_sum, map_nsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_pos' (fun i hi ↦ nsmul_nonneg (hx.root'_nonneg_of_mem_support hi) _)
    ⟨k, hk, nsmul_pos (hx.2 k hk hkJ) hfk⟩

theorem IsLeviCharacteristic.root'_neg_of_not_isPos_of_notMem_leviSet
    (hx : b.IsLeviCharacteristic J x) {j : ι} (hj : ¬ b.IsPos j) (hjJ : j ∉ P.leviSet J) :
    P.root' j x < 0 := by
  let := P.indexNeg
  have hnot : -j ∉ P.leviSet J := fun hmem ↦ by
    have hs := (P.isSymmetricSet_iff.mp (P.isSymmetricSet_leviSet J)) hmem
    rw [← P.indexNeg_neg] at hs; exact hjJ (by simpa using hs)
  simpa [root', root_neg_index] using
    hx.root'_pos_of_isPos_of_notMem_leviSet ((Base.IsPos.neg_iff_not b j).mpr hj) hnot

theorem IsLeviCharacteristic.root'_eq_zero_iff_mem_leviSet (hJ : J ⊆ (b.support : Set ι))
    (hx : b.IsLeviCharacteristic J x) (j : ι) : P.root' j x = 0 ↔ j ∈ P.leviSet J := by
  refine ⟨fun h0 ↦ by_contra fun hjJ ↦ ?_,
    fun hj ↦ P.root'_eq_zero_of_mem_leviSet (fun i hi ↦ hx.1 i (hJ hi) hi) hj⟩
  by_cases hj : b.IsPos j <;>
    [exact (hx.root'_pos_of_isPos_of_notMem_leviSet hj hjJ).ne' h0;
     exact (hx.root'_neg_of_not_isPos_of_notMem_leviSet hj hjJ).ne h0]

theorem IsLeviCharacteristic.root'_pos_iff (hJ : J ⊆ (b.support : Set ι))
    (hx : b.IsLeviCharacteristic J x) (j : ι) : 0 < P.root' j x ↔ b.IsPos j ∧ j ∉ P.leviSet J :=
  ⟨fun hp ↦ ⟨by_contra fun hn ↦ hp.not_ge (hx.root'_nonpos_of_not_isPos hn),
      fun hjJ ↦ hp.ne' ((hx.root'_eq_zero_iff_mem_leviSet hJ j).mpr hjJ)⟩,
   fun ⟨hj, hjJ⟩ ↦ hx.root'_pos_of_isPos_of_notMem_leviSet hj hjJ⟩

theorem IsLeviCharacteristic.root'_neg_iff (hJ : J ⊆ (b.support : Set ι))
    (hx : b.IsLeviCharacteristic J x) (j : ι) : P.root' j x < 0 ↔ ¬ b.IsPos j ∧ j ∉ P.leviSet J :=
  ⟨fun hn ↦ ⟨fun hp ↦ hn.not_ge (hx.root'_nonneg_of_isPos hp),
      fun hjJ ↦ hn.ne ((hx.root'_eq_zero_iff_mem_leviSet hJ j).mpr hjJ)⟩,
   fun ⟨hj, hjJ⟩ ↦ hx.root'_neg_of_not_isPos_of_notMem_leviSet hj hjJ⟩

theorem IsLeviCharacteristic.root'_nonneg_iff (hJ : J ⊆ (b.support : Set ι))
    (hx : b.IsLeviCharacteristic J x) (j : ι) : 0 ≤ P.root' j x ↔ b.IsPos j ∨ j ∈ P.leviSet J :=
  ⟨fun hnn ↦ by_contra fun h ↦ by
      push Not at h; exact (hx.root'_neg_of_not_isPos_of_notMem_leviSet h.1 h.2).not_ge hnn,
   fun h ↦ h.elim hx.root'_nonneg_of_isPos fun hj ↦
      ((hx.root'_eq_zero_iff_mem_leviSet hJ j).mpr hj).ge⟩

theorem IsLeviCharacteristic.root'_nonpos_iff (hJ : J ⊆ (b.support : Set ι))
    (hx : b.IsLeviCharacteristic J x) (j : ι) : P.root' j x ≤ 0 ↔ ¬ b.IsPos j ∨ j ∈ P.leviSet J :=
  ⟨fun hnp ↦ by_contra fun h ↦ by
      push Not at h; exact (hx.root'_pos_of_isPos_of_notMem_leviSet h.1 h.2).not_ge hnp,
   fun h ↦ h.elim hx.root'_nonpos_of_not_isPos fun hj ↦
      ((hx.root'_eq_zero_iff_mem_leviSet hJ j).mpr hj).le⟩

theorem IsLeviCharacteristic.root'_ne_zero_of_empty (hx : b.IsLeviCharacteristic ∅ x) (j : ι) :
    P.root' j x ≠ 0 := by
  have : NeZero (2 : R) := ⟨by norm_num⟩
  simp [hx.root'_eq_zero_iff_mem_leviSet (empty_subset _) j, P.leviSet_empty]

theorem IsLeviCharacteristic.root'_eq_zero_of_support
    (hx : b.IsLeviCharacteristic b.support x) (j : ι) : P.root' j x = 0 :=
  (hx.root'_eq_zero_iff_mem_leviSet Subset.rfl j).mpr (by rw [b.leviSet_support]; exact mem_univ j)
end LeviCharSign

section LeviCharExists
variable {ι R M N : Type*} [Field R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base)
/-- Existence of a Levi characteristic coweight: `0` on `J`, `1` on `b.support \ J`, vanishing
precisely on `P.leviSet J`. -/
theorem exists_leviCharacteristic {J : Set ι} (hJ : J ⊆ (b.support : Set ι)) :
    ∃ x : N, (∀ i ∈ b.support, i ∈ J → P.root' i x = 0) ∧
      (∀ i ∈ b.support, i ∉ J → P.root' i x = 1) ∧
      (∀ j : ι, P.root' j x = 0 ↔ j ∈ P.leviSet J) := by
  classical
  obtain ⟨x, hx⟩ := b.exists_forall_root'_eq fun i ↦ if i ∈ J then (0 : R) else 1
  have h0 : ∀ i ∈ b.support, i ∈ J → P.root' i x = 0 := fun i hi hiJ ↦ by simp [hx i hi, hiJ]
  have h1 : ∀ i ∈ b.support, i ∉ J → P.root' i x = 1 := fun i hi hiJ ↦ by simp [hx i hi, hiJ]
  exact ⟨x, h0, h1, IsLeviCharacteristic.root'_eq_zero_iff_mem_leviSet hJ
    ⟨h0, fun i hi hiJ ↦ by rw [h1 i hi hiJ]; exact zero_lt_one⟩⟩

theorem exists_leviCharacteristic_empty :
    ∃ x : N, (∀ i ∈ b.support, P.root' i x = 1) ∧ ∀ j : ι, P.root' j x ≠ 0 := by
  obtain ⟨x, -, h1, h0⟩ := b.exists_leviCharacteristic (empty_subset _)
  have : NeZero (2 : R) := ⟨by norm_num⟩
  exact ⟨x, fun i hi ↦ h1 i hi (notMem_empty i), fun j ↦ by simp [h0 j, P.leviSet_empty]⟩

theorem exists_leviCharacteristic_coroot_flip {J : Set ι} (hJ : J ⊆ (b.support : Set ι)) :
    ∃ x : M, (∀ i ∈ b.support, i ∈ J → P.coroot' i x = 0) ∧
      (∀ i ∈ b.support, i ∉ J → P.coroot' i x = 1) ∧
      (∀ j : ι, P.coroot' j x = 0 ↔ j ∈ P.flip.leviSet J) := b.flip.exists_leviCharacteristic hJ

/-- Dual Levi characteristic weight on `M`: dominant, `0` on `J`, `1` on `b.support \ J`, and
vanishing precisely on `P.leviSet J` when `P` is finite crystallographic. -/
theorem exists_leviCharacteristic_coroot [Finite ι] [P.IsCrystallographic]
    {J : Set ι} (hJ : J ⊆ (b.support : Set ι)) :
    ∃ x : M, x ∈ P.dominantChamber b ∧ (∀ i ∈ b.support, i ∈ J → P.coroot' i x = 0) ∧
      (∀ i ∈ b.support, i ∉ J → P.coroot' i x = 1) ∧
      (∀ j : ι, P.coroot' j x = 0 ↔ j ∈ P.leviSet J) := by
  obtain ⟨x, h0, h1, hiff⟩ := b.exists_leviCharacteristic_coroot_flip hJ
  refine ⟨x, (P.mem_dominantChamber b x).mpr fun i hi ↦ ?_, h0, h1, fun j ↦
    (hiff j).trans (P.flip.mem_leviSet_iff.trans (b.coroot_mem_span_int_iff_mem_leviSet hJ))⟩
  by_cases hiJ : i ∈ J <;> [exact (h0 i hi hiJ).ge; exact (h1 i hi hiJ).symm ▸ zero_le_one]
end LeviCharExists
end Base

/-! ### 2. Canonical Weyl-Chamber Projection (`dominantRep`) -/
theorem forall_weylGroup_smul_eq_self_iff_forall_coroot'_eq_zero {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    (b : P.Base) {z : M} : (∀ w : P.weylGroup, w • z = z) ↔ ∀ i ∈ b.support, P.coroot' i z = 0 := by
  refine ⟨fun hfix i hi ↦ ?_, fun hz w ↦ TauCeti.smul_eq_self_of_forall_coroot'_eq_zero b hz w⟩
  have h := hfix (weylGroup.ofIdx P i)
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, sub_eq_self] at h
  exact b.linearIndepOn_root.smul_left_injective ⟨i, hi⟩ (by simpa using h)

section DominantRep
variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]
  [Finite P.weylGroup] (b : P.Base)
/-- The canonical dominant representative of `x : M` relative to `b`: the unique element of
`MulAction.orbit P.weylGroup x ∩ P.dominantChamber b`. -/
noncomputable def dominantRep (x : M) : M :=
  (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose

theorem dominantRep_def (x : M) : P.dominantRep b x =
    (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose := rfl

theorem dominantRep_mem_orbit (x : M) : P.dominantRep b x ∈ MulAction.orbit P.weylGroup x :=
  (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose_spec.1.1

theorem exists_smul_eq_dominantRep (x : M) : ∃ w : P.weylGroup, w • x = P.dominantRep b x :=
  MulAction.mem_orbit_iff.mp (P.dominantRep_mem_orbit b x)

theorem dominantRep_mem_dominantChamber (x : M) : P.dominantRep b x ∈ P.dominantChamber b :=
  (TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup P b x).choose_spec.1.2

theorem dominantRep_eq_of_mem_orbit_of_mem_dominantChamber {x y : M}
    (hy_orb : y ∈ MulAction.orbit P.weylGroup x) (hy_dom : y ∈ P.dominantChamber b) :
    P.dominantRep b x = y :=
  ((TauCeti.existsUnique_mem_orbit_inter_dominantChamber_of_finite_weylGroup
    P b x).choose_spec.2 y ⟨hy_orb, hy_dom⟩).symm

theorem dominantRep_eq_self_of_mem_dominantChamber {x : M} (hx : x ∈ P.dominantChamber b) :
    P.dominantRep b x = x :=
  P.dominantRep_eq_of_mem_orbit_of_mem_dominantChamber b (MulAction.mem_orbit_self x) hx

theorem dominantRep_eq_self_iff {x : M} : P.dominantRep b x = x ↔ x ∈ P.dominantChamber b :=
  ⟨fun h ↦ h ▸ P.dominantRep_mem_dominantChamber b x,
   P.dominantRep_eq_self_of_mem_dominantChamber b⟩

@[simp] theorem dominantRep_zero : P.dominantRep b 0 = 0 :=
  P.dominantRep_eq_self_of_mem_dominantChamber b (P.zero_mem_dominantChamber b)

@[simp] theorem dominantRep_smul (w : P.weylGroup) (x : M) :
    P.dominantRep b (w • x) = P.dominantRep b x := by
  obtain ⟨u, hu⟩ := P.exists_smul_eq_dominantRep b x
  exact P.dominantRep_eq_of_mem_orbit_of_mem_dominantChamber b
    (MulAction.mem_orbit_iff.mpr ⟨u * w⁻¹, by rw [mul_smul, inv_smul_smul, hu]⟩)
    (P.dominantRep_mem_dominantChamber b x)

theorem dominantRep_eq_iff_mem_orbit {x y : M} :
    P.dominantRep b x = P.dominantRep b y ↔ x ∈ MulAction.orbit P.weylGroup y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ by
    obtain ⟨w, hw⟩ := MulAction.mem_orbit_iff.mp hxy; rw [← hw, P.dominantRep_smul]⟩
  obtain ⟨u, hu⟩ := P.exists_smul_eq_dominantRep b x
  obtain ⟨v, hv⟩ := P.exists_smul_eq_dominantRep b y
  exact MulAction.mem_orbit_iff.mpr ⟨u⁻¹ * v, by rw [mul_smul, hv, ← h, ← hu, inv_smul_smul]⟩

@[simp] theorem dominantRep_idempotent (x : M) :
    P.dominantRep b (P.dominantRep b x) = P.dominantRep b x :=
  P.dominantRep_eq_self_of_mem_dominantChamber b (P.dominantRep_mem_dominantChamber b x)

/-- Weyl-fixed translation equivariance: shifting by a weight killed by all simple coroots
commutes with `dominantRep`. -/
theorem dominantRep_add_of_forall_coroot'_eq_zero {z : M}
    (hz : ∀ i ∈ b.support, P.coroot' i z = 0) (x : M) :
    P.dominantRep b (z + x) = z + P.dominantRep b x := by
  obtain ⟨w, hw⟩ := P.exists_smul_eq_dominantRep b x
  refine P.dominantRep_eq_of_mem_orbit_of_mem_dominantChamber b
    (MulAction.mem_orbit_iff.mpr ⟨w, by
      rw [smul_add, TauCeti.smul_eq_self_of_forall_coroot'_eq_zero b hz w, hw]⟩)
    ((P.mem_dominantChamber b _).mpr fun i hi ↦ ?_)
  rw [map_add, hz i hi, zero_add]
  exact (P.mem_dominantChamber b _).mp (P.dominantRep_mem_dominantChamber b x) i hi

theorem dominantRep_add_right_of_forall_coroot'_eq_zero {z : M}
    (hz : ∀ i ∈ b.support, P.coroot' i z = 0) (x : M) :
    P.dominantRep b (x + z) = P.dominantRep b x + z := by
  rw [add_comm x z, P.dominantRep_add_of_forall_coroot'_eq_zero b hz x, add_comm]

theorem dominantRep_add_of_weylFixed {z : M} (hz : ∀ w : P.weylGroup, w • z = z) (x : M) :
    P.dominantRep b (z + x) = z + P.dominantRep b x :=
  P.dominantRep_add_of_forall_coroot'_eq_zero b
    ((P.forall_weylGroup_smul_eq_self_iff_forall_coroot'_eq_zero b).mp hz) x

theorem dominantRep_smul_of_nonneg {c : R} (hc : 0 ≤ c) (x : M) :
    P.dominantRep b (c • x) = c • P.dominantRep b x := by
  obtain ⟨w, hw⟩ := P.exists_smul_eq_dominantRep b x
  exact P.dominantRep_eq_of_mem_orbit_of_mem_dominantChamber b
    (MulAction.mem_orbit_iff.mpr ⟨w, by rw [smul_comm, hw]⟩)
    (P.smul_mem_dominantChamber b hc (P.dominantRep_mem_dominantChamber b x))

theorem isRegularWeight_dominantRep_iff (x : M) :
    P.IsRegularWeight (P.dominantRep b x) ↔ P.IsRegularWeight x := by
  obtain ⟨w, hw⟩ := P.exists_smul_eq_dominantRep b x; rw [← hw, P.isRegularWeight_smul]

theorem dominantRep_mem_openDominantChamber_iff (x : M) :
    P.dominantRep b x ∈ P.openDominantChamber b ↔ P.IsRegularWeight x :=
  ⟨fun h ↦ (P.isRegularWeight_dominantRep_iff b x).mp
      (P.isRegularWeight_of_mem_openDominantChamber b h),
   fun h ↦ P.mem_openDominantChamber_of_isRegularWeight b
      (P.dominantRep_mem_dominantChamber b x) ((P.isRegularWeight_dominantRep_iff b x).mpr h)⟩
end DominantRep

/-! ### 3. Additively Closed Root Subsets and Classical Types `Dₙ`, `Bₙ`, `Cₙ` -/
section ClosedRootSubset
variable {E : Type*} [Add E]
/-- A subset `Ψ ⊆ Φ` of an additive magma `E` is **additively closed inside `Φ`** if `Ψ ⊆ Φ` and
whenever `α, β ∈ Ψ` satisfy `α + β ∈ Φ`, one has `α + β ∈ Ψ`. -/
def IsClosedRootSubset (Φ Ψ : Set E) : Prop :=
  Ψ ⊆ Φ ∧ ∀ α ∈ Ψ, ∀ β ∈ Ψ, α + β ∈ Φ → α + β ∈ Ψ

@[simp, grind =] theorem isClosedRootSubset_iff {Φ Ψ : Set E} :
    IsClosedRootSubset Φ Ψ ↔ Ψ ⊆ Φ ∧ ∀ α ∈ Ψ, ∀ β ∈ Ψ, α + β ∈ Φ → α + β ∈ Ψ := Iff.rfl

theorem isClosedRootSubset_empty (Φ : Set E) : IsClosedRootSubset Φ ∅ :=
  ⟨empty_subset Φ, by simp⟩

theorem isClosedRootSubset_self (Φ : Set E) : IsClosedRootSubset Φ Φ :=
  ⟨Subset.rfl, fun _ _ _ _ h ↦ h⟩

theorem IsClosedRootSubset.subset {Φ Ψ : Set E} (h : IsClosedRootSubset Φ Ψ) : Ψ ⊆ Φ := h.1

theorem IsClosedRootSubset.inter {Φ Ψ₁ Ψ₂ : Set E}
    (h₁ : IsClosedRootSubset Φ Ψ₁) (h₂ : IsClosedRootSubset Φ Ψ₂) :
    IsClosedRootSubset Φ (Ψ₁ ∩ Ψ₂) :=
  ⟨inter_subset_left.trans h₁.1, fun α ⟨hα₁, hα₂⟩ β ⟨hβ₁, hβ₂⟩ hsum ↦
    ⟨h₁.2 α hα₁ β hβ₁ hsum, h₂.2 α hα₂ β hβ₂ hsum⟩⟩

theorem isClosedRootSubset_image_iff_isAddClosed {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) (Ψ : Set ι) :
    IsClosedRootSubset (range P.root) (P.root '' Ψ) ↔ P.IsAddClosed Ψ := by
  refine ⟨fun ⟨_, hcl⟩ ↦ P.isAddClosed_iff.mpr fun i hi j hj k hk ↦ ?_,
    fun hAdd ↦ ⟨image_subset_range P.root Ψ, ?_⟩⟩
  · obtain ⟨l, hl, hle⟩ := hcl _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ⟨k, hk⟩
    exact P.root.injective (hk.trans hle.symm) ▸ hl
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ⟨k, hk⟩
    exact ⟨k, (P.isAddClosed_iff.mp hAdd) hi hj hk, hk⟩
end ClosedRootSubset

section ClassicalDefs
variable (n : ℕ) (R : Type*) [Ring R]
/-- Classical type `Dₙ` root vectors in `Fin n → R`: `{± eₛ ± eₜ | s ≠ t}`. -/
def rootsD : Set (Fin n → R) := {v | ∃ s t : Fin n, s ≠ t ∧ ∃ ε₁ ε₂ : R,
  (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ v = Pi.single s ε₁ + Pi.single t ε₂}

/-- Short root vectors of type `Bₙ` in `Fin n → R`: `{± eₛ | s : Fin n}`. -/
def shortRootsB : Set (Fin n → R) :=
  {v | ∃ s : Fin n, ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ v = Pi.single s ε}

/-- Long root vectors of type `Cₙ` in `Fin n → R`: `{± 2 • eₛ | s : Fin n}`. -/
def longRootsC : Set (Fin n → R) :=
  {v | ∃ s : Fin n, ∃ ε : R, (ε = 2 ∨ ε = -2) ∧ v = Pi.single s ε}

/-- Classical type `Bₙ` root vectors in `Fin n → R`: `rootsD n R ∪ shortRootsB n R`. -/
def rootsB : Set (Fin n → R) := rootsD n R ∪ shortRootsB n R

/-- Classical type `Cₙ` root vectors in `Fin n → R`: `rootsD n R ∪ longRootsC n R`. -/
def rootsC : Set (Fin n → R) := rootsD n R ∪ longRootsC n R

/-- Naive signed-pair set `{± eₛ ± eₜ | s, t : Fin n}` omitting `s ≠ t` from `rootsD n R`. -/
def signedPairSumSet : Set (Fin n → R) := {v | ∃ s t : Fin n, ∃ ε₁ ε₂ : R,
  (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ v = Pi.single s ε₁ + Pi.single t ε₂}

theorem rootsB_def : rootsB n R = rootsD n R ∪ shortRootsB n R := rfl

theorem rootsC_def : rootsC n R = rootsD n R ∪ longRootsC n R := rfl

theorem rootsD_subset_rootsB : rootsD n R ⊆ rootsB n R := subset_union_left

theorem shortRootsB_subset_rootsB : shortRootsB n R ⊆ rootsB n R := subset_union_right

theorem rootsD_subset_rootsC : rootsD n R ⊆ rootsC n R := subset_union_left

theorem longRootsC_subset_rootsC : longRootsC n R ⊆ rootsC n R := subset_union_right
end ClassicalDefs

section ClassicalSets
variable {R : Type*} [Ring R]
@[simp, grind =] theorem mem_rootsD_iff {n : ℕ} {v : Fin n → R} :
    v ∈ rootsD n R ↔ ∃ s t : Fin n, s ≠ t ∧ ∃ ε₁ ε₂ : R,
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ v = Pi.single s ε₁ + Pi.single t ε₂ := Iff.rfl

@[simp, grind =] theorem mem_shortRootsB_iff {n : ℕ} {v : Fin n → R} :
    v ∈ shortRootsB n R ↔ ∃ s : Fin n, ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ v = Pi.single s ε := Iff.rfl

@[simp, grind =] theorem mem_longRootsC_iff {n : ℕ} {v : Fin n → R} :
    v ∈ longRootsC n R ↔ ∃ s : Fin n, ∃ ε : R, (ε = 2 ∨ ε = -2) ∧ v = Pi.single s ε := Iff.rfl

@[simp, grind =] theorem mem_rootsB_iff {n : ℕ} {v : Fin n → R} :
    v ∈ rootsB n R ↔ v ∈ rootsD n R ∨ v ∈ shortRootsB n R := Iff.rfl

@[simp, grind =] theorem mem_rootsC_iff {n : ℕ} {v : Fin n → R} :
    v ∈ rootsC n R ↔ v ∈ rootsD n R ∨ v ∈ longRootsC n R := Iff.rfl

@[simp, grind =] theorem mem_signedPairSumSet_iff {n : ℕ} {v : Fin n → R} :
    v ∈ signedPairSumSet n R ↔ ∃ s t : Fin n, ∃ ε₁ ε₂ : R,
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧ v = Pi.single s ε₁ + Pi.single t ε₂ := Iff.rfl

theorem rootsD_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) : rootsD n R = ∅ := by
  ext v; simp only [mem_rootsD_iff, mem_empty_iff_false, iff_false]
  rintro ⟨s, t, hst, -⟩; exact hst (Fin.ext (by omega))

@[simp] theorem rootsD_zero : rootsD 0 R = ∅ := rootsD_eq_empty_of_le_one (by decide)

@[simp] theorem rootsD_one : rootsD 1 R = ∅ := rootsD_eq_empty_of_le_one le_rfl

@[simp] theorem shortRootsB_zero : shortRootsB 0 R = ∅ := by ext; simp

@[simp] theorem longRootsC_zero : longRootsC 0 R = ∅ := by ext; simp

@[simp] theorem rootsB_zero : rootsB 0 R = ∅ := by simp [rootsB]

@[simp] theorem rootsC_zero : rootsC 0 R = ∅ := by simp [rootsC]

@[simp] theorem signedPairSumSet_zero : signedPairSumSet 0 R = ∅ := by ext; simp

private lemma single_add_same {n : ℕ} (s : Fin n) (a b : R) :
    (Pi.single s a : Fin n → R) + Pi.single s b = Pi.single s (a + b) := by
  ext i; by_cases h : i = s <;> simp [h]

private lemma neg_one_add_neg_one : (-1 : R) + (-1 : R) = -2 := by
  rw [← neg_add, one_add_one_eq_two]

theorem signedPairSumSet_eq_rootsC_union_zero {n : ℕ} (hn : 0 < n) :
    signedPairSumSet n R = rootsC n R ∪ {0} := by
  ext v; refine ⟨?_, ?_⟩
  · rintro ⟨s, t, ε₁, ε₂, hε₁, hε₂, rfl⟩; by_cases hst : s = t
    · subst hst; rw [single_add_same]; rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
      exacts [.inl (.inr ⟨s, 2, .inl rfl, by rw [one_add_one_eq_two]⟩), .inr (by simp),
        .inr (by simp), .inl (.inr ⟨s, -2, .inr rfl, by rw [neg_one_add_neg_one]⟩)]
    · exact .inl (.inl ⟨s, t, hst, ε₁, ε₂, hε₁, hε₂, rfl⟩)
  · rintro ((⟨s, t, -, ε₁, ε₂, hε₁, hε₂, rfl⟩ | ⟨s, _, rfl | rfl, rfl⟩) | rfl)
    exacts [⟨s, t, ε₁, ε₂, hε₁, hε₂, rfl⟩,
      ⟨s, s, 1, 1, .inl rfl, .inl rfl, by rw [single_add_same, one_add_one_eq_two]⟩,
      ⟨s, s, -1, -1, .inr rfl, .inr rfl, by rw [single_add_same, neg_one_add_neg_one]⟩,
      ⟨⟨0, hn⟩, ⟨0, hn⟩, 1, -1, .inl rfl, .inr rfl, by rw [single_add_same]; simp⟩]

theorem zero_mem_signedPairSumSet_iff {n : ℕ} :
    (0 : Fin n → R) ∈ signedPairSumSet n R ↔ 0 < n := by
  cases n with | zero => simp | succ m => simp [signedPairSumSet_eq_rootsC_union_zero m.succ_pos]

/-! #### Symmetry under negation -/
private lemma neg_mem_iff_of {n : ℕ} (S : Set (Fin n → R)) (h : ∀ v ∈ S, -v ∈ S) {v : Fin n → R} :
    -v ∈ S ↔ v ∈ S := ⟨fun hv ↦ neg_neg v ▸ h _ hv, h v⟩

theorem neg_mem_rootsD_iff {n : ℕ} {v : Fin n → R} : -v ∈ rootsD n R ↔ v ∈ rootsD n R :=
  neg_mem_iff_of (rootsD n R) fun _ ⟨s, t, hst, ε₁, ε₂, hε₁, hε₂, hv⟩ ↦
    ⟨s, t, hst, -ε₁, -ε₂, by rcases hε₁ with rfl | rfl <;> simp,
      by rcases hε₂ with rfl | rfl <;> simp,
      by rw [hv, Pi.single_neg, Pi.single_neg, neg_add_rev, add_comm]⟩

private lemma neg_mem_single {n : ℕ} {a : R} (S : Set (Fin n → R))
    (hS : ∀ v, v ∈ S ↔ ∃ s : Fin n, ∃ ε : R, (ε = a ∨ ε = -a) ∧ v = Pi.single s ε)
    {v : Fin n → R} : -v ∈ S ↔ v ∈ S := neg_mem_iff_of S fun w hw ↦ by
  rcases (hS w).mp hw with ⟨s, ε, hε, rfl⟩
  exact (hS _).mpr ⟨s, -ε, by rcases hε with rfl | rfl <;> simp, by rw [Pi.single_neg]⟩

theorem neg_mem_shortRootsB_iff {n : ℕ} {v : Fin n → R} :
    -v ∈ shortRootsB n R ↔ v ∈ shortRootsB n R := neg_mem_single _ fun _ ↦ mem_shortRootsB_iff

theorem neg_mem_longRootsC_iff {n : ℕ} {v : Fin n → R} :
    -v ∈ longRootsC n R ↔ v ∈ longRootsC n R := neg_mem_single _ fun _ ↦ mem_longRootsC_iff

theorem neg_mem_rootsB_iff {n : ℕ} {v : Fin n → R} : -v ∈ rootsB n R ↔ v ∈ rootsB n R := by
  rw [mem_rootsB_iff, mem_rootsB_iff, neg_mem_rootsD_iff, neg_mem_shortRootsB_iff]

theorem neg_mem_rootsC_iff {n : ℕ} {v : Fin n → R} : -v ∈ rootsC n R ↔ v ∈ rootsC n R := by
  rw [mem_rootsC_iff, mem_rootsC_iff, neg_mem_rootsD_iff, neg_mem_longRootsC_iff]

/-! #### Disjointness and sharp additive-closure laws -/
private lemma ne_zero_of_pm_one [Nontrivial R] {ε : R} (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> simp

private lemma single_notMem_rootsD [Nontrivial R] {n : ℕ} (u : Fin n) (a : R) :
    Pi.single u a ∉ rootsD n R := by
  rintro ⟨s, t, hst, ε₁, ε₂, hε₁, hε₂, h⟩; by_cases hsu : s = u
  · have ht := congrFun h t; simp [hsu ▸ hst.symm, hst.symm] at ht
    exact ne_zero_of_pm_one hε₂ ht.symm
  · have hs := congrFun h s; simp [hsu, hst] at hs; exact ne_zero_of_pm_one hε₁ hs.symm

theorem disjoint_rootsD_shortRootsB [Nontrivial R] (n : ℕ) :
    Disjoint (rootsD n R) (shortRootsB n R) :=
  disjoint_left.mpr fun _ hD ⟨u, a, _, hu⟩ ↦ single_notMem_rootsD u a (hu ▸ hD)

theorem disjoint_rootsD_longRootsC [Nontrivial R] (n : ℕ) :
    Disjoint (rootsD n R) (longRootsC n R) :=
  disjoint_left.mpr fun _ hD ⟨u, a, _, hu⟩ ↦ single_notMem_rootsD u a (hu ▸ hD)

theorem rootsB_sdiff_rootsD [Nontrivial R] (n : ℕ) :
    rootsB n R \ rootsD n R = shortRootsB n R := by
  rw [rootsB, union_sdiff_left, (disjoint_rootsD_shortRootsB n).symm.sdiff_eq_left]

theorem rootsC_sdiff_rootsD [Nontrivial R] (n : ℕ) :
    rootsC n R \ rootsD n R = longRootsC n R := by
  rw [rootsC, union_sdiff_left, (disjoint_rootsD_longRootsC n).symm.sdiff_eq_left]

private lemma two_add_one_eq_three : (2 : R) + 1 = 3 := by norm_num

private lemma ne_of_pm_two_eq_pm_one {a b : R} (h3 : (3 : R) ≠ 0)
    (ha : a = 2 ∨ a = -2) (hb : b = 1 ∨ b = -1) : a ≠ b := by
  have h1 : (1 : R) ≠ 0 := fun h ↦
    h3 (by rw [← two_add_one_eq_three, ← one_add_one_eq_two, h]; simp)
  have h21 : (2 : R) ≠ 1 := fun h ↦
    h1 (add_left_cancel (a := (1 : R)) (by rw [one_add_one_eq_two, h, add_zero]))
  intro hab; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [h21 hab, h3 (by rw [← two_add_one_eq_three, hab, neg_add_cancel]),
    h3 (by rw [← two_add_one_eq_three, ← hab, add_neg_cancel]), h21 (neg_inj.mp hab)]

private lemma rootsD_apply_ne_zero_iff [Nontrivial R] {n : ℕ} {s t : Fin n} (hst : s ≠ t)
    {ε₁ ε₂ : R} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (k : Fin n) :
    (Pi.single s ε₁ + Pi.single t ε₂ : Fin n → R) k ≠ 0 ↔ k ∈ ({s, t} : Finset (Fin n)) := by
  by_cases hks : k = s <;> by_cases hkt : k = t
  · exact (hst (hks.symm.trans hkt)).elim
  · subst hks; simp [hst, ne_zero_of_pm_one hε₁]
  · subst hkt; simp [hst.symm, ne_zero_of_pm_one hε₂]
  · simp [hks, hkt]

private lemma rootsD_add_notMem_shortRootsB {n : ℕ} (h3 : (3 : R) ≠ 0)
    {α β : Fin n → R} (hα : α ∈ rootsD n R) (hβ : β ∈ rootsD n R) : α + β ∉ shortRootsB n R := by
  have : Nontrivial R := ⟨⟨3, 0, h3⟩⟩
  rcases hα with ⟨s₁, t₁, hst₁, ε₁, ε₂, hε₁, hε₂, rfl⟩
  rcases hβ with ⟨s₂, t₂, hst₂, η₁, η₂, hη₁, hη₂, rfl⟩; rintro ⟨u, δ, hδ, hsum⟩
  let v₁ : Fin n → R := Pi.single s₁ ε₁ + Pi.single t₁ ε₂
  let v₂ : Fin n → R := Pi.single s₂ η₁ + Pi.single t₂ η₂
  let A : Finset (Fin n) := {s₁, t₁}; let B : Finset (Fin n) := {s₂, t₂}
  have hnz₁ k : v₁ k ≠ 0 ↔ k ∈ A := rootsD_apply_ne_zero_iff hst₁ hε₁ hε₂ k
  have hnz₂ k : v₂ k ≠ 0 ↔ k ∈ B := rootsD_apply_ne_zero_iff hst₂ hη₁ hη₂ k
  have hAB : A.erase u = B.erase u := by
    ext k; simp only [Finset.mem_erase, ← hnz₁ k, ← hnz₂ k]; by_cases hku : k = u
    · simp [hku]
    · have hk : v₁ k + v₂ k = 0 := by have := congrFun hsum k; rwa [Pi.single_eq_of_ne hku] at this
      exact ⟨fun ⟨_, h1⟩ ↦ ⟨hku, fun h2 ↦ h1 (by rwa [h2, add_zero] at hk)⟩,
        fun ⟨_, h2⟩ ↦ ⟨hku, fun h1 ↦ h2 (by rwa [h1, zero_add] at hk)⟩⟩
  have hiff : u ∈ A ↔ u ∈ B := by
    have hc := congrArg Finset.card hAB
    by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;> simp [huA, huB, Finset.card_erase_of_mem,
      Finset.erase_eq_of_notMem, Finset.card_pair hst₁, Finset.card_pair hst₂, A, B] at hc ⊢
  have hu : v₁ u + v₂ u = δ := by have := congrFun hsum u; rwa [Pi.single_eq_same] at this
  have hpm {s t : Fin n} (hst : s ≠ t) {a b : R} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
      (h : u ∈ ({s, t} : Finset (Fin n))) : (Pi.single s a + Pi.single t b : Fin n → R) u = 1 ∨
      (Pi.single s a + Pi.single t b : Fin n → R) u = -1 :=
    (Finset.mem_insert.mp h).elim (fun e ↦ by subst e; simpa [hst] using ha)
      (fun e ↦ by obtain rfl := Finset.mem_singleton.mp e; simpa [hst.symm] using hb)
  by_cases huA : u ∈ A
  · rcases hpm hst₁ hε₁ hε₂ huA with ha | ha <;> rcases hpm hst₂ hη₁ hη₂ (hiff.mp huA) with hb | hb
    all_goals change v₁ u = _ at ha; change v₂ u = _ at hb; rw [ha, hb] at hu
    exacts [ne_of_pm_two_eq_pm_one h3 (.inl rfl) hδ (by rwa [one_add_one_eq_two] at hu),
      ne_zero_of_pm_one hδ (by simpa using hu.symm), ne_zero_of_pm_one hδ (by simpa using hu.symm),
      ne_of_pm_two_eq_pm_one h3 (.inr rfl) hδ (by rwa [neg_one_add_neg_one] at hu)]
  · exact ne_zero_of_pm_one hδ (by
      rw [← hu, not_not.mp ((hnz₁ u).not.mpr huA), not_not.mp ((hnz₂ u).not.mpr (mt hiff.mpr huA)),
        add_zero])

private lemma pair_sum_two_single {n : ℕ} {s₀ s₁ : Fin n} (h01 : s₀ ≠ s₁) :
    (Pi.single s₀ (1 : R) + Pi.single s₁ 1 ∈ rootsD n R) ∧
    (Pi.single s₀ (1 : R) + Pi.single s₁ (-1) ∈ rootsD n R) ∧
    ((Pi.single s₀ (1 : R) + Pi.single s₁ 1) + (Pi.single s₀ 1 + Pi.single s₁ (-1)) =
      (Pi.single s₀ (2 : R) : Fin n → R)) := by
  refine ⟨⟨_, _, h01, 1, 1, .inl rfl, .inl rfl, rfl⟩,
    ⟨_, _, h01, 1, -1, .inl rfl, .inr rfl, rfl⟩, ?_⟩
  ext k; rcases eq_or_ne k s₀ with rfl | hk0
  · simp [h01, one_add_one_eq_two]
  · rcases eq_or_ne k s₁ with rfl | hk1
    · simp [h01.symm]
    · simp [hk0, hk1]

/-- `Dₙ` is additively closed inside `Bₙ` for every `n : ℕ` whenever `3 ≠ 0`. -/
theorem isClosedRootSubset_rootsD_rootsB (n : ℕ) [NeZero (3 : R)] :
    IsClosedRootSubset (rootsB n R) (rootsD n R) :=
  ⟨rootsD_subset_rootsB n R, fun _ hα _ hβ hsum ↦
    hsum.resolve_right (rootsD_add_notMem_shortRootsB (NeZero.ne (3 : R)) hα hβ)⟩

/-- When `3 = 0` in `R` and `n ≥ 2`, `rootsD n R` is NOT additively closed inside `rootsB n R`. -/
theorem not_isClosedRootSubset_rootsD_rootsB_of_three_eq_zero [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) (h3 : (3 : R) = 0) : ¬ IsClosedRootSubset (rootsB n R) (rootsD n R) := by
  intro hcl; obtain ⟨hα, hβ, hsum⟩ := pair_sum_two_single (R := R)
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])
  rw [eq_neg_of_add_eq_zero_left (two_add_one_eq_three.trans h3)] at hsum
  exact single_notMem_rootsD (⟨0, by omega⟩ : Fin n) (-1 : R)
    (hsum ▸ hcl.2 _ hα _ hβ (.inr ⟨⟨0, by omega⟩, -1, .inr rfl, hsum⟩))

/-- Sharp additive-closure characterization of `Dₙ ⊆ Bₙ`: `rootsD n R` is closed in `rootsB n R`
if and only if `n ≤ 1` or `3 ≠ 0` in `R`. -/
theorem isClosedRootSubset_rootsD_rootsB_iff [Nontrivial R] (n : ℕ) :
    IsClosedRootSubset (rootsB n R) (rootsD n R) ↔ n ≤ 1 ∨ (3 : R) ≠ 0 :=
  ⟨fun hcl ↦ by_contra fun h ↦ by
      push Not at h; exact not_isClosedRootSubset_rootsD_rootsB_of_three_eq_zero (by omega) h.2 hcl,
   fun h ↦ h.elim (fun hn ↦ by rw [rootsD_eq_empty_of_le_one hn]; exact isClosedRootSubset_empty _)
      fun h3 ↦ have : NeZero (3 : R) := ⟨h3⟩; isClosedRootSubset_rootsD_rootsB n⟩

/-- `Dₙ` is NOT additively closed inside `Cₙ` for any `n ≥ 2` over any nontrivial ring `R`. -/
theorem not_isClosedRootSubset_rootsD_rootsC [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsClosedRootSubset (rootsC n R) (rootsD n R) := by
  intro hcl; obtain ⟨hα, hβ, hsum⟩ := pair_sum_two_single (R := R)
    (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])
  exact single_notMem_rootsD (⟨0, by omega⟩ : Fin n) (2 : R)
    (hsum ▸ hcl.2 _ hα _ hβ (.inr ⟨⟨0, by omega⟩, 2, .inl rfl, hsum⟩))

/-- Sharp additive-closure characterization of `Dₙ ⊆ Cₙ`: `rootsD n R` is closed in `rootsC n R`
if and only if `n ≤ 1`. -/
theorem isClosedRootSubset_rootsD_rootsC_iff [Nontrivial R] (n : ℕ) :
    IsClosedRootSubset (rootsC n R) (rootsD n R) ↔ n ≤ 1 :=
  ⟨fun hcl ↦ by_contra fun hn ↦ not_isClosedRootSubset_rootsD_rootsC (by omega) hcl,
   fun hn ↦ by rw [rootsD_eq_empty_of_le_one hn]; exact isClosedRootSubset_empty _⟩

private lemma longRootsC_add_notMem_rootsD {n : ℕ} (h3 : (3 : R) ≠ 0)
    {α β : Fin n → R} (hα : α ∈ longRootsC n R) (hβ : β ∈ longRootsC n R) : α + β ∉ rootsD n R := by
  have : Nontrivial R := ⟨⟨3, 0, h3⟩⟩
  rcases hα with ⟨s, a, ha, rfl⟩; rcases hβ with ⟨t, b, hb, rfl⟩; by_cases hst : s = t
  · subst hst; rw [single_add_same]; exact single_notMem_rootsD s (a + b)
  · rintro ⟨u, v, huv, ε₁, ε₂, hε₁, _, h⟩
    by_cases hus : u = s
    · subst hus; exact ne_of_pm_two_eq_pm_one h3 ha hε₁ (by simpa [hst, huv] using congrFun h u)
    · by_cases hut : u = t
      · subst hut
        exact ne_of_pm_two_eq_pm_one h3 hb hε₁ (by simpa [Ne.symm hst, huv] using congrFun h u)
      · exact ne_zero_of_pm_one hε₁ (by simpa [hus, hut, huv] using (congrFun h u).symm)

/-- `longRootsC n R` (`A₁ⁿ`) is additively closed inside `rootsC n R` whenever `3 ≠ 0`. -/
theorem isClosedRootSubset_longRootsC_rootsC (n : ℕ) [NeZero (3 : R)] :
    IsClosedRootSubset (rootsC n R) (longRootsC n R) :=
  ⟨longRootsC_subset_rootsC n R, fun _ hα _ hβ hsum ↦
    hsum.resolve_left (longRootsC_add_notMem_rootsD (NeZero.ne (3 : R)) hα hβ)⟩

/-- Sharp additive-closure characterization of `longRootsC n R ⊆ rootsC n R`: closed if and only if
`n ≤ 1` or `3 ≠ 0` in `R`. -/
theorem isClosedRootSubset_longRootsC_rootsC_iff [Nontrivial R] (n : ℕ) :
    IsClosedRootSubset (rootsC n R) (longRootsC n R) ↔ n ≤ 1 ∨ (3 : R) ≠ 0 := by
  refine ⟨fun hcl ↦ by_contra fun h ↦ ?_, fun h ↦ h.elim ?_ ?_⟩
  · push Not at h; let s₀ : Fin n := ⟨0, by omega⟩; let s₁ : Fin n := ⟨1, by omega⟩
    have hD : (Pi.single s₀ (2 : R) : Fin n → R) + Pi.single s₁ 2 ∈ rootsD n R :=
      ⟨s₀, s₁, by simp [s₀, s₁, Fin.ext_iff], -1, -1, .inr rfl, .inr rfl, by
        simp [eq_neg_of_add_eq_zero_left (two_add_one_eq_three.trans h.2)]⟩
    exact (disjoint_left.mp (disjoint_rootsD_longRootsC (R := R) n) hD)
      (hcl.2 _ ⟨s₀, 2, .inl rfl, rfl⟩ _ ⟨s₁, 2, .inl rfl, rfl⟩ (.inl hD))
  · exact fun hn ↦ ⟨longRootsC_subset_rootsC n R, fun _ _ _ _ hsum ↦ by
      simpa [rootsC, rootsD_eq_empty_of_le_one hn] using hsum⟩
  · exact fun h3 ↦ have : NeZero (3 : R) := ⟨h3⟩; isClosedRootSubset_longRootsC_rootsC n

/-! #### Orthogonality / torus-centralizer obstruction -/
/-- If `2` is left-regular in `R` and `n ≥ 2`, only `0` is orthogonal to `rootsD n R`. -/
theorem eq_zero_of_forall_mem_rootsD_dotProduct_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (h2 : IsLeftRegular (2 : R)) {v : Fin n → R}
    (hv : ∀ α ∈ rootsD n R, dotProduct v α = 0) : v = 0 := by
  ext s; obtain ⟨t, hst⟩ : ∃ t : Fin n, s ≠ t :=
    if hs : (s : ℕ) = 0 then ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hs] at h⟩
    else ⟨⟨0, by omega⟩, fun h ↦ hs (congrArg Fin.val h)⟩
  have hp := hv _ ⟨s, t, hst, 1, 1, .inl rfl, .inl rfl, rfl⟩
  have hm := hv _ ⟨s, t, hst, 1, -1, .inl rfl, .inr rfl, rfl⟩
  simp only [dotProduct_add, dotProduct_single, mul_one, mul_neg] at hp hm
  refine h2 (show (2 : R) * v s = (2 : R) * 0 by
    rw [mul_zero, two_mul]; calc v s + v s = (v s + v t) + (v s + -v t) := by abel
      _ = 0 := by rw [hp, hm, add_zero])

/-- Over a domain with `2 ≠ 0` and `n ≥ 2`, only `0` is orthogonal to `rootsD n R`. -/
theorem eq_zero_of_forall_mem_rootsD_dotProduct_eq_zero_of_neZero [NoZeroDivisors R]
    [NeZero (2 : R)] {n : ℕ} (hn : 2 ≤ n) {v : Fin n → R}
    (hv : ∀ α ∈ rootsD n R, dotProduct v α = 0) : v = 0 :=
  eq_zero_of_forall_mem_rootsD_dotProduct_eq_zero hn (fun a b h ↦ sub_eq_zero.mp <|
    (mul_eq_zero.mp (by rw [mul_sub, show (2 : R) * a = 2 * b from h, sub_self])).resolve_left
      (NeZero.ne 2)) hv

/-- Sharpness witness at `n = 1`: a nonzero vector orthogonal to `rootsD 1 R = ∅` exists. -/
theorem exists_ne_zero_forall_mem_rootsD_dotProduct_eq_zero_one [Nontrivial R] :
    ∃ v : Fin 1 → R, v ≠ 0 ∧ ∀ α ∈ rootsD 1 R, dotProduct v α = 0 :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), fun _ hα ↦ by simp at hα⟩

/-- Characteristic-2 sharpness witness: for every `n > 0`, a nonzero vector over `ZMod 2` is
orthogonal to `rootsD n (ZMod 2)`. -/
theorem exists_ne_zero_forall_mem_rootsD_dotProduct_eq_zero_zmodTwo {n : ℕ} (hn : 0 < n) :
    ∃ v : Fin n → ZMod 2, v ≠ 0 ∧ ∀ α ∈ rootsD n (ZMod 2), dotProduct v α = 0 :=
  ⟨fun _ ↦ 1, fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrFun h ⟨0, hn⟩), by
    rintro _ ⟨s, t, -, _, _, rfl | rfl, rfl | rfl, rfl⟩ <;>
      simp only [dotProduct_add, dotProduct_single, one_mul] <;> decide⟩

/-! #### Finiteness and exact cardinalities -/
private def signVal (b : Bool) : R := if b then 1 else -1

private lemma signVal_pm (b : Bool) : signVal (R := R) b = 1 ∨ signVal (R := R) b = -1 := by
  cases b <;> simp [signVal]

private def rootsDParam (n : ℕ) (x : (Bool × Bool) × {p : Fin n × Fin n // p.1 < p.2}) :
    Fin n → R := Pi.single x.2.1.1 (signVal x.1.1) + Pi.single x.2.1.2 (signVal x.1.2)

private lemma range_rootsDParam (n : ℕ) : range (rootsDParam (R := R) n) = rootsD n R := by
  have hmem {s t : Fin n} (hlt : s < t) {ε₁ ε₂ : R} (h₁ : ε₁ = 1 ∨ ε₁ = -1)
      (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
      Pi.single s ε₁ + Pi.single t ε₂ ∈ range (rootsDParam (R := R) n) := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    exacts [⟨((true, true), ⟨(s, t), hlt⟩), rfl⟩, ⟨((true, false), ⟨(s, t), hlt⟩), rfl⟩,
      ⟨((false, true), ⟨(s, t), hlt⟩), rfl⟩, ⟨((false, false), ⟨(s, t), hlt⟩), rfl⟩]
  ext v; refine ⟨fun ⟨⟨⟨b₁, b₂⟩, ⟨⟨s, t⟩, h⟩⟩, hv⟩ ↦
      ⟨s, t, h.ne, _, _, signVal_pm b₁, signVal_pm b₂, hv.symm⟩, ?_⟩
  rintro ⟨s, t, hst, ε₁, ε₂, hε₁, hε₂, rfl⟩
  exact (lt_or_gt_of_ne hst).elim (fun h ↦ hmem h hε₁ hε₂)
    fun h ↦ add_comm (Pi.single t ε₂ : Fin n → R) (Pi.single s ε₁) ▸ hmem h hε₂ hε₁

private lemma ne_neg_one_of_neZero_two [NeZero (2 : R)] : (1 : R) ≠ -1 := fun h ↦
  NeZero.ne (2 : R) (by rw [← one_add_one_eq_two]; nth_rw 2 [h]; exact add_neg_cancel 1)

private lemma rootsDParam_injective [NeZero (2 : R)] (n : ℕ) :
    Injective (rootsDParam (R := R) n) := by
  have : Nontrivial R := ⟨⟨2, 0, NeZero.ne (2 : R)⟩⟩
  have hsupp (x : (Bool × Bool) × {p : Fin n × Fin n // p.1 < p.2}) :
      Function.support (rootsDParam (R := R) n x) = {x.2.1.1, x.2.1.2} := by
    ext k; simp only [Function.mem_support, rootsDParam,
      rootsD_apply_ne_zero_iff x.2.2.ne (signVal_pm x.1.1) (signVal_pm x.1.2),
      Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff]
  have hsi : Injective (signVal (R := R)) := fun a b h ↦ by
    cases a <;> cases b <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte] at h
    exacts [rfl, (ne_neg_one_of_neZero_two h.symm).elim, (ne_neg_one_of_neZero_two h).elim, rfl]
  rintro ⟨⟨a₁, a₂⟩, ⟨⟨s₁, t₁⟩, h₁⟩⟩ ⟨⟨b₁, b₂⟩, ⟨⟨s₂, t₂⟩, h₂⟩⟩ h
  have hs : ({s₁, t₁} : Set (Fin n)) = {s₂, t₂} := by
    rw [← hsupp ((a₁, a₂), ⟨(s₁, t₁), h₁⟩), ← hsupp ((b₁, b₂), ⟨(s₂, t₂), h₂⟩), h]
  rcases Set.pair_eq_pair_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs₁ := congrFun h s₁; have ht₁ := congrFun h t₁
    simp only [rootsDParam, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h₁.ne,
      Pi.single_eq_of_ne h₁.ne', add_zero, zero_add] at hs₁ ht₁
    rw [hsi hs₁, hsi ht₁]
  · exact (lt_asymm h₁ h₂).elim

private def singleSignParam (n : ℕ) (a : R) (x : Bool × Fin n) : Fin n → R :=
  Pi.single x.2 (if x.1 then a else -a)

private lemma range_singleSignParam_eq (n : ℕ) (a : R) {S : Set (Fin n → R)}
    (hS : ∀ v, v ∈ S ↔ ∃ s : Fin n, ∃ ε : R, (ε = a ∨ ε = -a) ∧ v = Pi.single s ε) :
    range (singleSignParam n a) = S := by
  ext v; rw [hS]; refine ⟨fun ⟨⟨b, s⟩, hv⟩ ↦ ?_, fun ⟨s, _, h, hv⟩ ↦ ?_⟩
  · cases b <;> [exact ⟨s, -a, .inr rfl, hv.symm⟩; exact ⟨s, a, .inl rfl, hv.symm⟩]
  · rcases h with rfl | rfl; exacts [⟨(true, s), hv.symm⟩, ⟨(false, s), hv.symm⟩]

private lemma ncard_range_singleSignParam (n : ℕ) {a : R} (ha : a ≠ 0) (ha2 : a ≠ -a) :
    (range (singleSignParam n a)).ncard = 2 * n := by
  have hinj : Injective (singleSignParam n a) := by
    rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
    obtain rfl : s₁ = s₂ := by
      by_contra hne; have hu := congrFun h s₁
      simp only [singleSignParam, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hu
      cases b₁ <;> [exact ha (neg_eq_zero.mp (by simpa using hu)); exact ha (by simpa using hu)]
    have hs := congrFun h s₁; simp only [singleSignParam, Pi.single_eq_same] at hs
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exacts [rfl, (ha2 hs.symm).elim, (ha2 hs).elim, rfl]
  rw [← image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]

theorem rootsD_finite (n : ℕ) : (rootsD n R).Finite :=
  range_rootsDParam (R := R) n ▸ Set.finite_range _

theorem shortRootsB_finite (n : ℕ) : (shortRootsB n R).Finite :=
  range_singleSignParam_eq n (1 : R) (fun _ ↦ mem_shortRootsB_iff) ▸ Set.finite_range _

theorem longRootsC_finite (n : ℕ) : (longRootsC n R).Finite :=
  range_singleSignParam_eq n (2 : R) (fun _ ↦ mem_longRootsC_iff) ▸ Set.finite_range _

theorem rootsB_finite (n : ℕ) : (rootsB n R).Finite :=
  (rootsD_finite (R := R) n).union (shortRootsB_finite (R := R) n)

theorem rootsC_finite (n : ℕ) : (rootsC n R).Finite :=
  (rootsD_finite (R := R) n).union (longRootsC_finite (R := R) n)

private lemma two_ne_zero_of_neZero_four [NeZero (4 : R)] : (2 : R) ≠ 0 := fun h ↦
  NeZero.ne (4 : R) (by rw [show (4 : R) = 2 + 2 by norm_num, h, add_zero])

private lemma two_ne_neg_two_of_neZero_four [NeZero (4 : R)] : (2 : R) ≠ -2 := fun h ↦
  NeZero.ne (4 : R) (by rw [show (4 : R) = 2 + 2 by norm_num]; nth_rw 2 [h]; exact add_neg_cancel 2)

private def ltPairEquivNe (n : ℕ) :
    Bool × {p : Fin n × Fin n // p.1 < p.2} ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun x := if x.1 then ⟨(x.2.1.1, x.2.1.2), x.2.2.ne⟩ else ⟨(x.2.1.2, x.2.1.1), x.2.2.ne'⟩
  invFun p := if h : p.1.1 < p.1.2 then (true, ⟨p.1, h⟩) else
    (false, ⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp h) p.2.symm⟩)
  left_inv := by rintro ⟨b, ⟨⟨s, t⟩, h⟩⟩; cases b <;> simp [h, not_lt_of_gt h]
  right_inv := by rintro ⟨⟨s, t⟩, h⟩; by_cases hlt : s < t <;> simp [hlt]

/-- Exact cardinality of `rootsD n R` when `2 ≠ 0` in `R`: `2n(n - 1)`. -/
theorem ncard_rootsD (n : ℕ) [NeZero (2 : R)] : (rootsD n R).ncard = 2 * n * (n - 1) := by
  have heq : 2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
    have h1 := Fintype.card_congr (ltPairEquivNe n)
    rw [Fintype.card_prod, Fintype.card_bool] at h1
    rw [h1, Fintype.card_of_subtype (Finset.univ : Finset (Fin n)).offDiag (by simp),
      Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases n with | zero => rfl | succ m => simp [Nat.mul_succ, Nat.succ_mul]
  rw [← range_rootsDParam (R := R) n, ← image_univ,
    Set.ncard_image_of_injective _ (rootsDParam_injective n), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]; linarith

/-- Exact cardinality of `shortRootsB n R` when `2 ≠ 0` in `R`: `2n`. -/
theorem ncard_shortRootsB (n : ℕ) [NeZero (2 : R)] : (shortRootsB n R).ncard = 2 * n := by
  have : Nontrivial R := ⟨⟨2, 0, NeZero.ne (2 : R)⟩⟩
  exact range_singleSignParam_eq n (1 : R) (fun _ ↦ mem_shortRootsB_iff) ▸
    ncard_range_singleSignParam n one_ne_zero ne_neg_one_of_neZero_two

/-- Exact cardinality of `longRootsC n R` when `4 ≠ 0` in `R`: `2n`. -/
theorem ncard_longRootsC (n : ℕ) [NeZero (4 : R)] : (longRootsC n R).ncard = 2 * n :=
  range_singleSignParam_eq n (2 : R) (fun _ ↦ mem_longRootsC_iff) ▸
    ncard_range_singleSignParam n two_ne_zero_of_neZero_four two_ne_neg_two_of_neZero_four

/-- Exact cardinality of `rootsB n R` when `2 ≠ 0` in `R`: `2n²`. -/
theorem ncard_rootsB (n : ℕ) [NeZero (2 : R)] : (rootsB n R).ncard = 2 * n ^ 2 := by
  have : Nontrivial R := ⟨⟨2, 0, NeZero.ne (2 : R)⟩⟩
  rw [rootsB, Set.ncard_union_eq (disjoint_rootsD_shortRootsB n)
    (rootsD_finite (R := R) n) (shortRootsB_finite (R := R) n), ncard_rootsD, ncard_shortRootsB]
  cases n with | zero => rfl | succ m => simp only [Nat.add_one_sub_one]; ring

/-- Exact cardinality of `rootsC n R` when `4 ≠ 0` in `R`: `2n²`. -/
theorem ncard_rootsC (n : ℕ) [NeZero (4 : R)] : (rootsC n R).ncard = 2 * n ^ 2 := by
  have : NeZero (2 : R) := ⟨two_ne_zero_of_neZero_four⟩
  have : Nontrivial R := ⟨⟨2, 0, NeZero.ne (2 : R)⟩⟩
  rw [rootsC, Set.ncard_union_eq (disjoint_rootsD_longRootsC n)
    (rootsD_finite (R := R) n) (longRootsC_finite (R := R) n), ncard_rootsD, ncard_longRootsC]
  cases n with | zero => rfl | succ m => simp only [Nat.add_one_sub_one]; ring
end ClassicalSets

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Separation Examples -/
section Witnesses
open TauCeti
open scoped TauCeti.DynkinType
/-- On `A₂` with `J = {α₀}`, a Levi characteristic vector exists while `0` fails. -/
theorem exists_isLeviCharacteristic_and_not_a2 :
    let ht : (DynkinType.A 2).Valid := by decide
    let b := (DynkinType.A 2).rationalBase ht
    let J : Set (Fin (DynkinType.A 2).numRoots) := {(DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩}
    (∃ x, b.IsLeviCharacteristic J x) ∧ ¬ b.IsLeviCharacteristic J 0 := by
  let ht : (DynkinType.A 2).Valid := by decide
  let b := (DynkinType.A 2).rationalBase ht
  refine ⟨?_, fun h0 ↦ ?_⟩
  · obtain ⟨x, hz, h1, -⟩ :=
      b.exists_leviCharacteristic (singleton_subset_iff.mpr (DynkinType.simpleIndex_mem_support _))
    exact ⟨x, hz, fun i hi hiJ ↦ by rw [h1 i hi hiJ]; exact zero_lt_one⟩
  · have hne : (DynkinType.A 2).simpleIndex ht ⟨1, by decide⟩ ∉
        ({(DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩} : Set _) := fun h ↦
      absurd (congrArg Fin.val (((DynkinType.A 2).simpleSupportEquiv ht).injective
        (Subtype.ext (by simpa only [DynkinType.coe_simpleSupportEquiv] using
          mem_singleton_iff.mp h) : (DynkinType.A 2).simpleSupportEquiv ht ⟨1, by decide⟩ =
          (DynkinType.A 2).simpleSupportEquiv ht ⟨0, by decide⟩))) (by decide)
    have hpos := h0.2 _ (DynkinType.simpleIndex_mem_support _) hne
    rw [map_zero] at hpos; exact lt_irrefl 0 hpos

private def zeroCenterPairing : RootPairing Empty ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := by
    have hbij : Bijective (LinearMap.mul ℚ ℚ) :=
      ⟨fun a b h ↦ by simpa using LinearMap.congr_fun h 1,
       fun f ↦ ⟨f 1, LinearMap.ext fun y ↦ by simpa [mul_comm] using (map_smul f y 1).symm⟩⟩
    exact ⟨hbij, (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ mul_comm y x :
      (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ).symm ▸ hbij⟩
  root := ⟨Empty.elim, fun a ↦ a.elim⟩; coroot := ⟨Empty.elim, fun a ↦ a.elim⟩
  root_coroot_two a := a.elim; reflectionPerm a := a.elim
  reflectionPerm_root a := a.elim; reflectionPerm_coroot a := a.elim

private def zeroCenterBase : zeroCenterPairing.Base where
  support := ∅; linearIndepOn_root := by simp [LinearIndepOn]
  linearIndepOn_coroot := by simp [LinearIndepOn]
  root_mem_or_neg_mem a := a.elim; coroot_mem_or_neg_mem a := a.elim

/-- On `A₂ ⊕ (∅, ℚ)`, there exist a nonzero Weyl-fixed central vector `z = (0, 1)` and a
non-dominant weight `x` moved by `dominantRep`, with `dominantRep (z + x) = z + dominantRep x`. -/
theorem exists_nontrivial_dominantRep_translation_witness :
    ∃ (P : RootPairing (Fin (DynkinType.A 2).numRoots ⊕ Empty) ℚ
        ((Fin (DynkinType.A 2).rank → ℚ) × ℚ) ((Fin (DynkinType.A 2).rank → ℚ) × ℚ))
      (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.flip.IsReduced)
      (_ : Finite P.weylGroup) (b : P.Base) (z x : (Fin (DynkinType.A 2).rank → ℚ) × ℚ),
      z ≠ 0 ∧ (∀ w : P.weylGroup, w • z = z) ∧
      P.dominantRep b x ≠ x ∧ P.dominantRep b (z + x) = z + P.dominantRep b x := by
  let ht : (DynkinType.A 2).Valid := by decide
  let PA := (DynkinType.A 2).rationalRootSystem ht; let bA := (DynkinType.A 2).rationalBase ht
  have : zeroCenterPairing.IsCrystallographic := ⟨fun i ↦ i.elim⟩
  have : zeroCenterPairing.IsReduced := ⟨fun i ↦ i.elim⟩
  let P := PA.prod zeroCenterPairing; let b := bA.prod zeroCenterBase
  have : P.IsCrystallographic := RootPairing.instIsValuedInProd PA zeroCenterPairing ℤ
  have : P.IsReduced := RootPairing.instIsReducedProd PA zeroCenterPairing
  have : P.flip.IsReduced := RootPairing.instFlipIsReduced P
  have : Finite PA.weylGroup := RootPairing.finite_weylGroup _
  have : Finite zeroCenterPairing.weylGroup := @Finite.of_subsingleton _ ⟨fun a c ↦ Subtype.ext <|
    let h (g : zeroCenterPairing.weylGroup) : g.1 = 1 := Subgroup.mem_bot.mp
      ((Subgroup.closure_le _).mpr (by rintro _ ⟨i, _⟩; exact i.elim) g.2)
    (h a).trans (h c).symm⟩
  have : Finite P.weylGroup :=
    Finite.of_equiv _ (RootPairing.weylGroupProdEquiv PA zeroCenterPairing).toEquiv
  let α₀ := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  let z : (Fin (DynkinType.A 2).rank → ℚ) × ℚ := (0, 1)
  let x : (Fin (DynkinType.A 2).rank → ℚ) × ℚ := (-PA.root α₀, 0)
  have hc (i) (y : (Fin (DynkinType.A 2).rank → ℚ) × ℚ) :
      P.coroot' (Sum.inl i) y = PA.toLinearMap y.1 (PA.coroot i) := by
    rw [coroot', prod_coroot_inl, LinearMap.flip_apply, prod_toLinearMap,
      LinearMap.prodPairing_apply]; simp
  have hz : ∀ i ∈ b.support, P.coroot' i z = 0 := by
    rintro (iA | iE) _
    · rw [hc]; simp only [z, map_zero, LinearMap.zero_apply]
    · exact iE.elim
  have hnd : x ∉ P.dominantChamber b := fun hdom ↦ by
    have h0 := (P.mem_dominantChamber b x).mp hdom (Sum.inl α₀) (by
      rw [Base.support_prod, Finset.inl_mem_disjSum]; exact DynkinType.simpleIndex_mem_support _)
    rw [hc] at h0; simp only [x, map_neg, LinearMap.neg_apply, PA.root_coroot_two] at h0
    norm_num at h0
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, b, z, x,
    fun h ↦ one_ne_zero (congrArg Prod.snd h),
    (P.forall_weylGroup_smul_eq_self_iff_forall_coroot'_eq_zero b).mpr hz,
    fun h ↦ hnd ((P.dominantRep_eq_self_iff b).mp h),
    P.dominantRep_add_of_forall_coroot'_eq_zero b hz x⟩

/-- Concrete witnesses separating `rootsD`, `rootsB`, `rootsC`, characteristic `3`, and `n = 3`. -/
theorem classical_root_subsets_witnesses :
    IsClosedRootSubset (rootsB 1 ℤ) (rootsD 1 ℤ) ∧ IsClosedRootSubset (rootsC 1 ℤ) (rootsD 1 ℤ) ∧
    IsClosedRootSubset (rootsB 2 ℤ) (rootsD 2 ℤ) ∧ ¬ IsClosedRootSubset (rootsC 2 ℤ) (rootsD 2 ℤ) ∧
    IsClosedRootSubset (rootsB 3 ℤ) (rootsD 3 ℤ) ∧ ¬ IsClosedRootSubset (rootsC 3 ℤ) (rootsD 3 ℤ) ∧
    IsClosedRootSubset (rootsC 3 ℤ) (longRootsC 3 ℤ) ∧
    ¬ IsClosedRootSubset (rootsB 2 (ZMod 3)) (rootsD 2 (ZMod 3)) ∧
    ¬ IsClosedRootSubset (rootsC 2 (ZMod 3)) (longRootsC 2 (ZMod 3)) ∧
    (rootsD 3 ℤ).ncard = 12 ∧ (rootsB 3 ℤ).ncard = 18 ∧ (rootsC 3 ℤ).ncard = 18 :=
  ⟨isClosedRootSubset_rootsD_rootsB 1, (isClosedRootSubset_rootsD_rootsC_iff 1).mpr le_rfl,
    isClosedRootSubset_rootsD_rootsB 2, not_isClosedRootSubset_rootsD_rootsC (by decide),
    isClosedRootSubset_rootsD_rootsB 3, not_isClosedRootSubset_rootsD_rootsC (by decide),
    isClosedRootSubset_longRootsC_rootsC 3,
    not_isClosedRootSubset_rootsD_rootsB_of_three_eq_zero (by decide) (by decide),
    fun h ↦ ((isClosedRootSubset_longRootsC_rootsC_iff (R := ZMod 3) 2).mp h).elim
      (by decide) (fun h3 ↦ h3 (by decide)), ncard_rootsD 3, ncard_rootsB 3, ncard_rootsC 3⟩
end Witnesses
end RootPairing
