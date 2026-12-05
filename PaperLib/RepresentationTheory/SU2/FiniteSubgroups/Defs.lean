module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.RepresentationTheory.SU2.RotationDescent
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Canonical Finite Subgroups of $\mathrm{SU}(2)$ and $\mathrm{SO}(3)$

This module defines the canonical finite subgroups of $\mathrm{SU}(2)$ and $\mathrm{SO}(3)$ and
establishes their cardinalities, central-involution membership, `toSO3` preimages, and
identifications with `Multiplicative (ZMod n)` and `DihedralGroup n`:

1. **Cyclic subgroups of $\mathrm{SU}(2)$**: `TauCeti.SU2.cyclicHom`,
   `TauCeti.SU2.cyclicSubgroup n` (order $n$), `TauCeti.SU2.cyclicSubgroupEquiv`, and the parity
   criterion `TauCeti.SU2.spinNegOne_mem_cyclicSubgroup_iff`.
2. **Binary polyhedral subgroups of $\mathrm{SU}(2)$**:
   `TauCeti.SU2.binaryTetrahedralSubgroup` (order $24$),
   `TauCeti.SU2.binaryOctahedralSubgroup` (order $48$), and
   `TauCeti.SU2.binaryIcosahedralSubgroup` (order $120$), transported from
   `PaperLib.Algebra.Quaternion.BinaryPolyhedral` along
   `Quaternion.unitaryEquivSpecialUnitaryGroup`.
3. **Polyhedral subgroups of $\mathrm{SO}(3)$**:
   `TauCeti.SU2.so3CyclicSubgroup n` (order $n$, `≃* Multiplicative (ZMod n)`),
   `TauCeti.SU2.so3DihedralSubgroup n` (order $2n$, `≃* DihedralGroup n`),
   `TauCeti.SU2.so3TetrahedralSubgroup` (order $12$),
   `TauCeti.SU2.so3OctahedralSubgroup` (order $24$), and
   `TauCeti.SU2.so3IcosahedralSubgroup` (order $60$), together with their `toSO3.comap` lifts.
4. **Quaternion-to-$\mathrm{SO}(3)$ vector action bridge**:
   `TauCeti.SU2.quatOfVec3` and `TauCeti.SU2.quatOfVec3_toSO3_mulVec`, identifying the Pauli
   adjoint rotation action of unit quaternions with pure quaternion conjugation.

## Main declarations

* `TauCeti.SU2.cyclicHom`, `TauCeti.SU2.cyclicSubgroup`, `TauCeti.SU2.cyclicSubgroupEquiv`,
  `TauCeti.SU2.natCard_cyclicSubgroup`, `TauCeti.SU2.spinNegOne_mem_cyclicSubgroup_iff`.
* `TauCeti.SU2.binaryTetrahedralSubgroup`, `TauCeti.SU2.binaryOctahedralSubgroup`,
  `TauCeti.SU2.binaryIcosahedralSubgroup`, `TauCeti.SU2.natCard_binaryTetrahedralSubgroup`,
  `TauCeti.SU2.natCard_binaryOctahedralSubgroup`, `TauCeti.SU2.natCard_binaryIcosahedralSubgroup`.
* `TauCeti.SU2.so3CyclicSubgroup`, `TauCeti.SU2.so3DihedralSubgroup`,
  `TauCeti.SU2.so3TetrahedralSubgroup`, `TauCeti.SU2.so3OctahedralSubgroup`,
  `TauCeti.SU2.so3IcosahedralSubgroup`, `TauCeti.SU2.so3CyclicSubgroupEquiv`,
  `TauCeti.SU2.so3DihedralSubgroupEquiv`, `TauCeti.SU2.isKleinFour_so3DihedralSubgroup_two`.
* `TauCeti.SU2.quatOfVec3`, `TauCeti.SU2.quatOfVec3_toSO3_mulVec`.
-/

public section

open Matrix
open scoped Real Quaternion

namespace TauCeti.SU2

/-! ### 1. Cyclic Subgroups of `SU(2)` -/

section Cyclic

variable (n : ℕ) [NeZero n]

/-- The injective homomorphism `Multiplicative (ZMod n) →* SU2` sending `j` to
`torusHom (ZMod.toCircle j)`. -/
noncomputable def cyclicHom : Multiplicative (ZMod n) →* SU2 :=
  torusHom.comp ZMod.toCircle.toMonoidHom

theorem cyclicHom_apply (j : Multiplicative (ZMod n)) :
    cyclicHom n j = torusHom (ZMod.toCircle (Multiplicative.toAdd j)) := (rfl)

theorem cyclicHom_injective : Function.Injective (cyclicHom n) := fun _ _ h ↦
  Multiplicative.toAdd.injective (ZMod.injective_toCircle (torusHom_injective h))

/-- **Canonical cyclic subgroup `Cₙ ≤ SU(2)` of order `n`**, defined as the image of
`ZMod.toCircle : ZMod n → Circle` under `torusHom`. -/
noncomputable def cyclicSubgroup : Subgroup SU2 :=
  (cyclicHom n).range

theorem cyclicSubgroup_def : cyclicSubgroup n = (cyclicHom n).range := (rfl)

theorem mem_cyclicSubgroup_iff {g : SU2} :
    g ∈ cyclicSubgroup n ↔ ∃ j : ZMod n, torusHom (ZMod.toCircle j) = g :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩, fun ⟨j, hj⟩ ↦ ⟨Multiplicative.ofAdd j, hj⟩⟩

/-- Canonical group isomorphism `cyclicSubgroup n ≃* Multiplicative (ZMod n)`. -/
noncomputable def cyclicSubgroupEquiv : cyclicSubgroup n ≃* Multiplicative (ZMod n) :=
  (MonoidHom.ofInjective (cyclicHom_injective n)).symm

@[simp] theorem cyclicSubgroupEquiv_symm_apply (j : Multiplicative (ZMod n)) :
    ((cyclicSubgroupEquiv n).symm j : SU2) = cyclicHom n j := (rfl)

instance instIsCyclicCyclicSubgroup : IsCyclic (cyclicSubgroup n) :=
  isCyclic_of_surjective _ (cyclicSubgroupEquiv n).symm.surjective

instance instFiniteCyclicSubgroup : Finite (cyclicSubgroup n) :=
  Finite.of_equiv _ (cyclicSubgroupEquiv n).symm.toEquiv

/-- The cyclic subgroup `cyclicSubgroup n ≤ SU(2)` has cardinality `n`. -/
@[simp] theorem natCard_cyclicSubgroup : Nat.card (cyclicSubgroup n) = n := by
  rw [Nat.card_congr (cyclicSubgroupEquiv n).toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

theorem cyclicSubgroup_le_torus : cyclicSubgroup n ≤ torus := fun _ hg ↦ by
  obtain ⟨j, rfl⟩ := (mem_cyclicSubgroup_iff n).mp hg
  exact torusHom_mem_torus _

/-- The central spin involution `spinNegOne` belongs to `cyclicSubgroup n` iff `n` is even. -/
theorem spinNegOne_mem_cyclicSubgroup_iff : spinNegOne ∈ cyclicSubgroup n ↔ Even n := by
  rw [mem_cyclicSubgroup_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hjc : ZMod.toCircle j = -1 := torusHom_injective (hj.trans spinNegOne_def)
    have h2 : (2 : ℕ) • j = 0 := ZMod.injective_toCircle (by
      rw [AddChar.map_nsmul_eq_pow, hjc, AddChar.map_zero_eq_one]; norm_num)
    have hne : j ≠ 0 := fun h0 ↦ by
      rw [h0, AddChar.map_zero_eq_one] at hjc
      exact absurd (congrArg Subtype.val hjc) (by norm_num)
    have hjpos : 0 < j.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero j).mp hne)
    have hjlt : j.val < n := ZMod.val_lt j
    have hdvd : n ∣ 2 * j.val := (ZMod.natCast_eq_zero_iff (2 * j.val) n).mp (by
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using h2)
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    exact ⟨j.val, by linarith⟩
  · intro hev
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hev
    have hm : NeZero m := ⟨fun h0 ↦ NeZero.ne (2 * m) (by omega)⟩
    refine ⟨(m : ZMod (2 * m)), ?_⟩
    rw [spinNegOne_def]; congr 1; ext
    exact ZMod.coe_toCircle_natCast_self m

theorem cyclicSubgroup_le_cyclicSubgroup_two_mul :
    cyclicSubgroup n ≤ cyclicSubgroup (2 * n) := by
  intro g hg
  obtain ⟨j, rfl⟩ := (mem_cyclicSubgroup_iff n).mp hg
  rw [mem_cyclicSubgroup_iff]
  refine ⟨((2 * j.val : ℕ) : ZMod (2 * n)), ?_⟩
  congr 1; ext
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← ZMod.natCast_zmod_val j, ZMod.toCircle_natCast, ZMod.toCircle_natCast,
    ZMod.natCast_zmod_val]
  congr 1; push_cast; field_simp

end Cyclic

/-! ### 2. Binary Polyhedral Subgroups of `SU(2)` -/

section BinaryPolyhedral

/-- **Binary tetrahedral subgroup `T* ≤ SU(2)`** of order `24`. -/
noncomputable def binaryTetrahedralSubgroup : Subgroup SU2 :=
  Quaternion.binaryTetrahedralSubgroup.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

/-- **Binary octahedral subgroup `O* ≤ SU(2)`** of order `48`. -/
noncomputable def binaryOctahedralSubgroup : Subgroup SU2 :=
  Quaternion.binaryOctahedralSubgroup.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

/-- **Binary icosahedral subgroup `I* ≤ SU(2)`** of order `120`. -/
noncomputable def binaryIcosahedralSubgroup : Subgroup SU2 :=
  Quaternion.binaryIcosahedralSubgroup.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom

theorem binaryTetrahedralSubgroup_def :
    binaryTetrahedralSubgroup = Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := (rfl)

theorem binaryOctahedralSubgroup_def :
    binaryOctahedralSubgroup = Quaternion.binaryOctahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := (rfl)

theorem binaryIcosahedralSubgroup_def :
    binaryIcosahedralSubgroup = Quaternion.binaryIcosahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := (rfl)

/-- Group isomorphism `Quaternion.binaryTetrahedralSubgroup ≃* binaryTetrahedralSubgroup`. -/
noncomputable def binaryTetrahedralUnitaryEquiv :
    Quaternion.binaryTetrahedralSubgroup ≃* binaryTetrahedralSubgroup :=
  Subgroup.equivMapOfInjective _ _ Quaternion.unitaryEquivSpecialUnitaryGroup.injective

/-- Group isomorphism `Quaternion.binaryOctahedralSubgroup ≃* binaryOctahedralSubgroup`. -/
noncomputable def binaryOctahedralUnitaryEquiv :
    Quaternion.binaryOctahedralSubgroup ≃* binaryOctahedralSubgroup :=
  Subgroup.equivMapOfInjective _ _ Quaternion.unitaryEquivSpecialUnitaryGroup.injective

/-- Group isomorphism `Quaternion.binaryIcosahedralSubgroup ≃* binaryIcosahedralSubgroup`. -/
noncomputable def binaryIcosahedralUnitaryEquiv :
    Quaternion.binaryIcosahedralSubgroup ≃* binaryIcosahedralSubgroup :=
  Subgroup.equivMapOfInjective _ _ Quaternion.unitaryEquivSpecialUnitaryGroup.injective

instance instFiniteBinaryTetrahedralSubgroup : Finite binaryTetrahedralSubgroup :=
  Finite.of_equiv _ binaryTetrahedralUnitaryEquiv.toEquiv

instance instFiniteBinaryOctahedralSubgroup : Finite binaryOctahedralSubgroup :=
  Finite.of_equiv _ binaryOctahedralUnitaryEquiv.toEquiv

instance instFiniteBinaryIcosahedralSubgroup : Finite binaryIcosahedralSubgroup :=
  Finite.of_equiv _ binaryIcosahedralUnitaryEquiv.toEquiv

/-- The binary tetrahedral subgroup `T* ≤ SU(2)` has order `24`. -/
@[simp] theorem natCard_binaryTetrahedralSubgroup : Nat.card binaryTetrahedralSubgroup = 24 := by
  rw [← Nat.card_congr binaryTetrahedralUnitaryEquiv.toEquiv,
    Quaternion.natCard_binaryTetrahedralSubgroup]

/-- The binary octahedral subgroup `O* ≤ SU(2)` has order `48`. -/
@[simp] theorem natCard_binaryOctahedralSubgroup : Nat.card binaryOctahedralSubgroup = 48 := by
  rw [← Nat.card_congr binaryOctahedralUnitaryEquiv.toEquiv,
    Quaternion.natCard_binaryOctahedralSubgroup]

/-- The binary icosahedral subgroup `I* ≤ SU(2)` has order `120`. -/
@[simp] theorem natCard_binaryIcosahedralSubgroup : Nat.card binaryIcosahedralSubgroup = 120 := by
  rw [← Nat.card_congr binaryIcosahedralUnitaryEquiv.toEquiv,
    Quaternion.natCard_binaryIcosahedralSubgroup]

@[simp] theorem unitaryEquivSpecialUnitaryGroup_neg_one :
    Quaternion.unitaryEquivSpecialUnitaryGroup (-1) = spinNegOne := by
  apply Subtype.ext
  rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply, coe_spinNegOne, Unitary.coe_neg,
    OneMemClass.coe_one, map_neg, map_one]

@[simp] theorem spinNegOne_mem_binaryDihedralSubgroup (n : ℕ) [NeZero n] :
    spinNegOne ∈ binaryDihedralSubgroup n := by
  have hmem : weylElement⁻¹ ^ 2 ∈ binaryDihedralSubgroup n :=
    pow_mem (inv_mem (weylElement_mem_binaryDihedralSubgroup n)) 2
  rwa [weylElement_inv_sq_eq_torusHom_neg_one, ← spinNegOne_def] at hmem

@[simp] theorem spinNegOne_mem_binaryTetrahedralSubgroup :
    spinNegOne ∈ binaryTetrahedralSubgroup :=
  ⟨-1, Quaternion.neg_one_mem_binaryTetrahedralSubgroup,
    unitaryEquivSpecialUnitaryGroup_neg_one⟩

@[simp] theorem spinNegOne_mem_binaryOctahedralSubgroup :
    spinNegOne ∈ binaryOctahedralSubgroup :=
  ⟨-1, Quaternion.neg_one_mem_binaryOctahedralSubgroup,
    unitaryEquivSpecialUnitaryGroup_neg_one⟩

@[simp] theorem spinNegOne_mem_binaryIcosahedralSubgroup :
    spinNegOne ∈ binaryIcosahedralSubgroup :=
  ⟨-1, Quaternion.neg_one_mem_binaryIcosahedralSubgroup,
    unitaryEquivSpecialUnitaryGroup_neg_one⟩

theorem binaryDihedralSubgroup_two_le_binaryTetrahedralSubgroup :
    binaryDihedralSubgroup 2 ≤ binaryTetrahedralSubgroup := by
  have hmap : (Quaternion.binaryDihedralUnitarySubgroup 2).map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom = binaryDihedralSubgroup 2 := by
    rw [Quaternion.binaryDihedralUnitarySubgroup_def]
    exact Subgroup.map_comap_eq_self_of_surjective
      Quaternion.unitaryEquivSpecialUnitaryGroup.surjective _
  rw [← hmap]
  exact Subgroup.map_mono Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup

theorem binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup :
    binaryTetrahedralSubgroup ≤ binaryOctahedralSubgroup :=
  Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup

theorem binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup :
    binaryTetrahedralSubgroup ≤ binaryIcosahedralSubgroup :=
  Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup

end BinaryPolyhedral

/-! ### 3. Finite Polyhedral Subgroups of `SO(3)` -/

section SO3Subgroups

private lemma comap_toSO3_map_of_spinNegOne_mem {G : Subgroup SU2} (hG : spinNegOne ∈ G) :
    (G.map toSO3).comap toSO3 = G := by
  refine Subgroup.comap_map_eq_self fun g hg ↦ ?_
  rcases mem_ker_toSO3_iff.mp hg with rfl | rfl
  exacts [one_mem _, hG]

private lemma natCard_map_toSO3_of_spinNegOne_mem {G : Subgroup SU2}
    (hG : spinNegOne ∈ G) :
    Nat.card (G.map toSO3) * 2 = Nat.card G := by
  let φ : G →* G.map toSO3 :=
    MonoidHom.codRestrict (toSO3.comp G.subtype) (G.map toSO3) fun g ↦
      Subgroup.mem_map_of_mem _ g.2
  have hsurj : Function.Surjective φ := fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩
  have hker : φ.ker = toSO3.ker.subgroupOf G := by
    ext ⟨g, hg⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    change toSO3 g = 1 ↔ toSO3 g = 1
    rfl
  have hker_le : toSO3.ker ≤ G := fun g hg ↦ by
    rcases mem_ker_toSO3_iff.mp hg with rfl | rfl; exacts [one_mem _, hG]
  have hker_card : Nat.card φ.ker = 2 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hker_le).toEquiv, natCard_ker_toSO3]
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hker_card, hq] at hmul
  exact hmul.symm

/-- **Cyclic subgroup `Cₙ ≤ SO(3)` of order `n`**, image of `cyclicSubgroup (2 * n)` under
`toSO3`. -/
noncomputable def so3CyclicSubgroup (n : ℕ) [NeZero n] :
    Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  (cyclicSubgroup (2 * n)).map toSO3

/-- **Dihedral subgroup `Dₙ ≤ SO(3)` of order `2n`**, image of `binaryDihedralSubgroup n`
under `toSO3`. -/
noncomputable def so3DihedralSubgroup (n : ℕ) [NeZero n] :
    Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  (binaryDihedralSubgroup n).map toSO3

/-- **Tetrahedral subgroup `T ≤ SO(3)` of order `12`**, image of `binaryTetrahedralSubgroup`
under `toSO3`. -/
noncomputable def so3TetrahedralSubgroup : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  binaryTetrahedralSubgroup.map toSO3

/-- **Octahedral subgroup `O ≤ SO(3)` of order `24`**, image of `binaryOctahedralSubgroup`
under `toSO3`. -/
noncomputable def so3OctahedralSubgroup : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  binaryOctahedralSubgroup.map toSO3

/-- **Icosahedral subgroup `I ≤ SO(3)` of order `60`**, image of `binaryIcosahedralSubgroup`
under `toSO3`. -/
noncomputable def so3IcosahedralSubgroup : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
  binaryIcosahedralSubgroup.map toSO3

theorem so3CyclicSubgroup_def (n : ℕ) [NeZero n] :
    so3CyclicSubgroup n = (cyclicSubgroup (2 * n)).map toSO3 := (rfl)

theorem so3DihedralSubgroup_def (n : ℕ) [NeZero n] :
    so3DihedralSubgroup n = (binaryDihedralSubgroup n).map toSO3 := (rfl)

theorem so3TetrahedralSubgroup_def :
    so3TetrahedralSubgroup = binaryTetrahedralSubgroup.map toSO3 := (rfl)

theorem so3OctahedralSubgroup_def :
    so3OctahedralSubgroup = binaryOctahedralSubgroup.map toSO3 := (rfl)

theorem so3IcosahedralSubgroup_def :
    so3IcosahedralSubgroup = binaryIcosahedralSubgroup.map toSO3 := (rfl)

theorem comap_toSO3_so3CyclicSubgroup (n : ℕ) [NeZero n] :
    (so3CyclicSubgroup n).comap toSO3 = cyclicSubgroup (2 * n) :=
  comap_toSO3_map_of_spinNegOne_mem
    ((spinNegOne_mem_cyclicSubgroup_iff (2 * n)).mpr (even_two_mul n))

theorem comap_toSO3_so3DihedralSubgroup (n : ℕ) [NeZero n] :
    (so3DihedralSubgroup n).comap toSO3 = binaryDihedralSubgroup n :=
  comap_toSO3_map_of_spinNegOne_mem (spinNegOne_mem_binaryDihedralSubgroup n)

theorem comap_toSO3_so3TetrahedralSubgroup :
    so3TetrahedralSubgroup.comap toSO3 = binaryTetrahedralSubgroup :=
  comap_toSO3_map_of_spinNegOne_mem spinNegOne_mem_binaryTetrahedralSubgroup

theorem comap_toSO3_so3OctahedralSubgroup :
    so3OctahedralSubgroup.comap toSO3 = binaryOctahedralSubgroup :=
  comap_toSO3_map_of_spinNegOne_mem spinNegOne_mem_binaryOctahedralSubgroup

theorem comap_toSO3_so3IcosahedralSubgroup :
    so3IcosahedralSubgroup.comap toSO3 = binaryIcosahedralSubgroup :=
  comap_toSO3_map_of_spinNegOne_mem spinNegOne_mem_binaryIcosahedralSubgroup

private lemma finite_map_of_finite {G : Subgroup SU2} [Finite G] : Finite (G.map toSO3) :=
  Finite.of_surjective (fun g : G ↦ ⟨toSO3 g.1, Subgroup.mem_map_of_mem _ g.2⟩)
    fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩

instance instFiniteSO3CyclicSubgroup (n : ℕ) [NeZero n] : Finite (so3CyclicSubgroup n) := by
  rw [so3CyclicSubgroup_def]; exact finite_map_of_finite

instance instFiniteSO3DihedralSubgroup (n : ℕ) [NeZero n] : Finite (so3DihedralSubgroup n) := by
  rw [so3DihedralSubgroup_def]; exact finite_map_of_finite

instance instFiniteSO3TetrahedralSubgroup : Finite so3TetrahedralSubgroup := by
  rw [so3TetrahedralSubgroup_def]; exact finite_map_of_finite

instance instFiniteSO3OctahedralSubgroup : Finite so3OctahedralSubgroup := by
  rw [so3OctahedralSubgroup_def]; exact finite_map_of_finite

instance instFiniteSO3IcosahedralSubgroup : Finite so3IcosahedralSubgroup := by
  rw [so3IcosahedralSubgroup_def]; exact finite_map_of_finite

@[simp] theorem natCard_so3CyclicSubgroup (n : ℕ) [NeZero n] :
    Nat.card (so3CyclicSubgroup n) = n := by
  rw [so3CyclicSubgroup_def]
  have h := natCard_map_toSO3_of_spinNegOne_mem
    ((spinNegOne_mem_cyclicSubgroup_iff (2 * n)).mpr (even_two_mul n))
  rw [natCard_cyclicSubgroup] at h; omega

@[simp] theorem natCard_so3DihedralSubgroup (n : ℕ) [NeZero n] :
    Nat.card (so3DihedralSubgroup n) = 2 * n := by
  rw [so3DihedralSubgroup_def]
  have h := natCard_map_toSO3_of_spinNegOne_mem (spinNegOne_mem_binaryDihedralSubgroup n)
  rw [natCard_binaryDihedralSubgroup] at h; omega

@[simp] theorem natCard_so3TetrahedralSubgroup : Nat.card so3TetrahedralSubgroup = 12 := by
  rw [so3TetrahedralSubgroup_def]
  have h := natCard_map_toSO3_of_spinNegOne_mem spinNegOne_mem_binaryTetrahedralSubgroup
  rw [natCard_binaryTetrahedralSubgroup] at h; omega

@[simp] theorem natCard_so3OctahedralSubgroup : Nat.card so3OctahedralSubgroup = 24 := by
  rw [so3OctahedralSubgroup_def]
  have h := natCard_map_toSO3_of_spinNegOne_mem spinNegOne_mem_binaryOctahedralSubgroup
  rw [natCard_binaryOctahedralSubgroup] at h; omega

@[simp] theorem natCard_so3IcosahedralSubgroup : Nat.card so3IcosahedralSubgroup = 60 := by
  rw [so3IcosahedralSubgroup_def]
  have h := natCard_map_toSO3_of_spinNegOne_mem spinNegOne_mem_binaryIcosahedralSubgroup
  rw [natCard_binaryIcosahedralSubgroup] at h; omega

/-- Canonical isomorphism `so3DihedralSubgroup n ≃* DihedralGroup n`. -/
noncomputable def so3DihedralSubgroupEquiv (n : ℕ) [NeZero n] :
    so3DihedralSubgroup n ≃* DihedralGroup n := by
  let ψ : QuaternionGroup n →* so3DihedralSubgroup n :=
    MonoidHom.codRestrict (toSO3.comp (binaryDihedralHom n)) (so3DihedralSubgroup n) fun x ↦ by
      rw [so3DihedralSubgroup_def]
      exact ⟨binaryDihedralHom n x, binaryDihedralHom_mem_binaryDihedralSubgroup n x, rfl⟩
  have hsurj : Function.Surjective ψ := fun ⟨_, g, hg, rfl⟩ ↦ by
    obtain ⟨x, hx⟩ := (binaryDihedralEquiv n).surjective ⟨g, hg⟩
    have hx' := congrArg (fun t : binaryDihedralSubgroup n ↦ (t : SU2)) hx
    rw [coe_binaryDihedralEquiv] at hx'
    exact ⟨x, Subtype.ext (congrArg toSO3 hx')⟩
  have hker : ψ.ker = Subgroup.zpowers (QuaternionGroup.a n) := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change toSO3 (binaryDihedralHom n x) = 1 ↔ x ∈ Subgroup.zpowers (QuaternionGroup.a n)
    rw [← MonoidHom.mem_ker, mem_ker_toSO3_iff]
    have han : binaryDihedralHom n (QuaternionGroup.a n) = spinNegOne := by
      rw [binaryDihedralHom_a, spinNegOne_def]; congr 1; ext
      exact ZMod.coe_toCircle_natCast_self n
    rw [← map_one (binaryDihedralHom n), ← han, (binaryDihedralHom_injective n).eq_iff,
      (binaryDihedralHom_injective n).eq_iff]
    constructor
    · rintro (rfl | rfl); exacts [one_mem _, Subgroup.mem_zpowers _]
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hsq : (QuaternionGroup.a n : QuaternionGroup n) ^ (2 : ℤ) = 1 := by
        rw [zpow_two, QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
          QuaternionGroup.a_zero]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; rw [← two_mul, _root_.zpow_mul, hsq, _root_.one_zpow]
      · right; rw [_root_.zpow_add, _root_.zpow_mul, hsq, _root_.one_zpow, one_mul, zpow_one]
  exact (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans (QuaternionGroup.quotientZPowersAMulEquiv n))

/-- The subgroup `so3DihedralSubgroup 2 ≤ SO(3)` is a Klein four-group. -/
theorem isKleinFour_so3DihedralSubgroup_two : IsKleinFour (so3DihedralSubgroup 2) :=
  (so3DihedralSubgroupEquiv 2).symm.isKleinFour

/-- Canonical isomorphism
`so3DihedralSubgroup 2 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
noncomputable def so3DihedralSubgroupTwoMulEquiv :
    so3DihedralSubgroup 2 ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (so3DihedralSubgroupEquiv 2).trans
    { toFun := fun
        | .r i => (Multiplicative.ofAdd i, 1)
        | .sr i => (Multiplicative.ofAdd i, Multiplicative.ofAdd 1)
      invFun := fun (a, b) ↦
        if Multiplicative.toAdd b = 0 then .r (Multiplicative.toAdd a)
        else .sr (Multiplicative.toAdd a)
      left_inv := by rintro (i | i) <;> simp
      right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
      map_mul' := by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide }

/-- Canonical isomorphism `so3CyclicSubgroup n ≃* Multiplicative (ZMod n)`. -/
noncomputable def so3CyclicSubgroupEquiv (n : ℕ) [NeZero n] :
    so3CyclicSubgroup n ≃* Multiplicative (ZMod n) := by
  let ψ : Multiplicative (ZMod (2 * n)) →* so3CyclicSubgroup n :=
    MonoidHom.codRestrict (toSO3.comp (cyclicHom (2 * n))) (so3CyclicSubgroup n) fun x ↦ by
      rw [so3CyclicSubgroup_def]
      exact ⟨cyclicHom (2 * n) x, ⟨x, rfl⟩, rfl⟩
  have hsurj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
    rw [so3CyclicSubgroup_def] at hy
    obtain ⟨g, hg, rfl⟩ := hy
    obtain ⟨j, rfl⟩ := (mem_cyclicSubgroup_iff (2 * n)).mp hg
    exact ⟨Multiplicative.ofAdd j, rfl⟩
  let proj : Multiplicative (ZMod (2 * n)) →* Multiplicative (ZMod n) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom (dvd_mul_left n 2) (ZMod n))
  have hproj_surj : Function.Surjective proj := fun y ↦ by
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective (dvd_mul_left n 2) (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩
  have hker : ψ.ker = proj.ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
    change toSO3 (torusHom (ZMod.toCircle (Multiplicative.toAdd x))) = 1 ↔ proj x = 1
    rw [← MonoidHom.mem_ker, mem_ker_toSO3_iff]
    have hm : ZMod.toCircle (Multiplicative.toAdd x) = 1 ∨
        ZMod.toCircle (Multiplicative.toAdd x) = -1 ↔
        Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = (n : ZMod (2 * n)) := by
      have hn : ZMod.toCircle (n : ZMod (2 * n)) = -1 := by
        ext; exact ZMod.coe_toCircle_natCast_self n
      nth_rw 1 [← AddChar.map_zero_eq_one (ZMod.toCircle (N := 2 * n))]
      rw [← hn, ZMod.injective_toCircle.eq_iff, ZMod.injective_toCircle.eq_iff]
    have hpi : proj x = 1 ↔
        Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = (n : ZMod (2 * n)) := by
      change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_left n 2) (ZMod n)
        (Multiplicative.toAdd x)) = 1 ↔ _
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
      conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), map_natCast,
        ZMod.natCast_eq_zero_iff]
      constructor
      · intro hdvd
        have hlt : (Multiplicative.toAdd x).val < 2 * n := ZMod.val_lt _
        obtain ⟨k, hk⟩ := hdvd
        have hklt : k < 2 := by nlinarith [NeZero.pos n]
        interval_cases k
        · left; rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hk]; simp
        · right; rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hk]; simp
      · rintro (h0 | hn')
        · rw [h0, ZMod.val_zero]; exact dvd_zero _
        · rw [hn', ZMod.val_natCast, Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)]
    rw [hpi]
    constructor
    · rintro (h1 | h2)
      · exact hm.mp (Or.inl (torusHom_injective (by simpa using h1)))
      · exact hm.mp (Or.inr (torusHom_injective (by simpa [spinNegOne_def] using h2)))
    · intro h
      rcases hm.mpr h with h1 | h2
      · left; rw [h1, map_one]
      · right; rw [h2, spinNegOne_def]
  exact (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj))

instance instIsCyclicSO3CyclicSubgroup (n : ℕ) [NeZero n] : IsCyclic (so3CyclicSubgroup n) :=
  isCyclic_of_surjective _ (so3CyclicSubgroupEquiv n).symm.surjective

end SO3Subgroups

/-! ### 4. Quaternionic Vector Action Bridge -/

section QuatActionBridge

/-- Map `x : Fin 3 → ℝ` to the pure quaternion `0 + x₂ i + x₁ j + x₀ k` aligned with `pauli`. -/
def quatOfVec3 (x : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, x 2, x 1, x 0⟩

@[simp] theorem quatOfVec3_re (x : Fin 3 → ℝ) : (quatOfVec3 x).re = 0 := (rfl)

@[simp] theorem quatOfVec3_imI (x : Fin 3 → ℝ) : (quatOfVec3 x).imI = x 2 := (rfl)

@[simp] theorem quatOfVec3_imJ (x : Fin 3 → ℝ) : (quatOfVec3 x).imJ = x 1 := (rfl)

@[simp] theorem quatOfVec3_imK (x : Fin 3 → ℝ) : (quatOfVec3 x).imK = x 0 := (rfl)

theorem quatOfVec3_injective : Function.Injective quatOfVec3 := fun _ _ h ↦ by
  ext i; fin_cases i
  · exact congrArg QuaternionAlgebra.imK h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imI h

theorem pauli_eq_neg_i_smul_toComplexMatrix (x : Fin 3 → ℝ) :
    TauCeti.pauli x = (-Complex.I) • Quaternion.toComplexMatrix (quatOfVec3 x) := by
  rw [TauCeti.pauli_apply, Quaternion.toComplexMatrix_apply, quatOfVec3]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- Under `quatOfVec3`, the Pauli rotation `toSO3 (unitaryEquivSpecialUnitaryGroup q)` acts on
`x : Fin 3 → ℝ` by pure-quaternion conjugation `q * quatOfVec3 x * star q`. -/
theorem quatOfVec3_toSO3_mulVec (q : unitary ℍ[ℝ]) (x : Fin 3 → ℝ) :
    quatOfVec3 ((toSO3 (Quaternion.unitaryEquivSpecialUnitaryGroup q) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = (q : ℍ[ℝ]) * quatOfVec3 x * star (q : ℍ[ℝ]) := by
  apply Quaternion.toComplexMatrix_injective
  apply smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (neg_ne_zero.mpr Complex.I_ne_zero)
  dsimp only
  rw [← pauli_eq_neg_i_smul_toComplexMatrix, coe_toSO3, TauCeti.pauli_pauliRotation_mulVec]
  simp only [Submonoid.coe_inclusion, Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply,
    map_mul, map_star, Matrix.mul_smul, Matrix.smul_mul, pauli_eq_neg_i_smul_toComplexMatrix]

end QuatActionBridge

end TauCeti.SU2

end
