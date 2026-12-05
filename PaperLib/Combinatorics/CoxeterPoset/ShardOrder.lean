module

public import PaperLib.Combinatorics.CoxeterPoset.WeakLattice
public import PaperLib.Order.MobiusInversion.Inversion
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Shard Intersection Order, Lower-Interval Isomorphism, and Möbius Function

Purely algebraic theory of Reading's shard intersection order on any Coxeter system
`cs : CoxeterSystem M W`: parabolic projection lattice homomorphisms (`cs.parabolicProj`,
`cs.leftParabolicProj`), shard subgroups `cs.shardSubgroup`, the shard intersection partial order
`cs.ShardLE` and bundled poset `cs.ShardPoset`, Reading's lower-interval order isomorphism
`cs.shardIicOrderIso` and strict descent-count monotonicity `cs.shardRank_lt_of_shardLT`,
Reading's shard Möbius function formula `cs.mu_shardPoset_bot`, and concrete witnesses on
`TauCeti.permCoxeterSystem 3`.

## Main declarations

* `CoxeterSystem.leftParabolicProj`, `CoxeterSystem.shardSubgroup`, `CoxeterSystem.ShardLE`,
  `CoxeterSystem.ShardPoset`, `CoxeterSystem.parabolicSystem_shardLE_iff`: left-weak parabolic
  projection, shard subgroups, and shard intersection partial order.
* `CoxeterSystem.mem_parabolic_of_rightWeakLE`, `CoxeterSystem.parabolicProj_mono`,
  `CoxeterSystem.parabolicProj_inf`, `CoxeterSystem.parabolicProj_rightWeakLE_iff`,
  `CoxeterSystem.parabolicProj_sup`, `CoxeterSystem.leftParabolicProj_inf`,
  `CoxeterSystem.leftParabolicProj_sup`: parabolic projection lattice homomorphisms.
* `CoxeterSystem.shardIntervalProj`, `CoxeterSystem.leftInversions_inter_shardSubgroup`,
  `CoxeterSystem.shardIntervalProj_inf`, `CoxeterSystem.shardIntervalProj_sup`,
  `CoxeterSystem.shardIntervalLift`, `CoxeterSystem.shardSubgroup_shardIntervalLift`,
  `CoxeterSystem.shardIicOrderIso`, `CoxeterSystem.shardRank_lt_of_shardLT`: Reading's
  lower-interval isomorphism and strict descent-count monotonicity.
* `CoxeterSystem.mu_shardPoset_bot`: Reading's shard Möbius function formula on finite Coxeter
  groups.
* `CoxeterSystem.exists_shardOrder_witness_permCoxeterSystem`: concrete witnesses on `S₃`.

## References

* N. Reading, *Noncrossing partitions and the shard intersection order*, J. Algebraic Combin. 33
  (2011), 483–530.
* C. Stump, H. Thomas, and N. Williams, *Cataland: Why the Fuss?*, Mem. Amer. Math. Soc.,
  Section 4.7.
-/

public section

namespace CoxeterSystem

/-! ### Compatibility of `cs.parabolicSystem` with reflections, inversions, and weak orders -/

section ParabolicSystemCompat
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma conj_injective (u : W) : Function.Injective (fun t : W ↦ u * t * u⁻¹) := fun _ _ h ↦
  by simpa [mul_assoc] using congrArg (fun z ↦ u⁻¹ * z * u) h

private lemma parabolicSystem_isReflection_iff (J : Set B) (t : cs.parabolic J) :
    (cs.parabolicSystem J).IsReflection t ↔ cs.IsReflection t.1 := by
  refine ⟨fun ⟨x, i, hx⟩ ↦ ⟨x.1, i.1, by simp [hx]⟩, fun ht ↦ ?_⟩
  have hne : cs.length t.1 ≠ 0 := by simpa using ht.length_mul_right_ne 1
  have hi : t.1 ∈ cs.leftInversions t.1 :=
    cs.mem_leftInversions.mpr ⟨ht, by rw [ht.mul_self, cs.length_one]; omega⟩
  obtain ⟨ω, hred, hωJ, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic t.2
  rw [← hprod, cs.leftInversions_eq_setOf_mem_leftInvSeq hred] at hi
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
  rw [cs.length_leftInvSeq] at hk; rw [cs.getElem_leftInvSeq ω k hk] at hget
  exact ⟨⟨cs.wordProd (ω.take k),
      cs.wordProd_mem_parabolic fun i h ↦ hωJ i (List.mem_of_mem_take h)⟩,
    ⟨ω[k], hωJ _ (List.getElem_mem hk)⟩, Subtype.ext (by simpa [← hprod] using hget.symm)⟩

private lemma parabolicSystem_isRightDescent_iff (J : Set B) (x : cs.parabolic J) (i : J) :
    (cs.parabolicSystem J).IsRightDescent x i ↔ cs.IsRightDescent x.1 i.1 := by
  simp [IsRightDescent]

private lemma parabolicSystem_leftInversions (J : Set B) (x : cs.parabolic J) :
    Subtype.val '' (cs.parabolicSystem J).leftInversions x = cs.leftInversions x.1 := by
  ext t; exact ⟨fun ⟨_, ht', h⟩ ↦ h ▸ by
      simpa [IsLeftInversion, cs.parabolicSystem_isReflection_iff] using ht',
    fun ht ↦ ⟨⟨t, cs.leftInversions_subset_parabolic x.2 ht⟩,
      by simpa [IsLeftInversion, cs.parabolicSystem_isReflection_iff] using ht, rfl⟩⟩

/-- Right weak order in `cs.parabolicSystem J` coincides with the ambient right weak order. -/
@[simp] theorem parabolicSystem_rightWeakLE_iff (J : Set B) (x y : cs.parabolic J) :
    (cs.parabolicSystem J).RightWeakLE x y ↔ cs.RightWeakLE x.1 y.1 := by
  rw [(cs.parabolicSystem J).rightWeakLE_iff, cs.rightWeakLE_iff]; simp

/-- Standard parabolic subgroups are downward-closed in the right weak order. -/
theorem mem_parabolic_of_rightWeakLE {J : Set B} {u v : W}
    (huv : cs.RightWeakLE u v) (hv : v ∈ cs.parabolic J) : u ∈ cs.parabolic J := by
  have h : cs.leftInversions (cs.parabolicProj J u) = cs.leftInversions u := by
    rw [cs.leftInversions_parabolicProj, Set.inter_eq_left.mpr
      ((cs.rightWeakLE_iff_leftInversions_subset.mp huv).trans
        (cs.leftInversions_subset_parabolic hv))]
  exact cs.leftInversions_injective h ▸ cs.parabolicProj_mem J u

/-- Every right descent index of an element of `cs.parabolic J` belongs to `J`. -/
theorem mem_of_isRightDescent_of_mem_parabolic {J : Set B} {x : W}
    (hx : x ∈ cs.parabolic J) {i : B} (hi : cs.IsRightDescent x i) : i ∈ J :=
  cs.simple_mem_parabolic_iff.mp
    (cs.simple_mem_parabolic_of_isLeftDescent (inv_mem hx) (cs.isLeftDescent_inv_iff.mpr hi))

private lemma eq_longestElement_of_forall_isRightDescent [Finite W] {x : W}
    (hx : ∀ i : B, cs.IsRightDescent x i) : x = cs.longestElement :=
  inv_mul_eq_one.mp (by_contra fun hne ↦ by
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hm := cs.mem_leftInversions.mpr ((cs.isLeftInversion_simple_iff_isLeftDescent _ _).mpr hi)
    rw [cs.leftInversions_mul_longestElement] at hm
    exact hm.2 (cs.mem_leftInversions.mpr
      ((cs.isLeftInversion_simple_iff_isLeftDescent _ _).mpr
        (cs.isLeftDescent_inv_iff.mpr (hx i)))))

private lemma leftInversions_parabolicSystem_longestElement [Finite W] (J : Set B) :
    cs.leftInversions ((cs.parabolicSystem J).longestElement : W) =
      {t : W | cs.IsReflection t} ∩ (cs.parabolic J : Set W) := by
  rw [← cs.parabolicSystem_leftInversions J (cs.parabolicSystem J).longestElement,
    (cs.parabolicSystem J).leftInversions_longestElement]
  ext t; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun ⟨t', ht', h⟩ ↦ h ▸ ⟨(cs.parabolicSystem_isReflection_iff J t').mp ht', t'.2⟩,
    fun ⟨ht, htJ⟩ ↦ ⟨⟨t, htJ⟩, (cs.parabolicSystem_isReflection_iff J ⟨t, htJ⟩).mpr ht, rfl⟩⟩
end ParabolicSystemCompat

/-! ### Parabolic projection lattice homomorphisms -/

section ParabolicProjLattice
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The parabolic projection `cs.parabolicProj J` is monotone for the right weak order. -/
theorem parabolicProj_mono (J : Set B) {x y : W} (hxy : cs.RightWeakLE x y) :
    cs.RightWeakLE (cs.parabolicProj J x) (cs.parabolicProj J y) :=
  (cs.rightWeakLE_parabolicProj_iff (cs.parabolicProj_mem J x)).mpr
    ((cs.parabolicProj_rightWeakLE J x).trans hxy)

/-- `cs.parabolicProj J` preserves binary meets in the right weak order on any Coxeter system. -/
theorem parabolicProj_inf (J : Set B) (x y : W) :
    cs.parabolicProj J (cs.rightWeakInf x y) =
      cs.rightWeakInf (cs.parabolicProj J x) (cs.parabolicProj J y) := by
  have hm := cs.mem_parabolic_of_rightWeakLE
    (cs.rightWeakInf_le_left (cs.parabolicProj J x) (cs.parabolicProj J y))
    (cs.parabolicProj_mem J x)
  refine (cs.le_rightWeakInf (cs.parabolicProj_mono J (cs.rightWeakInf_le_left x y))
    (cs.parabolicProj_mono J (cs.rightWeakInf_le_right x y))).antisymm ?_
  rw [cs.rightWeakLE_parabolicProj_iff hm, cs.le_rightWeakInf_iff]
  exact ⟨(cs.rightWeakInf_le_left _ _).trans (cs.parabolicProj_rightWeakLE J x),
    (cs.rightWeakInf_le_right _ _).trans (cs.parabolicProj_rightWeakLE J y)⟩

private lemma conj_refl_sdiff_parabolic {J : Set B} {x : W} (hx : x ∈ cs.parabolic J) :
    (fun t ↦ x * t * x⁻¹) '' ({t : W | cs.IsReflection t} \ (cs.parabolic J : Set W)) =
      {t : W | cs.IsReflection t} \ (cs.parabolic J : Set W) := by
  ext t; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun ⟨_, ⟨hr, hrJ⟩, h⟩ ↦ h ▸ ⟨hr.conj x, fun hm ↦
      hrJ (by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hx) hm) hx)⟩,
    fun ⟨ht, htJ⟩ ↦ ⟨x⁻¹ * t * x, ⟨by simpa using ht.conj x⁻¹, fun hm ↦
      htJ (by simpa [mul_assoc] using mul_mem (mul_mem hx hm) (inv_mem hx))⟩, by group⟩⟩

/-- Right-adjoint Galois connection for `cs.parabolicProj J` when `[Finite W]`: for
`x ∈ cs.parabolic J`, `cs.parabolicProj J w ≤_R x ↔ w ≤_R x * w₀J⁻¹ * cs.longestElement`. -/
theorem parabolicProj_rightWeakLE_iff [Finite W] {J : Set B} {x w : W} (hx : x ∈ cs.parabolic J) :
    cs.RightWeakLE (cs.parabolicProj J w) x ↔
      cs.RightWeakLE w
        (x * (((cs.parabolicSystem J).longestElement : W)⁻¹ * cs.longestElement)) := by
  classical
  let w₀J : W := ((cs.parabolicSystem J).longestElement : W)
  have hle := cs.rightWeakLE_longestElement w₀J
  have hunion := cs.leftInversions_eq_union_of_rightWeakLE hle
  have hdisj := cs.disjoint_leftInversions_of_rightWeakLE hle
  rw [cs.leftInversions_longestElement,
    cs.leftInversions_parabolicSystem_longestElement J] at hunion
  rw [cs.leftInversions_parabolicSystem_longestElement J] at hdisj
  have himg : (fun t ↦ w₀J * t * w₀J⁻¹) '' cs.leftInversions (w₀J⁻¹ * cs.longestElement) =
      {t : W | cs.IsReflection t} \ (cs.parabolic J : Set W) := Set.ext fun t ↦
    ⟨fun ht ↦ ⟨hunion.symm ▸ Or.inr ht,
        fun htJ ↦ Set.disjoint_left.mp hdisj ⟨hunion.symm ▸ Or.inr ht, htJ⟩ ht⟩,
      fun ⟨htT, htJ⟩ ↦ (hunion ▸ htT).resolve_left fun h ↦ htJ h.2⟩
  have hw₀c : cs.leftInversions (w₀J⁻¹ * cs.longestElement) =
      {t : W | cs.IsReflection t} \ (cs.parabolic J : Set W) :=
    Set.image_injective.mpr (conj_injective w₀J)
      (himg.trans (cs.conj_refl_sdiff_parabolic ((cs.parabolicSystem J).longestElement).2).symm)
  have hmul : cs.leftInversions (x * (w₀J⁻¹ * cs.longestElement)) =
      cs.leftInversions x ∪ ({t : W | cs.IsReflection t} \ (cs.parabolic J : Set W)) := by
    rw [cs.leftInversions_mul, hw₀c, cs.conj_refl_sdiff_parabolic hx]
    have hd : Disjoint (cs.leftInversions x)
        ({t : W | cs.IsReflection t} \ (cs.parabolic J : Set W)) :=
      Set.disjoint_left.mpr fun _ htx hts ↦ hts.2 (cs.leftInversions_subset_parabolic hx htx)
    exact hd.symmDiff_eq_sup
  rw [cs.rightWeakLE_iff_leftInversions_subset, cs.rightWeakLE_iff_leftInversions_subset,
    cs.leftInversions_parabolicProj, hmul]
  exact ⟨fun h t htw ↦ if htJ : t ∈ cs.parabolic J then Or.inl (h ⟨htw, htJ⟩)
      else Or.inr ⟨cs.isReflection_of_mem_leftInversions htw, htJ⟩,
    fun h t ⟨htw, htJ⟩ ↦ (h htw).resolve_right fun hts ↦ hts.2 htJ⟩

/-- `cs.parabolicProj J` preserves binary joins in the right weak order when `[Finite W]`. -/
theorem parabolicProj_sup [Finite W] (J : Set B) (x y : W) :
    cs.parabolicProj J (cs.rightWeakSup x y) =
      cs.rightWeakSup (cs.parabolicProj J x) (cs.parabolicProj J y) := by
  have hle : ∀ z, cs.RightWeakLE (cs.parabolicProj J z)
      ((cs.parabolicSystem J).longestElement : W) := fun z ↦
    (cs.parabolicSystem_rightWeakLE_iff J ⟨_, cs.parabolicProj_mem J z⟩ _).mp
      ((cs.parabolicSystem J).rightWeakLE_longestElement _)
  have hs := cs.mem_parabolic_of_rightWeakLE (cs.rightWeakSup_le (hle x) (hle y))
    ((cs.parabolicSystem J).longestElement).2
  refine RightWeakLE.antisymm ?_ (cs.rightWeakSup_le
    (cs.parabolicProj_mono J (cs.le_rightWeakSup_left x y))
    (cs.parabolicProj_mono J (cs.le_rightWeakSup_right x y)))
  rw [cs.parabolicProj_rightWeakLE_iff hs, cs.rightWeakSup_le_iff,
    ← cs.parabolicProj_rightWeakLE_iff hs, ← cs.parabolicProj_rightWeakLE_iff hs]
  exact ⟨cs.le_rightWeakSup_left _ _, cs.le_rightWeakSup_right _ _⟩

/-- The left-weak parabolic projection of `w` onto `cs.parabolic J`. -/
noncomputable def leftParabolicProj (J : Set B) (w : W) : W := (cs.parabolicProj J w⁻¹)⁻¹

/-- Definitional unfolding of `CoxeterSystem.leftParabolicProj`. -/
theorem leftParabolicProj_def (J : Set B) (w : W) :
    cs.leftParabolicProj J w = (cs.parabolicProj J w⁻¹)⁻¹ := (rfl)

/-- The left-weak parabolic projection lies in `cs.parabolic J`. -/
theorem leftParabolicProj_mem (J : Set B) (w : W) :
    cs.leftParabolicProj J w ∈ cs.parabolic J := inv_mem (cs.parabolicProj_mem J w⁻¹)

/-- The left-weak parabolic projection equals `(cs.minimalCosetRep J w)⁻¹ * w`. -/
theorem leftParabolicProj_eq_minimalCosetRep_inv_mul (J : Set B) (w : W) :
    cs.leftParabolicProj J w = (cs.minimalCosetRep J w)⁻¹ * w := by
  have hrep : w * cs.parabolicProj J w⁻¹ = cs.minimalCosetRep J w :=
    cs.eq_minimalCosetRep_iff.mpr ⟨cs.isMinimalCosetRep_iff.mpr fun i hi ↦ by
      have h := cs.not_isLeftDescent_parabolicProj_inv_mul J w⁻¹ hi
      rwa [← cs.isRightDescent_inv_iff, mul_inv_rev, inv_inv, inv_inv] at h,
      by simpa [mul_assoc] using cs.parabolicProj_mem J w⁻¹⟩
  rw [leftParabolicProj, ← hrep, mul_inv_rev, inv_mul_cancel_right]

/-- Every element lies above its left-weak parabolic projection in the left weak order. -/
theorem leftParabolicProj_leftWeakLE (J : Set B) (w : W) :
    cs.LeftWeakLE (cs.leftParabolicProj J w) w := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, leftParabolicProj, inv_inv]
  exact cs.parabolicProj_rightWeakLE J w⁻¹

/-- Right inversions of `cs.leftParabolicProj J w` equal `cs.rightInversions w ∩ cs.parabolic J`. -/
theorem rightInversions_leftParabolicProj (J : Set B) (w : W) :
    cs.rightInversions (cs.leftParabolicProj J w) =
      cs.rightInversions w ∩ (cs.parabolic J : Set W) := by
  rw [cs.rightInversions_eq_leftInversions_inv, leftParabolicProj, inv_inv,
    cs.leftInversions_parabolicProj, cs.rightInversions_eq_leftInversions_inv]

/-- `cs.leftParabolicProj J` preserves binary meets in the left weak order. -/
theorem leftParabolicProj_inf (J : Set B) (x y : W) :
    cs.leftParabolicProj J (cs.leftWeakInf x y) =
      cs.leftWeakInf (cs.leftParabolicProj J x) (cs.leftParabolicProj J y) := by
  simp only [leftParabolicProj, cs.inv_leftWeakInf, cs.parabolicProj_inf, cs.inv_rightWeakInf]

/-- `cs.leftParabolicProj J` preserves binary joins in the left weak order when `[Finite W]`. -/
theorem leftParabolicProj_sup [Finite W] (J : Set B) (x y : W) :
    cs.leftParabolicProj J (cs.leftWeakSup x y) =
      cs.leftWeakSup (cs.leftParabolicProj J x) (cs.leftParabolicProj J y) := by
  simp only [leftParabolicProj, cs.inv_leftWeakSup, cs.parabolicProj_sup, cs.inv_rightWeakSup]
end ParabolicProjLattice

/-! ### Shard subgroups, `ShardLE`, and `ShardPoset` -/

section ShardSubgroupAndOrder
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The shard subgroup of `w : W`: generated by `w * cs.simple i * w⁻¹` over right descents `i`. -/
def shardSubgroup (w : W) : Subgroup W :=
  Subgroup.closure {t : W | ∃ i : B, cs.IsRightDescent w i ∧ t = w * cs.simple i * w⁻¹}

/-- Definitional unfolding of `CoxeterSystem.shardSubgroup`. -/
theorem shardSubgroup_def (w : W) : cs.shardSubgroup w =
    Subgroup.closure {t : W | ∃ i : B, cs.IsRightDescent w i ∧ t = w * cs.simple i * w⁻¹} := (rfl)

/-- `cs.shardSubgroup w` is the `w`-conjugate of `cs.parabolic {i | cs.IsRightDescent w i}`. -/
theorem shardSubgroup_eq_map_parabolic (w : W) : cs.shardSubgroup w =
    (cs.parabolic {i : B | cs.IsRightDescent w i}).map (MulAut.conj w).toMonoidHom := by
  refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.mpr
    (cs.parabolic_le_iff.mpr fun i hi ↦ Subgroup.subset_closure ⟨i, hi, rfl⟩))
  rw [shardSubgroup, Subgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩; exact ⟨cs.simple i, cs.simple_mem_parabolic hi, rfl⟩

/-- `cs.shardSubgroup w` also equals the `cs.minimalCosetRep K w`-conjugate of `cs.parabolic K`. -/
theorem shardSubgroup_eq_map_parabolic_minimalCosetRep (w : W) :
    cs.shardSubgroup w = (cs.parabolic {i : B | cs.IsRightDescent w i}).map
      (MulAut.conj (cs.minimalCosetRep {i : B | cs.IsRightDescent w i} w)).toMonoidHom := by
  let K := {i : B | cs.IsRightDescent w i}; let wK := cs.minimalCosetRep K w
  have hp : wK⁻¹ * w ∈ cs.parabolic K := by
    simpa [mul_assoc] using inv_mem (cs.inv_mul_minimalCosetRep_mem K w)
  rw [cs.shardSubgroup_eq_map_parabolic]; ext t
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨(wK⁻¹ * w) * x * (wK⁻¹ * w)⁻¹, mul_mem (mul_mem hp hx) (inv_mem hp),
      by dsimp only [wK, K]; rw [← h]; group⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨(wK⁻¹ * w)⁻¹ * y * (wK⁻¹ * w), mul_mem (mul_mem (inv_mem hp) hy) hp,
      by dsimp only [wK, K] at h ⊢; rw [← h]; group⟩⟩

/-- The shard subgroup of `1` is `⊥`. -/
@[simp] theorem shardSubgroup_one : cs.shardSubgroup 1 = ⊥ := by
  rw [cs.shardSubgroup_eq_map_parabolic, show {i : B | cs.IsRightDescent 1 i} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun i ↦ cs.not_isRightDescent_one i,
    cs.parabolic_empty, Subgroup.map_bot]

/-- The shard subgroup of `cs.longestElement` in a finite Coxeter system is `⊤`. -/
@[simp] theorem shardSubgroup_longestElement [Finite W] : cs.shardSubgroup cs.longestElement = ⊤ :=
  by rw [cs.shardSubgroup_eq_map_parabolic, show {i : B | cs.IsRightDescent cs.longestElement i} =
      Set.univ from Set.eq_univ_iff_forall.mpr fun i ↦ cs.isLongest_longestElement.isRightDescent i,
      cs.parabolic_univ]
     exact Subgroup.map_top_of_surjective _ (MulAut.conj cs.longestElement).surjective

private lemma parabolicSystem_shardSubgroup_map (J : Set B) (x : cs.parabolic J) :
    ((cs.parabolicSystem J).shardSubgroup x).map (cs.parabolic J).subtype =
      cs.shardSubgroup x.1 := by
  rw [shardSubgroup, shardSubgroup, MonoidHom.map_closure]; congr 1; ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.coe_subtype]
  exact ⟨fun ⟨_, ⟨i, hi, h1⟩, h2⟩ ↦ ⟨i.1, (cs.parabolicSystem_isRightDescent_iff J x i).mp hi,
      by simp [← h2, h1]⟩,
    fun ⟨i, hi, h⟩ ↦ let hiJ := cs.mem_of_isRightDescent_of_mem_parabolic x.2 hi
      ⟨x * (cs.parabolicSystem J).simple ⟨i, hiJ⟩ * x⁻¹,
        ⟨⟨i, hiJ⟩, (cs.parabolicSystem_isRightDescent_iff J x ⟨i, hiJ⟩).mpr hi, rfl⟩, by simp [h]⟩⟩

private lemma parabolicSystem_shardSubgroup_le_iff (J : Set B) (x y : cs.parabolic J) :
    (cs.parabolicSystem J).shardSubgroup x ≤ (cs.parabolicSystem J).shardSubgroup y ↔
      cs.shardSubgroup x.1 ≤ cs.shardSubgroup y.1 := by
  rw [← cs.parabolicSystem_shardSubgroup_map J x, ← cs.parabolicSystem_shardSubgroup_map J y]
  exact ⟨Subgroup.map_mono, fun h g hg ↦ let ⟨_, hg', heq⟩ := h ⟨g, hg, rfl⟩; Subtype.ext heq ▸ hg'⟩

/-- Shard intersection order: `cs.RightWeakLE u v ∧ cs.shardSubgroup u ≤ cs.shardSubgroup v`. -/
def ShardLE (u v : W) : Prop := cs.RightWeakLE u v ∧ cs.shardSubgroup u ≤ cs.shardSubgroup v

/-- Definitional unfolding of `CoxeterSystem.ShardLE`. -/
theorem shardLE_def (u v : W) :
    cs.ShardLE u v = (cs.RightWeakLE u v ∧ cs.shardSubgroup u ≤ cs.shardSubgroup v) := (rfl)

/-- Characterization of `cs.ShardLE u v`. -/
@[grind =] theorem shardLE_iff {u v : W} :
    cs.ShardLE u v ↔ cs.RightWeakLE u v ∧ cs.shardSubgroup u ≤ cs.shardSubgroup v := Iff.rfl
section ShardDot
variable {cs}
/-- Reflexivity of `cs.ShardLE`. -/
@[refl] theorem ShardLE.refl (w : W) : cs.ShardLE w w := ⟨cs.rightWeakLE_refl w, le_rfl⟩

/-- Transitivity of `cs.ShardLE`. -/
theorem ShardLE.trans {u v w : W} (h₁ : cs.ShardLE u v) (h₂ : cs.ShardLE v w) :
    cs.ShardLE u w := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Antisymmetry of `cs.ShardLE`. -/
theorem ShardLE.antisymm {u v : W} (h₁ : cs.ShardLE u v) (h₂ : cs.ShardLE v u) : u = v :=
  h₁.1.antisymm h₂.1
end ShardDot
/-- `1` is the least element of the shard intersection order. -/
@[simp] theorem one_shardLE (w : W) : cs.ShardLE 1 w := ⟨cs.one_rightWeakLE w, by simp⟩

/-- `cs.longestElement` is the greatest element of `cs.ShardLE` when `[Finite W]`. -/
@[simp] theorem shardLE_longestElement [Finite W] (w : W) : cs.ShardLE w cs.longestElement :=
  ⟨cs.rightWeakLE_longestElement w, by simp⟩

/-- The shard intersection order on `cs.parabolicSystem J` restricts the ambient shard order. -/
@[simp] theorem parabolicSystem_shardLE_iff (J : Set B) (x y : cs.parabolic J) :
    (cs.parabolicSystem J).ShardLE x y ↔ cs.ShardLE x.1 y.1 := by
  simp [ShardLE, cs.parabolicSystem_shardSubgroup_le_iff]
end ShardSubgroupAndOrder

section BundledShardPoset
variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
/-- Bundled type wrapper equipping `W` with the shard intersection partial order of `cs`. -/
structure ShardPoset (cs : CoxeterSystem M W) where
  /-- Wrap an element of `W` in `cs.ShardPoset`. -/
  ofElem ::
  /-- The underlying element of `W`. -/
  elem : W
namespace ShardPoset
variable {cs : CoxeterSystem M W}
/-- Two elements of `cs.ShardPoset` are equal if their underlying elements of `W` agree. -/
@[ext (iff := false)] theorem ext {x y : cs.ShardPoset} (h : x.elem = y.elem) : x = y := by
  cases x; cases y; congr

/-- Extensionality characterization of equality in `cs.ShardPoset`. -/
theorem ext_iff {x y : cs.ShardPoset} : x = y ↔ x.elem = y.elem := ⟨congrArg elem, ext⟩

/-- Unwrapping `ShardPoset.ofElem w` returns `w`. -/
@[simp] theorem elem_ofElem (w : W) : (ofElem (cs := cs) w).elem = w := (rfl)

/-- Re-wrapping `a.elem` via `ShardPoset.ofElem` recovers `a`. -/
@[simp] theorem ofElem_elem (a : cs.ShardPoset) : ofElem a.elem = a := (rfl)

/-- Canonical equivalence between `cs.ShardPoset` and `W`. -/
def equiv : cs.ShardPoset ≃ W := ⟨elem, ofElem, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `ShardPoset.equiv`. -/
@[simp] theorem equiv_apply (a : cs.ShardPoset) : equiv a = a.elem := (rfl)

/-- Inverse evaluation of `ShardPoset.equiv`. -/
@[simp] theorem equiv_symm_apply (w : W) : (equiv (cs := cs)).symm w = ofElem w := (rfl)

/-- Partial order instance on `cs.ShardPoset` induced by `cs.ShardLE`. -/
instance instPartialOrder : PartialOrder cs.ShardPoset where
  le a b := cs.ShardLE a.elem b.elem; le_refl a := ShardLE.refl a.elem
  le_trans _ _ _ := ShardLE.trans; le_antisymm _ _ h₁ h₂ := ShardPoset.ext (h₁.antisymm h₂)

/-- Comparison `a ≤ b` in `cs.ShardPoset` is equivalent to `cs.ShardLE a.elem b.elem`. -/
@[simp, grind =] theorem le_iff {a b : cs.ShardPoset} : a ≤ b ↔ cs.ShardLE a.elem b.elem := Iff.rfl

/-- Strict comparison in `cs.ShardPoset`. -/
@[simp] theorem lt_iff {a b : cs.ShardPoset} : a < b ↔ cs.ShardLE a.elem b.elem ∧ a.elem ≠ b.elem :=
  by rw [lt_iff_le_and_ne, le_iff, ne_eq, ShardPoset.ext_iff]

/-- Bottom element instance on `cs.ShardPoset`, given by `1`. -/
instance instOrderBot : OrderBot cs.ShardPoset where
  bot := ofElem 1; bot_le a := cs.one_shardLE a.elem

/-- The underlying element of `⊥ : cs.ShardPoset` is `1`. -/
@[simp] theorem bot_elem : (⊥ : cs.ShardPoset).elem = 1 := (rfl)

/-- Top element instance on `cs.ShardPoset` for `[Finite W]`, given by `cs.longestElement`. -/
noncomputable instance instOrderTop [Finite W] : OrderTop cs.ShardPoset where
  top := ofElem cs.longestElement; le_top a := cs.shardLE_longestElement a.elem

/-- Bounded order structure on `cs.ShardPoset` for `[Finite W]`. -/
noncomputable instance instBoundedOrder [Finite W] : BoundedOrder cs.ShardPoset where

/-- The underlying element of `⊤ : cs.ShardPoset` is `cs.longestElement`. -/
@[simp] theorem top_elem [Finite W] : (⊤ : cs.ShardPoset).elem = cs.longestElement := (rfl)

/-- `cs.ShardPoset` is finite whenever `W` is finite. -/
instance instFinite [Finite W] : Finite cs.ShardPoset := Finite.of_equiv W equiv.symm

/-- `Fintype` instance on `cs.ShardPoset` transported from `W`. -/
instance instFintype [Fintype W] : Fintype cs.ShardPoset := Fintype.ofEquiv W equiv.symm

/-- `DecidableEq` instance on `cs.ShardPoset` transported from `W`. -/
instance instDecidableEq [DecidableEq W] : DecidableEq cs.ShardPoset :=
  fun a b ↦ decidable_of_iff (a.elem = b.elem) ext_iff.symm

/-- `LocallyFiniteOrder` instance on `cs.ShardPoset` when `[Fintype W]`. -/
noncomputable instance instLocallyFiniteOrder [Fintype W] : LocallyFiniteOrder cs.ShardPoset := by
  classical exact Fintype.toLocallyFiniteOrder
end ShardPoset
end BundledShardPoset

/-! ### Reading's lower-interval isomorphism for the shard intersection order -/

section ShardLowerInterval
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma minimalCosetRep_mul_parabolicLongest_eq [Finite W] (v : W) :
    cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v *
        ((cs.parabolicSystem {i : B | cs.IsRightDescent v i}).longestElement : W) = v := by
  let K := {i : B | cs.IsRightDescent v i}
  have hp : (cs.minimalCosetRep K v)⁻¹ * v ∈ cs.parabolic K := by
    simpa [mul_assoc] using inv_mem (cs.inv_mul_minimalCosetRep_mem K v)
  have heq : (⟨_, hp⟩ : cs.parabolic K) = (cs.parabolicSystem K).longestElement :=
    (cs.parabolicSystem K).eq_longestElement_of_forall_isRightDescent fun i ↦ by
      rw [cs.parabolicSystem_isRightDescent_iff]; by_contra hnot
      have hnd := cs.not_isRightDescent_mul_of_isMinimalCosetRep
        (cs.isMinimalCosetRep_minimalCosetRep K v) hp (cs.simple_mem_parabolic i.2) hnot
      rw [mul_inv_cancel_left] at hnd; exact hnd i.2
  rw [← congrArg Subtype.val heq]; exact mul_inv_cancel_left _ v

private lemma disjoint_leftInversions_minimalCosetRep_shardSubgroup [Finite W] (v : W) :
    Disjoint (cs.leftInversions (cs.minimalCosetRep {i | cs.IsRightDescent v i} v))
      (cs.shardSubgroup v : Set W) := by
  let K := {i : B | cs.IsRightDescent v i}; let vK := cs.minimalCosetRep K v
  have hv := cs.minimalCosetRep_mul_parabolicLongest_eq v
  have hle : cs.RightWeakLE vK v := by
    rw [cs.rightWeakLE_iff, ← eq_inv_mul_of_mul_eq hv]
    have h := cs.length_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_minimalCosetRep K v)
      ((cs.parabolicSystem K).longestElement).2; rwa [hv, eq_comm] at h
  have hd := cs.disjoint_leftInversions_of_rightWeakLE hle
  rw [← eq_inv_mul_of_mul_eq hv, cs.leftInversions_parabolicSystem_longestElement K] at hd
  refine Set.disjoint_left.mpr fun t htv htH ↦ ?_
  rw [cs.shardSubgroup_eq_map_parabolic_minimalCosetRep] at htH; obtain ⟨r, hrK, rfl⟩ := htH
  exact Set.disjoint_left.mp hd htv
    ⟨r, ⟨(cs.isReflection_conj_iff vK r).mp (cs.isReflection_of_mem_leftInversions htv), hrK⟩, rfl⟩

/-- The projection `W → cs.parabolic {i | cs.IsRightDescent v i}` attached to `v : W`. -/
noncomputable def shardIntervalProj (v u : W) : cs.parabolic {i : B | cs.IsRightDescent v i} :=
  ⟨cs.parabolicProj {i : B | cs.IsRightDescent v i}
      ((cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v)⁻¹ * u), cs.parabolicProj_mem _ _⟩

/-- Definitional unfolding of `CoxeterSystem.shardIntervalProj`. -/
theorem shardIntervalProj_def (v u : W) : (cs.shardIntervalProj v u : W) =
    cs.parabolicProj {i : B | cs.IsRightDescent v i}
      ((cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v)⁻¹ * u) := (rfl)

/-- Intersecting `cs.leftInversions u` with `cs.shardSubgroup v` recovers the
`cs.minimalCosetRep K v`-conjugate of `cs.leftInversions (cs.shardIntervalProj v u)`. -/
theorem leftInversions_inter_shardSubgroup [Finite W] (v u : W) :
    cs.leftInversions u ∩ (cs.shardSubgroup v : Set W) =
      (fun t ↦ cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v * t *
        (cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v)⁻¹) ''
        cs.leftInversions (cs.shardIntervalProj v u).1 := by
  let vK := cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v
  have hd := cs.disjoint_leftInversions_minimalCosetRep_shardSubgroup v
  have hm : cs.leftInversions u = symmDiff (cs.leftInversions vK)
      ((fun t ↦ vK * t * vK⁻¹) '' cs.leftInversions (vK⁻¹ * u)) := by
    simpa using cs.leftInversions_mul vK (vK⁻¹ * u)
  ext t; simp only [Set.mem_inter_iff, Set.mem_image, shardIntervalProj_def,
    cs.leftInversions_parabolicProj]; rw [hm, Set.mem_symmDiff]
  refine ⟨fun ⟨hsd, htH⟩ ↦ ?_, fun ⟨r, ⟨hr, hrK⟩, h⟩ ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := (hsd.resolve_left fun h ↦ Set.disjoint_right.mp hd htH h.1).1
    rw [cs.shardSubgroup_eq_map_parabolic_minimalCosetRep] at htH
    obtain ⟨_, hr', heq⟩ := htH; exact ⟨r, ⟨hr, conj_injective vK heq ▸ hr'⟩, rfl⟩
  · subst h; have htH : vK * r * vK⁻¹ ∈ cs.shardSubgroup v := by
      rw [cs.shardSubgroup_eq_map_parabolic_minimalCosetRep]; exact ⟨r, hrK, rfl⟩
    exact ⟨Or.inr ⟨⟨r, hr, rfl⟩, Set.disjoint_right.mp hd htH⟩, htH⟩

/-- `cs.shardIntervalProj v` is monotone for the right weak order on all of `W`. -/
theorem shardIntervalProj_mono [Finite W] (v : W) {u₁ u₂ : W} (h : cs.RightWeakLE u₁ u₂) :
    (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).RightWeakLE
      (cs.shardIntervalProj v u₁) (cs.shardIntervalProj v u₂) := by
  rw [cs.parabolicSystem_rightWeakLE_iff, cs.rightWeakLE_iff_leftInversions_subset,
    ← Set.image_subset_image_iff (conj_injective _), ← cs.leftInversions_inter_shardSubgroup,
    ← cs.leftInversions_inter_shardSubgroup]
  exact Set.inter_subset_inter_left _ (cs.rightWeakLE_iff_leftInversions_subset.mp h)

/-- Evaluating `cs.shardIntervalProj v` on `cs.minimalCosetRep K v * x` recovers `x`. -/
@[simp] theorem shardIntervalProj_minimalCosetRep_mul (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) :
    cs.shardIntervalProj v (cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v * x.1) = x := by
  ext; simp [shardIntervalProj_def, cs.parabolicProj_eq_self_of_mem x.2]

/-- Every element `cs.minimalCosetRep K v * x` (`x ∈ cs.parabolic K`) lies below `v` in `≤_R`. -/
theorem minimalCosetRep_mul_rightWeakLE [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) :
    cs.RightWeakLE (cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v * x.1) v := by
  let K := {i : B | cs.IsRightDescent v i}; let w₀K := (cs.parabolicSystem K).longestElement
  have hv := cs.minimalCosetRep_mul_parabolicLongest_eq v
  have := cs.rightWeakLE_iff.mp ((cs.parabolicSystem_rightWeakLE_iff K x w₀K).mp
    ((cs.parabolicSystem K).rightWeakLE_longestElement x))
  have hx := cs.length_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_minimalCosetRep K v) x.2
  have hw := cs.length_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_minimalCosetRep K v) w₀K.2
  rw [cs.rightWeakLE_iff, show (cs.minimalCosetRep K v * x.1)⁻¹ * v = x.1⁻¹ * w₀K.1 by
    rw [mul_inv_rev, mul_assoc, ← eq_inv_mul_of_mul_eq hv], hx]; rw [hv] at hw; omega

/-- On `v` itself, `cs.shardIntervalProj v` evaluates to `(cs.parabolicSystem K).longestElement`. -/
@[simp] theorem shardIntervalProj_self [Finite W] (v : W) : cs.shardIntervalProj v v =
    (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).longestElement := by
  ext; have hinv := eq_inv_mul_of_mul_eq (cs.minimalCosetRep_mul_parabolicLongest_eq v)
  simpa [shardIntervalProj_def, ← hinv] using
    cs.parabolicProj_eq_self_of_mem ((cs.parabolicSystem _).longestElement).2

private lemma parabolicProj_mul_of_mem {J : Set B} {x : W} (hx : x ∈ cs.parabolic J) (y : W) :
    cs.parabolicProj J (x * y) = x * cs.parabolicProj J y := by
  apply cs.leftInversions_injective
  rw [cs.leftInversions_parabolicProj, cs.leftInversions_mul, cs.leftInversions_mul,
    cs.leftInversions_parabolicProj]
  have hsub := cs.leftInversions_subset_parabolic hx
  have hc : ∀ r, x * r * x⁻¹ ∈ cs.parabolic J ↔ r ∈ cs.parabolic J := fun r ↦
    ⟨fun h ↦ by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hx) h) hx,
      fun h ↦ mul_mem (mul_mem hx h) (inv_mem hx)⟩
  ext t; simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_image, SetLike.mem_coe]
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨htx, hnot⟩ | ⟨⟨r, hr, rfl⟩, hnot⟩), htJ⟩
    · exact Or.inl ⟨htx, fun ⟨r, ⟨hr, _⟩, h⟩ ↦ hnot ⟨r, hr, h⟩⟩
    · exact Or.inr ⟨⟨r, ⟨hr, (hc r).mp htJ⟩, rfl⟩, hnot⟩
  · rintro (⟨htx, hnot⟩ | ⟨⟨r, ⟨hr, hrJ⟩, rfl⟩, hnot⟩)
    · exact ⟨Or.inl ⟨htx, fun ⟨r, hr, h⟩ ↦
        hnot ⟨r, ⟨hr, (hc r).mp (h.symm ▸ hsub htx)⟩, h⟩⟩, hsub htx⟩
    · exact ⟨Or.inr ⟨⟨r, hr, rfl⟩, hnot⟩, (hc r).mpr hrJ⟩

private lemma leftParabolicProj_inv_mul_eq [Finite W] (v w : W) :
    cs.leftParabolicProj {i : B | cs.IsRightDescent v i} (w⁻¹ * v) =
      (cs.shardIntervalProj v w).1⁻¹ *
        ((cs.parabolicSystem {i : B | cs.IsRightDescent v i}).longestElement : W) := by
  let K := {i : B | cs.IsRightDescent v i}
  have hw : (w⁻¹ * v)⁻¹ = ((cs.parabolicSystem K).longestElement : W)⁻¹ *
      ((cs.minimalCosetRep K v)⁻¹ * w) := by
    conv_lhs => rw [← cs.minimalCosetRep_mul_parabolicLongest_eq v]
    change (w⁻¹ * (cs.minimalCosetRep K v * (cs.parabolicSystem K).longestElement))⁻¹ = _
    group
  rw [leftParabolicProj, hw,
    cs.parabolicProj_mul_of_mem (inv_mem ((cs.parabolicSystem K).longestElement).2),
    mul_inv_rev, inv_inv, shardIntervalProj_def]

private lemma leftWeakLE_inv_mul_iff_rightWeakLE {v w₁ w₂ : W}
    (h₁ : cs.RightWeakLE w₁ v) (h₂ : cs.RightWeakLE w₂ v) :
    cs.LeftWeakLE (w₂⁻¹ * v) (w₁⁻¹ * v) ↔ cs.RightWeakLE w₁ w₂ := by
  have := cs.rightWeakLE_iff.mp h₁; have := cs.rightWeakLE_iff.mp h₂
  rw [cs.leftWeakLE_iff, cs.rightWeakLE_iff,
    show (w₁⁻¹ * v) * (w₂⁻¹ * v)⁻¹ = w₁⁻¹ * w₂ by group]; omega

private lemma leftWeakLE_inv_mul_of_rightWeakLE {v u : W} (hu : cs.RightWeakLE u v) :
    cs.LeftWeakLE (u⁻¹ * v) v := by
  rw [cs.leftWeakLE_iff]; simpa [mul_assoc, add_comm] using cs.rightWeakLE_iff.mp hu

private lemma rightWeakLE_mul_inv_of_leftWeakLE {v s : W} (hs : cs.LeftWeakLE s v) :
    cs.RightWeakLE (v * s⁻¹) v := by
  rw [cs.rightWeakLE_iff]; simpa [mul_assoc] using cs.leftWeakLE_iff.mp hs

private lemma inv_mul_rightWeakInf_of_rightWeakLE [Finite W] {v w₁ w₂ : W}
    (h₁ : cs.RightWeakLE w₁ v) (h₂ : cs.RightWeakLE w₂ v) :
    (cs.rightWeakInf w₁ w₂)⁻¹ * v = cs.leftWeakSup (w₁⁻¹ * v) (w₂⁻¹ * v) := by
  have hmv := (cs.rightWeakInf_le_left w₁ w₂).trans h₁
  let s := cs.leftWeakSup (w₁⁻¹ * v) (w₂⁻¹ * v)
  have huv := cs.rightWeakLE_mul_inv_of_leftWeakLE (cs.leftWeakSup_le
    (cs.leftWeakLE_inv_mul_of_rightWeakLE h₁) (cs.leftWeakLE_inv_mul_of_rightWeakLE h₂))
  have hu : (v * s⁻¹)⁻¹ * v = s := by simp
  refine LeftWeakLE.antisymm ?_ (cs.leftWeakSup_le
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE hmv h₁).mpr (cs.rightWeakInf_le_left w₁ w₂))
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE hmv h₂).mpr (cs.rightWeakInf_le_right w₁ w₂)))
  change cs.LeftWeakLE _ s; rw [← hu, cs.leftWeakLE_inv_mul_iff_rightWeakLE huv hmv]
  exact cs.le_rightWeakInf
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE huv h₁).mp (hu.symm ▸ cs.le_leftWeakSup_left _ _))
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE huv h₂).mp (hu.symm ▸ cs.le_leftWeakSup_right _ _))

private lemma inv_mul_rightWeakSup_of_rightWeakLE [Finite W] {v w₁ w₂ : W}
    (h₁ : cs.RightWeakLE w₁ v) (h₂ : cs.RightWeakLE w₂ v) :
    (cs.rightWeakSup w₁ w₂)⁻¹ * v = cs.leftWeakInf (w₁⁻¹ * v) (w₂⁻¹ * v) := by
  have hjv := cs.rightWeakSup_le h₁ h₂; let i := cs.leftWeakInf (w₁⁻¹ * v) (w₂⁻¹ * v)
  have huv := cs.rightWeakLE_mul_inv_of_leftWeakLE
    ((cs.leftWeakInf_le_left (w₁⁻¹ * v) (w₂⁻¹ * v)).trans (cs.leftWeakLE_inv_mul_of_rightWeakLE h₁))
  have hu : (v * i⁻¹)⁻¹ * v = i := by simp
  refine LeftWeakLE.antisymm (cs.le_leftWeakInf
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE h₁ hjv).mpr (cs.le_rightWeakSup_left w₁ w₂))
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE h₂ hjv).mpr (cs.le_rightWeakSup_right w₁ w₂))) ?_
  change cs.LeftWeakLE i _; rw [← hu, cs.leftWeakLE_inv_mul_iff_rightWeakLE hjv huv]
  exact cs.rightWeakSup_le
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE h₁ huv).mp (hu.symm ▸ cs.leftWeakInf_le_left _ _))
    ((cs.leftWeakLE_inv_mul_iff_rightWeakLE h₂ huv).mp (hu.symm ▸ cs.leftWeakInf_le_right _ _))

private lemma shardIntervalProj_le_parabolicLongest [Finite W] (v u : W) :
    cs.RightWeakLE (cs.shardIntervalProj v u).1
      ((cs.parabolicSystem {i : B | cs.IsRightDescent v i}).longestElement : W) :=
  (cs.parabolicSystem_rightWeakLE_iff _ _ _).mp
    ((cs.parabolicSystem _).rightWeakLE_longestElement _)

/-- On the right-weak lower interval `[1, v]_R`, `cs.shardIntervalProj v` preserves binary meets. -/
theorem shardIntervalProj_inf [Finite W] {v w₁ w₂ : W}
    (h₁ : cs.RightWeakLE w₁ v) (h₂ : cs.RightWeakLE w₂ v) :
    (cs.shardIntervalProj v (cs.rightWeakInf w₁ w₂)).1 =
      cs.rightWeakInf (cs.shardIntervalProj v w₁).1 (cs.shardIntervalProj v w₂).1 := by
  let K := {i : B | cs.IsRightDescent v i}
  refine inv_inj.mp (mul_right_cancel (b := ((cs.parabolicSystem K).longestElement : W)) ?_)
  rw [← cs.leftParabolicProj_inv_mul_eq v _, cs.inv_mul_rightWeakInf_of_rightWeakLE h₁ h₂,
    cs.leftParabolicProj_sup, cs.leftParabolicProj_inv_mul_eq v w₁,
    cs.leftParabolicProj_inv_mul_eq v w₂, ← cs.inv_mul_rightWeakInf_of_rightWeakLE
      (cs.shardIntervalProj_le_parabolicLongest v w₁)
      (cs.shardIntervalProj_le_parabolicLongest v w₂)]

/-- On the right-weak lower interval `[1, v]_R`, `cs.shardIntervalProj v` preserves binary joins. -/
theorem shardIntervalProj_sup [Finite W] {v w₁ w₂ : W}
    (h₁ : cs.RightWeakLE w₁ v) (h₂ : cs.RightWeakLE w₂ v) :
    (cs.shardIntervalProj v (cs.rightWeakSup w₁ w₂)).1 =
      cs.rightWeakSup (cs.shardIntervalProj v w₁).1 (cs.shardIntervalProj v w₂).1 := by
  let K := {i : B | cs.IsRightDescent v i}
  refine inv_inj.mp (mul_right_cancel (b := ((cs.parabolicSystem K).longestElement : W)) ?_)
  rw [← cs.leftParabolicProj_inv_mul_eq v _, cs.inv_mul_rightWeakSup_of_rightWeakLE h₁ h₂,
    cs.leftParabolicProj_inf, cs.leftParabolicProj_inv_mul_eq v w₁,
    cs.leftParabolicProj_inv_mul_eq v w₂, ← cs.inv_mul_rightWeakSup_of_rightWeakLE
      (cs.shardIntervalProj_le_parabolicLongest v w₁)
      (cs.shardIntervalProj_le_parabolicLongest v w₂)]

private noncomputable def shardFiber [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) : Finset cs.RightWeak := by
  classical
  let _ : Fintype cs.RightWeak := Fintype.ofFinite _
  exact Finset.univ.filter fun w ↦ cs.RightWeakLE w.elem v ∧ cs.shardIntervalProj v w.elem = x

private lemma shardFiber_nonempty [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) : (cs.shardFiber v x).Nonempty :=
  ⟨RightWeak.ofElem (cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v * x.1), by
    simp [shardFiber, cs.minimalCosetRep_mul_rightWeakLE v x]⟩

/-- Canonical lift from `cs.parabolic {i | cs.IsRightDescent v i}` into `[1, v]_R`, defined as
the right-weak meet of the nonempty finite fiber `{w ≤_R v | shardIntervalProj v w = x}`. -/
noncomputable def shardIntervalLift [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) : W :=
  ((cs.shardFiber v x).inf' (cs.shardFiber_nonempty v x) id).elem

/-- `cs.shardIntervalLift v x` lies in the fiber over `x` inside `[1, v]_R`. -/
theorem shardIntervalLift_mem_fiber [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) :
    cs.RightWeakLE (cs.shardIntervalLift v x) v ∧
      cs.shardIntervalProj v (cs.shardIntervalLift v x) = x :=
  Finset.inf'_induction (p := fun w : cs.RightWeak ↦
      cs.RightWeakLE w.elem v ∧ cs.shardIntervalProj v w.elem = x) _ _
    (fun a ⟨ha_le, ha_p⟩ b ⟨hb_le, hb_p⟩ ↦ ⟨(cs.rightWeakInf_le_left a.elem b.elem).trans ha_le,
      Subtype.ext (by rw [RightWeak.inf_elem, cs.shardIntervalProj_inf ha_le hb_le, ha_p, hb_p,
        cs.rightWeakInf_idem])⟩) (fun _ hw ↦ by simpa [shardFiber] using hw)

/-- `cs.shardIntervalLift v x` is the right-weak least element of the fiber over `x`. -/
theorem shardIntervalLift_le_of_mem_fiber [Finite W] {v w : W}
    {x : cs.parabolic {i : B | cs.IsRightDescent v i}}
    (hwv : cs.RightWeakLE w v) (hproj : cs.shardIntervalProj v w = x) :
    cs.RightWeakLE (cs.shardIntervalLift v x) w :=
  Finset.inf'_le (f := id) (b := RightWeak.ofElem w) (by simp [shardFiber, hwv, hproj])

/-- `cs.shardIntervalLift v` is monotone for the right weak order. -/
theorem shardIntervalLift_mono [Finite W] (v : W)
    {x₁ x₂ : cs.parabolic {i : B | cs.IsRightDescent v i}}
    (h : (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).RightWeakLE x₁ x₂) :
    cs.RightWeakLE (cs.shardIntervalLift v x₁) (cs.shardIntervalLift v x₂) := by
  obtain ⟨h₁_le, h₁_p⟩ := cs.shardIntervalLift_mem_fiber v x₁
  obtain ⟨h₂_le, h₂_p⟩ := cs.shardIntervalLift_mem_fiber v x₂
  have hm : cs.shardIntervalProj v
      (cs.rightWeakInf (cs.shardIntervalLift v x₁) (cs.shardIntervalLift v x₂)) = x₁ :=
    Subtype.ext <| by
      rw [cs.shardIntervalProj_inf h₁_le h₂_le, h₁_p, h₂_p]
      exact (cs.rightWeakInf_le_left x₁.1 x₂.1).antisymm
        (cs.le_rightWeakInf (by rfl) ((cs.parabolicSystem_rightWeakLE_iff _ x₁ x₂).mp h))
  exact (cs.shardIntervalLift_le_of_mem_fiber
    ((cs.rightWeakInf_le_left _ _).trans h₁_le) hm).trans (cs.rightWeakInf_le_right _ _)

private lemma rightWeakLE_of_isRightDescent {u : W} {i : B} (hi : cs.IsRightDescent u i) :
    cs.RightWeakLE (u * cs.simple i) u := by
  rw [cs.rightWeakLE_iff, mul_inv_rev, cs.inv_simple, mul_assoc, inv_mul_cancel, mul_one,
    cs.length_simple]; exact cs.isRightDescent_iff.mp hi

private lemma leftInversions_mul_simple_of_isRightDescent {u : W} {i : B}
    (hi : cs.IsRightDescent u i) :
    cs.leftInversions (u * cs.simple i) = cs.leftInversions u \ {u * cs.simple i * u⁻¹} ∧
      u * cs.simple i * u⁻¹ ∈ cs.leftInversions u := by
  have hle := cs.rightWeakLE_of_isRightDescent hi
  have hu := cs.leftInversions_eq_union_of_rightWeakLE hle
  have hd := cs.disjoint_leftInversions_of_rightWeakLE hle
  rw [show (u * cs.simple i)⁻¹ * u = cs.simple i by simp [mul_assoc], cs.leftInversions_simple,
    Set.image_singleton, show (u * cs.simple i) * cs.simple i * (u * cs.simple i)⁻¹ =
      u * cs.simple i * u⁻¹ by simp [mul_assoc]] at hu hd
  exact ⟨Set.ext fun t ↦ ⟨fun ht ↦ ⟨hu ▸ Or.inl ht, fun h ↦ Set.disjoint_left.mp hd ht h⟩,
    fun ⟨htu, hne⟩ ↦ (hu ▸ htu).resolve_right hne⟩, hu ▸ Or.inr rfl⟩

private lemma exists_isRightDescent_between_of_rightWeakLE_ne {w u : W}
    (hwu : cs.RightWeakLE w u) (hne : w ≠ u) :
    ∃ i : B, cs.IsRightDescent u i ∧ cs.RightWeakLE w (u * cs.simple i) := by
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (fun h1 ↦ hne (inv_mul_eq_one.mp h1))
  have := cs.isRightDescent_iff.mp hi; have := cs.rightWeakLE_iff.mp hwu
  have : cs.length (u * cs.simple i) ≤ cs.length w + cs.length ((w⁻¹ * u) * cs.simple i) := by
    simpa [mul_assoc] using cs.length_mul_le w ((w⁻¹ * u) * cs.simple i)
  have : cs.length u ≤ cs.length (u * cs.simple i) + 1 := by
    simpa [mul_assoc, cs.simple_mul_simple_self] using
      cs.length_mul_le (u * cs.simple i) (cs.simple i)
  exact ⟨i, cs.isRightDescent_iff.mpr (by omega), by rw [cs.rightWeakLE_iff, ← mul_assoc]; omega⟩

/-- Every lifted element `cs.shardIntervalLift v x` lies below `v` in `cs.ShardLE`. -/
theorem shardIntervalLift_shardLE [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) :
    cs.ShardLE (cs.shardIntervalLift v x) v := by
  obtain ⟨hu_le, hu_p⟩ := cs.shardIntervalLift_mem_fiber v x
  refine ⟨hu_le, ?_⟩; rw [shardSubgroup, Subgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩; obtain ⟨hdiff, -⟩ := cs.leftInversions_mul_simple_of_isRightDescent hi
  have hu'u := cs.rightWeakLE_of_isRightDescent hi; by_contra hnotH
  have hinter : cs.leftInversions (cs.shardIntervalLift v x * cs.simple i) ∩
      (cs.shardSubgroup v : Set W) =
      cs.leftInversions (cs.shardIntervalLift v x) ∩ (cs.shardSubgroup v : Set W) := by
    rw [hdiff]; ext r; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      SetLike.mem_coe]
    exact ⟨fun ⟨⟨hr, _⟩, hrH⟩ ↦ ⟨hr, hrH⟩, fun ⟨hr, hrH⟩ ↦ ⟨⟨hr, fun h ↦ hnotH (h ▸ hrH)⟩, hrH⟩⟩
  rw [cs.leftInversions_inter_shardSubgroup, cs.leftInversions_inter_shardSubgroup] at hinter
  have hp' : cs.shardIntervalProj v (cs.shardIntervalLift v x * cs.simple i) = x :=
    (Subtype.ext (cs.leftInversions_injective
      (Set.image_injective.mpr (conj_injective _) hinter))).trans hu_p
  have := congrArg cs.length
    ((cs.shardIntervalLift_le_of_mem_fiber (hu'u.trans hu_le) hp').antisymm hu'u)
  have := cs.isRightDescent_iff.mp hi; omega

/-- For any `u` below `v` in `cs.ShardLE`, lifting its projection recovers `u`. -/
theorem shardIntervalLift_shardIntervalProj_of_shardLE [Finite W] {u v : W}
    (huv : cs.ShardLE u v) : cs.shardIntervalLift v (cs.shardIntervalProj v u) = u := by
  by_contra hne
  obtain ⟨i, hi, hmid⟩ := cs.exists_isRightDescent_between_of_rightWeakLE_ne
    (cs.shardIntervalLift_le_of_mem_fiber huv.1 rfl) hne
  obtain ⟨hdiff, ht_mem⟩ := cs.leftInversions_mul_simple_of_isRightDescent hi
  have hge := cs.shardIntervalProj_mono v hmid
  rw [(cs.shardIntervalLift_mem_fiber v (cs.shardIntervalProj v u)).2] at hge
  have hpeq := (cs.shardIntervalProj_mono v (cs.rightWeakLE_of_isRightDescent hi)).antisymm hge
  have hm : u * cs.simple i * u⁻¹ ∈
      cs.leftInversions (u * cs.simple i) ∩ (cs.shardSubgroup v : Set W) := by
    rw [cs.leftInversions_inter_shardSubgroup, hpeq, ← cs.leftInversions_inter_shardSubgroup]
    exact ⟨ht_mem, huv.2 (Subgroup.subset_closure ⟨i, hi, rfl⟩)⟩
  exact (hdiff ▸ hm.1).2 rfl

private lemma descentReflections_shardIntervalLift [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) :
    {t : W | ∃ i : B, cs.IsRightDescent (cs.shardIntervalLift v x) i ∧
        t = cs.shardIntervalLift v x * cs.simple i * (cs.shardIntervalLift v x)⁻¹} =
      (fun r ↦ cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v * r *
          (cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v)⁻¹) ''
        {r : W | ∃ k : {i : B | cs.IsRightDescent v i},
          (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).IsRightDescent x k ∧
          r = x.1 * cs.simple k.1 * x.1⁻¹} := by
  let K := {i : B | cs.IsRightDescent v i}; let vK := cs.minimalCosetRep K v
  let u := cs.shardIntervalLift v x; obtain ⟨-, hu_p⟩ := cs.shardIntervalLift_mem_fiber v x
  have hdp : ∀ {i : B}, cs.IsRightDescent u i →
      ∃ r, r ∈ cs.leftInversions x.1 ∧ vK * r * vK⁻¹ = u * cs.simple i * u⁻¹ ∧
        cs.leftInversions (cs.shardIntervalProj v (u * cs.simple i)).1 =
          cs.leftInversions x.1 \ {r} := fun {i} hi ↦ by
    obtain ⟨hdiff, ht_mem⟩ := cs.leftInversions_mul_simple_of_isRightDescent hi
    have ht : u * cs.simple i * u⁻¹ ∈ cs.leftInversions u ∩ (cs.shardSubgroup v : Set W) :=
      ⟨ht_mem, (cs.shardIntervalLift_shardLE v x).2 (Subgroup.subset_closure ⟨i, hi, rfl⟩)⟩
    rw [cs.leftInversions_inter_shardSubgroup, hu_p] at ht; obtain ⟨r, hr_x, htr⟩ := ht
    refine ⟨r, hr_x, htr, Set.image_injective.mpr (conj_injective vK) ?_⟩
    rw [← cs.leftInversions_inter_shardSubgroup, hdiff, Set.image_sdiff (conj_injective vK),
      Set.image_singleton, show vK * r * vK⁻¹ = u * cs.simple i * u⁻¹ from htr,
      ← hu_p, ← cs.leftInversions_inter_shardSubgroup]
    ext q; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hsdiff : ∀ {a b : W}, cs.leftInversions x.1 \ {a} ⊆ cs.leftInversions x.1 \ {b} →
      b ∈ cs.leftInversions x.1 → a = b := fun h hb ↦
    by_contra fun hne ↦ (h ⟨hb, Ne.symm hne⟩).2 rfl
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
  · rintro ⟨i, hi, rfl⟩; obtain ⟨r, hr_x, htr, hdiff_p⟩ := hdp hi
    let y := cs.shardIntervalProj v (u * cs.simple i)
    obtain ⟨k, hk, hy_le⟩ := (cs.parabolicSystem K).exists_isRightDescent_between_of_rightWeakLE_ne
      ((cs.parabolicSystem_rightWeakLE_iff K y x).mpr
        (cs.rightWeakLE_iff_leftInversions_subset.mpr (hdiff_p ▸ Set.sdiff_subset)))
      (fun h ↦ (hdiff_p ▸ (h.symm ▸ hr_x : r ∈ cs.leftInversions y.1)).2 rfl)
    obtain ⟨hdk, hkm⟩ := cs.leftInversions_mul_simple_of_isRightDescent
      ((cs.parabolicSystem_isRightDescent_iff K x k).mp hk)
    refine ⟨r, ⟨k, hk, hsdiff ?_ hkm⟩, htr⟩
    rw [← hdiff_p, ← hdk]; simpa using cs.rightWeakLE_iff_leftInversions_subset.mp
      ((cs.parabolicSystem_rightWeakLE_iff K _ _).mp hy_le)
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩; let y : cs.parabolic K := x * (cs.parabolicSystem K).simple k
    have hk_amb := (cs.parabolicSystem_isRightDescent_iff K x k).mp hk
    obtain ⟨hdy, -⟩ := cs.leftInversions_mul_simple_of_isRightDescent hk_amb
    have hyv : y.1 = x.1 * cs.simple k.1 := by simp [y]
    have hne : cs.shardIntervalLift v y ≠ u := fun h ↦ by
      have hp := congrArg (fun z ↦ cs.length (cs.shardIntervalProj v z).1) h
      rw [(cs.shardIntervalLift_mem_fiber v y).2, hu_p, hyv] at hp
      have := cs.isRightDescent_iff.mp hk_amb; omega
    obtain ⟨i, hi, hmid⟩ := cs.exists_isRightDescent_between_of_rightWeakLE_ne
      (cs.shardIntervalLift_mono v ((cs.parabolicSystem_rightWeakLE_iff K y x).mpr
        (cs.rightWeakLE_iff_leftInversions_subset.mpr (by rw [hyv, hdy]; exact Set.sdiff_subset))))
      hne
    obtain ⟨r', hr'_x, htr', hdp'⟩ := hdp hi
    have hy_le := cs.shardIntervalProj_mono v hmid
    rw [(cs.shardIntervalLift_mem_fiber v y).2] at hy_le
    have hr_eq : x.1 * cs.simple k.1 * x.1⁻¹ = r' := by
      refine hsdiff ?_ hr'_x
      rw [← hdy, ← hyv, ← hdp']
      exact cs.rightWeakLE_iff_leftInversions_subset.mp
        ((cs.parabolicSystem_rightWeakLE_iff K _ _).mp hy_le)
    exact ⟨i, hi, by rw [← htr', hr_eq]⟩

/-- The shard subgroup of `cs.shardIntervalLift v x` is the `cs.minimalCosetRep K v`-conjugate of
`cs.shardSubgroup x.1`. -/
theorem shardSubgroup_shardIntervalLift [Finite W] (v : W)
    (x : cs.parabolic {i : B | cs.IsRightDescent v i}) :
    cs.shardSubgroup (cs.shardIntervalLift v x) = (cs.shardSubgroup x.1).map
      (MulAut.conj (cs.minimalCosetRep {i : B | cs.IsRightDescent v i} v)).toMonoidHom := by
  let K := {i : B | cs.IsRightDescent v i}
  rw [shardSubgroup, cs.descentReflections_shardIntervalLift v x, shardSubgroup,
    MonoidHom.map_closure]; congr 1; ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨_, ⟨k, hk, h1⟩, h2⟩ ↦ ⟨x.1 * cs.simple k.1 * x.1⁻¹,
      ⟨k.1, (cs.parabolicSystem_isRightDescent_iff K x k).mp hk, rfl⟩, h1 ▸ h2⟩,
    fun ⟨_, ⟨i, hi, h1⟩, h2⟩ ↦ let hiK := cs.mem_of_isRightDescent_of_mem_parabolic x.2 hi
      ⟨x.1 * cs.simple i * x.1⁻¹,
        ⟨⟨i, hiK⟩, (cs.parabolicSystem_isRightDescent_iff K x ⟨i, hiK⟩).mpr hi, rfl⟩, h1 ▸ h2⟩⟩

/-- **Reading's shard lower-interval isomorphism**: `Set.Iic (ShardPoset.ofElem v)` is
order-isomorphic to `(cs.parabolicSystem {i | cs.IsRightDescent v i}).ShardPoset`. -/
noncomputable def shardIicOrderIso [Finite W] (v : W) :
    Set.Iic (ShardPoset.ofElem (cs := cs) v) ≃o
      (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).ShardPoset where
  toFun u := ShardPoset.ofElem (cs.shardIntervalProj v u.1.elem)
  invFun x := ⟨ShardPoset.ofElem (cs.shardIntervalLift v x.elem),
    cs.shardIntervalLift_shardLE v x.elem⟩
  left_inv u := Subtype.ext (ShardPoset.ext (cs.shardIntervalLift_shardIntervalProj_of_shardLE u.2))
  right_inv x := ShardPoset.ext (cs.shardIntervalLift_mem_fiber v x.elem).2
  map_rel_iff' {a b} := by
    let K := {i : B | cs.IsRightDescent v i}; let vK := cs.minimalCosetRep K v
    have ha := cs.shardIntervalLift_shardIntervalProj_of_shardLE a.2
    have hb := cs.shardIntervalLift_shardIntervalProj_of_shardLE b.2
    change (cs.parabolicSystem K).ShardLE (cs.shardIntervalProj v a.1.elem)
      (cs.shardIntervalProj v b.1.elem) ↔ cs.ShardLE a.1.elem b.1.elem
    rw [cs.shardLE_iff, (cs.parabolicSystem K).shardLE_iff,
      cs.parabolicSystem_shardSubgroup_le_iff]
    refine ⟨fun ⟨hrw, hsg⟩ ↦ ⟨by simpa [ha, hb] using cs.shardIntervalLift_mono v hrw, by
        rw [← ha, ← hb, cs.shardSubgroup_shardIntervalLift, cs.shardSubgroup_shardIntervalLift]
        exact Subgroup.map_mono hsg⟩,
      fun ⟨hrw, hsg⟩ ↦ ⟨cs.shardIntervalProj_mono v hrw, fun g hg ↦ ?_⟩⟩
    rw [← ha, ← hb, cs.shardSubgroup_shardIntervalLift, cs.shardSubgroup_shardIntervalLift] at hsg
    obtain ⟨_, hg', heq⟩ := hsg ⟨g, hg, rfl⟩; exact (MulAut.conj vK).injective heq ▸ hg'

/-- Forward evaluation of `CoxeterSystem.shardIicOrderIso`. -/
@[simp] theorem shardIicOrderIso_apply [Finite W] (v : W)
    (u : Set.Iic (ShardPoset.ofElem (cs := cs) v)) :
    cs.shardIicOrderIso v u = ShardPoset.ofElem (cs.shardIntervalProj v u.1.elem) := (rfl)

/-- Inverse evaluation of `CoxeterSystem.shardIicOrderIso`. -/
@[simp] theorem shardIicOrderIso_symm_apply [Finite W] (v : W)
    (x : (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).ShardPoset) :
    (cs.shardIicOrderIso v).symm x = ⟨ShardPoset.ofElem (cs.shardIntervalLift v x.elem),
      cs.shardIntervalLift_shardLE v x.elem⟩ := (rfl)

/-- Strict comparisons in the shard intersection order strictly increase right-descent count. -/
theorem shardRank_lt_of_shardLT [Finite W] {u v : W} (huv : cs.ShardLE u v) (hne : u ≠ v) :
    {i : B | cs.IsRightDescent u i}.ncard < {i : B | cs.IsRightDescent v i}.ncard := by
  let K := {i : B | cs.IsRightDescent v i}; let vK := cs.minimalCosetRep K v
  let x : cs.parabolic K := cs.shardIntervalProj v u
  have : Finite B := Finite.of_injective cs.simple cs.simple_injective
  have hu_eq : cs.shardIntervalLift v x = u := cs.shardIntervalLift_shardIntervalProj_of_shardLE huv
  have hdesc := cs.descentReflections_shardIntervalLift v x; rw [hu_eq] at hdesc
  have hinj_u : Function.Injective (fun i : B ↦ u * cs.simple i * u⁻¹) :=
    (conj_injective u).comp cs.simple_injective
  have hinj_x : Function.Injective (fun k : K ↦ vK * (x.1 * cs.simple k.1 * x.1⁻¹) * vK⁻¹) :=
    (conj_injective vK).comp
      ((conj_injective x.1).comp (cs.simple_injective.comp Subtype.val_injective))
  have hcard_u : {i : B | cs.IsRightDescent u i}.ncard =
      {k : K | (cs.parabolicSystem K).IsRightDescent x k}.ncard := by
    rw [← Set.ncard_image_of_injective _ hinj_u, ← Set.ncard_image_of_injective _ hinj_x]; congr 1
    rw [show (fun i : B ↦ u * cs.simple i * u⁻¹) '' {i : B | cs.IsRightDescent u i} =
      {t | ∃ i, cs.IsRightDescent u i ∧ t = u * cs.simple i * u⁻¹} by ext t; simp [eq_comm], hdesc]
    ext t; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨k, hk, h1⟩, h2⟩ ↦ ⟨k, hk, h1 ▸ h2⟩, fun ⟨k, hk, h⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, h⟩⟩
  have hnotall : ¬ ∀ k : K, (cs.parabolicSystem K).IsRightDescent x k := fun hall ↦ hne <| by
    rw [← hu_eq, (cs.parabolicSystem K).eq_longestElement_of_forall_isRightDescent hall]
    simpa [cs.shardIntervalProj_self v] using
      cs.shardIntervalLift_shardIntervalProj_of_shardLE (ShardLE.refl v)
  push Not at hnotall; obtain ⟨k₀, hk₀⟩ := hnotall
  rw [hcard_u, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨fun _ ⟨k, _, h⟩ ↦ h ▸ k.2,
    fun heq ↦ hk₀ <| let ⟨k, hk, hv⟩ := show k₀.1 ∈ Subtype.val ''
      {k : K | (cs.parabolicSystem K).IsRightDescent x k} from heq.symm ▸ k₀.2
      Subtype.ext hv ▸ hk⟩) (Set.toFinite K)
end ShardLowerInterval

/-! ### Reading's shard Möbius function formula -/

section ShardMobius
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma parabolic_parabolicSystem_map (I : Set B) (K : Set I) :
    ((cs.parabolicSystem I).parabolic K).map (cs.parabolic I).subtype =
      cs.parabolic (Subtype.val '' K) := by
  refine le_antisymm ?_ (cs.parabolic_le_iff.mpr fun _ ⟨i, hi, h⟩ ↦ h ▸
    ⟨(cs.parabolicSystem I).simple i, (cs.parabolicSystem I).simple_mem_parabolic hi, by simp⟩)
  rw [Subgroup.map_le_iff_le_comap, (cs.parabolicSystem I).parabolic_le_iff]
  intro i hi; simp only [Subgroup.mem_comap, Subgroup.coe_subtype, cs.parabolicSystem_simple]
  exact cs.simple_mem_parabolic (Set.mem_image_of_mem Subtype.val hi)

private noncomputable def nestedParabolicShardOrderIso (I J : Set B) (K : Set I)
    (hK : Subtype.val '' K = J) :
    ((cs.parabolicSystem I).parabolicSystem K).ShardPoset ≃o (cs.parabolicSystem J).ShardPoset := by
  have hmap := hK ▸ cs.parabolic_parabolicSystem_map I K
  have hinv : ∀ y : cs.parabolic J,
      ∃ y' : cs.parabolic I, y'.1 = y.1 ∧ y' ∈ (cs.parabolicSystem I).parabolic K := fun y ↦
    let ⟨y', hy', hv⟩ := show y.1 ∈ ((cs.parabolicSystem I).parabolic K).map
      (cs.parabolic I).subtype from hmap.symm ▸ y.2; ⟨y', hv, hy'⟩
  exact ⟨⟨fun a ↦ ShardPoset.ofElem ⟨a.elem.1.1, hmap ▸ ⟨a.elem.1, a.elem.2, rfl⟩⟩,
    fun b ↦ ShardPoset.ofElem ⟨(hinv b.elem).choose, (hinv b.elem).choose_spec.2⟩,
    fun _ ↦ ShardPoset.ext (Subtype.ext (Subtype.ext (hinv _).choose_spec.1)),
    fun b ↦ ShardPoset.ext (Subtype.ext (hinv b.elem).choose_spec.1)⟩,
    by simp [cs.parabolicSystem_shardLE_iff, (cs.parabolicSystem I).parabolicSystem_shardLE_iff]⟩

private lemma card_filter_subset_rightDescents_mul [Finite W] (I J : Finset B) (hJI : J ⊆ I)
    [Fintype (cs.parabolic (I : Set B))]
    [DecidablePred fun u : cs.parabolic (I : Set B) ↦ ∀ j ∈ J, cs.IsRightDescent u.1 j] :
    Nat.card (cs.parabolic (J : Set B)) *
        (Finset.univ.filter fun u : cs.parabolic (I : Set B) ↦
          ∀ j ∈ J, cs.IsRightDescent u.1 j).card =
      Nat.card (cs.parabolic (I : Set B)) := by
  let csI := cs.parabolicSystem (I : Set B); let J' : Set (I : Set B) := {k | k.1 ∈ J}
  have hval : Subtype.val '' J' = (J : Set B) := Set.ext fun b ↦
    ⟨fun ⟨_, hk, h⟩ ↦ h ▸ hk, fun hb ↦ ⟨⟨b, hJI hb⟩, hb, rfl⟩⟩
  have hmap := hval ▸ cs.parabolic_parabolicSystem_map (I : Set B) J'
  have hcard_J : Nat.card (csI.parabolic J') = Nat.card (cs.parabolic (J : Set B)) :=
    Nat.card_congr (Equiv.ofBijective
      (fun x : csI.parabolic J' ↦ (⟨x.1.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩ : cs.parabolic (J : Set B)))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : cs.parabolic (J : Set B) → W) h)), fun y ↦
        let ⟨y', hy', hv⟩ := show y.1 ∈ (csI.parabolic J').map (cs.parabolic (I : Set B)).subtype
          from hmap.symm ▸ y.2; ⟨⟨y', hy'⟩, Subtype.ext hv⟩⟩)
  have hdw : ∀ (u : cs.parabolic (I : Set B)) (k : (I : Set B)),
      csI.IsRightDescent (csI.longestElement * u) k ↔ ¬ csI.IsRightDescent u k := fun u k ↦ by
    have := csI.length_longestElement_mul_add_length u
    have := csI.length_longestElement_mul_add_length (u * csI.simple k)
    have := (csI.isReflection_simple k).length_mul_left_ne (csI.longestElement * u)
    rw [IsRightDescent, IsRightDescent, mul_assoc] at *; omega
  have hcard_eq : (Finset.univ.filter fun u : cs.parabolic (I : Set B) ↦
        ∀ j ∈ J, cs.IsRightDescent u.1 j).card =
      Nat.card {u : cs.parabolic (I : Set B) // csI.IsMinimalCosetRep J' u} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ⟨fun u ↦ ⟨csI.longestElement * u.1, csI.isMinimalCosetRep_iff.mpr fun k h ↦
        by rw [hdw, not_not, cs.parabolicSystem_isRightDescent_iff]
           exact (Finset.mem_filter.mp u.2).2 k.1 h⟩,
      fun v ↦ ⟨csI.longestElement * v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ by
        rw [← cs.parabolicSystem_isRightDescent_iff (I : Set B) _ ⟨j, hJI hj⟩, hdw]
        exact csI.isMinimalCosetRep_iff.mp v.2 ⟨j, hJI hj⟩ hj⟩⟩,
      fun _ ↦ Subtype.ext (csI.longestElement_mul_cancel_left _),
      fun _ ↦ Subtype.ext (csI.longestElement_mul_cancel_left _)⟩
  have hprod := Nat.card_congr (csI.minimalCosetRepProdParabolicEquiv J')
  rw [Nat.card_prod, hcard_J] at hprod; rw [hcard_eq, mul_comm, hprod]

private lemma sum_shardMobius_formula_parabolic [Finite W] [Fintype B] (I : Finset B)
    [Fintype (cs.parabolic (I : Set B))]
    [∀ u : cs.parabolic (I : Set B), DecidablePred (cs.IsRightDescent u.1)] :
    ∑ u : cs.parabolic (I : Set B),
      ∑ J ∈ (Finset.univ.filter fun i : B ↦ cs.IsRightDescent u.1 i).powerset,
        (-1 : ℤ) ^ J.card * (Nat.card (cs.parabolic (J : Set B)) : ℤ) =
      if I.Nonempty then 0 else 1 := by
  classical
  have hrew : ∀ u : cs.parabolic (I : Set B),
      ∑ J ∈ (Finset.univ.filter fun i : B ↦ cs.IsRightDescent u.1 i).powerset,
        (-1 : ℤ) ^ J.card * (Nat.card (cs.parabolic (J : Set B)) : ℤ) =
      ∑ J ∈ I.powerset, if ∀ j ∈ J, cs.IsRightDescent u.1 j then
        (-1 : ℤ) ^ J.card * (Nat.card (cs.parabolic (J : Set B)) : ℤ) else 0 := fun u ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun J ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨fun j hj ↦ cs.mem_of_isRightDescent_of_mem_parabolic u.2 (h hj), h⟩, (·.2)⟩
  simp_rw [hrew]; rw [Finset.sum_comm, Finset.sum_congr rfl fun J hJ ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc, ← Nat.cast_mul,
      cs.card_filter_subset_rightDescents_mul I J (Finset.mem_powerset.mp hJ)],
    ← Finset.sum_mul, show ∑ J ∈ I.powerset, (-1 : ℤ) ^ J.card = (0 : ℤ) ^ I.card by
      simpa [Finset.prod_const] using (Finset.prod_one_add (s := I) (f := fun _ ↦ (-1 : ℤ))).symm]
  split_ifs with hI
  · simp [zero_pow hI.card_pos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp [cs.parabolic_empty]

private lemma mu_shardPoset_parabolic_bot_top [Finite W] [DecidableEq W] (I : Finset B)
    [Fintype (cs.parabolic (I : Set B))] :
    IncidenceAlgebra.mu ℤ (⊥ : (cs.parabolicSystem (I : Set B)).ShardPoset) ⊤ =
      ∑ J ∈ I.powerset, (-1 : ℤ) ^ J.card * (Nat.card (cs.parabolic (J : Set B)) : ℤ) := by
  classical
  have : Finite B := Finite.of_injective cs.simple cs.simple_injective
  let _ : Fintype B := Fintype.ofFinite B
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    let csI := cs.parabolicSystem (I : Set B)
    by_cases hI : I.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hI
      let f (S : Finset B) : ℤ :=
        ∑ J ∈ S.powerset, (-1 : ℤ) ^ J.card * (Nat.card (cs.parabolic (J : Set B)) : ℤ)
      let g (x : csI.ShardPoset) : ℤ := f (Finset.univ.filter fun i ↦ cs.IsRightDescent x.elem.1 i)
      have hne : (⊥ : csI.ShardPoset) ≠ ⊤ := fun heq ↦ by
        have := congrArg (fun a : csI.ShardPoset ↦ csI.length a.elem) heq
        have := csI.length_le_length_longestElement (csI.simple ⟨i₀, hi₀⟩)
        simp only [ShardPoset.bot_elem, ShardPoset.top_elem, csI.length_one,
          csI.length_simple] at *; omega
      have hmu_u : ∀ u : csI.ShardPoset, u ≠ ⊤ →
          IncidenceAlgebra.mu ℤ (⊥ : csI.ShardPoset) u = g u := fun u hu_ne ↦ by
        let D := Finset.univ.filter fun i : B ↦ cs.IsRightDescent u.elem.1 i
        let K : Set (I : Set B) := {k | csI.IsRightDescent u.elem k}
        have hval_K : Subtype.val '' K = (D : Set B) := Set.ext fun b ↦ by
          simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and,
            K, D]
          exact ⟨fun ⟨_, hk, h⟩ ↦ h ▸ (cs.parabolicSystem_isRightDescent_iff _ _ _).mp hk,
            fun hb ↦ ⟨⟨b, cs.mem_of_isRightDescent_of_mem_parabolic u.elem.2 hb⟩,
              (cs.parabolicSystem_isRightDescent_iff _ _ _).mpr hb, rfl⟩⟩
        have hD_lt : D.card < n := by
          rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun _ hb ↦ cs.mem_of_isRightDescent_of_mem_parabolic u.elem.2
                (Finset.mem_filter.mp hb).2,
              fun heq ↦ hu_ne (ShardPoset.ext (csI.eq_longestElement_of_forall_isRightDescent
                fun k ↦ by have hkD : k.1 ∈ D := by rw [heq]; exact k.2
                           exact (cs.parabolicSystem_isRightDescent_iff _ _ _).mpr
                             (Finset.mem_filter.mp hkD).2))⟩)
        let _ : Fintype (cs.parabolic (D : Set B)) := Fintype.ofFinite _
        have h1 : IncidenceAlgebra.mu ℤ (⊥ : csI.ShardPoset) u =
            IncidenceAlgebra.mu ℤ (⊥ : Set.Iic u) ⊤ :=
          (IncidenceAlgebra.mu_subtype_Iic (𝕜 := ℤ) (b := u) (⊥ : Set.Iic u) ⊤).symm
        have h2 := OrderIso.mu_map (𝕜 := ℤ) ((csI.shardIicOrderIso u.elem).trans
          (cs.nestedParabolicShardOrderIso (I : Set B) (D : Set B) K hval_K)) (⊥ : Set.Iic u) ⊤
        rw [OrderIso.map_bot, OrderIso.map_top] at h2; rw [h1, ← h2]; exact ih D.card hD_lt D rfl
      have hsum_mu : ∑ x : csI.ShardPoset, IncidenceAlgebra.mu ℤ (⊥ : csI.ShardPoset) x = 0 := by
        rw [← show Finset.Icc (⊥ : csI.ShardPoset) ⊤ = Finset.univ by ext x; simp,
          IncidenceAlgebra.sum_Icc_mu_right, ite_eq_right hne]
      have hsum_g : ∑ x : csI.ShardPoset, g x = 0 := by
        have h0 := cs.sum_shardMobius_formula_parabolic I; rw [ite_eq_left ⟨i₀, hi₀⟩] at h0
        exact (Fintype.sum_equiv ShardPoset.equiv _ _ fun _ ↦ rfl).trans h0
      have hsm := Finset.add_sum_erase Finset.univ
        (fun x : csI.ShardPoset ↦ IncidenceAlgebra.mu ℤ (⊥ : csI.ShardPoset) x) (Finset.mem_univ ⊤)
      have hsg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (⊤ : csI.ShardPoset))
      have hrest := Finset.sum_congr (s₁ := Finset.univ.erase (⊤ : csI.ShardPoset)) rfl
        fun x hx ↦ hmu_u x (Finset.ne_of_mem_erase hx)
      have hg_top : g ⊤ = f I := congrArg f (Finset.ext fun b ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ShardPoset.top_elem]
        exact ⟨cs.mem_of_isRightDescent_of_mem_parabolic csI.longestElement.2,
          fun hb ↦ (cs.parabolicSystem_isRightDescent_iff (I : Set B) _ ⟨b, hb⟩).mp
            (csI.isLongest_longestElement.isRightDescent ⟨b, hb⟩)⟩)
      linarith
    · have hIe := Finset.not_nonempty_iff_eq_empty.mp hI; subst hIe
      have : Subsingleton (cs.parabolicSystem ((∅ : Finset B) : Set B)).ShardPoset :=
        ⟨fun a b ↦ ShardPoset.ext (Subtype.ext (by
          have ha : a.elem.1 ∈ (⊥ : Subgroup W) := by simpa [cs.parabolic_empty] using a.elem.2
          have hb : b.elem.1 ∈ (⊥ : Subgroup W) := by simpa [cs.parabolic_empty] using b.elem.2
          rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]))⟩
      rw [Subsingleton.elim (⊤ : (cs.parabolicSystem ((∅ : Finset B) : Set B)).ShardPoset) ⊥,
        IncidenceAlgebra.mu_self]; simp [cs.parabolic_empty]

/-- **Reading's shard Möbius function formula** (Reading 2011, Theorem 4.3): in any finite Coxeter
system, `IncidenceAlgebra.mu ℤ (⊥ : cs.ShardPoset) (ShardPoset.ofElem v)` equals
`∑ J ⊆ D_R(v), (-1)^|J| * |W_J|`. -/
theorem mu_shardPoset_bot [Fintype W] [DecidableEq W] [Fintype B] (v : W)
    [DecidablePred (cs.IsRightDescent v)] :
    IncidenceAlgebra.mu ℤ (⊥ : cs.ShardPoset) (ShardPoset.ofElem v) =
      ∑ J ∈ (Finset.univ.filter fun i : B ↦ cs.IsRightDescent v i).powerset,
        (-1 : ℤ) ^ J.card * (Nat.card (cs.parabolic (J : Set B)) : ℤ) := by
  classical
  let D := Finset.univ.filter fun i : B ↦ cs.IsRightDescent v i
  have hD : {i : B | cs.IsRightDescent v i} = (D : Set B) := Set.ext fun i ↦ by simp [D]
  let _ : Fintype (cs.parabolic (D : Set B)) := Fintype.ofFinite _
  let eEq : (cs.parabolicSystem {i : B | cs.IsRightDescent v i}).ShardPoset ≃o
      (cs.parabolicSystem (D : Set B)).ShardPoset :=
    ⟨⟨fun a ↦ ShardPoset.ofElem ⟨a.elem.1, hD ▸ a.elem.2⟩,
      fun b ↦ ShardPoset.ofElem ⟨b.elem.1, hD.symm ▸ b.elem.2⟩,
      fun _ ↦ ShardPoset.ext (Subtype.ext rfl), fun _ ↦ ShardPoset.ext (Subtype.ext rfl)⟩,
      by simp [cs.parabolicSystem_shardLE_iff]⟩
  have h1 : IncidenceAlgebra.mu ℤ (⊥ : cs.ShardPoset) (ShardPoset.ofElem v) =
      IncidenceAlgebra.mu ℤ (⊥ : Set.Iic (ShardPoset.ofElem (cs := cs) v)) ⊤ :=
    (IncidenceAlgebra.mu_subtype_Iic (𝕜 := ℤ) (b := ShardPoset.ofElem (cs := cs) v)
      (⊥ : Set.Iic (ShardPoset.ofElem (cs := cs) v)) ⊤).symm
  have h2 := OrderIso.mu_map (𝕜 := ℤ) ((cs.shardIicOrderIso v).trans eEq)
    (⊥ : Set.Iic (ShardPoset.ofElem (cs := cs) v)) ⊤
  rw [OrderIso.map_bot, OrderIso.map_top] at h2; rw [h1, ← h2]
  exact cs.mu_shardPoset_parabolic_bot_top D
end ShardMobius

/-! ### Non-vacuity witnesses on `TauCeti.permCoxeterSystem 3` ($S_3$) -/

section NonVacuity

private lemma parabolic_singleton {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    cs.parabolic ({i} : Set B) = Subgroup.zpowers (cs.simple i) :=
  le_antisymm (cs.parabolic_le_iff.mpr fun _ hj ↦
    (Set.mem_singleton_iff.mp hj) ▸ Subgroup.mem_zpowers _)
    (Subgroup.zpowers_le.mpr (cs.simple_mem_parabolic rfl))

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`, the shard intersection order exhibits a strict chain
`1 <_σ s₀ <_σ w₀`, strictly coarsens the right weak order (`s₀ ≤_R s₀ * s₁` while
`¬ s₀ ≤_σ s₀ * s₁`), and has total Möbius invariant `IncidenceAlgebra.mu ℤ ⊥ ⊤ = 3`. -/
theorem exists_shardOrder_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    (⊥ : cs.ShardPoset) < ShardPoset.ofElem (cs.simple 0) ∧
    ShardPoset.ofElem (cs.simple 0) < (⊤ : cs.ShardPoset) ∧
    cs.RightWeakLE (cs.simple 0) (cs.simple 0 * cs.simple 1) ∧
    ¬ cs.ShardLE (cs.simple 0) (cs.simple 0 * cs.simple 1) ∧
    IncidenceAlgebra.mu ℤ (⊥ : cs.ShardPoset) (⊤ : cs.ShardPoset) = 3 := by
  let cs := TauCeti.permCoxeterSystem 3
  let s0 : Equiv.Perm (Fin 3) := cs.simple 0; let s1 : Equiv.Perm (Fin 3) := cs.simple 1
  have hst : ∀ i : Fin 2, TauCeti.BraidGroup.strand (n := 3) i = i.castSucc := fun _ ↦
    Fin.ext (by simp)
  have hss : ∀ i : Fin 2, TauCeti.BraidGroup.strandSucc (n := 3) i = i.succ := fun _ ↦
    Fin.ext (by simp)
  have hs0 : s0 = Equiv.swap (0 : Fin 3) 1 := by
    rw [show s0 = TauCeti.BraidGroup.transposition 0 from TauCeti.permCoxeterSystem_simple 0,
      TauCeti.BraidGroup.transposition_eq_swap, hst, hss]; rfl
  have hs1 : s1 = Equiv.swap (1 : Fin 3) 2 := by
    rw [show s1 = TauCeti.BraidGroup.transposition 1 from TauCeti.permCoxeterSystem_simple 1,
      TauCeti.BraidGroup.transposition_eq_swap, hst, hss]; rfl
  have hlen_01 : cs.length (s0 * s1) = 2 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, hs0, hs1]; decide
  have hs0_lt_top : ShardPoset.ofElem s0 < (⊤ : cs.ShardPoset) :=
    ShardPoset.lt_iff.mpr ⟨cs.shardLE_longestElement s0, fun heq ↦ by
      have hd := cs.isRightDescent_iff.mp
        ((show s0 = cs.longestElement from heq) ▸ cs.isLongest_longestElement.isRightDescent 1)
      have h1 : cs.length s0 = 1 := cs.length_simple 0
      change cs.length (s0 * s1) + 1 = cs.length s0 at hd; omega⟩
  have hrw : cs.RightWeakLE s0 (s0 * s1) := by
    rw [cs.rightWeakLE_iff, cs.inv_simple, cs.simple_mul_simple_cancel_left,
      cs.length_simple, cs.length_simple, hlen_01]
  have hnot_shard : ¬ cs.ShardLE s0 (s0 * s1) := fun hsh ↦ by
    have hm : s0 ∈ cs.shardSubgroup (s0 * s1) := hsh.2 (Subgroup.subset_closure
      ⟨0, by rw [cs.isRightDescent_iff, cs.simple_mul_simple_self, cs.length_one, cs.length_simple],
        by simp [s0]⟩)
    have hD : {i : Fin 2 | cs.IsRightDescent (s0 * s1) i} = {1} := Set.ext fun i ↦ by
      fin_cases i
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.zero_eta]
        rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hs0, hs1, hst, hss]; decide
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.mk_one]
        rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hs0, hs1, hst, hss]; decide
    rw [cs.shardSubgroup_eq_map_parabolic, hD, parabolic_singleton cs 1,
      MonoidHom.map_zpowers] at hm
    obtain ⟨k, hk⟩ := hm; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hk
    have hconj : (s0 * s1) * s1 * (s0 * s1)⁻¹ = s0 * s1 * s0 := by rw [hs0, hs1]; decide
    have hsq : (s0 * s1 * s0) * (s0 * s1 * s0) = 1 := by rw [hs0, hs1]; decide
    have hne2 : s0 ≠ s0 * s1 * s0 := by rw [hs0, hs1]; decide
    rw [hconj] at hk; obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact cs.simple_ne_one 0 (hk.symm.trans (by rw [zpow_mul, zpow_two, hsq, one_zpow]))
    · exact hne2 (hk.symm.trans (by
        rw [zpow_add, zpow_mul, zpow_two, hsq, one_zpow, one_mul, zpow_one]))
  have hmu : IncidenceAlgebra.mu ℤ (⊥ : cs.ShardPoset) (⊤ : cs.ShardPoset) = 3 := by
    classical
    have hcard1 : ∀ i : Fin 2, Nat.card (cs.parabolic (({i} : Finset (Fin 2)) : Set (Fin 2))) = 2 :=
      fun i ↦ by rw [Finset.coe_singleton, parabolic_singleton cs i, Nat.card_zpowers]; exact
        orderOf_eq_prime (by rw [sq, cs.simple_mul_simple_self]) (cs.simple_ne_one i)
    rw [show (⊤ : cs.ShardPoset) = ShardPoset.ofElem cs.longestElement from rfl,
      cs.mu_shardPoset_bot cs.longestElement,
      show (Finset.univ.filter fun i : Fin 2 ↦ cs.IsRightDescent cs.longestElement i) = Finset.univ
        from Finset.filter_true_of_mem fun i _ ↦ cs.isLongest_longestElement.isRightDescent i,
      show (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hcard1 0, hcard1 1,
      show Nat.card (cs.parabolic ((∅ : Finset (Fin 2)) : Set (Fin 2))) = 1 by
        simp [cs.parabolic_empty],
      show Nat.card (cs.parabolic (({0, 1} : Finset (Fin 2)) : Set (Fin 2))) = 6 by
        rw [show (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) = Set.univ by
            ext i; fin_cases i <;> simp,
          cs.parabolic_univ, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_fin]; decide]; decide
  exact ⟨inferInstance, ShardPoset.lt_iff.mpr ⟨cs.one_shardLE s0, (cs.simple_ne_one 0).symm⟩,
    hs0_lt_top, hrw, hnot_shard, hmu⟩
end NonVacuity

end CoxeterSystem
