module

public import PaperLib.GroupTheory.Holomorph.BorsInvariant
public import PaperLib.GroupTheory.Holomorph.RegularSubgroup
public import Mathlib.Data.ZMod.Basic

import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Regular Permutation Subgroups and the Right Permutational Holomorph

A subgroup `N ≤ Equiv.Perm X` acts **regularly** (`MulAction.IsRegular N X`, from
`PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle`) when `X` is nonempty, `N` acts
pretransitively on `X`, and only `1` fixes any point; equivalently, `X` is nonempty and points map
uniquely to points, or basepoint evaluation `N → X` is bijective. Regularity is invariant under
bijections and conjugation.

For a group `G`, `Holomorph.rightRegPermHom : Gᵐᵒᵖ →* Equiv.Perm G` sends `g` to
`Equiv.mulRight g.unop`, with regular image `Holomorph.rightRegSubgroup G` conjugate via
`Equiv.inv G` to `leftRegSubgroup G`. The **right permutational holomorph**
`Holomorph.rightHolomorph G` is `Subgroup.normalizer (rightRegSubgroup G : Set (Equiv.Perm G))`,
isomorphic to `Holomorph G` via `Holomorph.rightHolomorphMulEquiv` and `Holomorph.rightAffineHom`.
We establish the order isomorphism `Holomorph.subgroupLeRightHolomorphOrderIso`, link regularity
on `Equiv.Perm G` with `Holomorph.IsRegularSubgroup` (from
`PaperLib.GroupTheory.Holomorph.RegularSubgroup`), prove conjugation and normalizer criteria,
and give witnesses on `ZMod 3` and `ZMod 4`.
(Note: `Holomorph.Basic` already defines `Holomorph.rightRegHom`, hence `rightRegPermHom`.)

## Main declarations

* `Equiv.Perm.isRegular_iff`, `Equiv.Perm.isRegular_iff_forall_existsUnique`,
  `Equiv.Perm.isRegular_iff_bijective_eval`, `Equiv.Perm.isRegular_map_permCongrHom_iff`,
  `Equiv.Perm.isRegular_comap_permCongrHom_iff`, `Equiv.Perm.isRegular_map_conj_iff`:
  regularity characterizations and invariance for subgroups of `Equiv.Perm X`.
* `Subgroup.normalizer_map_mulEquiv`: pushing forward a normalizer along a group isomorphism.
* `Holomorph.rightRegPermHom`, `Holomorph.rightRegSubgroup`,
  `Holomorph.rightRegSubgroup_isRegular`, `Holomorph.map_conj_inv_leftRegSubgroup`,
  `Holomorph.rightHolomorph`, `Holomorph.rightAffineHom`, `Holomorph.rightHolomorphMulEquiv`,
  `Holomorph.mem_rightHolomorph_iff_existsUnique`,
  `Holomorph.rightHolomorph_eq_closure`, `Holomorph.rightHolomorph_eq_range_toPerm`,
  `Holomorph.subgroupLeRightHolomorphOrderIso`, `Holomorph.isRegular_iff_existsUnique_affineMap`,
  `Holomorph.isRegular_iff_bijective_left_comap`,
  `Holomorph.isRegular_iff_isRegularSubgroup_comap_rightAffineHom`,
  `Holomorph.isRegularSubgroup_iff_isRegular_map_rightAffineHom`,
  `Holomorph.regularSubgroupLeRightHolomorphEquiv`, `Holomorph.conj_affineMap_affineMap`,
  `Holomorph.mem_normalizer_rightHolomorph_toPerm_iff`,
  `Holomorph.map_conj_toPerm_le_rightHolomorph`.
* `Holomorph.rightRegSubgroup_isRegular_multiplicative_zmod_three`,
  `Equiv.Perm.not_isPretransitive_range_toPerm`, `Equiv.Perm.not_isRegular_range_toPerm`,
  `Holomorph.not_isRegular_rightHolomorph_of_nontrivial_mulAut`,
  `Holomorph.not_isRegular_range_toPerm_multiplicative_zmod_three`,
  `Holomorph.not_isRegular_rightHolomorph_multiplicative_zmod_three`,
  `Holomorph.swap_not_mem_rightHolomorph_multiplicative_zmod_four`,
  `Holomorph.rightHolomorph_lt_top_multiplicative_zmod_four`.
-/

public section

/-! ### Regular permutation subgroups -/

namespace Equiv.Perm

variable {X : Type*}

/-- Characterization of `MulAction.IsRegular N X` for `N ≤ Equiv.Perm X`: `X` is nonempty, `N`
acts pretransitively on `X`, and only `1` fixes any point of `X`. -/
theorem isRegular_iff (N : Subgroup (Equiv.Perm X)) :
    MulAction.IsRegular N X ↔ Nonempty X ∧ MulAction.IsPretransitive N X ∧
      ∀ (n : N) (x : X), (n : Equiv.Perm X) x = x → n = 1 := by
  rw [MulAction.isRegular_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact MulAction.isSemiregular_iff_eq_one_of_smul_eq N X

/-- `N ≤ Equiv.Perm X` is regular iff `X` is nonempty and every `x, y : X` are linked by a unique
`n : N`. -/
theorem isRegular_iff_forall_existsUnique (N : Subgroup (Equiv.Perm X)) :
    MulAction.IsRegular N X ↔ Nonempty X ∧ ∀ x y : X, ∃! n : N, (n : Equiv.Perm X) x = y :=
  MulAction.isRegular_iff_existsUnique_smul N X

/-- `N ≤ Equiv.Perm X` is regular iff evaluation at `x₀ : X` is bijective. -/
theorem isRegular_iff_bijective_eval (N : Subgroup (Equiv.Perm X)) (x₀ : X) :
    MulAction.IsRegular N X ↔ Function.Bijective (fun n : N ↦ (n : Equiv.Perm X) x₀) := by
  constructor
  · exact fun hN ↦ hN.bijective_smul x₀
  · intro hbij
    rw [isRegular_iff]
    refine ⟨⟨x₀⟩, MulAction.IsPretransitive.of_orbit (x₀ := x₀) hbij.surjective, fun n x hx ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hbij.surjective x
    have hconj : ((m⁻¹ * n * m : N) : Equiv.Perm X) x₀ = ((1 : N) : Equiv.Perm X) x₀ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply]
      rw [hx, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    simpa [mul_assoc] using congrArg (fun t : N ↦ m * t * m⁻¹) (hbij.injective hconj)

/-- Transporting a subgroup of `Equiv.Perm X` along `e : X ≃ Y` preserves regularity. -/
theorem isRegular_map_permCongrHom_iff {Y : Type*} (e : X ≃ Y)
    (N : Subgroup (Equiv.Perm X)) :
    MulAction.IsRegular (N.map e.permCongrHom.toMonoidHom) Y ↔ MulAction.IsRegular N X := by
  rw [isRegular_iff, isRegular_iff]
  refine and_congr ⟨fun ⟨y⟩ ↦ ⟨e.symm y⟩, fun ⟨x⟩ ↦ ⟨e x⟩⟩
    (and_congr (Equiv.isPretransitive_map_permCongrHom_iff e N)
      ⟨fun h n x hx ↦ ?_, fun h ⟨_, ⟨n, hn, rfl⟩⟩ y hy ↦ ?_⟩)
  · have hn : (⟨e.permCongrHom n, ⟨n, n.2, rfl⟩⟩ :
        N.map e.permCongrHom.toMonoidHom) = 1 :=
      h _ (e x) (by simp [Equiv.permCongrHom_coe, hx])
    exact Subtype.ext (e.permCongrHom.injective
      ((congrArg Subtype.val hn).trans (map_one e.permCongrHom).symm))
  · have hnx : n (e.symm y) = e.symm y :=
      e.injective (by simpa [Equiv.permCongrHom_coe] using hy)
    have hn_val : n = 1 := congrArg Subtype.val (h ⟨n, hn⟩ (e.symm y) hnx)
    ext z; simp [Equiv.permCongrHom_coe, hn_val]

/-- Pulling back a subgroup of `Equiv.Perm Y` along `e.permCongrHom` preserves regularity. -/
theorem isRegular_comap_permCongrHom_iff {Y : Type*} (e : X ≃ Y)
    (M : Subgroup (Equiv.Perm Y)) :
    MulAction.IsRegular (M.comap e.permCongrHom.toMonoidHom) X ↔ MulAction.IsRegular M Y := by
  rw [Subgroup.comap_equiv_eq_map_symm' e.permCongrHom M, Equiv.permCongrHom_symm]
  exact isRegular_map_permCongrHom_iff e.symm M

/-- Conjugating a subgroup of `Equiv.Perm X` by `σ : Equiv.Perm X` preserves regularity. -/
theorem isRegular_map_conj_iff (σ : Equiv.Perm X) (N : Subgroup (Equiv.Perm X)) :
    MulAction.IsRegular (Subgroup.map (MulAut.conj σ).toMonoidHom N) X ↔
      MulAction.IsRegular N X := by
  rw [Equiv.conj_eq_permCongrHom]
  exact isRegular_map_permCongrHom_iff σ N

end Equiv.Perm

namespace Subgroup

/-- Pushing forward the normalizer of `H` along a group isomorphism `e : A ≃* B` yields the
normalizer of `H.map e.toMonoidHom`. -/
theorem normalizer_map_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (H : Subgroup A) : (normalizer (H : Set A)).map e.toMonoidHom =
      normalizer ((H.map e.toMonoidHom : Subgroup B) : Set B) := by
  refine le_antisymm (le_normalizer_map e.toMonoidHom) fun y hy ↦ ?_
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id A := by ext x; simp
  have hback : (normalizer ((H.map e.toMonoidHom : Subgroup B) : Set B)).map
      e.symm.toMonoidHom ≤ normalizer (H : Set A) := by
    refine (le_normalizer_map e.symm.toMonoidHom).trans ?_
    rw [map_map, hcomp, map_id]
  exact ⟨e.symm y, hback ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

end Subgroup

/-! ### Right regular representation and right permutational holomorph -/

namespace Holomorph

/-- Right regular permutation representation `Gᵐᵒᵖ →* Equiv.Perm G` (`Equiv.mulRight g.unop`). -/
def rightRegPermHom (G : Type*) [Group G] : Gᵐᵒᵖ →* Equiv.Perm G where
  toFun g := Equiv.mulRight g.unop
  map_one' := Equiv.mulRight_one
  map_mul' _ _ := by simp [Equiv.mulRight_mul]

/-- Definitional unfolding of `Holomorph.rightRegPermHom`. -/
theorem rightRegPermHom_def (G : Type*) [Group G] (g : Gᵐᵒᵖ) :
    rightRegPermHom G g = Equiv.mulRight g.unop := by rfl

/-- Evaluation of `Holomorph.rightRegPermHom` at `g : Gᵐᵒᵖ` and `x : G`. -/
@[simp, grind =] theorem rightRegPermHom_apply {G : Type*} [Group G] (g : Gᵐᵒᵖ) (x : G) :
    rightRegPermHom G g x = x * g.unop := by rfl

/-- `Holomorph.rightRegPermHom G` is injective. -/
theorem rightRegPermHom_injective (G : Type*) [Group G] :
    Function.Injective (rightRegPermHom G) :=
  fun _ _ h ↦ MulOpposite.unop_injective (by simpa using Equiv.Perm.ext_iff.mp h 1)

/-- The right regular subgroup of `Equiv.Perm G`, defined as `(rightRegPermHom G).range`. -/
def rightRegSubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) := (rightRegPermHom G).range

/-- Definitional unfolding of `Holomorph.rightRegSubgroup`. -/
theorem rightRegSubgroup_def (G : Type*) [Group G] :
    rightRegSubgroup G = (rightRegPermHom G).range := by rfl

/-- Membership characterization for `Holomorph.rightRegSubgroup`. -/
@[simp, grind =] theorem mem_rightRegSubgroup_iff {G : Type*} [Group G] {π : Equiv.Perm G} :
    π ∈ rightRegSubgroup G ↔ ∃ g : G, Equiv.mulRight g = π := by
  rw [rightRegSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.unop, hg⟩, fun ⟨g, hg⟩ ↦ ⟨MulOpposite.op g, hg⟩⟩

/-- Every right multiplication `Equiv.mulRight g` belongs to `rightRegSubgroup G`. -/
theorem mulRight_mem_rightRegSubgroup {G : Type*} [Group G] (g : G) :
    Equiv.mulRight g ∈ rightRegSubgroup G := mem_rightRegSubgroup_iff.mpr ⟨g, rfl⟩

/-- `toPerm (rightRegHom G g)` equals `rightRegPermHom G (MulOpposite.op g⁻¹)`. -/
theorem toPerm_rightRegHom_eq_rightRegPermHom {G : Type*} [Group G] (g : G) :
    toPerm (rightRegHom G g) = rightRegPermHom G (MulOpposite.op g⁻¹) := by
  rw [toPerm_rightRegHom, rightRegPermHom_def, MulOpposite.unop_op]

/-- Mapping `(rightRegHom G).range` along `toPerm` yields `rightRegSubgroup G`. -/
theorem map_toPerm_range_rightRegHom (G : Type*) [Group G] :
    (rightRegHom G).range.map toPerm = rightRegSubgroup G := by
  ext π; simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and,
    toPerm_rightRegHom, mem_rightRegSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, hg⟩, fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by simpa using hg⟩⟩

/-- The right regular subgroup `Holomorph.rightRegSubgroup G` is regular in `Equiv.Perm G`. -/
theorem rightRegSubgroup_isRegular (G : Type*) [Group G] :
    MulAction.IsRegular (rightRegSubgroup G) G := by
  rw [Equiv.Perm.isRegular_iff_forall_existsUnique]
  refine ⟨⟨1⟩, fun x y ↦ ?_⟩
  refine ⟨⟨Equiv.mulRight (x⁻¹ * y), mulRight_mem_rightRegSubgroup _⟩, by simp, fun n hn ↦ ?_⟩
  rcases mem_rightRegSubgroup_iff.mp n.2 with ⟨g, hg⟩
  have hgx : x * g = y := by simpa [← hg] using hn
  exact Subtype.ext (hg.symm.trans (congrArg Equiv.mulRight (eq_inv_mul_of_mul_eq hgx)))

/-- The natural cardinality of `Holomorph.rightRegSubgroup G` equals `Nat.card G`. -/
theorem natCard_rightRegSubgroup (G : Type*) [Group G] :
    Nat.card (rightRegSubgroup G) = Nat.card G := (rightRegSubgroup_isRegular G).natCard_eq

/-- Conjugating `Equiv.mulLeft g` by group inversion `Equiv.inv G` yields `Equiv.mulRight g⁻¹`. -/
theorem conj_inv_mulLeft {G : Type*} [Group G] (g : G) :
    MulAut.conj (Equiv.inv G) (Equiv.mulLeft g) = Equiv.mulRight g⁻¹ := by
  ext x; simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Conjugating `Equiv.mulRight g` by group inversion `Equiv.inv G` yields `Equiv.mulLeft g⁻¹`. -/
theorem conj_inv_mulRight {G : Type*} [Group G] (g : G) :
    MulAut.conj (Equiv.inv G) (Equiv.mulRight g) = Equiv.mulLeft g⁻¹ := by
  ext x; simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Conjugating `leftRegSubgroup G` by `Equiv.inv G` yields `rightRegSubgroup G`. -/
theorem map_conj_inv_leftRegSubgroup (G : Type*) [Group G] :
    Subgroup.map (MulAut.conj (Equiv.inv G)).toMonoidHom (leftRegSubgroup G) =
      rightRegSubgroup G := by
  ext π; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    mem_leftRegSubgroup_iff, mem_rightRegSubgroup_iff]
  exact ⟨fun ⟨_, ⟨g, rfl⟩, h⟩ ↦ ⟨g⁻¹, h ▸ (conj_inv_mulLeft g).symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨Equiv.mulLeft g⁻¹, ⟨g⁻¹, rfl⟩, by rw [conj_inv_mulLeft, inv_inv, hg]⟩⟩

/-- Conjugating `rightRegSubgroup G` by `Equiv.inv G` yields `leftRegSubgroup G`. -/
theorem map_conj_inv_rightRegSubgroup (G : Type*) [Group G] :
    Subgroup.map (MulAut.conj (Equiv.inv G)).toMonoidHom (rightRegSubgroup G) =
      leftRegSubgroup G := by
  ext π; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    mem_rightRegSubgroup_iff, mem_leftRegSubgroup_iff]
  exact ⟨fun ⟨_, ⟨g, rfl⟩, h⟩ ↦ ⟨g⁻¹, h ▸ (conj_inv_mulRight g).symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨Equiv.mulRight g⁻¹, ⟨g⁻¹, rfl⟩, by rw [conj_inv_mulRight, inv_inv, hg]⟩⟩

/-- The right permutational holomorph of `G`, defined as `normalizer (rightRegSubgroup G)`. -/
def rightHolomorph (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  Subgroup.normalizer (rightRegSubgroup G : Set (Equiv.Perm G))

/-- Definitional unfolding of `Holomorph.rightHolomorph`. -/
theorem rightHolomorph_def (G : Type*) [Group G] :
    rightHolomorph G = Subgroup.normalizer (rightRegSubgroup G : Set (Equiv.Perm G)) := by rfl

/-- Containment in `rightHolomorph G` is equivalent to normalizing `rightRegSubgroup G`. -/
theorem le_rightHolomorph_iff_le_normalizer {G : Type*} [Group G] (N : Subgroup (Equiv.Perm G)) :
    N ≤ rightHolomorph G ↔ N ≤ Subgroup.normalizer (rightRegSubgroup G : Set (Equiv.Perm G)) := by
  rw [rightHolomorph_def]

/-- Right-affine homomorphism `Holomorph G →* Equiv.Perm G` sending `⟨g, α⟩ ↦ α.affineMap g⁻¹`. -/
def rightAffineHom (G : Type*) [Group G] : Holomorph G →* Equiv.Perm G where
  toFun w := w.right.affineMap w.left⁻¹
  map_one' := by simp
  map_mul' _ _ := by
    rw [Holomorph.mul_left, SemidirectProduct.mul_right, mul_inv_rev, ← map_inv,
      MulAut.affineMap_mul]

/-- Definitional unfolding of `Holomorph.rightAffineHom`. -/
theorem rightAffineHom_def {G : Type*} [Group G] (w : Holomorph G) :
    rightAffineHom G w = w.right.affineMap w.left⁻¹ := by rfl

/-- Evaluation of `Holomorph.rightAffineHom` at `w : Holomorph G` and `x : G`. -/
@[simp, grind =] theorem rightAffineHom_apply {G : Type*} [Group G] (w : Holomorph G) (x : G) :
    rightAffineHom G w x = w.right x * w.left⁻¹ := MulAut.affineMap_apply w.right w.left⁻¹ x

/-- `Holomorph.rightAffineHom G` equals `Holomorph.toPerm` conjugated by `Equiv.inv G`. -/
theorem rightAffineHom_eq_conj_inv_toPerm {G : Type*} [Group G] (w : Holomorph G) :
    rightAffineHom G w = MulAut.conj (Equiv.inv G) (toPerm w) := (conj_inv_toPerm w).symm

/-- `Holomorph.rightAffineHom G` is injective. -/
theorem rightAffineHom_injective (G : Type*) [Group G] :
    Function.Injective (rightAffineHom G) :=
  fun _ _ h ↦ toPerm_injective ((MulAut.conj (Equiv.inv G)).injective (by
    rw [← rightAffineHom_eq_conj_inv_toPerm, ← rightAffineHom_eq_conj_inv_toPerm, h]))

/-- Image of a left translation `SemidirectProduct.inl g` under `rightAffineHom G`. -/
@[simp] theorem rightAffineHom_inl {G : Type*} [Group G] (g : G) :
    rightAffineHom G (SemidirectProduct.inl g : Holomorph G) = Equiv.mulRight g⁻¹ := by
  rw [rightAffineHom_def, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    MulAut.affineMap_one_left]

/-- Image of an automorphism `SemidirectProduct.inr α` under `rightAffineHom G`. -/
@[simp] theorem rightAffineHom_inr {G : Type*} [Group G] (α : MulAut G) :
    rightAffineHom G (SemidirectProduct.inr α : Holomorph G) = MulAut.toPerm G α := by
  rw [rightAffineHom_def, SemidirectProduct.left_inr, SemidirectProduct.right_inr, inv_one,
    MulAut.affineMap_one_right]

/-- Conjugating the normalizer of `leftRegSubgroup G` by `Equiv.inv G` yields `rightHolomorph G`.
-/
theorem map_conj_inv_normalizer_leftRegSubgroup (G : Type*) [Group G] :
    Subgroup.map (MulAut.conj (Equiv.inv G)).toMonoidHom
        (Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G))) = rightHolomorph G := by
  rw [Subgroup.normalizer_map_mulEquiv, map_conj_inv_leftRegSubgroup, rightHolomorph_def]

/-- Explicit isomorphism `Holomorph G ≃* rightHolomorph G` conjugating `mulEquivNormalizer G`. -/
def rightHolomorphMulEquiv (G : Type*) [Group G] : Holomorph G ≃* rightHolomorph G :=
  (mulEquivNormalizer G).trans (((MulAut.conj (Equiv.inv G)).subgroupMap
    (Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)))).trans
      (MulEquiv.subgroupCongr (map_conj_inv_normalizer_leftRegSubgroup G)))

/-- Definitional unfolding of `Holomorph.rightHolomorphMulEquiv`. -/
theorem rightHolomorphMulEquiv_def (G : Type*) [Group G] :
    rightHolomorphMulEquiv G =
      (mulEquivNormalizer G).trans (((MulAut.conj (Equiv.inv G)).subgroupMap
        (Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)))).trans
          (MulEquiv.subgroupCongr (map_conj_inv_normalizer_leftRegSubgroup G))) := by rfl

/-- Underlying permutation of `rightHolomorphMulEquiv G z`. -/
@[simp, grind =] theorem coe_rightHolomorphMulEquiv_apply {G : Type*} [Group G]
    (z : Holomorph G) :
    (rightHolomorphMulEquiv G z : Equiv.Perm G) = z.right.affineMap z.left⁻¹ := by
  change MulAut.conj (Equiv.inv G) (mulEquivNormalizer G z : Equiv.Perm G) = _
  rw [coe_mulEquivNormalizer_apply, conj_inv_toPerm]

/-- Coercion of `rightHolomorphMulEquiv G z` to `Equiv.Perm G` equals `rightAffineHom G z`. -/
theorem coe_rightHolomorphMulEquiv_eq_rightAffineHom {G : Type*} [Group G] (z : Holomorph G) :
    (rightHolomorphMulEquiv G z : Equiv.Perm G) = rightAffineHom G z :=
  coe_rightHolomorphMulEquiv_apply z

/-- Left coordinate of `(rightHolomorphMulEquiv G).symm π`. -/
@[simp] theorem rightHolomorphMulEquiv_symm_left {G : Type*} [Group G] (π : rightHolomorph G) :
    ((rightHolomorphMulEquiv G).symm π).left = ((π : Equiv.Perm G) 1)⁻¹ := by
  have happ :
      (rightHolomorphMulEquiv G ((rightHolomorphMulEquiv G).symm π) : Equiv.Perm G) = π :=
    congrArg Subtype.val ((rightHolomorphMulEquiv G).apply_symm_apply π)
  rw [coe_rightHolomorphMulEquiv_apply] at happ
  have h1 := Equiv.Perm.ext_iff.mp happ 1
  rw [MulAut.affineMap_apply, map_one, one_mul] at h1; exact inv_eq_iff_eq_inv.mp h1

/-- Automorphism coordinate of `(rightHolomorphMulEquiv G).symm π` evaluated at `x : G`. -/
@[simp] theorem rightHolomorphMulEquiv_symm_right_apply {G : Type*} [Group G]
    (π : rightHolomorph G) (x : G) : ((rightHolomorphMulEquiv G).symm π).right x =
      (π : Equiv.Perm G) x * ((π : Equiv.Perm G) 1)⁻¹ := by
  have happ :
      (rightHolomorphMulEquiv G ((rightHolomorphMulEquiv G).symm π) : Equiv.Perm G) = π :=
    congrArg Subtype.val ((rightHolomorphMulEquiv G).apply_symm_apply π)
  rw [coe_rightHolomorphMulEquiv_apply] at happ
  have hx := Equiv.Perm.ext_iff.mp happ x
  rw [MulAut.affineMap_apply, rightHolomorphMulEquiv_symm_left, inv_inv] at hx
  exact eq_mul_inv_of_mul_eq hx

/-- Every value of `rightAffineHom G` belongs to `rightHolomorph G`. -/
theorem rightAffineHom_mem_rightHolomorph {G : Type*} [Group G] (w : Holomorph G) :
    rightAffineHom G w ∈ rightHolomorph G := by
  rw [← coe_rightHolomorphMulEquiv_eq_rightAffineHom]; exact (rightHolomorphMulEquiv G w).2

/-- Pushing forward any `K : Subgroup (Holomorph G)` along `rightAffineHom G` lands in
`rightHolomorph G`. -/
theorem map_rightAffineHom_le_rightHolomorph {G : Type*} [Group G] (K : Subgroup (Holomorph G)) :
    K.map (rightAffineHom G) ≤ rightHolomorph G := by
  rw [Subgroup.map_le_iff_le_comap]
  intro w _
  exact rightAffineHom_mem_rightHolomorph w

/-- The range of `Holomorph.rightAffineHom G` is `Holomorph.rightHolomorph G`. -/
theorem range_rightAffineHom_eq_rightHolomorph (G : Type*) [Group G] :
    (rightAffineHom G).range = rightHolomorph G := by
  ext π; refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ rightAffineHom_mem_rightHolomorph w, fun hπ ↦ ?_⟩
  refine ⟨(rightHolomorphMulEquiv G).symm ⟨π, hπ⟩, ?_⟩
  rw [← coe_rightHolomorphMulEquiv_eq_rightAffineHom]
  exact congrArg Subtype.val ((rightHolomorphMulEquiv G).apply_symm_apply ⟨π, hπ⟩)

/-- `π ∈ rightHolomorph G` iff there is a unique `(g, α) : G × MulAut G` with
`π = α.affineMap g`. -/
theorem mem_rightHolomorph_iff_existsUnique {G : Type*} [Group G] {π : Equiv.Perm G} :
    π ∈ rightHolomorph G ↔ ∃! p : G × MulAut G, π = p.2.affineMap p.1 := by
  constructor
  · intro hπ; obtain ⟨w, hw⟩ := (range_rightAffineHom_eq_rightHolomorph G).symm ▸ hπ
    refine ⟨(w.left⁻¹, w.right), hw.symm, fun p hp ↦ ?_⟩
    obtain ⟨hα, hg⟩ := MulAut.affineMap_eq_iff.mp (hp.symm.trans hw.symm); exact Prod.ext hg hα
  · rintro ⟨p, rfl, _⟩
    simpa [rightAffineHom_def] using
      rightAffineHom_mem_rightHolomorph (⟨p.1⁻¹, p.2⟩ : Holomorph G)

/-- `π ∈ rightHolomorph G` iff `π = α.affineMap g` for some `g : G` and `α : MulAut G`. -/
theorem mem_rightHolomorph_iff {G : Type*} [Group G] {π : Equiv.Perm G} :
    π ∈ rightHolomorph G ↔ ∃ (g : G) (α : MulAut G), π = α.affineMap g := by
  rw [mem_rightHolomorph_iff_existsUnique]
  refine ⟨fun ⟨p, hp, _⟩ ↦ ⟨p.1, p.2, hp⟩, fun ⟨g, α, h⟩ ↦ ⟨(g, α), h, fun q hq ↦ ?_⟩⟩
  obtain ⟨hα, hg⟩ := MulAut.affineMap_eq_iff.mp (hq.symm.trans h); exact Prod.ext hg hα

/-- Every right-affine permutation `α.affineMap g` belongs to `rightHolomorph G`. -/
theorem affineMap_mem_rightHolomorph {G : Type*} [Group G] (α : MulAut G) (g : G) :
    α.affineMap g ∈ rightHolomorph G := mem_rightHolomorph_iff.mpr ⟨g, α, rfl⟩

/-- Every automorphism permutation `MulAut.toPerm G α` belongs to `rightHolomorph G`. -/
theorem toPerm_mem_rightHolomorph {G : Type*} [Group G] (α : MulAut G) :
    MulAut.toPerm G α ∈ rightHolomorph G :=
  mem_rightHolomorph_iff.mpr ⟨1, α, (MulAut.affineMap_one_right α).symm⟩

/-- The image of `MulAut.toPerm G` is contained in `rightHolomorph G`. -/
theorem range_toPerm_le_rightHolomorph (G : Type*) [Group G] :
    (MulAut.toPerm G).range ≤ rightHolomorph G :=
  fun _ ⟨α, hα⟩ ↦ hα ▸ toPerm_mem_rightHolomorph α

/-- `rightRegSubgroup G` is contained in `rightHolomorph G`. -/
theorem rightRegSubgroup_le_rightHolomorph (G : Type*) [Group G] :
    rightRegSubgroup G ≤ rightHolomorph G := Subgroup.le_normalizer

/-- `rightRegSubgroup G` is a normal subgroup of `rightHolomorph G`. -/
theorem rightRegSubgroup_normal_rightHolomorph (G : Type*) [Group G] :
    ((rightRegSubgroup G).subgroupOf (rightHolomorph G)).Normal := by
  rw [rightHolomorph_def]; infer_instance

/-- The subgroups `rightRegSubgroup G` and `(MulAut.toPerm G).range` intersect trivially. -/
theorem inf_rightRegSubgroup_range_toPerm_eq_bot (G : Type*) [Group G] :
    rightRegSubgroup G ⊓ (MulAut.toPerm G).range = ⊥ := by
  rw [eq_bot_iff]; rintro π ⟨hreg, α, hα⟩
  rcases mem_rightRegSubgroup_iff.mp hreg with ⟨g, rfl⟩
  have hev := (Equiv.Perm.ext_iff.mp hα 1).symm; change Equiv.mulRight g 1 = α 1 at hev
  have h1 : g = 1 := by simpa [map_one] using hev
  subst h1; simp

/-- `rightHolomorph G` is generated by `rightRegSubgroup G` and `Set.range (MulAut.toPerm G)`. -/
theorem rightHolomorph_eq_closure (G : Type*) [Group G] : rightHolomorph G =
    Subgroup.closure
      ((rightRegSubgroup G : Set (Equiv.Perm G)) ∪ Set.range (MulAut.toPerm G)) := by
  apply le_antisymm
  · intro π hπ; rcases mem_rightHolomorph_iff.mp hπ with ⟨g, α, rfl⟩
    rw [MulAut.affineMap_def]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl (mulRight_mem_rightRegSubgroup g)))
      (Subgroup.subset_closure (Or.inr ⟨α, rfl⟩))
  · rw [Subgroup.closure_le]; rintro π (hπ | ⟨α, rfl⟩)
    · exact rightRegSubgroup_le_rightHolomorph G hπ
    · exact toPerm_mem_rightHolomorph α

/-- `rightHolomorph G` equals the subgroup join `rightRegSubgroup G ⊔ (MulAut.toPerm G).range`. -/
theorem rightHolomorph_eq_sup (G : Type*) [Group G] :
    rightHolomorph G = rightRegSubgroup G ⊔ (MulAut.toPerm G).range := by
  rw [rightHolomorph_eq_closure]
  refine le_antisymm ?_ (sup_le (Subgroup.subset_closure.trans
    (Subgroup.closure_mono Set.subset_union_left)) fun _ ⟨α, hα⟩ ↦
      hα ▸ Subgroup.subset_closure (Or.inr ⟨α, rfl⟩))
  rw [Subgroup.closure_le, Set.union_subset_iff]
  exact ⟨SetLike.coe_subset_coe.mpr le_sup_left,
    Set.range_subset_iff.mpr fun α ↦ Subgroup.mem_sup_right ⟨α, rfl⟩⟩

/-- As subgroups of `Equiv.Perm G`, `rightHolomorph G` coincides with
`(toPerm (G := G)).range`. -/
theorem rightHolomorph_eq_range_toPerm (G : Type*) [Group G] :
    rightHolomorph G = (toPerm (G := G)).range := by
  ext π; rw [mem_rightHolomorph_iff, MonoidHom.mem_range]
  refine ⟨fun ⟨g, α, h⟩ ↦ ⟨⟨g, MulAut.conj g⁻¹ * α⟩, ?_⟩,
    fun ⟨w, h⟩ ↦ ⟨w.left, MulAut.conj w.left * w.right, ?_⟩⟩
  · subst h; ext x; rw [toPerm_apply, MulAut.affineMap_apply]
    change g * (MulAut.conj g⁻¹ * α) x = α x * g; simp [mul_assoc]
  · subst h; ext x; rw [toPerm_apply, MulAut.affineMap_apply]; simp [mul_assoc]

/-- As subgroups of `Equiv.Perm G`, `rightHolomorph G` equals `normalizer (leftRegSubgroup G)`. -/
theorem rightHolomorph_eq_normalizer_leftRegSubgroup (G : Type*) [Group G] :
    rightHolomorph G = Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
  rw [rightHolomorph_eq_range_toPerm, range_toPerm_eq_normalizer]

/-- The natural cardinality of `rightHolomorph G` equals `Nat.card G * Nat.card (MulAut G)`. -/
theorem natCard_rightHolomorph (G : Type*) [Group G] :
    Nat.card (rightHolomorph G) = Nat.card G * Nat.card (MulAut G) := by
  rw [← Nat.card_congr (rightHolomorphMulEquiv G).toEquiv, card_eq]

/-- The cardinal of `rightHolomorph G` equals `Cardinal.mk G * Cardinal.mk (MulAut G)`. -/
theorem cardinalMk_rightHolomorph (G : Type*) [Group G] :
    Cardinal.mk (rightHolomorph G) = Cardinal.mk G * Cardinal.mk (MulAut G) := by
  rw [← Cardinal.mk_congr (rightHolomorphMulEquiv G).toEquiv, cardinalMk_eq]

/-! ### Subgroup correspondence and regularity in `rightHolomorph` -/

/-- Order isomorphism between subgroups `N : Subgroup (Equiv.Perm G)` normalizing
`rightRegSubgroup G` (`N ≤ rightHolomorph G`) and subgroups of `Holomorph G`. -/
def subgroupLeRightHolomorphOrderIso (G : Type*) [Group G] :
    {N : Subgroup (Equiv.Perm G) // N ≤ rightHolomorph G} ≃o Subgroup (Holomorph G) where
  toFun N := N.1.comap (rightAffineHom G)
  invFun K := ⟨K.map (rightAffineHom G), map_rightAffineHom_le_rightHolomorph K⟩
  left_inv N := by
    apply Subtype.ext; ext π; simp only [Subgroup.mem_map, Subgroup.mem_comap]
    refine ⟨fun ⟨_, hw, hπ⟩ ↦ hπ ▸ hw, fun hπ ↦ ?_⟩
    obtain ⟨w, hw⟩ := (range_rightAffineHom_eq_rightHolomorph G).symm ▸ N.2 hπ
    exact ⟨w, hw.symm ▸ hπ, hw⟩
  right_inv K := Subgroup.comap_map_eq_self_of_injective (rightAffineHom_injective G) K
  map_rel_iff' {M N} := by
    change M.1.comap (rightAffineHom G) ≤ N.1.comap (rightAffineHom G) ↔ M ≤ N
    refine ⟨fun hle π hπ ↦ ?_, fun hle _ hw ↦ hle hw⟩
    obtain ⟨w, rfl⟩ := (range_rightAffineHom_eq_rightHolomorph G).symm ▸ M.2 hπ; exact hle hπ

/-- Definitional unfolding of `Holomorph.subgroupLeRightHolomorphOrderIso`. -/
theorem subgroupLeRightHolomorphOrderIso_def (G : Type*) [Group G] :
    subgroupLeRightHolomorphOrderIso G =
      { toFun := fun N ↦ N.1.comap (rightAffineHom G)
        invFun := fun K ↦ ⟨K.map (rightAffineHom G), map_rightAffineHom_le_rightHolomorph K⟩
        left_inv := fun N ↦ by
          apply Subtype.ext; ext π; simp only [Subgroup.mem_map, Subgroup.mem_comap]
          refine ⟨fun ⟨_, hw, hπ⟩ ↦ hπ ▸ hw, fun hπ ↦ ?_⟩
          obtain ⟨w, hw⟩ := (range_rightAffineHom_eq_rightHolomorph G).symm ▸ N.2 hπ
          exact ⟨w, hw.symm ▸ hπ, hw⟩
        right_inv := fun K ↦
          Subgroup.comap_map_eq_self_of_injective (rightAffineHom_injective G) K
        map_rel_iff' := fun {M N} ↦ by
          change M.1.comap (rightAffineHom G) ≤ N.1.comap (rightAffineHom G) ↔ M ≤ N
          refine ⟨fun hle π hπ ↦ ?_, fun hle _ hw ↦ hle hw⟩
          obtain ⟨w, rfl⟩ := (range_rightAffineHom_eq_rightHolomorph G).symm ▸ M.2 hπ
          exact hle hπ } := by rfl

/-- Evaluation of `Holomorph.subgroupLeRightHolomorphOrderIso`. -/
@[simp, grind =] theorem subgroupLeRightHolomorphOrderIso_apply {G : Type*} [Group G]
    (N : {N : Subgroup (Equiv.Perm G) // N ≤ rightHolomorph G}) :
    subgroupLeRightHolomorphOrderIso G N = N.1.comap (rightAffineHom G) := by rfl

/-- Evaluation of the inverse of `Holomorph.subgroupLeRightHolomorphOrderIso`. -/
@[simp, grind =] theorem subgroupLeRightHolomorphOrderIso_symm_apply {G : Type*} [Group G]
    (K : Subgroup (Holomorph G)) : ((subgroupLeRightHolomorphOrderIso G).symm K :
      Subgroup (Equiv.Perm G)) = K.map (rightAffineHom G) := by rfl

/-- `N ≤ rightHolomorph G` is regular iff each `g : G` has a unique `α` with
`α.affineMap g ∈ N`. -/
theorem isRegular_iff_existsUnique_affineMap {G : Type*} [Group G]
    {N : Subgroup (Equiv.Perm G)} (hN : N ≤ rightHolomorph G) :
    MulAction.IsRegular N G ↔ ∀ g : G, ∃! α : MulAut G, α.affineMap g ∈ N := by
  rw [Equiv.Perm.isRegular_iff_bijective_eval N 1]
  constructor
  · intro hbij g; obtain ⟨n, hn⟩ := hbij.surjective g
    rcases mem_rightHolomorph_iff.mp (hN n.2) with ⟨h, α, hα⟩
    have hn1 : (n : Equiv.Perm G) 1 = g := hn
    have hg : h = g := by simpa [hα, MulAut.affineMap_apply] using hn1
    subst hg; refine ⟨α, by dsimp only; rw [← hα]; exact n.2, fun β hβ ↦ ?_⟩
    have hnb : (⟨β.affineMap h, hβ⟩ : N) = n := hbij.injective (by
      change (β.affineMap h) 1 = (n : Equiv.Perm G) 1
      rw [hn1, MulAut.affineMap_apply, map_one, one_mul])
    exact (MulAut.affineMap_eq_iff.mp ((congrArg Subtype.val hnb).trans hα)).1
  · intro huniq; refine ⟨fun n₁ n₂ h12 ↦ ?_, fun g ↦ ?_⟩
    · rcases mem_rightHolomorph_iff.mp (hN n₁.2) with ⟨g₁, α₁, hα₁⟩
      rcases mem_rightHolomorph_iff.mp (hN n₂.2) with ⟨g₂, α₂, hα₂⟩
      have hg12 : g₁ = g₂ := by simpa [hα₁, hα₂, MulAut.affineMap_apply] using h12
      subst hg12
      exact Subtype.ext (hα₁.trans (((huniq g₁).unique (hα₁ ▸ n₁.2) (hα₂ ▸ n₂.2)) ▸ hα₂.symm))
    · obtain ⟨α, hmem, _⟩ := huniq g
      exact ⟨⟨α.affineMap g, hmem⟩, by simp [MulAut.affineMap_apply]⟩

/-- `N ≤ rightHolomorph G` is regular iff `N.comap (rightAffineHom G)` projects bijectively to
`G`. -/
theorem isRegular_iff_bijective_left_comap {G : Type*} [Group G]
    {N : Subgroup (Equiv.Perm G)} (hN : N ≤ rightHolomorph G) :
    MulAction.IsRegular N G ↔
      Function.Bijective (fun w : N.comap (rightAffineHom G) ↦ w.1.left) := by
  rw [isRegular_iff_existsUnique_affineMap hN]
  constructor
  · intro huniq; refine ⟨fun w₁ w₂ hw ↦ ?_, fun g ↦ ?_⟩
    · change w₁.1.left = w₂.1.left at hw
      have h2 : w₂.1.right.affineMap w₁.1.left⁻¹ ∈ N := by
        have hw2 : w₂.1.right.affineMap w₂.1.left⁻¹ ∈ N := w₂.2; rwa [← hw] at hw2
      exact Subtype.ext (SemidirectProduct.ext hw ((huniq w₁.1.left⁻¹).unique w₁.2 h2))
    · obtain ⟨α, hα, _⟩ := huniq g⁻¹
      have hmem : (⟨g, α⟩ : Holomorph G) ∈ N.comap (rightAffineHom G) := by
        change rightAffineHom G ⟨g, α⟩ ∈ N; simpa [rightAffineHom_def] using hα
      exact ⟨⟨⟨g, α⟩, hmem⟩, rfl⟩
  · intro hbij g; obtain ⟨w, hw⟩ := hbij.surjective g⁻¹; change w.1.left = g⁻¹ at hw
    have hw2 : w.1.right.affineMap g ∈ N := by
      have hwmem : w.1.right.affineMap w.1.left⁻¹ ∈ N := w.2; rwa [hw, inv_inv] at hwmem
    refine ⟨w.1.right, hw2, fun β hβ ↦ ?_⟩
    have hmem : (⟨g⁻¹, β⟩ : Holomorph G) ∈ N.comap (rightAffineHom G) := by
      change rightAffineHom G ⟨g⁻¹, β⟩ ∈ N; simpa [rightAffineHom_def] using hβ
    exact congrArg (fun x : N.comap (rightAffineHom G) ↦ x.1.right)
      (hbij.injective (by simpa using hw.symm) :
        (⟨⟨g⁻¹, β⟩, hmem⟩ : N.comap (rightAffineHom G)) = w)

/-- A subgroup `N ≤ rightHolomorph G` acts regularly on `G` iff `N.comap (rightAffineHom G)` is a
regular subgroup of `Holomorph G` (`Holomorph.IsRegularSubgroup`). -/
theorem isRegular_iff_isRegularSubgroup_comap_rightAffineHom {G : Type*} [Group G]
    {N : Subgroup (Equiv.Perm G)} (hN : N ≤ rightHolomorph G) :
    MulAction.IsRegular N G ↔ Holomorph.IsRegularSubgroup (N.comap (rightAffineHom G)) := by
  rw [isRegular_iff_bijective_left_comap hN, isRegularSubgroup_iff_bijective_projLeft]
  rfl

/-- A subgroup `K ≤ Holomorph G` is regular (`Holomorph.IsRegularSubgroup`) iff its image
`K.map (rightAffineHom G)` in `Equiv.Perm G` acts regularly on `G`. -/
theorem isRegularSubgroup_iff_isRegular_map_rightAffineHom {G : Type*} [Group G]
    (K : Subgroup (Holomorph G)) :
    Holomorph.IsRegularSubgroup K ↔ MulAction.IsRegular (K.map (rightAffineHom G)) G := by
  have hle : K.map (rightAffineHom G) ≤ rightHolomorph G := map_rightAffineHom_le_rightHolomorph K
  rw [isRegular_iff_isRegularSubgroup_comap_rightAffineHom hle,
    Subgroup.comap_map_eq_self_of_injective (rightAffineHom_injective G) K]

/-- Bijection between regular `N ≤ rightHolomorph G` and subgroups of `Holomorph G` bijecting
onto `G` on the first coordinate. -/
def regularSubgroupLeRightHolomorphEquiv (G : Type*) [Group G] :
    {N : Subgroup (Equiv.Perm G) // MulAction.IsRegular N G ∧ N ≤ rightHolomorph G} ≃
      {K : Subgroup (Holomorph G) // Function.Bijective (fun w : K ↦ w.1.left)} where
  toFun N := ⟨subgroupLeRightHolomorphOrderIso G ⟨N.1, N.2.2⟩, by
    rw [subgroupLeRightHolomorphOrderIso_apply]
    exact (isRegular_iff_bijective_left_comap N.2.2).mp N.2.1⟩
  invFun K := ⟨((subgroupLeRightHolomorphOrderIso G).symm K.1 : Subgroup (Equiv.Perm G)),
    (isRegular_iff_bijective_left_comap
      ((subgroupLeRightHolomorphOrderIso G).symm K.1).2).mpr (by
        rw [subgroupLeRightHolomorphOrderIso_symm_apply,
          Subgroup.comap_map_eq_self_of_injective (rightAffineHom_injective G)]
        exact K.2),
    ((subgroupLeRightHolomorphOrderIso G).symm K.1).2⟩
  left_inv N := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val
      ((subgroupLeRightHolomorphOrderIso G).symm_apply_apply ⟨N.1, N.2.2⟩)
  right_inv K := by
    apply Subtype.ext; exact (subgroupLeRightHolomorphOrderIso G).apply_symm_apply K.1

/-- Definitional unfolding of `Holomorph.regularSubgroupLeRightHolomorphEquiv`. -/
theorem regularSubgroupLeRightHolomorphEquiv_def (G : Type*) [Group G] :
    regularSubgroupLeRightHolomorphEquiv G =
      { toFun := fun N ↦ ⟨subgroupLeRightHolomorphOrderIso G ⟨N.1, N.2.2⟩, by
          rw [subgroupLeRightHolomorphOrderIso_apply]
          exact (isRegular_iff_bijective_left_comap N.2.2).mp N.2.1⟩
        invFun := fun K ↦
          ⟨((subgroupLeRightHolomorphOrderIso G).symm K.1 : Subgroup (Equiv.Perm G)),
            (isRegular_iff_bijective_left_comap
              ((subgroupLeRightHolomorphOrderIso G).symm K.1).2).mpr (by
                rw [subgroupLeRightHolomorphOrderIso_symm_apply,
                  Subgroup.comap_map_eq_self_of_injective (rightAffineHom_injective G)]
                exact K.2),
            ((subgroupLeRightHolomorphOrderIso G).symm K.1).2⟩
        left_inv := fun N ↦ by
          apply Subtype.ext; dsimp only
          exact congrArg Subtype.val
            ((subgroupLeRightHolomorphOrderIso G).symm_apply_apply ⟨N.1, N.2.2⟩)
        right_inv := fun K ↦ by
          apply Subtype.ext
          exact (subgroupLeRightHolomorphOrderIso G).apply_symm_apply K.1 } := by
  rfl

/-- Evaluation of `Holomorph.regularSubgroupLeRightHolomorphEquiv` on the underlying subgroup. -/
@[simp, grind =] theorem regularSubgroupLeRightHolomorphEquiv_apply {G : Type*} [Group G]
    (N : {N : Subgroup (Equiv.Perm G) // MulAction.IsRegular N G ∧ N ≤ rightHolomorph G}) :
    (regularSubgroupLeRightHolomorphEquiv G N : Subgroup (Holomorph G)) =
      N.1.comap (rightAffineHom G) := by rfl

/-- Evaluation of the inverse of `Holomorph.regularSubgroupLeRightHolomorphEquiv` on the
underlying subgroup. -/
@[simp, grind =] theorem regularSubgroupLeRightHolomorphEquiv_symm_apply {G : Type*} [Group G]
    (K : {K : Subgroup (Holomorph G) // Function.Bijective (fun w : K ↦ w.1.left)}) :
    ((regularSubgroupLeRightHolomorphEquiv G).symm K : Subgroup (Equiv.Perm G)) =
      K.1.map (rightAffineHom G) := by rfl

/-! ### Conjugation formulas and normalizer criteria in `rightHolomorph` -/

/-- Conjugation formula between two right-affine permutations in `rightHolomorph G`. -/
theorem conj_affineMap_affineMap {G : Type*} [Group G] (β α : MulAut G) (h g : G) :
    MulAut.conj (β.affineMap h) (α.affineMap g) =
      (β * α * β⁻¹).affineMap ((β * α * β⁻¹) h⁻¹ * β g * h) := by
  ext x; simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, mul_assoc]

/-- Conjugating `α.affineMap g` by `MulAut.toPerm G β` yields `(β * α * β⁻¹).affineMap (β g)`. -/
theorem conj_toPerm_affineMap {G : Type*} [Group G] (β α : MulAut G) (g : G) :
    MulAut.conj (MulAut.toPerm G β) (α.affineMap g) = (β * α * β⁻¹).affineMap (β g) := by
  simpa using conj_affineMap_affineMap β α 1 g

/-- Conjugating `α.affineMap g` by `Equiv.mulRight h` yields `α.affineMap (α h⁻¹ * g * h)`. -/
theorem conj_mulRight_affineMap {G : Type*} [Group G] (h : G) (α : MulAut G) (g : G) :
    MulAut.conj (Equiv.mulRight h) (α.affineMap g) = α.affineMap (α h⁻¹ * g * h) := by
  simpa using conj_affineMap_affineMap (1 : MulAut G) α h g

/-- Conjugating `Equiv.mulRight h` by `α.affineMap g` yields `Equiv.mulRight (g⁻¹ * α h * g)`. -/
theorem conj_affineMap_mulRight {G : Type*} [Group G] (α : MulAut G) (g h : G) :
    MulAut.conj (α.affineMap g) (Equiv.mulRight h) = Equiv.mulRight (g⁻¹ * α h * g) := by
  simpa [mul_assoc] using conj_affineMap_affineMap α (1 : MulAut G) g h

/-- Conjugating `Equiv.mulRight g` by `MulAut.toPerm G β` yields `Equiv.mulRight (β g)`. -/
theorem conj_toPerm_mulRight {G : Type*} [Group G] (β : MulAut G) (g : G) :
    MulAut.conj (MulAut.toPerm G β) (Equiv.mulRight g) = Equiv.mulRight (β g) := by
  simpa using conj_toPerm_affineMap β (1 : MulAut G) g

/-- Conjugating `α.affineMap g` by `Equiv.inv G` yields `(MulAut.conj g⁻¹ * α).affineMap g⁻¹`. -/
theorem conj_inv_affineMap {G : Type*} [Group G] (α : MulAut G) (g : G) :
    MulAut.conj (Equiv.inv G) (α.affineMap g) = (MulAut.conj g⁻¹ * α).affineMap g⁻¹ := by
  ext x; simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, mul_assoc]

/-- Group inversion `Equiv.inv G` normalizes `rightHolomorph G` in `Equiv.Perm G`. -/
theorem inv_mem_normalizer_rightHolomorph (G : Type*) [Group G] :
    Equiv.inv G ∈ Subgroup.normalizer (rightHolomorph G : Set (Equiv.Perm G)) := by
  rw [Subgroup.mem_normalizer_iff]
  have hconj : ∀ τ ∈ rightHolomorph G, MulAut.conj (Equiv.inv G) τ ∈ rightHolomorph G := by
    intro τ hτ; rcases mem_rightHolomorph_iff.mp hτ with ⟨g, α, rfl⟩
    rw [conj_inv_affineMap]; exact affineMap_mem_rightHolomorph _ _
  refine fun π ↦ ⟨fun h ↦ hconj π h, fun h ↦ ?_⟩
  have hback := hconj _ h
  have hinv : MulAut.conj (Equiv.inv G) (MulAut.conj (Equiv.inv G) π) = π := by
    ext x; simp [MulAut.conj_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [← MulAut.conj_apply, hinv] at hback; exact hback

/-- Characterization of when `β.affineMap h` normalizes `H ≤ rightHolomorph G`. -/
theorem mem_normalizer_rightHolomorph_affineMap_iff {G : Type*} [Group G]
    {H : Subgroup (Equiv.Perm G)} (hH : H ≤ rightHolomorph G) (β : MulAut G) (h : G) :
    β.affineMap h ∈ Subgroup.normalizer (H : Set (Equiv.Perm G)) ↔ ∀ (α : MulAut G) (g : G),
      α.affineMap g ∈ H ↔ (β * α * β⁻¹).affineMap ((β * α * β⁻¹) h⁻¹ * β g * h) ∈ H := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hnorm α g; have heq := hnorm (α.affineMap g)
    rwa [← MulAut.conj_apply, conj_affineMap_affineMap] at heq
  · intro haff τ; refine ⟨fun hτ ↦ ?_, fun hconj ↦ ?_⟩
    · rcases mem_rightHolomorph_iff.mp (hH hτ) with ⟨g, α, rfl⟩
      rw [← MulAut.conj_apply, conj_affineMap_affineMap]; exact (haff α g).mp hτ
    · have hback : (β.affineMap h)⁻¹ * (β.affineMap h * τ * (β.affineMap h)⁻¹) * β.affineMap h ∈
          rightHolomorph G := (rightHolomorph G).mul_mem ((rightHolomorph G).mul_mem
        ((rightHolomorph G).inv_mem (affineMap_mem_rightHolomorph β h)) (hH hconj))
        (affineMap_mem_rightHolomorph β h)
      rw [← mul_assoc (β.affineMap h)⁻¹ (β.affineMap h * τ) (β.affineMap h)⁻¹,
        inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] at hback
      rcases mem_rightHolomorph_iff.mp hback with ⟨g, α, rfl⟩
      rw [← MulAut.conj_apply, conj_affineMap_affineMap] at hconj; exact (haff α g).mpr hconj

/-- Characterization of when `MulAut.toPerm G β` normalizes `H ≤ rightHolomorph G`. -/
theorem mem_normalizer_rightHolomorph_toPerm_iff {G : Type*} [Group G]
    {H : Subgroup (Equiv.Perm G)} (hH : H ≤ rightHolomorph G) (β : MulAut G) :
    MulAut.toPerm G β ∈ Subgroup.normalizer (H : Set (Equiv.Perm G)) ↔
      ∀ (α : MulAut G) (g : G), α.affineMap g ∈ H ↔ (β * α * β⁻¹).affineMap (β g) ∈ H := by
  simpa using mem_normalizer_rightHolomorph_affineMap_iff hH β 1

/-- Characterization of when `Equiv.mulRight h` normalizes `H ≤ rightHolomorph G`. -/
theorem mem_normalizer_rightHolomorph_mulRight_iff {G : Type*} [Group G]
    {H : Subgroup (Equiv.Perm G)} (hH : H ≤ rightHolomorph G) (h : G) :
    Equiv.mulRight h ∈ Subgroup.normalizer (H : Set (Equiv.Perm G)) ↔
      ∀ (α : MulAut G) (g : G), α.affineMap g ∈ H ↔ α.affineMap (α h⁻¹ * g * h) ∈ H := by
  simpa using mem_normalizer_rightHolomorph_affineMap_iff hH (1 : MulAut G) h

/-- Characterization of when `K ≤ rightHolomorph G` normalizes `H ≤ rightHolomorph G`. -/
theorem le_normalizer_iff_of_le_rightHolomorph {G : Type*} [Group G]
    {H K : Subgroup (Equiv.Perm G)} (hH : H ≤ rightHolomorph G) (hK : K ≤ rightHolomorph G) :
    K ≤ Subgroup.normalizer (H : Set (Equiv.Perm G)) ↔
      ∀ (β : MulAut G) (h : G), β.affineMap h ∈ K → ∀ (α : MulAut G) (g : G),
        α.affineMap g ∈ H → (β * α * β⁻¹).affineMap ((β * α * β⁻¹) h⁻¹ * β g * h) ∈ H := by
  rw [Subgroup.le_normalizer_iff]
  refine ⟨fun hyp β h hβ α g hα ↦ by
      rw [← conj_affineMap_affineMap]; exact hyp (β.affineMap h) hβ (α.affineMap g) hα,
    fun hyp k hk τ hτ ↦ ?_⟩
  rcases mem_rightHolomorph_iff.mp (hK hk) with ⟨h, β, rfl⟩
  rcases mem_rightHolomorph_iff.mp (hH hτ) with ⟨g, α, rfl⟩
  rw [← MulAut.conj_apply, conj_affineMap_affineMap]; exact hyp β h hk α g hτ

/-- Conjugating `N ≤ rightHolomorph G` by `MulAut.toPerm G β` preserves containment. -/
theorem map_conj_toPerm_le_rightHolomorph {G : Type*} [Group G] {N : Subgroup (Equiv.Perm G)}
    (hN : N ≤ rightHolomorph G) (β : MulAut G) :
    N.map (MulAut.conj (MulAut.toPerm G β)).toMonoidHom ≤ rightHolomorph G := by
  rintro _ ⟨π, hπ, rfl⟩
  exact (rightHolomorph G).mul_mem ((rightHolomorph G).mul_mem (toPerm_mem_rightHolomorph β)
    (hN hπ)) ((rightHolomorph G).inv_mem (toPerm_mem_rightHolomorph β))

end Holomorph

/-! ### General non-regularity obstructions and concrete witnesses -/

namespace Equiv.Perm

/-- For any nontrivial group `G`, `(MulAut.toPerm G).range` fixes `1` and fails
pretransitivity. -/
theorem not_isPretransitive_range_toPerm (G : Type*) [Group G] [Nontrivial G] :
    ¬ MulAction.IsPretransitive (MulAut.toPerm G).range G := by
  intro htrans; obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨⟨_, ⟨α, rfl⟩⟩, hα⟩ := htrans.exists_smul_eq (1 : G) g
  have h1 : (MulAut.toPerm G α) 1 = g := hα; exact hg (h1.symm.trans (map_one α))

/-- For any nontrivial group `G`, `(MulAut.toPerm G).range` is not a regular subgroup. -/
theorem not_isRegular_range_toPerm (G : Type*) [Group G] [Nontrivial G] :
    ¬ MulAction.IsRegular (MulAut.toPerm G).range G :=
  fun hreg ↦ not_isPretransitive_range_toPerm G hreg.isPretransitive

end Equiv.Perm

namespace Holomorph

/-- Whenever `MulAut G` is nontrivial, `rightHolomorph G` is not a regular subgroup. -/
theorem not_isRegular_rightHolomorph_of_nontrivial_mulAut (G : Type*) [Group G]
    [Nontrivial (MulAut G)] : ¬ MulAction.IsRegular (rightHolomorph G) G := by
  intro hreg; obtain ⟨α, hα⟩ := exists_ne (1 : MulAut G)
  have hfix : (⟨MulAut.toPerm G α, toPerm_mem_rightHolomorph α⟩ : rightHolomorph G) = 1 :=
    ((Equiv.Perm.isRegular_iff (rightHolomorph G)).mp hreg).2.2 _ (1 : G) (map_one α)
  exact hα (MulEquiv.ext fun x ↦ Equiv.Perm.ext_iff.mp (congrArg Subtype.val hfix) x)

/-- Positive witness on `Multiplicative (ZMod 3)`: `rightRegSubgroup` is regular of card `3`. -/
theorem rightRegSubgroup_isRegular_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      MulAction.IsRegular (rightRegSubgroup (Multiplicative (ZMod 3)))
        (Multiplicative (ZMod 3)) ∧
      Nat.card (rightRegSubgroup (Multiplicative (ZMod 3))) = 3 := by
  refine ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    rightRegSubgroup_isRegular _, ?_⟩
  rw [natCard_rightRegSubgroup, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Negative witness on `Multiplicative (ZMod 3)`: `(MulAut.toPerm _).range` fails regularity. -/
theorem not_isRegular_range_toPerm_multiplicative_zmod_three :
    Nontrivial (Multiplicative (ZMod 3)) ∧ ¬ MulAction.IsPretransitive
      (MulAut.toPerm (Multiplicative (ZMod 3))).range (Multiplicative (ZMod 3)) ∧
      ¬ MulAction.IsRegular (MulAut.toPerm (Multiplicative (ZMod 3))).range
        (Multiplicative (ZMod 3)) :=
  ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    Equiv.Perm.not_isPretransitive_range_toPerm _, Equiv.Perm.not_isRegular_range_toPerm _⟩

/-- Negative witness on `Multiplicative (ZMod 3)`: `rightHolomorph` is pretransitive yet not
regular. -/
theorem not_isRegular_rightHolomorph_multiplicative_zmod_three :
    MulAction.IsPretransitive (rightHolomorph (Multiplicative (ZMod 3)))
      (Multiplicative (ZMod 3)) ∧
      ¬ MulAction.IsRegular (rightHolomorph (Multiplicative (ZMod 3)))
        (Multiplicative (ZMod 3)) := by
  have htrans : MulAction.IsPretransitive (rightHolomorph (Multiplicative (ZMod 3)))
      (Multiplicative (ZMod 3)) := ⟨fun x y ↦ by
    obtain ⟨n, hn⟩ := (rightRegSubgroup_isRegular _).isPretransitive.exists_smul_eq x y
    exact ⟨⟨n.1, rightRegSubgroup_le_rightHolomorph _ n.2⟩, hn⟩⟩
  have hinv_ne : MulEquiv.inv (Multiplicative (ZMod 3)) ≠ 1 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1); revert h1; decide
  have hnt : Nontrivial (MulAut (Multiplicative (ZMod 3))) := ⟨⟨_, 1, hinv_ne⟩⟩
  exact ⟨htrans, not_isRegular_rightHolomorph_of_nontrivial_mulAut _⟩

/-- Permutation outside `rightHolomorph (Multiplicative (ZMod 4))`: swapping `1` and `ofAdd 1`. -/
theorem swap_not_mem_rightHolomorph_multiplicative_zmod_four :
    Equiv.swap (1 : Multiplicative (ZMod 4)) (Multiplicative.ofAdd (1 : ZMod 4)) ∉
      rightHolomorph (Multiplicative (ZMod 4)) := by
  classical
  intro hmem; rcases mem_rightHolomorph_iff.mp hmem with ⟨g, α, hσ⟩
  let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let b : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  have hb1 : b ≠ 1 := by decide
  have hba : b ≠ a := by decide
  have hg : g = a := by
    have h1 := Equiv.Perm.ext_iff.mp hσ 1; simpa [a, Equiv.swap_apply_left] using h1.symm
  have hαa : α a = a⁻¹ := by
    have ha := Equiv.Perm.ext_iff.mp hσ a
    rw [Equiv.swap_apply_right, MulAut.affineMap_apply, hg] at ha
    exact eq_inv_of_mul_eq_one_left ha.symm
  have hb_eq : b = a * a := by decide
  have h2 := Equiv.Perm.ext_iff.mp hσ b
  rw [Equiv.swap_apply_of_ne_of_ne hb1 hba, MulAut.affineMap_apply, hg, hb_eq, map_mul, hαa,
    inv_mul_cancel_right] at h2
  have hcontra : b = a⁻¹ := h2; revert hcontra; decide

/-- Strict-inclusion witness: `rightHolomorph (Multiplicative (ZMod 4)) < ⊤`. -/
theorem rightHolomorph_lt_top_multiplicative_zmod_four :
    rightHolomorph (Multiplicative (ZMod 4)) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
  swap_not_mem_rightHolomorph_multiplicative_zmod_four (htop ▸ Subgroup.mem_top _)

end Holomorph

end
