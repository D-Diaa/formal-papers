module

public import PaperLib.Algebra.NonAssociative.Gyrogroup.Coset
public import PaperLib.Topology.Algebra.Gyrogroup.Basic
public import PaperLib.Topology.TopologicalSpace.Sequences.InverseFiber

import Mathlib.NumberTheory.Real.Irrational

/-!
# Topological Quotient Spaces of $L$-Subgyrogroups and Three-Space Properties

This module develops the quotient topology on the left coset space
`PaperLib.AddSubgyrogroup.CosetQuotient H` of an $L$-subgyrogroup `H` of a topological additive
gyrogroup `G`, establishes that the canonical projection `CosetQuotient.mk H` is an open quotient
map, characterizes Hausdorff and $T_1$ separation of `CosetQuotient H` via closedness of `H`,
constructs canonical fiber and coset homeomorphisms onto `H`, formalizes three-space
(`PaperLib.IsTopologicalAddGyrogroup.IsThreeSpaceProperty`) and weakly three-space
(`PaperLib.IsTopologicalAddGyrogroup.IsWeaklyThreeSpaceProperty`) properties together with
inverse-fiber transfer, and provides concrete non-associative topological quotient witnesses on
`PaperLib.MobiusDisk × ℝ` as well as a sharpness witness on `ℝ` modulo `ℚ`.

## Main definitions

- `PaperLib.AddSubgyrogroup.leftCosetHomeomorph`, `PaperLib.AddSubgyrogroup.fiberHomeomorph`,
  `PaperLib.AddSubgyrogroup.fiberHomeomorphOfQuotient`,
  `PaperLib.AddSubgyrogroup.cosetQuotientBotHomeomorph`: fiber and coset homeomorphisms.
- `PaperLib.TopologicalSpace.IsTopologicalProperty`,
  `PaperLib.IsTopologicalAddGyrogroup.IsThreeSpaceProperty`,
  `PaperLib.IsTopologicalAddGyrogroup.IsWeaklyThreeSpaceProperty`: three-space and weakly
  three-space topological properties.
- `PaperLib.MobiusDisk.mobiusDiskProdLeftQuotientHomeomorph`,
  `PaperLib.MobiusDisk.mobiusDiskProdRightQuotientHomeomorph`: quotient homeomorphisms on
  `PaperLib.MobiusDisk × ℝ`.

## Main results

- `PaperLib.AddSubgyrogroup.CosetQuotient.isQuotientMap_mk`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.isOpenMap_mk`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.isOpenQuotientMap_mk`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.firstCountableTopology`: open quotient map and
  first-countability transfer.
- `PaperLib.AddSubgyrogroup.isClosed_leftCoset`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.t1Space_iff_isClosed`,
  `PaperLib.AddSubgyrogroup.CosetQuotient.t2Space_iff_isClosed`: separation criteria.
- `PaperLib.IsTopologicalAddGyrogroup.isThreeSpaceProperty_of_isInverseFiberProperty`,
  `PaperLib.IsTopologicalAddGyrogroup.isThreeSpaceProperty_of_isRegularInverseFiberProperty`:
  inverse-fiber transfer to three-space properties.

## References

- M. Bao and F. Lin, *Feathered gyrogroups and gyrogroups with countable pseudocharacter*,
  *Filomat* 33(16) (2019), 5113--5124, DOI: `10.2298/fil1916113b`.
- M. Bao and F. Lin, *Quotient with respect to admissible $L$-subgyrogroups*, *Topology Appl.*
  301 (2021), 107492, DOI: `10.1016/j.topol.2020.107492`.
- W. Atiponrat, *Topological gyrogroups: Generalization of topological groups*, *Topology Appl.*
  224 (2017), 73--82, DOI: `10.1016/j.topol.2017.04.004`.
-/

public section

open Filter Function Set Topology
open scoped Pointwise

namespace PaperLib

open scoped IsTopologicalAddGyrogroup

/-! ### Topological Quotient Map, Openness, and Separation -/

namespace AddSubgyrogroup

section QuotientMap

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]

namespace CosetQuotient

variable (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]

/-- The canonical projection `CosetQuotient.mk H : G → CosetQuotient H` is a topological quotient
map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk H) :=
  isQuotientMap_quotient_mk'

/-- The canonical projection `CosetQuotient.mk H : G → CosetQuotient H` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk H) :=
  continuous_quotient_mk'

variable {H}

/-- A subset `s` of `CosetQuotient H` is open iff its preimage under `mk H` is open in `G`. -/
theorem isOpen_preimage_mk_iff {s : Set (CosetQuotient H)} :
    IsOpen (mk H ⁻¹' s) ↔ IsOpen s :=
  (isQuotientMap_mk H).isOpen_preimage

/-- A subset `s` of `CosetQuotient H` is closed iff its preimage under `mk H` is closed in `G`. -/
theorem isClosed_preimage_mk_iff {s : Set (CosetQuotient H)} :
    IsClosed (mk H ⁻¹' s) ↔ IsClosed s :=
  (isQuotientMap_mk H).isClosed_preimage

end CosetQuotient

section TopologicalGyrogroupQuotient

variable [IsTopologicalAddGyrogroup G]

/-- Every left coset `leftCoset H a` of a closed additive subgyrogroup `H` is closed in `G`. -/
theorem isClosed_leftCoset {H : AddSubgyrogroup G} (hH : IsClosed (H : Set G)) (a : G) :
    IsClosed (leftCoset H a) :=
  (IsTopologicalAddGyrogroup.leftAddHomeomorph a).isClosedMap _ hH

namespace CosetQuotient

variable (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]

/-- The canonical projection `CosetQuotient.mk H : G → CosetQuotient H` is an open map. -/
theorem isOpenMap_mk : IsOpenMap (mk H) := fun U hU ↦ by
  rw [← isOpen_preimage_mk_iff, preimage_image_mk_eq_add]
  exact IsTopologicalAddGyrogroup.isOpen_add_right hU

/-- The canonical projection `CosetQuotient.mk H : G → CosetQuotient H` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk H) :=
  ⟨mk_surjective H, continuous_mk H, isOpenMap_mk H⟩

/-- Every quotient `CosetQuotient H` of a first-countable topological additive gyrogroup is
first-countable. -/
theorem firstCountableTopology [FirstCountableTopology G] :
    FirstCountableTopology (CosetQuotient H) := ⟨fun q ↦ by
  induction q using inductionOn with
  | h a =>
    rw [← (isOpenQuotientMap_mk H).map_nhds_eq a]
    infer_instance⟩

variable {H}

/-- If `H` is a closed $L$-subgyrogroup of a topological additive gyrogroup `G`, then
`CosetQuotient H` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isClosed (hH : IsClosed (H : Set G)) : T2Space (CosetQuotient H) := by
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  induction q₁ using inductionOn with | h a =>
  induction q₂ using inductionOn with | h b =>
  have hab : -a + b ∉ H := fun hmem ↦ hne (sound hmem)
  let φ : G × G → G := fun p ↦ -p.1 + p.2
  have hφ_cont : Continuous φ := continuous_fst.neg.add continuous_snd
  have hmem : (a, b) ∈ φ ⁻¹' (H : Set G)ᶜ := hab
  have hopen : IsOpen (φ ⁻¹' (H : Set G)ᶜ) := hH.isOpen_compl.preimage hφ_cont
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := isOpen_prod_iff.mp hopen a b hmem
  refine ⟨mk H '' U, mk H '' V, isOpenMap_mk H U hUo, isOpenMap_mk H V hVo,
    mem_image_of_mem _ haU, mem_image_of_mem _ hbV, disjoint_left.mpr ?_⟩
  rintro z ⟨x, hxU, hxz⟩ ⟨y, hyV, hyz⟩
  exact hUV (Set.mk_mem_prod hxU hyV) (CosetQuotient.exact (hxz.trans hyz.symm))

/-- `CosetQuotient H` is $T_1$ if and only if `H` is closed in `G`. -/
theorem t1Space_iff_isClosed : T1Space (CosetQuotient H) ↔ IsClosed (H : Set G) := by
  refine ⟨fun _ ↦ ?_, fun hH ↦ let _ := t2Space_of_isClosed hH; inferInstance⟩
  rw [← preimage_singleton_mk_zero]
  exact isClosed_singleton.preimage (continuous_mk H)

/-- `CosetQuotient H` is Hausdorff (`T2Space`) if and only if `H` is closed in `G`. -/
theorem t2Space_iff_isClosed : T2Space (CosetQuotient H) ↔ IsClosed (H : Set G) :=
  ⟨fun _ ↦ t1Space_iff_isClosed.mp inferInstance, t2Space_of_isClosed⟩

end CosetQuotient

end TopologicalGyrogroupQuotient

end QuotientMap

/-! ### Left Coset, Fiber, and Trivial Quotient Homeomorphisms -/

section FiberHomeomorph

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [IsTopologicalAddGyrogroup G]

/-- The canonical homeomorphism `leftCoset H a ≃ₜ H` sending `x` to `-a + x` and `h` to
`a + h`. -/
@[expose]
def leftCosetHomeomorph (H : AddSubgyrogroup G) (a : G) : leftCoset H a ≃ₜ H where
  toEquiv := leftCosetEquiv H a
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.add continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_const.add continuous_subtype_val)

/-- Underlying element of `G` for `leftCosetHomeomorph H a x`. -/
@[simp, norm_cast, grind =]
theorem coe_leftCosetHomeomorph (H : AddSubgyrogroup G) (a : G) (x : leftCoset H a) :
    (leftCosetHomeomorph H a x : G) = -a + x.1 :=
  rfl

/-- Underlying element of `G` for `(leftCosetHomeomorph H a).symm h`. -/
@[simp, norm_cast, grind =]
theorem coe_leftCosetHomeomorph_symm (H : AddSubgyrogroup G) (a : G) (h : H) :
    ((leftCosetHomeomorph H a).symm h : G) = a + h.1 :=
  rfl

/-- The canonical homeomorphism `{x : G // CosetQuotient.mk H x = CosetQuotient.mk H a} ≃ₜ H`
between the fiber over `CosetQuotient.mk H a` and `H`. -/
@[expose]
def fiberHomeomorph (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G) :
    {x : G // CosetQuotient.mk H x = CosetQuotient.mk H a} ≃ₜ H where
  toEquiv := fiberEquiv H a
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.add continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_const.add continuous_subtype_val)

/-- Underlying element of `G` for `fiberHomeomorph H a x`. -/
@[simp, norm_cast, grind =]
theorem coe_fiberHomeomorph (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G)
    (x : {x : G // CosetQuotient.mk H x = CosetQuotient.mk H a}) :
    (fiberHomeomorph H a x : G) = -a + x.1 :=
  rfl

/-- Underlying element of `G` for `(fiberHomeomorph H a).symm h`. -/
@[simp, norm_cast, grind =]
theorem coe_fiberHomeomorph_symm (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (a : G) (h : H) :
    ((fiberHomeomorph H a).symm h : G) = a + h.1 :=
  rfl

/-- Canonical homeomorphism `{x : G // CosetQuotient.mk H x = y} ≃ₜ H` for an arbitrary quotient
point `y : CosetQuotient H`, built via the representative `y.out`. -/
@[expose]
noncomputable def fiberHomeomorphOfQuotient (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (y : CosetQuotient H) : {x : G // CosetQuotient.mk H x = y} ≃ₜ H :=
  (Homeomorph.setCongr (show {x : G | CosetQuotient.mk H x = y} =
      {x : G | CosetQuotient.mk H x = CosetQuotient.mk H y.out} by
    ext x; rw [CosetQuotient.out_eq])).trans (fiberHomeomorph H y.out)

/-- Underlying element of `G` for `fiberHomeomorphOfQuotient H y x`. -/
@[simp, norm_cast, grind =]
theorem coe_fiberHomeomorphOfQuotient (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (y : CosetQuotient H) (x : {x : G // CosetQuotient.mk H x = y}) :
    (fiberHomeomorphOfQuotient H y x : G) = -y.out + x.1 :=
  rfl

/-- Underlying element of `G` for `(fiberHomeomorphOfQuotient H y).symm h`. -/
@[simp, norm_cast, grind =]
theorem coe_fiberHomeomorphOfQuotient_symm (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (y : CosetQuotient H) (h : H) :
    ((fiberHomeomorphOfQuotient H y).symm h : G) = y.out + h.1 :=
  rfl

end FiberHomeomorph

section BotHomeomorph

/-- The canonical homeomorphism `CosetQuotient (⊥ : AddSubgyrogroup G) ≃ₜ G`. -/
@[expose]
def cosetQuotientBotHomeomorph (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] :
    CosetQuotient (⊥ : AddSubgyrogroup G) ≃ₜ G where
  toEquiv := cosetQuotientBotEquiv G
  continuous_toFun :=
    (CosetQuotient.isQuotientMap_mk (⊥ : AddSubgyrogroup G)).continuous_iff.mpr continuous_id
  continuous_invFun := CosetQuotient.continuous_mk (⊥ : AddSubgyrogroup G)

/-- Evaluation of `cosetQuotientBotHomeomorph G` at `CosetQuotient.mk ⊥ a`. -/
@[simp]
theorem cosetQuotientBotHomeomorph_mk {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] (a : G) :
    cosetQuotientBotHomeomorph G (CosetQuotient.mk ⊥ a) = a :=
  rfl

/-- Evaluation of `(cosetQuotientBotHomeomorph G).symm` at `a`. -/
@[simp]
theorem cosetQuotientBotHomeomorph_symm_apply {G : Type*} [TopologicalSpace G] [AddZeroClass G]
    [Neg G] [AddGyrogroup G]
    (a : G) :
    (cosetQuotientBotHomeomorph G).symm a = CosetQuotient.mk ⊥ a :=
  rfl

end BotHomeomorph

end AddSubgyrogroup

/-! ### Three-Space and Weakly Three-Space Properties -/

namespace TopologicalSpace

universe u

/-- A predicate on topological spaces is a **topological property** if it is preserved by
homeomorphisms. -/
@[expose]
def IsTopologicalProperty (P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) : Prop :=
  ∀ {A B : Type u} [_root_.TopologicalSpace A] [_root_.TopologicalSpace B], (A ≃ₜ B) → P A → P B

/-- Definitional unfolding of `TopologicalSpace.IsTopologicalProperty`. -/
lemma isTopologicalProperty_def (P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) :
    IsTopologicalProperty P =
      (∀ {A B : Type u} [_root_.TopologicalSpace A] [_root_.TopologicalSpace B],
        (A ≃ₜ B) → P A → P B) :=
  rfl

/-- Characterization of `TopologicalSpace.IsTopologicalProperty`. -/
@[grind =]
lemma isTopologicalProperty_iff (P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) :
    IsTopologicalProperty P ↔
      ∀ {A B : Type u} [_root_.TopologicalSpace A] [_root_.TopologicalSpace B],
        (A ≃ₜ B) → P A → P B :=
  Iff.rfl

/-- Equivalence transfer along a homeomorphism for a topological property. -/
theorem IsTopologicalProperty.congr {P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop}
    (hP : IsTopologicalProperty P) {A B : Type u} [_root_.TopologicalSpace A]
    [_root_.TopologicalSpace B] (e : A ≃ₜ B) : P A ↔ P B :=
  ⟨hP e, hP e.symm⟩

end TopologicalSpace

namespace IsTopologicalAddGyrogroup

section ThreeSpace

open AddSubgyrogroup _root_.TopologicalSpace PaperLib.TopologicalSpace

universe u

/-- A property `P` of topological spaces is a **three-space property in topological gyrogroups**
if whenever `G` is a Hausdorff topological additive gyrogroup and `H` is a closed $L$-subgyrogroup
of `G` such that both `H` and `CosetQuotient H` satisfy `P`, then `G` also satisfies `P`. -/
@[expose]
def IsThreeSpaceProperty (P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) : Prop :=
  ∀ {G : Type u} [_root_.TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
    IsClosed (H : Set G) → P H → P (CosetQuotient H) → P G

/-- Definitional unfolding of `IsTopologicalAddGyrogroup.IsThreeSpaceProperty`. -/
lemma isThreeSpaceProperty_def (P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) :
    IsThreeSpaceProperty P =
      (∀ {G : Type u} [_root_.TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G]
      [AddGyrogroup G]
        [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
        IsClosed (H : Set G) → P H → P (CosetQuotient H) → P G) :=
  rfl

/-- Characterization of `IsTopologicalAddGyrogroup.IsThreeSpaceProperty`. -/
@[grind =]
lemma isThreeSpaceProperty_iff (P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) :
    IsThreeSpaceProperty P ↔
      ∀ {G : Type u} [_root_.TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G]
      [AddGyrogroup G]
        [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
        IsClosed (H : Set G) → P H → P (CosetQuotient H) → P G :=
  Iff.rfl

/-- A property `Q` is a **weakly three-space property in topological gyrogroups** with respect to
a stronger property `P` if `P` implies `Q` and whenever `H` is a closed $L$-subgyrogroup of a
Hausdorff topological additive gyrogroup `G` with `P H` and `Q (CosetQuotient H)`, `G` satisfies
`Q`. -/
@[expose]
def IsWeaklyThreeSpaceProperty (P Q : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) : Prop :=
  (∀ {Z : Type u} [_root_.TopologicalSpace Z], P Z → Q Z) ∧
    ∀ {G : Type u} [_root_.TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
      [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
      IsClosed (H : Set G) → P H → Q (CosetQuotient H) → Q G

/-- Definitional unfolding of `IsTopologicalAddGyrogroup.IsWeaklyThreeSpaceProperty`. -/
lemma isWeaklyThreeSpaceProperty_def (P Q : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) :
    IsWeaklyThreeSpaceProperty P Q =
      ((∀ {Z : Type u} [_root_.TopologicalSpace Z], P Z → Q Z) ∧
        ∀ {G : Type u} [_root_.TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G]
        [AddGyrogroup G]
          [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
          IsClosed (H : Set G) → P H → Q (CosetQuotient H) → Q G) :=
  rfl

/-- Characterization of `IsTopologicalAddGyrogroup.IsWeaklyThreeSpaceProperty`. -/
@[grind =]
lemma isWeaklyThreeSpaceProperty_iff (P Q : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop) :
    IsWeaklyThreeSpaceProperty P Q ↔
      (∀ {Z : Type u} [_root_.TopologicalSpace Z], P Z → Q Z) ∧
        ∀ {G : Type u} [_root_.TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G]
        [AddGyrogroup G]
          [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
          IsClosed (H : Set G) → P H → Q (CosetQuotient H) → Q G :=
  Iff.rfl

/-- Every three-space property in topological gyrogroups is a weakly three-space property with
respect to itself. -/
theorem IsThreeSpaceProperty.isWeaklyThreeSpaceProperty
    {Q : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop} (hQ : IsThreeSpaceProperty Q) :
    IsWeaklyThreeSpaceProperty Q Q :=
  ⟨fun h ↦ h, hQ⟩

/-- Any topological regular inverse fiber property is a three-space property in topological
additive gyrogroups (since every topological additive gyrogroup is regular). -/
theorem isThreeSpaceProperty_of_isRegularInverseFiberProperty
    {P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop}
    (hreg : IsRegularInverseFiberProperty.{u} P) (htop : IsTopologicalProperty.{u} P) :
    IsThreeSpaceProperty.{u} P := by
  intro G _ _ _ _ _ _ H _ hHcl hH hQ
  have : T2Space (CosetQuotient H) := CosetQuotient.t2Space_of_isClosed hHcl
  refine (isRegularInverseFiberProperty_iff P).mp hreg (CosetQuotient.continuous_mk H)
    (CosetQuotient.mk_surjective H) hQ fun y ↦ ?_
  have heq : CosetQuotient.mk H ⁻¹' {y} = {x : G | CosetQuotient.mk H x = y} := rfl
  rw [heq]
  exact htop (fiberHomeomorphOfQuotient H y).symm hH

/-- Any topological inverse fiber property is a three-space property in topological additive
gyrogroups. -/
theorem isThreeSpaceProperty_of_isInverseFiberProperty
    {P : (Z : Type u) → [_root_.TopologicalSpace Z] → Prop}
    (hinv : IsInverseFiberProperty.{u} P) (htop : IsTopologicalProperty.{u} P) :
    IsThreeSpaceProperty.{u} P :=
  isThreeSpaceProperty_of_isRegularInverseFiberProperty hinv.isRegularInverseFiberProperty htop

end ThreeSpace

end IsTopologicalAddGyrogroup

/-! ### Intended-Domain Topological Quotient and Sharpness Witnesses -/

namespace MobiusDisk

/-- `mobiusDiskProdLeft` is a closed $L$-subgyrogroup of `MobiusDisk × ℝ`. -/
theorem isClosed_mobiusDiskProdLeft : IsClosed (mobiusDiskProdLeft : Set (MobiusDisk × ℝ)) := by
  have heq : (mobiusDiskProdLeft : Set (MobiusDisk × ℝ)) = Prod.snd ⁻¹' {0} := by
    ext p
    simp [mem_mobiusDiskProdLeft]
  rw [heq]
  exact isClosed_singleton.preimage continuous_snd

/-- `mobiusDiskProdRight` is a closed $L$-subgyrogroup of `MobiusDisk × ℝ`. -/
theorem isClosed_mobiusDiskProdRight : IsClosed (mobiusDiskProdRight : Set (MobiusDisk × ℝ)) := by
  have heq : (mobiusDiskProdRight : Set (MobiusDisk × ℝ)) = Prod.fst ⁻¹' {0} := by
    ext p
    simp [mem_mobiusDiskProdRight]
  rw [heq]
  exact isClosed_singleton.preimage continuous_fst

/-- The coset quotient `AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft` is Hausdorff. -/
theorem t2Space_cosetQuotient_mobiusDiskProdLeft :
    T2Space (AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft) :=
  AddSubgyrogroup.CosetQuotient.t2Space_of_isClosed isClosed_mobiusDiskProdLeft

/-- The coset quotient `AddSubgyrogroup.CosetQuotient mobiusDiskProdRight` is Hausdorff. -/
theorem t2Space_cosetQuotient_mobiusDiskProdRight :
    T2Space (AddSubgyrogroup.CosetQuotient mobiusDiskProdRight) :=
  AddSubgyrogroup.CosetQuotient.t2Space_of_isClosed isClosed_mobiusDiskProdRight

/-- Topological identification `AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft ≃ₜ ℝ`. -/
@[expose]
noncomputable def mobiusDiskProdLeftQuotientHomeomorph :
    AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft ≃ₜ ℝ where
  toEquiv := mobiusDiskProdLeftQuotientEquiv
  continuous_toFun :=
    (AddSubgyrogroup.CosetQuotient.isQuotientMap_mk mobiusDiskProdLeft).continuous_iff.mpr
      continuous_snd
  continuous_invFun :=
    (AddSubgyrogroup.CosetQuotient.continuous_mk mobiusDiskProdLeft).comp
      (continuous_const.prodMk continuous_id)

/-- Evaluation of `mobiusDiskProdLeftQuotientHomeomorph` at a quotient class. -/
@[simp]
theorem mobiusDiskProdLeftQuotientHomeomorph_mk (p : MobiusDisk × ℝ) :
    mobiusDiskProdLeftQuotientHomeomorph
      (AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdLeft p) = p.2 :=
  rfl

/-- Evaluation of `mobiusDiskProdLeftQuotientHomeomorph.symm` at `r : ℝ`. -/
@[simp]
theorem mobiusDiskProdLeftQuotientHomeomorph_symm_apply (r : ℝ) :
    mobiusDiskProdLeftQuotientHomeomorph.symm r =
      AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdLeft (0, r) :=
  rfl

/-- Topological identification
`AddSubgyrogroup.CosetQuotient mobiusDiskProdRight ≃ₜ MobiusDisk`. -/
@[expose]
noncomputable def mobiusDiskProdRightQuotientHomeomorph :
    AddSubgyrogroup.CosetQuotient mobiusDiskProdRight ≃ₜ MobiusDisk where
  toEquiv := mobiusDiskProdRightQuotientEquiv
  continuous_toFun :=
    (AddSubgyrogroup.CosetQuotient.isQuotientMap_mk mobiusDiskProdRight).continuous_iff.mpr
      continuous_fst
  continuous_invFun :=
    (AddSubgyrogroup.CosetQuotient.continuous_mk mobiusDiskProdRight).comp
      (continuous_id.prodMk continuous_const)

/-- Evaluation of `mobiusDiskProdRightQuotientHomeomorph` at a quotient class. -/
@[simp]
theorem mobiusDiskProdRightQuotientHomeomorph_mk (p : MobiusDisk × ℝ) :
    mobiusDiskProdRightQuotientHomeomorph
      (AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdRight p) = p.1 :=
  rfl

/-- Evaluation of `mobiusDiskProdRightQuotientHomeomorph.symm` at `z : MobiusDisk`. -/
@[simp]
theorem mobiusDiskProdRightQuotientHomeomorph_symm_apply (z : MobiusDisk) :
    mobiusDiskProdRightQuotientHomeomorph.symm z =
      AddSubgyrogroup.CosetQuotient.mk mobiusDiskProdRight (z, 0) :=
  rfl

/-- Joint non-associative topological quotient witness on `MobiusDisk × ℝ` modulo
`mobiusDiskProdLeft` and `mobiusDiskProdRight`: closed infinite $L$-subgyrogroups with
first-countable Hausdorff fibers and quotients `CosetQuotient mobiusDiskProdLeft ≃ₜ ℝ` and
`CosetQuotient mobiusDiskProdRight ≃ₜ MobiusDisk`. -/
private theorem mobiusDiskProd_quotient_witness :
    IsClosed (mobiusDiskProdLeft : Set (MobiusDisk × ℝ)) ∧
      IsClosed (mobiusDiskProdRight : Set (MobiusDisk × ℝ)) ∧
      Infinite mobiusDiskProdLeft ∧
      Infinite mobiusDiskProdRight ∧
      T2Space (AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft) ∧
      T2Space (AddSubgyrogroup.CosetQuotient mobiusDiskProdRight) ∧
      FirstCountableTopology (AddSubgyrogroup.CosetQuotient mobiusDiskProdLeft) ∧
      FirstCountableTopology (AddSubgyrogroup.CosetQuotient mobiusDiskProdRight) :=
  ⟨isClosed_mobiusDiskProdLeft, isClosed_mobiusDiskProdRight, inferInstance, inferInstance,
    t2Space_cosetQuotient_mobiusDiskProdLeft, t2Space_cosetQuotient_mobiusDiskProdRight,
    AddSubgyrogroup.CosetQuotient.firstCountableTopology _,
    AddSubgyrogroup.CosetQuotient.firstCountableTopology _⟩

end MobiusDisk

namespace IsTopologicalAddGyrogroup

section QuotientWitnesses

/-- Sharpness of `IsClosed (H : Set G)` for Hausdorffness of `CosetQuotient H`: the additive
subgyrogroup of rational numbers inside `ℝ` is dense and proper, so it is not closed and its coset
quotient fails to be `T1Space` and `T2Space`. -/
theorem not_t2Space_cosetQuotient_rat_real :
    let H : AddSubgyrogroup ℝ :=
      { carrier := Set.range ((↑) : ℚ → ℝ)
        zero_mem' := ⟨0, Rat.cast_zero⟩
        add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, Rat.cast_add p q⟩
        neg_mem' := by rintro _ ⟨q, rfl⟩; exact ⟨-q, Rat.cast_neg q⟩ }
    let _ : H.IsLSubgyrogroup := H.isLSubgyrogroup_of_addGroup
    H.IsLSubgyrogroup ∧ ¬ IsClosed (H : Set ℝ) ∧
      ¬ T1Space (AddSubgyrogroup.CosetQuotient H) ∧
      ¬ T2Space (AddSubgyrogroup.CosetQuotient H) := by
  intro H
  have hL : H.IsLSubgyrogroup := H.isLSubgyrogroup_of_addGroup
  have hnot_cl : ¬ IsClosed (H : Set ℝ) := fun hcl ↦ by
    have hd : Dense (H : Set ℝ) := by
      rw [dense_iff_inter_open]
      intro U hUo ⟨x, hxU⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self x hε)
      refine ⟨(q : ℝ), hball ?_, q, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    have huniv : (H : Set ℝ) = Set.univ := hcl.closure_eq ▸ hd.closure_eq
    have hsqrt : Real.sqrt 2 ∈ (H : Set ℝ) := huniv ▸ Set.mem_univ _
    rcases hsqrt with ⟨q, hq⟩
    exact absurd hq.symm (irrational_sqrt_two.ne_rat q)
  refine ⟨hL, hnot_cl, ?_, ?_⟩
  · rwa [AddSubgyrogroup.CosetQuotient.t1Space_iff_isClosed]
  · rwa [AddSubgyrogroup.CosetQuotient.t2Space_iff_isClosed]

end QuotientWitnesses

end IsTopologicalAddGyrogroup

end PaperLib
