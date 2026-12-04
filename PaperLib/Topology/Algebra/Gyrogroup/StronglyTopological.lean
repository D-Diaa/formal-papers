module

public import PaperLib.Topology.Algebra.Gyrogroup.Metrization
public import PaperLib.Topology.Algebra.Gyrogroup.Quotient
public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Topology.Compactness.Michael
import PaperLib.Topology.Metrizable.Bing
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strongly Topological Gyrogroups and Admissible $L$-Subgyrogroups

This module develops strongly topological additive gyrogroups
(`AddGyrogroup.IsStronglyTopological`) with gyration-invariant symmetric bases at `0`
(`AddGyrogroup.IsGyrInvariantSymmBasis`), admissible additive subgyrogroups
(`AddSubgyrogroup.IsAdmissible`, `AddSubgyrogroup.IsAdmissibleFrom`), and their quotient
uniformity, paracompactness, proper-map, and compact-subspace metrizability properties under
standard Lean axioms.

## Main declarations

- `AddGyrogroup.IsGyrInvariantSymmBasis`, `AddGyrogroup.IsStronglyTopological`,
  `IsTopologicalAddGroup.toIsStronglyTopological`, `Prod.instIsStronglyTopological`.
- `AddSubgyrogroup.IsAdmissible`, `AddSubgyrogroup.IsAdmissibleFrom`,
  `AddSubgyrogroup.IsAdmissible.isClosed`, `AddSubgyrogroup.IsAdmissibleFrom.isLSubgyrogroup`.
- `AddGyrogroup.IsStronglyTopological.exists_coarser_metrizable_cosetQuotient`,
  `AddGyrogroup.IsStronglyTopological.isSubmetrizableSpace_of_isGδ_singleton`,
  `TopologicalSpace.LocallyParacompactSpace`,
  `AddGyrogroup.IsStronglyTopological.paracompactSpace_of_locallyParacompactSpace`,
  `AddGyrogroup.IsStronglyTopological.exists_isOpen_nhds_zero_isProperMap_mk_closure`.
- `IsTopologicalAddGyrogroup.metrizableSpace_of_forall_isCountablyCompact_firstCountableTopology`,
  `IsTopologicalAddGyrogroup.metrizableSpace_of_forall_isCompact_firstCountableTopology`,
  `IsTopologicalAddGyrogroup.isThreeSpaceProperty_forall_isCompact_metrizableSpace`.
- `MobiusDisk.instIsStronglyTopological`, `MobiusDisk.isAdmissibleFrom_mobiusDiskProdLeft`,
  `AddGyrogroup.exists_infinite_isLSubgyrogroup_non_addGroup`,
  `MobiusDisk.nonMetrizableStronglyTopologicalWitness`.

## References

- M. Bao and F. Lin (2019), *Filomat* 33(16), 5113--5124; M. Bao and F. Lin (2020), *Topology
  Appl.* 282, 107492; M. Bao and F. Lin (2021), *Houston J. Math.* 47(2), 427--443; F. Lin,
  C. Liu, and S. Lin (2012), *Topology Appl.* 159, 2090--2101; A. A. Ungar (2008), *Analytic
  Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*, World Scientific.
-/

public section

open Filter Function Set Topology
open scoped Pointwise

universe u

namespace PaperLib

open scoped IsTopologicalAddGyrogroup

/-! ### Algebraic Gyration-Invariance & Strongly Topological Additive Gyrogroups -/

namespace AddGyrogroup

section Algebraic

variable {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G]

private lemma neg_mem_neg_of_mem {s : Set G} {x : G} (hx : x ∈ s) : -x ∈ -s :=
  Set.mem_neg.mpr (by simpa only [neg_neg] using hx)

private lemma neg_mem_of_neg_eq {s : Set G} (hsym : -s = s) {x : G} (hx : x ∈ s) : -x ∈ s :=
  hsym ▸ neg_mem_neg_of_mem hx

/-- Right-reassociation identity `(x + y) + z = x + (y + (gyr x y).symm z)`. -/
theorem add_add_eq_add_add_gyr_symm (x y z : G) :
    (x + y) + z = x + (y + (gyr x y).symm z) := by rw [add_assoc_gyr, AddEquiv.apply_symm_apply]

/-- Right cancellation via inverse gyration: `(x + y) + gyr (x + y) y (-y) = x`. -/
theorem right_cancel_gyr_neg (x y : G) :
    (x + y) + gyr (x + y) y (-y) = x := add_right_cancel (add_gyr_neg_add_cancel_right (x + y) y)

/-- Any subset `U` invariant under forward gyrations is invariant under inverse gyrations. -/
theorem gyr_image_symm_eq {U : Set G} (hU : ∀ x y : G, gyr x y '' U = U) (x y : G) :
    (gyr x y).symm '' U = U := by
  rw [show ((gyr x y).symm : G → G) = gyr x (gyr x y (-y)) from
    congrArg DFunLike.coe (gyr_symm_eq x y)]
  exact hU x (gyr x y (-y))

/-- Left translation commutes with right addition of any gyration-invariant set `V`. -/
theorem image_add_left_add_eq_of_gyr_inv {U V : Set G}
    (hV : ∀ a b : G, gyr a b '' V = V) (x : G) : ((x + ·) '' U) + V = (x + ·) '' (U + V) := by
  ext z; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    exact ⟨u + (gyr x u).symm v, Set.add_mem_add hu
      ((gyr_image_symm_eq hV x u).subset ⟨v, hv, rfl⟩), (add_add_eq_add_add_gyr_symm x u v).symm⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    change x + (u + v) ∈ ((x + ·) '' U) + V
    rw [add_assoc_gyr]; exact Set.add_mem_add ⟨u, hu, rfl⟩ ((hV x u).subset ⟨v, hv, rfl⟩)

/-- Pointwise associativity `({x} + U) + V = {x} + (U + V)` when `V` is gyration-invariant. -/
theorem singleton_add_add_eq_of_gyr_inv {U V : Set G}
    (hV : ∀ a b : G, gyr a b '' V = V) (x : G) : ({x} + U) + V = {x} + (U + V) := by
  simp only [singleton_add, image_add_left_add_eq_of_gyr_inv hV]

/-- Pointwise inclusion `({x} + U) + V ⊆ {x} + (U + V)` when `V` is gyration-invariant. -/
theorem add_left_add_subset_of_gyr_inv {U V : Set G}
    (hV : ∀ a b : G, gyr a b '' V = V) (x : G) : ({x} + U) + V ⊆ {x} + (U + V) :=
  (singleton_add_add_eq_of_gyr_inv hV x).subset

end Algebraic

/-- A family `𝒰` of subsets of `G` is a **gyration-invariant symmetric neighborhood base at `0`**
if it forms a neighborhood base at `0` whose members satisfy `-U = U` and `gyr x y '' U = U`. -/
def IsGyrInvariantSymmBasis (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] (𝒰 : Set (Set G)) : Prop :=
  (𝓝 (0 : G)).HasBasis (· ∈ 𝒰) id ∧
    (∀ U ∈ 𝒰, -(U : Set G) = U) ∧ (∀ U ∈ 𝒰, ∀ x y : G, gyr x y '' U = U)

/-- Explicit unfolding of `AddGyrogroup.IsGyrInvariantSymmBasis`. -/
theorem isGyrInvariantSymmBasis_def (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] (𝒰 : Set (Set G)) :
    IsGyrInvariantSymmBasis G 𝒰 = ((𝓝 (0 : G)).HasBasis (· ∈ 𝒰) id ∧
      (∀ U ∈ 𝒰, -(U : Set G) = U) ∧ (∀ U ∈ 𝒰, ∀ x y : G, gyr x y '' U = U)) := by rfl

/-- Characterization of `AddGyrogroup.IsGyrInvariantSymmBasis`. -/
@[grind =]
theorem isGyrInvariantSymmBasis_iff {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] {𝒰 : Set (Set G)} :
    IsGyrInvariantSymmBasis G 𝒰 ↔ (𝓝 (0 : G)).HasBasis (· ∈ 𝒰) id ∧
      (∀ U ∈ 𝒰, -(U : Set G) = U) ∧ (∀ U ∈ 𝒰, ∀ x y : G, gyr x y '' U = U) := Iff.rfl

/-- Inverse-gyration invariance of members of a gyration-invariant symmetric basis. -/
theorem IsGyrInvariantSymmBasis.gyr_symm_image_eq {G : Type*} [TopologicalSpace G]
    [AddZeroClass G] [Neg G] [AddGyrogroup G] {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) {U : Set G} (hU : U ∈ 𝒰) (x y : G) :
    (gyr x y).symm '' U = U :=
  gyr_image_symm_eq (h𝒰.2.2 U hU) x y

/-- A topological additive gyrogroup `G` is **strongly topological** if it admits a
gyration-invariant symmetric neighborhood base `𝒰` at `0`. -/
class IsStronglyTopological (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] : Prop extends IsTopologicalAddGyrogroup G where
  /-- Existence of a gyration-invariant symmetric neighborhood base at `0`. -/
  exists_basis : ∃ 𝒰 : Set (Set G), IsGyrInvariantSymmBasis G 𝒰

/-- Characterization of `AddGyrogroup.IsStronglyTopological`. -/
@[grind =]
theorem isStronglyTopological_iff (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] :
    IsStronglyTopological G ↔
      IsTopologicalAddGyrogroup G ∧ ∃ 𝒰 : Set (Set G), IsGyrInvariantSymmBasis G 𝒰 :=
  ⟨fun h ↦ ⟨h.toIsTopologicalAddGyrogroup, h.exists_basis⟩, fun ⟨_, h⟩ ↦ ⟨h⟩⟩

/-- Propositional unfolding of `AddGyrogroup.IsStronglyTopological`. -/
theorem isStronglyTopological_def (G : Type*) [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G] :
    IsStronglyTopological G =
      (IsTopologicalAddGyrogroup G ∧ ∃ 𝒰 : Set (Set G), IsGyrInvariantSymmBasis G 𝒰) :=
  propext (isStronglyTopological_iff G)

section StronglyTopHelpers

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]

private lemma neg_eq_image_negHomeomorph [IsTopologicalAddGyrogroup G] (s : Set G) :
    -s = IsTopologicalAddGyrogroup.negHomeomorph (G := G) '' s := by
  ext x
  simp only [Set.mem_neg, mem_image, IsTopologicalAddGyrogroup.negHomeomorph_apply]
  exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [neg_neg] using hy⟩

private lemma interior_neg_eq [IsTopologicalAddGyrogroup G] {s : Set G} :
    interior (-s) = -interior s := by
  rw [neg_eq_image_negHomeomorph s, neg_eq_image_negHomeomorph (interior s),
    (IsTopologicalAddGyrogroup.negHomeomorph (G := G)).image_interior]

private lemma interior_gyr_image_eq [IsTopologicalAddGyrogroup G] {s : Set G} (x y : G) :
    interior (gyr x y '' s) = gyr x y '' interior s :=
  (({ toEquiv := gyr x y
      continuous_toFun := Continuous.gyr continuous_const continuous_const continuous_id
      continuous_invFun := Continuous.gyr_symm continuous_const continuous_const continuous_id } :
    G ≃ₜ G).image_interior s).symm

/-- Taking interiors of a gyration-invariant symmetric neighborhood base at `0` yields an open
gyration-invariant symmetric neighborhood base at `0`. -/
theorem IsGyrInvariantSymmBasis.interior [IsTopologicalAddGyrogroup G] {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) :
    IsGyrInvariantSymmBasis G (_root_.interior '' 𝒰) ∧
      ∀ V ∈ _root_.interior '' 𝒰, IsOpen V := by
  refine ⟨⟨Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨U, hU, hUs⟩ := h𝒰.1.mem_iff.mp hs
    exact ⟨_root_.interior U, mem_image_of_mem _ hU, interior_subset.trans hUs⟩
  · rintro ⟨_, ⟨U, hU, rfl⟩, hUs⟩
    exact Filter.mem_of_superset (interior_mem_nhds.mpr (h𝒰.1.mem_of_mem hU)) hUs
  · rintro _ ⟨U, hU, rfl⟩; rw [← interior_neg_eq, h𝒰.2.1 U hU]
  · rintro _ ⟨U, hU, rfl⟩ x y; rw [← interior_gyr_image_eq, h𝒰.2.2 U hU x y]
  · rintro _ ⟨_, _, rfl⟩; exact isOpen_interior

/-- Every strongly topological additive gyrogroup admits an open gyration-invariant symmetric
neighborhood base at `0`. -/
theorem IsStronglyTopological.exists_open_basis [hG : IsStronglyTopological G] :
    ∃ 𝒰 : Set (Set G), IsGyrInvariantSymmBasis G 𝒰 ∧ ∀ U ∈ 𝒰, IsOpen U :=
  let ⟨𝒰, h𝒰⟩ := hG.exists_basis
  ⟨_root_.interior '' 𝒰, h𝒰.interior⟩

/-- Given `W ∈ 𝓝 0` and an open gyration-invariant symmetric basis `𝒰`, there exists `U ∈ 𝒰`
containing `0` with `U ⊆ W`, `U + U ⊆ W`, and `U + (U + U) ⊆ W`. -/
theorem IsStronglyTopological.exists_open_mem_add_add_subset [IsStronglyTopological G]
    {𝒰 : Set (Set G)} (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) (hopen : ∀ U ∈ 𝒰, IsOpen U) {W : Set G}
    (hW : W ∈ 𝓝 (0 : G)) :
    ∃ U ∈ 𝒰, IsOpen U ∧ (0 : G) ∈ U ∧ U ⊆ W ∧ U + U ⊆ W ∧ U + (U + U) ⊆ W := by
  have hcont : Continuous (fun p : G × (G × G) ↦ p.1 + (p.2.1 + p.2.2)) :=
    continuous_fst.add ((continuous_fst.comp continuous_snd).add
      (continuous_snd.comp continuous_snd))
  have hpre : (fun p : G × (G × G) ↦ p.1 + (p.2.1 + p.2.2)) ⁻¹' W ∈
      𝓝 ((0 : G), ((0 : G), (0 : G))) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa only [add_zero] using hW)
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨A, hA, B₀, hB₀, hAB⟩ := hpre
  obtain ⟨B, hB, C, hC, hBC⟩ := Filter.mem_prod_iff.mp hB₀
  obtain ⟨U, hU, hUW⟩ := h𝒰.1.mem_iff.mp
    (Filter.inter_mem hW (Filter.inter_mem hA (Filter.inter_mem hB hC)))
  have h0U : (0 : G) ∈ U := mem_of_mem_nhds (h𝒰.1.mem_of_mem hU)
  have hU3 : U + (U + U) ⊆ W := by
    rintro _ ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact hAB (mk_mem_prod (hUW ha).2.1 (hBC (mk_mem_prod (hUW hb).2.2.1 (hUW hc).2.2.2)))
  have hU2 : U + U ⊆ W := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [← add_zero b]
    exact hU3 (Set.add_mem_add ha (Set.add_mem_add hb h0U))
  exact ⟨U, hU, hopen U hU, h0U, fun _ hx ↦ (hUW hx).1, hU2, hU3⟩

end StronglyTopHelpers

end AddGyrogroup

namespace IsTopologicalAddGroup

/-- Every topological additive group is a strongly topological additive gyrogroup. -/
instance (priority := 100) toIsStronglyTopological
    {G : Type*} [TopologicalSpace G] [AddGroup G] [_root_.IsTopologicalAddGroup G] :
    AddGyrogroup.IsStronglyTopological G where
  exists_basis := by
    refine ⟨{U : Set G | IsOpen U ∧ (0 : G) ∈ U ∧ -U = U},
      Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun ⟨U, hU, hUs⟩ ↦
        Filter.mem_of_superset (hU.1.mem_nhds hU.2.1) hUs⟩,
      fun _ hU ↦ hU.2.2, fun U _ x y ↦ ?_⟩
    · obtain ⟨V, hVs, hVo, h0V⟩ := mem_nhds_iff.mp hs
      refine ⟨V ∩ -V, ⟨hVo.inter hVo.neg, ⟨h0V, by simpa using h0V⟩, ?_⟩,
        inter_subset_left.trans hVs⟩
      ext z
      rw [Set.mem_neg, mem_inter_iff, mem_inter_iff, Set.mem_neg, Set.mem_neg, neg_neg, and_comm]
    · rw [show (AddGyrogroup.gyr x y : G → G) = id by ext z; simp [AddGroup.gyr_eq_refl],
        image_id]

end IsTopologicalAddGroup

namespace Prod

/-- Direct product of two strongly topological additive gyrogroups. -/
instance instIsStronglyTopological
    {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [AddZeroClass G] [Neg G] [AddGyrogroup G] [AddZeroClass H] [Neg H] [AddGyrogroup H]
    [hG : AddGyrogroup.IsStronglyTopological G] [hH : AddGyrogroup.IsStronglyTopological H] :
    AddGyrogroup.IsStronglyTopological (G × H) where
  exists_basis := by
    obtain ⟨𝒰, h𝒰⟩ := hG.exists_basis
    obtain ⟨𝒱, h𝒱⟩ := hH.exists_basis
    refine ⟨image2 (· ×ˢ ·) 𝒰 𝒱, Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, ?_⟩, ?_, ?_⟩
    · rw [show (0 : G × H) = ((0 : G), (0 : H)) from rfl, nhds_prod_eq, Filter.mem_prod_iff] at hs
      obtain ⟨A, hA, B, hB, hAB⟩ := hs
      obtain ⟨U, hU, hUA⟩ := h𝒰.1.mem_iff.mp hA
      obtain ⟨V, hV, hVB⟩ := h𝒱.1.mem_iff.mp hB
      exact ⟨U ×ˢ V, mem_image2_of_mem hU hV, (prod_mono hUA hVB).trans hAB⟩
    · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, hUVs⟩
      rw [show (0 : G × H) = ((0 : G), (0 : H)) from rfl, nhds_prod_eq]
      exact Filter.mem_of_superset (prod_mem_prod (h𝒰.1.mem_of_mem hU) (h𝒱.1.mem_of_mem hV)) hUVs
    · rintro _ ⟨U, hU, V, hV, rfl⟩
      ext ⟨a, b⟩
      rw [Set.mem_neg, Prod.neg_mk, mem_prod, mem_prod, ← Set.mem_neg, ← Set.mem_neg,
        h𝒰.2.1 U hU, h𝒱.2.1 V hV]
    · rintro _ ⟨U, hU, V, hV, rfl⟩ ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      ext ⟨a, b⟩
      simp only [mem_image, Prod.exists, Prod.ext_iff, Prod.fst_gyr, Prod.snd_gyr, mem_prod]
      refine ⟨fun ⟨u, v, ⟨hu, hv⟩, ha, hb⟩ ↦ ⟨ha ▸ (h𝒰.2.2 U hU x₁ y₁).subset ⟨u, hu, rfl⟩,
        hb ▸ (h𝒱.2.2 V hV x₂ y₂).subset ⟨v, hv, rfl⟩⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
      obtain ⟨u, hu, hua⟩ := (h𝒰.2.2 U hU x₁ y₁).symm.subset ha
      obtain ⟨v, hv, hvb⟩ := (h𝒱.2.2 V hV x₂ y₂).symm.subset hb
      exact ⟨u, v, ⟨hu, hv⟩, hua, hvb⟩

end Prod

/-! ### Admissible Additive Subgyrogroups -/

namespace AddSubgyrogroup

variable {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]

/-- An additive subgyrogroup `H` of `G` is **admissible** if `(H : Set G) = ⋂ n, U n` for open
symmetric neighborhoods `U n` of `0` satisfying `U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n`. -/
def IsAdmissible (H : AddSubgyrogroup G) : Prop :=
  ∃ U : ℕ → Set G,
    (∀ n : ℕ, IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
      U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧ (H : Set G) = ⋂ n : ℕ, U n

/-- Explicit unfolding of `AddSubgyrogroup.IsAdmissible`. -/
theorem isAdmissible_def (H : AddSubgyrogroup G) :
    IsAdmissible H = (∃ U : ℕ → Set G,
      (∀ n : ℕ, IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
        U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧ (H : Set G) = ⋂ n : ℕ, U n) := by rfl

/-- Characterization of `AddSubgyrogroup.IsAdmissible`. -/
@[grind =]
theorem isAdmissible_iff {H : AddSubgyrogroup G} :
    IsAdmissible H ↔ ∃ U : ℕ → Set G,
      (∀ n : ℕ, IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
        U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧ (H : Set G) = ⋂ n : ℕ, U n := Iff.rfl

/-- `H` is **admissible generated from `𝒰`** if its witnessing sequence `(U n)` lies in `𝒰`. -/
def IsAdmissibleFrom (𝒰 : Set (Set G)) (H : AddSubgyrogroup G) : Prop :=
  ∃ U : ℕ → Set G,
    (∀ n : ℕ, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
      U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧ (H : Set G) = ⋂ n : ℕ, U n

/-- Explicit unfolding of `AddSubgyrogroup.IsAdmissibleFrom`. -/
theorem isAdmissibleFrom_def (𝒰 : Set (Set G)) (H : AddSubgyrogroup G) :
    IsAdmissibleFrom 𝒰 H = (∃ U : ℕ → Set G,
      (∀ n : ℕ, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
        U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧ (H : Set G) = ⋂ n : ℕ, U n) := by rfl

/-- Characterization of `AddSubgyrogroup.IsAdmissibleFrom`. -/
@[grind =]
theorem isAdmissibleFrom_iff {𝒰 : Set (Set G)} {H : AddSubgyrogroup G} :
    IsAdmissibleFrom 𝒰 H ↔ ∃ U : ℕ → Set G,
      (∀ n : ℕ, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
        U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧ (H : Set G) = ⋂ n : ℕ, U n := Iff.rfl

/-- Every admissible subgyrogroup generated from `𝒰` is admissible. -/
theorem IsAdmissibleFrom.isAdmissible {𝒰 : Set (Set G)} {H : AddSubgyrogroup G}
    (h : IsAdmissibleFrom 𝒰 H) : IsAdmissible H :=
  let ⟨U, hU, hH⟩ := h; ⟨U, fun n ↦ (hU n).2, hH⟩

/-- Any admissible subgyrogroup `H` generated from a gyration-invariant symmetric basis `𝒰` is
invariant under `gyr a b` for all `a, b : G`. -/
theorem IsAdmissibleFrom.gyr_image_eq_all {𝒰 : Set (Set G)}
    (h𝒰 : AddGyrogroup.IsGyrInvariantSymmBasis G 𝒰) {H : AddSubgyrogroup G}
    (hH : IsAdmissibleFrom 𝒰 H) (a b : G) : AddGyrogroup.gyr a b '' (H : Set G) = H := by
  rcases hH with ⟨U, hU, hEq⟩
  ext y
  refine ⟨fun ⟨z, hz, hyz⟩ ↦ hyz ▸ ?_,
    fun hy ↦ ⟨(AddGyrogroup.gyr a b).symm y, ?_, AddEquiv.apply_symm_apply _ _⟩⟩
  · change z ∈ (H : Set G) at hz
    rw [hEq, mem_iInter] at hz ⊢
    exact fun n ↦ (h𝒰.2.2 (U n) (hU n).1 a b).subset ⟨z, hz n, rfl⟩
  · change y ∈ (H : Set G) at hy
    rw [hEq, mem_iInter] at hy ⊢
    exact fun n ↦ (h𝒰.gyr_symm_image_eq (hU n).1 a b).subset ⟨y, hy n, rfl⟩

/-- Elementwise gyration invariance of an admissible subgyrogroup generated from `𝒰`. -/
theorem IsAdmissibleFrom.gyr_mem_all {𝒰 : Set (Set G)}
    (h𝒰 : AddGyrogroup.IsGyrInvariantSymmBasis G 𝒰) {H : AddSubgyrogroup G}
    (hH : IsAdmissibleFrom 𝒰 H) (a b : G) {h : G} (hh : h ∈ H) : AddGyrogroup.gyr a b h ∈ H :=
  (hH.gyr_image_eq_all h𝒰 a b).subset ⟨h, hh, rfl⟩

/-- Elementwise inverse-gyration invariance of an admissible subgyrogroup generated from `𝒰`. -/
theorem IsAdmissibleFrom.gyr_symm_mem_all {𝒰 : Set (Set G)}
    (h𝒰 : AddGyrogroup.IsGyrInvariantSymmBasis G 𝒰) {H : AddSubgyrogroup G}
    (hH : IsAdmissibleFrom 𝒰 H) (a b : G) {h : G} (hh : h ∈ H) :
    (AddGyrogroup.gyr a b).symm h ∈ H :=
  (AddGyrogroup.gyr_image_symm_eq (hH.gyr_image_eq_all h𝒰) a b).subset ⟨h, hh, rfl⟩

/-- Any admissible subgyrogroup generated from a gyration-invariant symmetric basis `𝒰` is an
$L$-subgyrogroup of `G`. -/
theorem IsAdmissibleFrom.isLSubgyrogroup {𝒰 : Set (Set G)}
    (h𝒰 : AddGyrogroup.IsGyrInvariantSymmBasis G 𝒰) {H : AddSubgyrogroup G}
    (hH : IsAdmissibleFrom 𝒰 H) : H.IsLSubgyrogroup :=
  ⟨fun a h _ ↦ hH.gyr_image_eq_all h𝒰 a h⟩

/-- Every admissible additive subgyrogroup of a topological additive gyrogroup is closed. -/
theorem IsAdmissible.isClosed [IsTopologicalAddGyrogroup G] {H : AddSubgyrogroup G}
    (hH : IsAdmissible H) : IsClosed (H : Set G) := by
  rcases hH with ⟨U, hU, hEq⟩
  have hcl : ∀ n : ℕ, _root_.closure (U (n + 1)) ⊆ U n := fun n x hx ↦ by
    obtain ⟨w, ⟨u, hu, z', hz', hw_eq⟩, hwU⟩ := mem_closure_iff.mp hx (U (n + 1) + {x})
      (IsTopologicalAddGyrogroup.isOpen_add_right (hU (n + 1)).1)
      ⟨0, (hU (n + 1)).2.1, x, rfl, zero_add x⟩
    rw [mem_singleton_iff.mp hz'] at hw_eq
    rw [show x = -u + (0 + w) by rw [← hw_eq, zero_add, AddGyrogroup.neg_add_cancel_left]]
    exact (hU n).2.2.2 (Set.add_mem_add (AddGyrogroup.neg_mem_of_neg_eq (hU (n + 1)).2.2.1 hu)
      (Set.add_mem_add (hU (n + 1)).2.1 hwU))
  have hH_cl : (H : Set G) = ⋂ n : ℕ, _root_.closure (U (n + 1)) :=
    Subset.antisymm (fun x hx ↦ mem_iInter.mpr fun n ↦
      _root_.subset_closure (mem_iInter.mp (hEq ▸ hx) (n + 1))) fun x hx ↦
      hEq ▸ mem_iInter.mpr fun n ↦ hcl n (mem_iInter.mp hx n)
  exact hH_cl ▸ isClosed_iInter fun _ ↦ isClosed_closure

end AddSubgyrogroup

/-! ### Existence of Admissible Subgyrogroups & Bao--Lin Quotient Uniformity -/

namespace TopologicalSpace

/-- A topological space `X` is **locally paracompact** if every point `x : X` possesses a
neighborhood `W ∈ 𝓝 x` that is paracompact in the subspace topology. -/
class LocallyParacompactSpace (X : Type*) [_root_.TopologicalSpace X] : Prop where
  /-- Existence of a paracompact neighborhood at every point. -/
  exists_nhds_paracompact : ∀ x : X, ∃ W ∈ 𝓝 x, ParacompactSpace W

/-- Characterization of `TopologicalSpace.LocallyParacompactSpace`. -/
@[grind =]
theorem locallyParacompactSpace_iff {X : Type*} [_root_.TopologicalSpace X] :
    LocallyParacompactSpace X ↔ ∀ x : X, ∃ W ∈ 𝓝 x, ParacompactSpace W :=
  ⟨fun h ↦ h.exists_nhds_paracompact, fun h ↦ ⟨h⟩⟩

/-- Propositional unfolding of `TopologicalSpace.LocallyParacompactSpace`. -/
theorem locallyParacompactSpace_def (X : Type*) [_root_.TopologicalSpace X] :
    LocallyParacompactSpace X = (∀ x : X, ∃ W ∈ 𝓝 x, ParacompactSpace W) :=
  propext locallyParacompactSpace_iff

/-- Every paracompact space is locally paracompact. -/
instance (priority := 100) LocallyParacompactSpace.of_paracompactSpace
    {X : Type*} [_root_.TopologicalSpace X] [ParacompactSpace X] : LocallyParacompactSpace X where
  exists_nhds_paracompact _ :=
    ⟨univ, univ_mem, (Homeomorph.Set.univ X).paracompactSpace_iff.mpr inferInstance⟩

end TopologicalSpace

namespace AddGyrogroup.IsStronglyTopological

private structure CoarserQuot (Q : Type u) : Type u where
  mk ::
  val : Q

private lemma paracompactSpace_of_isClosed_subset {X : Type*} [TopologicalSpace X] {W F : Set X}
    [ParacompactSpace W] (hF : IsClosed F) (hFW : F ⊆ W) : ParacompactSpace F := by
  let inc : F → W := fun x ↦ ⟨x.1, hFW x.2⟩
  have hEmb : IsEmbedding inc :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  have hRange : range inc = (Subtype.val : W → X) ⁻¹' F := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hy ↦ ⟨⟨y.1, hy⟩, Subtype.ext rfl⟩⟩
  exact (⟨hEmb, hRange ▸ hF.preimage continuous_subtype_val⟩ :
    IsClosedEmbedding inc).paracompactSpace

private def cosetEntourage {G : Type u} [AddZeroClass G] [Neg G] [AddGyrogroup G]
    (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (V : Set G) :
    Set (CoarserQuot (AddSubgyrogroup.CosetQuotient H) ×
      CoarserQuot (AddSubgyrogroup.CosetQuotient H)) :=
  {pq | ∃ x y : G, AddSubgyrogroup.CosetQuotient.mk H x = pq.1.val ∧
    AddSubgyrogroup.CosetQuotient.mk H y = pq.2.val ∧ -x + y ∈ V}

private lemma neg_add_mem_of_cosetEntourage {G : Type u} [TopologicalSpace G] [AddZeroClass G]
    [Neg G] [AddGyrogroup G]
    {𝒰 : Set (Set G)} (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) {H : AddSubgyrogroup G}
    [H.IsLSubgyrogroup] (hH : H.IsAdmissibleFrom 𝒰) {U : ℕ → Set G}
    (hU : ∀ n : ℕ, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
      U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n)
    (hEq : (H : Set G) = ⋂ n : ℕ, U n) {x z : G} {n : ℕ}
    (hmem : (CoarserQuot.mk (AddSubgyrogroup.CosetQuotient.mk H x),
      CoarserQuot.mk (AddSubgyrogroup.CosetQuotient.mk H z)) ∈ cosetEntourage H (U (n + 1))) :
    -x + z ∈ U n := by
  rcases hmem with ⟨x', z', hx', hz', hu⟩
  set u := -x' + z'
  have hz'_eq : z' = x' + u := (AddGyrogroup.add_neg_cancel_left x' z').symm
  set h₁ := -x + x'
  have hx'_eq : x' = x + h₁ := (AddGyrogroup.add_neg_cancel_left x x').symm
  set h₂ := -z' + z
  have hz_eq : z = z' + h₂ := (AddGyrogroup.add_neg_cancel_left z' z).symm
  have hh₁ : h₁ ∈ H := AddSubgyrogroup.CosetQuotient.exact hx'.symm
  have hh₂ : h₂ ∈ H := AddSubgyrogroup.CosetQuotient.exact hz'
  have hsub : (H : Set G) ⊆ U (n + 1) := hEq ▸ iInter_subset U (n + 1)
  let u' : G := (AddGyrogroup.gyr x h₁).symm u
  have hu' : u' ∈ U (n + 1) := (h𝒰.gyr_symm_image_eq (hU (n + 1)).1 x h₁).subset ⟨u, hu, rfl⟩
  let h₂' : G := (AddGyrogroup.gyr x (h₁ + u')).symm h₂
  let h₂'' : G := (AddGyrogroup.gyr h₁ u').symm h₂'
  have hh₂'' : h₂'' ∈ H :=
    hH.gyr_symm_mem_all h𝒰 h₁ u' (hH.gyr_symm_mem_all h𝒰 x (h₁ + u') hh₂)
  have hcalc : z = x + (h₁ + (u' + h₂'')) := by
    calc z = ((x + h₁) + u) + h₂ := by rw [hz_eq, hz'_eq, hx'_eq]
      _ = (x + (h₁ + u')) + h₂ := by rw [AddGyrogroup.add_add_eq_add_add_gyr_symm x h₁ u]
      _ = x + ((h₁ + u') + h₂') := by rw [AddGyrogroup.add_add_eq_add_add_gyr_symm x (h₁ + u') h₂]
      _ = x + (h₁ + (u' + h₂'')) := by rw [AddGyrogroup.add_add_eq_add_add_gyr_symm h₁ u' h₂']
  rw [hcalc, AddGyrogroup.neg_add_cancel_left]
  exact (hU n).2.2.2.2 (Set.add_mem_add (hsub hh₁) (Set.add_mem_add hu' (hsub hh₂'')))

section CoarserMetrizableAndParacompact

variable {G : Type u} [TopologicalSpace G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [IsStronglyTopological G]

/-- Given an open gyration-invariant symmetric basis `𝒰` at `0` in `G` and a sequence
`W : ℕ → Set G` in `𝓝 0`, there exists an admissible subgyrogroup `H` generated from `𝒰` with
witnessing sequence `U` satisfying `U n ⊆ W n` and `(H : Set G) ⊆ ⋂ n, W n`. -/
theorem exists_isAdmissibleFrom_subset_iInter {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) (hopen : ∀ U ∈ 𝒰, IsOpen U)
    {W : ℕ → Set G} (hW : ∀ n : ℕ, W n ∈ 𝓝 (0 : G)) :
    ∃ (H : AddSubgyrogroup G) (U : ℕ → Set G),
      (∀ n : ℕ, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
        U n ⊆ W n ∧ U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n) ∧
      (H : Set G) = (⋂ n : ℕ, U n) ∧
      H.IsAdmissibleFrom 𝒰 ∧ (H : Set G) ⊆ ⋂ n : ℕ, W n := by
  classical
  have hstep : ∀ S : Set G, S ∈ 𝓝 (0 : G) →
      ∃ V ∈ 𝒰, (0 : G) ∈ V ∧ V ⊆ S ∧ V + (V + V) ⊆ S := fun S hS ↦
    let ⟨V, hV, _, h0, hVS, _, hV3⟩ := exists_open_mem_add_add_subset h𝒰 hopen hS
    ⟨V, hV, h0, hVS, hV3⟩
  let stepSet : {S : Set G // S ∈ 𝓝 (0 : G)} → {V : Set G // V ∈ 𝒰} := fun S ↦
    ⟨(hstep S.1 S.2).choose, (hstep S.1 S.2).choose_spec.1⟩
  have hspec (S : {S : Set G // S ∈ 𝓝 (0 : G)}) := (hstep S.1 S.2).choose_spec.2
  let seq : ℕ → {V : Set G // V ∈ 𝒰} :=
    Nat.rec (stepSet ⟨W 0, hW 0⟩) fun n prev ↦
      stepSet ⟨W (n + 1) ∩ prev.1, Filter.inter_mem (hW (n + 1)) (h𝒰.1.mem_of_mem prev.2)⟩
  let U : ℕ → Set G := fun n ↦ (seq n).1
  have hU_zero : ∀ n, (0 : G) ∈ U n
    | 0 => (hspec _).1
    | m + 1 => (hspec _).1
  have hU_subW : ∀ n, U n ⊆ W n
    | 0 => (hspec _).2.1
    | m + 1 => (hspec _).2.1.trans inter_subset_left
  have hU_add3 (n : ℕ) : U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n :=
    (hspec _).2.2.trans inter_subset_right
  let H : AddSubgyrogroup G :=
    { carrier := ⋂ n : ℕ, U n
      zero_mem' := mem_iInter.mpr hU_zero
      add_mem' := fun {a b} ha hb ↦ mem_iInter.mpr fun n ↦ by
        rw [← add_zero b]
        exact hU_add3 n (Set.add_mem_add (mem_iInter.mp ha (n + 1))
          (Set.add_mem_add (mem_iInter.mp hb (n + 1)) (hU_zero (n + 1))))
      neg_mem' := fun ha ↦ mem_iInter.mpr fun n ↦
        AddGyrogroup.neg_mem_of_neg_eq (h𝒰.2.1 (U n) (seq n).2) (mem_iInter.mp ha n) }
  exact ⟨H, U, fun n ↦ ⟨(seq n).2, hopen (U n) (seq n).2, hU_zero n, h𝒰.2.1 (U n) (seq n).2,
    hU_subW n, hU_add3 n⟩, rfl, ⟨U, fun n ↦ ⟨(seq n).2, hopen (U n) (seq n).2, hU_zero n,
    h𝒰.2.1 (U n) (seq n).2, hU_add3 n⟩, rfl⟩, iInter_mono hU_subW⟩

private lemma exists_metrizable_quotient_injection {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    {U : ℕ → Set G}
    (hU : ∀ n : ℕ, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
      U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n)
    (hEq : (H : Set G) = ⋂ n : ℕ, U n) :
    ∃ (Y : Type u) (tY : TopologicalSpace Y) (j : AddSubgyrogroup.CosetQuotient H → Y),
      @TopologicalSpace.MetrizableSpace Y tY ∧ Continuous j ∧ Bijective j ∧
      ∀ y : Y, ∃ B : Set Y, IsOpen B ∧ y ∈ B ∧
        ∀ ⦃x z : G⦄, j (AddSubgyrogroup.CosetQuotient.mk H x) = y →
          j (AddSubgyrogroup.CosetQuotient.mk H z) ∈ B → -x + z ∈ U 0 := by
  have hH : H.IsAdmissibleFrom 𝒰 := ⟨U, hU, hEq⟩
  let Q := AddSubgyrogroup.CosetQuotient H
  let Y := CoarserQuot Q
  let E : ℕ → Set (Y × Y) := fun n ↦ cosetEntourage H (U n)
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun n _ ⟨x, y, hx, hy, hxy⟩ ↦ by
    have h0 : (0 : G) ∈ U (n + 1) := (hU (n + 1)).2.2.1
    refine ⟨x, y, hx, hy, ?_⟩
    rw [show -x + y = (-x + y) + (0 + 0) by simp only [add_zero]]
    exact (hU n).2.2.2.2 (Set.add_mem_add hxy (Set.add_mem_add h0 h0))
  have hE_refl : ∀ n : ℕ, ∀ y : Y, (y, y) ∈ E n := fun n y ↦ by
    obtain ⟨x, hx⟩ := AddSubgyrogroup.CosetQuotient.mk_surjective H y.val
    exact ⟨x, x, hx, hx, by simpa only [AddGyrogroup.neg_add_cancel] using (hU n).2.2.1⟩
  have hE_symm : ∀ n : ℕ, E n ⊆ Prod.swap ⁻¹' E n := fun n ⟨_, _⟩ ⟨x, y, hx, hy, hxy⟩ ↦ by
    set u := -x + y
    have hy_eq : y = x + u := (AddGyrogroup.add_neg_cancel_left x y).symm
    refine ⟨y, x, hy, hx, ?_⟩
    rw [show x = y + AddGyrogroup.gyr y u (-u) by
      rw [hy_eq]; exact (AddGyrogroup.right_cancel_gyr_neg x u).symm,
      AddGyrogroup.neg_add_cancel_left]
    exact (h𝒰.2.2 (U n) (hU n).1 y u).subset
      ⟨-u, AddGyrogroup.neg_mem_of_neg_eq (hU n).2.2.2.1 hxy, rfl⟩
  have hE_comp : ∀ n : ℕ, SetRel.comp (E (n + 1)) (E (n + 1)) ⊆ E n := fun n ⟨_, _⟩ hpr ↦ by
    obtain ⟨q, ⟨x₁, y₁, hx₁, hy₁, hu₁⟩, ⟨y₂, z₂, hy₂, hz₂, hu₂⟩⟩ := SetRel.mem_comp.mp hpr
    set u₁ := -x₁ + y₁; set u₂ := -y₂ + z₂; set h := -y₁ + y₂
    have hy₁_eq : y₁ = x₁ + u₁ := (AddGyrogroup.add_neg_cancel_left x₁ y₁).symm
    have hz₂_eq : z₂ = y₂ + u₂ := (AddGyrogroup.add_neg_cancel_left y₂ z₂).symm
    have hy₂_eq : y₂ = y₁ + h := (AddGyrogroup.add_neg_cancel_left y₁ y₂).symm
    have hh : h ∈ H := AddSubgyrogroup.CosetQuotient.exact (hy₁.trans hy₂.symm)
    have hsub : (H : Set G) ⊆ U (n + 1) := hEq ▸ iInter_subset U (n + 1)
    let u₂' : G := (AddGyrogroup.gyr y₁ h).symm u₂
    have hu₂' : u₂' ∈ U (n + 1) :=
      (h𝒰.gyr_symm_image_eq (hU (n + 1)).1 y₁ h).subset ⟨u₂, hu₂, rfl⟩
    let w : G := (AddGyrogroup.gyr x₁ u₁).symm (h + u₂')
    have hw_mem : w ∈ U (n + 1) + U (n + 1) := by
      rw [show w = (AddGyrogroup.gyr x₁ u₁).symm h + (AddGyrogroup.gyr x₁ u₁).symm u₂' from
        map_add (AddGyrogroup.gyr x₁ u₁).symm h u₂']
      exact Set.add_mem_add (hsub (hH.gyr_symm_mem_all h𝒰 x₁ u₁ hh))
        ((h𝒰.gyr_symm_image_eq (hU (n + 1)).1 x₁ u₁).subset ⟨u₂', hu₂', rfl⟩)
    have hz₂_calc : z₂ = x₁ + (u₁ + w) := by
      calc z₂ = (y₁ + h) + u₂ := by rw [hz₂_eq, hy₂_eq]
        _ = y₁ + (h + u₂') := AddGyrogroup.add_add_eq_add_add_gyr_symm y₁ h u₂
        _ = (x₁ + u₁) + (h + u₂') := by rw [hy₁_eq]
        _ = x₁ + (u₁ + w) := AddGyrogroup.add_add_eq_add_add_gyr_symm x₁ u₁ (h + u₂')
    refine ⟨x₁, z₂, hx₁, hz₂, ?_⟩
    rw [hz₂_calc, AddGyrogroup.neg_add_cancel_left]
    exact (hU n).2.2.2.2 (Set.add_mem_add hu₁ hw_mem)
  let _ : UniformSpace Y := UniformSpace.ofCore
    { uniformity := ⨅ n : ℕ, 𝓟 (E n)
      refl := le_iInf fun n ↦ principal_mono.mpr fun ⟨a, b⟩ hab ↦
        (SetRel.mem_id.mp hab) ▸ hE_refl n a
      symm := tendsto_iInf.mpr fun n ↦ tendsto_principal.mpr (mem_iInf_of_mem n (hE_symm n))
      comp := le_iInf fun n ↦ le_principal_iff.mpr
        (Filter.mem_of_superset (mem_lift' (mem_iInf_of_mem (n + 1) (mem_principal_self _)))
          (hE_comp n)) }
  have hBasis : (uniformity Y).HasBasis (fun _ : ℕ ↦ True) E :=
    hasBasis_iInf_principal hE_anti.directed_ge
  have _ : Filter.IsCountablyGenerated (uniformity Y) := hBasis.isCountablyGenerated
  have _ : T0Space Y := t0Space_iff_uniformity.mpr fun ⟨p₀⟩ ⟨q₀⟩ hpq ↦ by
    obtain ⟨x, rfl⟩ := AddSubgyrogroup.CosetQuotient.mk_surjective H p₀
    obtain ⟨z, rfl⟩ := AddSubgyrogroup.CosetQuotient.mk_surjective H q₀
    refine congrArg CoarserQuot.mk (AddSubgyrogroup.CosetQuotient.sound ?_)
    change -x + z ∈ (H : Set G)
    rw [hEq, mem_iInter]
    exact fun n ↦ neg_add_mem_of_cosetEntourage h𝒰 hH hU hEq
      (hpq (E (n + 1)) (hBasis.mem_of_mem trivial))
  have _ : TopologicalSpace.MetrizableSpace Y := UniformSpace.metrizableSpace
  let j : Q → Y := CoarserQuot.mk
  have hj_bij : Bijective j := ⟨fun _ _ h ↦ congrArg CoarserQuot.val h, fun ⟨q⟩ ↦ ⟨q, rfl⟩⟩
  have hπ_cont : Continuous (j ∘ AddSubgyrogroup.CosetQuotient.mk H) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rw [ContinuousAt, nhds_eq_comap_uniformity, tendsto_comap_iff]
    refine hBasis.tendsto_right_iff.mpr fun n _ ↦ ?_
    have hOpen : IsOpen ({x} + U n) := IsTopologicalAddGyrogroup.isOpen_add_left (hU n).2.1
    refine Filter.mem_of_superset (hOpen.mem_nhds ⟨x, rfl, 0, (hU n).2.2.1, add_zero x⟩) ?_
    rintro w ⟨x', hx', u, hu, hw_eq⟩
    rw [mem_singleton_iff.mp hx'] at hw_eq
    exact hw_eq ▸ ⟨x, x + u, rfl, rfl, by simpa only [AddGyrogroup.neg_add_cancel_left] using hu⟩
  have hj_cont : Continuous j :=
    (AddSubgyrogroup.CosetQuotient.isQuotientMap_mk H).continuous_iff.mpr hπ_cont
  refine ⟨Y, inferInstance, j, inferInstance, hj_cont, hj_bij, fun y ↦ ?_⟩
  let S : Set Y := {p : Y | (y, p) ∈ E 1}
  have hS_nhds : S ∈ 𝓝 y := by
    rw [nhds_eq_comap_uniformity]
    exact mem_comap.mpr ⟨E 1, hBasis.mem_of_mem trivial, Subset.rfl⟩
  refine ⟨_root_.interior S, isOpen_interior, mem_interior_iff_mem_nhds.mpr hS_nhds,
    fun x z hx hz ↦ neg_add_mem_of_cosetEntourage h𝒰 hH hU hEq ?_⟩
  simpa only [S, j, Set.mem_ofPred_eq, ← hx] using interior_subset hz

/-- **Bao--Lin quotient submetrizability**: `CosetQuotient H` is submetrizable for any admissible
subgyrogroup `H` generated from a gyration-invariant symmetric basis `𝒰`. -/
theorem isSubmetrizableSpace_cosetQuotient {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (hH : H.IsAdmissibleFrom 𝒰) :
    TopologicalSpace.IsSubmetrizableSpace (AddSubgyrogroup.CosetQuotient H) := by
  rcases hH with ⟨U, hU, hEq⟩
  obtain ⟨Y, _, j, _, hj_cont, hj_bij, _⟩ := exists_metrizable_quotient_injection h𝒰 H hU hEq
  exact TopologicalSpace.isSubmetrizableSpace_of_continuous_injective hj_cont hj_bij.1

/-- Every coset quotient `CosetQuotient H` by an admissible subgyrogroup `H` generated from a
gyration-invariant symmetric basis `𝒰` admits a coarser metrizable topology. -/
theorem exists_coarser_metrizable_cosetQuotient {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (hH : H.IsAdmissibleFrom 𝒰) :
    ∃ tQ : TopologicalSpace (AddSubgyrogroup.CosetQuotient H),
      (instTopologicalSpaceQuotient : TopologicalSpace (AddSubgyrogroup.CosetQuotient H)) ≤ tQ ∧
      @TopologicalSpace.MetrizableSpace (AddSubgyrogroup.CosetQuotient H) tQ :=
  (TopologicalSpace.isSubmetrizableSpace_iff_exists_coarser_metrizable _).mp
    (isSubmetrizableSpace_cosetQuotient h𝒰 H hH)

/-- **Bao--Lin submetrizability theorem**: if `{0}` is a $G_\delta$-set in a strongly topological
additive gyrogroup `G`, then `G` is submetrizable. -/
theorem isSubmetrizableSpace_of_isGδ_singleton (h0 : IsGδ ({(0 : G)} : Set G)) :
    TopologicalSpace.IsSubmetrizableSpace G := by
  obtain ⟨W, hWo, hW_cnt, hW_eq⟩ := h0
  have hWn : ∃ V : ℕ → Set G, (∀ n : ℕ, V n ∈ 𝓝 (0 : G)) ∧ (⋂ n : ℕ, V n) = {(0 : G)} := by
    rcases W.eq_empty_or_nonempty with rfl | hne
    · rw [sInter_empty] at hW_eq
      exact ⟨fun _ ↦ univ, fun _ ↦ univ_mem, by rw [iInter_const, hW_eq.symm]⟩
    · obtain ⟨f, hf_surj⟩ := hW_cnt.exists_eq_range hne
      refine ⟨f, fun n ↦ ?_, by rw [← sInter_range, ← hf_surj, hW_eq.symm]⟩
      have hfn : f n ∈ W := hf_surj.symm ▸ mem_range_self n
      exact (hWo (f n) hfn).mem_nhds (mem_sInter.mp (hW_eq ▸ mem_singleton 0) (f n) hfn)
  obtain ⟨V, hV_nhds, hV_eq⟩ := hWn
  obtain ⟨𝒰, h𝒰, hopen⟩ := exists_open_basis (G := G)
  obtain ⟨H, _, _, _, hH_adm, hH_sub⟩ := exists_isAdmissibleFrom_subset_iInter h𝒰 hopen hV_nhds
  have hH_bot : H = ⊥ :=
    (AddSubgyrogroup.eq_bot_iff_forall H).mpr fun x hx ↦ mem_singleton_iff.mp (hV_eq ▸ hH_sub hx)
  subst hH_bot
  exact (TopologicalSpace.isSubmetrizableSpace_congr
    (AddSubgyrogroup.cosetQuotientBotHomeomorph G)).mp
    (isSubmetrizableSpace_cosetQuotient h𝒰 ⊥ hH_adm)

/-- Every strongly topological additive gyrogroup in which `{0}` is a $G_\delta$-set has a regular
$G_\delta$-diagonal. -/
theorem hasRegularGDeltaDiagonal_of_isGδ_singleton (h0 : IsGδ ({(0 : G)} : Set G)) :
    TopologicalSpace.HasRegularGDeltaDiagonal G :=
  (isSubmetrizableSpace_of_isGδ_singleton h0).hasRegularGDeltaDiagonal

/-- Every strongly topological additive gyrogroup in which `{0}` is a $G_\delta$-set has a
$G_\delta$-diagonal. -/
theorem hasGDeltaDiagonal_of_isGδ_singleton (h0 : IsGδ ({(0 : G)} : Set G)) :
    TopologicalSpace.HasGDeltaDiagonal G :=
  (isSubmetrizableSpace_of_isGδ_singleton h0).hasGDeltaDiagonal

/-- **Bao--Lin paracompactness theorem**: if a strongly topological additive gyrogroup `G` has a
paracompact neighborhood of `0`, then `G` is paracompact. -/
theorem paracompactSpace_of_exists_nhds_paracompact
    (hW : ∃ W ∈ 𝓝 (0 : G), ParacompactSpace W) : ParacompactSpace G := by
  classical
  obtain ⟨W, hW_nhds, _⟩ := hW
  obtain ⟨F, ⟨hF_nhds, hF_closed⟩, hFW⟩ := (closed_nhds_basis (0 : G)).mem_iff.mp hW_nhds
  have _ : ParacompactSpace F := paracompactSpace_of_isClosed_subset hF_closed hFW
  obtain ⟨𝒰, h𝒰, hopen⟩ := exists_open_basis (G := G)
  obtain ⟨H, U, hU, hEq, _, _⟩ :=
    exists_isAdmissibleFrom_subset_iInter h𝒰 hopen (fun _ : ℕ ↦ hF_nhds)
  have hU_adm : ∀ n, U n ∈ 𝒰 ∧ IsOpen (U n) ∧ (0 : G) ∈ U n ∧ -(U n) = U n ∧
      U (n + 1) + (U (n + 1) + U (n + 1)) ⊆ U n :=
    fun n ↦ ⟨(hU n).1, (hU n).2.1, (hU n).2.2.1, (hU n).2.2.2.1, (hU n).2.2.2.2.2⟩
  have _ : H.IsLSubgyrogroup :=
    AddSubgyrogroup.IsAdmissibleFrom.isLSubgyrogroup h𝒰 ⟨U, hU_adm, hEq⟩
  obtain ⟨Y, _, j, _, hj_cont, hj_bij, hBall⟩ :=
    exists_metrizable_quotient_injection h𝒰 H hU_adm hEq
  choose B hBo hBy hBsub using hBall
  obtain ⟨ℬ, hℬ_bas, hℬ_slf⟩ :=
    TopologicalSpace.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection Y
  have _ : ParacompactSpace Y := paracompactSpace_of_regularSpace_isSigmaLocallyFinite_basis
    hℬ_bas hℬ_slf
  obtain ⟨γ, C, hC_closed, hC_cov, hC_lf, hC_ref⟩ :=
    paracompactSpace_iff_closed_locallyFinite_refinement.mp inferInstance Y B hBo
      (eq_univ_iff_forall.mpr fun y ↦ mem_iUnion.mpr ⟨y, hBy y⟩)
  let πY : G → Y := j ∘ AddSubgyrogroup.CosetQuotient.mk H
  have hπY_cont : Continuous πY := hj_cont.comp (AddSubgyrogroup.CosetQuotient.continuous_mk H)
  let D : γ → Set G := fun i ↦ πY ⁻¹' C i
  have hD_closed : ∀ i : γ, IsClosed (D i) := fun i ↦ (hC_closed i).preimage hπY_cont
  have hD_cov : (⋃ i : γ, D i) = univ := by rw [← preimage_iUnion, hC_cov, preimage_univ]
  have hD_lf : LocallyFinite D := fun x ↦
    let ⟨N, hN_nhds, hN_fin⟩ := hC_lf (πY x)
    ⟨πY ⁻¹' N, hπY_cont.continuousAt.preimage_mem_nhds hN_nhds,
      hN_fin.subset fun _ ⟨z, hzD, hzN⟩ ↦ ⟨πY z, hzD, hzN⟩⟩
  have hD_para : ∀ i : γ, ParacompactSpace (D i) := fun i ↦ by
    obtain ⟨y₀, hCy₀⟩ := hC_ref i
    obtain ⟨q₀, rfl⟩ := hj_bij.2 y₀
    obtain ⟨a₀, rfl⟩ := AddSubgyrogroup.CosetQuotient.mk_surjective H q₀
    have hDi_sub : D i ⊆ {a₀} + F := fun z hz ↦
      ⟨a₀, rfl, -a₀ + z, (hU 0).2.2.2.2.1 (hBsub (πY a₀) rfl (hCy₀ hz)),
        AddGyrogroup.add_neg_cancel_left a₀ z⟩
    have hImg : ({a₀} + F : Set G) = IsTopologicalAddGyrogroup.leftAddHomeomorph a₀ '' F := by
      ext y
      simp only [singleton_add, mem_image, IsTopologicalAddGyrogroup.leftAddHomeomorph_apply]
    have _ : ParacompactSpace ({a₀} + F : Set G) :=
      (((IsTopologicalAddGyrogroup.leftAddHomeomorph a₀).image F).trans
        (Homeomorph.setCongr hImg.symm)).paracompactSpace_iff.mp inferInstance
    exact paracompactSpace_of_isClosed_subset (hD_closed i) hDi_sub
  refine paracompactSpace_of_closed_locallyFinite_refinement fun α O hOo hOcov ↦ ?_
  have hSubRef : ∀ i : γ, ∃ (β : Type u) (K : β → Set (D i)),
      (∀ k, IsClosed (K k)) ∧ (⋃ k, K k = univ) ∧ LocallyFinite K ∧
      ∀ k, ∃ a, K k ⊆ Subtype.val ⁻¹' O a := fun i ↦ by
    have _ : ParacompactSpace (D i) := hD_para i
    refine paracompactSpace_iff_closed_locallyFinite_refinement.mp inferInstance
      α (fun a ↦ Subtype.val ⁻¹' O a) (fun a ↦ (hOo a).preimage continuous_subtype_val) ?_
    ext z; simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hOcov ▸ mem_univ z.1)
  choose β K hK_closed hK_cov hK_lf hK_ref using hSubRef
  let L : (Σ i : γ, β i) → Set G := fun p ↦ Subtype.val '' K p.1 p.2
  refine ⟨Σ i : γ, β i, L, fun ⟨i, k⟩ ↦
    (hD_closed i).isClosedEmbedding_subtypeVal.isClosedMap _ (hK_closed i k), ?_, ?_, ?_⟩
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hD_cov ▸ mem_univ x)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hK_cov i ▸ mem_univ (⟨x, hi⟩ : D i))
    exact ⟨⟨i, k⟩, ⟨⟨x, hi⟩, hk, rfl⟩⟩
  · intro x
    obtain ⟨N₀, hN₀_nhds, hA_fin⟩ := hD_lf x
    have hPerI : ∀ i : γ, ∃ M ∈ 𝓝 x, {k : β i | (L ⟨i, k⟩ ∩ M).Nonempty}.Finite := fun i ↦ by
      by_cases hx : x ∈ D i
      · obtain ⟨W_sub, hW_sub, hJ_fin⟩ := hK_lf i ⟨x, hx⟩
        obtain ⟨M, hM_nhds, hMW⟩ := mem_comap.mp (nhds_induced Subtype.val ⟨x, hx⟩ ▸ hW_sub)
        exact ⟨M, hM_nhds, hJ_fin.subset fun k ⟨_, ⟨⟨w, hwK, rfl⟩, hzM⟩⟩ ↦ ⟨w, hwK, hMW hzM⟩⟩
      · refine ⟨(D i)ᶜ, (hD_closed i).isOpen_compl.mem_nhds hx,
          Set.Finite.subset finite_empty fun k hk ↦ ?_⟩
        rcases hk with ⟨_, ⟨w, _, rfl⟩, hzw⟩
        exact hzw w.2
    choose M hM_nhds hJ_fin using hPerI
    let A : Set γ := {i : γ | (D i ∩ N₀).Nonempty}
    refine ⟨N₀ ∩ ⋂ i ∈ A, M i,
      Filter.inter_mem hN₀_nhds ((Filter.biInter_mem hA_fin).mpr fun i _ ↦ hM_nhds i),
      (hA_fin.sigma fun i _ ↦ hJ_fin i).subset ?_⟩
    rintro ⟨i, k⟩ ⟨_, ⟨⟨w, hwK, rfl⟩, hzN₀, hzMi⟩⟩
    exact ⟨⟨w.1, w.2, hzN₀⟩, w.1, ⟨w, hwK, rfl⟩, Set.mem_iInter₂.mp hzMi i ⟨w.1, w.2, hzN₀⟩⟩
  · rintro ⟨i, k⟩
    obtain ⟨a, ha⟩ := hK_ref i k
    exact ⟨a, fun _ ⟨w, hw, hwz⟩ ↦ hwz ▸ ha hw⟩

/-- Every locally paracompact strongly topological additive gyrogroup is paracompact. -/
theorem paracompactSpace_of_locallyParacompactSpace
    [TopologicalSpace.LocallyParacompactSpace G] : ParacompactSpace G :=
  paracompactSpace_of_exists_nhds_paracompact
    (TopologicalSpace.LocallyParacompactSpace.exists_nhds_paracompact (0 : G))

end CoarserMetrizableAndParacompact

/-! ### Bao--Lin Proper-Map Lemma on Closures of Small Neighborhoods -/

private lemma closure_subset_add_self {G : Type*} [TopologicalSpace G] [AddZeroClass G] [Neg G]
    [AddGyrogroup G]
    [IsTopologicalAddGyrogroup G] {U : Set G} (hUo : IsOpen U) (h0 : (0 : G) ∈ U)
    (hsym : -U = U) : _root_.closure U ⊆ U + U := fun z hz ↦ by
  obtain ⟨w, ⟨u, hu, z', hz', hw_eq⟩, hwU⟩ := mem_closure_iff.mp hz (U + {z})
    (IsTopologicalAddGyrogroup.isOpen_add_right hUo) ⟨0, h0, z, rfl, zero_add z⟩
  rw [mem_singleton_iff.mp hz'] at hw_eq
  rw [show z = -u + w by rw [← hw_eq, AddGyrogroup.neg_add_cancel_left]]
  exact Set.add_mem_add (AddGyrogroup.neg_mem_of_neg_eq hsym hu) hwU

/-- **Bao--Lin proper-map lemma**: if `H` is a locally compact admissible subgyrogroup generated
from a gyration-invariant symmetric basis `𝒰` at `0` in a strongly topological additive gyrogroup
`G`, then there exists an open neighborhood `U` of `0` such that `CosetQuotient.mk H '' closure U`
is closed in `CosetQuotient H` and the restricted quotient map on `closure U` is proper onto its
image. -/
theorem exists_isOpen_nhds_zero_isProperMap_mk_closure {G : Type*} [TopologicalSpace G]
    [AddZeroClass G] [Neg G] [AddGyrogroup G] [IsStronglyTopological G] {𝒰 : Set (Set G)}
    (h𝒰 : IsGyrInvariantSymmBasis G 𝒰) (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (hH : H.IsAdmissibleFrom 𝒰) [WeaklyLocallyCompactSpace H] :
    ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧
      IsClosed (AddSubgyrogroup.CosetQuotient.mk H '' _root_.closure U) ∧
      IsProperMap (fun x : _root_.closure U ↦
        (⟨AddSubgyrogroup.CosetQuotient.mk H x.1, mem_image_of_mem _ x.2⟩ :
          AddSubgyrogroup.CosetQuotient.mk H '' _root_.closure U)) := by
  classical
  have hH_closed : IsClosed (H : Set G) := hH.isAdmissible.isClosed
  have _ : T2Space (AddSubgyrogroup.CosetQuotient H) :=
    AddSubgyrogroup.CosetQuotient.t2Space_of_isClosed hH_closed
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (0 : H)
  obtain ⟨W₀, hW₀_nhds, hW₀_sub⟩ := mem_comap.mp (nhds_induced Subtype.val (0 : H) ▸ hK₀_nhds)
  obtain ⟨W_cl, ⟨hWcl_nhds, hWcl_closed⟩, hWcl_sub⟩ :=
    (closed_nhds_basis (0 : G)).mem_iff.mp hW₀_nhds
  let W : Set G := _root_.interior W_cl
  have hclW_sub : _root_.closure W ⊆ W₀ :=
    (closure_minimal interior_subset hWcl_closed).trans hWcl_sub
  let K₁ : Set G := _root_.closure W ∩ (H : Set G)
  have hK₁_comp : IsCompact K₁ :=
    (hK₀_comp.image continuous_subtype_val).of_isClosed_subset (isClosed_closure.inter hH_closed)
      fun x ⟨hxW, hxH⟩ ↦ ⟨⟨x, hxH⟩, hW₀_sub (hclW_sub hxW), rfl⟩
  obtain ⟨𝒱, h𝒱, h𝒱_open⟩ := exists_open_basis (G := G)
  obtain ⟨V₁, _, hV₁o, h0V₁, hV₁_W, _, hV₁_add3⟩ := exists_open_mem_add_add_subset h𝒱 h𝒱_open
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hWcl_nhds))
  obtain ⟨V₂, _, hV₂o, h0V₂, hV₂_V₁, hV₂_add2, _⟩ :=
    exists_open_mem_add_add_subset h𝒱 h𝒱_open (hV₁o.mem_nhds h0V₁)
  obtain ⟨U, hU_mem, hUo, h0U, hU_V₂, hU_add2, _⟩ :=
    exists_open_mem_add_add_subset h𝒱 h𝒱_open (hV₂o.mem_nhds h0V₂)
  have hUsym : -U = U := h𝒱.2.1 U hU_mem
  have hclU_V₂ : _root_.closure U ⊆ V₂ := (closure_subset_add_self hUo h0U hUsym).trans hU_add2
  have hclU_sym : -_root_.closure U = _root_.closure U := by
    rw [IsTopologicalAddGyrogroup.neg_closure, hUsym]
  have hsum2_sub_W : (-_root_.closure U) + _root_.closure U ⊆ W := by
    rw [hclU_sym]
    exact (Set.add_subset_add hclU_V₂ hclU_V₂).trans (hV₂_add2.trans hV₁_W)
  have hsum4_sub_W : (-_root_.closure U) + (U + (U + _root_.closure U)) ⊆ W := by
    rw [hclU_sym]
    exact (Set.add_subset_add (hclU_V₂.trans hV₂_V₁)
      (Set.add_subset_add (hU_V₂.trans hV₂_V₁)
        ((Set.add_subset_add hU_V₂ hclU_V₂).trans hV₂_add2))).trans hV₁_add3
  let π : G → AddSubgyrogroup.CosetQuotient H := AddSubgyrogroup.CosetQuotient.mk H
  have hClosedImg : ∀ C : Set G, IsClosed C → C ⊆ _root_.closure U → IsClosed (π '' C) := by
    intro C hC_closed hC_sub
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hLiftCl : ∀ z : G, π z = y → z ∈ _root_.closure (C + (H : Set G)) := fun z hz ↦
      mem_closure_iff.mpr fun O hOo hzO ↦ by
        obtain ⟨_, ⟨w, hwO, rfl⟩, c, hcC, hcw⟩ := mem_closure_iff.mp hy (π '' O)
          (AddSubgyrogroup.CosetQuotient.isOpenMap_mk H O hOo) (hz ▸ mem_image_of_mem π hzO)
        have hw_coset := AddSubgyrogroup.CosetQuotient.mk_eq_mk_iff_mem_leftCoset.mp hcw
        rw [AddSubgyrogroup.leftCoset_def] at hw_coset
        obtain ⟨h, hh, rfl⟩ := hw_coset
        exact ⟨c + h, hwO, Set.add_mem_add hcC hh⟩
    obtain ⟨x, rfl⟩ := AddSubgyrogroup.CosetQuotient.mk_surjective H y
    obtain ⟨v₀, ⟨u₀, hu₀, x', hx', hv₀_eq⟩, c₀, hc₀, h₀, hh₀, hch_eq⟩ :=
      mem_closure_iff.mp (hLiftCl x rfl) (U + {x})
        (IsTopologicalAddGyrogroup.isOpen_add_right hUo) ⟨0, h0U, x, rfl, zero_add x⟩
    rw [mem_singleton_iff.mp hx'] at hv₀_eq
    let a₀ : G := -u₀ + c₀
    have hx_eq_a₀ : x = a₀ + AddGyrogroup.gyr (-u₀) c₀ h₀ := by
      calc x = -u₀ + (u₀ + x) := (AddGyrogroup.neg_add_cancel_left u₀ x).symm
        _ = -u₀ + (c₀ + h₀) := by
          rw [show u₀ + x = v₀ from hv₀_eq, show v₀ = c₀ + h₀ from hch_eq.symm]
        _ = a₀ + AddGyrogroup.gyr (-u₀) c₀ h₀ := AddGyrogroup.add_assoc_gyr (-u₀) c₀ h₀
    have hπa₀ : π a₀ = π x := by
      dsimp only [π]
      rw [hx_eq_a₀, AddSubgyrogroup.CosetQuotient.mk_add_of_mem a₀
        (hH.gyr_mem_all h𝒰 (-u₀) c₀ hh₀)]
    have ha₀_mem : a₀ ∈ U + _root_.closure U :=
      Set.add_mem_add (AddGyrogroup.neg_mem_of_neg_eq hUsym hu₀) (hC_sub hc₀)
    let addMap : G × G → G := fun p ↦ p.1 + p.2
    let S : Set (G × G) := C ×ˢ (H : Set G)
    let ℱ : Filter (G × G) := comap addMap (𝓝 a₀) ⊓ 𝓟 S
    have hℱ_ne : ℱ.NeBot := inf_principal_neBot_iff.mpr fun M hM ↦ by
      obtain ⟨O, hO_nhds, hOM⟩ := mem_comap.mp hM
      obtain ⟨_, hzO, c, hc, h, hh, rfl⟩ := mem_closure_iff_nhds.mp (hLiftCl a₀ hπa₀) O hO_nhds
      exact ⟨(c, h), hOM hzO, ⟨hc, hh⟩⟩
    let 𝓤_f : Ultrafilter (G × G) := Ultrafilter.of ℱ
    have h𝓤_le : (𝓤_f : Filter (G × G)) ≤ ℱ := Ultrafilter.of_le ℱ
    have hS_mem : S ∈ (𝓤_f : Filter (G × G)) := h𝓤_le (mem_inf_of_right (mem_principal_self S))
    have hTendsto_add : Tendsto addMap (𝓤_f : Filter (G × G)) (𝓝 a₀) :=
      tendsto_iff_comap.mpr (h𝓤_le.trans inf_le_left)
    have hPre_mem : addMap ⁻¹' (U + {a₀}) ∈ (𝓤_f : Filter (G × G)) :=
      hTendsto_add ((IsTopologicalAddGyrogroup.isOpen_add_right hUo).mem_nhds
        ⟨0, h0U, a₀, rfl, zero_add a₀⟩)
    have hK₁_mem : K₁ ∈ map Prod.snd (𝓤_f : Filter (G × G)) := by
      refine mem_map.mpr (Filter.mem_of_superset (Filter.inter_mem hPre_mem hS_mem) ?_)
      rintro ⟨c, h⟩ ⟨⟨u, hu, a', ha', hsum⟩, hcC, hhH⟩
      rw [mem_singleton_iff.mp ha'] at hsum
      have hh_eq : h = -c + (u + a₀) := by
        rw [show u + a₀ = c + h from hsum, AddGyrogroup.neg_add_cancel_left]
      exact ⟨subset_closure (hh_eq ▸ hsum4_sub_W (Set.add_mem_add
        (AddGyrogroup.neg_mem_neg_of_mem (hC_sub hcC)) (Set.add_mem_add hu ha₀_mem))), hhH⟩
    obtain ⟨h_star, hh_star_K₁, hTendsto_snd⟩ :=
      hK₁_comp.ultrafilter_le_nhds' (Ultrafilter.map Prod.snd 𝓤_f) hK₁_mem
    let recover : G × G → G := fun q ↦ q.1 + AddGyrogroup.gyr q.1 q.2 (-q.2)
    have hRec_cont : Continuous recover :=
      continuous_fst.add (Continuous.gyr continuous_fst continuous_snd continuous_snd.neg)
    let c_star : G := recover (a₀, h_star)
    have hTendsto_fst : Tendsto Prod.fst (𝓤_f : Filter (G × G)) (𝓝 c_star) := by
      rw [show (Prod.fst : G × G → G) = fun p ↦ recover (addMap p, p.2) from
        funext fun ⟨c, h⟩ ↦ (AddGyrogroup.right_cancel_gyr_neg c h).symm]
      exact hRec_cont.continuousAt.tendsto.comp (hTendsto_add.prodMk_nhds hTendsto_snd)
    have hc_star_C : c_star ∈ C :=
      hC_closed.mem_of_tendsto hTendsto_fst (Filter.mem_of_superset hS_mem fun _ hp ↦ hp.1)
    refine ⟨c_star, hc_star_C, ?_⟩
    dsimp only [π] at hπa₀ ⊢
    rw [← hπa₀, ← AddGyrogroup.add_gyr_neg_add_cancel_right a₀ h_star,
      AddSubgyrogroup.CosetQuotient.mk_add_of_mem c_star hh_star_K₁.2]
  have hImg_closed : IsClosed (π '' _root_.closure U) :=
    hClosedImg (_root_.closure U) isClosed_closure Subset.rfl
  let f : _root_.closure U → π '' _root_.closure U := fun x ↦ ⟨π x.1, mem_image_of_mem π x.2⟩
  have hf_cont : Continuous f :=
    ((AddSubgyrogroup.CosetQuotient.continuous_mk H).comp continuous_subtype_val).subtype_mk _
  have hf_closed : IsClosedMap f := fun A hA ↦ by
    let C : Set G := Subtype.val '' A
    have hC_cl : IsClosed C := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap A hA
    have hEq_fA : f '' A = Subtype.val ⁻¹' (π '' C) := by
      ext y; exact ⟨fun ⟨x, hxA, h⟩ ↦ h ▸ ⟨x.1, ⟨x, hxA, rfl⟩, rfl⟩,
        fun ⟨_, ⟨x, hxA, rfl⟩, hyx⟩ ↦ ⟨x, hxA, Subtype.ext hyx⟩⟩
    exact hEq_fA ▸ (hClosedImg C hC_cl fun _ ⟨x, _, h⟩ ↦ h ▸ x.2).preimage continuous_subtype_val
  have hf_fibers : ∀ y : π '' _root_.closure U, IsCompact (f ⁻¹' {y}) := fun y ↦ by
    obtain ⟨c₀, hc₀_clU, hc₀_eq⟩ := y.2
    have hM_comp : IsCompact ((c₀ + ·) '' K₁) :=
      hK₁_comp.image (continuous_const.add continuous_id)
    have hFib_cl : IsClosed (Subtype.val '' (f ⁻¹' {y}) : Set G) :=
      isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
        (isClosed_singleton.preimage hf_cont)
    have hFib_sub : (Subtype.val '' (f ⁻¹' {y}) : Set G) ⊆ (c₀ + ·) '' K₁ := by
      rintro _ ⟨x, hxy, rfl⟩
      have hπx : π x.1 = π c₀ :=
        (congrArg Subtype.val (mem_singleton_iff.mp hxy)).trans hc₀_eq.symm
      exact ⟨-c₀ + x.1, ⟨subset_closure (hsum2_sub_W
        (Set.add_mem_add (AddGyrogroup.neg_mem_neg_of_mem hc₀_clU) x.2)),
        AddSubgyrogroup.CosetQuotient.exact hπx.symm⟩, AddGyrogroup.add_neg_cancel_left c₀ x.1⟩
    exact IsEmbedding.subtypeVal.isCompact_iff.mpr (hM_comp.of_isClosed_subset hFib_cl hFib_sub)
  exact ⟨U, hUo, h0U, hImg_closed,
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hf_cont, hf_closed, hf_fibers⟩⟩

end AddGyrogroup.IsStronglyTopological

/-! ### Lin--Liu--Lin Compact & Countably Compact Subspace Metrizability -/

namespace IsTopologicalAddGyrogroup

private lemma isSeqCompact_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsSeqCompact s) (ht : IsSeqCompact t) :
    IsSeqCompact (s ×ˢ t) := fun _ hp ↦ by
  obtain ⟨a, ha, φ₁, hφ₁, hlim₁⟩ := hs fun n ↦ (hp n).1
  obtain ⟨b, hb, φ₂, hφ₂, hlim₂⟩ := ht fun n ↦ (hp (φ₁ n)).2
  exact ⟨(a, b), ⟨ha, hb⟩, φ₁ ∘ φ₂, hφ₁.comp hφ₂,
    (hlim₁.comp hφ₂.tendsto_atTop).prodMk_nhds hlim₂⟩

private lemma image_neg_fst_add_snd_eq {G : Type*} [AddZeroClass G] [Neg G] [AddGyrogroup G] (K
    : Set G) :
    (fun p : G × G ↦ -p.1 + p.2) '' (K ×ˢ K) = (-K) + K := by
  ext z
  refine ⟨fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ h ▸
    Set.add_mem_add (AddGyrogroup.neg_mem_neg_of_mem hx) hy, ?_⟩
  rintro ⟨_, hx, y, hy, rfl⟩
  rw [Set.mem_neg] at hx
  exact ⟨(-_, y), ⟨hx, hy⟩, by simp only [AddGyrogroup.neg_neg]⟩

private lemma exists_embedding_quotient_fiber {G : Type u} [TopologicalSpace G] [AddZeroClass G]
    [Neg G] [AddGyrogroup G]
    [IsTopologicalAddGyrogroup G] (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] {K : Set G}
    (y : AddSubgyrogroup.CosetQuotient.mk H '' K) :
    ∃ emb : ((fun x : K ↦ (⟨AddSubgyrogroup.CosetQuotient.mk H x.1, mem_image_of_mem _ x.2⟩ :
      AddSubgyrogroup.CosetQuotient.mk H '' K)) ⁻¹' {y}) → H, IsEmbedding emb := by
  obtain ⟨x₀, _, hx₀_eq⟩ := y.2
  let eFib := AddSubgyrogroup.fiberHomeomorph H x₀
  let emb : ((fun x : K ↦ (⟨AddSubgyrogroup.CosetQuotient.mk H x.1, mem_image_of_mem _ x.2⟩ :
      AddSubgyrogroup.CosetQuotient.mk H '' K)) ⁻¹' {y}) → H := fun z ↦
    eFib ⟨z.1.1, (congrArg Subtype.val (mem_singleton_iff.mp z.2)).trans hx₀_eq.symm⟩
  have hcomp : (fun w ↦ (eFib.symm w).1) ∘ emb = Subtype.val ∘ Subtype.val :=
    funext fun _ ↦ congrArg Subtype.val (eFib.symm_apply_apply _)
  exact ⟨emb, IsEmbedding.of_comp
    (eFib.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    (continuous_subtype_val.comp eFib.symm.continuous)
    (hcomp ▸ IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)⟩

private lemma firstCountable_of_isEmbedding_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {emb : X → Y} (hEmb : IsEmbedding emb)
    [FirstCountableTopology (range emb)] : FirstCountableTopology X :=
  (IsEmbedding.of_comp hEmb.continuous.rangeFactorization continuous_subtype_val hEmb
    |>.firstCountableTopology)

variable {G : Type u} [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
  [IsTopologicalAddGyrogroup G]

private lemma hasRegularGDeltaDiagonal_of_firstCountable_insert_neg_add {K : Set G}
    [FirstCountableTopology (insert (0 : G) ((-K) + K) : Set G)] :
    TopologicalSpace.HasRegularGDeltaDiagonal K := by
  let M : Set G := insert (0 : G) ((-K) + K)
  let z₀ : M := ⟨0, mem_insert (0 : G) ((-K) + K)⟩
  obtain ⟨B, hB_basis⟩ := (𝓝 z₀).exists_antitone_basis
  have hStep : ∀ n : ℕ, ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧
      Subtype.val ⁻¹' _root_.closure W ⊆ B n := fun n ↦ by
    obtain ⟨O, hO_nhds, hOB⟩ := mem_comap.mp
      (nhds_induced Subtype.val z₀ ▸ hB_basis.toHasBasis.mem_of_mem trivial)
    obtain ⟨F, ⟨hF_nhds, hF_closed⟩, hFO⟩ := (closed_nhds_basis (0 : G)).mem_iff.mp hO_nhds
    exact ⟨_root_.interior F, isOpen_interior, mem_interior_iff_mem_nhds.mpr hF_nhds,
      (preimage_mono ((closure_minimal interior_subset hF_closed).trans hFO)).trans hOB⟩
  choose W hWo h0W hW_sub using hStep
  have hInter_zero : ∀ w : G, w ∈ M → (∀ n : ℕ, w ∈ _root_.closure (W n)) → w = 0 := by
    intro w hwM hwn; by_contra hw0
    have hw'_ne : (⟨w, hwM⟩ : M) ≠ z₀ := fun h ↦ hw0 (congrArg Subtype.val h)
    obtain ⟨n, _, hn⟩ := hB_basis.toHasBasis.mem_iff.mp
      (isOpen_compl_singleton.mem_nhds hw'_ne.symm)
    exact hn (hW_sub n (hwn n)) rfl
  let diffMap : K × K → G := fun p ↦ -p.1.1 + p.2.1
  have hDiff_cont : Continuous diffMap :=
    (continuous_subtype_val.comp continuous_fst).neg.add
      (continuous_subtype_val.comp continuous_snd)
  let D : ℕ → Set (K × K) := fun n ↦ diffMap ⁻¹' W n
  refine TopologicalSpace.hasRegularGDeltaDiagonal_iff.mpr ⟨D, fun n ↦ ?_, ?_⟩
  · rw [TopologicalSpace.mem_openDiagonalNhds_iff]
    refine ⟨(hWo n).preimage hDiff_cont, ?_⟩
    rintro ⟨x, y⟩ (hxy : x = y); subst hxy
    simpa only [D, diffMap, mem_preimage, AddGyrogroup.neg_add_cancel] using h0W n
  · refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ mem_iInter.mpr fun n ↦ ?_)
    · have hZero : -p.1.1 + p.2.1 = 0 := hInter_zero (diffMap p)
        (mem_insert_of_mem _ (Set.add_mem_add (AddGyrogroup.neg_mem_neg_of_mem p.1.2) p.2.2))
        fun n ↦ (hDiff_cont.closure_preimage_subset (W n)) (mem_iInter.mp hp n)
      exact Subtype.ext (by
        have h := congrArg (p.1.1 + ·) hZero
        simpa only [AddGyrogroup.add_neg_cancel_left, add_zero] using h.symm)
    · rcases p with ⟨x, y⟩; have hxy : x = y := hp; subst hxy
      exact subset_closure
        (by simpa only [D, diffMap, mem_preimage, AddGyrogroup.neg_add_cancel] using h0W n)

/-- **Lin--Liu--Lin countably compact metrizability theorem**: if all countably compact subsets of
`G` are first-countable, then every countably compact subset of `G` is metrizable. -/
theorem metrizableSpace_of_forall_isCountablyCompact_firstCountableTopology
    (hfc : ∀ K : Set G, IsCountablyCompact K → FirstCountableTopology K)
    {K : Set G} (hK : IsCountablyCompact K) : TopologicalSpace.MetrizableSpace K := by
  have _ : CountablyCompactSpace K := isCountablyCompact_iff_countablyCompactSpace.mp hK
  have _ : FirstCountableTopology K := hfc K hK
  have hK_seq : IsSeqCompact K := isSeqCompact_iff_seqCompactSpace.mpr inferInstance
  have hCC_diff : IsCountablyCompact ((-K) + K) := by
    rw [← image_neg_fst_add_snd_eq K]
    exact ((isSeqCompact_prod hK_seq hK_seq).image
      (continuous_fst.neg.add continuous_snd).seqContinuous).isCountablyCompact
  have _ : FirstCountableTopology (insert (0 : G) ((-K) + K) : Set G) :=
    hfc _ (isCountablyCompact_singleton.union hCC_diff)
  exact TopologicalSpace.metrizableSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal
    (hasRegularGDeltaDiagonal_of_firstCountable_insert_neg_add (K := K))

/-- If every countably compact subset of `G` is first-countable, then every countably compact
subset of `G` is compact. -/
theorem isCompact_of_forall_isCountablyCompact_firstCountableTopology
    (hfc : ∀ K : Set G, IsCountablyCompact K → FirstCountableTopology K)
    {K : Set G} (hK : IsCountablyCompact K) : IsCompact K := by
  have _ : CountablyCompactSpace K := isCountablyCompact_iff_countablyCompactSpace.mp hK
  have _ : TopologicalSpace.MetrizableSpace K :=
    metrizableSpace_of_forall_isCountablyCompact_firstCountableTopology hfc hK
  have _ : CompactSpace K :=
    TopologicalSpace.compactSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal
      (TopologicalSpace.isSubmetrizableSpace_of_metrizableSpace (X := K)).hasRegularGDeltaDiagonal
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- **Lin--Liu--Lin compact metrizability theorem**: if every compact subset of `G` is
first-countable, then every compact subset of `G` is metrizable. -/
theorem metrizableSpace_of_forall_isCompact_firstCountableTopology
    (hfc : ∀ K : Set G, IsCompact K → FirstCountableTopology K)
    {K : Set G} (hK : IsCompact K) : TopologicalSpace.MetrizableSpace K := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hComp_diff : IsCompact ((-K) + K) := by
    rw [← image_neg_fst_add_snd_eq K]
    exact (hK.prod hK).image (continuous_fst.neg.add continuous_snd)
  have _ : FirstCountableTopology (insert (0 : G) ((-K) + K) : Set G) :=
    hfc _ (hComp_diff.insert 0)
  exact TopologicalSpace.metrizableSpace_of_countablyCompactSpace_of_hasRegularGDeltaDiagonal
    (hasRegularGDeltaDiagonal_of_firstCountable_insert_neg_add (K := K))

/-- Every compact subset of `G` is first-countable iff every compact subset is metrizable. -/
theorem forall_isCompact_firstCountableTopology_iff_metrizableSpace :
    (∀ K : Set G, IsCompact K → FirstCountableTopology K) ↔
      ∀ K : Set G, IsCompact K → TopologicalSpace.MetrizableSpace K :=
  ⟨fun hfc _ hK ↦ metrizableSpace_of_forall_isCompact_firstCountableTopology hfc hK,
    fun hm K hK ↦ by have _ := hm K hK; infer_instance⟩

/-- Every countably compact subset of `G` is first-countable iff every countably compact subset is
metrizable. -/
theorem forall_isCountablyCompact_firstCountableTopology_iff_metrizableSpace :
    (∀ K : Set G, IsCountablyCompact K → FirstCountableTopology K) ↔
      ∀ K : Set G, IsCountablyCompact K → TopologicalSpace.MetrizableSpace K :=
  ⟨fun hfc _ hK ↦ metrizableSpace_of_forall_isCountablyCompact_firstCountableTopology hfc hK,
    fun hm K hK ↦ by have _ := hm K hK; infer_instance⟩

omit [T2Space G] in
private lemma quotient_transfer_firstCountable (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (hH_closed : IsClosed (H : Set G)) {K : Set G}
    (hY_metr : TopologicalSpace.MetrizableSpace (AddSubgyrogroup.CosetQuotient.mk H '' K)) :
    let Y := AddSubgyrogroup.CosetQuotient.mk H '' K
    let f : K → Y := fun x ↦ ⟨AddSubgyrogroup.CosetQuotient.mk H x.1, mem_image_of_mem _ x.2⟩
    T2Space (AddSubgyrogroup.CosetQuotient H) ∧ TopologicalSpace.MetrizableSpace Y ∧
      Continuous f ∧ Surjective f :=
  ⟨AddSubgyrogroup.CosetQuotient.t2Space_of_isClosed hH_closed, hY_metr,
    ((AddSubgyrogroup.CosetQuotient.continuous_mk H).comp continuous_subtype_val).subtype_mk _,
    fun ⟨_, x, hxK, h⟩ ↦ ⟨⟨x, hxK⟩, Subtype.ext h⟩⟩

/-- Transfer of metrizability of compact subsets across a closed $L$-subgyrogroup quotient. -/
theorem forall_isCompact_metrizableSpace_of_quotient (H : AddSubgyrogroup G) [H.IsLSubgyrogroup]
    (hH_closed : IsClosed (H : Set G))
    (hH_metr : ∀ K : Set H, IsCompact K → TopologicalSpace.MetrizableSpace K)
    (hQ_metr : ∀ K : Set (AddSubgyrogroup.CosetQuotient H),
      IsCompact K → TopologicalSpace.MetrizableSpace K) :
    ∀ K : Set G, IsCompact K → TopologicalSpace.MetrizableSpace K := by
  refine forall_isCompact_firstCountableTopology_iff_metrizableSpace.mp fun K hK ↦ ?_
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨_, _, hf_cont, hf_surj⟩ := quotient_transfer_firstCountable H hH_closed
    (hQ_metr _ (hK.image (AddSubgyrogroup.CosetQuotient.continuous_mk H)))
  refine (TopologicalSpace.isCompactInverseFiberProperty_iff
    (fun Z _ ↦ FirstCountableTopology Z)).mp
    TopologicalSpace.firstCountableTopology_of_compact_inverseFiber
    hf_cont hf_surj inferInstance fun y ↦ ?_
  obtain ⟨emb, hEmb⟩ := exists_embedding_quotient_fiber H y
  have _ : CompactSpace _ := isCompact_iff_compactSpace.mp
    (isCompact_univ.of_isClosed_subset
      ((isClosed_singleton (x := y)).preimage hf_cont) (subset_univ _))
  have _ := hH_metr (range emb) (image_univ ▸ isCompact_univ.image hEmb.continuous)
  exact firstCountable_of_isEmbedding_range hEmb

/-- Transfer of metrizability of countably compact subsets across a closed $L$-subgyrogroup
quotient. -/
theorem forall_isCountablyCompact_metrizableSpace_of_quotient
    (H : AddSubgyrogroup G) [H.IsLSubgyrogroup] (hH_closed : IsClosed (H : Set G))
    (hH_metr : ∀ K : Set H, IsCountablyCompact K → TopologicalSpace.MetrizableSpace K)
    (hQ_metr : ∀ K : Set (AddSubgyrogroup.CosetQuotient H),
      IsCountablyCompact K → TopologicalSpace.MetrizableSpace K) :
    ∀ K : Set G, IsCountablyCompact K → TopologicalSpace.MetrizableSpace K := by
  refine forall_isCountablyCompact_firstCountableTopology_iff_metrizableSpace.mp fun K hK ↦ ?_
  have _ : CountablyCompactSpace K := isCountablyCompact_iff_countablyCompactSpace.mp hK
  obtain ⟨_, _, hf_cont, hf_surj⟩ := quotient_transfer_firstCountable H hH_closed
    (hQ_metr _ (hK.image (AddSubgyrogroup.CosetQuotient.continuous_mk H)))
  refine (TopologicalSpace.isRegularCountablyCompactInverseFiberProperty_iff
    (fun Z _ ↦ FirstCountableTopology Z)).mp
    TopologicalSpace.firstCountableTopology_of_countablyCompact_regularInverseFiber
    hf_cont hf_surj inferInstance fun y ↦ ?_
  obtain ⟨emb, hEmb⟩ := exists_embedding_quotient_fiber H y
  have _ : CountablyCompactSpace _ := isCountablyCompact_iff_countablyCompactSpace.mp
    ((isClosed_singleton (x := y)).preimage hf_cont).isCountablyCompact
  have _ := hH_metr (range emb)
    (image_univ ▸ (isCountablyCompact_univ_iff.mpr inferInstance).image hEmb.continuous)
  exact firstCountable_of_isEmbedding_range hEmb

/-- Metrizability of all compact subsets is a three-space property in Hausdorff topological
additive gyrogroups. -/
theorem isThreeSpaceProperty_forall_isCompact_metrizableSpace :
    IsThreeSpaceProperty.{u}
      (fun Z _ ↦ ∀ K : Set Z, IsCompact K → TopologicalSpace.MetrizableSpace K) :=
  (isThreeSpaceProperty_iff _).mpr fun H _ hcl hH hQ ↦
    forall_isCompact_metrizableSpace_of_quotient H hcl hH hQ

/-- Metrizability of all countably compact subsets is a three-space property in Hausdorff
topological additive gyrogroups. -/
theorem isThreeSpaceProperty_forall_isCountablyCompact_metrizableSpace :
    IsThreeSpaceProperty.{u}
      (fun Z _ ↦ ∀ K : Set Z, IsCountablyCompact K → TopologicalSpace.MetrizableSpace K) :=
  (isThreeSpaceProperty_iff _).mpr fun H _ hcl hH hQ ↦
    forall_isCountablyCompact_metrizableSpace_of_quotient H hcl hH hQ

end IsTopologicalAddGyrogroup

/-! ### Non-Group Intended-Domain Witnesses on `MobiusDisk` & Products -/

namespace MobiusDisk

/-- Thomas gyrations on `MobiusDisk` preserve the complex Euclidean norm. -/
@[grind =]
theorem norm_gyr_apply (z w u : MobiusDisk) : ‖(AddGyrogroup.gyr z w u).val‖ = ‖u.val‖ := by
  rw [val_gyr, norm_mul]
  set q : ℂ := 1 + z.val * starRingEnd ℂ w.val
  have hconj : starRingEnd ℂ q = 1 + starRingEnd ℂ z.val * w.val := by
    simp only [q, map_add, map_one, map_mul, Complex.conj_conj]
  have hprod_lt : ‖z.val * starRingEnd ℂ w.val‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg z.val, norm_nonneg w.val, z.norm_lt_one, w.norm_lt_one]
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 : z.val * starRingEnd ℂ w.val = -1 := eq_neg_of_add_eq_zero_right h0
    rw [h1, norm_neg, norm_one] at hprod_lt; exact lt_irrefl 1 hprod_lt
  rw [← hconj, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hq_ne), one_mul]

/-- Inverse Thomas gyrations on `MobiusDisk` preserve the complex Euclidean norm. -/
@[grind =]
theorem norm_gyr_symm_apply (z w u : MobiusDisk) :
    ‖((AddGyrogroup.gyr z w).symm u).val‖ = ‖u.val‖ := by
  have h := norm_gyr_apply z w ((AddGyrogroup.gyr z w).symm u)
  rw [AddEquiv.apply_symm_apply] at h; exact h.symm

/-- `MobiusDisk` is a strongly topological additive gyrogroup. -/
instance instIsStronglyTopological : AddGyrogroup.IsStronglyTopological MobiusDisk where
  exists_basis := by
    refine ⟨{U | ∃ r : ℝ, 0 < r ∧ U = Metric.ball (0 : MobiusDisk) r},
      Filter.hasBasis_iff.mpr fun s ↦ ⟨fun hs ↦ ?_, fun ⟨_, ⟨r, hr, rfl⟩, hrs⟩ ↦
        Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hrs⟩, ?_, ?_⟩
    · obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
      exact ⟨Metric.ball 0 r, ⟨r, hr, rfl⟩, hrs⟩
    · rintro _ ⟨r, _, rfl⟩; ext u
      rw [Set.mem_neg, Metric.mem_ball, Metric.mem_ball, dist_eq, dist_eq, val_zero,
        dist_zero_right, dist_zero_right, val_neg, norm_neg]
    · rintro _ ⟨r, _, rfl⟩ z w; ext u
      simp only [mem_image, Metric.mem_ball, dist_eq, val_zero, dist_zero_right]
      exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ by rwa [norm_gyr_apply],
        fun hu ↦ ⟨(AddGyrogroup.gyr z w).symm u, by rwa [norm_gyr_symm_apply],
          AddEquiv.apply_symm_apply _ _⟩⟩

/-- `MobiusDisk.val : MobiusDisk → ℂ` is an open topological embedding onto `Metric.ball 0 1`. -/
theorem isOpenEmbedding_val : IsOpenEmbedding MobiusDisk.val := by
  refine ⟨isEmbedding_val, ?_⟩
  have hRange : range MobiusDisk.val = Metric.ball (0 : ℂ) 1 := by
    ext w; simp only [mem_range, Metric.mem_ball, dist_zero_right]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.norm_lt_one, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
  exact hRange ▸ Metric.isOpen_ball

/-- `MobiusDisk` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace MobiusDisk :=
  isOpenEmbedding_val.locallyCompactSpace

/-- `MobiusDisk` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology MobiusDisk :=
  isEmbedding_val.secondCountableTopology

/-- Homeomorphism between `mobiusDiskProdLeft = MobiusDisk × {0}` and `MobiusDisk`. -/
def mobiusDiskProdLeftHomeomorph : mobiusDiskProdLeft ≃ₜ MobiusDisk where
  toFun p := p.1.1
  invFun z := ⟨(z, 0), mem_mobiusDiskProdLeft.mpr rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (mem_mobiusDiskProdLeft.mp p.2).symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- Forward evaluation of `MobiusDisk.mobiusDiskProdLeftHomeomorph`. -/
@[simp, grind =]
theorem mobiusDiskProdLeftHomeomorph_apply (p : mobiusDiskProdLeft) :
    mobiusDiskProdLeftHomeomorph p = p.1.1 := by rfl

/-- Inverse evaluation of `MobiusDisk.mobiusDiskProdLeftHomeomorph`. -/
@[simp, grind =]
theorem mobiusDiskProdLeftHomeomorph_symm_apply (z : MobiusDisk) :
    mobiusDiskProdLeftHomeomorph.symm z = ⟨(z, 0), mem_mobiusDiskProdLeft.mpr rfl⟩ := by rfl

/-- `mobiusDiskProdLeft` is locally compact. -/
instance instLocallyCompactSpaceMobiusDiskProdLeft : LocallyCompactSpace mobiusDiskProdLeft :=
  mobiusDiskProdLeftHomeomorph.isOpenEmbedding.locallyCompactSpace

/-- `mobiusDiskProdLeft` is second-countable. -/
instance instSecondCountableTopologyMobiusDiskProdLeft :
    SecondCountableTopology mobiusDiskProdLeft :=
  mobiusDiskProdLeftHomeomorph.secondCountableTopology

/-- `mobiusDiskProdLeft` is metrizable. -/
theorem metrizableSpace_mobiusDiskProdLeft :
    TopologicalSpace.MetrizableSpace mobiusDiskProdLeft :=
  mobiusDiskProdLeftHomeomorph.isEmbedding.metrizableSpace

/-- Canonical open gyration-invariant symmetric neighborhood base on `MobiusDisk × ℝ`. -/
def prodRealOpenBasis : Set (Set (MobiusDisk × ℝ)) :=
  {W | ∃ (U : Set MobiusDisk) (r : ℝ),
    (U = univ ∨ ∃ s : ℝ, 0 < s ∧ U = Metric.ball (0 : MobiusDisk) s) ∧
    0 < r ∧ W = U ×ˢ Ioo (-r) r}

/-- Explicit unfolding of `MobiusDisk.prodRealOpenBasis`. -/
theorem prodRealOpenBasis_def :
    prodRealOpenBasis = {W | ∃ (U : Set MobiusDisk) (r : ℝ),
      (U = univ ∨ ∃ s : ℝ, 0 < s ∧ U = Metric.ball (0 : MobiusDisk) s) ∧
      0 < r ∧ W = U ×ˢ Ioo (-r) r} := by rfl

/-- Membership characterization for `MobiusDisk.prodRealOpenBasis`. -/
@[grind =]
theorem mem_prodRealOpenBasis_iff {W : Set (MobiusDisk × ℝ)} :
    W ∈ prodRealOpenBasis ↔ ∃ (U : Set MobiusDisk) (r : ℝ),
      (U = univ ∨ ∃ s : ℝ, 0 < s ∧ U = Metric.ball (0 : MobiusDisk) s) ∧
      0 < r ∧ W = U ×ˢ Ioo (-r) r := Iff.rfl

/-- Every member of `prodRealOpenBasis` is open in `MobiusDisk × ℝ`. -/
theorem isOpen_of_mem_prodRealOpenBasis {W : Set (MobiusDisk × ℝ)} (hW : W ∈ prodRealOpenBasis) :
    IsOpen W := by
  rcases hW with ⟨_, _, rfl | ⟨_, _, rfl⟩, _, rfl⟩
  · exact isOpen_univ.prod isOpen_Ioo
  · exact Metric.isOpen_ball.prod isOpen_Ioo

/-- `prodRealOpenBasis` is a gyration-invariant symmetric neighborhood base at `0` on
`MobiusDisk × ℝ`. -/
theorem isGyrInvariantSymmBasis_prodRealOpenBasis :
    AddGyrogroup.IsGyrInvariantSymmBasis (MobiusDisk × ℝ) prodRealOpenBasis := by
  refine ⟨Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [show (0 : MobiusDisk × ℝ) = ((0 : MobiusDisk), (0 : ℝ)) from rfl,
      nhds_prod_eq, Filter.mem_prod_iff] at hS
    obtain ⟨A, hA, B, hB, hAB⟩ := hS
    obtain ⟨s, hs, hsA⟩ := Metric.mem_nhds_iff.mp hA
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨Metric.ball 0 s ×ˢ Ioo (-r) r, ⟨Metric.ball 0 s, r, Or.inr ⟨s, hs, rfl⟩, hr, rfl⟩,
      (prod_mono hsA fun t ht ↦ hrB ?_).trans hAB⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr ht
  · rintro ⟨_, ⟨U, r, hU, hr, rfl⟩, hWS⟩
    have h0 : ((0 : MobiusDisk), (0 : ℝ)) ∈ U ×ˢ Ioo (-r) r := by
      rcases hU with rfl | ⟨s, hs, rfl⟩
      · exact ⟨mem_univ 0, by linarith, by linarith⟩
      · exact ⟨Metric.mem_ball_self hs, by linarith, by linarith⟩
    exact Filter.mem_of_superset
      ((isOpen_of_mem_prodRealOpenBasis ⟨U, r, hU, hr, rfl⟩).mem_nhds h0) hWS
  · rintro _ ⟨U, r, hU, _, rfl⟩; ext ⟨z, t⟩
    have hnegU : (-z ∈ U) ↔ (z ∈ U) := by
      rcases hU with rfl | ⟨s, _, rfl⟩
      · simp only [mem_univ]
      · rw [Metric.mem_ball, Metric.mem_ball, dist_eq, dist_eq, val_zero, dist_zero_right,
          dist_zero_right, val_neg, norm_neg]
    rw [Set.mem_neg, Prod.neg_mk, mem_prod, mem_prod, hnegU, mem_Ioo, mem_Ioo]
    exact ⟨fun ⟨hz, h1, h2⟩ ↦ ⟨hz, by linarith [h2], by linarith [h1]⟩,
      fun ⟨hz, h1, h2⟩ ↦ ⟨hz, by linarith [h2], by linarith [h1]⟩⟩
  · rintro _ ⟨U, r, hU, _, rfl⟩ ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; ext ⟨z, t⟩
    simp only [mem_image, Prod.exists, Prod.ext_iff, Prod.fst_gyr, Prod.snd_gyr,
      AddGroup.gyr_eq_refl, AddEquiv.refl_apply, mem_prod]
    refine ⟨fun ⟨u, _, ⟨hu, hv⟩, h1, h2⟩ ↦ ⟨?_, h2 ▸ hv⟩, fun ⟨hz, ht⟩ ↦
      ⟨(AddGyrogroup.gyr x₁ y₁).symm z, t, ⟨?_, ht⟩, AddEquiv.apply_symm_apply _ _, rfl⟩⟩
    · rcases hU with rfl | ⟨s, _, rfl⟩
      · exact mem_univ _
      · exact h1 ▸ by simpa only [Metric.mem_ball, dist_eq, val_zero, dist_zero_right,
          norm_gyr_apply] using hu
    · rcases hU with rfl | ⟨s, _, rfl⟩
      · exact mem_univ _
      · simpa only [Metric.mem_ball, dist_eq, val_zero, dist_zero_right,
          norm_gyr_symm_apply] using hz

/-- `mobiusDiskProdLeft = MobiusDisk × {0}` is an admissible $L$-subgyrogroup of `MobiusDisk × ℝ`
generated from `prodRealOpenBasis`. -/
theorem isAdmissibleFrom_mobiusDiskProdLeft :
    mobiusDiskProdLeft.IsAdmissibleFrom prodRealOpenBasis := by
  let U : ℕ → Set (MobiusDisk × ℝ) := fun n ↦ univ ×ˢ Ioo (-(1 / (3 : ℝ) ^ n)) (1 / (3 : ℝ) ^ n)
  have hr_pos : ∀ n : ℕ, 0 < (1 : ℝ) / (3 : ℝ) ^ n := fun n ↦
    div_pos one_pos (pow_pos (by norm_num) n)
  have hpow_ge : ∀ m : ℕ, (m : ℝ) + 1 ≤ (3 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.cast_succ]; linarith [show (0 : ℝ) < 3 ^ k by positivity]
  have hU_mem : ∀ n : ℕ, U n ∈ prodRealOpenBasis := fun n ↦
    ⟨univ, 1 / (3 : ℝ) ^ n, Or.inl rfl, hr_pos n, rfl⟩
  refine ⟨U, fun n ↦ ⟨hU_mem n, isOpen_of_mem_prodRealOpenBasis (hU_mem n),
    show ((0 : MobiusDisk), (0 : ℝ)) ∈ U n from ⟨mem_univ 0, by linarith [hr_pos n], hr_pos n⟩,
    isGyrInvariantSymmBasis_prodRealOpenBasis.2.1 (U n) (hU_mem n), ?_⟩, ?_⟩
  · rintro _ ⟨⟨_, a⟩, ⟨_, ha⟩, _, ⟨⟨_, b⟩, ⟨_, hb⟩, ⟨_, c⟩, ⟨_, hc⟩, rfl⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    simp only [Prod.snd_add, mem_Ioo] at ha hb hc ⊢
    have hpow : (3 : ℝ) * (1 / (3 : ℝ) ^ (n + 1)) = 1 / (3 : ℝ) ^ n := by rw [pow_succ]; ring
    constructor <;> linarith
  · ext ⟨z, t⟩
    simp only [SetLike.mem_coe, mem_mobiusDiskProdLeft, mem_iInter, U, mem_prod, mem_univ,
      true_and, mem_Ioo]
    refine ⟨fun ht n ↦ by subst ht; exact ⟨by linarith [hr_pos n], hr_pos n⟩, fun ht ↦ ?_⟩
    by_contra hne
    have habs_pos : 0 < |t| := abs_pos.mpr hne
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |t|)
    have hlt_inv : (1 : ℝ) / (3 : ℝ) ^ N ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (hpow_ge N)
    have hlt_N : 1 / ((N : ℝ) + 1) < |t| :=
      (div_lt_iff₀ (by positivity)).mpr (by
        linarith [(div_lt_iff₀ habs_pos).mp (by linarith : 1 / |t| < (N : ℝ) + 1),
          mul_comm ((N : ℝ) + 1) |t|])
    linarith [abs_lt.mpr (ht N)]

/-- **Non-metrizable non-associative strongly topological gyrogroup witness**:
`G := (ℝ → ZMod 2) × (MobiusDisk × ℝ)` is Hausdorff, strongly topological, non-associative, and
non-metrizable, with infinite locally compact metrizable $L$-subgyrogroup
`⊥.prod mobiusDiskProdLeft`. -/
theorem nonMetrizableStronglyTopologicalWitness :
    let G := (ℝ → ZMod 2) × (MobiusDisk × ℝ)
    let H : AddSubgyrogroup G := (⊥ : AddSubgyrogroup (ℝ → ZMod 2)).prod mobiusDiskProdLeft
    T2Space G ∧ AddGyrogroup.IsStronglyTopological G ∧
      (∃ x y z : G, (x + y) + z ≠ x + (y + z)) ∧
      ¬ FirstCountableTopology G ∧ ¬ TopologicalSpace.MetrizableSpace G ∧
      H.IsLSubgyrogroup ∧ IsClosed (H : Set G) ∧ Infinite H ∧
      LocallyCompactSpace H ∧ SecondCountableTopology H ∧ TopologicalSpace.MetrizableSpace H := by
  intro G H
  have hNonAssoc : ∃ x y z : G, (x + y) + z ≠ x + (y + z) :=
    let ⟨a, b, c, habc⟩ := not_add_assoc_prod_real
    ⟨(0, a), (0, b), (0, c), fun h ↦ habc (congrArg Prod.snd h)⟩
  have hNotFC : ¬ FirstCountableTopology G := fun _ ↦
    IsTopologicalAddGyrogroup.not_firstCountableTopology_real_pi_zmod_two <|
      IsEmbedding.firstCountableTopology <| IsEmbedding.of_comp
        (f := fun f : ℝ → ZMod 2 ↦ ((f, (0, 0)) : G))
        (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id
  have hH_closed : IsClosed (H : Set G) := by
    have hEq : (H : Set G) = {(0 : ℝ → ZMod 2)} ×ˢ (mobiusDiskProdLeft : Set (MobiusDisk × ℝ)) := by
      ext ⟨f, p⟩; change (f, p) ∈ (⊥ : AddSubgyrogroup (ℝ → ZMod 2)).prod mobiusDiskProdLeft ↔ _
      rw [AddSubgyrogroup.mem_prod, AddSubgyrogroup.mem_bot, mem_prod, mem_singleton_iff,
        SetLike.mem_coe]
    exact hEq ▸ isClosed_singleton.prod isClosed_mobiusDiskProdLeft
  let eH : H ≃ₜ MobiusDisk :=
    { toFun := fun q ↦ q.1.2.1
      invFun := fun z ↦ ⟨(0, (z, 0)), AddSubgyrogroup.mem_prod.mpr
        ⟨AddSubgyrogroup.mem_bot.mpr rfl, mem_mobiusDiskProdLeft.mpr rfl⟩⟩
      left_inv := fun ⟨⟨f, ⟨z, t⟩⟩, hq⟩ ↦ by
        rw [AddSubgyrogroup.mem_prod, AddSubgyrogroup.mem_bot, mem_mobiusDiskProdLeft] at hq
        rcases hq with ⟨rfl, rfl⟩; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).subtype_mk _ }
  exact ⟨inferInstance, inferInstance, hNonAssoc, hNotFC, fun _ ↦ hNotFC inferInstance,
    inferInstance, hH_closed, Infinite.of_injective eH.symm eH.symm.injective,
    eH.isOpenEmbedding.locallyCompactSpace, eH.secondCountableTopology,
    eH.isEmbedding.metrizableSpace⟩

end MobiusDisk

namespace AddGyrogroup

/-- Existence of a Hausdorff non-associative strongly topological additive gyrogroup admitting an
infinite closed locally compact metrizable admissible $L$-subgyrogroup. -/
theorem exists_infinite_isLSubgyrogroup_non_addGroup :
    ∃ (G : Type) (tG : TopologicalSpace G) (azG : AddZeroClass G) (negG : Neg G)
      (gG : @AddGyrogroup G azG negG) (𝒰 : Set (Set G))
      (H : @AddSubgyrogroup G azG negG gG), @T2Space G tG ∧
      @IsStronglyTopological G tG azG negG gG ∧
      (∃ x y z : G, (x + y) + z ≠ x + (y + z)) ∧
      @IsGyrInvariantSymmBasis G tG azG negG gG 𝒰 ∧
      @AddSubgyrogroup.IsAdmissibleFrom G tG azG negG gG 𝒰 H ∧
      @AddSubgyrogroup.IsLSubgyrogroup G azG negG gG H ∧
      @IsClosed G tG (H : Set G) ∧ Infinite H ∧
      @LocallyCompactSpace H (@instTopologicalSpaceSubtype G (· ∈ H) tG) ∧
      @TopologicalSpace.MetrizableSpace H (@instTopologicalSpaceSubtype G (· ∈ H) tG) :=
  ⟨MobiusDisk × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    MobiusDisk.prodRealOpenBasis, MobiusDisk.mobiusDiskProdLeft, inferInstance, inferInstance,
    MobiusDisk.not_add_assoc_prod_real, MobiusDisk.isGyrInvariantSymmBasis_prodRealOpenBasis,
    MobiusDisk.isAdmissibleFrom_mobiusDiskProdLeft, inferInstance,
    MobiusDisk.isClosed_mobiusDiskProdLeft, inferInstance,
    MobiusDisk.instLocallyCompactSpaceMobiusDiskProdLeft,
    MobiusDisk.metrizableSpace_mobiusDiskProdLeft⟩

/-- Open problem asking whether every Hausdorff strongly topological additive gyrogroup locally
belonging to a topological class `P` that is closed-hereditary and closed under locally finite
closed covers belongs globally to `P`. -/
def LocallyClosedUnionGlobalConjecture : Prop :=
  ∀ (P : (Z : Type u) → [TopologicalSpace Z] → Prop), TopologicalSpace.IsTopologicalProperty.{u} P →
    (∀ {X : Type u} [TopologicalSpace X] [T2Space X] (F : Set X), IsClosed F → P X → P F) →
    (∀ {X : Type u} [TopologicalSpace X] [T2Space X] {ι : Type u} (F : ι → Set X),
      (∀ i, IsClosed (F i)) → LocallyFinite F → (⋃ i, F i) = univ → (∀ i, P (F i)) → P X) →
    ∀ (G : Type u) [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
    [IsStronglyTopological G], (∀ x : G, ∃ N ∈ 𝓝 x, P N) → P G

theorem locallyClosedUnionGlobalConjecture_def :
    LocallyClosedUnionGlobalConjecture.{u} =
      (∀ (P : (Z : Type u) → [TopologicalSpace Z] → Prop),
        TopologicalSpace.IsTopologicalProperty.{u} P →
        (∀ {X : Type u} [TopologicalSpace X] [T2Space X] (F : Set X), IsClosed F → P X → P F) →
        (∀ {X : Type u} [TopologicalSpace X] [T2Space X] {ι : Type u} (F : ι → Set X),
          (∀ i, IsClosed (F i)) → LocallyFinite F → (⋃ i, F i) = univ → (∀ i, P (F i)) → P X) →
        ∀ (G : Type u) [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
        [IsStronglyTopological G], (∀ x : G, ∃ N ∈ 𝓝 x, P N) → P G) := by rfl

@[grind =]
theorem locallyClosedUnionGlobalConjecture_iff :
    LocallyClosedUnionGlobalConjecture.{u} ↔
      ∀ (P : (Z : Type u) → [TopologicalSpace Z] → Prop),
        TopologicalSpace.IsTopologicalProperty.{u} P →
        (∀ {X : Type u} [TopologicalSpace X] [T2Space X] (F : Set X), IsClosed F → P X → P F) →
        (∀ {X : Type u} [TopologicalSpace X] [T2Space X] {ι : Type u} (F : ι → Set X),
          (∀ i, IsClosed (F i)) → LocallyFinite F → (⋃ i, F i) = univ → (∀ i, P (F i)) → P X) →
        ∀ (G : Type u) [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
        [IsStronglyTopological G], (∀ x : G, ∃ N ∈ 𝓝 x, P N) → P G := by rfl

/-- Open problem asking whether the coset quotient `G / H` of a Hausdorff strongly topological
additive gyrogroup by an admissible subgyrogroup generated from a gyration-invariant symmetric
basis at `0` is always completely regular. -/
def AdmissibleQuotientCompletelyRegularConjecture : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
  [IsStronglyTopological G] (𝒰 : Set (Set G)), IsGyrInvariantSymmBasis G 𝒰 →
    ∀ (H : AddSubgyrogroup G) [H.IsLSubgyrogroup],
      H.IsAdmissibleFrom 𝒰 → CompletelyRegularSpace (AddSubgyrogroup.CosetQuotient H)

theorem admissibleQuotientCompletelyRegularConjecture_def :
    AdmissibleQuotientCompletelyRegularConjecture.{u} =
      (∀ (G : Type u) [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
      [IsStronglyTopological G] (𝒰 : Set (Set G)), IsGyrInvariantSymmBasis G 𝒰 →
        ∀ (H : AddSubgyrogroup G) [H.IsLSubgyrogroup], H.IsAdmissibleFrom 𝒰 →
          CompletelyRegularSpace (AddSubgyrogroup.CosetQuotient H)) := by rfl

@[grind =]
theorem admissibleQuotientCompletelyRegularConjecture_iff :
    AdmissibleQuotientCompletelyRegularConjecture.{u} ↔
      ∀ (G : Type u) [TopologicalSpace G] [T2Space G] [AddZeroClass G] [Neg G] [AddGyrogroup G]
      [IsStronglyTopological G] (𝒰 : Set (Set G)), IsGyrInvariantSymmBasis G 𝒰 →
        ∀ (H : AddSubgyrogroup G) [H.IsLSubgyrogroup], H.IsAdmissibleFrom 𝒰 →
          CompletelyRegularSpace (AddSubgyrogroup.CosetQuotient H) := by rfl

end AddGyrogroup

end PaperLib
