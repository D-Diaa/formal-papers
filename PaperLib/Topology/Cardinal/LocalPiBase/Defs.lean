module

public import PaperLib.Topology.Metrizable.PiBase
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Local $\pi$-Bases, Local $\pi$-Characters, Crowded Spaces, and Carlson's Inequality

This module introduces local $\pi$-bases at a point (`PaperLib.TopologicalSpace.IsLocalPiBaseAt`),
existence of decreasing local $\pi$-bases (`PaperLib.TopologicalSpace.HasDecreasingLocalPiBaseAt`,
`PaperLib.TopologicalSpace.HasDecreasingLocalPiBase`), the pointwise and global local
$\pi$-character invariants—ordinary $\pi\chi$, linked $\pi\chi_l$, centered $\pi\chi_c$, and
decreasing $\pi\chi_d$—non-isolated point sets (`PaperLib.TopologicalSpace.nonIsolatedPoints`) and
crowded spaces (`PaperLib.TopologicalSpace.IsCrowdedSpace`), invariance along open embeddings and
disjoint unions (`Sigma`), and Carlson's inequality $\pi\chi_c(X) \le 2^{\pi\chi(X)}$.

## Main definitions

- `PaperLib.TopologicalSpace.IsLocalPiBaseAt`,
  `PaperLib.TopologicalSpace.HasDecreasingLocalPiBaseAt`,
  `PaperLib.TopologicalSpace.HasDecreasingLocalPiBase`: local $\pi$-bases and existence of
  inclusion-chain local $\pi$-bases.
- `PaperLib.TopologicalSpace.piCharacterAt`, `PaperLib.TopologicalSpace.linkedPiCharacterAt`,
  `PaperLib.TopologicalSpace.centeredPiCharacterAt`,
  `PaperLib.TopologicalSpace.decreasingPiCharacterAt`,
  `PaperLib.TopologicalSpace.piCharacter`, `PaperLib.TopologicalSpace.linkedPiCharacter`,
  `PaperLib.TopologicalSpace.centeredPiCharacter`,
  `PaperLib.TopologicalSpace.decreasingPiCharacter`: pointwise and global $\pi$-character
  invariants with explicit `BddBelow`, `Nonempty`, and `BddAbove` guards.
- `PaperLib.TopologicalSpace.nonIsolatedPoints`, `PaperLib.TopologicalSpace.IsCrowdedSpace`,
  `PaperLib.TopologicalSpace.nonIsolatedPointsSigmaEquiv`: non-isolated points and crowded spaces.

## Main results

- `PaperLib.TopologicalSpace.piCharacterAt_eq_aleph0_of_isOpen_singleton`: exact evaluation
  $\aleph_0$ at isolated points.
- `PaperLib.Topology.IsOpenEmbedding.piCharacterAt_eq`,
  `PaperLib.Topology.IsOpenEmbedding.linkedPiCharacterAt_eq`,
  `PaperLib.Topology.IsOpenEmbedding.centeredPiCharacterAt_eq`,
  `PaperLib.Topology.IsOpenEmbedding.hasDecreasingLocalPiBaseAt_iff`,
  `PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq`,
  `PaperLib.Topology.IsOpenEmbedding.exists_rLinked_localPiBaseAt_iff`,
  `PaperLib.TopologicalSpace.piCharacter_sigma`,
  `PaperLib.TopologicalSpace.linkedPiCharacter_sigma`,
  `PaperLib.TopologicalSpace.centeredPiCharacter_sigma`,
  `PaperLib.TopologicalSpace.decreasingPiCharacter_sigma`,
  `PaperLib.TopologicalSpace.instZeroDimensionalSpaceSigma`: open-embedding and `Sigma`
  disjoint-union invariance.
- `PaperLib.TopologicalSpace.centeredPiCharacterAt_le_two_pow`,
  `PaperLib.TopologicalSpace.centeredPiCharacter_le_two_pow`: Carlson's inequality
  $\pi\chi_c(p, X) \le 2^{\pi\chi(p, X)}$ and $\pi\chi_c(X) \le 2^{\pi\chi(X)}$.
- `PaperLib.TopologicalSpace.piCharacterAt_real`,
  `PaperLib.TopologicalSpace.isCrowdedSpace_real`,
  `PaperLib.TopologicalSpace.not_isCrowdedSpace_nat`,
  `PaperLib.TopologicalSpace.nonIsolatedPoints_discrete`: evaluations on $\mathbb{R}$, $\mathbb{N}$,
  and discrete spaces.

## References

- N. Bourbaki, *General Topology*, Springer, 1989, doi:10.1007/978-3-642-61703-4.
- R. Hodel, *Cardinal Functions I*, Handbook of Set-Theoretic Topology, North-Holland, 1984,
  doi:10.1016/b978-0-444-86580-9.50004-5.
- A. V. Arhangel'skii, W. Just, E. A. Rezniczenko, and P. J. Szeptycki, *Sharp bases and weakly
  uniform bases versus point-countable bases*, Topology Appl. **100** (2000), 39–46,
  doi:10.1016/s0166-8641(98)00136-9.
-/

public section

open Cardinal Set Topology

universe u

namespace PaperLib

namespace TopologicalSpace

open _root_.TopologicalSpace (IsPiBase isPiBase_setOf_isOpen_and_nonempty)

section LocalPiBaseDefs

variable {X : Type u} [TopologicalSpace X]

/-- A family $\mathcal{B} \subseteq \mathcal{P}(X)$ is a *local $\pi$-base* at $p \in X$ if every
member of $\mathcal{B}$ is nonempty and open, and every neighborhood of $p$ contains some member of
$\mathcal{B}$. -/
def IsLocalPiBaseAt (p : X) (ℬ : Set (Set X)) : Prop :=
  (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ ∀ U ∈ 𝓝 p, ∃ B ∈ ℬ, B ⊆ U

/-- Definitional unfolding of `PaperLib.TopologicalSpace.IsLocalPiBaseAt`. -/
lemma isLocalPiBaseAt_def (p : X) (ℬ : Set (Set X)) :
    IsLocalPiBaseAt p ℬ =
      ((∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ ∀ U ∈ 𝓝 p, ∃ B ∈ ℬ, B ⊆ U) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.TopologicalSpace.IsLocalPiBaseAt`. -/
@[grind =]
lemma isLocalPiBaseAt_iff {p : X} {ℬ : Set (Set X)} :
    IsLocalPiBaseAt p ℬ ↔ (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ ∀ U ∈ 𝓝 p, ∃ B ∈ ℬ, B ⊆ U :=
  Iff.rfl

/-- Open-neighborhood characterization of `PaperLib.TopologicalSpace.IsLocalPiBaseAt`. -/
theorem isLocalPiBaseAt_iff_open {p : X} {ℬ : Set (Set X)} :
    IsLocalPiBaseAt p ℬ ↔
      (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ ∀ U : Set X, IsOpen U → p ∈ U → ∃ B ∈ ℬ, B ⊆ U := by
  refine and_congr_right fun _ ↦ ⟨fun h U hUo hpU ↦ h U (hUo.mem_nhds hpU), fun h U hU ↦ ?_⟩
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  obtain ⟨B, hB, hBV⟩ := h V hVo hpV
  exact ⟨B, hB, hBV.trans hVU⟩

/-- Every member of a local $\pi$-base is open. -/
lemma IsLocalPiBaseAt.isOpen {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    {B : Set X} (hB : B ∈ ℬ) : IsOpen B :=
  (hℬ.1 B hB).1

/-- Every member of a local $\pi$-base is nonempty. -/
lemma IsLocalPiBaseAt.nonempty {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    {B : Set X} (hB : B ∈ ℬ) : B.Nonempty :=
  (hℬ.1 B hB).2

/-- Every neighborhood of $p$ contains a member of any local $\pi$-base at $p$. -/
lemma IsLocalPiBaseAt.exists_subset {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    {U : Set X} (hU : U ∈ 𝓝 p) : ∃ B ∈ ℬ, B ⊆ U :=
  hℬ.2 U hU

/-- Every local $\pi$-base at a point $p$ is nonempty. -/
lemma IsLocalPiBaseAt.mem_nonempty {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ) :
    ℬ.Nonempty :=
  let ⟨B, hB, _⟩ := hℬ.2 Set.univ Filter.univ_mem
  ⟨B, hB⟩

/-- Upward monotonicity of `IsLocalPiBaseAt` when adding open nonempty sets. -/
lemma IsLocalPiBaseAt.mono {p : X} {ℬ₁ ℬ₂ : Set (Set X)} (hℬ₁ : IsLocalPiBaseAt p ℬ₁)
    (hsub : ℬ₁ ⊆ ℬ₂) (hopen : ∀ B ∈ ℬ₂, IsOpen B ∧ B.Nonempty) : IsLocalPiBaseAt p ℬ₂ :=
  ⟨hopen, fun U hU ↦ let ⟨B, hB, hBU⟩ := hℬ₁.2 U hU; ⟨B, hsub hB, hBU⟩⟩

/-- Every global $\pi$-base is a local $\pi$-base at every point. -/
lemma IsPiBase.isLocalPiBaseAt {ℬ : Set (Set X)} (hℬ : IsPiBase ℬ) (p : X) :
    IsLocalPiBaseAt p ℬ := by
  rw [isLocalPiBaseAt_iff_open]
  exact ⟨hℬ.1, fun U hUo hpU ↦ hℬ.2 U hUo ⟨p, hpU⟩⟩

/-- The family of all nonempty open subsets of $X$ is a local $\pi$-base at every point $p$. -/
lemma isLocalPiBaseAt_open_nonempty (p : X) :
    IsLocalPiBaseAt p {U : Set X | IsOpen U ∧ U.Nonempty} :=
  IsPiBase.isLocalPiBaseAt isPiBase_setOf_isOpen_and_nonempty p

/-- A point $p \in X$ admits a *decreasing local $\pi$-base* if there exists an inclusion-chain
local $\pi$-base at $p$. -/
def HasDecreasingLocalPiBaseAt (p : X) : Prop :=
  ∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ

/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasDecreasingLocalPiBaseAt`. -/
lemma hasDecreasingLocalPiBaseAt_def (p : X) :
    HasDecreasingLocalPiBaseAt p =
      (∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.TopologicalSpace.HasDecreasingLocalPiBaseAt`. -/
@[grind =]
lemma hasDecreasingLocalPiBaseAt_iff {p : X} :
    HasDecreasingLocalPiBaseAt p ↔
      ∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ :=
  Iff.rfl

variable (X) in
/-- A space $X$ *everywhere admits decreasing local $\pi$-bases* if every point $p \in X$ admits a
decreasing local $\pi$-base. -/
def HasDecreasingLocalPiBase : Prop :=
  ∀ p : X, HasDecreasingLocalPiBaseAt p

variable (X) in
/-- Definitional unfolding of `PaperLib.TopologicalSpace.HasDecreasingLocalPiBase`. -/
lemma hasDecreasingLocalPiBase_def :
    HasDecreasingLocalPiBase X = (∀ p : X, HasDecreasingLocalPiBaseAt p) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.TopologicalSpace.HasDecreasingLocalPiBase`. -/
@[grind =]
lemma hasDecreasingLocalPiBase_iff :
    HasDecreasingLocalPiBase X ↔ ∀ p : X, HasDecreasingLocalPiBaseAt p :=
  Iff.rfl

/-- The *local $\pi$-character* $\pi\chi(p, X)$ at $p \in X$: the least infinite cardinality of a
local $\pi$-base at $p$. -/
noncomputable def piCharacterAt (p : X) : Cardinal.{u} :=
  sInf {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.piCharacterAt`. -/
lemma piCharacterAt_def (p : X) :
    piCharacterAt p =
      sInf {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ)} := by
  rfl

/-- The *linked local $\pi$-character* $\pi\chi_l(p, X)$ at $p \in X$: the least infinite
cardinality of a linked local $\pi$-base at $p$. -/
noncomputable def linkedPiCharacterAt (p : X) : Cardinal.{u} :=
  sInf {max Cardinal.aleph0 #ℬ |
    (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.linkedPiCharacterAt`. -/
lemma linkedPiCharacterAt_def (p : X) :
    linkedPiCharacterAt p = sInf {max Cardinal.aleph0 #ℬ |
      (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty)} := by
  rfl

/-- The *centered local $\pi$-character* $\pi\chi_c(p, X)$ at $p \in X$: the least infinite
cardinality of a centered local $\pi$-base at $p$. -/
noncomputable def centeredPiCharacterAt (p : X) : Cardinal.{u} :=
  sInf {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧
    ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.centeredPiCharacterAt`. -/
lemma centeredPiCharacterAt_def (p : X) :
    centeredPiCharacterAt p = sInf {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ :
      IsLocalPiBaseAt p ℬ ∧
        ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty)} := by
  rfl

/-- The *decreasing local $\pi$-character* $\pi\chi_d(p, X)$ at $p \in X$: the least infinite
cardinality of an inclusion-chain local $\pi$-base at $p$. -/
noncomputable def decreasingPiCharacterAt (p : X) : Cardinal.{u} :=
  sInf {max Cardinal.aleph0 #ℬ |
    (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ)}

/-- Definitional unfolding of `PaperLib.TopologicalSpace.decreasingPiCharacterAt`. -/
lemma decreasingPiCharacterAt_def (p : X) :
    decreasingPiCharacterAt p = sInf {max Cardinal.aleph0 #ℬ |
      (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ)} := by
  rfl

/-- The family `{U : Set X | IsOpen U ∧ p ∈ U}` is a centered local $\pi$-base at $p$. -/
private lemma isCentered_openNhds (p : X) :
    IsLocalPiBaseAt p {U : Set X | IsOpen U ∧ p ∈ U} ∧
      ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ {U : Set X | IsOpen U ∧ p ∈ U} →
        F.Nonempty → (⋂ B ∈ F, B).Nonempty := by
  refine ⟨⟨fun U hU ↦ ⟨hU.1, ⟨p, hU.2⟩⟩, ?_⟩, fun F hF _ ↦ ⟨p, Set.mem_iInter₂.mpr fun B hB ↦
    (hF hB).2⟩⟩
  intro U hU
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  exact ⟨V, ⟨hVo, hpV⟩, hVU⟩

lemma bddBelow_piCharacterAt_set (p : X) :
    BddBelow {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ)} :=
  OrderBot.bddBelow _

lemma nonempty_piCharacterAt_set (p : X) :
    {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ)}.Nonempty :=
  ⟨_, _, (isCentered_openNhds p).1, rfl⟩

lemma bddBelow_linkedPiCharacterAt_set (p : X) :
    BddBelow {max Cardinal.aleph0 #ℬ |
      (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty)} :=
  OrderBot.bddBelow _

lemma nonempty_linkedPiCharacterAt_set (p : X) :
    {max Cardinal.aleph0 #ℬ |
      (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty)}.Nonempty :=
  ⟨_, _, ⟨(isCentered_openNhds p).1, fun _ hA _ hB ↦ ⟨p, hA.2, hB.2⟩⟩, rfl⟩

lemma bddBelow_centeredPiCharacterAt_set (p : X) :
    BddBelow {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧
      ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty)} :=
  OrderBot.bddBelow _

lemma nonempty_centeredPiCharacterAt_set (p : X) :
    {max Cardinal.aleph0 #ℬ | (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧
      ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty →
        (⋂ B ∈ F, B).Nonempty)}.Nonempty :=
  ⟨_, _, isCentered_openNhds p, rfl⟩

lemma bddBelow_decreasingPiCharacterAt_set (p : X) :
    BddBelow {max Cardinal.aleph0 #ℬ |
      (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ)} :=
  OrderBot.bddBelow _

lemma nonempty_decreasingPiCharacterAt_set {p : X} (hp : HasDecreasingLocalPiBaseAt p) :
    {max Cardinal.aleph0 #ℬ |
      (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ)}.Nonempty :=
  let ⟨ℬ, hℬ⟩ := hp
  ⟨_, ℬ, hℬ, rfl⟩

/-- Every pointwise ordinary local $\pi$-character is at least $\aleph_0$. -/
lemma aleph0_le_piCharacterAt (p : X) : Cardinal.aleph0 ≤ piCharacterAt p :=
  le_csInf (nonempty_piCharacterAt_set p) fun _ ⟨_, _, h⟩ ↦ h ▸ le_max_left _ _

/-- Every pointwise linked local $\pi$-character is at least $\aleph_0$. -/
lemma aleph0_le_linkedPiCharacterAt (p : X) : Cardinal.aleph0 ≤ linkedPiCharacterAt p :=
  le_csInf (nonempty_linkedPiCharacterAt_set p) fun _ ⟨_, _, h⟩ ↦ h ▸ le_max_left _ _

/-- Every pointwise centered local $\pi$-character is at least $\aleph_0$. -/
lemma aleph0_le_centeredPiCharacterAt (p : X) : Cardinal.aleph0 ≤ centeredPiCharacterAt p :=
  le_csInf (nonempty_centeredPiCharacterAt_set p) fun _ ⟨_, _, h⟩ ↦ h ▸ le_max_left _ _

/-- Every pointwise decreasing local $\pi$-character (when defined) is at least $\aleph_0$. -/
lemma aleph0_le_decreasingPiCharacterAt {p : X} (hp : HasDecreasingLocalPiBaseAt p) :
    Cardinal.aleph0 ≤ decreasingPiCharacterAt p :=
  le_csInf (nonempty_decreasingPiCharacterAt_set hp) fun _ ⟨_, _, h⟩ ↦ h ▸ le_max_left _ _

lemma piCharacterAt_le_of_isLocalPiBaseAt {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ) :
    piCharacterAt p ≤ max Cardinal.aleph0 #ℬ :=
  csInf_le (bddBelow_piCharacterAt_set p) ⟨ℬ, hℬ, rfl⟩

lemma piCharacterAt_le_card {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hcard : #ℬ ≤ κ) :
    piCharacterAt p ≤ κ :=
  (piCharacterAt_le_of_isLocalPiBaseAt hℬ).trans (max_le hκ hcard)

lemma linkedPiCharacterAt_le_of_isLocalPiBaseAt {p : X} {ℬ : Set (Set X)}
    (hℬ : IsLocalPiBaseAt p ℬ) (hlink : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty) :
    linkedPiCharacterAt p ≤ max Cardinal.aleph0 #ℬ :=
  csInf_le (bddBelow_linkedPiCharacterAt_set p) ⟨ℬ, ⟨hℬ, hlink⟩, rfl⟩

lemma linkedPiCharacterAt_le_card {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    (hlink : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hcard : #ℬ ≤ κ) :
    linkedPiCharacterAt p ≤ κ :=
  (linkedPiCharacterAt_le_of_isLocalPiBaseAt hℬ hlink).trans (max_le hκ hcard)

lemma centeredPiCharacterAt_le_of_isLocalPiBaseAt {p : X} {ℬ : Set (Set X)}
    (hℬ : IsLocalPiBaseAt p ℬ)
    (hcent : ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty) :
    centeredPiCharacterAt p ≤ max Cardinal.aleph0 #ℬ :=
  csInf_le (bddBelow_centeredPiCharacterAt_set p) ⟨ℬ, ⟨hℬ, hcent⟩, rfl⟩

lemma centeredPiCharacterAt_le_card {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    (hcent : ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty)
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) (hcard : #ℬ ≤ κ) :
    centeredPiCharacterAt p ≤ κ :=
  (centeredPiCharacterAt_le_of_isLocalPiBaseAt hℬ hcent).trans (max_le hκ hcard)

lemma decreasingPiCharacterAt_le_of_isLocalPiBaseAt {p : X} {ℬ : Set (Set X)}
    (hℬ : IsLocalPiBaseAt p ℬ) (hchain : IsChain (· ⊆ ·) ℬ) :
    decreasingPiCharacterAt p ≤ max Cardinal.aleph0 #ℬ :=
  csInf_le (bddBelow_decreasingPiCharacterAt_set p) ⟨ℬ, ⟨hℬ, hchain⟩, rfl⟩

lemma decreasingPiCharacterAt_le_card {p : X} {ℬ : Set (Set X)} (hℬ : IsLocalPiBaseAt p ℬ)
    (hchain : IsChain (· ⊆ ·) ℬ) {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hcard : #ℬ ≤ κ) : decreasingPiCharacterAt p ≤ κ :=
  (decreasingPiCharacterAt_le_of_isLocalPiBaseAt hℬ hchain).trans (max_le hκ hcard)

lemma exists_isLocalPiBaseAt_piCharacterAt (p : X) :
    ∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧ max Cardinal.aleph0 #ℬ = piCharacterAt p := by
  obtain ⟨ℬ, hℬ, hcard⟩ := csInf_mem (nonempty_piCharacterAt_set p)
  exact ⟨ℬ, hℬ, hcard⟩

lemma exists_isLocalPiBaseAt_linkedPiCharacterAt (p : X) :
    ∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧ (∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty) ∧
      max Cardinal.aleph0 #ℬ = linkedPiCharacterAt p := by
  obtain ⟨ℬ, h, hcard⟩ := csInf_mem (nonempty_linkedPiCharacterAt_set p)
  exact ⟨ℬ, h.1, h.2, hcard⟩

lemma exists_isLocalPiBaseAt_centeredPiCharacterAt (p : X) :
    ∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧
      (∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty) ∧
      max Cardinal.aleph0 #ℬ = centeredPiCharacterAt p := by
  obtain ⟨ℬ, h, hcard⟩ := csInf_mem (nonempty_centeredPiCharacterAt_set p)
  exact ⟨ℬ, h.1, h.2, hcard⟩

lemma exists_isLocalPiBaseAt_decreasingPiCharacterAt {p : X}
    (hp : HasDecreasingLocalPiBaseAt p) :
    ∃ ℬ : Set (Set X), IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ ∧
      max Cardinal.aleph0 #ℬ = decreasingPiCharacterAt p := by
  obtain ⟨ℬ, h, hcard⟩ := csInf_mem (nonempty_decreasingPiCharacterAt_set hp)
  exact ⟨ℬ, h.1, h.2, hcard⟩

/-- At every point $p \in X$, $\pi\chi(p, X) \le \pi\chi_l(p, X)$. -/
theorem piCharacterAt_le_linkedPiCharacterAt (p : X) :
    piCharacterAt p ≤ linkedPiCharacterAt p :=
  let ⟨_, hℬ, _, hcard⟩ := exists_isLocalPiBaseAt_linkedPiCharacterAt p
  hcard ▸ piCharacterAt_le_of_isLocalPiBaseAt hℬ

/-- At every point $p \in X$, $\pi\chi_l(p, X) \le \pi\chi_c(p, X)$. -/
theorem linkedPiCharacterAt_le_centeredPiCharacterAt (p : X) :
    linkedPiCharacterAt p ≤ centeredPiCharacterAt p := by
  classical
  obtain ⟨ℬ, hℬ, hcent, hcard⟩ := exists_isLocalPiBaseAt_centeredPiCharacterAt p
  rw [← hcard]
  refine linkedPiCharacterAt_le_of_isLocalPiBaseAt hℬ fun A hA B hB ↦ ?_
  have hsub : (({A, B} : Finset (Set X)) : Set (Set X)) ⊆ ℬ := by
    intro U hU
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hU
    rcases hU with rfl | rfl <;> assumption
  simpa [inter_comm] using hcent {A, B} hsub ⟨A, Finset.mem_insert_self A _⟩

/-- Every finite nonempty chain of sets has a minimum element under inclusion. -/
private lemma exists_min_mem_of_isChain {α : Type*} {ℬ : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) ℬ) {F : Finset (Set α)} (hF : (F : Set (Set α)) ⊆ ℬ)
    (hFne : F.Nonempty) : ∃ M ∈ F, ∀ Y ∈ F, M ⊆ Y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hFne)
  | insert A G _ ih =>
    by_cases hG : G.Nonempty
    · obtain ⟨M, hMG, hMmin⟩ := ih (fun Y hY ↦ hF (Finset.mem_insert_of_mem hY)) hG
      have hAℬ : A ∈ ℬ := hF (Finset.mem_insert_self A G)
      have hMℬ : M ∈ ℬ := hF (Finset.mem_insert_of_mem hMG)
      by_cases hEq : A = M
      · refine ⟨A, Finset.mem_insert_self A G, fun Y hY ↦ ?_⟩
        rcases Finset.mem_insert.mp hY with rfl | hYG
        · exact Subset.rfl
        · exact hEq ▸ hMmin Y hYG
      · rcases hchain hAℬ hMℬ hEq with hAM | hMA
        · refine ⟨A, Finset.mem_insert_self A G, fun Y hY ↦ ?_⟩
          rcases Finset.mem_insert.mp hY with rfl | hYG
          · exact Subset.rfl
          · exact hAM.trans (hMmin Y hYG)
        · refine ⟨M, Finset.mem_insert_of_mem hMG, fun Y hY ↦ ?_⟩
          rcases Finset.mem_insert.mp hY with rfl | hYG
          · exact hMA
          · exact hMmin Y hYG
    · rw [Finset.not_nonempty_iff_eq_empty.mp hG]
      exact ⟨A, Finset.mem_insert_self A ∅, fun Y hY ↦ by
        rw [Finset.mem_singleton.mp hY]⟩

/-- At every point $p \in X$ admitting a decreasing local $\pi$-base,
$\pi\chi_c(p, X) \le \pi\chi_d(p, X)$. -/
theorem centeredPiCharacterAt_le_decreasingPiCharacterAt {p : X}
    (hp : HasDecreasingLocalPiBaseAt p) :
    centeredPiCharacterAt p ≤ decreasingPiCharacterAt p := by
  obtain ⟨ℬ, hℬ, hchain, hcard⟩ := exists_isLocalPiBaseAt_decreasingPiCharacterAt hp
  rw [← hcard]
  refine centeredPiCharacterAt_le_of_isLocalPiBaseAt hℬ fun F hF hFne ↦ ?_
  obtain ⟨M, hMF, hMsub⟩ := exists_min_mem_of_isChain hchain hF hFne
  refine (hℬ.nonempty (hF hMF)).mono fun x hx ↦ ?_
  exact Set.mem_iInter₂.mpr fun Y hYF ↦ hMsub Y hYF hx

variable (X) in
/-- The global *local $\pi$-character* $\pi\chi(X) = \sup_{p \in X} \pi\chi(p, X)$. -/
noncomputable def piCharacter : Cardinal.{u} :=
  ⨆ p : X, piCharacterAt p

variable (X) in
/-- Definitional unfolding of `PaperLib.TopologicalSpace.piCharacter`. -/
lemma piCharacter_def : piCharacter X = ⨆ p : X, piCharacterAt p := by
  rfl

variable (X) in
/-- The global *linked local $\pi$-character* $\pi\chi_l(X) = \sup_{p \in X} \pi\chi_l(p, X)$. -/
noncomputable def linkedPiCharacter : Cardinal.{u} :=
  ⨆ p : X, linkedPiCharacterAt p

variable (X) in
/-- Definitional unfolding of `PaperLib.TopologicalSpace.linkedPiCharacter`. -/
lemma linkedPiCharacter_def : linkedPiCharacter X = ⨆ p : X, linkedPiCharacterAt p := by
  rfl

variable (X) in
/-- The global *centered local $\pi$-character*
$\pi\chi_c(X) = \sup_{p \in X} \pi\chi_c(p, X)$. -/
noncomputable def centeredPiCharacter : Cardinal.{u} :=
  ⨆ p : X, centeredPiCharacterAt p

variable (X) in
/-- Definitional unfolding of `PaperLib.TopologicalSpace.centeredPiCharacter`. -/
lemma centeredPiCharacter_def : centeredPiCharacter X = ⨆ p : X, centeredPiCharacterAt p := by
  rfl

variable (X) in
/-- The global *decreasing local $\pi$-character*
$\pi\chi_d(X) = \sup_{p \in X} \pi\chi_d(p, X)$ (used when `HasDecreasingLocalPiBase X`). -/
noncomputable def decreasingPiCharacter : Cardinal.{u} :=
  ⨆ p : X, decreasingPiCharacterAt p

variable (X) in
/-- Definitional unfolding of `PaperLib.TopologicalSpace.decreasingPiCharacter`. -/
lemma decreasingPiCharacter_def : decreasingPiCharacter X = ⨆ p : X, decreasingPiCharacterAt p := by
  rfl

lemma piCharacterAt_le_max_aleph0_mk_set (p : X) :
    piCharacterAt p ≤ max Cardinal.aleph0 #(Set X) :=
  (piCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_open_nonempty p)).trans
    (max_le (le_max_left _ _) ((mk_set_le _).trans (le_max_right _ _)))

lemma linkedPiCharacterAt_le_max_aleph0_mk_set (p : X) :
    linkedPiCharacterAt p ≤ max Cardinal.aleph0 #(Set X) :=
  (linkedPiCharacterAt_le_of_isLocalPiBaseAt (isCentered_openNhds p).1
    fun _ hA _ hB ↦ ⟨p, hA.2, hB.2⟩).trans
    (max_le (le_max_left _ _) ((mk_set_le _).trans (le_max_right _ _)))

lemma centeredPiCharacterAt_le_max_aleph0_mk_set (p : X) :
    centeredPiCharacterAt p ≤ max Cardinal.aleph0 #(Set X) :=
  (centeredPiCharacterAt_le_of_isLocalPiBaseAt (isCentered_openNhds p).1
    (isCentered_openNhds p).2).trans
    (max_le (le_max_left _ _) ((mk_set_le _).trans (le_max_right _ _)))

lemma decreasingPiCharacterAt_le_max_aleph0_mk_set (p : X) :
    decreasingPiCharacterAt p ≤ max Cardinal.aleph0 #(Set X) := by
  by_cases hp : HasDecreasingLocalPiBaseAt p
  · obtain ⟨ℬ, hℬ, hchain⟩ := hp
    exact (decreasingPiCharacterAt_le_of_isLocalPiBaseAt hℬ hchain).trans
      (max_le (le_max_left _ _) ((mk_set_le _).trans (le_max_right _ _)))
  · have hEmpty : {max Cardinal.aleph0 #ℬ |
        (ℬ : Set (Set X)) (_ : IsLocalPiBaseAt p ℬ ∧ IsChain (· ⊆ ·) ℬ)} = ∅ := by
      ext κ
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨ℬ, hℬ, -⟩
      exact hp ⟨ℬ, hℬ⟩
    rw [decreasingPiCharacterAt_def, hEmpty, Cardinal.sInf_empty]
    exact bot_le

variable (X) in
lemma bddAbove_range_piCharacterAt : BddAbove (Set.range (piCharacterAt (X := X))) :=
  ⟨max Cardinal.aleph0 #(Set X), by
    rintro _ ⟨p, rfl⟩; exact piCharacterAt_le_max_aleph0_mk_set p⟩

variable (X) in
lemma bddAbove_range_linkedPiCharacterAt :
    BddAbove (Set.range (linkedPiCharacterAt (X := X))) :=
  ⟨max Cardinal.aleph0 #(Set X), by
    rintro _ ⟨p, rfl⟩; exact linkedPiCharacterAt_le_max_aleph0_mk_set p⟩

variable (X) in
lemma bddAbove_range_centeredPiCharacterAt :
    BddAbove (Set.range (centeredPiCharacterAt (X := X))) :=
  ⟨max Cardinal.aleph0 #(Set X), by
    rintro _ ⟨p, rfl⟩; exact centeredPiCharacterAt_le_max_aleph0_mk_set p⟩

variable (X) in
lemma bddAbove_range_decreasingPiCharacterAt :
    BddAbove (Set.range (decreasingPiCharacterAt (X := X))) :=
  ⟨max Cardinal.aleph0 #(Set X), by
    rintro _ ⟨p, rfl⟩; exact decreasingPiCharacterAt_le_max_aleph0_mk_set p⟩

lemma piCharacterAt_le_piCharacter (p : X) : piCharacterAt p ≤ piCharacter X :=
  le_ciSup (bddAbove_range_piCharacterAt X) p

lemma linkedPiCharacterAt_le_linkedPiCharacter (p : X) :
    linkedPiCharacterAt p ≤ linkedPiCharacter X :=
  le_ciSup (bddAbove_range_linkedPiCharacterAt X) p

lemma centeredPiCharacterAt_le_centeredPiCharacter (p : X) :
    centeredPiCharacterAt p ≤ centeredPiCharacter X :=
  le_ciSup (bddAbove_range_centeredPiCharacterAt X) p

lemma decreasingPiCharacterAt_le_decreasingPiCharacter (p : X) :
    decreasingPiCharacterAt p ≤ decreasingPiCharacter X :=
  le_ciSup (bddAbove_range_decreasingPiCharacterAt X) p

variable (X) in
/-- Globally, $\pi\chi(X) \le \pi\chi_l(X)$. -/
theorem piCharacter_le_linkedPiCharacter :
    piCharacter X ≤ linkedPiCharacter X :=
  ciSup_le' fun p ↦
    (piCharacterAt_le_linkedPiCharacterAt p).trans (linkedPiCharacterAt_le_linkedPiCharacter p)

variable (X) in
/-- Globally, $\pi\chi_l(X) \le \pi\chi_c(X)$. -/
theorem linkedPiCharacter_le_centeredPiCharacter :
    linkedPiCharacter X ≤ centeredPiCharacter X :=
  ciSup_le' fun p ↦
    (linkedPiCharacterAt_le_centeredPiCharacterAt p).trans
      (centeredPiCharacterAt_le_centeredPiCharacter p)

variable (X) in
/-- Whenever every point of $X$ admits a decreasing local $\pi$-base,
$\pi\chi_c(X) \le \pi\chi_d(X)$. -/
theorem centeredPiCharacter_le_decreasingPiCharacter
    (hdec : HasDecreasingLocalPiBase X) :
    centeredPiCharacter X ≤ decreasingPiCharacter X :=
  ciSup_le' fun p ↦
    (centeredPiCharacterAt_le_decreasingPiCharacterAt (hdec p)).trans
      (decreasingPiCharacterAt_le_decreasingPiCharacter p)

end LocalPiBaseDefs

section IsolatedAndCrowded

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The set of non-isolated points of a topological space $X$. -/
def nonIsolatedPoints : Set X :=
  {p : X | ¬ IsOpen ({p} : Set X)}

lemma nonIsolatedPoints_def : nonIsolatedPoints X = {p : X | ¬ IsOpen ({p} : Set X)} := by
  rfl

@[simp, grind =]
lemma mem_nonIsolatedPoints_iff {p : X} : p ∈ nonIsolatedPoints X ↔ ¬ IsOpen ({p} : Set X) :=
  Iff.rfl

variable (X) in
/-- A topological space $X$ is *crowded* (dense-in-itself) if it has no isolated points. -/
def IsCrowdedSpace : Prop :=
  ∀ p : X, ¬ IsOpen ({p} : Set X)

lemma isCrowdedSpace_def : IsCrowdedSpace X = (∀ p : X, ¬ IsOpen ({p} : Set X)) := by
  rfl

@[grind =]
lemma isCrowdedSpace_iff : IsCrowdedSpace X ↔ ∀ p : X, ¬ IsOpen ({p} : Set X) :=
  Iff.rfl

lemma isCrowdedSpace_iff_nonIsolatedPoints_eq_univ :
    IsCrowdedSpace X ↔ nonIsolatedPoints X = Set.univ := by
  simp [IsCrowdedSpace, nonIsolatedPoints, Set.eq_univ_iff_forall]

/-- Having a unique non-isolated point (`#(nonIsolatedPoints X) = 1`) is equivalent to `∃!` for
non-isolated points. -/
theorem card_nonIsolatedPoints_eq_one_iff :
    #(nonIsolatedPoints X) = 1 ↔ ∃! p : X, ¬ IsOpen ({p} : Set X) := by
  constructor
  · intro h
    have h1 : #(nonIsolatedPoints X) = 1 := h
    have hne : (nonIsolatedPoints X).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff]
      simp [h1]
    obtain ⟨p, hp⟩ := hne
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    have hsub : Subsingleton (nonIsolatedPoints X) := by
      rw [← Cardinal.le_one_iff_subsingleton]
      exact h1.le
    exact congrArg Subtype.val (Subsingleton.elim ⟨q, hq⟩ ⟨p, hp⟩)
  · rintro ⟨p, hp, huniq⟩
    have hne : Nonempty (nonIsolatedPoints X) := ⟨⟨p, hp⟩⟩
    have hsub : Subsingleton (nonIsolatedPoints X) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((huniq a ha).trans (huniq b hb).symm)⟩
    exact Cardinal.mk_eq_one _

/-- At an isolated point $p \in X$, the singleton family `{{p}}` is a local $\pi$-base which is an
inclusion chain and centered. -/
theorem isLocalPiBaseAt_singleton_of_isOpen {p : X} (hp : IsOpen ({p} : Set X)) :
    IsLocalPiBaseAt p ({{p}} : Set (Set X)) ∧
      IsChain (· ⊆ ·) ({{p}} : Set (Set X)) ∧
      (∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ({ {p} } : Set (Set X)) →
        F.Nonempty → (⋂ B ∈ F, B).Nonempty) := by
  refine ⟨⟨?_, ?_⟩, IsChain.singleton, fun F hF _ ↦ ⟨p, Set.mem_iInter₂.mpr ?_⟩⟩
  · rintro B rfl
    exact ⟨hp, Set.singleton_nonempty p⟩
  · intro U hU
    exact ⟨{p}, Set.mem_singleton {p}, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩
  · intro B hB
    rw [Set.mem_singleton_iff.mp (hF hB)]
    exact Set.mem_singleton p

/-- Every isolated point admits a decreasing local $\pi$-base and has all four local
$\pi$-characters equal to $\aleph_0$. -/
theorem piCharactersAt_eq_aleph0_of_isOpen_singleton {p : X} (hp : IsOpen ({p} : Set X)) :
    HasDecreasingLocalPiBaseAt p ∧
      piCharacterAt p = Cardinal.aleph0 ∧
      linkedPiCharacterAt p = Cardinal.aleph0 ∧
      centeredPiCharacterAt p = Cardinal.aleph0 ∧
      decreasingPiCharacterAt p = Cardinal.aleph0 := by
  obtain ⟨hlp, hch, _⟩ := isLocalPiBaseAt_singleton_of_isOpen hp
  have hdec : HasDecreasingLocalPiBaseAt p := ⟨{{p}}, hlp, hch⟩
  have hle : decreasingPiCharacterAt p ≤ Cardinal.aleph0 :=
    decreasingPiCharacterAt_le_card hlp hch le_rfl (by simp)
  have h4 : decreasingPiCharacterAt p = Cardinal.aleph0 :=
    hle.antisymm (aleph0_le_decreasingPiCharacterAt hdec)
  have h3 : centeredPiCharacterAt p = Cardinal.aleph0 :=
    ((centeredPiCharacterAt_le_decreasingPiCharacterAt hdec).trans_eq h4).antisymm
      (aleph0_le_centeredPiCharacterAt p)
  have h2 : linkedPiCharacterAt p = Cardinal.aleph0 :=
    ((linkedPiCharacterAt_le_centeredPiCharacterAt p).trans_eq h3).antisymm
      (aleph0_le_linkedPiCharacterAt p)
  have h1 : piCharacterAt p = Cardinal.aleph0 :=
    ((piCharacterAt_le_linkedPiCharacterAt p).trans_eq h2).antisymm (aleph0_le_piCharacterAt p)
  exact ⟨hdec, h1, h2, h3, h4⟩

/-- At an isolated point $p \in X$, $\pi\chi(p, X) = \aleph_0$. -/
lemma piCharacterAt_eq_aleph0_of_isOpen_singleton {p : X} (hp : IsOpen ({p} : Set X)) :
    piCharacterAt p = Cardinal.aleph0 :=
  (piCharactersAt_eq_aleph0_of_isOpen_singleton hp).2.1

end IsolatedAndCrowded

section CarlsonInequality

variable {X : Type u} [TopologicalSpace X]

/-- **Carlson's Inequality (Pointwise)**: $\pi\chi_c(p, X) \le 2^{\pi\chi(p, X)}$ at every point
$p \in X$. -/
theorem centeredPiCharacterAt_le_two_pow (p : X) :
    centeredPiCharacterAt p ≤ 2 ^ piCharacterAt p := by
  classical
  obtain ⟨ℬ, hℬ, hBcard⟩ := exists_isLocalPiBaseAt_piCharacterAt p
  let V : {U : Set X // IsOpen U ∧ p ∈ U} → Set X :=
    fun U ↦ ⋃₀ {B : Set X | B ∈ ℬ ∧ B ⊆ U.1}
  let 𝒞 : Set (Set X) := Set.range V
  have h𝒞_base : IsLocalPiBaseAt p 𝒞 := by
    rw [isLocalPiBaseAt_iff_open]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨U, hUo, hpU⟩, rfl⟩
      refine ⟨isOpen_sUnion fun B hB ↦ hℬ.isOpen hB.1, ?_⟩
      obtain ⟨B, hBℬ, hBU⟩ := (isLocalPiBaseAt_iff_open.mp hℬ).2 U hUo hpU
      obtain ⟨x, hxB⟩ := hℬ.nonempty hBℬ
      exact ⟨x, Set.mem_sUnion.mpr ⟨B, ⟨hBℬ, hBU⟩, hxB⟩⟩
    · intro U hUo hpU
      refine ⟨V ⟨U, hUo, hpU⟩, Set.mem_range_self _, ?_⟩
      intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨B, ⟨_, hBU⟩, hxB⟩
      exact hBU hxB
  have h𝒞_cent :
      ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝒞 → F.Nonempty → (⋂ B ∈ F, B).Nonempty := by
    intro F hF _
    have hex : ∀ W : F, ∃ U : {U : Set X // IsOpen U ∧ p ∈ U}, V U = W.1 := fun W ↦ hF W.2
    choose Ufam hUeq using hex
    let W₀ : Set X := ⋂ W : F, (Ufam W).1
    have hW₀_open : IsOpen W₀ := isOpen_iInter_of_finite fun W ↦ (Ufam W).2.1
    have hpW₀ : p ∈ W₀ := Set.mem_iInter.mpr fun W ↦ (Ufam W).2.2
    obtain ⟨B, hBℬ, hBW₀⟩ := (isLocalPiBaseAt_iff_open.mp hℬ).2 W₀ hW₀_open hpW₀
    obtain ⟨x, hxB⟩ := hℬ.nonempty hBℬ
    refine ⟨x, Set.mem_iInter₂.mpr fun W hWF ↦ ?_⟩
    have hW : V (Ufam ⟨W, hWF⟩) = W := hUeq ⟨W, hWF⟩
    rw [← hW]
    refine Set.mem_sUnion.mpr ⟨B, ⟨hBℬ, ?_⟩, hxB⟩
    exact hBW₀.trans (Set.iInter_subset (fun W : F ↦ (Ufam W).1) ⟨W, hWF⟩)
  let φ : Set ↥ℬ → Set X := fun S ↦ ⋃₀ (Subtype.val '' S)
  have h𝒞_sub : 𝒞 ⊆ Set.range φ := by
    rintro _ ⟨⟨U, -, -⟩, rfl⟩
    refine ⟨{B : ↥ℬ | B.1 ⊆ U}, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨B, ⟨⟨B', hBℬ'⟩, hBU, rfl⟩, hxB⟩
      exact ⟨B', ⟨hBℬ', hBU⟩, hxB⟩
    · rintro ⟨B, ⟨hBℬ, hBU⟩, hxB⟩
      exact ⟨B, ⟨⟨B, hBℬ⟩, hBU, rfl⟩, hxB⟩
  have h𝒞_card : #𝒞 ≤ 2 ^ piCharacterAt p := by
    calc #𝒞 ≤ #(Set.range φ) := Cardinal.mk_le_mk_of_subset h𝒞_sub
      _ ≤ #(Set ↥ℬ) := Cardinal.mk_range_le
      _ = 2 ^ #ℬ := Cardinal.mk_set
      _ ≤ 2 ^ max Cardinal.aleph0 #ℬ :=
          Cardinal.power_le_power_left two_ne_zero (le_max_right _ _)
      _ = 2 ^ piCharacterAt p := by rw [hBcard]
  have h2pow : Cardinal.aleph0 ≤ (2 : Cardinal.{u}) ^ piCharacterAt p :=
    (aleph0_le_piCharacterAt p).trans (Cardinal.cantor _).le
  exact centeredPiCharacterAt_le_card h𝒞_base h𝒞_cent h2pow h𝒞_card

variable (X) in
/-- **Carlson's Inequality (Global)**: $\pi\chi_c(X) \le 2^{\pi\chi(X)}$ for every topological
space $X$. -/
theorem centeredPiCharacter_le_two_pow :
    centeredPiCharacter X ≤ 2 ^ piCharacter X := by
  refine ciSup_le' fun p ↦ ?_
  exact (centeredPiCharacterAt_le_two_pow p).trans
    (Cardinal.power_le_power_left two_ne_zero (piCharacterAt_le_piCharacter p))

end CarlsonInequality

section OpenEmbeddingAndSigma

private lemma isLocalPiBaseAt_image_of_isOpenEmbedding {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) {y : Y} {ℬ : Set (Set Y)}
    (hℬ : IsLocalPiBaseAt y ℬ) : IsLocalPiBaseAt (f y) ((Set.image f) '' ℬ) := by
  rw [isLocalPiBaseAt_iff_open] at hℬ ⊢
  refine ⟨?_, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨hf.isOpenMap B (hℬ.1 B hB).1, (hℬ.1 B hB).2.image f⟩
  · intro U hUo hfy
    obtain ⟨B, hB, hBU⟩ := hℬ.2 (f ⁻¹' U) (hUo.preimage hf.continuous) hfy
    exact ⟨f '' B, ⟨B, hB, rfl⟩, Set.image_subset_iff.mpr hBU⟩

private lemma isLocalPiBaseAt_restrict_of_isOpenEmbedding {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) {y : Y} {ℬ : Set (Set X)}
    (hℬ : IsLocalPiBaseAt (f y) ℬ) :
    IsLocalPiBaseAt y ((Set.preimage f) '' {B ∈ ℬ | B ⊆ Set.range f}) := by
  rw [isLocalPiBaseAt_iff_open] at hℬ ⊢
  refine ⟨?_, ?_⟩
  · rintro _ ⟨B, ⟨hB, hBrng⟩, rfl⟩
    refine ⟨(hℬ.1 B hB).1.preimage hf.continuous, ?_⟩
    obtain ⟨x, hxB⟩ := (hℬ.1 B hB).2
    obtain ⟨y', rfl⟩ := hBrng hxB
    exact ⟨y', hxB⟩
  · intro V hVo hyV
    have hfVo : IsOpen (f '' V) := hf.isOpenMap V hVo
    obtain ⟨B, hB, hBfV⟩ := hℬ.2 (f '' V) hfVo ⟨y, hyV, rfl⟩
    refine ⟨f ⁻¹' B, ⟨B, ⟨hB, hBfV.trans (Set.image_subset_range f V)⟩, rfl⟩, ?_⟩
    intro y' hy'
    obtain ⟨z, hzV, hfz⟩ := hBfV hy'
    exact (hf.injective hfz) ▸ hzV

private lemma isChain_image {X Y : Type*} (f : Y → X) {ℬ : Set (Set Y)}
    (hchain : IsChain (· ⊆ ·) ℬ) : IsChain (· ⊆ ·) ((Set.image f) '' ℬ) :=
  hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.image_mono h

private lemma isChain_preimage_subset {X Y : Type*} (f : Y → X) {ℬ : Set (Set X)}
    (hchain : IsChain (· ⊆ ·) ℬ) : IsChain (· ⊆ ·) ((Set.preimage f) '' ℬ) :=
  hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.preimage_mono h

private lemma image_symm_preimage_of_range {X Y : Type*} {f : Y → X}
    {ℬ : Set (Set X)} (hsub : ∀ B ∈ ℬ, B ⊆ Set.range f)
    {F : Finset (Set Y)} (hF : (F : Set (Set Y)) ⊆ (Set.preimage f) '' ℬ)
    (hFne : F.Nonempty)
    (hinter : ∀ G : Finset (Set X), (G : Set (Set X)) ⊆ ℬ → G.Nonempty → G.card ≤ F.card →
      (⋂ B ∈ G, B).Nonempty) : (⋂ C ∈ F, C).Nonempty := by
  classical
  have hex : ∀ C : F, ∃ B ∈ ℬ, f ⁻¹' B = C.1 := fun C ↦ hF C.2
  choose g hgℬ hgf using hex
  let G : Finset (Set X) := F.attach.image g
  have hGsub : (G : Set (Set X)) ⊆ ℬ := by
    rintro _ hB
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨C, -, rfl⟩
    exact hgℬ C
  have hGne : G.Nonempty := by
    rcases hFne with ⟨C, hC⟩
    exact ⟨g ⟨C, hC⟩, Finset.mem_image_of_mem g (Finset.mem_attach F ⟨C, hC⟩)⟩
  obtain ⟨x, hx⟩ := hinter G hGsub hGne (Finset.card_image_le.trans (by simp))
  rcases hGne with ⟨B₀, hB₀⟩
  have hxB₀ : x ∈ B₀ := Set.mem_iInter₂.mp hx B₀ hB₀
  obtain ⟨y, rfl⟩ := hsub B₀ (hGsub hB₀) hxB₀
  refine ⟨y, Set.mem_iInter₂.mpr fun C hCF ↦ ?_⟩
  have hC : f ⁻¹' g ⟨C, hCF⟩ = C := hgf ⟨C, hCF⟩
  rw [← hC]
  exact Set.mem_iInter₂.mp hx (g ⟨C, hCF⟩)
    (Finset.mem_image_of_mem g (Finset.mem_attach F ⟨C, hCF⟩))

end OpenEmbeddingAndSigma

end TopologicalSpace

namespace Topology.IsOpenEmbedding

open PaperLib.TopologicalSpace

/-- Open embeddings preserve ordinary local $\pi$-character: $\pi\chi(y, Y) = \pi\chi(f(y), X)$. -/
theorem piCharacterAt_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y) :
    piCharacterAt y = piCharacterAt (f y) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isLocalPiBaseAt_piCharacterAt (f y)
    have hpre := isLocalPiBaseAt_restrict_of_isOpenEmbedding hf hℬ
    rw [← hcard]
    exact (piCharacterAt_le_of_isLocalPiBaseAt hpre).trans
      (max_le_max_left _ (mk_image_le.trans (Cardinal.mk_le_mk_of_subset fun _ h ↦ h.1)))
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isLocalPiBaseAt_piCharacterAt y
    rw [← hcard]
    exact (piCharacterAt_le_of_isLocalPiBaseAt
      (isLocalPiBaseAt_image_of_isOpenEmbedding hf hℬ)).trans (max_le_max_left _ mk_image_le)

/-- Open embeddings preserve linked local $\pi$-character:
$\pi\chi_l(y, Y) = \pi\chi_l(f(y), X)$. -/
theorem linkedPiCharacterAt_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y) :
    linkedPiCharacterAt y = linkedPiCharacterAt (f y) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hlink, hcard⟩ := exists_isLocalPiBaseAt_linkedPiCharacterAt (f y)
    have hpre := isLocalPiBaseAt_restrict_of_isOpenEmbedding hf hℬ
    have hpre_link : ∀ C ∈ (Set.preimage f) '' {B ∈ ℬ | B ⊆ Set.range f},
        ∀ D ∈ (Set.preimage f) '' {B ∈ ℬ | B ⊆ Set.range f}, (C ∩ D).Nonempty := by
      rintro _ ⟨A, ⟨hA, hAr⟩, rfl⟩ _ ⟨B, ⟨hB, -⟩, rfl⟩
      obtain ⟨x, hxA, hxB⟩ := hlink A hA B hB
      obtain ⟨z, rfl⟩ := hAr hxA
      exact ⟨z, hxA, hxB⟩
    rw [← hcard]
    exact (linkedPiCharacterAt_le_of_isLocalPiBaseAt hpre hpre_link).trans
      (max_le_max_left _ (mk_image_le.trans (Cardinal.mk_le_mk_of_subset fun _ h ↦ h.1)))
  · obtain ⟨ℬ, hℬ, hlink, hcard⟩ := exists_isLocalPiBaseAt_linkedPiCharacterAt y
    have himg := isLocalPiBaseAt_image_of_isOpenEmbedding hf hℬ
    have himg_link : ∀ C ∈ (Set.image f) '' ℬ, ∀ D ∈ (Set.image f) '' ℬ, (C ∩ D).Nonempty := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      obtain ⟨z, hzA, hzB⟩ := hlink A hA B hB
      exact ⟨f z, ⟨z, hzA, rfl⟩, ⟨z, hzB, rfl⟩⟩
    rw [← hcard]
    exact (linkedPiCharacterAt_le_of_isLocalPiBaseAt himg himg_link).trans
      (max_le_max_left _ mk_image_le)

/-- Open embeddings preserve centered local $\pi$-character:
$\pi\chi_c(y, Y) = \pi\chi_c(f(y), X)$. -/
theorem centeredPiCharacterAt_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y) :
    centeredPiCharacterAt y = centeredPiCharacterAt (f y) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hcent, hcard⟩ := exists_isLocalPiBaseAt_centeredPiCharacterAt (f y)
    have hpre := isLocalPiBaseAt_restrict_of_isOpenEmbedding hf hℬ
    have hpre_cent : ∀ F : Finset (Set Y),
        (F : Set (Set Y)) ⊆ (Set.preimage f) '' {B ∈ ℬ | B ⊆ Set.range f} →
          F.Nonempty → (⋂ C ∈ F, C).Nonempty := fun F hF hFne ↦
      image_symm_preimage_of_range
        (fun _ (h : _ ∈ ℬ ∧ _ ⊆ Set.range f) ↦ h.2) hF hFne
        fun G hG hGne _ ↦ hcent G (hG.trans fun _ (h : _ ∈ ℬ ∧ _ ⊆ Set.range f) ↦ h.1) hGne
    rw [← hcard]
    exact (centeredPiCharacterAt_le_of_isLocalPiBaseAt hpre hpre_cent).trans
      (max_le_max_left _ (mk_image_le.trans (Cardinal.mk_le_mk_of_subset fun _ h ↦ h.1)))
  · obtain ⟨ℬ, hℬ, hcent, hcard⟩ := exists_isLocalPiBaseAt_centeredPiCharacterAt y
    have himg := isLocalPiBaseAt_image_of_isOpenEmbedding hf hℬ
    have himg_cent : ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ (Set.image f) '' ℬ →
        F.Nonempty → (⋂ C ∈ F, C).Nonempty := by
      intro F hF hFne
      have hex : ∀ U : F, ∃ A ∈ ℬ, f '' A = U.1 := fun U ↦ hF U.2
      choose g hgℬ hgf using hex
      let G : Finset (Set Y) := F.attach.image g
      have hGsub : (G : Set (Set Y)) ⊆ ℬ := by
        rintro _ hA
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨U, -, rfl⟩
        exact hgℬ U
      have hGne : G.Nonempty := by
        rcases hFne with ⟨U, hU⟩
        exact ⟨g ⟨U, hU⟩, Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hU⟩)⟩
      obtain ⟨z, hz⟩ := hcent G hGsub hGne
      refine ⟨f z, Set.mem_iInter₂.mpr fun U hUF ↦ ?_⟩
      have hU : f '' g ⟨U, hUF⟩ = U := hgf ⟨U, hUF⟩
      rw [← hU]
      exact Set.mem_image_of_mem f (Set.mem_iInter₂.mp hz (g ⟨U, hUF⟩)
        (Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hUF⟩)))
    rw [← hcard]
    exact (centeredPiCharacterAt_le_of_isLocalPiBaseAt himg himg_cent).trans
      (max_le_max_left _ mk_image_le)

/-- Open embeddings preserve existence of decreasing local $\pi$-bases. -/
theorem hasDecreasingLocalPiBaseAt_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y) :
    HasDecreasingLocalPiBaseAt y ↔ HasDecreasingLocalPiBaseAt (f y) := by
  refine ⟨fun ⟨ℬ, hℬ, hchain⟩ ↦ ⟨_, isLocalPiBaseAt_image_of_isOpenEmbedding hf hℬ,
    isChain_image f hchain⟩, fun ⟨ℬ, hℬ, hchain⟩ ↦ ⟨_, isLocalPiBaseAt_restrict_of_isOpenEmbedding
    hf hℬ, isChain_preimage_subset f (hchain.mono fun _ h ↦ h.1)⟩⟩

/-- Open embeddings preserve decreasing local $\pi$-character:
$\pi\chi_d(y, Y) = \pi\chi_d(f(y), X)$. -/
theorem decreasingPiCharacterAt_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y)
    (hy : HasDecreasingLocalPiBaseAt y) :
    decreasingPiCharacterAt y = decreasingPiCharacterAt (f y) := by
  have hfy : HasDecreasingLocalPiBaseAt (f y) :=
    (hasDecreasingLocalPiBaseAt_iff hf y).mp hy
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hchain, hcard⟩ := exists_isLocalPiBaseAt_decreasingPiCharacterAt hfy
    rw [← hcard]
    exact (decreasingPiCharacterAt_le_of_isLocalPiBaseAt
      (isLocalPiBaseAt_restrict_of_isOpenEmbedding hf hℬ)
      (isChain_preimage_subset f (hchain.mono fun _ h ↦ h.1))).trans
      (max_le_max_left _ (mk_image_le.trans (Cardinal.mk_le_mk_of_subset fun _ h ↦ h.1)))
  · obtain ⟨ℬ, hℬ, hchain, hcard⟩ := exists_isLocalPiBaseAt_decreasingPiCharacterAt hy
    rw [← hcard]
    exact (decreasingPiCharacterAt_le_of_isLocalPiBaseAt
      (isLocalPiBaseAt_image_of_isOpenEmbedding hf hℬ)
      (isChain_image f hchain)).trans (max_le_max_left _ mk_image_le)

/-- Open embeddings preserve existence of an $r$-linked local $\pi$-base of cardinality at most
$\nu$. -/
theorem exists_rLinked_localPiBaseAt_iff {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f) (y : Y)
    (r : ℕ) (ν : Cardinal.{u}) :
    (∃ ℬ : Set (Set Y), IsLocalPiBaseAt y ℬ ∧ #ℬ ≤ ν ∧
      ∀ F : Finset (Set Y), (F : Set (Set Y)) ⊆ ℬ → F.Nonempty → F.card ≤ r →
        (⋂ B ∈ F, B).Nonempty) ↔
    (∃ ℬ : Set (Set X), IsLocalPiBaseAt (f y) ℬ ∧ #ℬ ≤ ν ∧
      ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ ℬ → F.Nonempty → F.card ≤ r →
        (⋂ B ∈ F, B).Nonempty) := by
  classical
  constructor
  · rintro ⟨ℬ, hℬ, hcard, hr⟩
    refine ⟨_, isLocalPiBaseAt_image_of_isOpenEmbedding hf hℬ, mk_image_le.trans hcard,
      fun F hF hFne hFc ↦ ?_⟩
    have hex : ∀ U : F, ∃ A ∈ ℬ, f '' A = U.1 := fun U ↦ hF U.2
    choose g hgℬ hgf using hex
    let G : Finset (Set Y) := F.attach.image g
    have hGsub : (G : Set (Set Y)) ⊆ ℬ := by
      rintro _ hA
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨U, -, rfl⟩
      exact hgℬ U
    have hGne : G.Nonempty := by
      rcases hFne with ⟨U, hU⟩
      exact ⟨g ⟨U, hU⟩, Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hU⟩)⟩
    obtain ⟨z, hz⟩ := hr G hGsub hGne (Finset.card_image_le.trans (by simpa using hFc))
    refine ⟨f z, Set.mem_iInter₂.mpr fun U hUF ↦ ?_⟩
    have hU : f '' g ⟨U, hUF⟩ = U := hgf ⟨U, hUF⟩
    rw [← hU]
    exact Set.mem_image_of_mem f (Set.mem_iInter₂.mp hz (g ⟨U, hUF⟩)
      (Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hUF⟩)))
  · rintro ⟨ℬ, hℬ, hcard, hr⟩
    refine ⟨_, isLocalPiBaseAt_restrict_of_isOpenEmbedding hf hℬ,
      (mk_image_le.trans (Cardinal.mk_le_mk_of_subset (s := {B ∈ ℬ | B ⊆ Set.range f}) (t := ℬ)
        fun _ h ↦ h.1)).trans hcard,
      fun F hF hFne hFc ↦ image_symm_preimage_of_range
        (fun _ (h : _ ∈ ℬ ∧ _ ⊆ Set.range f) ↦ h.2) hF hFne
        fun G hG hGne hGc ↦ hr G
          (hG.trans fun _ (h : _ ∈ ℬ ∧ _ ⊆ Set.range f) ↦ h.1) hGne (hGc.trans hFc)⟩

end Topology.IsOpenEmbedding

namespace TopologicalSpace

section Sigma

variable {ι : Type u} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

/-- The global local $\pi$-character of a disjoint union `Σ i, X i` is the supremum of the
component values. -/
theorem piCharacter_sigma : piCharacter (Σ i, X i) = ⨆ i : ι, piCharacter (X i) := by
  refine le_antisymm (ciSup_le' fun ⟨i, x⟩ ↦ ?_) (ciSup_le' fun i ↦ ciSup_le' fun x ↦ ?_)
  · rw [← PaperLib.Topology.IsOpenEmbedding.piCharacterAt_eq (IsOpenEmbedding.sigmaMk (i := i)) x]
    exact (piCharacterAt_le_piCharacter x).trans
      (le_ciSup (⟨max Cardinal.aleph0 #(Set (Σ j, X j)), by
        rintro _ ⟨j, rfl⟩
        exact ciSup_le' fun y ↦
          PaperLib.Topology.IsOpenEmbedding.piCharacterAt_eq
            (IsOpenEmbedding.sigmaMk (i := j)) y ▸
            piCharacterAt_le_max_aleph0_mk_set (⟨j, y⟩ : Σ k, X k)⟩) i)
  · rw [PaperLib.Topology.IsOpenEmbedding.piCharacterAt_eq (IsOpenEmbedding.sigmaMk (i := i)) x]
    exact piCharacterAt_le_piCharacter (⟨i, x⟩ : Σ j, X j)

/-- The global linked local $\pi$-character of a disjoint union `Σ i, X i` is the supremum of the
component values. -/
theorem linkedPiCharacter_sigma :
    linkedPiCharacter (Σ i, X i) = ⨆ i : ι, linkedPiCharacter (X i) := by
  refine le_antisymm (ciSup_le' fun ⟨i, x⟩ ↦ ?_) (ciSup_le' fun i ↦ ciSup_le' fun x ↦ ?_)
  · rw [← PaperLib.Topology.IsOpenEmbedding.linkedPiCharacterAt_eq
      (IsOpenEmbedding.sigmaMk (i := i)) x]
    exact (linkedPiCharacterAt_le_linkedPiCharacter x).trans
      (le_ciSup (⟨max Cardinal.aleph0 #(Set (Σ j, X j)), by
        rintro _ ⟨j, rfl⟩
        exact ciSup_le' fun y ↦
          PaperLib.Topology.IsOpenEmbedding.linkedPiCharacterAt_eq
            (IsOpenEmbedding.sigmaMk (i := j)) y ▸
            linkedPiCharacterAt_le_max_aleph0_mk_set (⟨j, y⟩ : Σ k, X k)⟩) i)
  · rw [PaperLib.Topology.IsOpenEmbedding.linkedPiCharacterAt_eq
      (IsOpenEmbedding.sigmaMk (i := i)) x]
    exact linkedPiCharacterAt_le_linkedPiCharacter (⟨i, x⟩ : Σ j, X j)

/-- The global centered local $\pi$-character of a disjoint union `Σ i, X i` is the supremum of
the component values. -/
theorem centeredPiCharacter_sigma :
    centeredPiCharacter (Σ i, X i) = ⨆ i : ι, centeredPiCharacter (X i) := by
  refine le_antisymm (ciSup_le' fun ⟨i, x⟩ ↦ ?_) (ciSup_le' fun i ↦ ciSup_le' fun x ↦ ?_)
  · rw [← PaperLib.Topology.IsOpenEmbedding.centeredPiCharacterAt_eq
      (IsOpenEmbedding.sigmaMk (i := i)) x]
    exact (centeredPiCharacterAt_le_centeredPiCharacter x).trans
      (le_ciSup (⟨max Cardinal.aleph0 #(Set (Σ j, X j)), by
        rintro _ ⟨j, rfl⟩
        exact ciSup_le' fun y ↦
          PaperLib.Topology.IsOpenEmbedding.centeredPiCharacterAt_eq
            (IsOpenEmbedding.sigmaMk (i := j)) y ▸
            centeredPiCharacterAt_le_max_aleph0_mk_set (⟨j, y⟩ : Σ k, X k)⟩) i)
  · rw [PaperLib.Topology.IsOpenEmbedding.centeredPiCharacterAt_eq
      (IsOpenEmbedding.sigmaMk (i := i)) x]
    exact centeredPiCharacterAt_le_centeredPiCharacter (⟨i, x⟩ : Σ j, X j)

/-- A disjoint union `Σ i, X i` everywhere admits decreasing local $\pi$-bases if and only if
every summand `X i` does. -/
theorem hasDecreasingLocalPiBase_sigma_iff :
    HasDecreasingLocalPiBase (Σ i, X i) ↔ ∀ i, HasDecreasingLocalPiBase (X i) := by
  simp only [hasDecreasingLocalPiBase_iff, Sigma.forall]
  exact ⟨fun h i x ↦
      (PaperLib.Topology.IsOpenEmbedding.hasDecreasingLocalPiBaseAt_iff
        (IsOpenEmbedding.sigmaMk (i := i)) x).mpr (h i x),
    fun h i x ↦
      (PaperLib.Topology.IsOpenEmbedding.hasDecreasingLocalPiBaseAt_iff
        (IsOpenEmbedding.sigmaMk (i := i)) x).mp (h i x)⟩

/-- Whenever every summand `X i` admits decreasing local $\pi$-bases everywhere, the global
decreasing local $\pi$-character of `Σ i, X i` is the supremum of the component values. -/
theorem decreasingPiCharacter_sigma (h : ∀ i, HasDecreasingLocalPiBase (X i)) :
    decreasingPiCharacter (Σ i, X i) = ⨆ i : ι, decreasingPiCharacter (X i) := by
  refine le_antisymm (ciSup_le' fun ⟨i, x⟩ ↦ ?_) (ciSup_le' fun i ↦ ciSup_le' fun x ↦ ?_)
  · rw [← PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq
      (IsOpenEmbedding.sigmaMk (i := i)) x (h i x)]
    exact (decreasingPiCharacterAt_le_decreasingPiCharacter x).trans
      (le_ciSup (⟨max Cardinal.aleph0 #(Set (Σ j, X j)), by
        rintro _ ⟨j, rfl⟩
        exact ciSup_le' fun y ↦
          PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq
            (IsOpenEmbedding.sigmaMk (i := j)) y (h j y) ▸
            decreasingPiCharacterAt_le_max_aleph0_mk_set (⟨j, y⟩ : Σ k, X k)⟩) i)
  · rw [PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq
      (IsOpenEmbedding.sigmaMk (i := i)) x (h i x)]
    exact decreasingPiCharacterAt_le_decreasingPiCharacter (⟨i, x⟩ : Σ j, X j)

/-- Bijection identifying the non-isolated points of a disjoint union `Σ i, X i` with the
disjoint union of the non-isolated points of each summand. -/
def nonIsolatedPointsSigmaEquiv :
    nonIsolatedPoints (Σ i, X i) ≃ Σ i : ι, nonIsolatedPoints (X i) where
  toFun p := ⟨p.1.1, p.1.2, fun ho ↦ p.2 <| by
    have heq : ({p.1} : Set (Σ j, X j)) = Sigma.mk p.1.1 '' {p.1.2} := by
      ext ⟨j, y⟩
      simp [Sigma.ext_iff]
    rw [heq]
    exact IsOpenEmbedding.sigmaMk.isOpenMap _ ho⟩
  invFun p := ⟨⟨p.1, p.2.1⟩, fun ho ↦ p.2.2 <| by
    have heq : ({p.2.1} : Set (X p.1)) = Sigma.mk p.1 ⁻¹' {⟨p.1, p.2.1⟩} := by
      ext y; simp
    rw [heq]
    exact ho.preimage IsOpenEmbedding.sigmaMk.continuous⟩
  left_inv p := by ext <;> rfl
  right_inv p := by rcases p with ⟨i, x, hx⟩; rfl

/-- A disjoint union `Σ i, X i` is crowded if and only if every summand `X i` is crowded. -/
theorem isCrowdedSpace_sigma_iff :
    IsCrowdedSpace (Σ i, X i) ↔ ∀ i, IsCrowdedSpace (X i) := by
  simp only [IsCrowdedSpace, Sigma.forall]
  constructor
  · intro h i x hx
    refine h i x ?_
    rw [← Set.image_singleton]
    exact IsOpenEmbedding.sigmaMk.isOpenMap _ hx
  · intro h i x hx
    refine h i x ?_
    have heq : ({x} : Set (X i)) = Sigma.mk i ⁻¹' {⟨i, x⟩} := by ext y; simp
    rw [heq]
    exact hx.preimage IsOpenEmbedding.sigmaMk.continuous

/-- Every disjoint union `Σ i, X i` of zero-dimensional spaces is zero-dimensional. -/
scoped instance instZeroDimensionalSpaceSigma {κ : Type*} {Y : κ → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, ZeroDimensionalSpace (Y i)] :
    ZeroDimensionalSpace (Σ i, Y i) := by
  refine ZeroDimensionalSpace.of_hasBasis fun ⟨i, x⟩ ↦ ?_
  refine ⟨Set (Y i), fun U ↦ IsClopen U ∧ x ∈ U, fun U ↦ Sigma.mk i '' U, fun U hU ↦ ?_, ?_⟩
  · refine ⟨isClosedMap_sigmaMk _ hU.1.isClosed, IsOpenEmbedding.sigmaMk.isOpenMap _ hU.1.isOpen⟩
  · rw [← IsOpenEmbedding.sigmaMk.map_nhds_eq]
    exact (nhds_basis_isClopen x).map (Sigma.mk i)

end Sigma

section Witnesses

/-- Positive witness: at every point of $\mathbb{R}$, all four local $\pi$-characters equal
$\aleph_0$, and $\mathbb{R}$ admits a decreasing local $\pi$-base everywhere. -/
theorem piCharacterAt_real (x : ℝ) :
    HasDecreasingLocalPiBaseAt x ∧
      piCharacterAt x = Cardinal.aleph0 ∧
      linkedPiCharacterAt x = Cardinal.aleph0 ∧
      centeredPiCharacterAt x = Cardinal.aleph0 ∧
      decreasingPiCharacterAt x = Cardinal.aleph0 := by
  let ℬ : Set (Set ℝ) := Set.range fun n : ℕ ↦ Metric.ball x (1 / ((n : ℝ) + 1))
  have hℬ : IsLocalPiBaseAt x ℬ := by
    rw [isLocalPiBaseAt_iff_open]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨Metric.isOpen_ball, x, Metric.mem_ball_self (by positivity)⟩
    · intro U hUo hxU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ⟨_, Set.mem_range_self n, Subset.trans (Metric.ball_subset_ball hn.le) hball⟩
  have hchain : IsChain (· ⊆ ·) ℬ := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · right
      refine Metric.ball_subset_ball ?_
      gcongr
    · left
      refine Metric.ball_subset_ball ?_
      gcongr
  have hdec : HasDecreasingLocalPiBaseAt x := ⟨ℬ, hℬ, hchain⟩
  have hcard : #ℬ ≤ Cardinal.aleph0 := mk_range_le.trans (by simp)
  have h4 : decreasingPiCharacterAt x = Cardinal.aleph0 :=
    (decreasingPiCharacterAt_le_card hℬ hchain le_rfl hcard).antisymm
      (aleph0_le_decreasingPiCharacterAt hdec)
  have h3 : centeredPiCharacterAt x = Cardinal.aleph0 :=
    ((centeredPiCharacterAt_le_decreasingPiCharacterAt hdec).trans_eq h4).antisymm
      (aleph0_le_centeredPiCharacterAt x)
  have h2 : linkedPiCharacterAt x = Cardinal.aleph0 :=
    ((linkedPiCharacterAt_le_centeredPiCharacterAt x).trans_eq h3).antisymm
      (aleph0_le_linkedPiCharacterAt x)
  have h1 : piCharacterAt x = Cardinal.aleph0 :=
    ((piCharacterAt_le_linkedPiCharacterAt x).trans_eq h2).antisymm (aleph0_le_piCharacterAt x)
  exact ⟨hdec, h1, h2, h3, h4⟩

/-- Positive witness: the real line $\mathbb{R}$ is crowded. -/
theorem isCrowdedSpace_real : IsCrowdedSpace ℝ := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hx x (Set.mem_singleton x)
  have hmem : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have heq : x + ε / 2 = x := Set.mem_singleton_iff.mp (hball hmem)
  linarith

/-- Negative witness: $\mathbb{N}$ with the discrete topology is not crowded. -/
theorem not_isCrowdedSpace_nat : ¬ IsCrowdedSpace ℕ :=
  fun h ↦ h 0 (isOpen_discrete _)

/-- On any discrete space, the set of non-isolated points is empty. -/
theorem nonIsolatedPoints_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X] :
    nonIsolatedPoints X = ∅ := by
  ext x
  simp [isOpen_discrete]

end Witnesses

end TopologicalSpace

end PaperLib
