module

public import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Isotropy Families, Proper Classifying Suspensions, and Representation Sphere Fixed Points

Domain-general topological and group-theoretic foundations for equivariant bordism with restricted
isotropy:
1. Possibly-empty closed isotropy subgroup families (`IsIsotropyFamily`), the all-closed-subgroups
   family $\mathcal{A}(G)$ (`allClosedSubgroups`) and proper-closed-subgroups family
   $\mathcal{P}(G)$ (`properClosedSubgroups`), bridges to `TauCeti.IsClosedSubgroupFamily` and
   `TauCeti.IsClosedClassifyingGSpace`, and boundary fixed-point disjointness for
   $(\mathcal{A}, \mathcal{P})$-manifolds (`hasIsotropyIn_properClosedSubgroups_iff_disjoint`).
2. Induced continuous $G$-actions on `TauCeti.UnreducedSuspension E`, characterization of
   $H$-fixed loci, the $S^0$ homeomorphism $(\overline{\Sigma} E)^G \simeq_t \mathrm{Bool}$ when
   $E^G = \emptyset$ (in particular for $E = E\mathcal{P}(G)$), and contractibility of
   $\overline{\Sigma}(E^H)$ and $(\overline{\Sigma} E)^H$ when $E^H$ is contractible.
3. Pointed $G$-actions on Alexandroff representation spheres `OnePoint W`, the fixed-point
   homeomorphism $S^{W^G} \simeq_t (S^W)^G$ on finite-dimensional normed representations, and the
   topological Euler-class nullhomotopy dichotomy ($e_W$ is pointed-nullhomotopic in $(S^W)^G$ if
   and only if $W^G \neq 0$).
4. Characterization of finite elementary abelian $2$-groups $G \cong (\mathbb{Z}/2\mathbb{Z})^k$
   by exponent $2$ (`exists_mulEquiv_elementaryAbelianTwo_iff`) and existence of odd-index proper
   Sylow $2$-subgroups when $|G|$ is not a power of $2$.

## Main definitions

- `PaperLib.AlgebraicTopology.IsIsotropyFamily`: possibly-empty closed isotropy subgroup families.
- `PaperLib.AlgebraicTopology.allClosedSubgroups`,
  `PaperLib.AlgebraicTopology.properClosedSubgroups`: the families $\mathcal{A}(G)$ and
  $\mathcal{P}(G)$ of all and proper closed subgroups.
- `PaperLib.AlgebraicTopology.HasIsotropyIn`: isotropy containment predicate on subsets of a
  $G$-set.
- `PaperLib.AlgebraicTopology.instMulActionUnreducedSuspension`,
  `PaperLib.AlgebraicTopology.instContinuousConstSMulUnreducedSuspension`: scoped continuous
  $G$-action on `TauCeti.UnreducedSuspension E`.
- `PaperLib.AlgebraicTopology.unreducedSuspensionFixedHomeomorphBool`,
  `PaperLib.AlgebraicTopology.unreducedSuspensionClassifyingProperFixedHomeomorphBool`,
  `PaperLib.AlgebraicTopology.unreducedSuspensionPUnitHomeomorphI`,
  `PaperLib.AlgebraicTopology.unreducedSuspensionFixedSubspaceHomeomorph`: fixed-point and model
  homeomorphisms for unreduced suspensions.
- `PaperLib.AlgebraicTopology.fixedPointSubmodule`,
  `PaperLib.AlgebraicTopology.instMulActionOnePoint`,
  `PaperLib.AlgebraicTopology.onePointFixedEquiv`,
  `PaperLib.AlgebraicTopology.onePointFixedHomeomorph`,
  `PaperLib.AlgebraicTopology.onePointEulerMap`,
  `PaperLib.AlgebraicTopology.onePointBaseMap`: fixed-point submodule, scoped pointed $G$-action on
  representation spheres `OnePoint W`, fixed-point homeomorphism, and Euler inclusion.

## Main results

- `PaperLib.AlgebraicTopology.isIsotropyFamily_allClosedSubgroups`,
  `PaperLib.AlgebraicTopology.isIsotropyFamily_properClosedSubgroups`,
  `PaperLib.AlgebraicTopology.hasIsotropyIn_properClosedSubgroups_iff_disjoint`: calculus of
  closed isotropy families and fixed-point disjointness.
- `PaperLib.AlgebraicTopology.mem_fixedPoints_unreducedSuspension_iff`,
  `PaperLib.AlgebraicTopology.contractibleSpace_unreducedSuspension_of_contractibleSpace`,
  `PaperLib.AlgebraicTopology.contractibleSpace_fixedPoints_unreducedSuspension`: fixed loci and
  contractibility of unreduced suspensions.
- `PaperLib.AlgebraicTopology.homotopicRel_onePointEulerMap_iff_nontrivial`,
  `PaperLib.AlgebraicTopology.homotopicRel_fixedOnePointEulerMap_iff_nontrivial`: topological
  Euler-class nullhomotopy dichotomy.
- `PaperLib.AlgebraicTopology.exists_mulEquiv_elementaryAbelianTwo_iff`,
  `PaperLib.AlgebraicTopology.exists_proper_subgroup_odd_index_of_not_isPrimePow_two`: exponent-two
  characterization of $(\mathbb{Z}/2\mathbb{Z})^k$ and odd-index proper Sylow $2$-subgroups.

## References

- P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Springer-Verlag, 1964,
  DOI: `10.1007/978-3-662-41633-4`.
- R. E. Stong, *Equivariant bordism and $(\mathbb{Z}/2\mathbb{Z})^k$ actions*, Duke Math. J.
  **37** (1970), 779–785, DOI: `10.1215/s0012-7094-70-03793-2`.
- T. Bröcker and E. C. Hook, *Stable equivariant bordism*, Math. Z. **129** (1972), 269–277,
  DOI: `10.1007/bf01187353`.
- T. tom Dieck, *Transformation Groups and Representation Theory*, Springer-Verlag, 1979,
  DOI: `10.1007/bfb0085965`.
- T. tom Dieck, *Transformation Groups*, Walter de Gruyter, 1987,
  DOI: `10.1515/9783110858372`.
-/

public section

noncomputable section

open Set Topology unitInterval
open scoped OnePoint

namespace PaperLib.AlgebraicTopology

/-! ### 1. Closed Isotropy Families, $(\mathcal{A}, \mathcal{P})$, and Boundary Disjointness -/

section IsotropyFamilies

/-- A (possibly empty) set $\mathcal{F}$ of subgroups of a topological group $G$ is a **closed
isotropy family** if every member is closed in $G$, closed subgroups of members remain in
$\mathcal{F}$, and $\mathcal{F}$ is conjugation-invariant. -/
def IsIsotropyFamily {G : Type*} [Group G] [TopologicalSpace G] (ℱ : Set (Subgroup G)) : Prop :=
  (∀ {H : Subgroup G}, H ∈ ℱ → IsClosed (H : Set G)) ∧
    (∀ {H K : Subgroup G}, H ∈ ℱ → IsClosed (K : Set G) → K ≤ H → K ∈ ℱ) ∧
    (∀ (g : G) {H : Subgroup G}, H ∈ ℱ → Subgroup.map (MulAut.conj g).toMonoidHom H ∈ ℱ)

@[grind =]
theorem isIsotropyFamily_iff {G : Type*} [Group G] [TopologicalSpace G] (ℱ : Set (Subgroup G)) :
    IsIsotropyFamily ℱ ↔
      (∀ {H : Subgroup G}, H ∈ ℱ → IsClosed (H : Set G)) ∧
        (∀ {H K : Subgroup G}, H ∈ ℱ → IsClosed (K : Set G) → K ≤ H → K ∈ ℱ) ∧
        (∀ (g : G) {H : Subgroup G}, H ∈ ℱ → Subgroup.map (MulAut.conj g).toMonoidHom H ∈ ℱ) :=
  Iff.rfl

/-- Bridge to `TauCeti.IsClosedSubgroupFamily`: nonempty closed isotropy families are precisely
`TauCeti.IsClosedSubgroupFamily`s. -/
theorem isClosedSubgroupFamily_iff_nonempty_and_isIsotropyFamily {G : Type*} [Group G]
    [TopologicalSpace G] (ℱ : Set (Subgroup G)) :
    TauCeti.IsClosedSubgroupFamily ℱ ↔ ℱ.Nonempty ∧ IsIsotropyFamily ℱ :=
  Iff.rfl

/-- The empty set $\emptyset$ is a closed isotropy family of every topological group $G$. -/
theorem isIsotropyFamily_empty (G : Type*) [Group G] [TopologicalSpace G] :
    IsIsotropyFamily (∅ : Set (Subgroup G)) := by simp [IsIsotropyFamily]

/-- Binary union of closed isotropy families is a closed isotropy family. -/
theorem IsIsotropyFamily.union {G : Type*} [Group G] [TopologicalSpace G]
    {ℱ₁ ℱ₂ : Set (Subgroup G)} (h₁ : IsIsotropyFamily ℱ₁) (h₂ : IsIsotropyFamily ℱ₂) :
    IsIsotropyFamily (ℱ₁ ∪ ℱ₂) :=
  ⟨fun h ↦ h.elim (fun hm ↦ h₁.1 hm) (fun hm ↦ h₂.1 hm),
    fun h hK hle ↦ h.elim (fun hm ↦ Or.inl (h₁.2.1 hm hK hle))
      (fun hm ↦ Or.inr (h₂.2.1 hm hK hle)),
    fun g _ h ↦ h.elim (fun hm ↦ Or.inl (h₁.2.2 g hm)) (fun hm ↦ Or.inr (h₂.2.2 g hm))⟩

/-- Binary intersection of closed isotropy families is a closed isotropy family. -/
theorem IsIsotropyFamily.inter {G : Type*} [Group G] [TopologicalSpace G]
    {ℱ₁ ℱ₂ : Set (Subgroup G)} (h₁ : IsIsotropyFamily ℱ₁) (h₂ : IsIsotropyFamily ℱ₂) :
    IsIsotropyFamily (ℱ₁ ∩ ℱ₂) :=
  ⟨fun h ↦ h₁.1 h.1,
    fun h hK hle ↦ ⟨h₁.2.1 h.1 hK hle, h₂.2.1 h.2 hK hle⟩,
    fun g _ h ↦ ⟨h₁.2.2 g h.1, h₂.2.2 g h.2⟩⟩

/-- The family $\mathcal{A}(G)$ of all closed subgroups of a topological group $G$. -/
def allClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Set (Subgroup G) :=
  {H : Subgroup G | IsClosed (H : Set G)}

@[simp, grind =]
theorem mem_allClosedSubgroups_iff {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    H ∈ allClosedSubgroups G ↔ IsClosed (H : Set G) := Iff.rfl

theorem top_mem_allClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ∈ allClosedSubgroups G := by simp [allClosedSubgroups]

/-- The family $\mathcal{P}(G)$ of all proper closed subgroups ($H \neq \top$) of $G$. -/
def properClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Set (Subgroup G) :=
  {H : Subgroup G | IsClosed (H : Set G) ∧ H ≠ ⊤}

@[simp, grind =]
theorem mem_properClosedSubgroups_iff {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) :
    H ∈ properClosedSubgroups G ↔ IsClosed (H : Set G) ∧ H ≠ ⊤ := Iff.rfl

theorem top_notMem_properClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ∉ properClosedSubgroups G := by simp [properClosedSubgroups]

/-- $\mathcal{P}(G) \subseteq \mathcal{A}(G)$. -/
theorem properClosedSubgroups_subset_allClosedSubgroups (G : Type*) [Group G]
    [TopologicalSpace G] :
    properClosedSubgroups G ⊆ allClosedSubgroups G :=
  fun _ h ↦ h.1

/-- The adjacent family difference $\mathcal{A}(G) \setminus \mathcal{P}(G)$ is the singleton
$\{\top\}$. -/
theorem allClosedSubgroups_diff_properClosedSubgroups (G : Type*) [Group G]
    [TopologicalSpace G] :
    allClosedSubgroups G \ properClosedSubgroups G = {(⊤ : Subgroup G)} := by
  ext H
  simp only [Set.mem_sdiff, mem_allClosedSubgroups_iff, mem_properClosedSubgroups_iff,
    mem_singleton_iff, not_and, not_not]
  exact ⟨fun ⟨hC, htop⟩ ↦ htop hC, fun h ↦ ⟨h ▸ by simp, fun _ ↦ h⟩⟩

private lemma isClosed_map_conj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (g : G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsClosed ((Subgroup.map (MulAut.conj g).toMonoidHom H : Subgroup G) : Set G) := by
  let e : G ≃ₜ G := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have he : ((Subgroup.map (MulAut.conj g).toMonoidHom H : Subgroup G) : Set G) =
      e '' (H : Set G) := by ext x; simp [e, MulAut.conj_apply]
  rw [he]
  exact e.isClosed_image.mpr hH

/-- $\mathcal{A}(G)$ is a closed isotropy family of every topological group $G$. -/
theorem isIsotropyFamily_allClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsIsotropyFamily (allClosedSubgroups G) :=
  ⟨fun h ↦ h, fun _ hK _ ↦ hK, fun g _ hH ↦ isClosed_map_conj g hH⟩

/-- $\mathcal{A}(G)$ is a nonempty `TauCeti.IsClosedSubgroupFamily`. -/
theorem isClosedSubgroupFamily_allClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    TauCeti.IsClosedSubgroupFamily (allClosedSubgroups G) :=
  (isClosedSubgroupFamily_iff_nonempty_and_isIsotropyFamily _).mpr
    ⟨⟨⊤, top_mem_allClosedSubgroups G⟩, isIsotropyFamily_allClosedSubgroups G⟩

/-- $\mathcal{P}(G)$ is a closed isotropy family of every topological group $G$. -/
theorem isIsotropyFamily_properClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsIsotropyFamily (properClosedSubgroups G) := by
  refine ⟨fun h ↦ h.1, fun hH hK hle ↦ ⟨hK, fun hKtop ↦ hH.2 (top_unique (hKtop ▸ hle))⟩,
    fun g H hH ↦ ⟨isClosed_map_conj g hH.1, fun hmap ↦ hH.2 ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : g * x * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom H := by
    rw [hmap]; exact Subgroup.mem_top _
  rcases Subgroup.mem_map.mp hx with ⟨y, hyH, hy⟩
  have hxy : y = x := mul_left_cancel (mul_right_cancel hy)
  exact hxy ▸ hyH

/-- When $G$ is nontrivial and $T_1$, $\mathcal{P}(G)$ is nonempty (`⊥ ∈ 𝒫(G)`) and forms a
`TauCeti.IsClosedSubgroupFamily`. -/
theorem isClosedSubgroupFamily_properClosedSubgroups (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [Nontrivial G] :
    TauCeti.IsClosedSubgroupFamily (properClosedSubgroups G) := by
  rw [isClosedSubgroupFamily_iff_nonempty_and_isIsotropyFamily]
  exact ⟨⟨⊥, Subgroup.coe_bot (G := G) ▸ isClosed_singleton, bot_ne_top⟩,
    isIsotropyFamily_properClosedSubgroups G⟩

/-- In a $T_1$ topological group $G$, $\mathcal{P}(G) = \emptyset$ if and only if $G$ is
subsingleton. -/
theorem properClosedSubgroups_eq_empty_iff (G : Type*) [Group G] [TopologicalSpace G]
    [T1Space G] :
    properClosedSubgroups G = ∅ ↔ Subsingleton G := by
  constructor
  · intro hemp
    by_contra hns
    rw [not_subsingleton_iff_nontrivial] at hns
    have hbot : (⊥ : Subgroup G) ∈ properClosedSubgroups G :=
      ⟨Subgroup.coe_bot (G := G) ▸ isClosed_singleton, bot_ne_top⟩
    rw [hemp] at hbot
    exact hbot
  · intro hsub
    ext H
    simp only [mem_properClosedSubgroups_iff, mem_empty_iff_false, iff_false, not_and, not_not]
    intro _
    exact Subsingleton.elim H ⊤

/-- `Empty` is a universal closed-subgroup classifying space $E\emptyset$ for the empty family. -/
theorem isClosedClassifyingGSpace_empty_of_empty (G E : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MulAction G E] [IsEmpty E] :
    TauCeti.IsClosedClassifyingGSpace (∅ : Set (Subgroup G)) E :=
  ⟨fun _ _ h ↦ False.elim h, fun _ _ _ ↦ ⟨fun x ↦ isEmptyElim x.1⟩⟩

/-- `PUnit` is a universal closed-subgroup classifying space $E\mathcal{A}(G)$ for
$\mathcal{A}(G)$. -/
theorem isClosedClassifyingGSpace_allClosedSubgroups_punit.{u, v} (G : Type u) [Group G]
    [TopologicalSpace G] :
    TauCeti.IsClosedClassifyingGSpace (allClosedSubgroups G) PUnit.{v + 1} := by
  refine ⟨fun H _ _ ↦ ?_, fun H hC hnot ↦ False.elim (hnot hC)⟩
  have : Nonempty (MulAction.fixedPoints H PUnit.{v + 1}) := ⟨⟨PUnit.unit, fun _ ↦ rfl⟩⟩
  have : Subsingleton (MulAction.fixedPoints H PUnit.{v + 1}) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  infer_instance

/-- A subset $S \subseteq X$ of a $G$-set $X$ **has isotropy in $\mathcal{F}$** if every point
$x \in S$ has stabilizer $\mathrm{stabilizer}_G(x) \in \mathcal{F}$. -/
def HasIsotropyIn (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (ℱ : Set (Subgroup G)) (S : Set X) : Prop :=
  ∀ x ∈ S, MulAction.stabilizer G x ∈ ℱ

@[grind =]
theorem hasIsotropyIn_iff (G : Type*) {X : Type*} [Group G] [MulAction G X]
    (ℱ : Set (Subgroup G)) (S : Set X) :
    HasIsotropyIn G ℱ S ↔ ∀ x ∈ S, MulAction.stabilizer G x ∈ ℱ := Iff.rfl

/-- When stabilizers along $S \subseteq X$ are closed in $G$, $S$ has isotropy in
$\mathcal{P}(G)$ if and only if $S$ is disjoint from the fixed-point set $X^G$. -/
theorem hasIsotropyIn_properClosedSubgroups_iff_disjoint {G X : Type*} [Group G]
    [TopologicalSpace G] [MulAction G X] {S : Set X}
    (hclosed : ∀ x ∈ S, IsClosed (MulAction.stabilizer G x : Set G)) :
    HasIsotropyIn G (properClosedSubgroups G) S ↔ Disjoint S (MulAction.fixedPoints G X) := by
  rw [hasIsotropyIn_iff, Set.disjoint_left]
  refine ⟨fun h x hxS hxG ↦ (h x hxS).2 ?_, fun h x hxS ↦ ⟨hclosed x hxS, fun htop ↦ h hxS ?_⟩⟩
  · rw [eq_top_iff]; intro g _; exact hxG g
  · intro g; exact MulAction.mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top g)

/-- `[Nontrivial]` positive witness for `IsIsotropyFamily`: $\mathcal{P}(\mathbb{R}^\times)$ on
the topological group $\mathbb{R}^\times$. -/
theorem exists_nontrivial_isIsotropyFamily :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (ℱ : Set (Subgroup G)),
      Nontrivial G ∧ ℱ.Nonempty ∧ IsIsotropyFamily ℱ := by
  have hne : (1 : ℝˣ) ≠ -1 := fun h ↦ by
    have hv : (1 : ℝ) = -1 := by simpa using congrArg Units.val h
    linarith
  have hbot_ne : (⊥ : Subgroup ℝˣ) ≠ ⊤ := fun h ↦ hne.symm <| Subgroup.mem_bot.mp <|
    h ▸ Subgroup.mem_top (-1 : ℝˣ)
  exact ⟨ℝˣ, inferInstance, inferInstance, properClosedSubgroups ℝˣ, ⟨⟨1, -1, hne⟩⟩,
    ⟨⊥, Subgroup.coe_bot (G := ℝˣ) ▸ isClosed_singleton, hbot_ne⟩,
    isIsotropyFamily_properClosedSubgroups ℝˣ⟩

/-- `[Nontrivial]` negative witness for `IsIsotropyFamily`: $\{\top\}$ is not a closed isotropy
family on $\mathbb{R}^\times$. -/
theorem exists_nontrivial_not_isIsotropyFamily :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (ℱ : Set (Subgroup G)),
      Nontrivial G ∧ ¬ IsIsotropyFamily ℱ := by
  have hne : (1 : ℝˣ) ≠ -1 := fun h ↦ by
    have hv : (1 : ℝ) = -1 := by simpa using congrArg Units.val h
    linarith
  have hbot_ne : (⊥ : Subgroup ℝˣ) ≠ ⊤ := fun h ↦ hne.symm <| Subgroup.mem_bot.mp <|
    h ▸ Subgroup.mem_top (-1 : ℝˣ)
  refine ⟨ℝˣ, inferInstance, inferInstance, {(⊤ : Subgroup ℝˣ)}, ⟨⟨1, -1, hne⟩⟩, fun h ↦ ?_⟩
  have hbot : (⊥ : Subgroup ℝˣ) ∈ ({(⊤ : Subgroup ℝˣ)} : Set (Subgroup ℝˣ)) :=
    h.2.1 (mem_singleton ⊤) (Subgroup.coe_bot (G := ℝˣ) ▸ isClosed_singleton) bot_le
  exact hbot_ne (mem_singleton_iff.mp hbot)

end IsotropyFamilies

/-! ### 2. Equivariant Actions and Fixed Loci of `TauCeti.UnreducedSuspension` -/

section UnreducedSuspensionEquivariant

/-- Induced action of $G$ on `TauCeti.UnreducedSuspension E` fixing `north` and `south` and
acting via $g \cdot [t, e] = [t, g \cdot e]$ on cylinder classes. -/
scoped instance instMulActionUnreducedSuspension {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] :
    MulAction G (TauCeti.UnreducedSuspension E) where
  smul g z := TauCeti.UnreducedSuspension.map ⟨fun e ↦ g • e, continuous_const_smul g⟩ z
  one_smul z := by
    have hid : (⟨fun e : E ↦ (1 : G) • e, continuous_const_smul 1⟩ : C(E, E)) =
        ContinuousMap.id E := by ext e; exact one_smul G e
    change TauCeti.UnreducedSuspension.map _ z = z
    rw [hid, TauCeti.UnreducedSuspension.map_id]; rfl
  mul_smul g₁ g₂ z := by
    have hmul : (⟨fun e : E ↦ (g₁ * g₂) • e, continuous_const_smul (g₁ * g₂)⟩ : C(E, E)) =
        (⟨fun e : E ↦ g₁ • e, continuous_const_smul g₁⟩ : C(E, E)).comp
          ⟨fun e : E ↦ g₂ • e, continuous_const_smul g₂⟩ := by
      ext e; exact mul_smul g₁ g₂ e
    change TauCeti.UnreducedSuspension.map _ z =
      TauCeti.UnreducedSuspension.map _ (TauCeti.UnreducedSuspension.map _ z)
    rw [hmul, TauCeti.UnreducedSuspension.map_comp]; rfl

@[simp]
theorem smul_unreducedSuspension_north {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] (g : G) :
    g • (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension E) =
      TauCeti.UnreducedSuspension.north :=
  TauCeti.UnreducedSuspension.map_north ⟨fun e ↦ g • e, continuous_const_smul g⟩

@[simp]
theorem smul_unreducedSuspension_south {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] (g : G) :
    g • (TauCeti.UnreducedSuspension.south : TauCeti.UnreducedSuspension E) =
      TauCeti.UnreducedSuspension.south :=
  TauCeti.UnreducedSuspension.map_south ⟨fun e ↦ g • e, continuous_const_smul g⟩

@[simp]
theorem smul_unreducedSuspension_mk {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] (g : G) (t : I) (e : E) :
    g • TauCeti.UnreducedSuspension.mk (t, e) =
      TauCeti.UnreducedSuspension.mk (t, g • e) :=
  TauCeti.UnreducedSuspension.map_mk ⟨fun e ↦ g • e, continuous_const_smul g⟩ (t, e)

/-- Continuous $G$-action on the unreduced suspension `TauCeti.UnreducedSuspension E` induced by a
continuous $G$-action on $E$. -/
scoped instance instContinuousConstSMulUnreducedSuspension {G E : Type*} [Group G]
    [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E] :
    ContinuousConstSMul G (TauCeti.UnreducedSuspension E) where
  continuous_const_smul g :=
    (TauCeti.UnreducedSuspension.map ⟨fun e ↦ g • e, continuous_const_smul g⟩).continuous

/-- Characterization of $H$-fixed points in `TauCeti.UnreducedSuspension E`. -/
theorem mem_fixedPoints_unreducedSuspension_iff {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] (H : Subgroup G)
    (z : TauCeti.UnreducedSuspension E) :
    z ∈ MulAction.fixedPoints H (TauCeti.UnreducedSuspension E) ↔
      z = TauCeti.UnreducedSuspension.north ∨ z = TauCeti.UnreducedSuspension.south ∨
        ∃ (t : I) (e : E), t ≠ 0 ∧ t ≠ 1 ∧ e ∈ MulAction.fixedPoints H E ∧
          z = TauCeti.UnreducedSuspension.mk (t, e) := by
  constructor
  · intro hz
    induction z using TauCeti.UnreducedSuspension.inductionOn with
    | north => exact Or.inl rfl
    | south => exact Or.inr (Or.inl rfl)
    | mk p =>
      rcases p with ⟨t, e⟩
      by_cases ht0 : t = 0
      · subst ht0; exact Or.inl (TauCeti.UnreducedSuspension.mk_zero e)
      · by_cases ht1 : t = 1
        · subst ht1; exact Or.inr (Or.inl (TauCeti.UnreducedSuspension.mk_one e))
        · refine Or.inr (Or.inr ⟨t, e, ht0, ht1, fun h ↦ ?_, rfl⟩)
          have hfix : TauCeti.UnreducedSuspension.mk (t, (h : G) • e) =
              TauCeti.UnreducedSuspension.mk (t, e) := by
            have hz' := hz h
            rwa [Subgroup.smul_def, smul_unreducedSuspension_mk] at hz'
          rcases TauCeti.UnreducedSuspension.mk_eq_mk_iff.mp hfix with heq | ⟨h0, _⟩ | ⟨h1, _⟩
          · exact (Prod.ext_iff.mp heq).2
          · exact False.elim (ht0 h0)
          · exact False.elim (ht1 h1)
  · rintro (rfl | rfl | ⟨t, e, _, _, he, rfl⟩) h
    · rw [Subgroup.smul_def, smul_unreducedSuspension_north]
    · rw [Subgroup.smul_def, smul_unreducedSuspension_south]
    · rw [Subgroup.smul_def, smul_unreducedSuspension_mk]
      exact congrArg (fun u ↦ TauCeti.UnreducedSuspension.mk (t, u)) (he h)

/-- When $E^G = \emptyset$, $(\overline{\Sigma} E)^G$ consists strictly of `{north, south}` and
is homeomorphic to `Bool` ($S^0$, sending `north ↦ true` and `south ↦ false`). -/
def unreducedSuspensionFixedHomeomorphBool {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E]
    (hemp : IsEmpty (MulAction.fixedPoints G E)) :
    MulAction.fixedPoints G (TauCeti.UnreducedSuspension E) ≃ₜ Bool where
  toFun z := decide (TauCeti.UnreducedSuspension.height E z.1 = 0)
  invFun b :=
    if b then ⟨TauCeti.UnreducedSuspension.north, fun g ↦ smul_unreducedSuspension_north g⟩
    else ⟨TauCeti.UnreducedSuspension.south, fun g ↦ smul_unreducedSuspension_south g⟩
  left_inv z := by
    have hzH : z.1 ∈ MulAction.fixedPoints (⊤ : Subgroup G) (TauCeti.UnreducedSuspension E) :=
      fun h ↦ z.2 h.1
    rcases (mem_fixedPoints_unreducedSuspension_iff ⊤ z.1).mp hzH with hN | hS | ⟨_, e, _, _, he, _⟩
    · apply Subtype.ext; simp [hN]
    · apply Subtype.ext; simp [hS, (zero_ne_one : (0 : I) ≠ 1).symm]
    · exact False.elim (hemp.false ⟨e, fun g ↦ he ⟨g, Subgroup.mem_top g⟩⟩)
  right_inv b := by cases b <;> simp [(zero_ne_one : (0 : I) ≠ 1).symm]
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro S _
    let hmap : C(MulAction.fixedPoints G (TauCeti.UnreducedSuspension E), I) :=
      (TauCeti.UnreducedSuspension.height E).comp ⟨Subtype.val, continuous_subtype_val⟩
    have hval : ∀ z : MulAction.fixedPoints G (TauCeti.UnreducedSuspension E),
        hmap z = 0 ∨ hmap z = 1 := by
      intro z
      have hzH : z.1 ∈ MulAction.fixedPoints (⊤ : Subgroup G) (TauCeti.UnreducedSuspension E) :=
        fun h ↦ z.2 h.1
      rcases (mem_fixedPoints_unreducedSuspension_iff ⊤ z.1).mp hzH with
        hN | hS | ⟨_, e, _, _, he, _⟩
      · left; simp [hmap, hN]
      · right; simp [hmap, hS]
      · exact False.elim (hemp.false ⟨e, fun g ↦ he ⟨g, Subgroup.mem_top g⟩⟩)
    by_cases hT : true ∈ S <;> by_cases hF : false ∈ S
    · convert isClosed_univ; ext z
      simp only [mem_preimage, mem_univ, iff_true]
      cases hb : decide (TauCeti.UnreducedSuspension.height E z.1 = 0)
      · exact hF
      · exact hT
    · have hpre : (fun z : MulAction.fixedPoints G (TauCeti.UnreducedSuspension E) ↦
          decide (TauCeti.UnreducedSuspension.height E z.1 = 0)) ⁻¹' S = hmap ⁻¹' {0} := by
        ext z; rcases hval z with h0 | h1
        · change decide (hmap z = 0) ∈ S ↔ hmap z = 0; simp [h0, hT]
        · change decide (hmap z = 0) ∈ S ↔ hmap z = 0
          simp [h1, (zero_ne_one : (0 : I) ≠ 1).symm, hF]
      rw [hpre]; exact isClosed_singleton.preimage hmap.continuous
    · have hpre : (fun z : MulAction.fixedPoints G (TauCeti.UnreducedSuspension E) ↦
          decide (TauCeti.UnreducedSuspension.height E z.1 = 0)) ⁻¹' S = hmap ⁻¹' {1} := by
        ext z; rcases hval z with h0 | h1
        · change decide (hmap z = 0) ∈ S ↔ hmap z = 1
          simp [h0, (zero_ne_one : (0 : I) ≠ 1), hT]
        · change decide (hmap z = 0) ∈ S ↔ hmap z = 1; simp [h1, hF]
      rw [hpre]; exact isClosed_singleton.preimage hmap.continuous
    · convert isClosed_empty; ext z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      cases hb : decide (TauCeti.UnreducedSuspension.height E z.1 = 0)
      · exact hF
      · exact hT
  continuous_invFun := continuous_of_discreteTopology

@[simp]
theorem unreducedSuspensionFixedHomeomorphBool_north {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E]
    (hemp : IsEmpty (MulAction.fixedPoints G E)) :
    unreducedSuspensionFixedHomeomorphBool hemp
      ⟨TauCeti.UnreducedSuspension.north, fun g ↦ smul_unreducedSuspension_north g⟩ = true := by
  simp [unreducedSuspensionFixedHomeomorphBool]

@[simp]
theorem unreducedSuspensionFixedHomeomorphBool_south {G E : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E]
    (hemp : IsEmpty (MulAction.fixedPoints G E)) :
    unreducedSuspensionFixedHomeomorphBool hemp
      ⟨TauCeti.UnreducedSuspension.south, fun g ↦ smul_unreducedSuspension_south g⟩ = false := by
  simp [unreducedSuspensionFixedHomeomorphBool, (zero_ne_one : (0 : I) ≠ 1).symm]

/-- For any universal proper classifying space $E\mathcal{P}(G)$,
$(\overline{\Sigma} E\mathcal{P}(G))^G \simeq_t \mathrm{Bool}$ ($S^0$). -/
def unreducedSuspensionClassifyingProperFixedHomeomorphBool {G E : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]
    (hE : TauCeti.IsClosedClassifyingGSpace (properClosedSubgroups G) E) :
    MulAction.fixedPoints G (TauCeti.UnreducedSuspension E) ≃ₜ Bool :=
  unreducedSuspensionFixedHomeomorphBool
    ⟨fun x ↦ (hE.2 ⊤ isClosed_univ (top_notMem_properClosedSubgroups G)).false
      ⟨x.1, fun h ↦ x.2 h.1⟩⟩

/-- Canonical homeomorphism $\overline{\Sigma}(\mathrm{PUnit}) \simeq_t [0, 1]$ given by height. -/
def unreducedSuspensionPUnitHomeomorphI : TauCeti.UnreducedSuspension PUnit ≃ₜ I where
  toFun := TauCeti.UnreducedSuspension.height PUnit
  invFun t := TauCeti.UnreducedSuspension.mk (t, PUnit.unit)
  left_inv z := by
    induction z using TauCeti.UnreducedSuspension.inductionOn with
    | north => simp
    | south => simp
    | mk p => rcases p with ⟨t, ⟨⟩⟩; simp
  right_inv t := by simp
  continuous_toFun := (TauCeti.UnreducedSuspension.height PUnit).continuous
  continuous_invFun :=
    TauCeti.UnreducedSuspension.mk.continuous.comp (continuous_id.prodMk continuous_const)

/-- `TauCeti.UnreducedSuspension PUnit` is contractible (`[0, 1]` is convex and nonempty). -/
theorem contractibleSpace_unreducedSuspension_punit :
    ContractibleSpace (TauCeti.UnreducedSuspension PUnit) := by
  have hconv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
  have hI : ContractibleSpace I := Convex.contractibleSpace hconv hne
  exact @Homeomorph.contractibleSpace _ _ _ _ hI unreducedSuspensionPUnitHomeomorphI

/-- Whenever $X$ is contractible, its unreduced suspension $\overline{\Sigma} X$ is contractible. -/
theorem contractibleSpace_unreducedSuspension_of_contractibleSpace (X : Type*)
    [TopologicalSpace X] [ContractibleSpace X] :
    ContractibleSpace (TauCeti.UnreducedSuspension X) := by
  obtain ⟨heq⟩ := ContractibleSpace.hequiv_unit X
  have hunit : ContractibleSpace (TauCeti.UnreducedSuspension Unit) :=
    contractibleSpace_unreducedSuspension_punit
  exact @ContinuousMap.HomotopyEquiv.contractibleSpace _ _ _ _ hunit
    heq.unreducedSuspensionCongr

/-- On a compact Hausdorff $G$-space $E$, $\overline{\Sigma}(E^H)$ is homeomorphic to
$(\overline{\Sigma} E)^H$. -/
def unreducedSuspensionFixedSubspaceHomeomorph {G E : Type*} [Group G] [TopologicalSpace E]
    [CompactSpace E] [T2Space E] [MulAction G E] [ContinuousConstSMul G E] (H : Subgroup G) :
    TauCeti.UnreducedSuspension (MulAction.fixedPoints H E) ≃ₜ
      MulAction.fixedPoints H (TauCeti.UnreducedSuspension E) := by
  have hclosed : IsClosed (MulAction.fixedPoints H E : Set E) := by
    have heq : (MulAction.fixedPoints H E : Set E) = ⋂ h : H, {e : E | (h : G) • e = e} := by
      ext e; simp [MulAction.mem_fixedPoints]
    rw [heq]
    exact isClosed_iInter fun h ↦ isClosed_eq (continuous_const_smul (h : G)) continuous_id
  have hcomp : CompactSpace (MulAction.fixedPoints H E) := isCompact_iff_compactSpace.mp
    hclosed.isCompact
  let incl : C(MulAction.fixedPoints H E, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hfwd_mem : ∀ z : TauCeti.UnreducedSuspension (MulAction.fixedPoints H E),
      TauCeti.UnreducedSuspension.map incl z ∈
        MulAction.fixedPoints H (TauCeti.UnreducedSuspension E) := by
    intro z
    induction z using TauCeti.UnreducedSuspension.inductionOn with
    | north => intro h; rw [TauCeti.UnreducedSuspension.map_north, Subgroup.smul_def,
        smul_unreducedSuspension_north]
    | south => intro h; rw [TauCeti.UnreducedSuspension.map_south, Subgroup.smul_def,
        smul_unreducedSuspension_south]
    | mk p =>
      intro h
      rw [TauCeti.UnreducedSuspension.map_mk, Subgroup.smul_def, smul_unreducedSuspension_mk]
      exact congrArg (fun u ↦ TauCeti.UnreducedSuspension.mk (p.1, u)) (p.2.2 h)
  let fwd : C(TauCeti.UnreducedSuspension (MulAction.fixedPoints H E),
      MulAction.fixedPoints H (TauCeti.UnreducedSuspension E)) :=
    ⟨fun z ↦ ⟨TauCeti.UnreducedSuspension.map incl z, hfwd_mem z⟩,
      ((TauCeti.UnreducedSuspension.map incl).continuous).subtype_mk hfwd_mem⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd ?_) fwd.continuous
  refine ⟨fun z₁ z₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hval : TauCeti.UnreducedSuspension.map incl z₁ =
        TauCeti.UnreducedSuspension.map incl z₂ := congrArg Subtype.val h
    induction z₁ using TauCeti.UnreducedSuspension.inductionOn with
    | north =>
      induction z₂ using TauCeti.UnreducedSuspension.inductionOn with
      | north => rfl
      | south =>
        simp only [TauCeti.UnreducedSuspension.map_north,
          TauCeti.UnreducedSuspension.map_south] at hval
        exact False.elim (TauCeti.UnreducedSuspension.north_ne_south hval)
      | mk q =>
        simp only [TauCeti.UnreducedSuspension.map_north,
          TauCeti.UnreducedSuspension.map_mk] at hval
        have hq0 : q.1 = 0 := (TauCeti.UnreducedSuspension.mk_eq_north_iff (X := E)).mp hval.symm
        rw [show q = (0, q.2) from Prod.ext hq0 rfl, TauCeti.UnreducedSuspension.mk_zero]
    | south =>
      induction z₂ using TauCeti.UnreducedSuspension.inductionOn with
      | north =>
        simp only [TauCeti.UnreducedSuspension.map_south,
          TauCeti.UnreducedSuspension.map_north] at hval
        exact False.elim (TauCeti.UnreducedSuspension.south_ne_north hval)
      | south => rfl
      | mk q =>
        simp only [TauCeti.UnreducedSuspension.map_south,
          TauCeti.UnreducedSuspension.map_mk] at hval
        have hq1 : q.1 = 1 := (TauCeti.UnreducedSuspension.mk_eq_south_iff (X := E)).mp hval.symm
        rw [show q = (1, q.2) from Prod.ext hq1 rfl, TauCeti.UnreducedSuspension.mk_one]
    | mk p =>
      induction z₂ using TauCeti.UnreducedSuspension.inductionOn with
      | north =>
        simp only [TauCeti.UnreducedSuspension.map_mk,
          TauCeti.UnreducedSuspension.map_north] at hval
        have hp0 : p.1 = 0 := (TauCeti.UnreducedSuspension.mk_eq_north_iff (X := E)).mp hval
        rw [show p = (0, p.2) from Prod.ext hp0 rfl, TauCeti.UnreducedSuspension.mk_zero]
      | south =>
        simp only [TauCeti.UnreducedSuspension.map_mk,
          TauCeti.UnreducedSuspension.map_south] at hval
        have hp1 : p.1 = 1 := (TauCeti.UnreducedSuspension.mk_eq_south_iff (X := E)).mp hval
        rw [show p = (1, p.2) from Prod.ext hp1 rfl, TauCeti.UnreducedSuspension.mk_one]
      | mk q =>
        simp only [TauCeti.UnreducedSuspension.map_mk] at hval
        rcases TauCeti.UnreducedSuspension.mk_eq_mk_iff.mp hval with heq | ⟨hp0, hq0⟩ | ⟨hp1, hq1⟩
        · rcases p with ⟨tp, ep⟩; rcases q with ⟨tq, eq⟩
          rcases Prod.ext_iff.mp heq with ⟨rfl, hev⟩
          exact congrArg (fun u ↦ TauCeti.UnreducedSuspension.mk (tp, u)) (Subtype.ext hev)
        · rw [show p = (0, p.2) from Prod.ext hp0 rfl, show q = (0, q.2) from Prod.ext hq0 rfl]
          simp
        · rw [show p = (1, p.2) from Prod.ext hp1 rfl, show q = (1, q.2) from Prod.ext hq1 rfl]
          simp
  · rcases (mem_fixedPoints_unreducedSuspension_iff H y.1).mp y.2 with
      hN | hS | ⟨t, e, _, _, he, hy⟩
    · exact ⟨TauCeti.UnreducedSuspension.north, Subtype.ext (by simpa [fwd] using hN.symm)⟩
    · exact ⟨TauCeti.UnreducedSuspension.south, Subtype.ext (by simpa [fwd] using hS.symm)⟩
    · exact ⟨TauCeti.UnreducedSuspension.mk (t, ⟨e, he⟩),
        Subtype.ext (by simpa [fwd, incl] using hy.symm)⟩

/-- On a compact Hausdorff $G$-space $E$, whenever $E^H$ is contractible,
$(\overline{\Sigma} E)^H$ is contractible. -/
theorem contractibleSpace_fixedPoints_unreducedSuspension {G E : Type*} [Group G]
    [TopologicalSpace E] [CompactSpace E] [T2Space E] [MulAction G E] [ContinuousConstSMul G E]
    (H : Subgroup G) [ContractibleSpace (MulAction.fixedPoints H E)] :
    ContractibleSpace (MulAction.fixedPoints H (TauCeti.UnreducedSuspension E)) := by
  have : ContractibleSpace (TauCeti.UnreducedSuspension (MulAction.fixedPoints H E)) :=
    contractibleSpace_unreducedSuspension_of_contractibleSpace (MulAction.fixedPoints H E)
  exact (unreducedSuspensionFixedSubspaceHomeomorph H).symm.contractibleSpace

end UnreducedSuspensionEquivariant

/-! ### 3. Representation Spheres `OnePoint W` and Euler-Class Nullhomotopy Dichotomy -/

section RepresentationSpheres

/-- The $R$-submodule $W^G \le W$ of $G$-fixed vectors in an $R$-linear $G$-representation $W$. -/
def fixedPointSubmodule (R G W : Type*) [Semiring R] [Group G] [AddCommMonoid W] [Module R W]
    [DistribMulAction G W] [SMulCommClass G R W] : Submodule R W where
  carrier := MulAction.fixedPoints G W
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  smul_mem' r x hx g := by rw [smul_comm, hx g]

@[grind =]
theorem mem_fixedPointSubmodule_iff {R G W : Type*} [Semiring R] [Group G] [AddCommMonoid W]
    [Module R W] [DistribMulAction G W] [SMulCommClass G R W] (w : W) :
    w ∈ fixedPointSubmodule R G W ↔ ∀ g : G, g • w = w := Iff.rfl

/-- Pointed $G$-action on the Alexandroff one-point compactification $S^W = \mathrm{OnePoint}\,W$
fixing $\infty$ and acting via $G$ on $W$. -/
scoped instance instMulActionOnePoint (G W : Type*) [Group G] [MulAction G W] :
    MulAction G (OnePoint W) where
  smul g x := match x with
    | ∞ => ∞
    | (w : W) => ↑(g • w)
  one_smul x := match x with
    | ∞ => rfl
    | (w : W) => congrArg OnePoint.some (one_smul G w)
  mul_smul g₁ g₂ x := match x with
    | ∞ => rfl
    | (w : W) => congrArg OnePoint.some (mul_smul g₁ g₂ w)

@[simp, grind =]
theorem smul_onePoint_infty (G W : Type*) [Group G] [MulAction G W] (g : G) :
    g • (∞ : OnePoint W) = ∞ := rfl

@[simp, grind =]
theorem smul_onePoint_coe (G W : Type*) [Group G] [MulAction G W] (g : G) (w : W) :
    g • (w : OnePoint W) = ↑(g • w) := rfl

/-- Canonical pointed bijection $S^{W^G} \simeq (S^W)^G$. -/
@[expose]
def onePointFixedEquiv (G W : Type*) [Group G] [MulAction G W] :
    OnePoint (MulAction.fixedPoints G W) ≃ MulAction.fixedPoints G (OnePoint W) where
  toFun x := match x with
    | ∞ => ⟨∞, fun _ ↦ rfl⟩
    | (w : MulAction.fixedPoints G W) =>
        ⟨(w.1 : OnePoint W), fun g ↦ congrArg OnePoint.some (w.2 g)⟩
  invFun y :=
    match hy : y.1 with
    | ∞ => ∞
    | (w : W) => ↑(⟨w, fun g ↦ OnePoint.coe_eq_coe.mp (by
        have hg := y.2 g
        rw [hy] at hg
        exact hg)⟩ : MulAction.fixedPoints G W)
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with ⟨_ | w, hy⟩
    · rfl
    · apply Subtype.ext; rfl

@[simp]
theorem onePointFixedEquiv_infty (G W : Type*) [Group G] [MulAction G W] :
    ((onePointFixedEquiv G W ∞) : OnePoint W) = ∞ := rfl

@[simp]
theorem onePointFixedEquiv_coe (G W : Type*) [Group G] [MulAction G W]
    (w : MulAction.fixedPoints G W) :
    ((onePointFixedEquiv G W ↑w) : OnePoint W) = ↑w.1 := rfl

/-- On a finite-dimensional real normed $G$-representation $W$ with continuous linear $G$-action,
$S^{W^G}$ is homeomorphic to $(S^W)^G$. -/
def onePointFixedHomeomorph (G W : Type*) [Group G] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W] :
    OnePoint (fixedPointSubmodule ℝ G W) ≃ₜ MulAction.fixedPoints G (OnePoint W) := by
  let F : Submodule ℝ W := fixedPointSubmodule ℝ G W
  have hFclosed : IsClosed (F : Set W) := F.isClosed_of_finiteDimensional
  have hcmap_cont : Continuous (OnePoint.map (Subtype.val : F → W)) := by
    rw [continuous_def]
    intro s hs
    rcases OnePoint.isOpen_def.mp hs with ⟨hcomp, hopen⟩
    have hpre : ((↑) ⁻¹' (OnePoint.map (Subtype.val : F → W) ⁻¹' s) : Set F) =
        Subtype.val ⁻¹' ((↑) ⁻¹' s : Set W) := rfl
    refine OnePoint.isOpen_def.mpr ⟨fun hinf ↦ ?_, hpre ▸ hopen.preimage continuous_subtype_val⟩
    have hcompl : ((↑) ⁻¹' (OnePoint.map (Subtype.val : F → W) ⁻¹' s) : Set F)ᶜ =
        Subtype.val ⁻¹' (((↑) ⁻¹' s : Set W)ᶜ) := rfl
    rw [hcompl]
    exact hFclosed.isClosedEmbedding_subtypeVal.isCompact_preimage (hcomp hinf)
  let cmap : C(OnePoint F, OnePoint W) := ⟨OnePoint.map Subtype.val, hcmap_cont⟩
  have hfwd_mem : ∀ x : OnePoint F, cmap x ∈ MulAction.fixedPoints G (OnePoint W) := by
    intro x
    cases x with
    | infty => intro g; rfl
    | coe w => intro g; exact congrArg OnePoint.some (w.2 g)
  let fwd : C(OnePoint F, MulAction.fixedPoints G (OnePoint W)) :=
    ⟨fun x ↦ ⟨cmap x, hfwd_mem x⟩, cmap.continuous.subtype_mk hfwd_mem⟩
  refine Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective fwd ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩) fwd.continuous
  · have hv : OnePoint.map Subtype.val a = OnePoint.map Subtype.val b := congrArg Subtype.val h
    cases a with
    | infty =>
      cases b with | infty => rfl | coe w => exact False.elim (OnePoint.infty_ne_coe w.1 hv)
    | coe v =>
      cases b with
      | infty => exact False.elim (OnePoint.coe_ne_infty v.1 hv)
      | coe w =>
        rw [OnePoint.map_some, OnePoint.map_some, OnePoint.coe_eq_coe] at hv
        exact congrArg OnePoint.some (Subtype.ext hv)
  · rcases y with ⟨yval, hy⟩
    cases yval with
    | infty => exact ⟨∞, rfl⟩
    | coe w => exact ⟨↑(⟨w, fun g ↦ OnePoint.coe_eq_coe.mp (hy g)⟩ : F), rfl⟩

/-- Pointed Euler inclusion $S^0 = \mathrm{Bool} \to S^U$ sending `false ↦ ∞` and `true ↦ 0`. -/
@[expose]
def onePointEulerMap (U : Type*) [Zero U] [TopologicalSpace U] : C(Bool, OnePoint U) :=
  ⟨fun b ↦ if b then ((0 : U) : OnePoint U) else ∞, continuous_of_discreteTopology⟩

@[simp, grind =]
theorem onePointEulerMap_false (U : Type*) [Zero U] [TopologicalSpace U] :
    onePointEulerMap U false = ∞ := rfl

@[simp, grind =]
theorem onePointEulerMap_true (U : Type*) [Zero U] [TopologicalSpace U] :
    onePointEulerMap U true = ((0 : U) : OnePoint U) := rfl

/-- Constant basepoint map $S^0 = \mathrm{Bool} \to S^U$ sending everything to $\infty$. -/
@[expose]
def onePointBaseMap (U : Type*) [TopologicalSpace U] : C(Bool, OnePoint U) :=
  ⟨fun _ ↦ ∞, continuous_const⟩

@[simp, grind =]
theorem onePointBaseMap_apply (U : Type*) [TopologicalSpace U] (b : Bool) :
    onePointBaseMap U b = ∞ := rfl

/-- **Topological Euler-class vanishing dichotomy**: on a real normed space $U$, the pointed Euler
inclusion `onePointEulerMap U : C(Bool, OnePoint U)` is homotopic rel `{false}` to the basepoint
map `onePointBaseMap U` if and only if `Nontrivial U` ($U \neq \{0\}$). -/
theorem homotopicRel_onePointEulerMap_iff_nontrivial (U : Type*) [NormedAddCommGroup U]
    [NormedSpace ℝ U] :
    (onePointEulerMap U).HomotopicRel (onePointBaseMap U) {false} ↔ Nontrivial U := by
  constructor
  · rintro ⟨H⟩
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hopen0 : IsOpen ({((0 : U) : OnePoint U)} : Set (OnePoint U)) := by
      have huniv : ({((0 : U) : OnePoint U)} : Set (OnePoint U)) =
          OnePoint.some '' (univ : Set U) := by
        ext z; cases z with
        | infty => simp
        | coe u => simp [Subsingleton.elim u 0]
      rw [huniv]
      exact (OnePoint.isOpenEmbedding_coe (X := U)).isOpenMap univ isOpen_univ
    have hopenInf : IsOpen ({(∞ : OnePoint U)} : Set (OnePoint U)) := by
      have hsing : ({(∞ : OnePoint U)} : Set (OnePoint U)) =
          (OnePoint.some '' (univ : Set U) : Set (OnePoint U))ᶜ := by ext z; cases z <;> simp
      rw [hsing, OnePoint.isOpen_compl_image_coe]
      exact ⟨isClosed_univ, (Set.toFinite univ).isCompact⟩
    let γ : C(I, OnePoint U) := ⟨fun t ↦ H (t, true),
      H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
      (convex_Icc (0 : ℝ) 1).isPreconnected
    have hconn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have hcov : range γ ⊆ {((0 : U) : OnePoint U)} ∪ {(∞ : OnePoint U)} := by
      rintro _ ⟨t, rfl⟩
      cases hgt : γ t with
      | infty => exact Or.inr rfl
      | coe u => left; simp [Subsingleton.elim u 0]
    have h0mem : ((0 : U) : OnePoint U) ∈ range γ := ⟨0, by simp [γ]⟩
    have hInfmem : (∞ : OnePoint U) ∈ range γ := ⟨1, by simp [γ]⟩
    have hdisj : range γ ∩ ({((0 : U) : OnePoint U)} ∩ {(∞ : OnePoint U)}) = ∅ := by
      ext z; simp
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn _ _ hopen0 hopenInf hcov hdisj with
      hsub0 | hsubInf
    · exact OnePoint.infty_ne_coe 0 (mem_singleton_iff.mp (hsub0 hInfmem))
    · exact OnePoint.coe_ne_infty 0 (mem_singleton_iff.mp (hsubInf h0mem))
  · intro hnt
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : U)
    have hnorm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let ray : I → OnePoint U := fun t ↦
      if (t : ℝ) = 1 then ∞ else ↑(((t : ℝ) / (1 - (t : ℝ))) • v₀)
    have hray_cont : Continuous ray := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht1 : (t : ℝ) = 1
      · have hray_t : ray t = ∞ := by simp only [ray, ht1, ↓reduceIte]
        rw [ContinuousAt, hray_t]
        refine OnePoint.le_nhds_infty.mpr fun K _ hKcomp ↦ ?_
        rcases hKcomp.isBounded.subset_closedBall 0 with ⟨R, hR⟩
        let δ : ℝ := ‖v₀‖ / (max R 0 + 1 + ‖v₀‖)
        have hδ : 0 < δ := div_pos hnorm (by positivity)
        change ray ⁻¹' ((↑) '' Kᶜ ∪ {∞}) ∈ 𝓝 t
        filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
        by_cases hs1 : (s : ℝ) = 1
        · right; simp only [ray, hs1, ↓reduceIte, mem_singleton_iff]
        · left
          simp only [ray, hs1, ↓reduceIte]
          refine ⟨((s : ℝ) / (1 - (s : ℝ))) • v₀, fun hmemK ↦ ?_, rfl⟩
          have hball := hR hmemK
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          revert hball
          rw [imp_false, not_le]
          have hlt1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
          have h1s : 0 < 1 - (s : ℝ) := sub_pos.mpr hlt1
          have hdist : 1 - (s : ℝ) < δ := by
            have hd' : |(s : ℝ) - 1| < δ :=
              by simpa [Subtype.dist_eq, Real.dist_eq, ht1] using hs
            have habs : |(s : ℝ) - 1| = 1 - (s : ℝ) := by rw [abs_sub_comm, abs_of_pos h1s]
            linarith
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg s.2.1 h1s.le)]
          have hmul : (max R 0 + 1) * (1 - (s : ℝ)) < (s : ℝ) * ‖v₀‖ := by
            have hdenom : 0 < max R 0 + 1 + ‖v₀‖ := by positivity
            have h1 : (1 - (s : ℝ)) * (max R 0 + 1 + ‖v₀‖) < ‖v₀‖ :=
              (lt_div_iff₀ hdenom).mp hdist
            nlinarith
          have hdiv : max R 0 + 1 < (s : ℝ) / (1 - (s : ℝ)) * ‖v₀‖ := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ h1s]
            linarith
          exact lt_of_le_of_lt (le_max_left R 0) (lt_trans (lt_add_one _) hdiv)
      · have hne : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        let floc : I → OnePoint U := fun s ↦ ↑(((s : ℝ) / (1 - (s : ℝ))) • v₀)
        have hfloc : ContinuousAt floc t := by
          refine OnePoint.continuous_coe.continuousAt.comp ?_
          exact ((continuous_subtype_val.continuousAt.div
            (continuousAt_const.sub continuous_subtype_val.continuousAt) hne).smul
            continuousAt_const)
        refine hfloc.congr ?_
        filter_upwards [isOpen_ne.mem_nhds (show t ≠ 1 from fun h ↦ ht1 (congrArg Subtype.val h))]
          with s hs
        have hs1 : (s : ℝ) ≠ 1 := fun h ↦ hs (Subtype.ext h)
        simp only [ray, floc, hs1, ↓reduceIte]
    refine ⟨{
      toFun := fun p ↦ if p.2 then ray p.1 else ∞
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        rintro ⟨t, b⟩
        cases b
        · have hc : Continuous fun _ : I × Bool ↦ (∞ : OnePoint U) := continuous_const
          refine hc.continuousAt.congr ?_
          filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
            (by simp : (t, false).2 ≠ true)] with q hq
          cases hq2 : q.2
          · simp
          · exact False.elim (hq hq2)
        · refine (hray_cont.comp continuous_fst).continuousAt.congr ?_
          filter_upwards [(isOpen_compl_singleton.preimage continuous_snd).mem_nhds
            (by simp : (t, true).2 ≠ false)] with q hq
          cases hq2 : q.2 <;> [exact (hq hq2).elim; simp]
      map_zero_left := fun b ↦ by cases b <;> simp [ray]
      map_one_left := fun b ↦ by cases b <;> simp [ray]
      prop' := fun t b hb ↦ by rw [mem_singleton_iff.mp hb]; rfl }⟩

/-- Equivariant fixed-point corollary: on a finite-dimensional real normed $G$-representation $W$,
the fixed-point Euler inclusion $S^0 \to (S^W)^G$ is pointed-nullhomotopic in $(S^W)^G$ if and
only if $W^G \neq \{0\}$. -/
theorem homotopicRel_fixedOnePointEulerMap_iff_nontrivial (G W : Type*) [Group G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W] :
    ((onePointFixedHomeomorph G W : C(OnePoint (fixedPointSubmodule ℝ G W),
        MulAction.fixedPoints G (OnePoint W))).comp
      (onePointEulerMap (fixedPointSubmodule ℝ G W))).HomotopicRel
      ((onePointFixedHomeomorph G W : C(OnePoint (fixedPointSubmodule ℝ G W),
          MulAction.fixedPoints G (OnePoint W))).comp
        (onePointBaseMap (fixedPointSubmodule ℝ G W))) {false} ↔
      Nontrivial (fixedPointSubmodule ℝ G W) := by
  rw [← homotopicRel_onePointEulerMap_iff_nontrivial (fixedPointSubmodule ℝ G W)]
  let e := onePointFixedHomeomorph G W
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun p ↦ e.symm (H p)
      map_zero_left := fun b ↦ by
        have h0 : H (0, b) = e (onePointEulerMap (fixedPointSubmodule ℝ G W) b) := H.apply_zero b
        rw [h0, e.symm_apply_apply]
      map_one_left := fun b ↦ by
        have h1 : H (1, b) = e (onePointBaseMap (fixedPointSubmodule ℝ G W) b) := H.apply_one b
        rw [h1, e.symm_apply_apply]
      prop' := fun t b hb ↦ by
        have hp : H (t, b) = e (onePointEulerMap (fixedPointSubmodule ℝ G W) b) := H.eq_fst t hb
        change e.symm (H (t, b)) = _
        rw [hp, e.symm_apply_apply] }⟩
  · rintro ⟨H⟩
    refine ⟨{
      toFun := fun p ↦ e (H p)
      map_zero_left := fun b ↦ congrArg e (H.apply_zero b)
      map_one_left := fun b ↦ congrArg e (H.apply_one b)
      prop' := fun t b hb ↦ congrArg e (H.eq_fst t hb) }⟩

end RepresentationSpheres

/-! ### 4. Exponent-Two Characterization of $(\mathbb{Z}/2\mathbb{Z})^k$ and Sylow Cosets -/

section ElementaryAbelianTwo

private lemma exists_addEquiv_elementaryAbelianTwo_of_addCommGroup (A : Type*) [AddCommGroup A]
    [Finite A] (h2 : ∀ x : A, x + x = 0) :
    ∃ k : ℕ, Nonempty (A ≃+ (Fin k → ZMod 2)) := by
  let smulOp : ZMod 2 → A → A := fun c x ↦ if c = 0 then 0 else x
  let modA : Module (ZMod 2) A :=
    { smul := smulOp
      one_smul := fun x ↦ by change (if (1 : ZMod 2) = 0 then 0 else x) = x; simp
      mul_smul := fun a b x ↦ by fin_cases a <;> fin_cases b <;> rfl
      smul_zero := fun a ↦ by fin_cases a <;> rfl
      smul_add := fun a x y ↦ by
        fin_cases a
        · change smulOp 0 (x + y) = smulOp 0 x + smulOp 0 y; simp [smulOp]
        · change smulOp 1 (x + y) = smulOp 1 x + smulOp 1 y
          have h1 : (1 : ZMod 2) ≠ 0 := by decide
          simp [smulOp, h1]
      add_smul := fun a b x ↦ by
        have h1 : (1 : ZMod 2) ≠ 0 := by decide
        have h11 : (1 + 1 : ZMod 2) = 0 := rfl
        fin_cases a <;> fin_cases b
        · change smulOp (0 + 0) x = smulOp 0 x + smulOp 0 x; simp [smulOp]
        · change smulOp (0 + 1) x = smulOp 0 x + smulOp 1 x; simp [smulOp, h1]
        · change smulOp (1 + 0) x = smulOp 1 x + smulOp 0 x; simp [smulOp, h1]
        · change smulOp (1 + 1) x = smulOp 1 x + smulOp 1 x
          simp [smulOp, h11, h1, h2 x]
      zero_smul := fun x ↦ rfl }
  let freeA : @Module.Free (ZMod 2) A _ _ modA := @Module.Free.of_divisionRing (ZMod 2) A _ _ modA
  let idx := @Module.Free.ChooseBasisIndex (ZMod 2) A _ _ modA freeA
  let bas := @Module.Free.chooseBasis (ZMod 2) A _ _ modA freeA
  have _ : Finite idx := Finite.of_injective bas bas.injective
  let fintIdx : Fintype idx := Fintype.ofFinite idx
  let eidx : idx ≃ Fin (@Fintype.card idx fintIdx) := @Fintype.equivFin idx fintIdx
  refine ⟨@Fintype.card idx fintIdx, ⟨{
    toEquiv := bas.repr.toEquiv.trans
      (Finsupp.equivFunOnFinite.trans (Equiv.arrowCongr eidx (Equiv.refl (ZMod 2))))
    map_add' := fun x y ↦ by
      ext i
      exact DFunLike.congr_fun (bas.repr.map_add x y) (eidx.symm i) }⟩⟩

/-- **Exponent-two characterization of finite elementary abelian $2$-groups**: a finite group $G$
is isomorphic to `Multiplicative (Fin k → ZMod 2)` for some $k \in \mathbb{N}$ if and only if
$g^2 = 1$ for every $g \in G$. -/
theorem exists_mulEquiv_elementaryAbelianTwo_iff (G : Type*) [Group G] [Finite G] :
    (∃ k : ℕ, Nonempty (G ≃* Multiplicative (Fin k → ZMod 2))) ↔ ∀ g : G, g ^ 2 = 1 := by
  constructor
  · rintro ⟨k, ⟨e⟩⟩ g
    apply e.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    ext i
    change 2 • (Multiplicative.toAdd (e g) i) = 0
    have hchar : (2 : ZMod 2) = 0 := rfl
    rw [nsmul_eq_mul, Nat.cast_two, hchar, zero_mul]
  · intro hsq
    have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)
    have hcomm : ∀ a b : G, a * b = b * a := fun a b ↦ by
      calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
        _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
        _ = b * a := by rw [hinv, hinv]
    let commG : CommGroup G := { mul_comm := hcomm }
    let addG : AddCommGroup (Additive G) := @Additive.addCommGroup G commG
    have h2 : ∀ x : Additive G, @Add.add (Additive G) addG.toAdd x x = 0 := fun x ↦ by
      change Additive.ofMul (Additive.toMul x * Additive.toMul x) = 0
      rw [← sq, hsq]; rfl
    obtain ⟨k, ⟨ea⟩⟩ :=
      @exists_addEquiv_elementaryAbelianTwo_of_addCommGroup (Additive G) addG _ h2
    refine ⟨k, ⟨{
      toFun := fun g ↦ Multiplicative.ofAdd (ea (Additive.ofMul g))
      invFun := fun f ↦ Additive.toMul (ea.symm (Multiplicative.toAdd f))
      left_inv := fun g ↦ by simp [ea.symm_apply_apply]
      right_inv := fun f ↦ by simp [ea.apply_symm_apply]
      map_mul' := fun g₁ g₂ ↦ by
        apply Multiplicative.toAdd.injective
        exact @AddEquiv.map_add _ _ addG.toAdd _ ea (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩⟩

/-- When the cardinality `Nat.card G` of a finite group $G$ is not a power of $2$, any Sylow
$2$-subgroup $P < G$ is a proper subgroup of odd index $[G : P]$. -/
theorem exists_proper_subgroup_odd_index_of_not_isPrimePow_two (G : Type*) [Group G] [Finite G]
    (hcard : ¬ ∃ m : ℕ, Nat.card G = 2 ^ m) :
    ∃ P : Subgroup G, P ≠ ⊤ ∧ Odd P.index := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  refine ⟨S.toSubgroup, fun htop ↦ hcard ?_, ?_⟩
  · obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp S.isPGroup
    refine ⟨m, ?_⟩
    have hcardS : Nat.card S.toSubgroup = Nat.card G := by
      rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    omega
  · rw [Nat.odd_iff]
    by_contra h0
    have hdvd : 2 ∣ S.toSubgroup.index := Nat.dvd_of_mod_eq_zero (by omega)
    exact Sylow.not_dvd_index S hdvd

end ElementaryAbelianTwo

end PaperLib.AlgebraicTopology

end
