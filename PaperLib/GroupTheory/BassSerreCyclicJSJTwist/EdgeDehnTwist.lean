module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.CyclicSplitting
public import PaperLib.GroupTheory.Subgroup.VirtuallyAbelian
public import PaperLib.CategoryTheory.Equivalence.OuterAut

import Mathlib.Tactic.Group

/-!
# Spanning-Tree Edge Orientations, Levitt Edge Dehn Twists, and Virtually Abelian Twist Subgroups

This module develops Levitt's centralizer edge Dehn twist theory on fundamental groups of graphs
of groups `π₁Tree 𝔸 T.darts` and outer automorphism groups `MulAut.OutAut (π₁Tree 𝔸 T.darts)`:

1. **Subgroup-family preservation in `MulAut` and `MulAut.OutAut`**
   (`MulAut.PreservesSubgroupFamily`, `MulAut.subgroupFamilyStabilizer`,
   `MulAut.OutAut.subgroupFamilyStabilizer`, `QuotientGroup.mk' (MulAut.innerAut G)`), plus
   `Group.IsVirtuallyAbelian.pi` for finite products of virtually abelian groups.
2. **Spanning-tree orientation and shadow components**
   (`TauCeti.SerreGraph.SpanningTree.IsAwayFrom`, `orientDart`, `treeShadow`): canonical
   orientation of tree edges away from a base vertex `v₀` and nesting/disjointness of the
   resulting connected components.
3. **Levitt edge Dehn twists and virtual-abelian / finite twist subgroups**
   (`TauCeti.GraphOfGroups.dartDehnTwist`, `edgeDehnTwist`, `edgeDehnTwistHom`,
   `edgeOuterDehnTwistHom`, `commute_edgeDehnTwist`, `edgeDehnTwist_preservesSubgroupFamily`,
   `edgeOuterDehnTwistHom_mem_subgroupFamilyStabilizer`, `centralTwistSubgroup`,
   `centralOuterTwistSubgroup`, `centralizerTwistSubgroup`, `centralizerOuterTwistSubgroup`,
   `isVirtuallyAbelian_centralizerTwistSubgroup`, `finite_centralizerTwistSubgroup`): covariant Dehn
   twist homomorphisms for both separating tree edges and non-tree HNN edges, pairwise
   commutativity across distinct geometric edges, preservation of vertex-group conjugacy classes,
   commutativity of central twist subgroups, and Levitt's virtual-abelianity and finiteness theorems
   for finite graphs of groups.

*Self-containment note*: Built on `PaperLib.CategoryTheory.Equivalence.OuterAut` and
`PaperLib.GroupTheory.Subgroup.VirtuallyAbelian` without importing legacy
`PaperLib.GroupTheory.Automorphism.Outer`, which currently fails to compile against pinned
`Mathlib`.
-/

public section

universe u v w x

/-! ### Section 0: Subgroup-Family Preservation in `MulAut` / `MulAut.OutAut` and Products -/

namespace MulAut

/-- Predicate that `Φ : MulAut G` and `Φ⁻¹` preserve a subgroup family `ℬ` up to conjugation. -/
def PreservesSubgroupFamily {G : Type w} [Group G] (ℬ : Set (Subgroup G)) (Φ : MulAut G) :
    Prop :=
  (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
    (B.map Φ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') ∧
  (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
    (B.map Φ⁻¹.toMonoidHom).map (MulAut.conj g).toMonoidHom = B')

/-- Definitional unfolding of `MulAut.PreservesSubgroupFamily`. -/
theorem preservesSubgroupFamily_def {G : Type w} [Group G] (ℬ : Set (Subgroup G))
    (Φ : MulAut G) :
    PreservesSubgroupFamily ℬ Φ =
      ((∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map Φ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') ∧
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map Φ⁻¹.toMonoidHom).map (MulAut.conj g).toMonoidHom = B')) := by rfl

/-- Characterization of `MulAut.PreservesSubgroupFamily`. -/
theorem preservesSubgroupFamily_iff {G : Type w} [Group G] (ℬ : Set (Subgroup G))
    (Φ : MulAut G) :
    PreservesSubgroupFamily ℬ Φ ↔
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map Φ.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') ∧
      (∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
        (B.map Φ⁻¹.toMonoidHom).map (MulAut.conj g).toMonoidHom = B') :=
  Iff.rfl

/-- Subgroup of `MulAut G` preserving `ℬ` up to conjugation. -/
def subgroupFamilyStabilizer {G : Type w} [Group G] (ℬ : Set (Subgroup G)) :
    Subgroup (MulAut G) where
  carrier := {Φ | PreservesSubgroupFamily ℬ Φ}
  one_mem' := ⟨fun B hB ↦ ⟨B, hB, 1, by ext; simp⟩, fun B hB ↦ ⟨B, hB, 1, by ext; simp⟩⟩
  mul_mem' {Φ Ψ} hΦ hΨ := by
    have step : ∀ (σ τ : MulAut G), PreservesSubgroupFamily ℬ σ → PreservesSubgroupFamily ℬ τ →
        ∀ B ∈ ℬ, ∃ B' ∈ ℬ, ∃ g : G,
          (B.map (σ * τ).toMonoidHom).map (MulAut.conj g).toMonoidHom = B' := by
      intro σ τ hσ hτ B hB
      obtain ⟨B₁, hB₁, g₁, hg₁⟩ := hτ.1 B hB
      obtain ⟨B₂, hB₂, g₂, hg₂⟩ := hσ.1 B₁ hB₁
      refine ⟨B₂, hB₂, g₂ * σ g₁, ?_⟩
      ext x; rw [← hg₂, ← hg₁]
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.coe_mul,
        Function.comp_apply, MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨σ (g₁ * τ b * g₁⁻¹), ⟨g₁ * τ b * g₁⁻¹, ⟨τ b, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        simp only [map_mul, map_inv]; group
      · rintro ⟨_, ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(σ * τ) b, ⟨b, hb, rfl⟩, ?_⟩
        simp only [MulAut.mul_apply, map_mul, map_inv]; group
    refine ⟨step Φ Ψ hΦ hΨ, ?_⟩
    simpa only [mul_inv_rev] using
      step Ψ⁻¹ Φ⁻¹ ⟨hΨ.2, by simpa using hΨ.1⟩ ⟨hΦ.2, by simpa using hΦ.1⟩
  inv_mem' hΦ := ⟨hΦ.2, by simpa using hΦ.1⟩

/-- Definitional carrier characterization of `MulAut.subgroupFamilyStabilizer`. -/
theorem subgroupFamilyStabilizer_def {G : Type w} [Group G] (ℬ : Set (Subgroup G)) :
    (subgroupFamilyStabilizer ℬ : Set (MulAut G)) = {Φ | PreservesSubgroupFamily ℬ Φ} := by rfl

/-- Membership characterization for `MulAut.subgroupFamilyStabilizer`. -/
@[simp] theorem mem_subgroupFamilyStabilizer_iff {G : Type w} [Group G] (ℬ : Set (Subgroup G))
    (Φ : MulAut G) : Φ ∈ subgroupFamilyStabilizer ℬ ↔ PreservesSubgroupFamily ℬ Φ :=
  Iff.rfl

end MulAut

namespace MulAut.OutAut

/-- Subgroup of `MulAut.OutAut G` preserving `ℬ` up to conjugation. -/
def subgroupFamilyStabilizer {G : Type w} [Group G] (ℬ : Set (Subgroup G)) :
    Subgroup (MulAut.OutAut G) :=
  (MulAut.subgroupFamilyStabilizer ℬ).map (QuotientGroup.mk' (MulAut.innerAut G))

/-- Definitional unfolding of `MulAut.OutAut.subgroupFamilyStabilizer`. -/
theorem subgroupFamilyStabilizer_def {G : Type w} [Group G] (ℬ : Set (Subgroup G)) :
    subgroupFamilyStabilizer ℬ =
      (MulAut.subgroupFamilyStabilizer ℬ).map (QuotientGroup.mk' (MulAut.innerAut G)) := by rfl

/-- Membership criterion in `MulAut.OutAut.subgroupFamilyStabilizer ℬ` for
`QuotientGroup.mk' (MulAut.innerAut G) Φ`. -/
theorem mk'_mem_subgroupFamilyStabilizer_iff {G : Type w} [Group G] (ℬ : Set (Subgroup G))
    (Φ : MulAut G) :
    QuotientGroup.mk' (MulAut.innerAut G) Φ ∈ subgroupFamilyStabilizer ℬ ↔
      MulAut.PreservesSubgroupFamily ℬ Φ := by
  constructor
  · rintro ⟨Ψ, hΨ, hq⟩
    have hinner : Φ * Ψ⁻¹ ∈ (QuotientGroup.mk' (MulAut.innerAut G)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hq, mul_inv_cancel]
    rw [QuotientGroup.ker_mk', MulAut.mem_innerAut_iff] at hinner
    obtain ⟨g, hg⟩ := hinner
    have hin : MulAut.conj g ∈ MulAut.subgroupFamilyStabilizer ℬ := by
      refine ⟨fun B hB ↦ ⟨B, hB, g⁻¹, ?_⟩, fun B hB ↦ ⟨B, hB, g, ?_⟩⟩
      · ext x; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; convert hb using 1; group,
          fun hx ↦ ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, by group⟩⟩
      · ext x; rw [← map_inv (MulAut.conj : G →* MulAut G)]
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; convert hb using 1; group,
          fun hx ↦ ⟨g⁻¹ * x * g, ⟨x, hx, by group⟩, by group⟩⟩
    have hmul : Φ = MulAut.conj g * Ψ := by rw [hg]; group
    rw [hmul]; exact (MulAut.subgroupFamilyStabilizer ℬ).mul_mem hin hΨ
  · exact fun hΦ ↦ ⟨Φ, hΦ, rfl⟩

end MulAut.OutAut

namespace Group

/-- A finite product of virtually abelian groups is virtually abelian. -/
theorem IsVirtuallyAbelian.pi {ι : Type*} [Finite ι] (G : ι → Type*) [∀ i, Group (G i)]
    (hG : ∀ i, IsVirtuallyAbelian (G i)) : IsVirtuallyAbelian (∀ i, G i) := by
  choose N hN_norm hN_fi hN_comm using fun i ↦
    (hG i).exists_normal_finiteIndex_isMulCommutative
  have : ∀ i, (N i).Normal := hN_norm
  let P : Subgroup (∀ i, G i) := Subgroup.pi Set.univ N
  have hP_comm : IsMulCommutative P := by
    refine ⟨⟨fun a b ↦ Subtype.ext (funext fun i ↦ ?_)⟩⟩
    have := hN_comm i
    exact congrArg Subtype.val
      (mul_comm' (⟨a.1 i, a.2 i trivial⟩ : N i) ⟨b.1 i, b.2 i trivial⟩)
  let q : (∀ i, G i) →* (∀ i, G i ⧸ N i) :=
    MonoidHom.pi fun i ↦ (QuotientGroup.mk' (N i)).comp (Pi.evalMonoidHom G i)
  have hker : q.ker = P := by
    ext x
    simp only [q, P, MonoidHom.mem_ker, funext_iff, MonoidHom.pi_apply, MonoidHom.comp_apply,
      Pi.evalMonoidHom_apply, QuotientGroup.mk'_apply, Pi.one_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_pi, Set.mem_univ, forall_const]
  have hfin_target : Finite (∀ i, G i ⧸ N i) := by
    have : ∀ i, Finite (G i ⧸ N i) := fun i ↦
      @Subgroup.finite_quotient_of_finiteIndex (G i) _ (N i) (hN_fi i)
    infer_instance
  have : Finite ((∀ i, G i) ⧸ P) := hker ▸ Finite.of_injective _ (QuotientGroup.kerLift_injective q)
  exact (isVirtuallyAbelian_iff (∀ i, G i)).mpr
    ⟨P, hP_comm, Subgroup.finiteIndex_of_finite_quotient⟩

end Group

/-! ### Section 1: Spanning-tree orientation and shadow components -/

namespace TauCeti.SerreGraph.SpanningTree

section TreeShadows

variable {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) (v₀ : Γ.V)

/-- A dart `e : Γ.E` is **oriented away from `v₀`** in the spanning tree `T` if the unique
reduced `T`-path from `v₀` to `Γ.tgt e` ends with `Γ.dart e`. -/
def IsAwayFrom (e : Γ.E) : Prop :=
  T.path v₀ (Γ.tgt e) = (T.path v₀ (Γ.src e)).cons (Γ.dart e)

/-- Definitional unfolding of `TauCeti.SerreGraph.SpanningTree.IsAwayFrom`. -/
theorem isAwayFrom_def (e : Γ.E) :
    T.IsAwayFrom v₀ e = (T.path v₀ (Γ.tgt e) = (T.path v₀ (Γ.src e)).cons (Γ.dart e)) := by
  rfl

/-- Characterization of `TauCeti.SerreGraph.SpanningTree.IsAwayFrom`. -/
@[simp] theorem isAwayFrom_iff (e : Γ.E) :
    T.IsAwayFrom v₀ e ↔ T.path v₀ (Γ.tgt e) = (T.path v₀ (Γ.src e)).cons (Γ.dart e) := by
  rfl

private theorem isAwayFrom_of_eq {e : Γ.E} {s t : Γ.V} (hs : Γ.src e = s) (ht : Γ.tgt e = t)
    (f : s ⟶ t) (hf : f.1 = e) (hp : T.path v₀ t = (T.path v₀ s).cons f) :
    T.IsAwayFrom v₀ e := by
  subst hs; subst ht
  have : f = Γ.dart e := Subtype.ext (by simp [hf])
  simpa [IsAwayFrom, this] using hp

/-- Every dart `e ∈ T.darts` satisfies `IsAwayFrom` for `e` or for `Γ.rev e`. -/
theorem isAwayFrom_or_rev {e : Γ.E} (he : e ∈ T.darts) :
    T.IsAwayFrom v₀ e ∨ T.IsAwayFrom v₀ (Γ.rev e) := by
  have hmem : (Γ.dart e).1 ∈ T.darts := by simpa [Γ.dart_val] using he
  rcases T.path_eq_cons_or_path_eq_cons_reverse v₀ (Γ.dart e) hmem with h | h
  · exact Or.inl h
  · exact Or.inr (isAwayFrom_of_eq T v₀ (Γ.src_rev e) (Γ.tgt_rev e)
      (Quiver.reverse (Γ.dart e)) (by simp [Γ.reverse_val]) h)

/-- Any dart oriented away from `v₀` belongs to `T.darts`. -/
theorem IsAwayFrom.mem_darts {e : Γ.E} (he : T.IsAwayFrom v₀ e) : e ∈ T.darts := by
  apply T.mem_of_mem_darts_path (a := v₀) (b := Γ.tgt e)
  rw [he, Path.darts_cons, List.mem_append, List.mem_singleton, Γ.dart_val]
  exact Or.inr rfl

/-- A dart and its reversal cannot both be oriented away from `v₀`. -/
theorem IsAwayFrom.not_rev {e : Γ.E} (he : T.IsAwayFrom v₀ e) :
    ¬ T.IsAwayFrom v₀ (Γ.rev e) := by
  intro hrev
  have h1 : (T.path v₀ (Γ.tgt e)).length = (T.path v₀ (Γ.src e)).length + 1 := by
    rw [he, Quiver.Path.length_cons]
  have h2 := congrArg Quiver.Path.length hrev
  rw [Quiver.Path.length_cons, Γ.tgt_rev, Γ.src_rev] at h2; omega

/-- Canonical dart representative of a geometric edge `g : Γ.GeomEdge`, oriented away from `v₀`
whenever `g` lies in the spanning tree `T`. -/
noncomputable def orientDart (g : Γ.GeomEdge) : Γ.E :=
  let := Classical.propDecidable
  if (GeomEdge.out Γ g) ∈ T.darts then
    if T.IsAwayFrom v₀ (GeomEdge.out Γ g) then GeomEdge.out Γ g else Γ.rev (GeomEdge.out Γ g)
  else
    GeomEdge.out Γ g

/-- Definitional unfolding of `TauCeti.SerreGraph.SpanningTree.orientDart`. -/
theorem orientDart_def (g : Γ.GeomEdge) :
    T.orientDart v₀ g =
      @ite _ (GeomEdge.out Γ g ∈ T.darts) (Classical.propDecidable _)
        (@ite _ (T.IsAwayFrom v₀ (GeomEdge.out Γ g)) (Classical.propDecidable _)
          (GeomEdge.out Γ g) (Γ.rev (GeomEdge.out Γ g)))
        (GeomEdge.out Γ g) := by
  rfl

/-- Evaluation of `T.orientDart v₀ g` when `GeomEdge.out Γ g ∈ T.darts` is oriented away from
`v₀`. -/
theorem orientDart_of_mem_of_isAwayFrom {g : Γ.GeomEdge}
    (hmem : GeomEdge.out Γ g ∈ T.darts) (haway : T.IsAwayFrom v₀ (GeomEdge.out Γ g)) :
    T.orientDart v₀ g = GeomEdge.out Γ g := by
  rw [orientDart_def]; split_ifs; simp_all

/-- Evaluation of `T.orientDart v₀ g` when `GeomEdge.out Γ g ∈ T.darts` is not oriented away
from `v₀`. -/
theorem orientDart_of_mem_of_not_isAwayFrom {g : Γ.GeomEdge}
    (hmem : GeomEdge.out Γ g ∈ T.darts) (hnot : ¬ T.IsAwayFrom v₀ (GeomEdge.out Γ g)) :
    T.orientDart v₀ g = Γ.rev (GeomEdge.out Γ g) := by
  rw [orientDart_def]; split_ifs; simp_all

/-- Evaluation of `T.orientDart v₀ g` when `GeomEdge.out Γ g ∉ T.darts`. -/
theorem orientDart_of_notMem {g : Γ.GeomEdge} (hnot : GeomEdge.out Γ g ∉ T.darts) :
    T.orientDart v₀ g = GeomEdge.out Γ g := by
  rw [orientDart_def]; split_ifs; simp_all

/-- `T.orientDart v₀ g` always represents the geometric edge `g`. -/
@[simp, grind =] theorem toGeomEdge_orientDart (g : Γ.GeomEdge) :
    Γ.toGeomEdge (T.orientDart v₀ g) = g := by
  classical
  by_cases hmem : GeomEdge.out Γ g ∈ T.darts
  · by_cases haway : T.IsAwayFrom v₀ (GeomEdge.out Γ g)
    · rw [orientDart_of_mem_of_isAwayFrom T v₀ hmem haway, Γ.toGeomEdge_out]
    · rw [orientDart_of_mem_of_not_isAwayFrom T v₀ hmem haway, Γ.toGeomEdge_rev, Γ.toGeomEdge_out]
  · rw [orientDart_of_notMem T v₀ hmem, Γ.toGeomEdge_out]

/-- Every spanning-tree dart produced by `T.orientDart v₀` is oriented away from `v₀`. -/
theorem isAwayFrom_orientDart {g : Γ.GeomEdge} (hg : T.orientDart v₀ g ∈ T.darts) :
    T.IsAwayFrom v₀ (T.orientDart v₀ g) := by
  classical
  by_cases hmem : GeomEdge.out Γ g ∈ T.darts
  · by_cases haway : T.IsAwayFrom v₀ (GeomEdge.out Γ g)
    · rwa [orientDart_of_mem_of_isAwayFrom T v₀ hmem haway]
    · rw [orientDart_of_mem_of_not_isAwayFrom T v₀ hmem haway]
      exact (T.isAwayFrom_or_rev v₀ hmem).resolve_left haway
  · rw [orientDart_of_notMem T v₀ hmem] at hg; exact False.elim (hmem hg)

/-- `T.orientDart v₀` is injective on geometric edges. -/
theorem orientDart_injective : Function.Injective (T.orientDart v₀) := fun _ _ h ↦ by
  simpa only [toGeomEdge_orientDart] using congrArg Γ.toGeomEdge h

/-- Distinct geometric edges produce non-opposite oriented darts. -/
theorem orientDart_ne_rev_orientDart {g₁ g₂ : Γ.GeomEdge} (hg : g₁ ≠ g₂) :
    T.orientDart v₀ g₁ ≠ Γ.rev (T.orientDart v₀ g₂) := fun h ↦ by
  have h1 := congrArg Γ.toGeomEdge h
  simp only [toGeomEdge_orientDart, Γ.toGeomEdge_rev] at h1; exact hg h1

/-- The **shadow vertex set** `T.treeShadow v₀ e` consists of all vertices `w : Γ.V` whose unique
reduced `T`-path from `v₀` passes through the dart `e`. -/
def treeShadow (e : Γ.E) : Set Γ.V :=
  {w : Γ.V | e ∈ Path.darts Γ (T.path v₀ w)}

/-- Definitional unfolding of `TauCeti.SerreGraph.SpanningTree.treeShadow`. -/
theorem treeShadow_def (e : Γ.E) :
    T.treeShadow v₀ e = {w : Γ.V | e ∈ Path.darts Γ (T.path v₀ w)} := by rfl

/-- Membership characterization for `T.treeShadow v₀ e`. -/
@[simp, grind =] theorem mem_treeShadow_iff {e : Γ.E} {w : Γ.V} :
    w ∈ T.treeShadow v₀ e ↔ e ∈ Path.darts Γ (T.path v₀ w) := by rfl

/-- The base vertex `v₀` never belongs to `T.treeShadow v₀ e`. -/
theorem base_notMem_treeShadow (e : Γ.E) : v₀ ∉ T.treeShadow v₀ e := by
  simp [mem_treeShadow_iff, Path.darts_nil]

/-- If `e` is oriented away from `v₀`, then `Γ.tgt e` lies in `T.treeShadow v₀ e`. -/
theorem tgt_mem_treeShadow_of_isAwayFrom {e : Γ.E} (he : T.IsAwayFrom v₀ e) :
    Γ.tgt e ∈ T.treeShadow v₀ e := by
  rw [mem_treeShadow_iff, he, Path.darts_cons, List.mem_append, List.mem_singleton, Γ.dart_val]
  exact Or.inr rfl

private theorem path_prefix_of_mem_darts {a b : Γ.V} (p : Γ.Path a b) (hp : Path.IsReduced Γ p)
    (hpT : ∀ d ∈ Path.darts Γ p, d ∈ T.darts) {e : Γ.E} (he : e ∈ Path.darts Γ p) :
    (∀ d ∈ Path.darts Γ (T.path a (Γ.src e)), d ∈ Path.darts Γ p) ∧
      (T.path a (Γ.src e)).length < p.length := by
  induction p with
  | nil => simp [Path.darts_nil] at he
  | cons p' f ih =>
    rw [Path.darts_cons, List.mem_append, List.mem_singleton] at he
    have hp'_red : Path.IsReduced Γ p' := hp.of_cons
    have hp'T : ∀ d ∈ Path.darts Γ p', d ∈ T.darts := fun d hd ↦
      hpT d (by rw [Path.darts_cons, List.mem_append]; exact Or.inl hd)
    rcases he with hmem | rfl
    · obtain ⟨hsub, hlt⟩ := ih hp'_red hp'T hmem
      exact ⟨fun d hd ↦ by rw [Path.darts_cons, List.mem_append]; exact Or.inl (hsub d hd),
        hlt.trans (Nat.lt_succ_self _)⟩
    · rw [f.2.1, ← T.eq_path hp'_red hp'T]
      exact ⟨fun d hd ↦ by rw [Path.darts_cons, List.mem_append]; exact Or.inl hd,
        Nat.lt_succ_self _⟩

/-- For any vertex `w ∈ T.treeShadow v₀ e`, the `T`-path to `Γ.src e` is strictly shorter than the
`T`-path to `w` and has all its darts inside `T.path v₀ w`. -/
theorem length_path_src_lt_of_mem_treeShadow {e : Γ.E} {w : Γ.V}
    (hw : w ∈ T.treeShadow v₀ e) :
    (∀ d ∈ Path.darts Γ (T.path v₀ (Γ.src e)), d ∈ Path.darts Γ (T.path v₀ w)) ∧
      (T.path v₀ (Γ.src e)).length < (T.path v₀ w).length :=
  path_prefix_of_mem_darts T (T.path v₀ w) (T.isReduced_path v₀ w)
    (fun _ hd ↦ T.mem_of_mem_darts_path hd) hw

/-- If `e` is oriented away from `v₀` (or in fact for any `e`), `Γ.src e ∉ T.treeShadow v₀ e`. -/
theorem src_notMem_treeShadow (e : Γ.E) : Γ.src e ∉ T.treeShadow v₀ e := fun h ↦
  Nat.lt_irrefl _ (length_path_src_lt_of_mem_treeShadow T v₀ h).2

/-- For any spanning-tree dart `d ∈ T.darts` other than `e` and `Γ.rev e`, `Γ.src d` and
`Γ.tgt d` lie on the same side of `T.treeShadow v₀ e`. -/
theorem src_mem_treeShadow_iff_tgt_mem {e d : Γ.E} (hd : d ∈ T.darts)
    (hne1 : d ≠ e) (hne2 : d ≠ Γ.rev e) :
    Γ.src d ∈ T.treeShadow v₀ e ↔ Γ.tgt d ∈ T.treeShadow v₀ e := by
  have hdmem : (Γ.dart d).1 ∈ T.darts := by simpa [Γ.dart_val] using hd
  rcases T.path_eq_cons_or_path_eq_cons_reverse v₀ (Γ.dart d) hdmem with h | h
  · simp only [mem_treeShadow_iff, h, Path.darts_cons, Γ.dart_val, List.mem_append,
      List.mem_singleton, hne1.symm, or_false]
  · have hrev : e ≠ (Quiver.reverse (Γ.dart d)).1 := by
      rw [Γ.reverse_val, Γ.dart_val]; intro heq; apply hne2; rw [← Γ.rev_rev d, ← heq]
    simp only [mem_treeShadow_iff, h, Path.darts_cons, List.mem_append, List.mem_singleton,
      hrev, or_false]

/-- If `Γ.src e₂ ∈ T.treeShadow v₀ e₁`, then `T.treeShadow v₀ e₂ ⊆ T.treeShadow v₀ e₁`. -/
theorem treeShadow_subset_of_src_mem {e₁ e₂ : Γ.E}
    (hsrc : Γ.src e₂ ∈ T.treeShadow v₀ e₁) :
    T.treeShadow v₀ e₂ ⊆ T.treeShadow v₀ e₁ := fun _ hw ↦
  (length_path_src_lt_of_mem_treeShadow T v₀ hw).1 e₁ hsrc

private theorem mem_darts_pair_dichotomy {a b : Γ.V} (p : Γ.Path a b) (hp : Path.IsReduced Γ p)
    (hpT : ∀ d ∈ Path.darts Γ p, d ∈ T.darts) {e₁ e₂ : Γ.E} (hne : e₁ ≠ e₂)
    (h₁ : e₁ ∈ Path.darts Γ p) (h₂ : e₂ ∈ Path.darts Γ p) :
    e₁ ∈ Path.darts Γ (T.path a (Γ.src e₂)) ∨ e₂ ∈ Path.darts Γ (T.path a (Γ.src e₁)) := by
  induction p with
  | nil => simp [Path.darts_nil] at h₁
  | cons p' f ih =>
    rw [Path.darts_cons, List.mem_append, List.mem_singleton] at h₁ h₂
    have hp'_red : Path.IsReduced Γ p' := hp.of_cons
    have hp'T : ∀ d ∈ Path.darts Γ p', d ∈ T.darts := fun d hd ↦
      hpT d (by rw [Path.darts_cons, List.mem_append]; exact Or.inl hd)
    rcases h₁ with h₁' | rfl <;> rcases h₂ with h₂' | h₂_eq
    · exact ih hp'_red hp'T h₁' h₂'
    · rw [h₂_eq, f.2.1]; exact Or.inl (T.eq_path hp'_red hp'T ▸ h₁')
    · rw [f.2.1]; exact Or.inr (T.eq_path hp'_red hp'T ▸ h₂')
    · exact False.elim (hne h₂_eq.symm)

/-- **Shadow Dichotomy**: for distinct geometric edges (`e₁ ≠ e₂`), if `T.treeShadow v₀ e₁` and
`T.treeShadow v₀ e₂` intersect at some vertex `w`, then strictly one of `Γ.src e₂ ∈ treeShadow e₁`
or `Γ.src e₁ ∈ treeShadow e₂` holds (and not both). -/
theorem treeShadow_inter_dichotomy {e₁ e₂ : Γ.E} (hne : e₁ ≠ e₂) {w : Γ.V}
    (hw₁ : w ∈ T.treeShadow v₀ e₁) (hw₂ : w ∈ T.treeShadow v₀ e₂) :
    (Γ.src e₂ ∈ T.treeShadow v₀ e₁ ∧ Γ.src e₁ ∉ T.treeShadow v₀ e₂) ∨
      (Γ.src e₁ ∈ T.treeShadow v₀ e₂ ∧ Γ.src e₂ ∉ T.treeShadow v₀ e₁) := by
  have hnot_both : ¬ (Γ.src e₂ ∈ T.treeShadow v₀ e₁ ∧ Γ.src e₁ ∈ T.treeShadow v₀ e₂) := by
    rintro ⟨h12, h21⟩
    have hl1 := (length_path_src_lt_of_mem_treeShadow T v₀ h12).2
    have hl2 := (length_path_src_lt_of_mem_treeShadow T v₀ h21).2; omega
  rcases mem_darts_pair_dichotomy T (T.path v₀ w) (T.isReduced_path v₀ w)
      (fun _ hd ↦ T.mem_of_mem_darts_path hd) hne hw₁ hw₂ with h12 | h21
  · exact Or.inl ⟨h12, fun h21 ↦ hnot_both ⟨h12, h21⟩⟩
  · exact Or.inr ⟨h21, fun h12 ↦ hnot_both ⟨h12, h21⟩⟩

end TreeShadows

end TauCeti.SerreGraph.SpanningTree

/-! ### Section 2: Levitt centralizer edge Dehn twists on `π₁Tree` and `Out(π₁Tree)` -/

namespace TauCeti.GraphOfGroups

section EdgeDehnTwists

variable {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

private noncomputable def treeTwistCoeff (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) (v : Γ.V) :
    π₁Tree 𝔸 T.darts :=
  let := Classical.propDecidable
  if v ∈ T.treeShadow v₀ e then (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ else 1

private theorem treeTwistCoeff_def (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) (v : Γ.V) :
    treeTwistCoeff 𝔸 T v₀ e z v =
      @ite _ (v ∈ T.treeShadow v₀ e) (Classical.propDecidable _)
        (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ 1 :=
  rfl

private theorem treeTwistCoeff_mul (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (z₁ z₂ : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) (v : Γ.V) :
    treeTwistCoeff 𝔸 T v₀ e z₂ v * treeTwistCoeff 𝔸 T v₀ e z₁ v =
      treeTwistCoeff 𝔸 T v₀ e (z₁ * z₂) v := by
  classical
  rw [treeTwistCoeff_def, treeTwistCoeff_def, treeTwistCoeff_def]
  split_ifs
  · simp only [Subgroup.coe_mul, map_mul, mul_inv_rev]
  · rw [mul_one]

private theorem treeTwistCoeff_one (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E) (v : Γ.V) :
    treeTwistCoeff 𝔸 T v₀ e 1 v = 1 := by
  classical
  rw [treeTwistCoeff_def]; split_ifs <;> simp

private theorem mem_centralizer_α_conj_eq {e : Γ.E}
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e))))
      (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    z.1⁻¹ * 𝔸.α e c * z.1 = 𝔸.α e c := by
  have hz : 𝔸.α e c * z.1 = z.1 * 𝔸.α e c := z.2 (𝔸.α e c) ⟨c, rfl⟩
  rw [mul_assoc, hz, inv_mul_cancel_left]

private theorem mem_centralizer_α_conj_eq' {e : Γ.E}
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e))))
      (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    z.1 * 𝔸.α e c * z.1⁻¹ = 𝔸.α e c := by
  have hz : z.1 * 𝔸.α e c = 𝔸.α e c * z.1 := (z.2 (𝔸.α e c) ⟨c, rfl⟩).symm
  rw [hz, mul_inv_cancel_right]

private theorem of_tgt_rev_ω (T : Set Γ.E) (e : Γ.E)
    (c₀ : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e))) :
    π₁Tree.of T (Γ.tgt (Γ.rev e)) (𝔸.ω (Γ.rev e) c₀) =
      π₁Tree.of T (Γ.src e)
        (𝔸.α e (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c₀)) := by
  rw [𝔸.ω_rev_apply]
  exact π₁Tree.of_cast (𝔸 := 𝔸) (T := T) (Γ.tgt_rev e).symm _

private theorem of_src_rev_α (T : Set Γ.E) (e : Γ.E)
    (c₀ : 𝔸.edgeGroup (Γ.toGeomEdge (Γ.rev e))) :
    π₁Tree.of T (Γ.src (Γ.rev e)) (𝔸.α (Γ.rev e) c₀) =
      π₁Tree.of T (Γ.tgt e)
        (𝔸.ω e (MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c₀)) := by
  rw [𝔸.α_rev_apply]; cases Γ.src_rev e; rfl

/-- Underlying endomorphism of `π₁Tree 𝔸 T.darts` for a dart `e` (supporting both separating
spanning-tree darts oriented away from `v₀` and non-tree darts outside `T.darts`). -/
private noncomputable def dartDehnTwistEnd (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    π₁Tree 𝔸 T.darts →* π₁Tree 𝔸 T.darts := by
 classical
 exact
  if htree : e ∈ T.darts then
    let c := treeTwistCoeff 𝔸 T v₀ e z
    π₁Tree.lift
      (fun v ↦ (MulAut.conj (c v)).toMonoidHom.comp (π₁Tree.of T.darts v))
      (fun d ↦ if d ∈ T.darts then 1 else c (Γ.src d) * π₁Tree.edge T.darts d * (c (Γ.tgt d))⁻¹)
      (fun d hd ↦ ite_eq_left hd)
      (fun d ↦ by
        by_cases hd : d ∈ T.darts
        · have hrev : Γ.rev d ∈ T.darts := T.rev_mem d hd
          simp [hd, hrev]
        · have hrev : Γ.rev d ∉ T.darts :=
            fun h ↦ hd (by simpa [Γ.rev_rev] using T.rev_mem (Γ.rev d) h)
          simp [hd, hrev, Γ.src_rev, Γ.tgt_rev, π₁Tree.edge_rev, mul_assoc])
      (fun d c₀ ↦ by
        split_ifs with hd
        · have heq : π₁Tree.of T.darts (Γ.tgt d) (𝔸.ω d c₀) =
              π₁Tree.of T.darts (Γ.src d) (𝔸.α d c₀) := by
            have hrel := π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) (T := T.darts) d c₀
            rwa [π₁Tree.edge_eq_one hd, one_mul, inv_one, mul_one] at hrel
          simp only [one_mul, inv_one, mul_one, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulAut.conj_apply]
          by_cases hde : d = e
          · subst hde
            have hc_src : c (Γ.src d) = 1 := ite_eq_right (T.src_notMem_treeShadow v₀ d)
            have hc_tgt : c (Γ.tgt d) = (π₁Tree.of T.darts (Γ.src d) z.1)⁻¹ :=
              ite_eq_left (T.tgt_mem_treeShadow_of_isAwayFrom v₀ (he hd))
            rw [hc_src, hc_tgt, one_mul, inv_one, mul_one, heq, inv_inv, ← map_inv, ← map_mul,
              ← map_mul, mem_centralizer_α_conj_eq]
          · by_cases hdrev : d = Γ.rev e
            · have hsrc_in : Γ.src d ∈ T.treeShadow v₀ e := by
                rw [hdrev, Γ.src_rev]; exact T.tgt_mem_treeShadow_of_isAwayFrom v₀ (he htree)
              have htgt_not : Γ.tgt d ∉ T.treeShadow v₀ e := by
                rw [hdrev, Γ.tgt_rev]; exact T.src_notMem_treeShadow v₀ e
              have hc_src : c (Γ.src d) = (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ :=
                ite_eq_left hsrc_in
              have hc_tgt : c (Γ.tgt d) = 1 := ite_eq_right htgt_not
              rw [hc_src, hc_tgt, one_mul, inv_one, mul_one]; clear heq; revert c₀; rw [hdrev]
              intro c₀
              let c' : 𝔸.edgeGroup (Γ.toGeomEdge e) :=
                MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c₀
              have hω : π₁Tree.of T.darts (Γ.src (Γ.rev e)) (𝔸.α (Γ.rev e) c₀) =
                  π₁Tree.of T.darts (Γ.src e) (𝔸.α e c') := by
                rw [of_src_rev_α]
                have hrel := π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) (T := T.darts) e c'
                rwa [π₁Tree.edge_eq_one htree, one_mul, inv_one, mul_one] at hrel
              rw [of_tgt_rev_ω, hω, inv_inv, ← map_inv, ← map_mul, ← map_mul,
                mem_centralizer_α_conj_eq]
            · have hiff := T.src_mem_treeShadow_iff_tgt_mem v₀ hd hde hdrev
              have hc_eq : c (Γ.src d) = c (Γ.tgt d) := by simp only [c, treeTwistCoeff_def, hiff]
              rw [hc_eq, heq]
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          have hrel := π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) (T := T.darts) d c₀
          calc (c (Γ.src d) * π₁Tree.edge T.darts d * (c (Γ.tgt d))⁻¹) *
                (c (Γ.tgt d) * π₁Tree.of T.darts (Γ.tgt d) (𝔸.ω d c₀) * (c (Γ.tgt d))⁻¹) *
                (c (Γ.src d) * π₁Tree.edge T.darts d * (c (Γ.tgt d))⁻¹)⁻¹
              = c (Γ.src d) * (π₁Tree.edge T.darts d * π₁Tree.of T.darts (Γ.tgt d) (𝔸.ω d c₀) *
                  (π₁Tree.edge T.darts d)⁻¹) * (c (Γ.src d))⁻¹ := by group
            _ = c (Γ.src d) * π₁Tree.of T.darts (Γ.src d) (𝔸.α d c₀) * (c (Γ.src d))⁻¹ := by
                rw [hrel])
  else
    let u : π₁Tree 𝔸 T.darts := (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹
    π₁Tree.lift
      (fun v ↦ π₁Tree.of T.darts v)
      (fun d ↦ if d = e then u * π₁Tree.edge T.darts e
        else if d = Γ.rev e then π₁Tree.edge T.darts (Γ.rev e) * u⁻¹ else π₁Tree.edge T.darts d)
      (fun d hd ↦ by
        have hne1 : d ≠ e := fun h ↦ htree (h ▸ hd)
        have hne2 : d ≠ Γ.rev e := fun h ↦ htree (by
          have := T.rev_mem d hd; rwa [h, Γ.rev_rev] at this)
        simp [hne1, hne2, π₁Tree.edge_eq_one hd])
      (fun d ↦ by
        by_cases hde : d = e
        · subst hde; simp only [ite_true, Γ.rev_ne d, ite_false, π₁Tree.edge_rev, mul_inv_rev]
        · by_cases hdrev : d = Γ.rev e
          · subst hdrev
            simp only [Γ.rev_rev, ite_true, hde, ite_false, π₁Tree.edge_rev, mul_inv_rev, inv_inv]
          · have hr1 : Γ.rev d ≠ e := fun h ↦ hdrev (by rw [← Γ.rev_rev d, h])
            have hr2 : Γ.rev d ≠ Γ.rev e := fun h ↦ hde (Γ.rev_injective h)
            simp only [hr1, hr2, hde, hdrev, ite_false, π₁Tree.edge_rev])
      (fun d c₀ ↦ by
        by_cases hde : d = e
        · subst hde; simp only [ite_true]
          calc (u * π₁Tree.edge T.darts d) * π₁Tree.of T.darts (Γ.tgt d) (𝔸.ω d c₀) *
                (u * π₁Tree.edge T.darts d)⁻¹
              = u * (π₁Tree.edge T.darts d * π₁Tree.of T.darts (Γ.tgt d) (𝔸.ω d c₀) *
                  (π₁Tree.edge T.darts d)⁻¹) * u⁻¹ := by group
            _ = u * π₁Tree.of T.darts (Γ.src d) (𝔸.α d c₀) * u⁻¹ := by
                rw [π₁Tree.edge_mul_of_ω_mul_edge_inv]
            _ = π₁Tree.of T.darts (Γ.src d) (𝔸.α d c₀) := by
                simp only [u, ← map_inv, ← map_mul, inv_inv, mem_centralizer_α_conj_eq]
        · by_cases hdrev : d = Γ.rev e
          · rw [ite_eq_right hde, ite_eq_left hdrev]; revert c₀; rw [hdrev]; intro c₀
            rw [of_tgt_rev_ω, of_src_rev_α, π₁Tree.edge_rev]
            let c' : 𝔸.edgeGroup (Γ.toGeomEdge e) :=
              MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e) c₀
            have hcom : u⁻¹ * π₁Tree.of T.darts (Γ.src e) (𝔸.α e c') * u =
                π₁Tree.of T.darts (Γ.src e) (𝔸.α e c') := by
              simp only [u, inv_inv, ← map_inv, ← map_mul, mem_centralizer_α_conj_eq']
            calc ((π₁Tree.edge T.darts e)⁻¹ * u⁻¹) * π₁Tree.of T.darts (Γ.src e) (𝔸.α e c') *
                  ((π₁Tree.edge T.darts e)⁻¹ * u⁻¹)⁻¹
                = (π₁Tree.edge T.darts e)⁻¹ * (u⁻¹ * π₁Tree.of T.darts (Γ.src e) (𝔸.α e c') * u) *
                    π₁Tree.edge T.darts e := by group
              _ = (π₁Tree.edge T.darts e)⁻¹ * π₁Tree.of T.darts (Γ.src e) (𝔸.α e c') *
                    π₁Tree.edge T.darts e := by rw [hcom]
              _ = π₁Tree.of T.darts (Γ.tgt e) (𝔸.ω e c') := by
                  rw [← π₁Tree.edge_mul_of_ω_mul_edge_inv (𝔸 := 𝔸) (T := T.darts) e c']; group
          · simp only [hde, hdrev, ite_false, π₁Tree.edge_mul_of_ω_mul_edge_inv])

private theorem dartDehnTwistEnd_one (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) :
    dartDehnTwistEnd 𝔸 T v₀ e he 1 = MonoidHom.id (π₁Tree 𝔸 T.darts) := by
  refine π₁Tree.hom_ext (fun v ↦ MonoidHom.ext fun g ↦ ?_) fun d ↦ ?_
  · by_cases htree : e ∈ T.darts <;> simp [dartDehnTwistEnd, htree, treeTwistCoeff_one]
  · by_cases htree : e ∈ T.darts
    · by_cases hd : d ∈ T.darts <;> simp [dartDehnTwistEnd, htree, hd, treeTwistCoeff_one,
        π₁Tree.edge_eq_one]
    · by_cases hde : d = e
      · subst hde; simp [dartDehnTwistEnd, htree]
      · by_cases hdrev : d = Γ.rev e
        · subst hdrev; simp [dartDehnTwistEnd, htree]
        · simp [dartDehnTwistEnd, htree, hde, hdrev]

private theorem dartDehnTwistEnd_of_src_fixed (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z₁ z₂ : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwistEnd 𝔸 T v₀ e he z₁ (π₁Tree.of T.darts (Γ.src e) z₂.1) =
      π₁Tree.of T.darts (Γ.src e) z₂.1 := by
  by_cases htree : e ∈ T.darts
  · simp [dartDehnTwistEnd, htree, treeTwistCoeff_def, T.src_notMem_treeShadow v₀ e]
  · simp [dartDehnTwistEnd, htree]

private theorem dartDehnTwistEnd_treeTwistCoeff (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z₁ z₂ : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) (w : Γ.V) :
    dartDehnTwistEnd 𝔸 T v₀ e he z₁ (treeTwistCoeff 𝔸 T v₀ e z₂ w) =
      treeTwistCoeff 𝔸 T v₀ e z₂ w := by
  classical
  rw [treeTwistCoeff_def]; split_ifs
  · rw [map_inv, dartDehnTwistEnd_of_src_fixed]
  · exact map_one _

private theorem dartDehnTwistEnd_mul (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z₁ z₂ : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwistEnd 𝔸 T v₀ e he (z₁ * z₂) =
      (dartDehnTwistEnd 𝔸 T v₀ e he z₁).comp (dartDehnTwistEnd 𝔸 T v₀ e he z₂) := by
  refine π₁Tree.hom_ext (fun v ↦ MonoidHom.ext fun g ↦ ?_) fun d ↦ ?_
  · simp only [MonoidHom.comp_apply]
    by_cases htree : e ∈ T.darts
    · have hof : ∀ z v a, dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) =
          treeTwistCoeff 𝔸 T v₀ e z v * π₁Tree.of T.darts v a *
            (treeTwistCoeff 𝔸 T v₀ e z v)⁻¹ := fun _ _ _ ↦ by simp [dartDehnTwistEnd, htree]
      rw [hof, hof, map_mul, map_mul, map_inv, dartDehnTwistEnd_treeTwistCoeff, hof,
        ← treeTwistCoeff_mul]; group
    · simp [dartDehnTwistEnd, htree]
  · simp only [MonoidHom.comp_apply]
    by_cases htree : e ∈ T.darts
    · by_cases hd : d ∈ T.darts
      · simp [dartDehnTwistEnd, htree, hd]
      · have hed : ∀ z, dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.edge T.darts d) =
            treeTwistCoeff 𝔸 T v₀ e z (Γ.src d) * π₁Tree.edge T.darts d *
              (treeTwistCoeff 𝔸 T v₀ e z (Γ.tgt d))⁻¹ := fun _ ↦ by
          simp [dartDehnTwistEnd, htree, hd]
        rw [hed, hed, map_mul, map_mul, map_inv, dartDehnTwistEnd_treeTwistCoeff,
          dartDehnTwistEnd_treeTwistCoeff, hed, ← treeTwistCoeff_mul, ← treeTwistCoeff_mul]; group
    · by_cases hde : d = e
      · subst hde
        simp only [dartDehnTwistEnd, htree, ↓reduceDIte, π₁Tree.lift_edge, ite_true,
          map_mul, map_inv, π₁Tree.lift_of, Subgroup.coe_mul]
        rw [mul_inv_rev, mul_assoc]
      · by_cases hdrev : d = Γ.rev e
        · subst hdrev
          simp only [dartDehnTwistEnd, htree, ↓reduceDIte, π₁Tree.lift_edge,
            Γ.rev_ne e, ite_false, ite_true, map_mul, π₁Tree.lift_of, Subgroup.coe_mul, inv_inv]
          group
        · simp [dartDehnTwistEnd, htree, hde, hdrev]

/-- Dart-level **Levitt Centralizer Edge Dehn Twist** `dartDehnTwist 𝔸 T v₀ e he z` as an
automorphism of `π₁Tree 𝔸 T.darts`, fixing `of (Γ.src e)` and twisting across `e` by `z`. -/
noncomputable def dartDehnTwist (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    MulAut (π₁Tree 𝔸 T.darts) :=
  MonoidHom.toMulEquiv (dartDehnTwistEnd 𝔸 T v₀ e he z) (dartDehnTwistEnd 𝔸 T v₀ e he z⁻¹)
    (by rw [← dartDehnTwistEnd_mul, inv_mul_cancel, dartDehnTwistEnd_one])
    (by rw [← dartDehnTwistEnd_mul, mul_inv_cancel, dartDehnTwistEnd_one])

/-- **Levitt Centralizer Edge Dehn Twist** attached to a geometric edge `g : Γ.GeomEdge` (oriented
away from `v₀` via `T.orientDart v₀ g`) and `z ∈ C_{A_{src}}(α(A_g))`. -/
noncomputable def edgeDehnTwist (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    MulAut (π₁Tree 𝔸 T.darts) :=
  dartDehnTwist 𝔸 T v₀ (T.orientDart v₀ g) (fun hg ↦ T.isAwayFrom_orientDart v₀ hg) z

/-- Definitional unfolding of `TauCeti.GraphOfGroups.edgeDehnTwist`. -/
theorem edgeDehnTwist_def (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    edgeDehnTwist 𝔸 T v₀ g z =
      dartDehnTwist 𝔸 T v₀ (T.orientDart v₀ g) (fun hg ↦ T.isAwayFrom_orientDart v₀ hg) z := by
  rfl

/-- Trivial twist `dartDehnTwist ... 1 = 1`. -/
@[simp, grind =] theorem dartDehnTwist_one (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) : dartDehnTwist 𝔸 T v₀ e he 1 = 1 := by
  ext x; exact congrArg (fun f : π₁Tree 𝔸 T.darts →* π₁Tree 𝔸 T.darts ↦ f x)
    (dartDehnTwistEnd_one 𝔸 T v₀ e he)

/-- Multiplicativity of `dartDehnTwist`: `dartDehnTwist (z₁ * z₂)` equals the product. -/
@[simp, grind =] theorem dartDehnTwist_mul (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z₁ z₂ : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he (z₁ * z₂) =
      dartDehnTwist 𝔸 T v₀ e he z₁ * dartDehnTwist 𝔸 T v₀ e he z₂ := by
  ext x; exact congrArg (fun f : π₁Tree 𝔸 T.darts →* π₁Tree 𝔸 T.darts ↦ f x)
    (dartDehnTwistEnd_mul 𝔸 T v₀ e he z₁ z₂)

/-- Inversion law `dartDehnTwist z⁻¹ = (dartDehnTwist z)⁻¹`. -/
@[simp, grind =] theorem dartDehnTwist_inv (T : Γ.SpanningTree) (v₀ : Γ.V) (e : Γ.E)
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he z⁻¹ = (dartDehnTwist 𝔸 T v₀ e he z)⁻¹ := by ext x; rfl

/-- Trivial twist `edgeDehnTwist ... 1 = 1`. -/
@[simp, grind =] theorem edgeDehnTwist_one (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    edgeDehnTwist 𝔸 T v₀ g 1 = 1 := dartDehnTwist_one 𝔸 T v₀ _ _

/-- Multiplicativity `edgeDehnTwist (z₁ * z₂) = edgeDehnTwist z₁ * edgeDehnTwist z₂`. -/
@[simp, grind =] theorem edgeDehnTwist_mul (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z₁ z₂ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    edgeDehnTwist 𝔸 T v₀ g (z₁ * z₂) =
      edgeDehnTwist 𝔸 T v₀ g z₁ * edgeDehnTwist 𝔸 T v₀ g z₂ :=
  dartDehnTwist_mul 𝔸 T v₀ _ _ z₁ z₂

/-- Inversion law `edgeDehnTwist z⁻¹ = (edgeDehnTwist z)⁻¹`. -/
@[simp, grind =] theorem edgeDehnTwist_inv (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    edgeDehnTwist 𝔸 T v₀ g z⁻¹ = (edgeDehnTwist 𝔸 T v₀ g z)⁻¹ :=
  dartDehnTwist_inv 𝔸 T v₀ _ _ z

/-- Evaluation of a non-tree dart twist (`e ∉ T.darts`) on vertex-group generators: all vertex
groups are fixed pointwise. -/
@[simp, grind =] theorem dartDehnTwist_of_notMem_darts (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (hnt : e ∉ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) = π₁Tree.of T.darts v a := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) = _; simp [dartDehnTwistEnd, hnt]

/-- Evaluation of a non-tree dart twist (`e ∉ T.darts`) on `edge T.darts e`. -/
@[simp, grind =] theorem dartDehnTwist_edge_of_notMem_darts (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e : Γ.E} (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (hnt : e ∉ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.edge T.darts e) =
      (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ * π₁Tree.edge T.darts e := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.edge T.darts e) = _; simp [dartDehnTwistEnd, hnt]

/-- Evaluation of a non-tree dart twist (`e ∉ T.darts`) on `edge T.darts (Γ.rev e)`. -/
theorem dartDehnTwist_edge_rev_of_notMem_darts (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e : Γ.E} (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (hnt : e ∉ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.edge T.darts (Γ.rev e)) =
      π₁Tree.edge T.darts (Γ.rev e) * π₁Tree.of T.darts (Γ.src e) z.1 := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.edge T.darts (Γ.rev e)) = _
  simp [dartDehnTwistEnd, hnt]

/-- Evaluation of a non-tree dart twist (`e ∉ T.darts`) on any other dart `d ≠ e, Γ.rev e`. -/
theorem dartDehnTwist_edge_ne_of_notMem_darts (T : Γ.SpanningTree) (v₀ : Γ.V) {e d : Γ.E}
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (hnt : e ∉ T.darts) (hd1 : d ≠ e) (hd2 : d ≠ Γ.rev e)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.edge T.darts d) = π₁Tree.edge T.darts d := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.edge T.darts d) = _
  simp [dartDehnTwistEnd, hnt, hd1, hd2]

/-- Evaluation of a tree dart twist (`e ∈ T.darts`) on vertex-group generators outside
`T.treeShadow v₀ e`. -/
theorem dartDehnTwist_of_mem_darts_notMem (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (htree : e ∈ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) {v : Γ.V}
    (hv : v ∉ T.treeShadow v₀ e) (a : 𝔸.vertexGroup v) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) = π₁Tree.of T.darts v a := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) = _
  simp [dartDehnTwistEnd, htree, treeTwistCoeff_def, hv]

/-- Evaluation of a tree dart twist (`e ∈ T.darts`) on vertex-group generators inside
`T.treeShadow v₀ e`. -/
theorem dartDehnTwist_of_mem_darts_mem (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (htree : e ∈ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) {v : Γ.V}
    (hv : v ∈ T.treeShadow v₀ e) (a : 𝔸.vertexGroup v) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) =
      (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ * π₁Tree.of T.darts v a *
        π₁Tree.of T.darts (Γ.src e) z.1 := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) = _
  simp [dartDehnTwistEnd, htree, treeTwistCoeff_def, hv]

private theorem dartDehnTwist_edge_of_mem_darts_notMem_coeff (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e d : Γ.E} (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (htree : e ∈ T.darts)
    (hd : d ∉ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.edge T.darts d) =
      treeTwistCoeff 𝔸 T v₀ e z (Γ.src d) * π₁Tree.edge T.darts d *
        (treeTwistCoeff 𝔸 T v₀ e z (Γ.tgt d))⁻¹ := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.edge T.darts d) = _
  simp [dartDehnTwistEnd, htree, hd]

/-- Evaluation of a tree dart twist (`e ∈ T.darts`) on a non-tree dart `d ∉ T.darts`. -/
theorem dartDehnTwist_edge_of_mem_darts_notMem (T : Γ.SpanningTree) (v₀ : Γ.V) {e d : Γ.E}
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (htree : e ∈ T.darts) (hd : d ∉ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.edge T.darts d) =
      (@ite _ (Γ.src d ∈ T.treeShadow v₀ e) (Classical.propDecidable _)
        (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ 1) * π₁Tree.edge T.darts d *
        (@ite _ (Γ.tgt d ∈ T.treeShadow v₀ e) (Classical.propDecidable _)
          (π₁Tree.of T.darts (Γ.src e) z.1)⁻¹ 1)⁻¹ := by
  rw [dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he htree hd z,
    treeTwistCoeff_def, treeTwistCoeff_def]

/-- **Edge Dehn Twist Homomorphism** `Subgroup.centralizer (𝔸.α (T.orientDart v₀ g)).range →*
MulAut (π₁Tree 𝔸 T.darts)`. -/
noncomputable def edgeDehnTwistHom (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))) →*
      MulAut (π₁Tree 𝔸 T.darts) where
  toFun := edgeDehnTwist 𝔸 T v₀ g
  map_one' := edgeDehnTwist_one 𝔸 T v₀ g
  map_mul' := edgeDehnTwist_mul 𝔸 T v₀ g

/-- Definitional unfolding of `TauCeti.GraphOfGroups.edgeDehnTwistHom`. -/
theorem edgeDehnTwistHom_def (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    (edgeDehnTwistHom 𝔸 T v₀ g :
      Subgroup.centralizer
        ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))) →
        MulAut (π₁Tree 𝔸 T.darts)) =
      edgeDehnTwist 𝔸 T v₀ g := by rfl

/-- Evaluation of `edgeDehnTwistHom`. -/
theorem edgeDehnTwistHom_apply (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range : Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    edgeDehnTwistHom 𝔸 T v₀ g z = edgeDehnTwist 𝔸 T v₀ g z := by rfl

/-- **Outer Edge Dehn Twist Homomorphism** into `MulAut.OutAut (π₁Tree 𝔸 T.darts)`. -/
noncomputable def edgeOuterDehnTwistHom (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))) →*
      MulAut.OutAut (π₁Tree 𝔸 T.darts) :=
  (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts))).comp (edgeDehnTwistHom 𝔸 T v₀ g)

/-- Definitional unfolding of `TauCeti.GraphOfGroups.edgeOuterDehnTwistHom`. -/
theorem edgeOuterDehnTwistHom_def (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    edgeOuterDehnTwistHom 𝔸 T v₀ g =
      (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts))).comp
        (edgeDehnTwistHom 𝔸 T v₀ g) := by rfl

/-- Evaluation of `edgeOuterDehnTwistHom`. -/
theorem edgeOuterDehnTwistHom_apply (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    edgeOuterDehnTwistHom 𝔸 T v₀ g z =
      (edgeDehnTwist 𝔸 T v₀ g z : MulAut.OutAut (π₁Tree 𝔸 T.darts)) := by rfl

private theorem dartDehnTwist_apply_of (T : Γ.SpanningTree) (v₀ : Γ.V) {e : Γ.E}
    (he : e ∈ T.darts → T.IsAwayFrom v₀ e) (htree : e ∈ T.darts)
    (z : Subgroup.centralizer ((𝔸.α e).range : Set (𝔸.vertexGroup (Γ.src e)))) (v : Γ.V)
    (a : 𝔸.vertexGroup v) :
    dartDehnTwist 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) =
      treeTwistCoeff 𝔸 T v₀ e z v * π₁Tree.of T.darts v a *
        (treeTwistCoeff 𝔸 T v₀ e z v)⁻¹ := by
  change dartDehnTwistEnd 𝔸 T v₀ e he z (π₁Tree.of T.darts v a) = _
  simp [dartDehnTwistEnd, htree]

private theorem dartDehnTwist_nontree_treeTwistCoeff (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e₁ e₂ : Γ.E} (he₂ : e₂ ∈ T.darts → T.IsAwayFrom v₀ e₂) (h₂ : e₂ ∉ T.darts)
    (z₁ : Subgroup.centralizer ((𝔸.α e₁).range : Set (𝔸.vertexGroup (Γ.src e₁))))
    (z₂ : Subgroup.centralizer ((𝔸.α e₂).range : Set (𝔸.vertexGroup (Γ.src e₂)))) (w : Γ.V) :
    dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂ (treeTwistCoeff 𝔸 T v₀ e₁ z₁ w) =
      treeTwistCoeff 𝔸 T v₀ e₁ z₁ w := by
  classical
  rw [treeTwistCoeff_def]; split_ifs
  · rw [map_inv, dartDehnTwist_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂]
  · exact map_one _

private theorem commute_dartDehnTwist_of_gen (T : Γ.SpanningTree) (v₀ : Γ.V) {e₁ e₂ : Γ.E}
    (he₁ : e₁ ∈ T.darts → T.IsAwayFrom v₀ e₁) (he₂ : e₂ ∈ T.darts → T.IsAwayFrom v₀ e₂)
    (z₁ : Subgroup.centralizer ((𝔸.α e₁).range : Set (𝔸.vertexGroup (Γ.src e₁))))
    (z₂ : Subgroup.centralizer ((𝔸.α e₂).range : Set (𝔸.vertexGroup (Γ.src e₂))))
    (hv : ∀ (v : Γ.V) (a : 𝔸.vertexGroup v),
      dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁ (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂ (π₁Tree.of T.darts v a)) =
        dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂ (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁ (π₁Tree.of T.darts v a)))
    (hd : ∀ d : Γ.E,
      dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁ (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂ (π₁Tree.edge T.darts d)) =
        dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂
          (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁ (π₁Tree.edge T.darts d))) :
    Commute (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁) (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂) := by
  ext x
  change ((dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁).toMonoidHom.comp
      (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂).toMonoidHom) x =
    ((dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂).toMonoidHom.comp
      (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁).toMonoidHom) x
  exact DFunLike.congr_fun (π₁Tree.hom_ext (fun v ↦ MonoidHom.ext (hv v)) hd) x

private theorem commute_dartDehnTwist_tree_nontree (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e₁ e₂ : Γ.E} (he₁ : e₁ ∈ T.darts → T.IsAwayFrom v₀ e₁)
    (he₂ : e₂ ∈ T.darts → T.IsAwayFrom v₀ e₂)
    (h₁ : e₁ ∈ T.darts) (h₂ : e₂ ∉ T.darts)
    (z₁ : Subgroup.centralizer ((𝔸.α e₁).range : Set (𝔸.vertexGroup (Γ.src e₁))))
    (z₂ : Subgroup.centralizer ((𝔸.α e₂).range : Set (𝔸.vertexGroup (Γ.src e₂)))) :
    Commute (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁) (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂) := by
  refine commute_dartDehnTwist_of_gen 𝔸 T v₀ he₁ he₂ z₁ z₂ (fun v a ↦ ?_) fun d ↦ ?_
  · rw [dartDehnTwist_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂ v a,
      dartDehnTwist_apply_of 𝔸 T v₀ he₁ h₁ z₁ v a, map_mul, map_mul, map_inv,
      dartDehnTwist_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂ v a,
      dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂ z₁ z₂ v]
  · by_cases hd : d ∈ T.darts
    · simp [π₁Tree.edge_eq_one hd]
    · by_cases hde : d = e₂
      · subst hde
        rw [dartDehnTwist_edge_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂,
          dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
          map_mul, map_mul, map_inv, map_mul, map_inv,
          dartDehnTwist_apply_of 𝔸 T v₀ he₁ h₁ z₁,
          dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
          dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂,
          dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂,
          dartDehnTwist_edge_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂]
        group
      · by_cases hdrev : d = Γ.rev e₂
        · subst hdrev
          rw [dartDehnTwist_edge_rev_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂,
            dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
            map_mul, map_mul, map_inv, map_mul,
            dartDehnTwist_apply_of 𝔸 T v₀ he₁ h₁ z₁,
            dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
            dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂,
            dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂,
            dartDehnTwist_edge_rev_of_notMem_darts 𝔸 T v₀ he₂ h₂ z₂]
          simp only [Γ.src_rev, Γ.tgt_rev]; group
        · rw [dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ he₂ h₂ hde hdrev z₂,
            dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
            map_mul, map_mul, map_inv, dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂,
            dartDehnTwist_nontree_treeTwistCoeff 𝔸 T v₀ he₂ h₂,
            dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ he₂ h₂ hde hdrev z₂]

private theorem commute_dartDehnTwist_tree_tree_of_notMem (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e₁ e₂ : Γ.E} (he₁ : e₁ ∈ T.darts → T.IsAwayFrom v₀ e₁)
    (he₂ : e₂ ∈ T.darts → T.IsAwayFrom v₀ e₂)
    (h₁ : e₁ ∈ T.darts) (h₂ : e₂ ∈ T.darts) (hne : e₁ ≠ e₂)
    (h1not2 : Γ.src e₁ ∉ T.treeShadow v₀ e₂)
    (z₁ : Subgroup.centralizer ((𝔸.α e₁).range : Set (𝔸.vertexGroup (Γ.src e₁))))
    (z₂ : Subgroup.centralizer ((𝔸.α e₂).range : Set (𝔸.vertexGroup (Γ.src e₂)))) :
    Commute (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁) (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂) := by
  classical
  have h12 : ∀ w, dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂ (treeTwistCoeff 𝔸 T v₀ e₁ z₁ w) =
      treeTwistCoeff 𝔸 T v₀ e₁ z₁ w := fun w ↦ by
    rw [treeTwistCoeff_def]; split_ifs
    · rw [map_inv, dartDehnTwist_of_mem_darts_notMem 𝔸 T v₀ he₂ h₂ z₂ h1not2]
    · exact map_one _
  have h21 : ∀ w,
      dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁ (treeTwistCoeff 𝔸 T v₀ e₂ z₂ w) *
        treeTwistCoeff 𝔸 T v₀ e₁ z₁ w =
      treeTwistCoeff 𝔸 T v₀ e₁ z₁ w * treeTwistCoeff 𝔸 T v₀ e₂ z₂ w := by
    intro w
    by_cases hw2 : w ∈ T.treeShadow v₀ e₂
    · by_cases h2in1 : Γ.src e₂ ∈ T.treeShadow v₀ e₁
      · have hw1 : w ∈ T.treeShadow v₀ e₁ := T.treeShadow_subset_of_src_mem v₀ h2in1 hw2
        simp only [treeTwistCoeff_def, hw2, hw1, ↓reduceIte]
        rw [map_inv, dartDehnTwist_of_mem_darts_mem 𝔸 T v₀ he₁ h₁ z₁ h2in1]; group
      · have hw1 : w ∉ T.treeShadow v₀ e₁ := fun hw1 ↦ by
          rcases T.treeShadow_inter_dichotomy v₀ hne hw1 hw2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact h2in1 h
          · exact h1not2 h
        simp only [treeTwistCoeff_def, hw2, hw1, ↓reduceIte, mul_one, one_mul]
        rw [map_inv, dartDehnTwist_of_mem_darts_notMem 𝔸 T v₀ he₁ h₁ z₁ h2in1]
    · simp [treeTwistCoeff_def, hw2]
  refine commute_dartDehnTwist_of_gen 𝔸 T v₀ he₁ he₂ z₁ z₂ (fun v a ↦ ?_) fun d ↦ ?_
  · rw [dartDehnTwist_apply_of 𝔸 T v₀ he₂ h₂ z₂ v a,
      dartDehnTwist_apply_of 𝔸 T v₀ he₁ h₁ z₁ v a,
      map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
      dartDehnTwist_apply_of 𝔸 T v₀ he₁ h₁ z₁ v a,
      dartDehnTwist_apply_of 𝔸 T v₀ he₂ h₂ z₂ v a, h12 v, eq_mul_inv_of_mul_eq (h21 v)]
    group
  · by_cases hd : d ∈ T.darts
    · simp [π₁Tree.edge_eq_one hd]
    · rw [dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₂ h₂ hd z₂,
        dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
        map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
        dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₁ h₁ hd z₁,
        dartDehnTwist_edge_of_mem_darts_notMem_coeff 𝔸 T v₀ he₂ h₂ hd z₂,
        h12 (Γ.src d), h12 (Γ.tgt d),
        eq_mul_inv_of_mul_eq (h21 (Γ.src d)), eq_mul_inv_of_mul_eq (h21 (Γ.tgt d))]
      group

private theorem commute_dartDehnTwist_nontree_nontree (T : Γ.SpanningTree) (v₀ : Γ.V)
    {e₁ e₂ : Γ.E} (he₁ : e₁ ∈ T.darts → T.IsAwayFrom v₀ e₁)
    (he₂ : e₂ ∈ T.darts → T.IsAwayFrom v₀ e₂)
    (h₁ : e₁ ∉ T.darts) (h₂ : e₂ ∉ T.darts) (hne : e₁ ≠ e₂) (hner : e₁ ≠ Γ.rev e₂)
    (z₁ : Subgroup.centralizer ((𝔸.α e₁).range : Set (𝔸.vertexGroup (Γ.src e₁))))
    (z₂ : Subgroup.centralizer ((𝔸.α e₂).range : Set (𝔸.vertexGroup (Γ.src e₂)))) :
    Commute (dartDehnTwist 𝔸 T v₀ e₁ he₁ z₁) (dartDehnTwist 𝔸 T v₀ e₂ he₂ z₂) := by
  refine commute_dartDehnTwist_of_gen 𝔸 T v₀ he₁ he₂ z₁ z₂ (fun v a ↦ ?_) fun d ↦ ?_
  · simp [dartDehnTwist_of_notMem_darts, h₁, h₂]
  · by_cases hd1 : d = e₁
    · rw [hd1, dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₂ hne hner z₂,
        dartDehnTwist_edge_of_notMem_darts 𝔸 T v₀ _ h₁ z₁, map_mul, map_inv,
        dartDehnTwist_of_notMem_darts 𝔸 T v₀ _ h₂,
        dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₂ hne hner z₂]
    · by_cases hd1r : d = Γ.rev e₁
      · have h21 : Γ.rev e₁ ≠ e₂ := fun heq ↦ hner (by rw [← heq, Γ.rev_rev])
        have h22 : Γ.rev e₁ ≠ Γ.rev e₂ := fun heq ↦ hne (Γ.rev_injective heq)
        rw [hd1r, dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₂ h21 h22 z₂,
          dartDehnTwist_edge_rev_of_notMem_darts 𝔸 T v₀ _ h₁ z₁, map_mul,
          dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₂ h21 h22 z₂,
          dartDehnTwist_of_notMem_darts 𝔸 T v₀ _ h₂]
      · by_cases hd2 : d = e₂
        · rw [hd2, dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₁ (hd2 ▸ hd1) (hd2 ▸ hd1r) z₁,
            dartDehnTwist_edge_of_notMem_darts 𝔸 T v₀ _ h₂ z₂, map_mul, map_inv,
            dartDehnTwist_of_notMem_darts 𝔸 T v₀ _ h₁,
            dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₁ (hd2 ▸ hd1) (hd2 ▸ hd1r) z₁]
        · by_cases hd2r : d = Γ.rev e₂
          · rw [hd2r,
              dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₁ (hd2r ▸ hd1) (hd2r ▸ hd1r) z₁,
              dartDehnTwist_edge_rev_of_notMem_darts 𝔸 T v₀ _ h₂ z₂, map_mul,
              dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₁ (hd2r ▸ hd1) (hd2r ▸ hd1r) z₁,
              dartDehnTwist_of_notMem_darts 𝔸 T v₀ _ h₁]
          · rw [dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₂ hd2 hd2r z₂,
              dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₁ hd1 hd1r z₁,
              dartDehnTwist_edge_ne_of_notMem_darts 𝔸 T v₀ _ h₂ hd2 hd2r z₂]

/-- **Levitt Edge-Twist Commutativity**: edge Dehn twists attached to distinct geometric edges
`g₁ ≠ g₂` pairwise commute in `MulAut (π₁Tree 𝔸 T.darts)` (and hence in `MulAut.OutAut`). -/
theorem commute_edgeDehnTwist (T : Γ.SpanningTree) (v₀ : Γ.V) {g₁ g₂ : Γ.GeomEdge}
    (hg : g₁ ≠ g₂)
    (z₁ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g₁)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g₁)))))
    (z₂ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g₂)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g₂))))) :
    Commute (edgeDehnTwist 𝔸 T v₀ g₁ z₁) (edgeDehnTwist 𝔸 T v₀ g₂ z₂) := by
  let e₁ := T.orientDart v₀ g₁
  let e₂ := T.orientDart v₀ g₂
  have hne : e₁ ≠ e₂ := fun h ↦ hg (T.orientDart_injective v₀ h)
  have hner : e₁ ≠ Γ.rev e₂ := T.orientDart_ne_rev_orientDart v₀ hg
  by_cases h₁ : e₁ ∈ T.darts <;> by_cases h₂ : e₂ ∈ T.darts
  · have hnotboth : ¬ (Γ.src e₁ ∈ T.treeShadow v₀ e₂ ∧ Γ.src e₂ ∈ T.treeShadow v₀ e₁) := by
      rintro ⟨h12, h21⟩
      have hl1 := (T.length_path_src_lt_of_mem_treeShadow v₀ h21).2
      have hl2 := (T.length_path_src_lt_of_mem_treeShadow v₀ h12).2; omega
    by_cases h1in2 : Γ.src e₁ ∈ T.treeShadow v₀ e₂
    · exact (commute_dartDehnTwist_tree_tree_of_notMem 𝔸 T v₀
        (fun h ↦ T.isAwayFrom_orientDart v₀ h) (fun h ↦ T.isAwayFrom_orientDart v₀ h)
        h₂ h₁ hne.symm (fun h21 ↦ hnotboth ⟨h1in2, h21⟩) z₂ z₁).symm
    · exact commute_dartDehnTwist_tree_tree_of_notMem 𝔸 T v₀
        (fun h ↦ T.isAwayFrom_orientDart v₀ h) (fun h ↦ T.isAwayFrom_orientDart v₀ h)
        h₁ h₂ hne h1in2 z₁ z₂
  · exact commute_dartDehnTwist_tree_nontree 𝔸 T v₀
      (fun h ↦ T.isAwayFrom_orientDart v₀ h) (fun h ↦ T.isAwayFrom_orientDart v₀ h) h₁ h₂ z₁ z₂
  · exact (commute_dartDehnTwist_tree_nontree 𝔸 T v₀
      (fun h ↦ T.isAwayFrom_orientDart v₀ h) (fun h ↦ T.isAwayFrom_orientDart v₀ h)
      h₂ h₁ z₂ z₁).symm
  · exact commute_dartDehnTwist_nontree_nontree 𝔸 T v₀
      (fun h ↦ T.isAwayFrom_orientDart v₀ h) (fun h ↦ T.isAwayFrom_orientDart v₀ h)
      h₁ h₂ hne hner z₁ z₂

/-- Outer Dehn twists attached to distinct geometric edges commute in
`MulAut.OutAut (π₁Tree 𝔸 T.darts)`. -/
theorem commute_edgeOuterDehnTwistHom (T : Γ.SpanningTree) (v₀ : Γ.V) {g₁ g₂ : Γ.GeomEdge}
    (hg : g₁ ≠ g₂)
    (z₁ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g₁)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g₁)))))
    (z₂ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g₂)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g₂))))) :
    Commute (edgeOuterDehnTwistHom 𝔸 T v₀ g₁ z₁) (edgeOuterDehnTwistHom 𝔸 T v₀ g₂ z₂) :=
  (commute_edgeDehnTwist 𝔸 T v₀ hg z₁ z₂).map
    (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts)))

/-- Every edge Dehn twist preserves the family of vertex-group images in `π₁Tree 𝔸 T.darts` up to
conjugation, so its outer class lies in `MulAut.OutAut.subgroupFamilyStabilizer`. -/
theorem edgeDehnTwist_preservesSubgroupFamily (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    MulAut.PreservesSubgroupFamily
      (Set.range fun v : Γ.V ↦ (π₁Tree.of T.darts v).range)
      (edgeDehnTwist 𝔸 T v₀ g z) := by
  have hdir : ∀ (σ : MulAut (π₁Tree 𝔸 T.darts)),
      (∀ v : Γ.V, ∃ h : π₁Tree 𝔸 T.darts,
        ((π₁Tree.of T.darts v).range.map σ.toMonoidHom).map
          (MulAut.conj h).toMonoidHom = (π₁Tree.of T.darts v).range) →
      ∀ B ∈ Set.range (fun v : Γ.V ↦ (π₁Tree.of T.darts v).range),
        ∃ B' ∈ Set.range (fun v : Γ.V ↦ (π₁Tree.of T.darts v).range),
          ∃ h : π₁Tree 𝔸 T.darts,
            (B.map σ.toMonoidHom).map (MulAut.conj h).toMonoidHom = B' := by
    rintro σ hσ B ⟨v, rfl⟩; obtain ⟨h, hh⟩ := hσ v; exact ⟨_, ⟨v, rfl⟩, h, hh⟩
  have hτ : ∀ (z' : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) (v : Γ.V),
      ∃ h : π₁Tree 𝔸 T.darts,
        ((π₁Tree.of T.darts v).range.map (edgeDehnTwist 𝔸 T v₀ g z').toMonoidHom).map
          (MulAut.conj h).toMonoidHom = (π₁Tree.of T.darts v).range := by
    intro z' v
    by_cases htree : T.orientDart v₀ g ∈ T.darts
    · refine ⟨(treeTwistCoeff 𝔸 T v₀ (T.orientDart v₀ g) z' v)⁻¹, ?_⟩
      ext x
      simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      constructor
      · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
        refine ⟨a, ?_⟩; rw [edgeDehnTwist_def, dartDehnTwist_apply_of 𝔸 T v₀ _ htree]; group
      · rintro ⟨a, rfl⟩
        refine ⟨edgeDehnTwist 𝔸 T v₀ g z' (π₁Tree.of T.darts v a), ⟨_, ⟨a, rfl⟩, rfl⟩, ?_⟩
        rw [edgeDehnTwist_def, dartDehnTwist_apply_of 𝔸 T v₀ _ htree]; group
    · refine ⟨1, ?_⟩
      ext x
      simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, one_mul, inv_one, mul_one]
      constructor
      · rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a, (edgeDehnTwist_def 𝔸 T v₀ g z' ▸
          dartDehnTwist_of_notMem_darts 𝔸 T v₀ _ htree z' v a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, ⟨π₁Tree.of T.darts v a, ⟨a, rfl⟩, rfl⟩, edgeDehnTwist_def 𝔸 T v₀ g z' ▸
          dartDehnTwist_of_notMem_darts 𝔸 T v₀ _ htree z' v a⟩
  refine ⟨hdir (edgeDehnTwist 𝔸 T v₀ g z) (hτ z), ?_⟩
  simpa only [← edgeDehnTwist_inv] using hdir (edgeDehnTwist 𝔸 T v₀ g z⁻¹) (hτ z⁻¹)

/-- Every outer edge Dehn twist lies in `MulAut.OutAut.subgroupFamilyStabilizer` for the vertex
groups of `(𝔸, Γ)`. -/
theorem edgeOuterDehnTwistHom_mem_subgroupFamilyStabilizer (T : Γ.SpanningTree) (v₀ : Γ.V)
    (g : Γ.GeomEdge)
    (z : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))) :
    edgeOuterDehnTwistHom 𝔸 T v₀ g z ∈
      MulAut.OutAut.subgroupFamilyStabilizer
        (Set.range fun v : Γ.V ↦ (π₁Tree.of T.darts v).range) :=
  (MulAut.OutAut.mk'_mem_subgroupFamilyStabilizer_iff _ _).mpr
    (edgeDehnTwist_preservesSubgroupFamily 𝔸 T v₀ g z)

private theorem edgeCenterToCentralizer_aux {α : Type*} (M : α → Type*) [∀ a, Group (M a)]
    {a b : α} (h : a = b) (c : Subgroup.center (M b)) (d : M a) :
    d * MulEquiv.cast (M := M) h.symm c.1 = MulEquiv.cast (M := M) h.symm c.1 * d := by
  subst h; exact Subgroup.mem_center_iff.mp c.2 d

/-- Canonical homomorphism embedding the center `Z(𝔸.edgeGroup g)` into the centralizer of
`(𝔸.α (T.orientDart v₀ g)).range` inside `𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))`. -/
noncomputable def edgeCenterToCentralizer (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    Subgroup.center (𝔸.edgeGroup g) →*
      Subgroup.centralizer
        ((𝔸.α (T.orientDart v₀ g)).range :
          Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))) where
  toFun c := ⟨𝔸.α (T.orientDart v₀ g)
      (MulEquiv.cast (M := 𝔸.edgeGroup) (T.toGeomEdge_orientDart v₀ g).symm c.1), by
    rintro _ ⟨d, rfl⟩
    rw [← map_mul, ← map_mul,
      edgeCenterToCentralizer_aux 𝔸.edgeGroup (T.toGeomEdge_orientDart v₀ g) c d]⟩
  map_one' := Subtype.ext (by simp only [OneMemClass.coe_one, map_one])
  map_mul' _ _ := Subtype.ext (by simp only [Subgroup.coe_mul, map_mul])

/-- Definitional unfolding of `TauCeti.GraphOfGroups.edgeCenterToCentralizer`. -/
theorem edgeCenterToCentralizer_def (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    (fun c : Subgroup.center (𝔸.edgeGroup g) ↦
      (edgeCenterToCentralizer 𝔸 T v₀ g c :
        𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))) =
      fun c ↦ 𝔸.α (T.orientDart v₀ g)
        (MulEquiv.cast (M := 𝔸.edgeGroup) (T.toGeomEdge_orientDart v₀ g).symm c.1) := by rfl

/-- Evaluation of `TauCeti.GraphOfGroups.edgeCenterToCentralizer`. -/
theorem edgeCenterToCentralizer_apply (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (c : Subgroup.center (𝔸.edgeGroup g)) :
    (edgeCenterToCentralizer 𝔸 T v₀ g c : 𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))) =
      𝔸.α (T.orientDart v₀ g)
        (MulEquiv.cast (M := 𝔸.edgeGroup) (T.toGeomEdge_orientDart v₀ g).symm c.1) := by rfl

/-- **Central Edge Dehn Twist Homomorphism** `Z(A_g) →* MulAut (π₁Tree 𝔸 T.darts)`. -/
noncomputable def centerEdgeDehnTwistHom (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    Subgroup.center (𝔸.edgeGroup g) →* MulAut (π₁Tree 𝔸 T.darts) :=
  (edgeDehnTwistHom 𝔸 T v₀ g).comp (edgeCenterToCentralizer 𝔸 T v₀ g)

/-- Definitional unfolding of `TauCeti.GraphOfGroups.centerEdgeDehnTwistHom`. -/
theorem centerEdgeDehnTwistHom_def (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge) :
    centerEdgeDehnTwistHom 𝔸 T v₀ g =
      (edgeDehnTwistHom 𝔸 T v₀ g).comp (edgeCenterToCentralizer 𝔸 T v₀ g) := by rfl

/-- Evaluation of `TauCeti.GraphOfGroups.centerEdgeDehnTwistHom`. -/
@[simp] theorem centerEdgeDehnTwistHom_apply (T : Γ.SpanningTree) (v₀ : Γ.V) (g : Γ.GeomEdge)
    (c : Subgroup.center (𝔸.edgeGroup g)) :
    centerEdgeDehnTwistHom 𝔸 T v₀ g c =
      edgeDehnTwist 𝔸 T v₀ g (edgeCenterToCentralizer 𝔸 T v₀ g c) := by rfl

/-- **Central Twist Subgroup** in `MulAut (π₁Tree 𝔸 T.darts)`, generated by all central edge Dehn
twists across `Γ.GeomEdge`. -/
noncomputable def centralTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Subgroup (MulAut (π₁Tree 𝔸 T.darts)) :=
  Subgroup.closure (⋃ g : Γ.GeomEdge, ((centerEdgeDehnTwistHom 𝔸 T v₀ g).range : Set _))

/-- Definitional unfolding of `TauCeti.GraphOfGroups.centralTwistSubgroup`. -/
theorem centralTwistSubgroup_def (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralTwistSubgroup 𝔸 T v₀ =
      Subgroup.closure (⋃ g : Γ.GeomEdge, ((centerEdgeDehnTwistHom 𝔸 T v₀ g).range : Set _)) := by
  rfl

/-- **Central Outer Twist Subgroup** in `MulAut.OutAut (π₁Tree 𝔸 T.darts)`. -/
noncomputable def centralOuterTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Subgroup (MulAut.OutAut (π₁Tree 𝔸 T.darts)) :=
  (centralTwistSubgroup 𝔸 T v₀).map (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts)))

/-- Definitional unfolding of `TauCeti.GraphOfGroups.centralOuterTwistSubgroup`. -/
theorem centralOuterTwistSubgroup_def (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralOuterTwistSubgroup 𝔸 T v₀ =
      (centralTwistSubgroup 𝔸 T v₀).map
        (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts))) := by rfl

/-- Membership characterization for `TauCeti.GraphOfGroups.centralOuterTwistSubgroup`. -/
theorem mem_centralOuterTwistSubgroup_iff (T : Γ.SpanningTree) (v₀ : Γ.V)
    (x : MulAut.OutAut (π₁Tree 𝔸 T.darts)) :
    x ∈ centralOuterTwistSubgroup 𝔸 T v₀ ↔
      ∃ Φ ∈ centralTwistSubgroup 𝔸 T v₀,
        QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts)) Φ = x :=
  Iff.rfl

/-- **Levitt Centralizer Twist Subgroup** in `MulAut (π₁Tree 𝔸 T.darts)`, generated by all edge
centralizer Dehn twists across `Γ.GeomEdge`. -/
noncomputable def centralizerTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Subgroup (MulAut (π₁Tree 𝔸 T.darts)) :=
  ⨆ g : Γ.GeomEdge, (edgeDehnTwistHom 𝔸 T v₀ g).range

/-- Definitional unfolding of `TauCeti.GraphOfGroups.centralizerTwistSubgroup`. -/
theorem centralizerTwistSubgroup_def (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralizerTwistSubgroup 𝔸 T v₀ =
      ⨆ g : Γ.GeomEdge, (edgeDehnTwistHom 𝔸 T v₀ g).range := by rfl

/-- **Levitt Centralizer Outer Twist Subgroup** in `MulAut.OutAut (π₁Tree 𝔸 T.darts)`. -/
noncomputable def centralizerOuterTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Subgroup (MulAut.OutAut (π₁Tree 𝔸 T.darts)) :=
  (centralizerTwistSubgroup 𝔸 T v₀).map (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts)))

/-- Definitional unfolding of `TauCeti.GraphOfGroups.centralizerOuterTwistSubgroup`. -/
theorem centralizerOuterTwistSubgroup_def (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralizerOuterTwistSubgroup 𝔸 T v₀ =
      (centralizerTwistSubgroup 𝔸 T v₀).map
        (QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts))) := by rfl

/-- Membership characterization for `TauCeti.GraphOfGroups.centralizerOuterTwistSubgroup`. -/
theorem mem_centralizerOuterTwistSubgroup_iff (T : Γ.SpanningTree) (v₀ : Γ.V)
    (x : MulAut.OutAut (π₁Tree 𝔸 T.darts)) :
    x ∈ centralizerOuterTwistSubgroup 𝔸 T v₀ ↔
      ∃ Φ ∈ centralizerTwistSubgroup 𝔸 T v₀,
        QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts)) Φ = x :=
  Iff.rfl

private theorem isMulCommutative_closure_of_pairwise {G : Type*} [Group G] {S : Set G}
    (hS : S.Pairwise Commute) : IsMulCommutative (Subgroup.closure S) := by
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  have hmem : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, Commute x y := by
    intro x hx y hy
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      induction hy using Subgroup.closure_induction with
      | mem y hy => by_cases hxy : x = y <;> [rw [hxy]; exact hS hx hy hxy]
      | one => exact Commute.one_right x
      | mul _ _ _ _ ih1 ih2 => exact ih1.mul_right ih2
      | inv _ _ ih => exact ih.inv_right
    | one => exact Commute.one_left y
    | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2
    | inv _ _ ih => exact ih.inv_left
  exact hmem a.1 a.2 b.1 b.2

/-- The central twist subgroup `centralTwistSubgroup 𝔸 T v₀` is commutative (for arbitrary `Γ`). -/
theorem isMulCommutative_centralTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    IsMulCommutative (centralTwistSubgroup 𝔸 T v₀) := by
  refine isMulCommutative_closure_of_pairwise ?_
  rintro x hx y hy _
  simp only [Set.mem_iUnion, SetLike.mem_coe, MonoidHom.mem_range] at hx hy
  obtain ⟨g₁, c₁, rfl⟩ := hx; obtain ⟨g₂, c₂, rfl⟩ := hy
  by_cases hg : g₁ = g₂
  · subst hg; simp only [centerEdgeDehnTwistHom_def, MonoidHom.comp_apply]
    have hc : Commute c₁ c₂ := Subtype.ext (Subgroup.mem_center_iff.mp c₁.2 c₂.1).symm
    exact (hc.map (edgeCenterToCentralizer 𝔸 T v₀ g₁)).map (edgeDehnTwistHom 𝔸 T v₀ g₁)
  · exact commute_edgeDehnTwist 𝔸 T v₀ hg _ _

/-- The central outer twist subgroup `centralOuterTwistSubgroup 𝔸 T v₀` is commutative. -/
theorem isMulCommutative_centralOuterTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    IsMulCommutative (centralOuterTwistSubgroup 𝔸 T v₀) := by
  have := isMulCommutative_centralTwistSubgroup 𝔸 T v₀
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  obtain ⟨x, hx, hxa⟩ := a.2; obtain ⟨y, hy, hyb⟩ := b.2
  have hxy : x * y = y * x :=
    congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : centralTwistSubgroup 𝔸 T v₀) ⟨y, hy⟩)
  simp only [Subgroup.coe_mul, ← hxa, ← hyb, ← map_mul, hxy]

/-- The central outer twist subgroup `centralOuterTwistSubgroup 𝔸 T v₀` is virtually abelian for
any graph of groups `𝔸`. -/
theorem isVirtuallyAbelian_centralOuterTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Group.IsVirtuallyAbelian (centralOuterTwistSubgroup 𝔸 T v₀) :=
  have := isMulCommutative_centralOuterTwistSubgroup 𝔸 T v₀
  Group.IsVirtuallyCommutative.isVirtuallyAbelian

private theorem noncommProd_eq_one_of_forall {ι M : Type*} [Monoid M] (s : Finset ι) (f : ι → M)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i = 1) :
    s.noncommProd f hcomm = 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact Finset.noncommProd_empty f hcomm
  | @insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem t a f hcomm ha,
      hf a (Finset.mem_insert_self a t), one_mul]
    exact ih _ (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem noncommProd_eq_single_of_ne {ι M : Type*} [Monoid M] (s : Finset ι) (f : ι → M)
    (hcomm : (s : Set ι).Pairwise (Function.onFun Commute f)) {a : ι} (ha : a ∈ s)
    (hf : ∀ i ∈ s, i ≠ a → f i = 1) : s.noncommProd f hcomm = f a := by
  classical
  have hcongr : s.noncommProd f hcomm = (insert a (s.erase a)).noncommProd f
      (by rw [Finset.insert_erase ha]; exact hcomm) :=
    Finset.noncommProd_congr (Finset.insert_erase ha).symm (fun _ _ ↦ rfl) _
  rw [hcongr, Finset.noncommProd_insert_of_notMem (s.erase a) a f _ (Finset.notMem_erase a s),
    noncommProd_eq_one_of_forall (s.erase a) f _
      (fun i hi ↦ hf i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)), mul_one]

private theorem commute_edgeDehnTwistHom (T : Γ.SpanningTree) (v₀ : Γ.V) {g₁ g₂ : Γ.GeomEdge}
    (hg : g₁ ≠ g₂)
    (z₁ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g₁)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g₁)))))
    (z₂ : Subgroup.centralizer
      ((𝔸.α (T.orientDart v₀ g₂)).range :
        Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g₂))))) :
    Commute (edgeDehnTwistHom 𝔸 T v₀ g₁ z₁) (edgeDehnTwistHom 𝔸 T v₀ g₂ z₂) :=
  commute_edgeDehnTwist 𝔸 T v₀ hg z₁ z₂

private noncomputable def centralizerTwistProdHom (T : Γ.SpanningTree) (v₀ : Γ.V)
    [Fintype Γ.GeomEdge] :
    (∀ g : Γ.GeomEdge,
      ↥(Subgroup.centralizer
        ((𝔸.α (T.orientDart v₀ g)).range :
          Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))))) →*
      MulAut (π₁Tree 𝔸 T.darts) where
  toFun x := Finset.univ.noncommProd (fun g ↦ edgeDehnTwistHom 𝔸 T v₀ g (x g))
    (fun _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _)
  map_one' := noncommProd_eq_one_of_forall Finset.univ _ _ fun _ _ ↦ map_one _
  map_mul' x y := by
    have hpw : ∀ f : ∀ g : Γ.GeomEdge,
        ↥(Subgroup.centralizer ((𝔸.α (T.orientDart v₀ g)).range :
          Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g))))),
        (↑(Finset.univ : Finset Γ.GeomEdge) : Set Γ.GeomEdge).Pairwise
          (Function.onFun Commute fun g ↦ edgeDehnTwistHom 𝔸 T v₀ g (f g)) :=
      fun _ _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _
    have hmul : Finset.univ.noncommProd
        (fun g ↦ edgeDehnTwistHom 𝔸 T v₀ g ((x * y) g)) (hpw (x * y)) =
      Finset.univ.noncommProd
        ((fun g ↦ edgeDehnTwistHom 𝔸 T v₀ g (x g)) * (fun g ↦ edgeDehnTwistHom 𝔸 T v₀ g (y g)))
        (Finset.noncommProd_mul_distrib_aux (hpw x) (hpw y)
          (fun _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _)) :=
      Finset.noncommProd_congr rfl (fun _ _ ↦ map_mul _ _ _) _
    rw [hmul]
    exact Finset.noncommProd_mul_distrib _ _ (hpw x) (hpw y)
      (fun _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _)

private theorem range_centralizerTwistProdHom (T : Γ.SpanningTree) (v₀ : Γ.V)
    [Fintype Γ.GeomEdge] :
    (centralizerTwistProdHom 𝔸 T v₀).range = centralizerTwistSubgroup 𝔸 T v₀ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact Finset.noncommProd_induction Finset.univ (fun g ↦ edgeDehnTwistHom 𝔸 T v₀ g (x g))
      (fun _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _)
      (· ∈ centralizerTwistSubgroup 𝔸 T v₀) (fun _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
      (Subgroup.one_mem _) fun g _ ↦ Subgroup.mem_iSup_of_mem g ⟨x g, rfl⟩
  · refine iSup_le fun g _ ⟨z, hz⟩ ↦ ?_
    classical
    let x : ∀ g' : Γ.GeomEdge,
        ↥(Subgroup.centralizer
          ((𝔸.α (T.orientDart v₀ g')).range :
            Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g'))))) :=
      fun g' ↦ if h : g' = g then h ▸ z else 1
    refine ⟨x, ?_⟩
    rw [← hz]
    change Finset.univ.noncommProd (fun g' ↦ edgeDehnTwistHom 𝔸 T v₀ g' (x g'))
      (fun _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _) = _
    have hsingle := noncommProd_eq_single_of_ne Finset.univ
      (fun g' ↦ edgeDehnTwistHom 𝔸 T v₀ g' (x g'))
      (fun _ _ _ _ hne ↦ commute_edgeDehnTwistHom 𝔸 T v₀ hne _ _)
      (Finset.mem_univ g) fun g' _ hne ↦ by
        dsimp only [x]; split_ifs with h <;> [exact absurd h hne; exact map_one _]
    rw [hsingle]; dsimp only [x]; split_ifs with h <;> [rfl; exact absurd rfl h]

private theorem isVirtuallyAbelian_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : Group.IsVirtuallyAbelian G) :
    Group.IsVirtuallyAbelian H := by
  have : f.range.FiniteIndex := by rw [MonoidHom.range_eq_top.mpr hf]; infer_instance
  exact Group.IsVirtuallyAbelian.of_range_finiteIndex f hG

private noncomputable def centralizerTwistSurj (T : Γ.SpanningTree) (v₀ : Γ.V)
    [Fintype Γ.GeomEdge] :
    (∀ g : Γ.GeomEdge,
      ↥(Subgroup.centralizer
        ((𝔸.α (T.orientDart v₀ g)).range :
          Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))))) →*
      centralizerTwistSubgroup 𝔸 T v₀ :=
  (centralizerTwistProdHom 𝔸 T v₀).codRestrict (centralizerTwistSubgroup 𝔸 T v₀)
    fun x ↦ (range_centralizerTwistProdHom 𝔸 T v₀) ▸ ⟨x, rfl⟩

private theorem centralizerTwistSurj_surjective (T : Γ.SpanningTree) (v₀ : Γ.V)
    [Fintype Γ.GeomEdge] : Function.Surjective (centralizerTwistSurj 𝔸 T v₀) := by
  rintro ⟨y, hy⟩; rw [← range_centralizerTwistProdHom 𝔸 T v₀] at hy
  obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩

private noncomputable def centralizerOuterQuotHom (T : Γ.SpanningTree) (v₀ : Γ.V) :
    centralizerTwistSubgroup 𝔸 T v₀ →* centralizerOuterTwistSubgroup 𝔸 T v₀ where
  toFun y := ⟨QuotientGroup.mk' (MulAut.innerAut (π₁Tree 𝔸 T.darts)) y.1, y.1, y.2, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private theorem centralizerOuterQuotHom_surjective (T : Γ.SpanningTree) (v₀ : Γ.V) :
    Function.Surjective (centralizerOuterQuotHom 𝔸 T v₀) := by
  rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩

/-- **Levitt Virtual-Abelian Twist Theorem**: if `Γ.GeomEdge` is finite and every edge-group
centralizer `C_{A_{src}}(α_e(A_e))` is virtually abelian (as holds for cyclic edge stabilizers in
hyperbolic/free/finite vertex groups), then both `centralizerTwistSubgroup 𝔸 T v₀ ≤ Aut(π₁)` and
`centralizerOuterTwistSubgroup 𝔸 T v₀ ≤ Out(π₁)` are virtually abelian. -/
theorem isVirtuallyAbelian_centralizerTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V)
    [Finite Γ.GeomEdge]
    (hva : ∀ g : Γ.GeomEdge,
      Group.IsVirtuallyAbelian
        (Subgroup.centralizer
          ((𝔸.α (T.orientDart v₀ g)).range :
            Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))))) :
    Group.IsVirtuallyAbelian (centralizerTwistSubgroup 𝔸 T v₀) ∧
      Group.IsVirtuallyAbelian (centralizerOuterTwistSubgroup 𝔸 T v₀) := by
  let _ := Fintype.ofFinite Γ.GeomEdge
  have hpi_va := Group.IsVirtuallyAbelian.pi _ hva
  have hsub_va := isVirtuallyAbelian_of_surjective _ (centralizerTwistSurj_surjective 𝔸 T v₀) hpi_va
  exact ⟨hsub_va,
    isVirtuallyAbelian_of_surjective _ (centralizerOuterQuotHom_surjective 𝔸 T v₀) hsub_va⟩

/-- If `Γ.GeomEdge` is finite and every edge-group centralizer `C_{A_{src}}(α_e(A_e))` is finite,
then both `centralizerTwistSubgroup 𝔸 T v₀` and `centralizerOuterTwistSubgroup 𝔸 T v₀` are
finite. -/
theorem finite_centralizerTwistSubgroup (T : Γ.SpanningTree) (v₀ : Γ.V)
    [Finite Γ.GeomEdge]
    (hfin : ∀ g : Γ.GeomEdge,
      Finite
        (Subgroup.centralizer
          ((𝔸.α (T.orientDart v₀ g)).range :
            Set (𝔸.vertexGroup (Γ.src (T.orientDart v₀ g)))))) :
    Finite (centralizerTwistSubgroup 𝔸 T v₀) ∧
      Finite (centralizerOuterTwistSubgroup 𝔸 T v₀) := by
  let _ := Fintype.ofFinite Γ.GeomEdge
  have : Finite (centralizerTwistSubgroup 𝔸 T v₀) :=
    Finite.of_surjective _ (centralizerTwistSurj_surjective 𝔸 T v₀)
  exact ⟨this, Finite.of_surjective _ (centralizerOuterQuotHom_surjective 𝔸 T v₀)⟩

end EdgeDehnTwists

end TauCeti.GraphOfGroups
