/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import PaperLib.GroupTheory.Nilpotent.ResiduallyP
public import PaperLib.GroupTheory.Nilpotent.TransfiniteCentral

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
import PaperLib.GroupTheory.FreeGroup.HallSeparability
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import PaperLib.GroupTheory.Quotient.Hopfian
import PaperLib.GroupTheory.SmallCancellation.FreeProduct
import TauCeti.GroupTheory.PGroup

/-!
# Residually Nilpotent Groups, Residual Kernels, and Gruenberg's Free Product Theorem

This file develops the theory of residually nilpotent groups (`Group.IsResiduallyNilpotent`),
residual kernels and Mal'cev–Gruenberg inclusion theorems, and Gruenberg's theorem (1957) on
residual `p`-finiteness and residual nilpotence of free products under standard Lean axioms.

## Main definitions

* `Group.IsResiduallyNilpotent`: a group `G` in which every `g ≠ 1` avoids some normal subgroup
  `N ⊴ G` with nilpotent quotient `G ⧸ N`.
* `Group.finiteIndexSubgroupInf`: the finite-index residual `⨅ (N : Subgroup G) [N.FiniteIndex], N`.
* `Group.pGroupIndexSubgroupInf`: the `p`-finite residual of a group `G`.

## Main results

* `Group.isResiduallyNilpotent_iff_iInf_lowerCentralSeries`,
  `Group.isResiduallyNilpotent_iff_transfiniteLowerCentral_omega0`: equivalence of residual
  nilpotence with vanishing of `⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n` and of the
  `ω₀`-th transfinite lower central term.
* `Group.IsResiduallyNilpotent.isTransfinitelyNilpotent`,
  `Group.IsResiduallyNilpotent.commutator_ne_top_of_nontrivial`,
  `Group.IsResiduallyPFinite.isResiduallyNilpotent`,
  `Group.IsResiduallyNilpotent.residuallyFinite`: links to transfinite nilpotence, non-perfectness,
  residual `p`-finiteness, and residual finiteness for finitely generated groups.
* `Group.IsResiduallyNilpotent.of_injective`, `Group.IsResiduallyNilpotent.instSubgroup`,
  `MulEquiv.isResiduallyNilpotent_iff`, `Group.IsResiduallyNilpotent.prod`,
  `Group.IsResiduallyNilpotent.pi`, `FreeGroup.instIsResiduallyNilpotent`: permanence properties and
  residual nilpotence of free groups.
* `Group.finiteIndexSubgroupInf_le_iInf_lowerCentralSeries`,
  `Group.iInf_lowerCentralSeries_le_pGroupIndexSubgroupInf`,
  `Group.iInf_pGroupIndexSubgroupInf_le_iInf_lowerCentralSeries`,
  `Group.iInf_lowerCentralSeries_eq_iInf_pGroupIndexSubgroupInf`: Mal'cev–Hirsch and
  Gruenberg–Mal'cev residual kernel inclusions and equality for finitely generated groups.
* `Group.IsResiduallyPFinite.of_normal_isPGroup_finiteIndex`,
  `Monoid.Coprod.isFreeGroup_ker_toProd`, `Monoid.Coprod.residuallyFinite_of_finite`,
  `Monoid.Coprod.isResiduallyPFinite_of_finite`,
  `Monoid.Coprod.isResiduallyNilpotent_multiplicative_int_left`,
  `Monoid.Coprod.isResiduallyNilpotent_multiplicative_int_right`: Bass–Serre free-kernel theorem
  and Gruenberg's free product theorem for `Multiplicative ℤ ∗ P` and `P ∗ Multiplicative ℤ`.
* `FreeGroup.isResiduallyNilpotent_finTwo_and_not_isNilpotent`,
  `Multiplicative.isResiduallyPFinite_coprod_int_zmod_witness`,
  `AlternatingGroup.not_isResiduallyNilpotent_finFive`: separation and sharpness witnesses.

## References

* K. W. Gruenberg, *Residual Properties of Infinite Soluble Groups*, Proc. London Math. Soc. (3)
  **7** (1957), 29–62, doi:10.1112/plms/s3-7.1.29.
* W. Magnus, *Beziehungen zwischen Gruppen und Idealen in einem speziellen Ring*, Math. Ann.
  **111** (1935), 259–280, doi:10.1007/bf01472217.
* W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory*, Interscience, 1966.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer GTM 80, 1982,
  doi:10.1007/978-1-4684-0128-8.

## Tags

residually nilpotent group, lower central series, residual kernel, Gruenberg's theorem, free product
-/

public section

/-! ### 1. Residually Nilpotent Groups and Characterizations -/

namespace Group

/-- A group `G` is **residually nilpotent** (`Group.IsResiduallyNilpotent G`) if every
non-identity element `g ≠ 1` avoids some normal subgroup `N ⊴ G` whose quotient `G ⧸ N` is
nilpotent (`Group.IsNilpotent (G ⧸ N)`). -/
@[mk_iff isResiduallyNilpotent_def]
class IsResiduallyNilpotent (G : Type*) [Group G] : Prop where
  /-- Every non-identity element avoids a normal subgroup with nilpotent quotient. -/
  exists_normal_isNilpotent_notMem :
    ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), IsNilpotent (G ⧸ N) ∧ g ∉ N

/-- Characterization of `Group.IsResiduallyNilpotent`: every `g ≠ 1` avoids a normal subgroup
`N ⊴ G` with `IsNilpotent (G ⧸ N)`. -/
@[simp, grind =]
theorem isResiduallyNilpotent_iff {G : Type*} [Group G] :
    IsResiduallyNilpotent G ↔
      ∀ g : G, g ≠ 1 → ∃ (N : Subgroup G) (_ : N.Normal), IsNilpotent (G ⧸ N) ∧ g ∉ N :=
  isResiduallyNilpotent_def G

private lemma isNilpotent_of_injective {G H : Type*} [Group G] [Group H] [IsNilpotent H]
    {f : G →* H} (hf : Function.Injective f) : IsNilpotent G :=
  nilpotent_of_mulEquiv (MonoidHom.ofInjective hf).symm

private lemma isNilpotent_quotient_comap {G H : Type*} [Group G] [Group H]
    (f : H →* G) (N : Subgroup G) [N.Normal] [IsNilpotent (G ⧸ N)] :
    IsNilpotent (H ⧸ N.comap f) := by
  let π : H →* G ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : N.comap f = π.ker := by
    ext y
    simp [π, QuotientGroup.eq_one_iff]
  exact isNilpotent_of_injective
    (f := (QuotientGroup.kerLift π).comp (QuotientGroup.quotientMulEquivOfEq hker).toMonoidHom)
    ((QuotientGroup.kerLift_injective π).comp (QuotientGroup.quotientMulEquivOfEq hker).injective)

/-- A group `G` is residually nilpotent if every `g ≠ 1` survives under some group homomorphism
into a nilpotent group. -/
theorem isResiduallyNilpotent_of_forall_exists_monoidHom.{u} {G : Type*} [Group G]
    (h : ∀ g : G, g ≠ 1 →
      ∃ (Q : Type u) (_ : Group Q) (_ : IsNilpotent Q) (φ : G →* Q), φ g ≠ 1) :
    IsResiduallyNilpotent G := by
  rw [isResiduallyNilpotent_iff]
  intro g hg
  obtain ⟨Q, _, _, φ, hφ⟩ := h g hg
  exact ⟨φ.ker, inferInstance, isNilpotent_of_injective (QuotientGroup.kerLift_injective φ),
    by simpa using hφ⟩

/-- For any group `G` and `n : ℕ`, the quotient `G ⧸ (⊤ : Subgroup G).lowerCentralSeries n` is
nilpotent. -/
theorem isNilpotent_quotient_lowerCentralSeries (G : Type*) [Group G] (n : ℕ) :
    IsNilpotent (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨n, ?_⟩
  let N := (⊤ : Subgroup G).lowerCentralSeries n
  let π := QuotientGroup.mk' N
  have htop : (⊤ : Subgroup (G ⧸ N)) = (⊤ : Subgroup G).map π :=
    (Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)).symm
  rw [htop, ← Subgroup.map_lowerCentralSeries]
  exact QuotientGroup.map_mk'_self N

/-- A group `G` is residually nilpotent if and only if the intersection of all finite-index-step
terms of its lower central series is trivial:
`⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊥`. -/
theorem isResiduallyNilpotent_iff_iInf_lowerCentralSeries {G : Type*} [Group G] :
    IsResiduallyNilpotent G ↔ (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊥ := by
  constructor
  · intro h
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    by_contra hg1
    obtain ⟨N, _, hN_nilp, hgN⟩ := (isResiduallyNilpotent_iff.mp h) g hg1
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hN_nilp
    have hgn : g ∈ (⊤ : Subgroup G).lowerCentralSeries n := Subgroup.mem_iInf.mp hg n
    let π := QuotientGroup.mk' N
    have hmap : ((⊤ : Subgroup G).lowerCentralSeries n).map π ≤
        (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries n := by
      rw [Subgroup.map_lowerCentralSeries]
      exact Subgroup.lowerCentralSeries_mono n le_top
    have hmem : π g ∈ (⊥ : Subgroup (G ⧸ N)) :=
      hn ▸ hmap (Subgroup.mem_map_of_mem π hgn)
    exact hgN ((QuotientGroup.eq_one_iff g).mp (Subgroup.mem_bot.mp hmem))
  · intro hinf
    rw [isResiduallyNilpotent_iff]
    intro g hg
    have hg_not_inf : g ∉ ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n := by
      rwa [hinf, Subgroup.mem_bot]
    rw [Subgroup.mem_iInf, not_forall] at hg_not_inf
    obtain ⟨n, hgn⟩ := hg_not_inf
    exact ⟨(⊤ : Subgroup G).lowerCentralSeries n, inferInstance,
      isNilpotent_quotient_lowerCentralSeries G n, hgn⟩

/-- A group `G` is residually nilpotent if and only if the `ω₀`-th term of its transfinite lower
central series is trivial: `(⊤ : Subgroup G).transfiniteLowerCentral Ordinal.omega0 = ⊥`. -/
theorem isResiduallyNilpotent_iff_transfiniteLowerCentral_omega0.{u} {G : Type u} [Group G] :
    IsResiduallyNilpotent G ↔
      (⊤ : Subgroup G).transfiniteLowerCentral Ordinal.omega0 = ⊥ := by
  rw [isResiduallyNilpotent_iff_iInf_lowerCentralSeries, Subgroup.transfiniteLowerCentral_omega0]

/-- Every residually nilpotent group is transfinitely nilpotent (of transfinite length at most
`ω₀`). -/
theorem IsResiduallyNilpotent.isTransfinitelyNilpotent.{u} {G : Type u} [Group G]
    [h : IsResiduallyNilpotent G] : IsTransfinitelyNilpotent G :=
  ⟨⟨Ordinal.omega0, isResiduallyNilpotent_iff_transfiniteLowerCentral_omega0.mp h⟩⟩

/-- A nontrivial residually nilpotent group cannot be perfect (`_root_.commutator G ≠ ⊤`). -/
theorem IsResiduallyNilpotent.commutator_ne_top_of_nontrivial {G : Type*} [Group G]
    [h : IsResiduallyNilpotent G] [Nontrivial G] : _root_.commutator G ≠ ⊤ := by
  intro hperf
  have hconst : ∀ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n = ⊤ := fun n ↦ by
    induction n with
    | zero => exact Subgroup.lowerCentralSeries_zero ⊤
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ, ih]
      exact hperf
  have hinf : (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) = ⊤ := by
    simp [hconst]
  rw [isResiduallyNilpotent_iff_iInf_lowerCentralSeries.mp h] at hinf
  exact bot_ne_top hinf

/-- Every nilpotent group is residually nilpotent. -/
instance (priority := 100) IsNilpotent.toIsResiduallyNilpotent {G : Type*} [Group G]
    [IsNilpotent G] : IsResiduallyNilpotent G :=
  isResiduallyNilpotent_iff.mpr fun _ hg ↦
    ⟨⊥, inferInstance, inferInstance, fun h ↦ hg (Subgroup.mem_bot.mp h)⟩

/-- Every residually `p`-finite group (for a prime `p`) is residually nilpotent. -/
theorem IsResiduallyPFinite.isResiduallyNilpotent {G : Type*} [Group G] {p : ℕ}
    [Fact p.Prime] (h : IsResiduallyPFinite G p) : IsResiduallyNilpotent G := by
  rw [isResiduallyNilpotent_iff]
  intro g hg
  obtain ⟨N, _, hN_fi, hN_p, hgN⟩ := (isResiduallyPFinite_iff.mp h) g hg
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  exact ⟨N, inferInstance, hN_p.isNilpotent, hgN⟩

/-- Every finitely generated residually nilpotent group is residually finite. -/
theorem IsResiduallyNilpotent.residuallyFinite {G : Type*} [Group G] [Group.FG G]
    (h : IsResiduallyNilpotent G) : ResiduallyFinite G := by
  rw [residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  obtain ⟨N, _, _, hgN⟩ := (isResiduallyNilpotent_iff.mp h) g hg
  have : Group.FG (G ⧸ N) := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
  have : ResiduallyFinite (G ⧸ N) := residuallyFinite_of_fg_of_isNilpotent
  have hgq : (g : G ⧸ N) ≠ 1 := fun h1 ↦ hgN ((QuotientGroup.eq_one_iff g).mp h1)
  obtain ⟨M, hM⟩ := exists_finiteIndexNormalSubgroup_notMem (g : G ⧸ N) hgq
  exact ⟨M.comap (QuotientGroup.mk' N), hM⟩

section Permanence

/-- Residual nilpotence pulls back along injective group homomorphisms. -/
theorem IsResiduallyNilpotent.of_injective {G H : Type*} [Group G] [Group H]
    [IsResiduallyNilpotent G] {f : H →* G} (hf : Function.Injective f) :
    IsResiduallyNilpotent H := by
  rw [isResiduallyNilpotent_iff]
  intro x hx
  have hfx : f x ≠ 1 := fun h ↦ hx (hf (h.trans (map_one f).symm))
  obtain ⟨N, _, hN_nilp, hfxN⟩ :=
    (isResiduallyNilpotent_iff.mp ‹IsResiduallyNilpotent G›) (f x) hfx
  exact ⟨N.comap f, inferInstance, isNilpotent_quotient_comap f N, hfxN⟩

/-- Every subgroup of a residually nilpotent group is residually nilpotent. -/
instance IsResiduallyNilpotent.instSubgroup {G : Type*} [Group G] [IsResiduallyNilpotent G]
    (H : Subgroup G) : IsResiduallyNilpotent H :=
  IsResiduallyNilpotent.of_injective H.subtype_injective

/-- Residual nilpotence is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.isResiduallyNilpotent_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsResiduallyNilpotent G ↔ IsResiduallyNilpotent H :=
  ⟨fun _ ↦ IsResiduallyNilpotent.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
   fun _ ↦ IsResiduallyNilpotent.of_injective (f := e.toMonoidHom) e.injective⟩

/-- Binary direct products of residually nilpotent groups are residually nilpotent. -/
instance IsResiduallyNilpotent.prod {G H : Type*} [Group G] [Group H]
    [IsResiduallyNilpotent G] [IsResiduallyNilpotent H] : IsResiduallyNilpotent (G × H) := by
  rw [isResiduallyNilpotent_iff]
  rintro ⟨x, y⟩ hxy
  by_cases hx : x = 1
  · have hy : y ≠ 1 := fun h ↦ hxy (Prod.ext hx h)
    obtain ⟨N, _, _, hyN⟩ :=
      (isResiduallyNilpotent_iff.mp ‹IsResiduallyNilpotent H›) y hy
    exact ⟨N.comap (MonoidHom.snd G H), inferInstance,
      isNilpotent_quotient_comap (MonoidHom.snd G H) N, hyN⟩
  · obtain ⟨N, _, _, hxN⟩ :=
      (isResiduallyNilpotent_iff.mp ‹IsResiduallyNilpotent G›) x hx
    exact ⟨N.comap (MonoidHom.fst G H), inferInstance,
      isNilpotent_quotient_comap (MonoidHom.fst G H) N, hxN⟩

/-- Arbitrary indexed direct products of residually nilpotent groups are residually nilpotent. -/
instance IsResiduallyNilpotent.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, IsResiduallyNilpotent (G i)] : IsResiduallyNilpotent (∀ i, G i) := by
  rw [isResiduallyNilpotent_iff]
  intro f hf
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  obtain ⟨N, _, _, hfiN⟩ :=
    (isResiduallyNilpotent_iff.mp (inferInstance : IsResiduallyNilpotent (G i))) (f i) hi
  exact ⟨N.comap (Pi.evalMonoidHom G i), inferInstance,
    isNilpotent_quotient_comap (Pi.evalMonoidHom G i) N, hfiN⟩

end Permanence

end Group

/-- Every free group `FreeGroup X` is residually nilpotent. -/
instance FreeGroup.instIsResiduallyNilpotent (X : Type*) :
    Group.IsResiduallyNilpotent (FreeGroup X) :=
  Group.isResiduallyNilpotent_iff_transfiniteLowerCentral_omega0.mpr
    (FreeGroup.transfiniteLowerCentral_omega0 X)

/-- The infinite cyclic group `Multiplicative ℤ` is residually nilpotent. -/
instance Multiplicative.instIsResiduallyNilpotentInt :
    Group.IsResiduallyNilpotent (Multiplicative ℤ) :=
  Group.IsNilpotent.toIsResiduallyNilpotent

/-! ### 2. Residual Kernels and Mal'cev–Gruenberg Inclusions -/

namespace Group

private lemma quotientGroup_map_id_mk_ne_one {G : Type*} [Group G] {L N : Subgroup G}
    [L.Normal] [N.Normal] (hle : L ≤ N) {g : G} (hgN : g ∉ N) :
    QuotientGroup.map L N (MonoidHom.id G) (by simpa using hle) (g : G ⧸ L) ≠ 1 := by
  intro h1
  rw [QuotientGroup.map_mk, MonoidHom.id_apply, QuotientGroup.eq_one_iff] at h1
  exact hgN h1

/-- The **finite-index residual** `Group.finiteIndexSubgroupInf G` of a group `G`: the
intersection of all finite-index subgroups of `G`. -/
def finiteIndexSubgroupInf (G : Type*) [Group G] : Subgroup G :=
  ⨅ N : {N : Subgroup G // N.FiniteIndex}, N.1

/-- Definitional unfolding of `Group.finiteIndexSubgroupInf`. -/
theorem finiteIndexSubgroupInf_def (G : Type*) [Group G] :
    finiteIndexSubgroupInf G = ⨅ N : {N : Subgroup G // N.FiniteIndex}, N.1 := by rfl

/-- Membership characterization for `Group.finiteIndexSubgroupInf`. -/
@[simp, grind =]
theorem mem_finiteIndexSubgroupInf_iff {G : Type*} [Group G] {g : G} :
    g ∈ finiteIndexSubgroupInf G ↔ ∀ N : Subgroup G, N.FiniteIndex → g ∈ N := by
  rw [finiteIndexSubgroupInf_def, Subgroup.mem_iInf]
  exact ⟨fun h N hN ↦ h ⟨N, hN⟩, fun h ⟨N, hN⟩ ↦ h N hN⟩

/-- `Group.finiteIndexSubgroupInf G` coincides with the intersection of all finite-index normal
subgroups of `G`. -/
theorem finiteIndexSubgroupInf_eq_iInf_normal (G : Type*) [Group G] :
    finiteIndexSubgroupInf G = ⨅ N : FiniteIndexNormalSubgroup G, N.toSubgroup := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun N ↦ ?_
    rw [finiteIndexSubgroupInf_def]
    exact iInf_le (fun H : {H : Subgroup G // H.FiniteIndex} ↦ H.1) ⟨N.toSubgroup, N.isFiniteIndex'⟩
  · rw [finiteIndexSubgroupInf_def]
    refine le_iInf fun ⟨H, hH⟩ ↦ ?_
    have : H.FiniteIndex := hH
    exact le_trans (iInf_le (fun N : FiniteIndexNormalSubgroup G ↦ N.toSubgroup)
      (FiniteIndexNormalSubgroup.ofSubgroup H.normalCore)) H.normalCore_le

/-- The finite-index residual `Group.finiteIndexSubgroupInf G` is normal in `G`. -/
instance instNormalFiniteIndexSubgroupInf (G : Type*) [Group G] :
    (finiteIndexSubgroupInf G).Normal := by
  rw [finiteIndexSubgroupInf_eq_iInf_normal]
  exact Subgroup.normal_iInf_normal fun N ↦ N.isNormal'

/-- A group `G` is residually finite if and only if `Group.finiteIndexSubgroupInf G = ⊥`. -/
theorem residuallyFinite_iff_finiteIndexSubgroupInf_eq_bot (G : Type*) [Group G] :
    ResiduallyFinite G ↔ finiteIndexSubgroupInf G = ⊥ := by
  rw [residuallyFinite_def, finiteIndexSubgroupInf_eq_iInf_normal]

/-- The quotient `G ⧸ Group.finiteIndexSubgroupInf G` of any group by its finite-index residual
is residually finite. -/
instance instResiduallyFiniteQuotientFiniteIndexSubgroupInf (G : Type*) [Group G] :
    ResiduallyFinite (G ⧸ finiteIndexSubgroupInf G) := by
  refine residuallyFinite_of_forall_exists_finite_monoidHom fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g ∉ finiteIndexSubgroupInf G := fun hmem ↦ hx ((QuotientGroup.eq_one_iff g).mpr hmem)
  rw [finiteIndexSubgroupInf_eq_iInf_normal, Subgroup.mem_iInf, not_forall] at hg
  obtain ⟨N, hgN⟩ := hg
  have hle : finiteIndexSubgroupInf G ≤ N.toSubgroup := by
    rw [finiteIndexSubgroupInf_eq_iInf_normal]
    exact iInf_le (fun M : FiniteIndexNormalSubgroup G ↦ M.toSubgroup) N
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  exact ⟨G ⧸ N.toSubgroup, inferInstance, inferInstance,
    QuotientGroup.map (finiteIndexSubgroupInf G) N.toSubgroup (MonoidHom.id G)
      (by simpa using hle),
    quotientGroup_map_id_mk_ne_one hle hgN⟩

/-- The **`p`-finite residual** `Group.pGroupIndexSubgroupInf G p` of a group `G`: the
intersection of all finite-index normal subgroups `N ⊴ G` with `IsPGroup p (G ⧸ N)`. -/
def pGroupIndexSubgroupInf (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  ⨅ N : {N : Subgroup G // ∃ (_ : N.Normal), N.FiniteIndex ∧ IsPGroup p (G ⧸ N)}, N.1

/-- Definitional unfolding of `Group.pGroupIndexSubgroupInf`. -/
theorem pGroupIndexSubgroupInf_def (G : Type*) [Group G] (p : ℕ) :
    pGroupIndexSubgroupInf G p =
      ⨅ N : {N : Subgroup G // ∃ (_ : N.Normal), N.FiniteIndex ∧ IsPGroup p (G ⧸ N)}, N.1 := by
  rfl

/-- Membership characterization for `Group.pGroupIndexSubgroupInf`. -/
@[simp, grind =]
theorem mem_pGroupIndexSubgroupInf_iff {G : Type*} [Group G] {p : ℕ} {g : G} :
    g ∈ pGroupIndexSubgroupInf G p ↔
      ∀ (N : Subgroup G) (_ : N.Normal), N.FiniteIndex → IsPGroup p (G ⧸ N) → g ∈ N := by
  rw [pGroupIndexSubgroupInf_def, Subgroup.mem_iInf]
  exact ⟨fun h N hN hFI hP ↦ h ⟨N, hN, hFI, hP⟩, fun h ⟨N, hN, hFI, hP⟩ ↦ h N hN hFI hP⟩

/-- The `p`-finite residual `Group.pGroupIndexSubgroupInf G p` is normal in `G`. -/
instance instNormalPGroupIndexSubgroupInf (G : Type*) [Group G] (p : ℕ) :
    (pGroupIndexSubgroupInf G p).Normal := by
  rw [pGroupIndexSubgroupInf_def]
  exact Subgroup.normal_iInf_normal fun N ↦ let ⟨hN, _⟩ := N.2; hN

/-- A group `G` is residually `p`-finite if and only if `Group.pGroupIndexSubgroupInf G p = ⊥`. -/
theorem isResiduallyPFinite_iff_pGroupIndexSubgroupInf_eq_bot (G : Type*) [Group G] (p : ℕ) :
    IsResiduallyPFinite G p ↔ pGroupIndexSubgroupInf G p = ⊥ := by
  rw [isResiduallyPFinite_iff, Subgroup.eq_bot_iff_forall]
  constructor
  · intro h g hg
    by_contra hg1
    obtain ⟨N, hN, hFI, hP, hgN⟩ := h g hg1
    exact hgN ((mem_pGroupIndexSubgroupInf_iff.mp hg) N hN hFI hP)
  · intro h g hg
    by_contra! hmem
    exact hg (h g (mem_pGroupIndexSubgroupInf_iff.mpr hmem))

/-- The quotient `G ⧸ Group.pGroupIndexSubgroupInf G p` of any group by its `p`-finite residual
is residually `p`-finite. -/
instance instIsResiduallyPFiniteQuotientPGroupIndexSubgroupInf (G : Type*) [Group G] (p : ℕ) :
    IsResiduallyPFinite (G ⧸ pGroupIndexSubgroupInf G p) p := by
  refine isResiduallyPFinite_of_forall_exists_finite_monoidHom fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hg : g ∉ pGroupIndexSubgroupInf G p :=
    fun hmem ↦ hx ((QuotientGroup.eq_one_iff g).mpr hmem)
  rw [mem_pGroupIndexSubgroupInf_iff] at hg
  push Not at hg
  obtain ⟨N, hN, hFI, hP, hgN⟩ := hg
  have : N.Normal := hN
  have : N.FiniteIndex := hFI
  have hle : pGroupIndexSubgroupInf G p ≤ N := by
    rw [pGroupIndexSubgroupInf_def]
    exact iInf_le
      (fun M : {M : Subgroup G // ∃ (_ : M.Normal), M.FiniteIndex ∧ IsPGroup p (G ⧸ M)} ↦ M.1)
      ⟨N, hN, hFI, hP⟩
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  exact ⟨G ⧸ N, inferInstance, inferInstance, hP,
    QuotientGroup.map (pGroupIndexSubgroupInf G p) N (MonoidHom.id G) (by simpa using hle),
    quotientGroup_map_id_mk_ne_one hle hgN⟩

/-- Scoped normality instance for the intersection of all terms of the lower central series. -/
scoped instance instNormalIInfLowerCentralSeries (G : Type*) [Group G] :
    (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ inferInstance

/-- The quotient `G ⧸ ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n` of any group by its
lower central residual is residually nilpotent. -/
instance instIsResiduallyNilpotentQuotientIInfLowerCentralSeries (G : Type*) [Group G] :
    IsResiduallyNilpotent (G ⧸ ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) := by
  refine isResiduallyNilpotent_of_forall_exists_monoidHom fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let L := ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n
  have hg : g ∉ L := fun hmem ↦ hx ((QuotientGroup.eq_one_iff g).mpr hmem)
  rw [Subgroup.mem_iInf, not_forall] at hg
  obtain ⟨n, hgn⟩ := hg
  have hle : L ≤ (⊤ : Subgroup G).lowerCentralSeries n := iInf_le _ n
  exact ⟨G ⧸ (⊤ : Subgroup G).lowerCentralSeries n, inferInstance,
    isNilpotent_quotient_lowerCentralSeries G n,
    QuotientGroup.map L ((⊤ : Subgroup G).lowerCentralSeries n) (MonoidHom.id G)
      (by simpa using hle),
    quotientGroup_map_id_mk_ne_one hle hgn⟩

/-- The quotient `G ⧸ (⊤ : Subgroup G).transfiniteLowerCentral Ordinal.omega0` of any group by
its `ω₀`-th transfinite lower central term is residually nilpotent. -/
instance instIsResiduallyNilpotentQuotientTransfiniteLowerCentralOmega0.{u} {G : Type u} [Group G] :
    IsResiduallyNilpotent (G ⧸ (⊤ : Subgroup G).transfiniteLowerCentral Ordinal.omega0) :=
  (MulEquiv.isResiduallyNilpotent_iff
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.transfiniteLowerCentral_omega0 ⊤))).mpr
    (instIsResiduallyNilpotentQuotientIInfLowerCentralSeries G)

section ResidualKernelInclusions

/-- **Mal'cev–Hirsch inclusion**: in any finitely generated group `G`, the finite-index residual
is contained in the intersection of the lower central series. -/
theorem finiteIndexSubgroupInf_le_iInf_lowerCentralSeries {G : Type*} [Group G] [Group.FG G] :
    finiteIndexSubgroupInf G ≤ ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n := by
  refine le_iInf fun n ↦ ?_
  intro g hg
  let L := (⊤ : Subgroup G).lowerCentralSeries n
  let π := QuotientGroup.mk' L
  have : Group.FG (G ⧸ L) := Group.fg_of_surjective (QuotientGroup.mk'_surjective L)
  have : IsNilpotent (G ⧸ L) := isNilpotent_quotient_lowerCentralSeries G n
  have : ResiduallyFinite (G ⧸ L) := residuallyFinite_of_fg_of_isNilpotent
  by_contra hgL
  have hgq : π g ≠ 1 := fun h1 ↦ hgL ((QuotientGroup.eq_one_iff g).mp h1)
  obtain ⟨M, hM⟩ := exists_finiteIndexNormalSubgroup_notMem (π g) hgq
  have hfi : (M.toSubgroup.comap π).FiniteIndex := (M.comap π).isFiniteIndex'
  exact hM ((mem_finiteIndexSubgroupInf_iff.mp hg) (M.toSubgroup.comap π) hfi)

/-- For any group `G` and prime `p`, the intersection of the lower central series is contained in
the `p`-finite residual `Group.pGroupIndexSubgroupInf G p`. -/
theorem iInf_lowerCentralSeries_le_pGroupIndexSubgroupInf {G : Type*} [Group G] (p : ℕ)
    [Fact p.Prime] :
    (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) ≤ pGroupIndexSubgroupInf G p := by
  refine le_iInf fun ⟨N, hN, hFI, hP⟩ ↦ ?_
  have : N.Normal := hN
  have : Finite (G ⧸ N) := @Subgroup.finite_quotient_of_finiteIndex G _ N hFI
  have hnilp : IsNilpotent (G ⧸ N) := hP.isNilpotent
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hnilp
  refine iInf_le_of_le n fun g hg ↦ ?_
  let π := QuotientGroup.mk' N
  have hmap : ((⊤ : Subgroup G).lowerCentralSeries n).map π ≤
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries n := by
    rw [Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono n le_top
  have hmem : π g ∈ (⊥ : Subgroup (G ⧸ N)) := hn ▸ hmap (Subgroup.mem_map_of_mem π hg)
  exact (QuotientGroup.eq_one_iff g).mp (Subgroup.mem_bot.mp hmem)

/-- **Gruenberg–Mal'cev inclusion**: in any finitely generated group `G`, the intersection over all
primes `p` of the `p`-finite residuals `Group.pGroupIndexSubgroupInf G p` is contained in the
intersection of the lower central series. -/
theorem iInf_pGroupIndexSubgroupInf_le_iInf_lowerCentralSeries {G : Type*} [Group G]
    [Group.FG G] :
    (⨅ (p : ℕ) (_ : p.Prime), pGroupIndexSubgroupInf G p) ≤
      ⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n := by
  classical
  refine le_iInf fun n ↦ ?_
  intro g hg
  let L := (⊤ : Subgroup G).lowerCentralSeries n
  let πL := QuotientGroup.mk' L
  have : Group.FG (G ⧸ L) := Group.fg_of_surjective (QuotientGroup.mk'_surjective L)
  have : IsNilpotent (G ⧸ L) := isNilpotent_quotient_lowerCentralSeries G n
  have : ResiduallyFinite (G ⧸ L) := residuallyFinite_of_fg_of_isNilpotent
  by_contra hgL
  have hgL_ne : πL g ≠ 1 := fun h1 ↦ hgL ((QuotientGroup.eq_one_iff g).mp h1)
  obtain ⟨M, hM⟩ := exists_finiteIndexNormalSubgroup_notMem (πL g) hgL_ne
  let Q := (G ⧸ L) ⧸ M.toSubgroup
  let πM := QuotientGroup.mk' M.toSubgroup
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  have : IsNilpotent Q := inferInstance
  let q : Q := πM (πL g)
  have hq1 : q ≠ 1 := fun h1 ↦
    hM (FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp ((QuotientGroup.eq_one_iff _).mp h1))
  let e := Sylow.directProductOfNormal (G := Q) (fun {r _ R} ↦ inferInstance)
  have heq : e.symm q ≠ 1 := fun h1 ↦ hq1 (e.symm.injective (h1.trans (map_one e.symm).symm))
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp heq
  obtain ⟨P, hP_ne⟩ := Function.ne_iff.mp hp₀
  have hp_prime : p₀.1.Prime := Nat.prime_of_mem_primeFactors p₀.2
  let ψ : Q →* P :=
    (Pi.evalMonoidHom _ P).comp ((Pi.evalMonoidHom _ p₀).comp e.symm.toMonoidHom)
  let φ : G →* P := ψ.comp (πM.comp πL)
  have hφg : φ g ≠ 1 := hP_ne
  have hker_fi : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  have hker_p : IsPGroup p₀.1 (G ⧸ φ.ker) :=
    P.isPGroup.of_injective _ (QuotientGroup.kerLift_injective φ)
  have hmem_p : g ∈ pGroupIndexSubgroupInf G p₀.1 :=
    Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg p₀.1) hp_prime
  have hmem_ker : g ∈ φ.ker :=
    (mem_pGroupIndexSubgroupInf_iff.mp hmem_p) φ.ker inferInstance hker_fi hker_p
  exact hφg (MonoidHom.mem_ker.mp hmem_ker)

/-- In any finitely generated group `G`, the intersection of the lower central series coincides
with the intersection over all primes `p` of the `p`-finite residuals
`Group.pGroupIndexSubgroupInf G p`. -/
theorem iInf_lowerCentralSeries_eq_iInf_pGroupIndexSubgroupInf {G : Type*} [Group G]
    [Group.FG G] :
    (⨅ n : ℕ, (⊤ : Subgroup G).lowerCentralSeries n) =
      ⨅ (p : ℕ) (_ : p.Prime), pGroupIndexSubgroupInf G p :=
  le_antisymm
    (le_iInf fun p ↦ le_iInf fun hp ↦
      have : Fact p.Prime := ⟨hp⟩
      iInf_lowerCentralSeries_le_pGroupIndexSubgroupInf p)
    iInf_pGroupIndexSubgroupInf_le_iInf_lowerCentralSeries

end ResidualKernelInclusions

end Group

/-! ### 3. Free Products and Gruenberg's Theorem -/

section FreeProducts

namespace Group

/-- Upward finite-index `p`-extension permanence of residual `p`-finiteness: if `K ⊴ G` is a
finite-index normal subgroup such that `G ⧸ K` is a `p`-group and `K` is residually `p`-finite,
then `G` is residually `p`-finite. -/
theorem IsResiduallyPFinite.of_normal_isPGroup_finiteIndex {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] [K.FiniteIndex] {p : ℕ}
    (hQ : IsPGroup p (G ⧸ K)) (hK : IsResiduallyPFinite K p) :
    IsResiduallyPFinite G p := by
  rw [isResiduallyPFinite_iff]
  intro g hg
  by_cases hgK : g ∈ K
  · -- Step 1: separate `g ∈ K` by `M ⊴ K` (`p`-quotient) and take `N = Core_G(M)`.
    have hgK_ne : (⟨g, hgK⟩ : K) ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
    obtain ⟨M, hM, hM_fi, hM_p, hgM⟩ := (isResiduallyPFinite_iff.mp hK) ⟨g, hgK⟩ hgK_ne
    have : M.Normal := hM
    let M' : Subgroup G := M.map K.subtype
    let N : Subgroup G := M'.normalCore
    have hM'_le : M' ≤ K := Subgroup.map_subtype_le M
    have hNK : N ≤ K := M'.normalCore_le.trans hM'_le
    have hK_fi : K.FiniteIndex := inferInstance
    have : M'.FiniteIndex := by
      refine ⟨?_⟩
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hM_fi.index_ne_zero hK_fi.index_ne_zero
    have hN_fi : N.FiniteIndex := Subgroup.finiteIndex_normalCore M'
    have hgN : g ∉ N := fun hg_mem ↦ by
      obtain ⟨m, hmM, hmg⟩ := M'.normalCore_le hg_mem
      exact hgM ((Subtype.ext hmg : m = ⟨g, hgK⟩) ▸ hmM)
    -- Step 2: rewrite `Core_G(M)` as a finite intersection over coset representatives `G ⧸ K`.
    have hconj_M' : ∀ (k : G), k ∈ K → ∀ y : G, k * y * k⁻¹ ∈ M' ↔ y ∈ M' := fun k hk y ↦ by
      constructor
      · rintro ⟨m, hmM, hmy⟩
        refine ⟨(⟨k, hk⟩ : K)⁻¹ * m * (⟨k, hk⟩ : K), ?_, ?_⟩
        · have hmem : (⟨k, hk⟩ : K)⁻¹ * m * ((⟨k, hk⟩ : K)⁻¹)⁻¹ ∈ M :=
            hM.conj_mem m hmM (⟨k, hk⟩ : K)⁻¹
          rwa [inv_inv] at hmem
        · have hmy' : y = k⁻¹ * m.1 * k := by
            calc y = k⁻¹ * (k * y * k⁻¹) * k := by group
              _ = k⁻¹ * m.1 * k := by rw [← hmy]; rfl
          simp [hmy']
      · rintro ⟨m, hmM, rfl⟩
        exact ⟨⟨k, hk⟩ * m * (⟨k, hk⟩ : K)⁻¹, hM.conj_mem m hmM ⟨k, hk⟩, by simp⟩
    let s : G ⧸ K → G := Quotient.out
    have hN_eq : N = ⨅ q : G ⧸ K, M'.comap (MulAut.conj (s q)).toMonoidHom := by
      rw [show N = M'.normalCore from rfl, Subgroup.normalCore_eq_iInf_comap_conj]
      refine le_antisymm (le_iInf fun q ↦ iInf_le _ (s q)) (le_iInf fun a ↦ ?_)
      let q : G ⧸ K := (a : G ⧸ K)
      have haK : a * (s q)⁻¹ ∈ K := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          show (s q : G ⧸ K) = q from Quotient.out_eq' q, mul_inv_cancel]
      refine iInf_le_of_le q fun y hy ↦ ?_
      change s q * y * (s q)⁻¹ ∈ M' at hy
      change a * y * a⁻¹ ∈ M'
      have heq : a * y * a⁻¹ = (a * (s q)⁻¹) * (s q * y * (s q)⁻¹) * (a * (s q)⁻¹)⁻¹ := by group
      rw [heq, hconj_M' _ haK]
      exact hy
    -- Step 3: embed `K ⧸ (N ∩ K)` into a finite product of `p`-groups `∏ q, K ⧸ Mfam q`.
    let Mfam : (G ⧸ K) → Subgroup K := fun q ↦ M.comap (MulAut.conjNormal (s q)).toMonoidHom
    have hMfam_norm : ∀ q : G ⧸ K, (Mfam q).Normal := fun _ ↦ inferInstance
    have hsub_eq : N.subgroupOf K = ⨅ q : G ⧸ K, Mfam q := by
      ext ⟨k, hk⟩
      rw [Subgroup.mem_subgroupOf, hN_eq, Subgroup.mem_iInf, Subgroup.mem_iInf]
      refine forall_congr' fun q ↦ ?_
      simp only [Subgroup.mem_comap, MulAut.conj_apply, MulEquiv.coe_toMonoidHom, Mfam]
      constructor
      · rintro ⟨m, hmM, hmeq⟩
        exact (Subtype.ext hmeq : m = MulAut.conjNormal (s q) ⟨k, hk⟩) ▸ hmM
      · intro hm
        exact ⟨MulAut.conjNormal (s q) ⟨k, hk⟩, hm, rfl⟩
    let Φ : K →* ∀ q : G ⧸ K, K ⧸ Mfam q :=
      MonoidHom.pi fun q ↦ QuotientGroup.mk' (Mfam q)
    have hker_Φ : Φ.ker = N.subgroupOf K := by
      ext k
      rw [MonoidHom.mem_ker, hsub_eq, Subgroup.mem_iInf, funext_iff]
      exact forall_congr' fun q ↦ QuotientGroup.eq_one_iff k
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    have hPi_p : IsPGroup p (∀ q : G ⧸ K, K ⧸ Mfam q) :=
      IsPGroup.pi fun q ↦ hM_p.quotient_comap (MulAut.conjNormal (s q)).toMonoidHom
    have hKsub_p : IsPGroup p (K ⧸ N.subgroupOf K) :=
      hPi_p.of_injective
        ((QuotientGroup.kerLift Φ).comp
          (QuotientGroup.quotientMulEquivOfEq hker_Φ.symm).toMonoidHom)
        ((QuotientGroup.kerLift_injective Φ).comp
          (QuotientGroup.quotientMulEquivOfEq hker_Φ.symm).injective)
    -- Step 4: extend `IsPGroup p` across the exact sequence `1 → Kbar → G ⧸ N → G ⧸ K → 1`.
    let πN : G →* G ⧸ N := QuotientGroup.mk' N
    let Kbar : Subgroup (G ⧸ N) := K.map πN
    have : Kbar.Normal := QuotientGroup.map_normal N K
    let ψ : K →* Kbar := (πN.comp K.subtype).codRestrict Kbar fun k ↦ ⟨k.1, k.2, rfl⟩
    have hψ_surj : Function.Surjective ψ := fun ⟨_, ⟨k, hk, rfl⟩⟩ ↦ ⟨⟨k, hk⟩, rfl⟩
    have hψ_ker : ψ.ker = N.subgroupOf K := by
      ext k
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff k.1
    have hKbar_p : IsPGroup p Kbar :=
      hKsub_p.of_equiv
        ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj))
    have hQuot_p : IsPGroup p ((G ⧸ N) ⧸ Kbar) :=
      hQ.of_equiv (QuotientGroup.quotientQuotientEquivQuotient N K hNK).symm
    exact ⟨N, inferInstance, hN_fi, IsPGroup.of_subgroup_of_quotient hKbar_p hQuot_p, hgN⟩
  · exact ⟨K, inferInstance, inferInstance, hQ, hgK⟩

end Group

namespace Monoid.Coprod

/-- **Free-kernel theorem for binary free products**: for any groups `A` and `B`, the kernel of
the canonical homomorphism `Monoid.Coprod.toProd : A ∗ B →* A × B` is a free group. -/
theorem isFreeGroup_ker_toProd (A B : Type*) [Group A] [Group B] :
    IsFreeGroup (toProd (M := A) (N := B)).ker := by
  -- Step 1: realize `A ∗ B` as the fundamental group of the bipartite star graph of groups.
  let fam := boolFamily A B
  let T₀ : (CoprodI.starSerreGraph Bool).SpanningTree :=
    TauCeti.SerreGraph.spanningTreeOfIsTree (CoprodI.starSerreGraph_isTree Bool)
  let e : TauCeti.GraphOfGroups.π₁Tree (CoprodI.starGraphOfGroups fam) T₀.darts ≃* A ∗ B :=
    (CoprodI.starπ₁TreeEquivCoprodI fam).trans (mulEquivCoprodIBool A B).symm
  let φ : TauCeti.GraphOfGroups.π₁Tree (CoprodI.starGraphOfGroups fam) T₀.darts →* A × B :=
    (toProd (M := A) (N := B)).comp e.toMonoidHom
  -- Step 2: check that `φ` restricts injectively on each vertex group of the star graph.
  have hinj : ∀ v : (CoprodI.starSerreGraph Bool).V,
      Function.Injective (φ.comp (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v)) := by
    intro v
    cases v with
    | none =>
      have : Subsingleton ((CoprodI.starGraphOfGroups fam).vertexGroup none) :=
        inferInstanceAs (Subsingleton PUnit)
      exact Function.injective_of_subsingleton _
    | some b =>
      cases b with
      | false =>
        intro x y hxy
        let v₀ : (CoprodI.starSerreGraph Bool).V := some false
        have heval (z : fam false) :
            φ (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v₀ z) = (1, ULift.down z) := by
          change toProd ((mulEquivCoprodIBool A B).symm (CoprodI.starπ₁TreeEquivCoprodI fam
            (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := CoprodI.starGraphOfGroups fam) Set.univ
              v₀ z))) = (1, ULift.down z)
          rw [CoprodI.starπ₁TreeEquivCoprodI_of_some fam false z,
            mulEquivCoprodIBool_symm_apply_of_false, toProd_apply_inr]
        have hxy' : φ (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v₀ x) =
            φ (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v₀ y) := hxy
        rw [heval x, heval y, Prod.ext_iff] at hxy'
        exact ULift.down_injective hxy'.2
      | true =>
        intro x y hxy
        let v₁ : (CoprodI.starSerreGraph Bool).V := some true
        have heval (z : fam true) :
            φ (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v₁ z) = (ULift.down z, 1) := by
          change toProd ((mulEquivCoprodIBool A B).symm (CoprodI.starπ₁TreeEquivCoprodI fam
            (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := CoprodI.starGraphOfGroups fam) Set.univ
              v₁ z))) = (ULift.down z, 1)
          rw [CoprodI.starπ₁TreeEquivCoprodI_of_some fam true z,
            mulEquivCoprodIBool_symm_apply_of_true, toProd_apply_inl]
        have hxy' : φ (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v₁ x) =
            φ (TauCeti.GraphOfGroups.π₁Tree.of T₀.darts v₁ y) := hxy
        rw [heval x, heval y, Prod.ext_iff] at hxy'
        exact ULift.down_injective hxy'.1
  -- Step 3: apply Bass–Serre freeness and transport along the kernel isomorphism `φ.ker ≃* ker`.
  have hFree : IsFreeGroup φ.ker :=
    TauCeti.GraphOfGroups.π₁Tree.isFreeGroup_ker_of_injective_of T₀
      (CoprodI.starGraphOfGroups fam) φ hinj
  let eKer : φ.ker ≃* (toProd (M := A) (N := B)).ker :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        change toProd (e (e.symm y.1)) = 1
        rw [e.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
  have : IsFreeGroup φ.ker := hFree
  exact IsFreeGroup.ofMulEquiv eKer

/-- The free product `A ∗ B` of any two finite groups is residually finite. -/
theorem residuallyFinite_of_finite {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Group.ResiduallyFinite (A ∗ B) := by
  let K := (toProd (M := A) (N := B)).ker
  have : K.FiniteIndex := Subgroup.finiteIndex_ker (toProd (M := A) (N := B))
  have : IsFreeGroup K := isFreeGroup_ker_toProd A B
  have : Group.ResiduallyFinite K := IsFreeGroup.residuallyFinite K
  exact Group.residuallyFinite_of_finiteIndex (P := K)

/-- The free product `A ∗ B` of two finite `p`-groups is residually `p`-finite. -/
theorem isResiduallyPFinite_of_finite {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (p : ℕ) [Fact p.Prime] (hA : IsPGroup p A) (hB : IsPGroup p B) :
    Group.IsResiduallyPFinite (A ∗ B) p := by
  let f : A ∗ B →* A × B := toProd (M := A) (N := B)
  let K : Subgroup (A ∗ B) := f.ker
  have : K.FiniteIndex := Subgroup.finiteIndex_ker f
  have hQ_p : IsPGroup p ((A ∗ B) ⧸ K) :=
    (hA.prod hB).of_equiv
      (QuotientGroup.quotientKerEquivOfSurjective f (toProd_surjective (M := A) (N := B))).symm
  have : IsFreeGroup K := isFreeGroup_ker_toProd A B
  have hK_res : Group.IsResiduallyPFinite K p :=
    (MulEquiv.isResiduallyPFinite_iff (IsFreeGroup.toFreeGroup K)).mpr
      (FreeGroup.isResiduallyPFinite p)
  exact Group.IsResiduallyPFinite.of_normal_isPGroup_finiteIndex K hQ_p hK_res

/-- The free product `A ∗ B` of two finite `p`-groups is residually nilpotent. -/
theorem isResiduallyNilpotent_of_finite {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    {p : ℕ} [Fact p.Prime] (hA : IsPGroup p A) (hB : IsPGroup p B) :
    Group.IsResiduallyNilpotent (A ∗ B) :=
  (isResiduallyPFinite_of_finite p hA hB).isResiduallyNilpotent

private lemma exists_nat_bound_map_zmod_ne_one {F : Type*} [Group F]
    {g : Multiplicative ℤ ∗ F} (hg : g ≠ 1) :
    ∃ B : ℕ, ∀ M : ℕ, B < M →
      map (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M))) (.id F) g ≠ 1 := by
  classical
  -- Step 1: decompose `g` as a nonempty reduced word in `CoprodI (boolFamily (Multiplicative ℤ) F)`
  -- and bound all integer-letter magnitudes by `B`.
  let e := mulEquivCoprodIBool (Multiplicative ℤ) F
  let w : CoprodI (boolFamily (Multiplicative ℤ) F) := e g
  have hw : w ≠ 1 := fun h1 ↦ hg (e.injective (h1.trans (map_one e).symm))
  let wd := CoprodI.toWord w
  have hne : wd.toList ≠ [] := fun hnil ↦ hw <| by
    have heq : wd = CoprodI.Word.empty := CoprodI.Word.ext hnil
    rw [← CoprodI.prod_toWord w, show CoprodI.toWord w = wd from rfl, heq, CoprodI.Word.prod_empty]
  let letterAbs : (Σ b : Bool, boolFamily (Multiplicative ℤ) F b) → ℕ
    | ⟨true, x⟩ => (Multiplicative.toAdd (ULift.down x)).natAbs
    | ⟨false, _⟩ => 0
  let B : ℕ := wd.toList.foldr (fun l m ↦ max (letterAbs l) m) 0
  have hB_aux : ∀ (L : List (Σ b : Bool, boolFamily (Multiplicative ℤ) F b))
      (l : Σ b : Bool, boolFamily (Multiplicative ℤ) F b),
      l ∈ L → letterAbs l ≤ L.foldr (fun l m ↦ max (letterAbs l) m) 0 := by
    intro L l hl
    induction L with
    | nil => cases hl
    | cons a t ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | hlt
      · exact le_max_left _ _
      · exact (ih hlt).trans (le_max_right _ _)
  have hB : ∀ l ∈ wd.toList, letterAbs l ≤ B := hB_aux wd.toList
  refine ⟨B, fun M hBM ↦ ?_⟩
  -- Step 2: for `M > B`, reduce modulo `M` so the image word `wd'` remains reduced and nonempty.
  have : NeZero M := ⟨by omega⟩
  let π : Multiplicative ℤ →* Multiplicative (ZMod M) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M))
  let Φ : Multiplicative ℤ ∗ F →* Multiplicative (ZMod M) ∗ F := map π (.id F)
  let e' := mulEquivCoprodIBool (Multiplicative (ZMod M)) F
  let famMap : ∀ b : Bool,
      boolFamily (Multiplicative ℤ) F b →* boolFamily (Multiplicative (ZMod M)) F b := fun
    | true => MulEquiv.ulift.symm.toMonoidHom.comp (π.comp MulEquiv.ulift.toMonoidHom)
    | false => MulEquiv.ulift.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom
  have hcomp : e'.toMonoidHom.comp Φ = (CoprodI.map famMap).comp e.toMonoidHom := by
    refine hom_ext ?_ ?_
    · refine MonoidHom.ext fun x ↦ ?_
      change e' (Φ (inl x)) = CoprodI.map famMap (e (inl x))
      rw [map_apply_inl, mulEquivCoprodIBool_apply_inl, mulEquivCoprodIBool_apply_inl]
      exact (CoprodI.map_of famMap (i := true)
        (ULift.up x : boolFamily (Multiplicative ℤ) F true)).symm
    · refine MonoidHom.ext fun y ↦ ?_
      change e' (Φ (inr y)) = CoprodI.map famMap (e (inr y))
      rw [map_apply_inr, mulEquivCoprodIBool_apply_inr, mulEquivCoprodIBool_apply_inr]
      exact (CoprodI.map_of famMap (i := false)
        (ULift.up y : boolFamily (Multiplicative ℤ) F false)).symm
  let wd' : CoprodI.Word (boolFamily (Multiplicative (ZMod M)) F) :=
    { toList := wd.toList.map fun l ↦ ⟨l.1, famMap l.1 l.2⟩
      ne_one := fun l' hl' ↦ by
        obtain ⟨⟨b, x⟩, hl, rfl⟩ := List.mem_map.mp hl'
        have hx1 : x ≠ 1 := wd.ne_one ⟨b, x⟩ hl
        cases b with
        | false =>
          intro h1
          exact hx1 (ULift.down_injective (congrArg ULift.down h1))
        | true =>
          intro h1
          have hcast : ((Multiplicative.toAdd (ULift.down x) : ℤ) : ZMod M) = 0 :=
            Multiplicative.ofAdd.injective (congrArg ULift.down h1)
          have hdvd : M ∣ (Multiplicative.toAdd (ULift.down x)).natAbs :=
            Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hcast)
          have hpos : 0 < (Multiplicative.toAdd (ULift.down x)).natAbs :=
            Int.natAbs_pos.mpr fun h0 ↦
              hx1 (ULift.down_injective (Multiplicative.toAdd.injective h0))
          have hleM : M ≤ (Multiplicative.toAdd (ULift.down x)).natAbs := Nat.le_of_dvd hpos hdvd
          have hleB : (Multiplicative.toAdd (ULift.down x)).natAbs ≤ B := hB ⟨true, x⟩ hl
          omega
      chain_ne := List.isChain_map_of_isChain
        (fun l : Σ b : Bool, boolFamily (Multiplicative ℤ) F b ↦
          (⟨l.1, famMap l.1 l.2⟩ : Σ b : Bool, boolFamily (Multiplicative (ZMod M)) F b))
        (fun _ _ h ↦ h) wd.chain_ne }
  -- Step 3: conclude `Φ g ≠ 1` because `wd'` uniquely represents `e' (Φ g)` and is nonempty.
  have hprod : e' (Φ g) = wd'.prod := by
    have h1 := DFunLike.congr_fun hcomp g
    change e' (Φ g) = CoprodI.map famMap w at h1
    rw [h1, ← CoprodI.prod_toWord w]
    change CoprodI.map famMap wd.prod = wd'.prod
    simp only [CoprodI.Word.prod, wd', map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ ↦ CoprodI.map_of famMap l.2
  intro hΦ1
  have hwd'1 : wd'.prod = 1 := by
    rw [← hprod, hΦ1, map_one]
  have hwd'_empty : wd' = CoprodI.Word.empty := by
    rw [← CoprodI.toWord_prod wd', hwd'1, CoprodI.toWord_one]
  have hlist_nil : wd'.toList = [] := congrArg CoprodI.Word.toList hwd'_empty
  have hwd_nil : wd.toList = [] := List.map_eq_nil_iff.mp hlist_nil
  exact hne hwd_nil

/-- The free product `Multiplicative ℤ ∗ F` of the infinite cyclic group with any finite group `F`
is residually finite. -/
theorem residuallyFinite_multiplicative_int_left {F : Type*} [Group F] [Finite F] :
    Group.ResiduallyFinite (Multiplicative ℤ ∗ F) := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun g hg ↦ ?_
  obtain ⟨B, hB⟩ := exists_nat_bound_map_zmod_ne_one hg
  let M : ℕ := B + 1
  have : NeZero M := ⟨Nat.succ_ne_zero B⟩
  let Φ : Multiplicative ℤ ∗ F →* Multiplicative (ZMod M) ∗ F :=
    map (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M))) (.id F)
  have hΦg : Φ g ≠ 1 := hB M (Nat.lt_succ_self B)
  have : Group.ResiduallyFinite (Multiplicative (ZMod M) ∗ F) := residuallyFinite_of_finite
  obtain ⟨Q, _, _, ψ, hψ⟩ :=
    (Group.residuallyFinite_iff_forall_exists_fintype_monoidHom
      (Multiplicative (ZMod M) ∗ F)).mp inferInstance (Φ g) hΦg
  exact ⟨Q, inferInstance, inferInstance, ψ.comp Φ, hψ⟩

/-- The free product `F ∗ Multiplicative ℤ` of any finite group `F` with the infinite cyclic group
is residually finite. -/
theorem residuallyFinite_multiplicative_int_right {F : Type*} [Group F] [Finite F] :
    Group.ResiduallyFinite (F ∗ Multiplicative ℤ) :=
  (MulEquiv.residuallyFinite_iff (MulEquiv.coprodComm F (Multiplicative ℤ))).mpr
    residuallyFinite_multiplicative_int_left

/-- **Gruenberg's theorem for free products with `ℤ` (left)**: for any prime `p` and finite
`p`-group `P`, the free product `Multiplicative ℤ ∗ P` is residually `p`-finite. -/
theorem isResiduallyPFinite_multiplicative_int_left {P : Type*} [Group P] [Finite P]
    (p : ℕ) [hp : Fact p.Prime] (hP : IsPGroup p P) :
    Group.IsResiduallyPFinite (Multiplicative ℤ ∗ P) p := by
  rw [Group.isResiduallyPFinite_iff]
  intro g hg
  obtain ⟨B, hB⟩ := exists_nat_bound_map_zmod_ne_one hg
  let k : ℕ := B + 1
  let M : ℕ := p ^ k
  have hBM : B < M := lt_of_lt_of_le (Nat.lt_succ_self B) (Nat.lt_pow_self hp.out.one_lt).le
  have : NeZero M := ⟨by omega⟩
  let Φ : Multiplicative ℤ ∗ P →* Multiplicative (ZMod M) ∗ P :=
    map (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M))) (.id P)
  have hΦg : Φ g ≠ 1 := hB M hBM
  have hMp : IsPGroup p (Multiplicative (ZMod M)) :=
    IsPGroup.of_card (n := k) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
      exact ZMod.card M)
  have hRes : Group.IsResiduallyPFinite (Multiplicative (ZMod M) ∗ P) p :=
    isResiduallyPFinite_of_finite p hMp hP
  obtain ⟨N, hN, hFI, hNp, hΦgN⟩ := (Group.isResiduallyPFinite_iff.mp hRes) (Φ g) hΦg
  have : N.Normal := hN
  have : N.FiniteIndex := hFI
  let ψ : Multiplicative ℤ ∗ P →* (Multiplicative (ZMod M) ∗ P) ⧸ N :=
    (QuotientGroup.mk' N).comp Φ
  have hker : N.comap Φ = ψ.ker := by
    ext x; simp [ψ, QuotientGroup.eq_one_iff]
  refine ⟨N.comap Φ, inferInstance, hker ▸ Subgroup.finiteIndex_ker ψ,
    hNp.quotient_comap Φ, hΦgN⟩

/-- **Gruenberg's theorem for free products with `ℤ` (right)**: for any prime `p` and finite
`p`-group `P`, the free product `P ∗ Multiplicative ℤ` is residually `p`-finite. -/
theorem isResiduallyPFinite_multiplicative_int_right {P : Type*} [Group P] [Finite P]
    (p : ℕ) [Fact p.Prime] (hP : IsPGroup p P) :
    Group.IsResiduallyPFinite (P ∗ Multiplicative ℤ) p :=
  (MulEquiv.isResiduallyPFinite_iff (MulEquiv.coprodComm P (Multiplicative ℤ))).mpr
    (isResiduallyPFinite_multiplicative_int_left p hP)

/-- For any prime `p` and finite `p`-group `P`, the free product `Multiplicative ℤ ∗ P` is
residually nilpotent. -/
theorem isResiduallyNilpotent_multiplicative_int_left {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) :
    Group.IsResiduallyNilpotent (Multiplicative ℤ ∗ P) :=
  (isResiduallyPFinite_multiplicative_int_left p hP).isResiduallyNilpotent

/-- For any prime `p` and finite `p`-group `P`, the free product `P ∗ Multiplicative ℤ` is
residually nilpotent. -/
theorem isResiduallyNilpotent_multiplicative_int_right {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) :
    Group.IsResiduallyNilpotent (P ∗ Multiplicative ℤ) :=
  (isResiduallyPFinite_multiplicative_int_right p hP).isResiduallyNilpotent

end Monoid.Coprod

end FreeProducts

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open scoped Monoid.Coprod commutatorElement

/-- Positive `[Nontrivial]` witness: `FreeGroup (Fin 2)` is residually nilpotent yet not
nilpotent. -/
theorem FreeGroup.isResiduallyNilpotent_finTwo_and_not_isNilpotent :
    Group.IsResiduallyNilpotent (FreeGroup (Fin 2)) ∧ ¬ Group.IsNilpotent (FreeGroup (Fin 2)) :=
  ⟨inferInstance, FreeGroup.isTransfinitelyNilpotent_finTwo_and_not_isNilpotent.2⟩

/-- Gruenberg free-product witness: `Multiplicative ℤ ∗ Multiplicative (ZMod 2)` is nontrivial,
not nilpotent, residually `2`-finite, and residually nilpotent, yet fails to be residually
`3`-finite. -/
theorem Multiplicative.isResiduallyPFinite_coprod_int_zmod_witness :
    Nontrivial (Multiplicative ℤ ∗ Multiplicative (ZMod 2)) ∧
      ¬ Group.IsNilpotent (Multiplicative ℤ ∗ Multiplicative (ZMod 2)) ∧
      Group.IsResiduallyPFinite (Multiplicative ℤ ∗ Multiplicative (ZMod 2)) 2 ∧
      Group.IsResiduallyNilpotent (Multiplicative ℤ ∗ Multiplicative (ZMod 2)) ∧
      ¬ Group.IsResiduallyPFinite (Multiplicative ℤ ∗ Multiplicative (ZMod 2)) 3 := by
  let G := Multiplicative ℤ ∗ Multiplicative (ZMod 2)
  -- Step 1: nontriviality via the left inclusion of `1 : ℤ`.
  have hnt : Nontrivial G := by
    refine ⟨⟨Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ)), 1, fun h ↦ ?_⟩⟩
    have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 :=
      Monoid.Coprod.inl_injective (h.trans (map_one _).symm)
    exact one_ne_zero (Multiplicative.ofAdd.injective h1)
  -- Step 2: rule out nilpotence via a surjective homomorphism onto `DihedralGroup 0`.
  have hnot_nilp : ¬ Group.IsNilpotent G := by
    intro hnilp
    let f₁ : Multiplicative ℤ →* DihedralGroup 0 :=
      { toFun := fun x ↦ DihedralGroup.r (Multiplicative.toAdd x)
        map_one' := rfl
        map_mul' := fun x y ↦ (DihedralGroup.r_mul_r _ _).symm }
    let f₂ : Multiplicative (ZMod 2) →* DihedralGroup 0 :=
      { toFun := fun c ↦ if Multiplicative.toAdd c = 0 then 1 else DihedralGroup.sr 0
        map_one' := rfl
        map_mul' := fun c₁ c₂ ↦ by
          change (if Multiplicative.toAdd c₁ + Multiplicative.toAdd c₂ = 0 then
              (1 : DihedralGroup 0) else DihedralGroup.sr 0) =
            (if Multiplicative.toAdd c₁ = 0 then (1 : DihedralGroup 0) else DihedralGroup.sr 0) *
              (if Multiplicative.toAdd c₂ = 0 then (1 : DihedralGroup 0) else DihedralGroup.sr 0)
          have h₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          rcases h₂ (Multiplicative.toAdd c₁) with h₁ | h₁ <;>
            rcases h₂ (Multiplicative.toAdd c₂) with h₂' | h₂' <;>
            simp [h₁, h₂', h11, h10] }
    let φ : G →* DihedralGroup 0 := Monoid.Coprod.lift f₁ f₂
    have hsurj : Function.Surjective φ := fun d ↦ by
      cases d with
      | r i =>
        let j : ℤ := i
        refine ⟨Monoid.Coprod.inl (Multiplicative.ofAdd j), ?_⟩
        change Monoid.Coprod.lift f₁ f₂ (Monoid.Coprod.inl (Multiplicative.ofAdd j)) = _
        rw [Monoid.Coprod.lift_apply_inl]
        rfl
      | sr i =>
        let j : ℤ := i
        refine ⟨Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2)) *
          Monoid.Coprod.inl (Multiplicative.ofAdd j), ?_⟩
        change Monoid.Coprod.lift f₁ f₂
          (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 2)) *
            Monoid.Coprod.inl (Multiplicative.ofAdd j)) = _
        rw [map_mul, Monoid.Coprod.lift_apply_inr, Monoid.Coprod.lift_apply_inl]
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        change (if (1 : ZMod 2) = 0 then (1 : DihedralGroup 0) else DihedralGroup.sr 0) *
          DihedralGroup.r (j : ZMod 0) = DihedralGroup.sr i
        simp [h10, DihedralGroup.sr_mul_r]
        rfl
    have hdih_nilp : Group.IsNilpotent (DihedralGroup 0) := Group.nilpotent_of_surjective φ hsurj
    obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hdih_nilp
    have hmem : ∀ m : ℕ, DihedralGroup.r (2 ^ m : ZMod 0) ∈
        (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries m := fun m ↦ by
      induction m with
      | zero => exact Subgroup.mem_top _
      | succ m ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        have hcomm : ⁅DihedralGroup.r (2 ^ m : ZMod 0), DihedralGroup.sr (0 : ZMod 0)⁆ =
            DihedralGroup.r (2 ^ (m + 1) : ZMod 0) := by
          rw [commutatorElement_def, DihedralGroup.inv_r, DihedralGroup.inv_sr,
            DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
          congr 1
          ring
        rw [← hcomm]
        exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top _)
    have h1 := hmem n
    rw [hn, Subgroup.mem_bot, DihedralGroup.one_def, DihedralGroup.r.injEq] at h1
    exact pow_ne_zero n (two_ne_zero (α := ℤ)) h1
  -- Step 3: deduce residual `2`-finiteness and residual nilpotence, and rule out `3`-finiteness.
  have hP2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
      exact ZMod.card 2)
  have hres2 : Group.IsResiduallyPFinite G 2 :=
    Monoid.Coprod.isResiduallyPFinite_multiplicative_int_left 2 hP2
  have hresNilp : Group.IsResiduallyNilpotent G := hres2.isResiduallyNilpotent
  have hnot_res3 : ¬ Group.IsResiduallyPFinite G 3 := fun h3 ↦ by
    have : Group.IsResiduallyPFinite G 3 := h3
    exact Multiplicative.not_isResiduallyPFinite_zmod_two_three
      (Group.IsResiduallyPFinite.of_injective
        (G := G) (H := Multiplicative (ZMod 2)) Monoid.Coprod.inr_injective)
  exact ⟨hnt, hnot_nilp, hres2, hresNilp, hnot_res3⟩

/-- Negative `[Nontrivial]` witness: the simple alternating group `alternatingGroup (Fin 5)` is
not residually nilpotent. -/
theorem AlternatingGroup.not_isResiduallyNilpotent_finFive :
    ¬ Group.IsResiduallyNilpotent (alternatingGroup (Fin 5)) := fun h ↦
  AlternatingGroup.not_isTransfinitelyNilpotent_finFive h.isTransfinitelyNilpotent

end Witnesses

end
