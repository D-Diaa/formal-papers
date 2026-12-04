/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.TopologicallyNoetherian
public import PaperLib.NumberTheory.Divisor.Supernatural.AsymptoticEquiv
public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Heisenberg
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Conjugacy
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Limit
public import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Order

import Mathlib.GroupTheory.Schreier
import TauCeti.Topology.Algebra.Group.OpenSubgroup.TopologicallyFinitelyGenerated
import TauCeti.Topology.Algebra.Group.Profinite.Completion
import TauCeti.Topology.Algebra.Group.Profinite.Lagrange

/-!
# Pronilpotent Profinite Groups and Noetherian Nilpotent Profinite Completions

A topological group $G$ is **pronilpotent** (`ProfiniteGrp.IsPronilpotent`) if every quotient by an
open normal subgroup is nilpotent; for a profinite group, this means $G$ is an inverse limit of
finite nilpotent groups.

This module develops:

1. **Pronilpotent topological groups and closure properties**:
   `ProfiniteGrp.IsPronilpotent`, `ProfiniteGrp.isPronilpotent_def`,
   `ProfiniteGrp.isPronilpotent_iff`, `IsPronilpotent.of_isNilpotent`,
   `TauCeti.IsProP.isPronilpotent`, invariance under `ContinuousMulEquiv`, closure under
   subgroups, continuous quotients, and arbitrary Cartesian products (`IsPronilpotent.pi`,
   `IsPronilpotent.prod`), together with density transfer (`DenseRange.isPronilpotent`,
   `DenseRange.isNilpotent`, `DenseRange.isTopologicallyFinitelyGenerated`).
2. **Sylow characterization and canonical topological Sylow decomposition**:
   For a profinite group $G$, `IsPronilpotent G` holds if and only if every Sylow pro-$p$ subgroup
   is normal (`isPronilpotent_iff_forall_normal_isProPSylow`). In that case $G$ has a unique
   normal Sylow pro-$p$ subgroup `IsPronilpotent.sylowSubgroup` for each prime $p$, distinct
   primary Sylow subgroups commute elementwise, and $G$ decomposes as the topological direct
   product both over all primes (`IsPronilpotent.sylowProdEquiv`) and over its prime spectrum
   (`IsPronilpotent.sylowSpectrumProdEquiv`).
3. **Topological Noetherianity of nilpotent and virtually nilpotent profinite completions**:
   - `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_isNilpotent`: for a
     nilpotent, topologically finitely generated profinite group $G$, `IsTopologicallyNoetherian G`
     holds if and only if `primeSpectrum (profiniteOrder G)` is finite.
   - `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_denseRange`: if $\Gamma$ is
     finitely generated and nilpotent and $\varphi : \Gamma \to^\ast G$ has dense range into a
     profinite group $G$, then `IsTopologicallyNoetherian G` holds if and only if
     `primeSpectrum (profiniteOrder G)` is finite.
   - `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent` and
     `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent_dense`:
     extension to virtually nilpotent profinite groups and profinite completions of virtually
     nilpotent groups.
4. **Non-abelian intended-domain witness**:
   `ProfiniteGrp.isTopologicallyNoetherian_heisenberg_padicInt` exhibits `HeisenbergGroup ℤ_[p]`
   as a non-abelian, nilpotent, topologically finitely generated, topologically Noetherian profinite
   group.

## Main declarations

* `ProfiniteGrp.IsPronilpotent`, `ProfiniteGrp.isPronilpotent_def`,
  `ProfiniteGrp.isPronilpotent_iff`, `ProfiniteGrp.IsPronilpotent.of_isNilpotent`,
  `TauCeti.IsProP.isPronilpotent`
* `ProfiniteGrp.IsPronilpotent.subgroup`, `ProfiniteGrp.IsPronilpotent.of_surjective`,
  `ProfiniteGrp.IsPronilpotent.quotient`, `ProfiniteGrp.IsPronilpotent.pi`,
  `ProfiniteGrp.IsPronilpotent.prod`, `DenseRange.isPronilpotent`, `DenseRange.isNilpotent`
* `ProfiniteGrp.isPronilpotent_iff_forall_normal_isProPSylow`,
  `ProfiniteGrp.IsPronilpotent.sylowSubgroup`,
  `ProfiniteGrp.IsPronilpotent.sylowProdEquiv`,
  `ProfiniteGrp.IsPronilpotent.sylowSpectrumProdEquiv`,
  `ProfiniteGrp.isPronilpotent_iff_continuousMulEquiv_pi_isProP`
* `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_isNilpotent`,
  `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_denseRange`,
  `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent`,
  `ProfiniteGrp.isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent_dense`
* `ProfiniteGrp.isTopologicallyNoetherian_heisenberg_padicInt`
-/

public section

open TauCeti
open scoped commutatorElement Function

/-! ### 1. Pronilpotent Topological Groups and Closure Properties -/

namespace ProfiniteGrp

/-- A topological group `G` is **pronilpotent** if every quotient of `G` by an open normal
subgroup is nilpotent. -/
@[expose]
def IsPronilpotent (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenNormalSubgroup G, Group.IsNilpotent (G ⧸ U.toSubgroup)

/-- Propositional unfolding of `ProfiniteGrp.IsPronilpotent`. -/
theorem isPronilpotent_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsPronilpotent G = ∀ U : OpenNormalSubgroup G, Group.IsNilpotent (G ⧸ U.toSubgroup) :=
  rfl

/-- `G` is pronilpotent if and only if `G ⧸ U` is nilpotent for every open normal subgroup
`U`. -/
@[simp, grind =]
theorem isPronilpotent_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsPronilpotent G ↔ ∀ U : OpenNormalSubgroup G, Group.IsNilpotent (G ⧸ U.toSubgroup) :=
  Iff.rfl

/-- Every nilpotent topological group is pronilpotent. -/
theorem IsPronilpotent.of_isNilpotent (G : Type*) [Group G] [TopologicalSpace G]
    [Group.IsNilpotent G] : IsPronilpotent G := fun U ↦
  Group.nilpotent_of_surjective (QuotientGroup.mk' U.toSubgroup)
    (QuotientGroup.mk'_surjective U.toSubgroup)

/-- Every discrete nilpotent (and conversely, every discrete pronilpotent) group has
`IsPronilpotent G ↔ Group.IsNilpotent G`. -/
theorem isPronilpotent_iff_isNilpotent_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsPronilpotent G ↔ Group.IsNilpotent G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsPronilpotent.of_isNilpotent G⟩
  let botON : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
  have _ : Group.IsNilpotent (G ⧸ botON.toSubgroup) := h botON
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientBot (G := G))

namespace IsPronilpotent

/-- A continuous surjective homomorphic image of a pronilpotent topological group is
pronilpotent. -/
theorem of_surjective {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsPronilpotent G) (f : G →* H) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : IsPronilpotent H := by
  intro U
  let V := OpenNormalSubgroup.comap U f hf_cont
  have hle : V.toSubgroup ≤ U.toSubgroup.comap f := le_rfl
  have _ : Group.IsNilpotent (G ⧸ V.toSubgroup) := hG V
  exact Group.nilpotent_of_surjective
    (QuotientGroup.map V.toSubgroup U.toSubgroup f hle)
    (QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f
      ((QuotientGroup.mk'_surjective U.toSubgroup).comp hf_surj) hle)

/-- Every quotient of a pronilpotent group by a normal subgroup is pronilpotent. -/
theorem quotient {G : Type*} [Group G] [TopologicalSpace G] (hG : IsPronilpotent G)
    (N : Subgroup G) [N.Normal] : IsPronilpotent (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- Transfer of pronilpotency along a topological group isomorphism. -/
theorem of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (hG : IsPronilpotent G) : IsPronilpotent H :=
  hG.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

/-- Any subgroup of a profinite pronilpotent group is pronilpotent in the subspace topology. -/
theorem subgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG : IsPronilpotent G) (H : Subgroup G) :
    IsPronilpotent H := by
  intro V
  obtain ⟨U, hUV⟩ := Subgroup.exists_openNormalSubgroup_comap_le H V
  let f : H →* G ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp H.subtype
  have _ : Group.IsNilpotent (G ⧸ U.toSubgroup) := hG U
  have _ : Group.IsNilpotent f.range := inferInstance
  have _ : Group.IsNilpotent (H ⧸ U.toSubgroup.comap H.subtype) := by
    have hker : f.ker = U.toSubgroup.comap H.subtype := by
      ext x
      simp [f, Subgroup.mem_subgroupOf]
    exact Group.nilpotent_of_mulEquiv
      ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange f)).symm
  exact Group.nilpotent_of_surjective
    (QuotientGroup.mapOfLE hUV) (QuotientGroup.mapOfLE_surjective hUV)

/-- Arbitrary Cartesian products of pronilpotent topological groups are pronilpotent. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hG : ∀ i, IsPronilpotent (G i)) : IsPronilpotent (∀ i, G i) := by
  classical
  intro U
  obtain ⟨I, s, hs, hsU⟩ := isOpen_pi_iff.mp U.toOpenSubgroup.isOpen 1 U.toSubgroup.one_mem
  let V i := OpenNormalSubgroup.comap U (MonoidHom.mulSingle G i) (continuous_mulSingle i)
  let _ (i : ι) : (V i).toSubgroup.Normal := (V i).isNormal'
  let f : (∀ i, G i) →* ∀ i : I, G i ⧸ (V i).toSubgroup :=
    MonoidHom.pi fun i ↦ (QuotientGroup.mk' (V i).toSubgroup).comp (Pi.evalMonoidHom G i)
  have hfU : f.ker ≤ U.toSubgroup := by
    intro x hx
    have hxV : ∀ i ∈ I, Pi.mulSingle i (x i) ∈ U.toSubgroup := fun i hi ↦ by
      have hxi : (x i : G i ⧸ (V i).toSubgroup) = 1 := by
        simpa [f] using congrFun (MonoidHom.mem_ker.mp hx) ⟨i, hi⟩
      exact OpenNormalSubgroup.mem_comap.mp ((QuotientGroup.eq_one_iff (x i)).mp hxi)
    have hsplit : x = (fun i ↦ if i ∈ I then x i else 1) * fun i ↦ if i ∈ I then 1 else x i := by
      funext i
      by_cases hi : i ∈ I <;> simp [hi]
    rw [hsplit]
    exact mul_mem (Submonoid.pi_mem_of_mulSingle_mem_aux I _ (fun i hi ↦ by simp [hi])
        fun i hi ↦ by simpa [hi] using hxV i hi)
      (hsU fun i hi ↦ by simpa [Finset.mem_coe.mp hi] using (hs i (Finset.mem_coe.mp hi)).2)
  have _ (i : I) : Group.IsNilpotent (G i ⧸ (V i).toSubgroup) := hG i (V i)
  have _ : Group.IsNilpotent (∀ i : I, G i ⧸ (V i).toSubgroup) := inferInstance
  have _ : Group.IsNilpotent f.range := inferInstance
  have _ : Group.IsNilpotent ((∀ i, G i) ⧸ f.ker) :=
    Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange f).symm
  exact Group.nilpotent_of_surjective
    (QuotientGroup.mapOfLE hfU) (QuotientGroup.mapOfLE_surjective hfU)

/-- Binary product of pronilpotent topological groups is pronilpotent. -/
theorem prod {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsPronilpotent G) (hH : IsPronilpotent H) : IsPronilpotent (G × H) := by
  intro U
  let V := OpenNormalSubgroup.comap U (ContinuousMonoidHom.inl G H).toMonoidHom
    (ContinuousMonoidHom.inl G H).continuous
  let W := OpenNormalSubgroup.comap U (ContinuousMonoidHom.inr G H).toMonoidHom
    (ContinuousMonoidHom.inr G H).continuous
  let _ : V.toSubgroup.Normal := V.isNormal'
  let _ : W.toSubgroup.Normal := W.isNormal'
  have hVW : V.toSubgroup.prod W.toSubgroup ≤ U.toSubgroup :=
    Subgroup.prod_le_iff.mpr ⟨Subgroup.map_le_iff_le_comap.mpr fun g hg ↦ by simpa [V] using hg,
      Subgroup.map_le_iff_le_comap.mpr fun h hh ↦ by simpa [W] using hh⟩
  have _ : Group.IsNilpotent ((G × H) ⧸ (V.toSubgroup.prod W.toSubgroup)) := by
    have _ : Group.IsNilpotent (G ⧸ V.toSubgroup) := hG V
    have _ : Group.IsNilpotent (H ⧸ W.toSubgroup) := hH W
    exact Group.nilpotent_of_mulEquiv
      (QuotientGroup.prodMulEquiv V.toSubgroup W.toSubgroup).symm
  exact Group.nilpotent_of_surjective (QuotientGroup.mapOfLE hVW)
    (QuotientGroup.mapOfLE_surjective hVW)

end IsPronilpotent

end ProfiniteGrp

namespace ContinuousMulEquiv

open ProfiniteGrp

/-- Pronilpotency is invariant under topological group isomorphisms. -/
theorem isPronilpotent_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsPronilpotent G ↔ IsPronilpotent H :=
  ⟨fun hG ↦ hG.of_continuousMulEquiv e, fun hH ↦ hH.of_continuousMulEquiv e.symm⟩

end ContinuousMulEquiv

namespace TauCeti.IsProP

open ProfiniteGrp

/-- Every compact pro-`p` group is pronilpotent, since every finite `p`-group is nilpotent. -/
theorem isPronilpotent {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] (hG : IsProP p G) : IsPronilpotent G := fun U ↦ by
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  exact (isProP_iff.mp hG U).isNilpotent

end TauCeti.IsProP

section DenseTransfer

open ProfiniteGrp

/-- A topological group admitting a homomorphism with dense range from a nilpotent group is
pronilpotent. -/
theorem DenseRange.isPronilpotent {Γ G : Type*} [Group Γ] [Group.IsNilpotent Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (φ : Γ →* G) (hφ : DenseRange φ) :
    IsPronilpotent G := by
  intro U
  let q : Γ →* G ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp φ
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    let S : Set G := (fun x ↦ g⁻¹ * x) ⁻¹' (U.toSubgroup : Set G)
    have hopen : IsOpen S := U.toOpenSubgroup.isOpen.preimage (continuous_const_mul g⁻¹)
    have hne : S.Nonempty := ⟨g, by simp [S]⟩
    obtain ⟨γ, hγ⟩ := hφ.exists_mem_open hopen hne
    refine ⟨γ, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have hmem : g⁻¹ * φ γ ∈ U.toSubgroup := hγ
    simpa [← mul_assoc] using U.toSubgroup.inv_mem hmem
  exact Group.nilpotent_of_surjective q hq_surj

private lemma denseRange_lowerCentralSeries_closure {Γ G : Type*} [Group Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (φ : Γ →* G) (hφ : DenseRange φ) (n : ℕ) :
    (((⊤ : Subgroup Γ).lowerCentralSeries n).map φ).topologicalClosure =
      closedLowerCentralSeries G n := by
  induction n with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.map_top, closedLowerCentralSeries_zero]
    exact Subgroup.dense_iff_topologicalClosure_eq_top.mp hφ
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, closedLowerCentralSeries_succ]
    refine le_antisymm ?_ ?_
    · refine Subgroup.topologicalClosure_mono ?_
      rw [Subgroup.map_commutator]
      exact Subgroup.commutator_mono (ih.symm ▸ Subgroup.le_topologicalClosure _) le_top
    · refine Subgroup.topologicalClosure_minimal _ ?_ (Subgroup.isClosed_topologicalClosure _)
      rw [← ih, Subgroup.commutator_comm]
      refine Subgroup.commutator_topologicalClosure_right_le
        (Subgroup.isClosed_topologicalClosure _) ?_
      rw [Subgroup.commutator_comm]
      have htop : (⊤ : Subgroup G) = φ.range.topologicalClosure :=
        (Subgroup.dense_iff_topologicalClosure_eq_top (s := φ.range).mp hφ).symm
      rw [htop]
      refine Subgroup.commutator_topologicalClosure_right_le
        (Subgroup.isClosed_topologicalClosure _) ?_
      rw [← Subgroup.map_top, ← Subgroup.map_commutator]
      exact Subgroup.le_topologicalClosure _

/-- A $T_1$ topological group admitting a homomorphism with dense range from a nilpotent group
is itself nilpotent, with nilpotency class bounded by that of the source. -/
theorem DenseRange.isNilpotent {Γ G : Type*} [Group Γ] [Group.IsNilpotent Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] (φ : Γ →* G)
    (hφ : DenseRange φ) : Group.IsNilpotent G := by
  obtain ⟨c, hc⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent Γ)
  have hG_cl : closedLowerCentralSeries G c = ⊥ := by
    rw [← denseRange_lowerCentralSeries_closure φ hφ c, hc, Subgroup.map_bot]
    have hbot : IsClosed ((⊥ : Subgroup G) : Set G) := by simp
    exact hbot.subgroup_topologicalClosure_eq
  have hG_lcs : (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
    rw [← le_bot_iff, ← hG_cl, closedLowerCentralSeries_eq_topologicalClosure]
    exact Subgroup.le_topologicalClosure _
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨c, hG_lcs⟩

/-- A $T_1$ topological group admitting a homomorphism with dense range from a nilpotent group
has nilpotency class at most the nilpotency class of the source. -/
theorem DenseRange.nilpotencyClass_le {Γ G : Type*} [Group Γ] [Group.IsNilpotent Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] (φ : Γ →* G)
    (hφ : DenseRange φ) : Group.nilpotencyClass G ≤ Group.nilpotencyClass Γ := by
  have _ : Group.IsNilpotent G := hφ.isNilpotent φ
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
  have hc : (⊤ : Subgroup Γ).lowerCentralSeries (Group.nilpotencyClass Γ) = ⊥ :=
    Subgroup.lowerCentralSeries_nilpotencyClass
  have hG_cl : closedLowerCentralSeries G (Group.nilpotencyClass Γ) = ⊥ := by
    rw [← denseRange_lowerCentralSeries_closure φ hφ (Group.nilpotencyClass Γ), hc,
      Subgroup.map_bot]
    have hbot : IsClosed ((⊥ : Subgroup G) : Set G) := by simp
    exact hbot.subgroup_topologicalClosure_eq
  rw [← le_bot_iff, ← hG_cl, closedLowerCentralSeries_eq_topologicalClosure]
  exact Subgroup.le_topologicalClosure _

/-- A topological group admitting a homomorphism with dense range from a finitely generated
group is topologically finitely generated. -/
theorem DenseRange.isTopologicallyFinitelyGenerated {Γ G : Type*} [Group Γ] [Group.FG Γ]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : Γ →* G)
    (hφ : DenseRange φ) : IsTopologicallyFinitelyGenerated G := by
  let _ : TopologicalSpace Γ := ⊥
  have _ : DiscreteTopology Γ := ⟨rfl⟩
  exact (isTopologicallyFinitelyGenerated_of_fg (G := Γ)).of_denseRange
    continuous_of_discreteTopology hφ

end DenseTransfer

/-! ### 2. Sylow Subgroups and Topological Sylow Decomposition -/

namespace ProfiniteGrp

universe u

section SylowStructure

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- In a pronilpotent profinite group, every Sylow pro-`p` subgroup is normal. -/
theorem IsPronilpotent.normal_of_isProPSylow (hG : IsPronilpotent G) {p : ℕ} [Fact p.Prime]
    {P : Subgroup G} (hP : IsProPSylow p P) : P.Normal := by
  rw [← hP.limitSubgroup_toSylow]
  have hnorm : ∀ U : OpenNormalSubgroup G,
      (hP.toSylow U : Subgroup (G ⧸ U.toSubgroup)).Normal := fun U ↦ by
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    have _ : Group.IsNilpotent (G ⧸ U.toSubgroup) := hG U
    infer_instance
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_limitSubgroup_iff] at hn ⊢
  intro U
  exact (hnorm U).conj_mem (n : G ⧸ U.toSubgroup) (hn U) (g : G ⧸ U.toSubgroup)

/-- A pronilpotent profinite group has a unique Sylow pro-`p` subgroup for every prime `p`. -/
theorem IsPronilpotent.existsUnique_isProPSylow (hG : IsPronilpotent G) (p : ℕ) [Fact p.Prime] :
    ∃! P : Subgroup G, IsProPSylow p P := by
  obtain ⟨P, hP⟩ := exists_isProPSylow p G
  exact ⟨P, hP, fun Q hQ ↦ (IsProPSylow.eq_of_normal p G P Q hP hQ
    (hG.normal_of_isProPSylow hP)).symm⟩

/-- A profinite group is pronilpotent if and only if every Sylow pro-`p` subgroup for every prime
`p` is normal. -/
theorem isPronilpotent_iff_forall_normal_isProPSylow :
    IsPronilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Subgroup G), IsProPSylow p P → P.Normal := by
  refine ⟨fun hG p _ P hP ↦ hG.normal_of_isProPSylow hP, fun hnorm U ↦ ?_⟩
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  refine (Group.isNilpotent_of_finite_tfae (G := G ⧸ U.toSubgroup)).out 4 1 |>.mp ?_
  intro p _ Q
  obtain ⟨P, hP⟩ := exists_isProPSylow p G
  have hPnorm : P.Normal := hnorm p P hP
  have _ : (hP.toSylow U : Subgroup (G ⧸ U.toSubgroup)).Normal := by
    rw [IsProPSylow.toSylow_coe]
    exact hPnorm.map (QuotientGroup.mk' U.toSubgroup) (QuotientGroup.mk'_surjective U.toSubgroup)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (G ⧸ U.toSubgroup) (hP.toSylow U) Q
  rwa [Sylow.smul_eq_of_normal]

/-- The unique normal Sylow pro-`p` subgroup of a pronilpotent profinite group. -/
noncomputable def IsPronilpotent.sylowSubgroup (hG : IsPronilpotent G) (p : Nat.Primes) :
    Subgroup G :=
  have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  (hG.existsUnique_isProPSylow (p : ℕ)).exists.choose

/-- Definitional unfolding of `IsPronilpotent.sylowSubgroup`. -/
theorem IsPronilpotent.sylowSubgroup_def (hG : IsPronilpotent G) (p : Nat.Primes) :
    hG.sylowSubgroup p =
      have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
      (hG.existsUnique_isProPSylow (p : ℕ)).exists.choose := by
  rfl

/-- `hG.sylowSubgroup p` is a Sylow pro-`p` subgroup of `G`. -/
theorem IsPronilpotent.isProPSylow_sylowSubgroup (hG : IsPronilpotent G) (p : Nat.Primes) :
    IsProPSylow (p : ℕ) (hG.sylowSubgroup p) := by
  have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  rw [IsPronilpotent.sylowSubgroup_def]
  exact (hG.existsUnique_isProPSylow (p : ℕ)).exists.choose_spec

/-- `hG.sylowSubgroup p` is normal in `G`. -/
instance IsPronilpotent.normal_sylowSubgroup (hG : IsPronilpotent G) (p : Nat.Primes) :
    (hG.sylowSubgroup p).Normal := by
  have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact hG.normal_of_isProPSylow (hG.isProPSylow_sylowSubgroup p)

/-- `hG.sylowSubgroup p` is closed in `G`. -/
instance IsPronilpotent.isClosed_sylowSubgroup (hG : IsPronilpotent G) (p : Nat.Primes) :
    IsClosed (hG.sylowSubgroup p : Set G) :=
  (hG.isProPSylow_sylowSubgroup p).isClosed

/-- `hG.sylowSubgroup p` is a pro-`p` profinite group. -/
theorem IsPronilpotent.isProP_sylowSubgroup (hG : IsPronilpotent G) (p : Nat.Primes) :
    IsProP (p : ℕ) (hG.sylowSubgroup p) :=
  (hG.isProPSylow_sylowSubgroup p).isProP

/-- Every Sylow pro-`p` subgroup of a pronilpotent profinite group equals `hG.sylowSubgroup p`. -/
theorem IsPronilpotent.sylowSubgroup_eq_of_isProPSylow (hG : IsPronilpotent G) {p : Nat.Primes}
    {P : Subgroup G} (hP : IsProPSylow (p : ℕ) P) : P = hG.sylowSubgroup p := by
  have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  exact IsProPSylow.eq_of_normal p G P (hG.sylowSubgroup p) hP (hG.isProPSylow_sylowSubgroup p)
    (hG.normal_of_isProPSylow hP)

/-- `hG.sylowSubgroup p` is trivial if and only if `p` does not divide `profiniteOrder G`. -/
@[simp]
theorem IsPronilpotent.sylowSubgroup_eq_bot_iff (hG : IsPronilpotent G) (p : Nat.Primes) :
    hG.sylowSubgroup p = ⊥ ↔ profiniteOrder G p = 0 :=
  (hG.isProPSylow_sylowSubgroup p).eq_bot_iff

/-- `hG.sylowSubgroup p` is nontrivial if and only if `p` lies in
`primeSpectrum (profiniteOrder G)`. -/
theorem IsPronilpotent.sylowSubgroup_ne_bot_iff (hG : IsPronilpotent G) (p : Nat.Primes) :
    hG.sylowSubgroup p ≠ ⊥ ↔
      p ∈ PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G) := by
  rw [ne_eq, hG.sylowSubgroup_eq_bot_iff, PaperLib.NumberTheory.Supernatural.mem_primeSpectrum_iff]

/-- `Nontrivial (hG.sylowSubgroup p)` holds if and only if
`p ∈ primeSpectrum (profiniteOrder G)`. -/
theorem IsPronilpotent.nontrivial_sylowSubgroup_iff (hG : IsPronilpotent G) (p : Nat.Primes) :
    Nontrivial (hG.sylowSubgroup p) ↔
      p ∈ PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G) := by
  rw [Subgroup.nontrivial_iff_ne_bot, hG.sylowSubgroup_ne_bot_iff]

/-- Distinct primary Sylow subgroups of a pronilpotent profinite group intersect trivially. -/
theorem IsPronilpotent.disjoint_sylowSubgroup_of_ne (hG : IsPronilpotent G) {p q : Nat.Primes}
    (hpq : p ≠ q) : Disjoint (hG.sylowSubgroup p) (hG.sylowSubgroup q) := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  have hp_mem : x ∈ hG.sylowSubgroup p := hx.1
  have hq_mem : x ∈ hG.sylowSubgroup q := hx.2
  have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  have _ : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine eq_of_forall_mk_eq fun U ↦ ?_
  have hxp : (x : G ⧸ U.toSubgroup) ∈ (hG.sylowSubgroup p).map (QuotientGroup.mk' U.toSubgroup) :=
    Subgroup.mem_map_of_mem _ hp_mem
  have hxq : (x : G ⧸ U.toSubgroup) ∈ (hG.sylowSubgroup q).map (QuotientGroup.mk' U.toSubgroup) :=
    Subgroup.mem_map_of_mem _ hq_mem
  have hpg : IsPGroup (p : ℕ) ((hG.sylowSubgroup p).map (QuotientGroup.mk' U.toSubgroup)) :=
    (hG.isProP_sylowSubgroup p).isPGroup_map_mk' U
  have hqg : IsPGroup (q : ℕ) ((hG.sylowSubgroup q).map (QuotientGroup.mk' U.toSubgroup)) :=
    (hG.isProP_sylowSubgroup q).isPGroup_map_mk' U
  have hdisj : Disjoint ((hG.sylowSubgroup p).map (QuotientGroup.mk' U.toSubgroup))
      ((hG.sylowSubgroup q).map (QuotientGroup.mk' U.toSubgroup)) :=
    IsPGroup.disjoint_of_ne (p : ℕ) (q : ℕ) (fun h ↦ hpq (Subtype.ext h)) _ _ hpg hqg
  exact Subgroup.mem_bot.mp (disjoint_iff.mp hdisj |>.le ⟨hxp, hxq⟩)

/-- Elements from distinct primary Sylow subgroups of a pronilpotent profinite group commute. -/
theorem IsPronilpotent.commute_of_mem_sylowSubgroup_of_ne (hG : IsPronilpotent G)
    {p q : Nat.Primes} (hpq : p ≠ q) {x y : G}
    (hx : x ∈ hG.sylowSubgroup p) (hy : y ∈ hG.sylowSubgroup q) : Commute x y := by
  have hcomm : ⁅x, y⁆ ∈ hG.sylowSubgroup p ⊓ hG.sylowSubgroup q := by
    rw [commutatorElement_def]
    refine ⟨?_, ?_⟩
    · have h1 : y * x⁻¹ * y⁻¹ ∈ hG.sylowSubgroup p :=
        (hG.normal_sylowSubgroup p).conj_mem _ ((hG.sylowSubgroup p).inv_mem hx) y
      simpa [mul_assoc] using (hG.sylowSubgroup p).mul_mem hx h1
    · have h2 : x * y * x⁻¹ ∈ hG.sylowSubgroup q :=
        (hG.normal_sylowSubgroup q).conj_mem _ hy x
      exact (hG.sylowSubgroup q).mul_mem h2 ((hG.sylowSubgroup q).inv_mem hy)
  rw [disjoint_iff.mp (hG.disjoint_sylowSubgroup_of_ne hpq)] at hcomm
  exact commutatorElement_eq_one_iff_commute.mp hcomm

private theorem noncommProd_subset {ι M : Type*} [Monoid M]
    {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) (f : ι → M)
    (comm₂ : (s₂ : Set ι).Pairwise (Commute on f))
    (h1 : ∀ p ∈ s₂, p ∉ s₁ → f p = 1) :
    s₁.noncommProd f (comm₂.mono h) = s₂.noncommProd f comm₂ := by
  classical
  have hdisj : Disjoint s₁ (s₂ \ s₁) := disjoint_sdiff_self_right
  have hunion : s₁ ∪ (s₂ \ s₁) = s₂ := Finset.union_sdiff_of_subset h
  have commU : (↑(s₁ ∪ (s₂ \ s₁)) : Set ι).Pairwise (Commute on f) :=
    comm₂.mono (by rw [hunion])
  calc s₁.noncommProd f (comm₂.mono h)
      = s₁.noncommProd f (comm₂.mono h) *
          (s₂ \ s₁).noncommProd f (comm₂.mono Finset.sdiff_subset) := by
        rw [Finset.noncommProd_eq_pow_card (s₂ \ s₁) f (comm₂.mono Finset.sdiff_subset) 1
          (fun x hx ↦ h1 x (Finset.sdiff_subset hx) (Finset.mem_sdiff.mp hx).2),
          one_pow, mul_one]
    _ = (s₁ ∪ (s₂ \ s₁)).noncommProd f commU :=
        (Finset.noncommProd_union_of_disjoint hdisj f commU).symm
    _ = s₂.noncommProd f comm₂ := Finset.noncommProd_congr hunion (fun _ _ ↦ rfl) commU

private theorem noncommProd_eq_single {ι M : Type*} [Monoid M]
    {s : Finset ι} {a : ι} (ha : a ∈ s) (f : ι → M)
    (comm : (s : Set ι).Pairwise (Commute on f))
    (h1 : ∀ b ∈ s, b ≠ a → f b = 1) :
    s.noncommProd f comm = f a := by
  classical
  rw [← Finset.mul_noncommProd_erase s ha f comm]
  have herase : (s.erase a).noncommProd f (comm.mono (Finset.erase_subset a s)) = 1 :=
    (Finset.noncommProd_eq_pow_card (s.erase a) f (comm.mono (Finset.erase_subset a s)) 1
      (fun b hb ↦ h1 b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))).trans
      (one_pow _)
  rw [herase, mul_one]

private theorem noncommProd_pow {ι M : Type*} [Monoid M] (s : Finset ι) (f : ι → M)
    (comm : (s : Set ι).Pairwise (Commute on f)) (m : ℕ) :
    (s.noncommProd f comm) ^ m =
      s.noncommProd (fun i ↦ f i ^ m)
        (fun _ hi _ hj hij ↦ ((comm hi hj hij).pow_left m).pow_right m) := by
  induction m with
  | zero =>
    simp [Finset.noncommProd_eq_pow_card]
  | succ k ih =>
    rw [pow_succ, ih]
    refine (Finset.noncommProd_mul_distrib _ _ _ _ fun _ hi _ hj hij ↦
      (comm hi hj hij).pow_right k).symm.trans ?_
    exact Finset.noncommProd_congr rfl (fun i _ ↦ (pow_succ (f i) k).symm) _

private theorem continuous_noncommProd {ι X M : Type*} [Monoid M] [TopologicalSpace M]
    [ContinuousMul M] [TopologicalSpace X] (s : Finset ι) (F : ι → X → M)
    (hcont : ∀ i ∈ s, Continuous (F i))
    (hcomm : ∀ x : X, (s : Set ι).Pairwise (Commute on fun i ↦ F i x)) :
    Continuous fun x ↦ s.noncommProd (fun i ↦ F i x) (hcomm x) := by
  induction s using Finset.cons_induction_on with
  | empty =>
    simpa [Finset.noncommProd_empty] using continuous_const
  | cons a s ha ih =>
    have hfun : (fun x ↦ (Finset.cons a s ha).noncommProd (fun i ↦ F i x) (hcomm x)) =
        fun x ↦ F a x * s.noncommProd (fun i ↦ F i x)
          ((hcomm x).mono fun _ ↦ Finset.mem_cons.2 ∘ .inr) :=
      funext fun x ↦ Finset.noncommProd_cons s a (fun i ↦ F i x) ha (hcomm x)
    rw [hfun]
    exact (hcont a (Finset.mem_cons_self a s)).mul
      (ih (fun i hi ↦ hcont i (Finset.mem_cons_of_mem hi))
        (fun x ↦ (hcomm x).mono fun _ ↦ Finset.mem_cons.2 ∘ .inr))

private def toPrimes (p : ℕ) (hp : p.Prime) : Nat.Primes := ⟨p, hp⟩

private noncomputable def activePrimes (U : OpenNormalSubgroup G) : Finset Nat.Primes :=
  (Nat.card (G ⧸ U.toSubgroup)).primeFactors.attach.image
    fun p ↦ toPrimes p.1 (Nat.prime_of_mem_primeFactors p.2)

omit [TotallyDisconnectedSpace G] in
private theorem mem_activePrimes_iff (U : OpenNormalSubgroup G) (p : Nat.Primes) :
    p ∈ activePrimes U ↔ (p : ℕ) ∣ Nat.card (G ⧸ U.toSubgroup) := by
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  simp only [activePrimes, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hqdvd := (Nat.mem_primeFactors.mp hq).2.1
    simpa [toPrimes, ← congrArg Subtype.val hqp] using hqdvd
  · intro hdvd
    have hq : (p : ℕ) ∈ (Nat.card (G ⧸ U.toSubgroup)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.2, hdvd, Nat.card_pos.ne'⟩
    exact ⟨p, hq, Subtype.ext rfl⟩

omit [TotallyDisconnectedSpace G] in
private theorem activePrimes_subset_of_le {U V : OpenNormalSubgroup G} (hUV : U ≤ V) :
    activePrimes V ⊆ activePrimes U := by
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  have _ : Finite (G ⧸ V.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen V.toSubgroup V.toOpenSubgroup.isOpen
  intro p hp
  rw [mem_activePrimes_iff] at hp ⊢
  let f : (G ⧸ U.toSubgroup) →* (G ⧸ V.toSubgroup) := QuotientGroup.mapOfLE hUV
  have hf_surj : Function.Surjective f := QuotientGroup.mapOfLE_surjective hUV
  have hcard : Nat.card (G ⧸ V.toSubgroup) ∣ Nat.card (G ⧸ U.toSubgroup) := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rw [← h1]
    exact Subgroup.card_quotient_dvd_card f.ker
  exact hp.trans hcard

private theorem mk_eq_one_of_not_mem_activePrimes (hG : IsPronilpotent G)
    (U : OpenNormalSubgroup G) {p : Nat.Primes} (hp : p ∉ activePrimes U)
    (x : hG.sylowSubgroup p) : ((x : G) : G ⧸ U.toSubgroup) = 1 := by
  have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  rw [mem_activePrimes_iff] at hp
  have hpg : IsPGroup (p : ℕ) ((hG.sylowSubgroup p).map (QuotientGroup.mk' U.toSubgroup)) :=
    (hG.isProP_sylowSubgroup p).isPGroup_map_mk' U
  let y : (hG.sylowSubgroup p).map (QuotientGroup.mk' U.toSubgroup) :=
    ⟨((x : G) : G ⧸ U.toSubgroup), Subgroup.mem_map_of_mem _ x.2⟩
  have hord : ∃ k : ℕ, orderOf y = (p : ℕ) ^ k :=
    hpg.exists_orderOf_eq_pow y
  obtain ⟨k, hk⟩ := hord
  have hdvd_card : orderOf y ∣ Nat.card (G ⧸ U.toSubgroup) := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard _
  cases k with
  | zero =>
    rw [pow_zero] at hk
    exact congrArg Subtype.val (orderOf_eq_one_iff.mp hk)
  | succ k =>
    exfalso
    apply hp
    have hp_dvd_pow : (p : ℕ) ∣ (p : ℕ) ^ (k + 1) := dvd_pow_self (p : ℕ) (Nat.succ_ne_zero k)
    exact hp_dvd_pow.trans (hk ▸ hdvd_card)

private theorem pairwise_commute_sylowQuot (hG : IsPronilpotent G)
    (U : OpenNormalSubgroup G) (x : ∀ p : Nat.Primes, hG.sylowSubgroup p) :
    (activePrimes U : Set Nat.Primes).Pairwise
      (Commute on fun p ↦ ((x p : G) : G ⧸ U.toSubgroup)) := fun p _ q _ hpq ↦
  (hG.commute_of_mem_sylowSubgroup_of_ne hpq (x p).2 (x q).2).map
    (QuotientGroup.mk' U.toSubgroup)

private noncomputable def sylowProdQuotMap (hG : IsPronilpotent G) (U : OpenNormalSubgroup G) :
    (∀ p : Nat.Primes, hG.sylowSubgroup p) →* G ⧸ U.toSubgroup where
  toFun x := (activePrimes U).noncommProd (fun p ↦ ((x p : G) : G ⧸ U.toSubgroup))
    (pairwise_commute_sylowQuot hG U x)
  map_one' :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ by simp)).trans (one_pow _)
  map_mul' x y := by
    have hcomm_yx : (activePrimes U : Set Nat.Primes).Pairwise
        fun p q ↦ Commute ((y p : G) : G ⧸ U.toSubgroup) ((x q : G) : G ⧸ U.toSubgroup) :=
      fun p _ q _ hpq ↦
        (hG.commute_of_mem_sylowSubgroup_of_ne hpq (y p).2 (x q).2).map
          (QuotientGroup.mk' U.toSubgroup)
    have hcongr : (activePrimes U).noncommProd
        (fun p ↦ (((x * y) p : G) : G ⧸ U.toSubgroup))
        (pairwise_commute_sylowQuot hG U (x * y)) =
        (activePrimes U).noncommProd
          ((fun p ↦ ((x p : G) : G ⧸ U.toSubgroup)) *
            (fun p ↦ ((y p : G) : G ⧸ U.toSubgroup)))
          (Finset.noncommProd_mul_distrib_aux
            (pairwise_commute_sylowQuot hG U x)
            (pairwise_commute_sylowQuot hG U y) hcomm_yx) :=
      Finset.noncommProd_congr rfl
        (fun p _ ↦ map_mul (QuotientGroup.mk' U.toSubgroup) (x p : G) (y p : G))
        (pairwise_commute_sylowQuot hG U (x * y))
    exact hcongr.trans (Finset.noncommProd_mul_distrib _ _
      (pairwise_commute_sylowQuot hG U x) (pairwise_commute_sylowQuot hG U y) hcomm_yx)

private theorem sylowProdQuotMap_compat (hG : IsPronilpotent G) :
    ∀ ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V),
      (QuotientGroup.mapOfLE hUV).comp (sylowProdQuotMap hG U) = sylowProdQuotMap hG V := by
  intro U V hUV
  ext x
  simp only [MonoidHom.comp_apply, sylowProdQuotMap, MonoidHom.coe_mk, OneHom.coe_mk]
  have hcomm_map : (activePrimes U : Set Nat.Primes).Pairwise
      (Commute on fun p ↦ QuotientGroup.mapOfLE hUV ((x p : G) : G ⧸ U.toSubgroup)) :=
    fun p hp q hq hpq ↦
      (pairwise_commute_sylowQuot hG U x hp hq hpq).map (QuotientGroup.mapOfLE hUV)
  have hcommU : (activePrimes U : Set Nat.Primes).Pairwise
      (Commute on fun p ↦ ((x p : G) : G ⧸ V.toSubgroup)) := fun p _ q _ hpq ↦
    (hG.commute_of_mem_sylowSubgroup_of_ne hpq (x p).2 (x q).2).map
      (QuotientGroup.mk' V.toSubgroup)
  calc QuotientGroup.mapOfLE hUV
        ((activePrimes U).noncommProd (fun p ↦ ((x p : G) : G ⧸ U.toSubgroup))
          (pairwise_commute_sylowQuot hG U x))
      = (activePrimes U).noncommProd
          (fun p ↦ QuotientGroup.mapOfLE hUV ((x p : G) : G ⧸ U.toSubgroup)) hcomm_map :=
        Finset.map_noncommProd (activePrimes U) _ (pairwise_commute_sylowQuot hG U x)
          (QuotientGroup.mapOfLE hUV)
    _ = (activePrimes U).noncommProd (fun p ↦ ((x p : G) : G ⧸ V.toSubgroup)) hcommU :=
        Finset.noncommProd_congr rfl (fun p _ ↦ QuotientGroup.mapOfLE_mk hUV (x p : G)) hcomm_map
    _ = (activePrimes V).noncommProd (fun p ↦ ((x p : G) : G ⧸ V.toSubgroup))
          (pairwise_commute_sylowQuot hG V x) := by
        exact (noncommProd_subset (activePrimes_subset_of_le hUV) _ hcommU
          fun p _ hpV ↦ mk_eq_one_of_not_mem_activePrimes hG V hpV (x p)).symm.trans
          (Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _)

private noncomputable def sylowProdHom (hG : IsPronilpotent G) :
    (∀ p : Nat.Primes, hG.sylowSubgroup p) →* G :=
  (existsUnique_monoidHom_mk'_comp_eq (sylowProdQuotMap hG)
    (sylowProdQuotMap_compat hG)).exists.choose

private theorem sylowProdHom_spec (hG : IsPronilpotent G) (U : OpenNormalSubgroup G) :
    (QuotientGroup.mk' U.toSubgroup).comp (sylowProdHom hG) = sylowProdQuotMap hG U :=
  (existsUnique_monoidHom_mk'_comp_eq (sylowProdQuotMap hG)
    (sylowProdQuotMap_compat hG)).exists.choose_spec U

private noncomputable def sylowProdEquivAux (hG : IsPronilpotent G) :
    (∀ p : Nat.Primes, hG.sylowSubgroup p) ≃ₜ* G := by
  classical
  let K (U : OpenNormalSubgroup G) (p : Nat.Primes) : Subgroup (G ⧸ U.toSubgroup) :=
    (hG.sylowSubgroup p).map (QuotientGroup.mk' U.toSubgroup)
  have hcomm_U : ∀ (U : OpenNormalSubgroup G) (p q : Nat.Primes), p ≠ q →
      ∀ a ∈ K U p, ∀ b ∈ K U q, Commute a b := by
    rintro U p q hpq _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hG.commute_of_mem_sylowSubgroup_of_ne hpq ha hb).map (QuotientGroup.mk' U.toSubgroup)
  let φ : (∀ p : Nat.Primes, hG.sylowSubgroup p) →* G := sylowProdHom hG
  have hφ_spec : ∀ U : OpenNormalSubgroup G,
      (QuotientGroup.mk' U.toSubgroup).comp φ = sylowProdQuotMap hG U := sylowProdHom_spec hG
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_forall_continuous_mk]
    intro U
    have hfun : (fun x : ∀ p : Nat.Primes, hG.sylowSubgroup p ↦
        (φ x : G ⧸ U.toSubgroup)) = fun x ↦ sylowProdQuotMap hG U x := by
      funext x
      exact congrArg (fun f : (∀ p : Nat.Primes, hG.sylowSubgroup p) →* G ⧸ U.toSubgroup ↦ f x)
        (hφ_spec U)
    rw [hfun]
    refine continuous_noncommProd (activePrimes U)
      (fun p (x : ∀ q : Nat.Primes, hG.sylowSubgroup q) ↦ ((x p : G) : G ⧸ U.toSubgroup))
      (fun p _ ↦ ?_) (pairwise_commute_sylowQuot hG U)
    exact QuotientGroup.continuous_mk.comp (continuous_subtype_val.comp (continuous_apply p))
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_bot]
    ext p
    refine eq_of_forall_mk_eq fun U ↦ ?_
    have hψ_one : sylowProdQuotMap hG U x = 1 := by
      have h := congrArg (fun f : (∀ q : Nat.Primes, hG.sylowSubgroup q) →* G ⧸ U.toSubgroup ↦ f x)
        (hφ_spec U)
      simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply] at h
      rw [← h, hx, QuotientGroup.mk_one]
    by_cases hp : p ∈ activePrimes U
    · have _ : Finite (G ⧸ U.toSubgroup) :=
        Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
      have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
      let m := ∏ q ∈ (activePrimes U).erase p, Nat.card (K U q)
      have hcop : Nat.Coprime (Nat.card (K U p)) m := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        have _ : Fact (q : ℕ).Prime := ⟨q.2⟩
        have hpg : IsPGroup (p : ℕ) (K U p) := (hG.isProP_sylowSubgroup p).isPGroup_map_mk' U
        have hqg : IsPGroup (q : ℕ) (K U q) := (hG.isProP_sylowSubgroup q).isPGroup_map_mk' U
        exact IsPGroup.coprime_card_of_ne (p : ℕ) (q : ℕ) (fun h ↦ hpq (Subtype.ext h)) _ _ hpg hqg
      have hpow_m : ((x p : G) : G ⧸ U.toSubgroup) ^ m = 1 := by
        have hψ_pow : (sylowProdQuotMap hG U x) ^ m = 1 := by rw [hψ_one, one_pow]
        have hcomm_pow : (activePrimes U : Set Nat.Primes).Pairwise
            (Commute on fun q ↦ ((x q : G) : G ⧸ U.toSubgroup) ^ m) :=
          fun _ hi _ hj hij ↦
            ((pairwise_commute_sylowQuot hG U x hi hj hij).pow_left m).pow_right m
        have hprod_pow : (sylowProdQuotMap hG U x) ^ m =
            (activePrimes U).noncommProd (fun q ↦ ((x q : G) : G ⧸ U.toSubgroup) ^ m)
              hcomm_pow :=
          noncommProd_pow (activePrimes U) (fun q ↦ ((x q : G) : G ⧸ U.toSubgroup))
            (pairwise_commute_sylowQuot hG U x) m
        have hother : ∀ q ∈ activePrimes U, q ≠ p →
            ((x q : G) : G ⧸ U.toSubgroup) ^ m = 1 := fun q hq hqp ↦ by
          have hq_erase : q ∈ (activePrimes U).erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
          have hdvd : Nat.card (K U q) ∣ m := Finset.dvd_prod_of_mem _ hq_erase
          obtain ⟨t, ht⟩ := hdvd
          rw [ht, pow_mul]
          let z : K U q := ⟨((x q : G) : G ⧸ U.toSubgroup), Subgroup.mem_map_of_mem _ (x q).2⟩
          have hz : z ^ Nat.card (K U q) = 1 := pow_card_eq_one'
          have hpow_eq : ((x q : G) : G ⧸ U.toSubgroup) ^ Nat.card (K U q) =
              (z ^ Nat.card (K U q) : K U q) := rfl
          rw [hpow_eq, hz, Subgroup.coe_one, one_pow]
        rw [hprod_pow] at hψ_pow
        have hprod_eq : (activePrimes U).noncommProd
            (fun q ↦ ((x q : G) : G ⧸ U.toSubgroup) ^ m) hcomm_pow =
            ((x p : G) : G ⧸ U.toSubgroup) ^ m :=
          noncommProd_eq_single hp _ hcomm_pow hother
        rw [hprod_eq] at hψ_pow
        exact hψ_pow
      have hpow_card : ((x p : G) : G ⧸ U.toSubgroup) ^ Nat.card (K U p) = 1 := by
        let z : K U p := ⟨((x p : G) : G ⧸ U.toSubgroup), Subgroup.mem_map_of_mem _ (x p).2⟩
        have hz : z ^ Nat.card (K U p) = 1 := pow_card_eq_one'
        exact congrArg Subtype.val hz
      have hord_dvd1 : orderOf ((x p : G) : G ⧸ U.toSubgroup) ∣ Nat.card (K U p) :=
        orderOf_dvd_of_pow_eq_one hpow_card
      have hord_dvd2 : orderOf ((x p : G) : G ⧸ U.toSubgroup) ∣ m :=
        orderOf_dvd_of_pow_eq_one hpow_m
      have hord1 : orderOf ((x p : G) : G ⧸ U.toSubgroup) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop hord_dvd1 hord_dvd2
      exact orderOf_eq_one_iff.mp hord1
    · exact mk_eq_one_of_not_mem_activePrimes hG U hp (x p)
  have hφ_surj : Function.Surjective φ := by
    have hdense : DenseRange φ := by
      rw [denseRange_iff_forall_surjective_mk]
      intro U y
      have hcomp : (QuotientGroup.mk' U.toSubgroup).comp φ = sylowProdQuotMap hG U := hφ_spec U
      change ∃ x, (QuotientGroup.mk' U.toSubgroup).comp φ x = y
      rw [hcomp]
      have _ : Finite (G ⧸ U.toSubgroup) :=
        Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
      let H : Subgroup (G ⧸ U.toSubgroup) := ⨆ p ∈ activePrimes U, K U p
      have hH_top : H = ⊤ := by
        rw [← Subgroup.index_eq_one]
        by_contra hne
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hq_card : q ∣ Nat.card (G ⧸ U.toSubgroup) := hq_dvd.trans H.index_dvd_card
        have hq_mem : (⟨q, hq_prime⟩ : Nat.Primes) ∈ activePrimes U :=
          (mem_activePrimes_iff U ⟨q, hq_prime⟩).mpr hq_card
        have hle : K U ⟨q, hq_prime⟩ ≤ H :=
          le_iSup₂ (f := fun p (_ : p ∈ activePrimes U) ↦ K U p) ⟨q, hq_prime⟩ hq_mem
        have hidx_dvd : H.index ∣ (K U ⟨q, hq_prime⟩).index := Subgroup.index_dvd_of_le hle
        have hnot_dvd := (hG.isProPSylow_sylowSubgroup ⟨q, hq_prime⟩).not_dvd_index U
        exact hnot_dvd (hq_dvd.trans hidx_dvd)
      let R : Subgroup (G ⧸ U.toSubgroup) :=
        { carrier := { z | ∃ (f : Nat.Primes → G ⧸ U.toSubgroup)
            (hf : ∀ p ∈ activePrimes U, f p ∈ K U p),
            z = (activePrimes U).noncommProd f fun p hp q hq hpq ↦
              hcomm_U U p q hpq (f p) (hf p hp) (f q) (hf q hq) }
          one_mem' := ⟨fun _ ↦ 1, fun _ _ ↦ (K U _).one_mem,
            ((Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ rfl)).trans (one_pow _)).symm⟩
          mul_mem' := by
            rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
            refine ⟨fun p ↦ f p * g p, fun p hp ↦ (K U p).mul_mem (hf p hp) (hg p hp), ?_⟩
            refine (Finset.noncommProd_mul_distrib f g _ _ fun p hp q hq hpq ↦
              hcomm_U U p q hpq (g p) (hg p hp) (f q) (hf q hq)).symm.trans ?_
            exact Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _
          inv_mem' := by
            rintro _ ⟨f, hf, rfl⟩
            have hcf : (activePrimes U : Set Nat.Primes).Pairwise (Commute on f) :=
              fun p hp q hq hpq ↦ hcomm_U U p q hpq (f p) (hf p hp) (f q) (hf q hq)
            have hcfinv : (activePrimes U : Set Nat.Primes).Pairwise
                (Commute on fun p ↦ (f p)⁻¹) :=
              fun p hp q hq hpq ↦ (hcf hp hq hpq).inv_inv
            have hcmul : (activePrimes U : Set Nat.Primes).Pairwise
                (Commute on fun p ↦ (f p)⁻¹ * f p) :=
              Finset.noncommProd_mul_distrib_aux hcfinv hcf fun p hp q hq hpq ↦
                hcomm_U U p q hpq (f p) (hf p hp) (f q)⁻¹ ((K U q).inv_mem (hf q hq))
            refine ⟨fun p ↦ (f p)⁻¹, fun p hp ↦ (K U p).inv_mem (hf p hp), ?_⟩
            refine (eq_inv_of_mul_eq_one_left ?_).symm
            calc
              (activePrimes U).noncommProd (fun p ↦ (f p)⁻¹) hcfinv *
                  (activePrimes U).noncommProd f hcf
                  = (activePrimes U).noncommProd (fun p ↦ (f p)⁻¹ * f p) hcmul := by
                    refine (Finset.noncommProd_mul_distrib (fun p ↦ (f p)⁻¹) f hcfinv hcf
                      fun p hp q hq hpq ↦ hcomm_U U p q hpq (f p) (hf p hp)
                        (f q)⁻¹ ((K U q).inv_mem (hf q hq))).symm.trans ?_
                    exact Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _
              _ = 1 :=
                (Finset.noncommProd_eq_pow_card _ _ hcmul 1 (fun p _ ↦ inv_mul_cancel _)).trans
                  (one_pow _) }
      have hH_le_R : H ≤ R := by
        refine iSup₂_le fun p hp z hz ↦ ?_
        have hf_mem : ∀ q ∈ activePrimes U, (if q = p then z else 1) ∈ K U q := by
          intro q hq
          split_ifs with hqp
          · subst hqp; exact hz
          · exact (K U q).one_mem
        have hcf : (activePrimes U : Set Nat.Primes).Pairwise
            (Commute on fun q ↦ if q = p then z else 1) :=
          fun q₁ hq₁ q₂ hq₂ hq₁₂ ↦ hcomm_U U q₁ q₂ hq₁₂ _ (hf_mem q₁ hq₁) _ (hf_mem q₂ hq₂)
        refine ⟨fun q ↦ if q = p then z else 1, hf_mem, ?_⟩
        rw [noncommProd_eq_single hp _ hcf (fun q _ hqp ↦ ite_eq_right hqp), ite_eq_left rfl]
      have hyR : y ∈ R := hH_le_R (hH_top ▸ Subgroup.mem_top y)
      obtain ⟨f, hf_mem, hy_eq⟩ := hyR
      have hex : ∀ p : Nat.Primes, ∃ g : hG.sylowSubgroup p,
          p ∈ activePrimes U → ((g : G) : G ⧸ U.toSubgroup) = f p := fun p ↦ by
        by_cases hp : p ∈ activePrimes U
        · obtain ⟨g, hg, hgf⟩ := Subgroup.mem_map.mp (hf_mem p hp)
          exact ⟨⟨g, hg⟩, fun _ ↦ hgf⟩
        · exact ⟨1, fun h ↦ (hp h).elim⟩
      choose x hx using hex
      refine ⟨x, ?_⟩
      simp only [sylowProdQuotMap, MonoidHom.coe_mk, OneHom.coe_mk, hy_eq]
      exact Finset.noncommProd_congr rfl (fun p hp ↦ hx p hp) _
    have hclosed : IsClosed (φ.range : Set G) := by
      rw [MonoidHom.coe_range, ← Set.image_univ]
      exact (isCompact_univ.image hφ_cont).isClosed
    have hdense_sub : Dense (φ.range : Set G) := by
      rwa [MonoidHom.coe_range]
    have htop : φ.range = ⊤ := by
      rw [← hclosed.subgroup_topologicalClosure_eq,
        Subgroup.dense_iff_topologicalClosure_eq_top.mp hdense_sub]
    intro y
    have hy : y ∈ φ.range := htop ▸ Subgroup.mem_top y
    exact hy
  let e : (∀ p : Nat.Primes, hG.sylowSubgroup p) ≃* G :=
    MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact
    { e with
      continuous_toFun := hφ_cont
      continuous_invFun :=
        Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hφ_cont }

/-- **Topological Sylow decomposition of a pronilpotent profinite group** (Wilson, Proposition
2.4.3): a pronilpotent profinite group is topologically isomorphic to the Cartesian product of its
unique Sylow pro-`p` subgroups over all primes `p : Nat.Primes`. -/
noncomputable def IsPronilpotent.sylowProdEquiv (hG : IsPronilpotent G) :
    (∀ p : Nat.Primes, hG.sylowSubgroup p) ≃ₜ* G :=
  sylowProdEquivAux hG

private theorem sylowProdEquiv_apply (hG : IsPronilpotent G)
    (x : ∀ p : Nat.Primes, hG.sylowSubgroup p) :
    hG.sylowProdEquiv x = sylowProdHom hG x := by
  rfl

@[simp]
theorem IsPronilpotent.sylowProdEquiv_mulSingle (hG : IsPronilpotent G) (p : Nat.Primes)
    (x : hG.sylowSubgroup p) :
    hG.sylowProdEquiv (Pi.mulSingle p x) = (x : G) := by
  classical
  rw [sylowProdEquiv_apply]
  refine eq_of_forall_mk_eq fun U ↦ ?_
  have hsingle : (sylowProdHom hG (Pi.mulSingle p x) : G ⧸ U.toSubgroup) =
      sylowProdQuotMap hG U (Pi.mulSingle p x) := by
    have hcomp := sylowProdHom_spec hG U
    exact congrArg (fun f : (∀ q : Nat.Primes, hG.sylowSubgroup q) →* G ⧸ U.toSubgroup ↦
      f (Pi.mulSingle p x)) hcomp
  rw [hsingle]
  simp only [sylowProdQuotMap, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hp : p ∈ activePrimes U
  · rw [noncommProd_eq_single hp _ (pairwise_commute_sylowQuot hG U (Pi.mulSingle p x))
        (fun q _ hqp ↦ by simp [Pi.mulSingle_eq_of_ne hqp]),
      Pi.mulSingle_eq_same]
  · rw [(Finset.noncommProd_eq_pow_card (activePrimes U) _ _ 1 fun q hq ↦ by
          have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
          simp [Pi.mulSingle_eq_of_ne hqp]).trans (one_pow _),
      (mk_eq_one_of_not_mem_activePrimes hG U hp x).symm]

/-- **Prime-spectrum Sylow decomposition**: a pronilpotent profinite group `G` is topologically
isomorphic to the Cartesian product of its unique Sylow pro-`p` subgroups indexed by
`primeSpectrum (profiniteOrder G)`. -/
noncomputable def IsPronilpotent.sylowSpectrumProdEquiv (hG : IsPronilpotent G) :
    (∀ p : PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G),
      hG.sylowSubgroup p.1) ≃ₜ* G := by
  classical
  let e :
      (∀ p : PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G),
        hG.sylowSubgroup p.1) ≃ₜ*
      (∀ p : Nat.Primes, hG.sylowSubgroup p) :=
    { toFun := fun x p ↦
        if hp : p ∈ PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G) then
          x ⟨p, hp⟩
        else 1
      invFun := fun y p ↦ y p.1
      left_inv := fun x ↦ funext fun p ↦ by
        dsimp only
        exact dite_eq_left p.2
      right_inv := fun y ↦ funext fun p ↦ by
        dsimp only
        by_cases hp : p ∈ PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)
        · exact dite_eq_left hp
        · rw [dite_eq_right hp]
          have hbot : hG.sylowSubgroup p = ⊥ :=
            (hG.sylowSubgroup_eq_bot_iff p).mpr (by simpa using hp)
          have hsub : Subsingleton (hG.sylowSubgroup p) :=
            ⟨fun a b ↦ Subtype.ext ((Subgroup.mem_bot.mp (hbot ▸ a.2)).trans
              (Subgroup.mem_bot.mp (hbot ▸ b.2)).symm)⟩
          exact Subsingleton.elim _ _
      map_mul' := fun x₁ x₂ ↦ funext fun p ↦ by
        by_cases hp : p ∈ PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)
        · simp only [Pi.mul_apply, dite_eq_left hp]
        · simp only [Pi.mul_apply, dite_eq_right hp, one_mul]
      continuous_toFun := continuous_pi fun p ↦ by
        by_cases hp : p ∈ PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)
        · refine (continuous_apply
              (⟨p, hp⟩ :
                PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G))).congr
              fun x ↦ ?_
          split_ifs
          rfl
        · refine (continuous_const (y := (1 : hG.sylowSubgroup p))).congr fun x ↦ ?_
          split_ifs
          rfl
      continuous_invFun := continuous_pi fun p ↦ continuous_apply p.1 }
  exact e.trans hG.sylowProdEquiv

/-- In a topologically finitely generated pronilpotent profinite group, every Sylow pro-`p`
subgroup is topologically finitely generated (as a continuous quotient via the Sylow product
decomposition). -/
theorem IsPronilpotent.isTopologicallyFinitelyGenerated_sylowSubgroup (hG : IsPronilpotent G)
    (hfg : IsTopologicallyFinitelyGenerated G) (p : Nat.Primes) :
    IsTopologicallyFinitelyGenerated (hG.sylowSubgroup p) := by
  let proj : G →* hG.sylowSubgroup p :=
    (Pi.evalMonoidHom (fun q : Nat.Primes ↦ hG.sylowSubgroup q) p).comp
      hG.sylowProdEquiv.symm.toMulEquiv.toMonoidHom
  have hproj_cont : Continuous proj :=
    (continuous_apply p).comp hG.sylowProdEquiv.symm.continuous
  have hproj_surj : Function.Surjective proj :=
    (Function.surjective_eval p).comp hG.sylowProdEquiv.symm.surjective
  exact hfg.of_surjective hproj_cont hproj_surj

/-- A profinite group is pronilpotent if and only if it is topologically isomorphic to a
Cartesian product of pro-`p` profinite groups over `Nat.Primes`. -/
theorem isPronilpotent_iff_continuousMulEquiv_pi_isProP :
    IsPronilpotent G ↔
      ∃ (P : Nat.Primes → Type u) (_ : ∀ p, Group (P p)) (_ : ∀ p, TopologicalSpace (P p))
        (_ : ∀ p, IsTopologicalGroup (P p)) (_ : ∀ p, CompactSpace (P p))
        (_ : ∀ p, TotallyDisconnectedSpace (P p)),
        (∀ p : Nat.Primes, IsProP (p : ℕ) (P p)) ∧ Nonempty ((∀ p : Nat.Primes, P p) ≃ₜ* G) := by
  constructor
  · intro hG
    refine ⟨fun p ↦ hG.sylowSubgroup p, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, fun p ↦ inferInstance, fun p ↦ inferInstance,
      fun p ↦ hG.isProP_sylowSubgroup p, ⟨hG.sylowProdEquiv⟩⟩
  · rintro ⟨P, _, _, _, _, _, hP, ⟨e⟩⟩
    have hpi : IsPronilpotent (∀ p : Nat.Primes, P p) :=
      IsPronilpotent.pi fun p ↦ by
        have _ : Fact (p : ℕ).Prime := ⟨p.2⟩
        exact (hP p).isPronilpotent
    exact hpi.of_continuousMulEquiv e

end SylowStructure

end ProfiniteGrp

/-! ### 3. Topological Noetherianity of Nilpotent and Virtually Nilpotent Profinite Groups -/

namespace ProfiniteGrp

section NilpotentCharacterization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Nilpotent topologically finitely generated characterization**: a nilpotent, topologically
finitely generated profinite group is topologically Noetherian if and only if its prime spectrum
`primeSpectrum (profiniteOrder G)` is finite. -/
theorem isTopologicallyNoetherian_iff_finite_primeSpectrum_of_isNilpotent
    [Group.IsNilpotent G] (hfg : IsTopologicallyFinitelyGenerated G) :
    IsTopologicallyNoetherian G ↔
      (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)).Finite := by
  have hpro : IsPronilpotent G := IsPronilpotent.of_isNilpotent G
  constructor
  · intro hnoeth
    have hpi_noeth : IsTopologicallyNoetherian
        (∀ p : PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G),
          hpro.sylowSubgroup p.1) :=
      IsTopologicallyNoetherian.of_continuousMulEquiv hpro.sylowSpectrumProdEquiv.symm hnoeth
    have hnt : ∀ p : PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G),
        Nontrivial (hpro.sylowSubgroup p.1) := fun p ↦
      (hpro.nontrivial_sylowSubgroup_iff p.1).mpr p.2
    by_contra hinf
    have _ : Infinite (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)) :=
      Set.infinite_coe_iff.mpr hinf
    exact not_isTopologicallyNoetherian_pi_of_infinite hpi_noeth
  · intro hfin
    have _ : Finite (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)) :=
      hfin.to_subtype
    have hfactors : ∀ p : PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G),
        IsTopologicallyNoetherian (hpro.sylowSubgroup p.1) := fun p ↦ by
      have _ : Fact (p.1 : ℕ).Prime := ⟨p.1.2⟩
      have _ : Group.IsNilpotent (hpro.sylowSubgroup p.1) := Subgroup.isNilpotent _
      exact (hpro.isProP_sylowSubgroup p.1).isTopologicallyNoetherian_of_isNilpotent
        (hpro.isTopologicallyFinitelyGenerated_sylowSubgroup hfg p.1)
    exact IsTopologicallyNoetherian.of_continuousMulEquiv hpro.sylowSpectrumProdEquiv
      (IsTopologicallyNoetherian.pi hfactors)

/-- **Profinite completions of finitely generated nilpotent groups**: if `Γ` is finitely generated
and nilpotent and `φ : Γ →* G` has dense range into a profinite group `G`, then `G` is
topologically Noetherian if and only if `primeSpectrum (profiniteOrder G)` is finite. -/
theorem isTopologicallyNoetherian_iff_finite_primeSpectrum_of_denseRange
    {Γ : Type*} [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] (φ : Γ →* G)
    (hφ : DenseRange φ) :
    IsTopologicallyNoetherian G ↔
      (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)).Finite := by
  have _ : Group.IsNilpotent G := hφ.isNilpotent φ
  have hfg : IsTopologicallyFinitelyGenerated G := hφ.isTopologicallyFinitelyGenerated φ
  exact isTopologicallyNoetherian_iff_finite_primeSpectrum_of_isNilpotent hfg

/-- **Virtually nilpotent topologically finitely generated profinite groups**: if `G` is
topologically finitely generated and possesses an open nilpotent subgroup `U`, then `G` is
topologically Noetherian if and only if `primeSpectrum (profiniteOrder G)` is finite. -/
theorem isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent
    (hfg : IsTopologicallyFinitelyGenerated G) (U : OpenSubgroup G)
    [Group.IsNilpotent U.toSubgroup] :
    IsTopologicallyNoetherian G ↔
      (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)).Finite := by
  have hU_fg : IsTopologicallyFinitelyGenerated U.toSubgroup := hfg.of_openSubgroup U
  have _ : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  have hU_iff : IsTopologicallyNoetherian U.toSubgroup ↔
      (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder U.toSubgroup)).Finite :=
    isTopologicallyNoetherian_iff_finite_primeSpectrum_of_isNilpotent hU_fg
  have hnoeth_iff : IsTopologicallyNoetherian G ↔ IsTopologicallyNoetherian U.toSubgroup :=
    IsTopologicallyNoetherian.iff_openSubgroup U
  have _ : U.toSubgroup.FiniteIndex :=
    @Subgroup.finiteIndex_of_finite_quotient G _ U.toSubgroup
      (Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen)
  have hidx_pos : 0 < U.toSubgroup.index := Subgroup.index_pos
  have hord : profiniteOrder G =
      profiniteOrder U.toSubgroup * Supernatural.ofNat ⟨U.toSubgroup.index, hidx_pos⟩ := by
    rw [U.toSubgroup.profiniteOrder_eq_mul_profiniteIndex, U.profiniteIndex_eq_ofNat_index]
  have hspec : PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G) =
      PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder U.toSubgroup) ∪
        PaperLib.NumberTheory.Supernatural.primeSpectrum
          (Supernatural.ofNat ⟨U.toSubgroup.index, hidx_pos⟩) := by
    rw [hord, PaperLib.NumberTheory.Supernatural.primeSpectrum_mul]
  have hfin_iff : (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)).Finite ↔
      (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder U.toSubgroup)).Finite := by
    rw [hspec]
    exact ⟨fun h ↦ h.subset Set.subset_union_left,
      fun h ↦ h.union (PaperLib.NumberTheory.Supernatural.finite_primeSpectrum_ofNat _)⟩
  exact hnoeth_iff.trans (hU_iff.trans hfin_iff.symm)

/-- **Profinite completions of virtually nilpotent groups**: if `Γ` contains a finite-index
finitely generated nilpotent subgroup `Γ₀` and `φ : Γ →* G` has dense range into a profinite group
`G`, then `G` is topologically Noetherian if and only if `primeSpectrum (profiniteOrder G)` is
finite. -/
theorem isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent_dense
    {Γ : Type*} [Group Γ] (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex] [Group.FG Γ₀]
    [Group.IsNilpotent Γ₀] (φ : Γ →* G) (hφ : DenseRange φ) :
    IsTopologicallyNoetherian G ↔
      (PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder G)).Finite := by
  let H : Subgroup G := (Γ₀.map φ).topologicalClosure
  have hH_closed : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  have _ : CompactSpace H := isCompact_iff_compactSpace.mp hH_closed.isCompact
  have hH_fin_idx : H.FiniteIndex := by
    have _ : Finite (Γ ⧸ Γ₀) := Subgroup.finite_quotient_of_finiteIndex
    let cover : Set G := ⋃ q : Γ ⧸ Γ₀, (fun g : G ↦ φ q.out * g) '' (H : Set G)
    have hcover_closed : IsClosed cover := by
      refine isClosed_iUnion_of_finite fun q ↦ ?_
      have hhomeo : IsClosed (((Homeomorph.mulLeft (φ q.out)) '' (H : Set G))) :=
        (Homeomorph.mulLeft (φ q.out)).isClosedMap _ hH_closed
      simpa using hhomeo
    have hrange_sub : Set.range φ ⊆ cover := by
      rintro _ ⟨γ, rfl⟩
      refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk γ, ?_⟩
      have hmem : (QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ ∈ Γ₀ :=
        QuotientGroup.eq.mp (Quotient.out_eq _)
      have himg : φ ((QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ) ∈ H :=
        Subgroup.le_topologicalClosure _ (Subgroup.mem_map_of_mem φ hmem)
      refine ⟨φ ((QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ), himg, ?_⟩
      dsimp only
      rw [map_mul, map_inv, mul_inv_cancel_left]
    have huniv : Set.univ ⊆ cover :=
      hφ.closure_eq ▸ closure_minimal hrange_sub hcover_closed
    let ψ : Γ ⧸ Γ₀ → G ⧸ H := fun q ↦ QuotientGroup.mk (φ q.out)
    have hψ_surj : Function.Surjective ψ := fun y ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (huniv (Set.mem_univ g))
      obtain ⟨h, hh, hgh⟩ := hq
      refine ⟨q, ?_⟩
      simp only [ψ]
      rw [QuotientGroup.eq]
      have hinv : (φ q.out)⁻¹ * g = h := by
        rw [← hgh, inv_mul_cancel_left]
      exact hinv ▸ hh
    have _ : Finite (G ⧸ H) := Finite.of_surjective ψ hψ_surj
    exact Subgroup.finiteIndex_of_finite_quotient
  let U : OpenSubgroup G := ⟨H, Subgroup.isOpen_of_isClosed_of_finiteIndex H hH_closed⟩
  let φ₀ : Γ₀ →* U.toSubgroup :=
    (φ.comp Γ₀.subtype).codRestrict U.toSubgroup fun x ↦
      Subgroup.le_topologicalClosure _ (Subgroup.mem_map_of_mem φ x.2)
  have hφ₀_dense : DenseRange φ₀ := by
    rw [DenseRange]
    have hpre : Set.range φ₀ = (Subtype.val : U.toSubgroup → G) ⁻¹' (Γ₀.map φ : Set G) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact Subgroup.mem_map_of_mem φ x.2
      · intro hy
        obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    rw [hpre]
    exact (Subgroup.dense_preimage_val_iff_le_topologicalClosure
      (Subgroup.le_topologicalClosure _)).mpr le_rfl
  have _ : Group.IsNilpotent U.toSubgroup := hφ₀_dense.isNilpotent φ₀
  have _ : Group.FG Γ := by
    classical
    obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG Γ₀)
    have _ : Finite (Γ ⧸ Γ₀) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (Γ ⧸ Γ₀) := Fintype.ofFinite (Γ ⧸ Γ₀)
    let T : Finset Γ := S.image Subtype.val ∪ (Finset.univ : Finset (Γ ⧸ Γ₀)).image Quotient.out
    refine Group.fg_iff'.mpr ⟨T.card, T, rfl, ?_⟩
    rw [eq_top_iff]
    intro γ _
    have hq_mem : (QuotientGroup.mk γ : Γ ⧸ Γ₀).out ∈ Subgroup.closure (T : Set Γ) :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    have hquot_mem : (QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ ∈ Γ₀ :=
      QuotientGroup.eq.mp (Quotient.out_eq _)
    have hcl_sub : Subgroup.closure (S.image Subtype.val : Set Γ) = Γ₀ := by
      have himg : (S.image Subtype.val : Set Γ) = ⇑Γ₀.subtype '' (S : Set Γ₀) := by
        rw [Finset.coe_image]
        rfl
      rw [himg, ← MonoidHom.map_closure Γ₀.subtype (S : Set Γ₀), hS, Subgroup.map_top,
        Subgroup.range_subtype]
    have hmem_cl : (QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ ∈ Subgroup.closure (T : Set Γ) := by
      have h1 : (QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ ∈
          Subgroup.closure (S.image Subtype.val : Set Γ) := hcl_sub.symm ▸ hquot_mem
      exact Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left) h1
    have hmul : (QuotientGroup.mk γ : Γ ⧸ Γ₀).out *
        ((QuotientGroup.mk γ : Γ ⧸ Γ₀).out⁻¹ * γ) ∈ Subgroup.closure (T : Set Γ) :=
      (Subgroup.closure (T : Set Γ)).mul_mem hq_mem hmem_cl
    simpa [mul_assoc] using hmul
  have hfg : IsTopologicallyFinitelyGenerated G := hφ.isTopologicallyFinitelyGenerated φ
  exact isTopologicallyNoetherian_iff_finite_primeSpectrum_of_virtuallyNilpotent hfg U

end NilpotentCharacterization

end ProfiniteGrp

/-! ### 4. Non-Abelian Nilpotent Witness: $p$-Adic Heisenberg Group -/

namespace ProfiniteGrp

section HeisenbergWitness

open HeisenbergGroup

/-- **Non-abelian intended-domain witness**: for any prime `p`, the $p$-adic Heisenberg group
`HeisenbergGroup ℤ_[p]` is non-abelian, nilpotent of class two, pro-`p`, topologically
finitely generated, and topologically Noetherian, with prime spectrum `{⟨p, Fact.out⟩}`. -/
theorem isTopologicallyNoetherian_heisenberg_padicInt (p : ℕ) [hp : Fact p.Prime] :
    (∃ a b : HeisenbergGroup ℤ_[p], a * b ≠ b * a) ∧
      Group.IsNilpotent (HeisenbergGroup ℤ_[p]) ∧
      IsProP p (HeisenbergGroup ℤ_[p]) ∧
      IsTopologicallyFinitelyGenerated (HeisenbergGroup ℤ_[p]) ∧
      IsTopologicallyNoetherian (HeisenbergGroup ℤ_[p]) ∧
      PaperLib.NumberTheory.Supernatural.primeSpectrum (profiniteOrder (HeisenbergGroup ℤ_[p])) =
        {⟨p, hp.out⟩} := by
  have hproP : IsProP p (HeisenbergGroup ℤ_[p]) := isProP_padicInt p
  have hnilp : Group.IsNilpotent (HeisenbergGroup ℤ_[p]) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨2, ?_⟩
    rw [← le_bot_iff, ← closedLowerCentralSeries_two_eq_bot (R := ℤ_[p]),
      closedLowerCentralSeries_eq_topologicalClosure]
    exact Subgroup.le_topologicalClosure _
  let a : HeisenbergGroup ℤ_[p] := ⟨1, 0, 0⟩
  let b : HeisenbergGroup ℤ_[p] := ⟨0, 1, 0⟩
  have hcomm_ne : a * b ≠ b * a := by
    intro h
    have hz := congrArg HeisenbergGroup.z h
    simp only [mul_z, a, b, add_zero, zero_add, mul_one, mul_zero] at hz
    exact one_ne_zero hz
  have hfg : IsTopologicallyFinitelyGenerated (HeisenbergGroup ℤ_[p]) := by
    let S : Set (HeisenbergGroup ℤ_[p]) := {a, b}
    have hSfin : S.Finite := (Set.finite_singleton b).insert a
    refine hSfin.isTopologicallyFinitelyGenerated ?_
    rw [← Subgroup.dense_iff_topologicalClosure_eq_top]
    let c : HeisenbergGroup ℤ_[p] := ⟨0, 0, 1⟩
    have ha_mem : a ∈ Subgroup.closure S := Subgroup.subset_closure (Set.mem_insert _ _)
    have hb_mem : b ∈ Subgroup.closure S := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have hc_mem : c ∈ Subgroup.closure S := by
      have hcab : a * b * a⁻¹ * b⁻¹ = c := by
        rw [← commutatorElement_def, commutatorElement_eq]
        simp [a, b, c]
      rw [← hcab]
      exact (Subgroup.closure S).mul_mem
        ((Subgroup.closure S).mul_mem ((Subgroup.closure S).mul_mem ha_mem hb_mem)
          ((Subgroup.closure S).inv_mem ha_mem))
        ((Subgroup.closure S).inv_mem hb_mem)
    have hnat_mem : ∀ x y z : ℕ, (⟨(x : ℤ_[p]), (y : ℤ_[p]), (z : ℤ_[p])⟩ :
        HeisenbergGroup ℤ_[p]) ∈ Subgroup.closure S := fun x y z ↦ by
      have hax : a ^ x = ⟨(x : ℤ_[p]), 0, 0⟩ := by
        induction x with
        | zero => ext <;> simp
        | succ n ih => rw [pow_succ, ih]; ext <;> simp [a]
      have hby : b ^ y = ⟨0, (y : ℤ_[p]), 0⟩ := by
        induction y with
        | zero => ext <;> simp
        | succ n ih => rw [pow_succ, ih]; ext <;> simp [b]
      have hcz : c ^ z = ⟨0, 0, (z : ℤ_[p])⟩ := by
        induction z with
        | zero => ext <;> simp
        | succ n ih => rw [pow_succ, ih]; ext <;> simp [c]
      have hprod : c ^ z * b ^ y * a ^ x = ⟨(x : ℤ_[p]), (y : ℤ_[p]), (z : ℤ_[p])⟩ := by
        rw [hax, hby, hcz]
        ext <;> simp
      rw [← hprod]
      exact (Subgroup.closure S).mul_mem
        ((Subgroup.closure S).mul_mem ((Subgroup.closure S).pow_mem hc_mem z)
          ((Subgroup.closure S).pow_mem hb_mem y))
        ((Subgroup.closure S).pow_mem ha_mem x)
    have hnat_dense : DenseRange (fun t : ℕ × ℕ × ℕ ↦
        (⟨(t.1 : ℤ_[p]), (t.2.1 : ℤ_[p]), (t.2.2 : ℤ_[p])⟩ : HeisenbergGroup ℤ_[p])) := by
      have hd1 : DenseRange (Nat.cast : ℕ → ℤ_[p]) := PadicInt.denseRange_natCast
      have hprod_dense : DenseRange (fun t : ℕ × ℕ × ℕ ↦
          ((t.1 : ℤ_[p]), (t.2.1 : ℤ_[p]), (t.2.2 : ℤ_[p]))) :=
        hd1.prodMap (hd1.prodMap hd1)
      have hhomeo := (homeomorphProd (R := ℤ_[p])).symm.surjective.denseRange.comp hprod_dense
        (homeomorphProd (R := ℤ_[p])).symm.continuous
      have hfun : ((homeomorphProd (R := ℤ_[p])).symm ∘ fun t : ℕ × ℕ × ℕ ↦
          ((t.1 : ℤ_[p]), (t.2.1 : ℤ_[p]), (t.2.2 : ℤ_[p]))) =
          fun t : ℕ × ℕ × ℕ ↦
            (⟨(t.1 : ℤ_[p]), (t.2.1 : ℤ_[p]), (t.2.2 : ℤ_[p])⟩ : HeisenbergGroup ℤ_[p]) := by
        funext t
        exact homeomorphProd_symm_apply _
      rwa [hfun] at hhomeo
    refine Dense.mono ?_ hnat_dense
    rintro _ ⟨⟨x, y, z⟩, rfl⟩
    exact hnat_mem x y z
  have hnoeth : IsTopologicallyNoetherian (HeisenbergGroup ℤ_[p]) :=
    hproP.isTopologicallyNoetherian_of_isNilpotent hfg
  let p₀ : Nat.Primes := ⟨p, hp.out⟩
  have hspec :
      PaperLib.NumberTheory.Supernatural.primeSpectrum
        (profiniteOrder (HeisenbergGroup ℤ_[p])) = {p₀} := by
    ext q
    change profiniteOrder (HeisenbergGroup ℤ_[p]) q ≠ 0 ↔ q = p₀
    constructor
    · intro hq
      by_contra hne
      have hzero : profiniteOrder (HeisenbergGroup ℤ_[p]) q = 0 :=
        isProP_iff_profiniteOrder_apply_eq_zero.mp hproP q (fun h ↦ hne (Subtype.ext h))
      exact hq hzero
    · rintro rfl
      let qmap : HeisenbergGroup ℤ_[p] →* Multiplicative ℤ_[p] :=
        { toFun := fun g ↦ Multiplicative.ofAdd g.x
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hq_cont : Continuous qmap := continuous_ofAdd.comp continuous_x
      have hq_surj : Function.Surjective qmap := fun u ↦ ⟨⟨u.toAdd, 0, 0⟩, rfl⟩
      have hord_le := Supernatural.le_iff.mp
        (profiniteOrder_le_of_surjective qmap hq_cont hq_surj) p₀
      rw [profiniteOrder_multiplicative_padicInt] at hord_le
      have htop : Supernatural.primePower p₀ ⊤ p₀ = ⊤ := Supernatural.primePower_apply_self p₀ ⊤
      have heq_p₀ : (⟨p, hp.out⟩ : Nat.Primes) = p₀ := rfl
      rw [heq_p₀, htop] at hord_le
      intro hzero
      rw [hzero] at hord_le
      simp at hord_le
  exact ⟨⟨a, b, hcomm_ne⟩, hnilp, hproP, hfg, hnoeth, hspec⟩

end HeisenbergWitness

end ProfiniteGrp
