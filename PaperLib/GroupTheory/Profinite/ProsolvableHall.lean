/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import PaperLib.GroupTheory.Profinite.Prosolvable
public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.Topology.Algebra.Group.Profinite.Limit

import Mathlib.Topology.Separation.Connected
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Prosolvable Groups, Profinite Hall $\pi$-Subgroups, and Bolker–Hall Theorems

This module develops the Bolker–Hall theory of Hall $\pi$-subgroups in prosolvable profinite
groups under standard Lean axioms, building on the definitions in
`PaperLib.GroupTheory.Profinite.Prosolvable`:

1. **Prosolvable and pro-$\pi$ topological groups**: closure under continuous surjective images,
   quotients, topological group isomorphisms, subgroups, and binary and arbitrary Cartesian
   products.
2. **Profinite Hall $\pi$-subgroups**: invariance under topological group isomorphisms,
   conjugation, and continuous surjections, discrete equivalence, and construction from compatible
   inverse families via `TauCeti.limitSubgroup`.
3. **Bolker–Hall theorems for prosolvable profinite groups**: existence, containment of every
   pro-$\pi$ subgroup in a conjugate, maximality, and conjugacy.
4. **Nontrivial infinite witness**: the infinite non-abelian prosolvable profinite group
   $\mathbb{N} \to S_3$ with profinite Hall $\{2\}$- and $\{3\}$-subgroups.

## References

* E. D. Bolker, *Inverse limits of solvable groups*, Proc. Amer. Math. Soc. 14 (1963), 147–152.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer (2010), Section 2.3.
-/

public section

open scoped Pointwise

namespace ProfiniteGrp

universe u v

/-! ### 1. Prosolvable topological groups -/

/-- Every solvable topological group is prosolvable. -/
theorem IsProSolvable.of_isSolvable (G : Type*) [Group G] [TopologicalSpace G]
    [Group.IsSolvable G] : IsProSolvable G :=
  (isProSolvable_iff G).mpr fun _ ↦ inferInstance

/-- On a discrete topological group, prosolvability is equivalent to solvability. -/
theorem isProSolvable_iff_isSolvable_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsProSolvable G ↔ Group.IsSolvable G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsProSolvable.of_isSolvable G⟩
  let botON : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
  have _ : Group.IsSolvable (G ⧸ botON.toSubgroup) := (isProSolvable_iff G).mp h botON
  exact Group.isSolvable_of_surjective (f := (QuotientGroup.quotientBot (G := G)).toMonoidHom)
    (QuotientGroup.quotientBot (G := G)).surjective

/-- Every topological group whose open-normal quotients are nilpotent (i.e., every pronilpotent
group) is prosolvable. -/
theorem IsProSolvable.of_forall_isNilpotent {G : Type*} [Group G] [TopologicalSpace G]
    (hG : ∀ U : OpenNormalSubgroup G, Group.IsNilpotent (G ⧸ U.toSubgroup)) :
    IsProSolvable G :=
  (isProSolvable_iff G).mpr fun U ↦ by
    have _ : Group.IsNilpotent (G ⧸ U.toSubgroup) := hG U
    infer_instance

namespace IsProSolvable

/-- A continuous surjective homomorphic image of a prosolvable topological group is prosolvable. -/
theorem of_surjective {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsProSolvable G) (f : G →* H) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : IsProSolvable H := by
  rw [isProSolvable_iff]; intro U
  let V := OpenNormalSubgroup.comap U f hf_cont
  have hle : V.toSubgroup ≤ U.toSubgroup.comap f := le_rfl
  have _ : Group.IsSolvable (G ⧸ V.toSubgroup) := (isProSolvable_iff G).mp hG V
  exact Group.isSolvable_of_surjective
    (f := QuotientGroup.map V.toSubgroup U.toSubgroup f hle)
    (QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f
      ((QuotientGroup.mk'_surjective U.toSubgroup).comp hf_surj) hle)

/-- Every quotient of a prosolvable group by a normal subgroup is prosolvable. -/
theorem quotient {G : Type*} [Group G] [TopologicalSpace G] (hG : IsProSolvable G)
    (N : Subgroup G) [N.Normal] : IsProSolvable (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- Transfer of prosolvability along a topological group isomorphism. -/
theorem of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (hG : IsProSolvable G) : IsProSolvable H :=
  hG.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

/-- Any subgroup of a profinite prosolvable group is prosolvable in the subspace topology. -/
theorem subgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG : IsProSolvable G) (H : Subgroup G) :
    IsProSolvable H := by
  rw [isProSolvable_iff]; intro V
  obtain ⟨U, hUV⟩ := Subgroup.exists_openNormalSubgroup_comap_le H V
  let f : H →* G ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp H.subtype
  have _ : Group.IsSolvable (G ⧸ U.toSubgroup) := (isProSolvable_iff G).mp hG U
  have _ : Group.IsSolvable f.range := inferInstance
  have hker : f.ker = U.toSubgroup.comap H.subtype := by
    ext x
    simp [f, Subgroup.mem_subgroupOf]
  let e := ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange f)).symm
  have _ : Group.IsSolvable (H ⧸ U.toSubgroup.comap H.subtype) :=
    Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact Group.isSolvable_of_surjective (f := TauCeti.QuotientGroup.mapOfLE hUV)
    (TauCeti.QuotientGroup.mapOfLE_surjective hUV)

private theorem exists_prod_openNormalSubgroup_le {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (U : OpenNormalSubgroup (G × H)) :
    ∃ (V : OpenNormalSubgroup G) (W : OpenNormalSubgroup H),
      V.toSubgroup.prod W.toSubgroup ≤ U.toSubgroup := by
  let V := OpenNormalSubgroup.comap U (ContinuousMonoidHom.inl G H).toMonoidHom
    (ContinuousMonoidHom.inl G H).continuous
  let W := OpenNormalSubgroup.comap U (ContinuousMonoidHom.inr G H).toMonoidHom
    (ContinuousMonoidHom.inr G H).continuous
  exact ⟨V, W, Subgroup.prod_le_iff.mpr
    ⟨Subgroup.map_le_iff_le_comap.mpr fun g hg ↦ by simpa [V] using hg,
     Subgroup.map_le_iff_le_comap.mpr fun h hh ↦ by simpa [W] using hh⟩⟩

private theorem exists_pi_openNormalSubgroup_ker_le {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] (U : OpenNormalSubgroup (∀ i, G i)) :
    ∃ (I : Finset ι) (V : ∀ i, OpenNormalSubgroup (G i)),
      (MonoidHom.pi fun i : I ↦ (QuotientGroup.mk' (V i).toSubgroup).comp
        (Pi.evalMonoidHom G i)).ker ≤ U.toSubgroup := by
  classical
  obtain ⟨I, s, hs, hsU⟩ := isOpen_pi_iff.mp U.toOpenSubgroup.isOpen 1 U.toSubgroup.one_mem
  let V i := OpenNormalSubgroup.comap U (MonoidHom.mulSingle G i) (continuous_mulSingle i)
  refine ⟨I, V, fun x hx ↦ ?_⟩
  have hxV : ∀ i ∈ I, Pi.mulSingle i (x i) ∈ U.toSubgroup := fun i hi ↦ by
    have hxi : (x i : G i ⧸ (V i).toSubgroup) = 1 := by
      simpa using congrFun (MonoidHom.mem_ker.mp hx) ⟨i, hi⟩
    exact OpenNormalSubgroup.mem_comap.mp ((QuotientGroup.eq_one_iff (x i)).mp hxi)
  have hsplit : x = (fun i ↦ if i ∈ I then x i else 1) * fun i ↦ if i ∈ I then 1 else x i := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]
  rw [hsplit]
  exact mul_mem (Submonoid.pi_mem_of_mulSingle_mem_aux I _ (fun i hi ↦ by simp [hi])
      fun i hi ↦ by simpa [hi] using hxV i hi)
    (hsU fun i hi ↦ by simpa [Finset.mem_coe.mp hi] using (hs i (Finset.mem_coe.mp hi)).2)

/-- Binary product of prosolvable topological groups is prosolvable. -/
theorem prod {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : IsProSolvable G) (hH : IsProSolvable H) : IsProSolvable (G × H) := by
  rw [isProSolvable_iff]; intro U
  obtain ⟨V, W, hVW⟩ := exists_prod_openNormalSubgroup_le U
  have _ : Group.IsSolvable (G ⧸ V.toSubgroup) := (isProSolvable_iff G).mp hG V
  have _ : Group.IsSolvable (H ⧸ W.toSubgroup) := (isProSolvable_iff H).mp hH W
  let e := (QuotientGroup.prodMulEquiv V.toSubgroup W.toSubgroup).symm
  have _ : Group.IsSolvable ((G × H) ⧸ (V.toSubgroup.prod W.toSubgroup)) :=
    Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact Group.isSolvable_of_surjective (f := TauCeti.QuotientGroup.mapOfLE hVW)
    (TauCeti.QuotientGroup.mapOfLE_surjective hVW)

private theorem isSolvable_pi_of_finite {ι : Type u} [Finite ι] {K : ι → Type v}
    [∀ i, Group (K i)] [∀ i, Group.IsSolvable (K i)] : Group.IsSolvable (∀ i, K i) := by
  have key : ∀ (n : ℕ) (L : Fin n → Type v) [∀ i, Group (L i)] [∀ i, Group.IsSolvable (L i)],
      Group.IsSolvable (∀ i, L i) := by
    intro n
    induction n with
    | zero => intro L _ _; infer_instance
    | succ n ih =>
      intro L _ _
      have _ : Group.IsSolvable (∀ i : Fin n, L i.succ) := ih (fun i ↦ L i.succ)
      let e : (L 0 × ∀ i : Fin n, L i.succ) ≃* (∀ i, L i) :=
        { toEquiv := Fin.consEquiv L
          map_mul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
      exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have _ : Group.IsSolvable (∀ j : Fin n, K (e.symm j)) := key n (fun j ↦ K (e.symm j))
  let f : (∀ i, K i) →* ∀ j : Fin n, K (e.symm j) :=
    MonoidHom.pi fun j ↦ Pi.evalMonoidHom K (e.symm j)
  have hf_inj : Function.Injective f := fun a b hab ↦ funext fun i ↦ by
    have h : a (e.symm (e i)) = b (e.symm (e i)) := congrFun hab (e i)
    revert h; generalize hj : e.symm (e i) = j; rw [e.symm_apply_apply] at hj; subst hj; exact id
  have _ : Group.IsSolvable f.range := inferInstance
  let e' : (∀ i, K i) ≃* f.range :=
    MulEquiv.ofBijective f.rangeRestrict
      ⟨fun a b h ↦ hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact Group.isSolvable_of_surjective (f := e'.symm.toMonoidHom) e'.symm.surjective

/-- Arbitrary Cartesian products of prosolvable topological groups are prosolvable. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hG : ∀ i, IsProSolvable (G i)) : IsProSolvable (∀ i, G i) := by
  rw [isProSolvable_iff]; intro U
  obtain ⟨I, V, hfU⟩ := exists_pi_openNormalSubgroup_ker_le U
  let f : (∀ i, G i) →* ∀ i : I, G i ⧸ (V i).toSubgroup :=
    MonoidHom.pi fun i ↦ (QuotientGroup.mk' (V i).toSubgroup).comp (Pi.evalMonoidHom G i)
  have _ (i : I) : Group.IsSolvable (G i ⧸ (V i).toSubgroup) :=
    (isProSolvable_iff (G i)).mp (hG i) (V i)
  have _ : Group.IsSolvable (∀ i : I, G i ⧸ (V i).toSubgroup) := isSolvable_pi_of_finite
  have _ : Group.IsSolvable f.range := inferInstance
  let e := (QuotientGroup.quotientKerEquivRange f).symm
  have _ : Group.IsSolvable ((∀ i, G i) ⧸ f.ker) :=
    Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact Group.isSolvable_of_surjective (f := TauCeti.QuotientGroup.mapOfLE hfU)
    (TauCeti.QuotientGroup.mapOfLE_surjective hfU)

end IsProSolvable

/-- Prosolvability is invariant under topological group isomorphisms. -/
theorem isProSolvable_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : IsProSolvable G ↔ IsProSolvable H :=
  ⟨fun hG ↦ hG.of_continuousMulEquiv e, fun hH ↦ hH.of_continuousMulEquiv e.symm⟩

/-! ### 2. Pro-$\pi$ topological groups -/

/-- Every abstract $\pi$-group is pro-$\pi$ for any topology. -/
theorem IsProPi.of_isPiGroup {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsPiGroup π G) : IsProPi π G :=
  (isProPi_iff π G).mpr fun U ↦ hG.to_quotient U.toSubgroup

/-- On a discrete topological group, being pro-$\pi$ is equivalent to being a $\pi$-group. -/
theorem isProPi_iff_isPiGroup_of_discrete {π : Set ℕ} (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsProPi π G ↔ IsPiGroup π G := by
  refine ⟨fun h ↦ ?_, IsProPi.of_isPiGroup⟩
  let botON : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
  exact ((isProPi_iff π G).mp h botON).of_equiv (QuotientGroup.quotientBot (G := G))

namespace IsProPi

/-- Monotonicity of `IsProPi` in the prime set $\pi$. -/
theorem mono {π σ : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] (hπσ : π ⊆ σ)
    (hG : IsProPi π G) : IsProPi σ G :=
  (isProPi_iff σ G).mpr fun U ↦ ((isProPi_iff π G).mp hG U).mono hπσ

/-- A continuous surjective homomorphic image of a pro-$\pi$ group is pro-$\pi$. -/
theorem of_surjective {π : Set ℕ} {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsProPi π G) (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsProPi π H := by
  rw [isProPi_iff]; intro U
  let V := OpenNormalSubgroup.comap U f hf
  have hle : V.toSubgroup ≤ U.toSubgroup.comap f := le_rfl
  exact ((isProPi_iff π G).mp hG V).of_surjective
    (QuotientGroup.map V.toSubgroup U.toSubgroup f hle)
    (QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f
      ((QuotientGroup.mk'_surjective U.toSubgroup).comp hsurj) hle)

/-- Every quotient of a pro-$\pi$ group by a normal subgroup is pro-$\pi$. -/
theorem quotient {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] (hG : IsProPi π G)
    (N : Subgroup G) [N.Normal] : IsProPi π (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- Transfer of the pro-$\pi$ property along a topological group isomorphism. -/
theorem of_continuousMulEquiv {π : Set ℕ} {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (hG : IsProPi π G) : IsProPi π H :=
  hG.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

/-- The top subgroup of a pro-$\pi$ group is pro-$\pi$. -/
theorem top {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] (hG : IsProPi π G) :
    IsProPi π (⊤ : Subgroup G) :=
  hG.of_surjective (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    (continuous_induced_rng.mpr continuous_id) (Subgroup.topEquiv (G := G)).symm.surjective

/-- The range of a homomorphism from a pro-$\pi$ group with open kernel is a $\pi$-group. -/
theorem isPiGroup_range {π : Set ℕ} {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    (hG : IsProPi π G) (f : G →* H) (hf : IsOpen (f.ker : Set G)) : IsPiGroup π f.range :=
  ((isProPi_iff π G).mp hG ⟨⟨f.ker, hf⟩, inferInstance⟩).of_equiv
    (QuotientGroup.quotientKerEquivRange f)

/-- The image of a pro-$\pi$ subgroup in every quotient by an open normal subgroup is a
$\pi$-group. -/
theorem isPiGroup_map_mk' {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (hH : IsProPi π H) (U : OpenNormalSubgroup G) :
    IsPiGroup π (H.map (QuotientGroup.mk' U.toSubgroup)) := by
  rw [← MonoidHom.domRestrict_range]
  apply hH.isPiGroup_range
  simpa [MonoidHom.ker_domRestrict, Subgroup.coe_subgroupOf] using
    U.isOpen.preimage continuous_subtype_val

/-- Any subgroup of a profinite pro-$\pi$ group is pro-$\pi$ in the subspace topology. -/
theorem subgroup {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (hG : IsProPi π G) (H : Subgroup G) :
    IsProPi π H := by
  rw [isProPi_iff]; intro V
  obtain ⟨U, hUV⟩ := Subgroup.exists_openNormalSubgroup_comap_le H V
  let f : H →* G ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).comp H.subtype
  have hker : f.ker = U.toSubgroup.comap H.subtype := by
    ext x; simp [f, Subgroup.mem_subgroupOf]
  have hq : IsPiGroup π (H ⧸ U.toSubgroup.comap H.subtype) :=
    (((isProPi_iff π G).mp hG U).to_subgroup f.range).of_equiv
      ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivRange f)).symm
  exact hq.of_surjective (TauCeti.QuotientGroup.mapOfLE hUV)
    (TauCeti.QuotientGroup.mapOfLE_surjective hUV)

/-- Binary product of pro-$\pi$ topological groups is pro-$\pi$. -/
theorem prod {π : Set ℕ} {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsProPi π G) (hH : IsProPi π H) :
    IsProPi π (G × H) := by
  rw [isProPi_iff]; intro U
  obtain ⟨V, W, hVW⟩ := IsProSolvable.exists_prod_openNormalSubgroup_le U
  have hProd : IsPiGroup π ((G × H) ⧸ (V.toSubgroup.prod W.toSubgroup)) :=
    ((((isProPi_iff π G).mp hG V).prod ((isProPi_iff π H).mp hH W))).of_equiv
      (QuotientGroup.prodMulEquiv V.toSubgroup W.toSubgroup).symm
  exact hProd.of_surjective (TauCeti.QuotientGroup.mapOfLE hVW)
    (TauCeti.QuotientGroup.mapOfLE_surjective hVW)

/-- Arbitrary Cartesian products of pro-$\pi$ topological groups are pro-$\pi$. -/
theorem pi {π : Set ℕ} {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsProPi π (G i)) : IsProPi π (∀ i, G i) := by
  rw [isProPi_iff]; intro U
  obtain ⟨I, V, hfU⟩ := IsProSolvable.exists_pi_openNormalSubgroup_ker_le U
  let f : (∀ i, G i) →* ∀ i : I, G i ⧸ (V i).toSubgroup :=
    MonoidHom.pi fun i ↦ (QuotientGroup.mk' (V i).toSubgroup).comp (Pi.evalMonoidHom G i)
  have hker : IsPiGroup π ((∀ i, G i) ⧸ f.ker) :=
    (IsPiGroup.pi fun i : I ↦ (isProPi_iff π (G i)).mp (hG i) (V i)).of_injective
      (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  exact hker.of_surjective (TauCeti.QuotientGroup.mapOfLE hfU)
    (TauCeti.QuotientGroup.mapOfLE_surjective hfU)

end IsProPi

/-- A subgroup of a profinite group is pro-$\pi$ if and only if its image in every finite
continuous quotient is a $\pi$-group. -/
theorem isProPi_subgroup_iff_isPiGroup_map_mk' {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) :
    IsProPi π H ↔ ∀ U : OpenNormalSubgroup G,
      IsPiGroup π (H.map (QuotientGroup.mk' U.toSubgroup)) := by
  refine ⟨fun hH U ↦ hH.isPiGroup_map_mk' U, fun himage ↦ (isProPi_iff π H).mpr fun V ↦ ?_⟩
  obtain ⟨U, hUV⟩ := H.exists_openNormalSubgroup_comap_le V
  let f : H →* G ⧸ U.toSubgroup := (QuotientGroup.mk' U.toSubgroup).domRestrict H
  have hfπ : IsPiGroup π f.range := by
    dsimp [f]
    rw [MonoidHom.domRestrict_range]
    exact himage U
  let q : H →* H ⧸ V.toSubgroup := QuotientGroup.mk' V.toSubgroup
  have hker : f.ker ≤ q.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    exact (QuotientGroup.eq_one_iff x).mpr (hUV ((QuotientGroup.eq_one_iff (x : G)).mp hx))
  have hker' : f.rangeRestrict.ker ≤ q.ker := by
    rwa [MonoidHom.ker_rangeRestrict]
  let q' : f.range →* H ⧸ V.toSubgroup :=
    f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨q, hker'⟩
  refine hfπ.of_surjective q' fun z ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup z
  exact ⟨f.rangeRestrict x, by simp [q', q]⟩

/-- The topological closure of a pro-$\pi$ subgroup of a profinite group is pro-$\pi$. -/
theorem IsProPi.topologicalClosure {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {H : Subgroup G}
    (hH : IsProPi π H) : IsProPi π H.topologicalClosure := by
  rw [isProPi_subgroup_iff_isPiGroup_map_mk']
  intro U
  rw [Subgroup.map_topologicalClosure_quotient_eq]
  exact hH.isPiGroup_map_mk' U

/-- The pro-$\pi$ property is invariant under topological group isomorphisms. -/
theorem isProPi_congr {π : Set ℕ} {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : IsProPi π G ↔ IsProPi π H :=
  ⟨fun hG ↦ hG.of_continuousMulEquiv e, fun hH ↦ hH.of_continuousMulEquiv e.symm⟩

/-! ### 3. Profinite Hall $\pi$-subgroups -/

private theorem isHallPiSubgroup_map_of_surjective {π : Set ℕ} {A B : Type*} [Group A] [Group B]
    {H : Subgroup A} (hH : H.IsHallPiSubgroup π) (f : A →* B) (hf : Function.Surjective f) :
    (H.map f).IsHallPiSubgroup π := by
  have hdvd : (H.map f).index ∣ H.index := H.index_map_dvd hf
  refine ⟨hH.isPiGroup.map f, ?_, fun p hp hpπ hpdiv ↦ hH.not_dvd_index hp hpπ (hpdiv.trans hdvd)⟩
  intro h0
  exact hH.index_ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd))

namespace IsProfiniteHallPiSubgroup

private theorem isHallPiSubgroup_map_mk'_of_surjective {π : Set ℕ} {G K : Type*} [Group G]
    [TopologicalSpace G] [Group K] [TopologicalSpace K] {H : Subgroup G}
    (hH : IsProfiniteHallPiSubgroup π H) (f : G →* K) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (U : OpenNormalSubgroup K) :
    ((H.map f).map (QuotientGroup.mk' U.toSubgroup)).IsHallPiSubgroup π := by
  let V := OpenNormalSubgroup.comap U f hf_cont
  have hle : V.toSubgroup ≤ U.toSubgroup.comap f := le_rfl
  let q : G ⧸ V.toSubgroup →* K ⧸ U.toSubgroup :=
    QuotientGroup.map V.toSubgroup U.toSubgroup f hle
  have hq_surj : Function.Surjective q :=
    QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f
      ((QuotientGroup.mk'_surjective U.toSubgroup).comp hf_surj) hle
  have hmap : (H.map (QuotientGroup.mk' V.toSubgroup)).map q =
      (H.map f).map (QuotientGroup.mk' U.toSubgroup) := by
    rw [Subgroup.map_map, Subgroup.map_map]; congr 1
  rw [← hmap]
  exact isHallPiSubgroup_map_of_surjective (hH.to_isHallPiSubgroup V) q hq_surj

/-- The image of a profinite Hall $\pi$-subgroup under a topological group isomorphism is a
profinite Hall $\pi$-subgroup. -/
theorem map_continuousMulEquiv {π : Set ℕ} {G K : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] {H : Subgroup G} (hH : IsProfiniteHallPiSubgroup π H)
    (e : G ≃ₜ* K) : IsProfiniteHallPiSubgroup π (H.map (e : G →* K)) :=
  isProfiniteHallPiSubgroup_iff.mpr
    ⟨by rw [Subgroup.coe_map]; exact e.toHomeomorph.isClosedMap _ hH.isClosed,
     hH.isProPi.of_surjective ((e : G →* K).subgroupMap H)
       (continuous_induced_rng.mpr (e.continuous.comp continuous_subtype_val))
       ((e : G →* K).subgroupMap_surjective H),
     fun U ↦ isHallPiSubgroup_map_mk'_of_surjective hH (e : G →* K) e.continuous e.surjective U⟩

/-- A conjugate of a profinite Hall $\pi$-subgroup (as a `Subgroup.map`) is a profinite Hall
$\pi$-subgroup. -/
theorem map_conj {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H : Subgroup G} (hH : IsProfiniteHallPiSubgroup π H) (g : G) :
    IsProfiniteHallPiSubgroup π (H.map (MulAut.conj g).toMonoidHom) :=
  hH.map_continuousMulEquiv
    { MulAut.conj g with
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := (IsTopologicalGroup.continuous_conj g⁻¹).congr fun x ↦ by
        rw [inv_inv]; exact (MulAut.conj_symm_apply g x).symm }

/-- A conjugate of a profinite Hall $\pi$-subgroup (via pointwise `MulAut.conj` action) is a
profinite Hall $\pi$-subgroup. -/
theorem conj_smul {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H : Subgroup G} (hH : IsProfiniteHallPiSubgroup π H) (g : G) :
    IsProfiniteHallPiSubgroup π (MulAut.conj g • H) :=
  hH.map_conj g

/-- The image of a profinite Hall $\pi$-subgroup under a continuous surjective homomorphism from a
compact group to a Hausdorff group is a profinite Hall $\pi$-subgroup. -/
theorem map_surjective {π : Set ℕ} {G K : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [Group K] [TopologicalSpace K] [T2Space K] {H : Subgroup G}
    (hH : IsProfiniteHallPiSubgroup π H) (f : G →* K) (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) : IsProfiniteHallPiSubgroup π (H.map f) :=
  isProfiniteHallPiSubgroup_iff.mpr
    ⟨by rw [Subgroup.coe_map]; exact (hH.isClosed.isCompact.image hf_cont).isClosed,
     hH.isProPi.of_surjective (f.subgroupMap H)
       (continuous_induced_rng.mpr (hf_cont.comp continuous_subtype_val))
       (f.subgroupMap_surjective H),
     fun U ↦ isHallPiSubgroup_map_mk'_of_surjective hH f hf_cont hf_surj U⟩

/-- The image of a profinite Hall $\pi$-subgroup in a quotient by a closed normal subgroup is a
profinite Hall $\pi$-subgroup. -/
theorem quotient {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} (hH : IsProfiniteHallPiSubgroup π H) (N : Subgroup G)
    [N.Normal] (hN : IsClosed (N : Set G)) :
    IsProfiniteHallPiSubgroup π (H.map (QuotientGroup.mk' N)) := by
  have _ : IsClosed (N : Set G) := hN
  have _ : T2Space (G ⧸ N) := inferInstance
  exact hH.map_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

end IsProfiniteHallPiSubgroup

/-- On a discrete group, profinite Hall $\pi$-subgroups coincide with abstract Hall
$\pi$-subgroups. -/
theorem isProfiniteHallPiSubgroup_iff_of_discrete {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] {H : Subgroup G} :
    IsProfiniteHallPiSubgroup π H ↔ H.IsHallPiSubgroup π := by
  constructor
  · intro hH
    let botON : OpenNormalSubgroup G := ⟨⟨⊥, isOpen_discrete _⟩, Subgroup.normal_bot⟩
    have hbot := (hH.to_isHallPiSubgroup botON).map_mulEquiv (QuotientGroup.quotientBot (G := G))
    have heq : (H.map (QuotientGroup.mk' botON.toSubgroup)).map
        (QuotientGroup.quotientBot (G := G)).toMonoidHom = H := by
      rw [Subgroup.map_map]; convert Subgroup.map_id H; ext x; rfl
    rwa [heq] at hbot
  · intro hH
    exact isProfiniteHallPiSubgroup_iff.mpr ⟨isClosed_discrete _, IsProPi.of_isPiGroup hH.isPiGroup,
      fun U ↦ hH.map_quotient U.toSubgroup⟩

/-- **Profinite Hall $\pi$-subgroups from a compatible family.** A family `S` of Hall
$\pi$-subgroups of the finite continuous quotients of a profinite group, compatible along the
quotient maps `TauCeti.QuotientGroup.mapOfLE`, cuts out a profinite Hall $\pi$-subgroup via
`TauCeti.limitSubgroup`. -/
theorem isProfiniteHallPiSubgroup_limitSubgroup {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (S : ∀ U : OpenNormalSubgroup G, {K : Subgroup (G ⧸ U.toSubgroup) // K.IsHallPiSubgroup π})
    (hS : ∀ ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V),
      (S U).1.map (TauCeti.QuotientGroup.mapOfLE hUV) = (S V).1) :
    IsProfiniteHallPiSubgroup π (TauCeti.limitSubgroup fun U ↦ (S U).1) := by
  have hPmap := TauCeti.map_mk'_limitSubgroup hS
  have hPclosed := TauCeti.isClosed_limitSubgroup fun U ↦ (S U).1
  generalize TauCeti.limitSubgroup (fun U ↦ (S U).1) = P at hPmap hPclosed ⊢
  have hPpro : IsProPi π P := (isProPi_subgroup_iff_isPiGroup_map_mk' P).mpr fun U ↦ by
    rw [hPmap U]; exact (S U).2.isPiGroup
  exact isProfiniteHallPiSubgroup_iff.mpr ⟨hPclosed, hPpro, fun U ↦ by rw [hPmap U]; exact (S U).2⟩

/-- **Profinite Hall $\pi$-subgroups and quotient projections from a compatible family.** A
compatible family `S` of Hall $\pi$-subgroups of the finite continuous quotients of a profinite
group cuts out a profinite Hall $\pi$-subgroup via `TauCeti.limitSubgroup` whose image in each
quotient `G ⧸ U.toSubgroup` equals `(S U).1`. -/
theorem isProfiniteHallPiSubgroup_and_map_mk'_limitSubgroup {π : Set ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (S : ∀ U : OpenNormalSubgroup G, {K : Subgroup (G ⧸ U.toSubgroup) // K.IsHallPiSubgroup π})
    (hS : ∀ ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V),
      (S U).1.map (TauCeti.QuotientGroup.mapOfLE hUV) = (S V).1) :
    IsProfiniteHallPiSubgroup π (TauCeti.limitSubgroup fun U ↦ (S U).1) ∧
      ∀ U : OpenNormalSubgroup G,
        (TauCeti.limitSubgroup fun V ↦ (S V).1).map (QuotientGroup.mk' U.toSubgroup) = (S U).1 :=
  ⟨isProfiniteHallPiSubgroup_limitSubgroup S hS, TauCeti.map_mk'_limitSubgroup hS⟩

/-! ### 4. Bolker–Hall theorems for prosolvable profinite groups -/

section BolkerHall

private theorem nonempty_compatible_openNormal_system {G : Type*} [Group G] [TopologicalSpace G]
    (F : OpenNormalSubgroup G → Type u) [∀ U, Finite (F U)] [∀ U, Nonempty (F U)]
    (map : ∀ {U V : OpenNormalSubgroup G}, U ≤ V → F U → F V)
    (hmap_comp : ∀ {U V W : OpenNormalSubgroup G} (hUV : U ≤ V) (hVW : V ≤ W) (x : F U),
      map hVW (map hUV x) = map (hUV.trans hVW) x) :
    ∃ s : ∀ U : OpenNormalSubgroup G, F U,
      ∀ ⦃U V : OpenNormalSubgroup G⦄ (hUV : U ≤ V), map hUV (s U) = s V := by
  classical
  let _ (U) : TopologicalSpace (F U) := ⊥; have _ (U) : DiscreteTopology (F U) := ⟨rfl⟩
  let T (W : OpenNormalSubgroup G) : Set (∀ U, F U) :=
    {s | ∀ ⦃U V : OpenNormalSubgroup G⦄ (_ : W ≤ U) (hUV : U ≤ V), map hUV (s U) = s V}
  have hT_cl (W) : IsClosed (T W) := by
    rw [show T W = ⋂ (U) (V) (_ : W ≤ U) (hUV : U ≤ V), {s : ∀ U, F U | map hUV (s U) = s V} from
      by ext; simp [T]]
    exact isClosed_iInter fun U ↦ isClosed_iInter fun V ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq
        (continuous_of_discreteTopology.comp (continuous_apply U)) (continuous_apply V)
  have hT_ne (W) : (T W).Nonempty := by
    obtain ⟨x₀⟩ := ‹∀ U, Nonempty (F U)› W
    refine ⟨fun U ↦ if hWU : W ≤ U then map hWU x₀ else Classical.arbitrary _, fun U V hWU hUV ↦ ?_⟩
    dsimp only; rw [dite_eq_left_of_eq_true (eq_true hWU),
      dite_eq_left_of_eq_true (eq_true (hWU.trans hUV))]; exact hmap_comp hWU hUV x₀
  have hT_m {W₁ W₂ : OpenNormalSubgroup G} (h : W₁ ≤ W₂) : T W₁ ⊆ T W₂ :=
    fun _ hs _ _ hW₂U ↦ hs (h.trans hW₂U)
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun U V ↦ ⟨U ⊓ V, hT_m inf_le_left, hT_m inf_le_right⟩) hT_ne (fun W ↦ (hT_cl W).isCompact)
    hT_cl
  exact ⟨s, fun U _ hUV ↦ (Set.mem_iInter.mp hs U) le_rfl hUV⟩

private theorem eq_of_isHallPiSubgroup_le {π : Set ℕ} {Q : Type*} [Group Q] [Finite Q]
    {A B : Subgroup Q} (hA : A.IsHallPiSubgroup π) (hB : IsPiGroup π B) (hAB : A ≤ B) :
    A = B := by
  refine le_antisymm hAB ?_
  have hrel_dvd_idx : A.relIndex B ∣ A.index := Subgroup.relIndex_dvd_index_of_le hAB
  have hrel_dvd_card : A.relIndex B ∣ Nat.card B := by
    rw [Subgroup.relIndex]; exact Subgroup.index_dvd_card (A.subgroupOf B)
  have hrel_one : A.relIndex B = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    exact hA.not_dvd_index hp ((isPiGroup_iff_prime_dvd_card.mp hB) p hp
      (hpdvd.trans hrel_dvd_card)) (hpdvd.trans hrel_dvd_idx)
  have htop : A.subgroupOf B = ⊤ := Subgroup.index_eq_one.mp hrel_one
  exact fun b hb ↦ (htop ▸ Subgroup.mem_top (⟨b, hb⟩ : B) : (⟨b, hb⟩ : B) ∈ A.subgroupOf B)

/-- **Bolker–Hall existence.** Every prosolvable profinite group has a profinite Hall
$\pi$-subgroup for every set of primes $\pi \subseteq \mathbb{N}$. -/
theorem IsProSolvable.exists_isProfiniteHallPiSubgroup {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProSolvable G) (π : Set ℕ) :
    ∃ H : Subgroup G, IsProfiniteHallPiSubgroup π H := by
  let F (U : OpenNormalSubgroup G) := {K : Subgroup (G ⧸ U.toSubgroup) // K.IsHallPiSubgroup π}
  have _ (U : OpenNormalSubgroup G) : Finite (F U) :=
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    Subtype.finite
  have _ (U : OpenNormalSubgroup G) : Nonempty (F U) := by
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    have _ : Group.IsSolvable (G ⧸ U.toSubgroup) := (isProSolvable_iff G).mp hG U
    obtain ⟨K, hK⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G ⧸ U.toSubgroup) π
    exact ⟨⟨K, hK⟩⟩
  let map {U V : OpenNormalSubgroup G} (hUV : U ≤ V) (K : F U) : F V :=
    ⟨K.1.map (TauCeti.QuotientGroup.mapOfLE hUV),
      isHallPiSubgroup_map_of_surjective K.2 _ (TauCeti.QuotientGroup.mapOfLE_surjective _)⟩
  obtain ⟨S, hS⟩ := nonempty_compatible_openNormal_system F map fun hUV hVW K ↦ Subtype.ext <| by
    dsimp [map]; rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp]
  exact ⟨_, isProfiniteHallPiSubgroup_limitSubgroup S fun U V hUV ↦ congrArg Subtype.val (hS hUV)⟩

/-- **Bolker–Hall containment (`Subgroup.map` form).** In a prosolvable profinite group, every
pro-$\pi$ subgroup is contained in a conjugate of any profinite Hall $\pi$-subgroup. -/
theorem IsProSolvable.exists_le_map_conj_of_isProPi {π : Set ℕ} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProSolvable G) {H K : Subgroup G} (hK : IsProPi π K)
    (hH : IsProfiniteHallPiSubgroup π H) :
    ∃ g : G, K ≤ H.map (MulAut.conj g).toMonoidHom := by
  let conjugators (U : OpenNormalSubgroup G) : Set (G ⧸ U.toSubgroup) :=
    {x | K.map (QuotientGroup.mk' U.toSubgroup) ≤
      MulAut.conj x • H.map (QuotientGroup.mk' U.toSubgroup)}
  let t (U : OpenNormalSubgroup G) : Set G := QuotientGroup.mk' U.toSubgroup ⁻¹' conjugators U
  have mem_t {U : OpenNormalSubgroup G} {g : G} : g ∈ t U ↔
      K.map (QuotientGroup.mk' U.toSubgroup) ≤
        (H.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' U.toSubgroup) := by
    simp only [t, conjugators, Set.mem_preimage, Set.mem_ofPred_eq, QuotientGroup.mk'_apply,
      Subgroup.map_map_conj]
    exact Iff.rfl
  have ht_nonempty (U : OpenNormalSubgroup G) : (t U).Nonempty := by
    have _ : Finite (G ⧸ U.toSubgroup) :=
      Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
    have _ : Group.IsSolvable (G ⧸ U.toSubgroup) := (isProSolvable_iff G).mp hG U
    obtain ⟨x, hx⟩ := (hH.to_isHallPiSubgroup U).exists_conj_le_of_isPiGroup
      (hK.isPiGroup_map_mk' U)
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective U.toSubgroup x⁻¹
    refine ⟨g, ?_⟩
    simp only [t, conjugators, Set.mem_preimage, Set.mem_ofPred_eq, hg]
    intro y hy
    have hxy : MulAut.conj x y ∈ H.map (QuotientGroup.mk' U.toSubgroup) :=
      hx (Subgroup.mem_map_of_mem _ hy)
    have hinv : y = MulAut.conj x⁻¹ (MulAut.conj x y) := by simp [MulAut.conj_apply, mul_assoc]
    rw [hinv]
    exact Subgroup.mem_map_of_mem _ hxy
  have ht_closed (U : OpenNormalSubgroup G) : IsClosed (t U) :=
    (isClosed_discrete (conjugators U)).preimage QuotientGroup.continuous_mk
  have ht_mono {U V : OpenNormalSubgroup G} (hVU : V ≤ U) : t V ⊆ t U := by
    intro g hg
    have hVU' : V.toSubgroup ≤ U.toSubgroup := fun _ hx ↦ hVU hx
    have hmap (R : Subgroup G) :
        (R.map (QuotientGroup.mk' V.toSubgroup)).map (TauCeti.QuotientGroup.mapOfLE hVU') =
          R.map (QuotientGroup.mk' U.toSubgroup) := by
      rw [Subgroup.map_map, TauCeti.QuotientGroup.mapOfLE_comp_mk']
    rw [mem_t] at hg ⊢
    rw [← hmap K, ← hmap (H.map (MulAut.conj g).toMonoidHom)]
    exact Subgroup.map_mono hg
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun U V ↦ ⟨U ⊓ V, ht_mono inf_le_left, ht_mono inf_le_right⟩)
    ht_nonempty (fun U ↦ (ht_closed U).isCompact) ht_closed
  refine ⟨g, ?_⟩
  rw [Subgroup.eq_iInf_sup_openNormalSubgroup _ (hH.map_conj g).isClosed]
  refine le_iInf fun U ↦ ?_
  calc K ≤ (K.map (QuotientGroup.mk' U.toSubgroup)).comap (QuotientGroup.mk' U.toSubgroup) :=
        Subgroup.le_comap_map _ _
    _ ≤ ((H.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' U.toSubgroup)).comap
          (QuotientGroup.mk' U.toSubgroup) :=
        Subgroup.comap_mono (mem_t.mp (Set.mem_iInter.mp hg U))
    _ = H.map (MulAut.conj g).toMonoidHom ⊔ U.toSubgroup := by
        rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']

/-- **Bolker–Hall containment (`MulAut.conj` pointwise form).** In a prosolvable profinite group,
every pro-$\pi$ subgroup is contained in a conjugate `MulAut.conj g • H` of any profinite Hall
$\pi$-subgroup `H`. -/
theorem IsProSolvable.exists_le_conj_smul_of_isProPi {π : Set ℕ} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProSolvable G) {H K : Subgroup G} (hK : IsProPi π K)
    (hH : IsProfiniteHallPiSubgroup π H) :
    ∃ g : G, K ≤ MulAut.conj g • H :=
  hG.exists_le_map_conj_of_isProPi hK hH

/-- Every pro-$\pi$ subgroup of a prosolvable profinite group is contained in some profinite Hall
$\pi$-subgroup. -/
theorem IsProSolvable.exists_le_isProfiniteHallPiSubgroup {π : Set ℕ} {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProSolvable G) {K : Subgroup G} (hK : IsProPi π K) :
    ∃ H : Subgroup G, IsProfiniteHallPiSubgroup π H ∧ K ≤ H := by
  obtain ⟨H, hH⟩ := hG.exists_isProfiniteHallPiSubgroup π
  obtain ⟨g, hg⟩ := hG.exists_le_conj_smul_of_isProPi hK hH
  exact ⟨MulAut.conj g • H, hH.conj_smul g, hg⟩

/-- **Maximality.** A pro-$\pi$ subgroup of a profinite group containing a profinite Hall
$\pi$-subgroup equals it. -/
theorem IsProfiniteHallPiSubgroup.eq_of_le {π : Set ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {H K : Subgroup G}
    (hH : IsProfiniteHallPiSubgroup π H) (hK : IsProPi π K) (hHK : H ≤ K) : H = K := by
  refine le_antisymm hHK ?_
  rw [Subgroup.eq_iInf_sup_openNormalSubgroup H hH.isClosed]
  refine le_iInf fun U ↦ ?_
  have _ : Finite (G ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen U.toSubgroup U.toOpenSubgroup.isOpen
  have himage : K.map (QuotientGroup.mk' U.toSubgroup) =
      H.map (QuotientGroup.mk' U.toSubgroup) :=
    (eq_of_isHallPiSubgroup_le (hH.to_isHallPiSubgroup U) (hK.isPiGroup_map_mk' U)
      (Subgroup.map_mono hHK)).symm
  calc K ≤ (K.map (QuotientGroup.mk' U.toSubgroup)).comap (QuotientGroup.mk' U.toSubgroup) :=
        Subgroup.le_comap_map _ _
    _ = H ⊔ U.toSubgroup := by rw [himage, Subgroup.comap_map_eq, QuotientGroup.ker_mk']

/-- **Maximal pro-$\pi$ characterization.** In a prosolvable profinite group, the profinite Hall
$\pi$-subgroups are precisely the maximal pro-$\pi$ subgroups (closedness follows automatically
from maximality). -/
theorem IsProSolvable.isProfiniteHallPiSubgroup_iff_isProPi_and_maximal {π : Set ℕ} {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : IsProSolvable G) {H : Subgroup G} :
    IsProfiniteHallPiSubgroup π H ↔
      IsProPi π H ∧ ∀ K : Subgroup G, IsProPi π K → H ≤ K → K ≤ H := by
  refine ⟨fun hH ↦ ⟨hH.isProPi, fun _ hK hHK ↦ (hH.eq_of_le hK hHK).ge⟩, fun ⟨hH, hmax⟩ ↦ ?_⟩
  obtain ⟨L, hL, hHL⟩ := hG.exists_le_isProfiniteHallPiSubgroup hH
  exact le_antisymm hHL (hmax L hL.isProPi hHL) ▸ hL

/-- **Bolker–Hall conjugacy.** Any two profinite Hall $\pi$-subgroups of a prosolvable profinite
group are conjugate. -/
theorem IsProSolvable.exists_conj_eq_of_isProfiniteHallPiSubgroup {π : Set ℕ} {G : Type u}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : IsProSolvable G) {H₁ H₂ : Subgroup G}
    (h₁ : IsProfiniteHallPiSubgroup π H₁) (h₂ : IsProfiniteHallPiSubgroup π H₂) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ := by
  obtain ⟨g, hg⟩ := hG.exists_le_conj_smul_of_isProPi h₂.isProPi h₁
  exact ⟨g, (h₂.eq_of_le (h₁.conj_smul g).isProPi hg).symm⟩

end BolkerHall

/-! ### 5. Infinite non-abelian positive witness -/

/-- **Positive witness:** with the discrete topology on $S_3$ and the product topology on
$\mathbb{N} \to S_3$, the infinite profinite group $\mathbb{N} \to S_3$ is infinite, non-abelian,
and prosolvable, and admits profinite Hall $\{2\}$- and $\{3\}$-subgroups. -/
theorem isProSolvable_nat_perm_fin_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    Infinite (ℕ → Equiv.Perm (Fin 3)) ∧
      ¬ (∀ a b : ℕ → Equiv.Perm (Fin 3), a * b = b * a) ∧
      IsProSolvable (ℕ → Equiv.Perm (Fin 3)) ∧
      (∃ H : Subgroup (ℕ → Equiv.Perm (Fin 3)), IsProfiniteHallPiSubgroup ({2} : Set ℕ) H) ∧
      (∃ H : Subgroup (ℕ → Equiv.Perm (Fin 3)), IsProfiniteHallPiSubgroup ({3} : Set ℕ) H) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have hm := (alternatingGroup (Fin 3)).card_mul_index
    rw [hcardG, show (alternatingGroup (Fin 3)).index = 2 by
      simp [alternatingGroup.index_eq_two (α := Fin 3)]] at hm; omega
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have _ : IsCyclic (alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (p := 3) hcardA3
  have _ : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (p := 2)
      (by rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two (α := Fin 3)])
  have _ : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype
      (QuotientGroup.mk' (alternatingGroup (Fin 3)))
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  have hprosolv : IsProSolvable (ℕ → Equiv.Perm (Fin 3)) :=
    IsProSolvable.pi fun _ ↦ IsProSolvable.of_isSolvable _
  have hinf : Infinite (ℕ → Equiv.Perm (Fin 3)) :=
    Infinite.of_injective (fun n k : ℕ ↦ if k = n then Equiv.swap (0 : Fin 3) 1 else 1)
      fun m n hmn ↦ by_contra fun hne ↦ by
        have h := congrFun hmn m; simp only [↓reduceIte, hne] at h
        have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
        simp [Equiv.swap_apply_left] at h0
  have hnonab : ¬ (∀ a b : ℕ → Equiv.Perm (Fin 3), a * b = b * a) := fun hcomm ↦ by
    have h := congrFun (hcomm (fun _ ↦ Equiv.swap (0 : Fin 3) 1)
      (fun _ ↦ Equiv.swap (1 : Fin 3) 2)) 0
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0
  exact ⟨hinf, hnonab, hprosolv,
    hprosolv.exists_isProfiniteHallPiSubgroup ({2} : Set ℕ),
    hprosolv.exists_isProfiniteHallPiSubgroup ({3} : Set ℕ)⟩

end ProfiniteGrp
