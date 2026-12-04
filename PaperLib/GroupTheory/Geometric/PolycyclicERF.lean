/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.GroupDirectSeparability
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar

/-!
# Extended Residual Finiteness of Polycyclic and Nilpotent Groups

This module develops extended residual finiteness (`Group.IsERF`) for virtually polycyclic and
nilpotent groups under standard Lean axioms, building on
`PaperLib.GroupTheory.Geometric.GroupDirectSeparability`,
`PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth`, and
`PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar`:

1. **Finite-index upward permanence and commensurability invariance**: if a finite-index subgroup
   `G₀ ≤ G` is ERF, then `G` is ERF (`Group.IsERF.of_finiteIndex`), yielding two-way finite-index
   permanence (`Group.isERF_iff_of_finiteIndex`) and invariance under abstract commensurability
   (`Group.IsAbstractlyCommensurable.isERF_iff`).
2. **Cyclic groups and cyclic-quotient normal extensions**: every cyclic group is ERF
   (`Group.isERF_of_isCyclic`), every extension of a finite normal subgroup by a cyclic quotient
   is ERF (`Group.IsERF.of_finite_normal_of_isCyclic_quotient`), and every extension of a finitely
   generated ERF normal subgroup by a cyclic quotient is ERF
   (`Group.IsERF.of_fg_normal_of_isCyclic_quotient`).
3. **Mal'cev's ERF theorem**: every polycyclic group (`Group.IsPolycyclic.isERF`), every virtually
   polycyclic group (`Group.IsVirtuallyPolycyclic.isERF`), and every finitely generated nilpotent
   group (`Group.IsERF.of_fg_isNilpotent`) is extended residually finite.
4. **Smirnov and Robinson--Russo--Vincenzi nilpotent ERF criterion**: every quotient of an ERF
   group is residually finite (`Group.IsERF.residuallyFinite_quotient`), and conversely a
   (not necessarily finitely generated) nilpotent group is ERF if and only if every quotient is
   residually finite (`Group.isERF_iff_forall_residuallyFinite_quotient`).
5. **Non-nilpotent solvable separation witness**: the metabelian Baumslag--Solitar group
   `BaumslagSolitar 1 2` is not ERF (`BaumslagSolitar.not_isERF_one_two`), yet every quotient of
   `BaumslagSolitar 1 2` is residually finite (`BaumslagSolitar.residuallyFinite_quotient_one_two`),
   showing that the nilpotency hypothesis in the Robinson--Russo--Vincenzi criterion cannot be
   weakened to solvability.

## Main results

* `Group.IsERF.of_finiteIndex`, `Group.isERF_iff_of_finiteIndex`,
  `Group.IsAbstractlyCommensurable.isERF_iff`: upward finite-index permanence and commensurability
  invariance of extended residual finiteness.
* `Group.isERF_of_isCyclic`, `Group.IsERF.of_finite_normal_of_isCyclic_quotient`,
  `Group.IsERF.of_fg_normal_of_isCyclic_quotient`: ERF for cyclic groups and cyclic-quotient
  normal extensions.
* `Group.IsPolycyclic.isERF`, `Group.IsVirtuallyPolycyclic.isERF`, `Group.IsERF.of_fg_isNilpotent`:
  Mal'cev's theorem that virtually polycyclic and finitely generated nilpotent groups are ERF.
* `Group.IsERF.residuallyFinite_quotient`, `Group.isERF_iff_forall_residuallyFinite_quotient`:
  residual finiteness of quotients of ERF groups and the nilpotent ERF criterion of Smirnov and
  Robinson--Russo--Vincenzi.
* `BaumslagSolitar.not_isERF_one_two`, `BaumslagSolitar.residuallyFinite_quotient_one_two`:
  metabelian separation witness showing that every quotient of `BaumslagSolitar 1 2` is residually
  finite while `BaumslagSolitar 1 2` itself is not ERF.

## References

* A. I. Mal'cev (1958), *On homomorphisms onto finite groups*, *Uch. Zap. Ivanovsk. Ped. Inst.*
  **18**, 49--60.
* D. M. Smirnov (1963), *On generalized solvable groups and their group rings*, *Dokl. Akad. Nauk
  SSSR* **155**, 535--537.
* D. J. S. Robinson, A. Russo, and G. Vincenzi (2009), *On groups whose subgroups are closed in
  the profinite topology*, *J. Pure Appl. Algebra* **213**, 421--429.

## Tags

extended residual finiteness, ERF, subgroup separability, polycyclic groups, nilpotent groups,
Baumslag--Solitar groups
-/

public section

open scoped Pointwise

universe u v

/-! ### 1. Finite-Index Permanence and Commensurability Invariance of ERF -/

namespace Group

private lemma finite_map_mk'_of_finite_quotient {G : Type u} [Group G]
    {H M : Subgroup G} [M.Normal] [Finite (H ⧸ M.subgroupOf H)] :
    Finite (H.map (QuotientGroup.mk' M)) := by
  let πM : G →* G ⧸ M := QuotientGroup.mk' M
  let θ : H →* H.map πM := (πM.comp H.subtype).codRestrict _ fun x ↦ ⟨x.1, x.2, rfl⟩
  let ψ : H ⧸ M.subgroupOf H →* H.map πM :=
    QuotientGroup.lift (M.subgroupOf H) θ fun x hx ↦ Subtype.ext <| by
      change πM x.1 = 1
      exact (QuotientGroup.eq_one_iff x.1).mpr hx
  refine Finite.of_surjective ψ ?_
  rintro ⟨_, ⟨x, hxH, rfl⟩⟩
  exact ⟨QuotientGroup.mk ⟨x, hxH⟩, rfl⟩

/-- Finite-index upward permanence of extended residual finiteness: if `G₀ ≤ G` has finite index
and `G₀` is ERF, then `G` is ERF. -/
theorem IsERF.of_finiteIndex {G : Type u} [Group G] (G₀ : Subgroup G)
    [hG₀_fi : G₀.FiniteIndex] (hG₀ : IsERF G₀) : IsERF G := isERF_iff.mpr fun H ↦ by
  classical
  rw [Subgroup.isSeparable_iff_exists_finiteIndexNormalSubgroup]
  intro g hgH
  -- Step 1: Choose coset representatives of `H ∩ G₀` in `H` and separate each shift in `G₀`.
  let K_H : Subgroup H := G₀.subgroupOf H
  let H₀ : Subgroup G₀ := H.subgroupOf G₀
  have : Finite (H ⧸ K_H) := Subgroup.finite_quotient_of_finiteIndex
  let rep : H ⧸ K_H → H := Quotient.out
  let y : H ⧸ K_H → G := fun q ↦ ((rep q : H) : G)⁻¹ * g
  have hyH₀ : ∀ (q : H ⧸ K_H) (hq : y q ∈ G₀), (⟨y q, hq⟩ : G₀) ∉ H₀ := fun q _ hmem ↦ by
    have hg_eq : g = (rep q : G) * y q := by simp [y]
    exact hgH (hg_eq ▸ H.mul_mem (rep q).2 hmem)
  have hsep_q : ∀ (q : H ⧸ K_H) (hq : y q ∈ G₀),
      ∃ Lq : Subgroup G₀, Lq.FiniteIndex ∧ H₀ ≤ Lq ∧ (⟨y q, hq⟩ : G₀) ∉ Lq :=
    fun q hq ↦ (Subgroup.isSeparable_iff H₀).mp (isERF_iff.mp hG₀ H₀) ⟨y q, hq⟩ (hyH₀ q hq)
  -- Step 2: Intersect the finite family of separators and pass to its normal core in `G`.
  let Ι := { q : H ⧸ K_H // y q ∈ G₀ }
  choose Lq hLq_fi hH₀_le hLq_notMem using fun s : Ι ↦ hsep_q s.1 s.2
  let L₀ : Subgroup G₀ := ⨅ s : Ι, Lq s
  have hL₀_fi : L₀.FiniteIndex := Subgroup.finiteIndex_iInf hLq_fi
  have hH₀_le_L₀ : H₀ ≤ L₀ := le_iInf hH₀_le
  have hy_notMem_L₀ : ∀ (q : H ⧸ K_H) (hq : y q ∈ G₀), (⟨y q, hq⟩ : G₀) ∉ L₀ :=
    fun q hq hmem ↦ hLq_notMem ⟨q, hq⟩ (Subgroup.mem_iInf.mp hmem ⟨q, hq⟩)
  let L : Subgroup G := L₀.map G₀.subtype
  have hL_fi : L.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hL₀_fi.index_ne_zero hG₀_fi.index_ne_zero⟩
  refine ⟨.ofSubgroup L.normalCore, ?_⟩
  -- Step 3: Show `g ∉ H * core_G(L)`.
  rintro ⟨h, hh, n, hn, rfl⟩
  let q : H ⧸ K_H := QuotientGroup.mk ⟨h, hh⟩
  have hrel : (rep q)⁻¹ * (⟨h, hh⟩ : H) ∈ K_H :=
    QuotientGroup.eq.mp (Quotient.out_eq q)
  have huH₀ : (⟨((rep q : G)⁻¹ * h), hrel⟩ : G₀) ∈ H₀ := H.mul_mem (H.inv_mem (rep q).2) hh
  have huL : (rep q : G)⁻¹ * h ∈ L := ⟨_, hH₀_le_L₀ huH₀, rfl⟩
  have hyL : y q ∈ L := by
    have hyeq : y q = ((rep q : G)⁻¹ * h) * n := by simp [y, mul_assoc]
    exact hyeq ▸ L.mul_mem huL (L.normalCore_le hn)
  obtain ⟨z, hzL₀, hzy⟩ := hyL
  exact hy_notMem_L₀ q (hzy ▸ z.2) ((Subtype.ext hzy : z = ⟨y q, hzy ▸ z.2⟩) ▸ hzL₀)

/-- Two-way finite-index permanence of extended residual finiteness: for a finite-index subgroup
`G₀ ≤ G`, `G₀` is ERF if and only if `G` is ERF. -/
theorem isERF_iff_of_finiteIndex {G : Type u} [Group G] (G₀ : Subgroup G) [G₀.FiniteIndex] :
    IsERF G₀ ↔ IsERF G :=
  ⟨fun h ↦ h.of_finiteIndex G₀, fun h ↦ h.subgroup G₀⟩

/-- Extended residual finiteness (`Group.IsERF`) is invariant under abstract commensurability. -/
theorem IsAbstractlyCommensurable.isERF_iff {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Group G₂] (h : IsAbstractlyCommensurable G₁ G₂) :
    IsERF G₁ ↔ IsERF G₂ := by
  obtain ⟨H₁, H₂, _, _, ⟨e⟩⟩ := isAbstractlyCommensurable_iff.mp h
  exact (isERF_iff_of_finiteIndex H₁).symm.trans
    ((isERF_congr e).trans (isERF_iff_of_finiteIndex H₂))

/-! ### 2. Cyclic Groups and Cyclic-Quotient Normal Extensions -/

/-- Every cyclic group (finite or infinite cyclic) is extended residually finite (`Group.IsERF`). -/
theorem isERF_of_isCyclic {G : Type u} [Group G] [IsCyclic G] : IsERF G := by
  by_cases hfin : Finite G
  · exact isERF_of_finite
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    exact (isERF_congr (intCyclicMulEquiv (G := G))).mp isERF_multiplicative_int

/-- Every extension of a finite normal subgroup by a cyclic quotient is extended residually
finite. -/
theorem IsERF.of_finite_normal_of_isCyclic_quotient {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] [Finite N] [IsCyclic (G ⧸ N)] : IsERF G := by
  -- Step 1: Pass to the finite-index centralizer `Z = C_G(N)` and its finite central subgroup `C`.
  let Z : Subgroup G := Subgroup.centralizer (N : Set G)
  have hker : (MulAut.conjNormal (H := N)).ker = Z := by
    ext g
    simp only [MonoidHom.mem_ker, DFunLike.ext_iff, Subtype.ext_iff, MulAut.conjNormal_apply,
      MulAut.one_apply, mul_inv_eq_iff_eq_mul, Subtype.forall, Z, Subgroup.mem_centralizer_iff,
      SetLike.mem_coe]
    exact forall₂_congr fun _ _ ↦ eq_comm
  have hZ_fi : Z.FiniteIndex := by
    rw [← hker]
    exact Subgroup.finiteIndex_ker (MulAut.conjNormal (H := N))
  let C : Subgroup Z := N.subgroupOf Z
  have hC_fin : Finite C :=
    Finite.of_injective (fun x : C ↦ (⟨x.1.1, x.2⟩ : N)) fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : N → G) h))
  let φZ : Z →* G ⧸ N := (QuotientGroup.mk' N).comp Z.subtype
  have hker_φZ : φZ.ker = C := by
    ext z
    simp [φZ, C, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hZquot_cyc : IsCyclic (Z ⧸ C) := by
    let ι : (Z ⧸ C) →* G ⧸ N :=
      (QuotientGroup.kerLift φZ).comp (QuotientGroup.quotientMulEquivOfEq hker_φZ.symm).toMonoidHom
    exact isCyclic_of_injective ι ((QuotientGroup.kerLift_injective φZ).comp
      (QuotientGroup.quotientMulEquivOfEq hker_φZ.symm).injective)
  -- Step 2: Either `Z ⧸ C` is finite (so `G` is finite), or `Z` has a finite-index cyclic subgroup.
  by_cases hfinZQ : Finite (Z ⧸ C)
  · have hC_fi_in_Z : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hZ_fin : Finite Z :=
      (Subgroup.finite_iff_finite_and_finiteIndex C).mpr ⟨hC_fin, hC_fi_in_Z⟩
    have hG_fin : Finite G :=
      (Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨hZ_fin, hZ_fi⟩
    exact isERF_of_finite
  · obtain ⟨zbar, hzbar⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hZquot_cyc
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective zbar
    let K₀ : Subgroup Z := Subgroup.zpowers z
    have hC_central : C ≤ Subgroup.center Z := fun c hc ↦
      Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (y.2 c.1 hc).symm
    have : IsMulCommutative Z :=
      (QuotientGroup.mk' C).isMulCommutative_of_isCyclic_of_ker_le_center
        ((QuotientGroup.ker_mk' C).trans_le hC_central)
    let fC : C →* Z ⧸ K₀ := (QuotientGroup.mk' K₀).comp C.subtype
    have hfC_surj : Function.Surjective fC := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      have hybar : (y : Z ⧸ C) ∈ Subgroup.zpowers (z : Z ⧸ C) := hzbar ▸ Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hybar
      have hrel : (z ^ k)⁻¹ * y ∈ C := QuotientGroup.eq.mp (by simpa using hk)
      refine ⟨⟨y * (z ^ k)⁻¹, by rwa [mul_comm' y (z ^ k)⁻¹]⟩, ?_⟩
      change (((y * (z ^ k)⁻¹ : Z) : Z ⧸ K₀)) = (y : Z ⧸ K₀)
      rw [QuotientGroup.eq]
      have hzk : (y * (z ^ k)⁻¹)⁻¹ * y = z ^ k := by group
      rw [hzk]
      exact Subgroup.zpow_mem_zpowers z k
    have : Finite (Z ⧸ K₀) := Finite.of_surjective fC hfC_surj
    have hK₀_fi : K₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let L : Subgroup G := K₀.map Z.subtype
    have hL_fi : L.FiniteIndex := ⟨by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hK₀_fi.index_ne_zero hZ_fi.index_ne_zero⟩
    have hL_cyc : IsCyclic L :=
      isCyclic_of_surjective (K₀.equivMapOfInjective Z.subtype Z.subtype_injective).toMonoidHom
        (K₀.equivMapOfInjective Z.subtype Z.subtype_injective).surjective
    exact IsERF.of_finiteIndex L isERF_of_isCyclic

/-- If `N` is a finitely generated ERF normal subgroup of `G` with cyclic quotient `G ⧸ N`,
then `G` is extended residually finite (`Group.IsERF`). -/
theorem IsERF.of_fg_normal_of_isCyclic_quotient {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] [Group.FG N] (hN : IsERF N) [IsCyclic (G ⧸ N)] :
    IsERF G := isERF_iff.mpr fun H ↦ by
  rw [Subgroup.isSeparable_iff]
  intro g hgH
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  by_cases hπg : π g ∈ H.map π
  · -- Step 1: Shift `g` into `N \ (H ∩ N)` and intersect all subgroups of `N` of the same index.
    obtain ⟨h, hhH, hπeq⟩ := hπg
    have hg₀_mem : h⁻¹ * g ∈ N := QuotientGroup.eq.mp hπeq
    let g₀ : N := ⟨h⁻¹ * g, hg₀_mem⟩
    have hg₀_notMem : g₀ ∉ H.subgroupOf N := fun hmem ↦ by
      have hg_eq : g = h * (h⁻¹ * g) := by group
      exact hgH (hg_eq ▸ H.mul_mem hhH hmem)
    obtain ⟨K, hK_fi, hHK, hg₀K⟩ :=
      (Subgroup.isSeparable_iff (H.subgroupOf N)).mp (isERF_iff.mp hN (H.subgroupOf N))
        g₀ hg₀_notMem
    have hm0 : K.index ≠ 0 := hK_fi.index_ne_zero
    have : Finite ↥(Group.subgroupsOfIndex N K.index) :=
      Group.HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hm0
    let M₀ : Subgroup N := ⨅ L : ↥(Group.subgroupsOfIndex N K.index), L.1
    have : M₀.FiniteIndex := Subgroup.finiteIndex_iInf fun L ↦
      Group.finiteIndex_of_mem_subgroupsOfIndex hm0 L.2
    have hM₀_le_K : M₀ ≤ K := iInf_le_of_le ⟨K, Group.mem_subgroupsOfIndex_iff.mpr rfl⟩ le_rfl
    have : M₀.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun φ x hx ↦ by
      rw [Subgroup.mem_comap, Subgroup.mem_iInf]
      intro L
      have hmem : L.1.comap φ.toMonoidHom ∈ Group.subgroupsOfIndex N K.index := by
        rw [Group.mem_subgroupsOfIndex_iff,
          Subgroup.index_comap_of_surjective L.1 φ.surjective]
        exact Group.mem_subgroupsOfIndex_iff.mp L.2
      exact Subgroup.mem_iInf.mp hx ⟨_, hmem⟩
    -- Step 2: Quotient by the characteristic finite-index subgroup `M ◁ G`, where `G ⧸ M` is ERF.
    let M : Subgroup G := M₀.map N.subtype
    have hMN : M ≤ N := Subgroup.map_subtype_le M₀
    let πM : G →* G ⧸ M := QuotientGroup.mk' M
    let Nbar : Subgroup (G ⧸ M) := N.map πM
    have : Finite Nbar := by
      have hMsub : M.subgroupOf N = M₀ :=
        Subgroup.comap_map_eq_self_of_injective N.subtype_injective M₀
      have : (M.subgroupOf N).FiniteIndex := hMsub.symm ▸ inferInstance
      have : Finite (N ⧸ M.subgroupOf N) := Subgroup.finite_quotient_of_finiteIndex
      exact finite_map_mk'_of_finite_quotient
    have : IsCyclic ((G ⧸ M) ⧸ Nbar) :=
      isCyclic_of_surjective (QuotientGroup.quotientQuotientEquivQuotient M N hMN).symm.toMonoidHom
        (QuotientGroup.quotientQuotientEquivQuotient M N hMN).symm.surjective
    have hQM_erf : IsERF (G ⧸ M) := IsERF.of_finite_normal_of_isCyclic_quotient Nbar
    -- Step 3: Verify `πM g ∉ πM(H)` and pull back a finite-index separator from `G ⧸ M`.
    have hπMg_notMem : πM g ∉ H.map πM := by
      rintro ⟨h', hh'H, hπMeq⟩
      have hm_mem : h'⁻¹ * g ∈ M := QuotientGroup.eq.mp hπMeq
      obtain ⟨m, hmM₀, hmeq⟩ := hm_mem
      have hhh'_mem_N : h⁻¹ * h' ∈ N := by
        have heq : h⁻¹ * h' = (h⁻¹ * g) * (h'⁻¹ * g)⁻¹ := by group
        rw [heq, ← hmeq]
        exact N.mul_mem hg₀_mem (N.inv_mem m.2)
      have hhh'_mem_K : (⟨h⁻¹ * h', hhh'_mem_N⟩ : N) ∈ K :=
        hHK (H.mul_mem (H.inv_mem hhH) hh'H)
      have hg₀_eq : g₀ = ⟨h⁻¹ * h', hhh'_mem_N⟩ * m := Subtype.ext <| by
        change h⁻¹ * g = (h⁻¹ * h') * m.1
        change m.1 = h'⁻¹ * g at hmeq
        rw [hmeq]; group
      exact hg₀K (hg₀_eq ▸ K.mul_mem hhh'_mem_K (hM₀_le_K hmM₀))
    obtain ⟨Lbar, hLbar_fi, hHLbar, hgLbar⟩ :=
      (Subgroup.isSeparable_iff (H.map πM)).mp (isERF_iff.mp hQM_erf (H.map πM))
        (πM g) hπMg_notMem
    exact ⟨Lbar.comap πM, inferInstance, fun x hx ↦ hHLbar ⟨x, hx, rfl⟩, hgLbar⟩
  · have hQ_erf : IsERF (G ⧸ N) := isERF_of_isCyclic
    obtain ⟨Kbar, hKbar_fi, hHKbar, hgKbar⟩ :=
      (Subgroup.isSeparable_iff (H.map π)).mp (isERF_iff.mp hQ_erf (H.map π)) (π g) hπg
    exact ⟨Kbar.comap π, inferInstance, fun x hx ↦ hHKbar ⟨x, hx, rfl⟩, hgKbar⟩

/-! ### 3. Mal'cev's ERF Theorem for Virtually Polycyclic and F.G. Nilpotent Groups -/

/-- **Mal'cev's theorem (1958)**: every polycyclic group is extended residually finite
(`Group.IsERF`). -/
theorem IsPolycyclic.isERF {G : Type u} [Group G] [IsPolycyclic G] : IsERF G := by
  obtain ⟨r, S, hS⟩ := isPolycyclic_iff.mp ‹IsPolycyclic G›
  have hchain : ∀ j : Fin (r + 1), IsERF ↥(S j) := fun j ↦ by
    refine Fin.induction ?_ ?_ j
    · have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
      exact isERF_of_finite
    · intro i ih
      let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have : K.Normal := hS.normal_subgroupOf i
      have : IsCyclic (↥(S i.succ) ⧸ K) := hS.isCyclic_quotient i
      have hK_poly : IsPolycyclic ↥K :=
        (isPolycyclic_congr (Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i))).mpr
          inferInstance
      have hK_erf : IsERF ↥K :=
        (isERF_congr (Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i))).mpr ih
      exact IsERF.of_fg_normal_of_isCyclic_quotient K hK_erf
  exact (isERF_congr ((MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv)).mp
    (hchain (Fin.last r))

/-- Every virtually polycyclic group is extended residually finite (`Group.IsERF`). -/
theorem IsVirtuallyPolycyclic.isERF {G : Type u} [Group G] [IsVirtuallyPolycyclic G] :
    IsERF G := by
  obtain ⟨P, _, _⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact IsPolycyclic.isERF.of_finiteIndex P

/-- Every finitely generated nilpotent group is extended residually finite (`Group.IsERF`). -/
theorem IsERF.of_fg_isNilpotent {G : Type u} [Group G] [Group.FG G] [Group.IsNilpotent G] :
    IsERF G := by
  have : IsPolycyclic G := IsPolycyclic.of_fg_isNilpotent
  exact IsPolycyclic.isERF

/-! ### 4. Smirnov and Robinson--Russo--Vincenzi Nilpotent ERF Criterion -/

/-- Every quotient of an extended residually finite group is residually finite. -/
theorem IsERF.residuallyFinite_quotient {G : Type u} [Group G] (hG : IsERF G)
    (N : Subgroup G) [N.Normal] : ResiduallyFinite (G ⧸ N) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgN : g ∉ N := fun hmem ↦ hq ((QuotientGroup.eq_one_iff g).mpr hmem)
  obtain ⟨K, hK_fi, hNK, hgK⟩ := (Subgroup.isSeparable_iff N).mp (isERF_iff.mp hG N) g hgN
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let Kbar : Subgroup (G ⧸ N) := K.map π
  have hcomap : Kbar.comap π = K := by
    ext x
    simp only [Subgroup.mem_comap, Kbar, Subgroup.mem_map]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨k, hk, hkx⟩
    have hmem : k⁻¹ * x ∈ N := QuotientGroup.eq.mp hkx
    have hxeq : x = k * (k⁻¹ * x) := by group
    exact hxeq ▸ K.mul_mem hk (hNK hmem)
  have hKbar_fi : Kbar.FiniteIndex := ⟨by
    rw [← Subgroup.index_comap_of_surjective Kbar (QuotientGroup.mk'_surjective N), hcomap]
    exact hK_fi.index_ne_zero⟩
  refine ⟨Kbar, hKbar_fi, fun hgKbar ↦ hgK ?_⟩
  rw [← hcomap]
  exact hgKbar

private lemma comap_upperCentralSeries_quotient_center {G : Type u} [Group G] (k : ℕ) :
    (Subgroup.upperCentralSeries (G ⧸ Subgroup.center G) k).comap
        (QuotientGroup.mk' (Subgroup.center G)) =
      Subgroup.upperCentralSeries G (k + 1) := by
  induction k with
  | zero =>
    ext x
    simp [Subgroup.upperCentralSeries_zero, Subgroup.upperCentralSeries_one]
  | succ k ih =>
    ext x
    rw [Subgroup.mem_comap, Subgroup.mem_upperCentralSeries_succ_iff,
      Subgroup.mem_upperCentralSeries_succ_iff]
    refine ⟨fun h y ↦ ?_, fun h ybar ↦ ?_⟩
    · have hy := h (QuotientGroup.mk' (Subgroup.center G) y)
      rw [← map_commutatorElement] at hy
      rw [← ih]
      exact hy
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) ybar
      rw [← map_commutatorElement]
      have hy := h y
      rw [← ih] at hy
      exact hy

private lemma isERF_of_upperCentralSeries_eq_top :
    ∀ (n : ℕ) {G : Type u} [Group G],
      Subgroup.upperCentralSeries G n = ⊤ →
      (∀ (N : Subgroup G) [N.Normal], ResiduallyFinite (G ⧸ N)) →
      IsERF G
  | 0, G, _, hucs, _ => by
    have hbot : (⊥ : Subgroup G) = ⊤ := Subgroup.upperCentralSeries_zero G ▸ hucs
    have : Subsingleton G :=
      ⟨fun a b ↦ by
        have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
        have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
        exact ha.trans hb.symm⟩
    exact isERF_of_finite
  | n + 1, G, _, hucs, hrf => by
    classical
    -- Step 1: Apply the induction hypothesis to `G ⧸ Z(G)`.
    let Z : Subgroup G := Subgroup.center G
    let πZ : G →* G ⧸ Z := QuotientGroup.mk' Z
    have hucs_Z : Subgroup.upperCentralSeries (G ⧸ Z) n = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
      have hx : x ∈ (Subgroup.upperCentralSeries (G ⧸ Z) n).comap πZ := by
        rw [comap_upperCentralSeries_quotient_center, hucs]
        trivial
      exact hx
    have hrf_Z : ∀ (Nbar : Subgroup (G ⧸ Z)) [Nbar.Normal],
        ResiduallyFinite ((G ⧸ Z) ⧸ Nbar) := by
      intro Nbar _
      let N : Subgroup G := Nbar.comap πZ
      have hZN : Z ≤ N := fun z hz ↦ by
        change πZ z ∈ Nbar
        have hz1 : πZ z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
        rw [hz1]
        exact Nbar.one_mem
      have hmapN : N.map πZ = Nbar := Subgroup.map_comap_eq_self_of_surjective
        (QuotientGroup.mk'_surjective Z) Nbar
      have e : (G ⧸ Z) ⧸ Nbar ≃* G ⧸ N :=
        (QuotientGroup.quotientMulEquivOfEq hmapN.symm).trans
          (QuotientGroup.quotientQuotientEquivQuotient Z N hZN)
      exact (MulEquiv.residuallyFinite_iff e).mpr (hrf N)
    have hGZ_erf : IsERF (G ⧸ Z) := isERF_of_upperCentralSeries_eq_top n hucs_Z hrf_Z
    -- Step 2: Separate `g ∉ H`, lifting directly from `G ⧸ Z` unless `πZ g ∈ πZ(H)`.
    rw [isERF_iff]
    intro H
    rw [Subgroup.isSeparable_iff]
    intro g hgH
    by_cases hπZg : πZ g ∈ H.map πZ
    · -- Step 3: Shift `g` to `z ∈ Z \ H` and separate `z` modulo `N = H ∩ Z` to build `M₀ ≤ Z`.
      obtain ⟨h, hhH, hπZeq⟩ := hπZg
      have hzZ : h⁻¹ * g ∈ Z := QuotientGroup.eq.mp hπZeq
      let z : G := h⁻¹ * g
      have hzH : z ∉ H := fun hmem ↦ by
        have hg_eq : g = h * z := by simp [z]
        exact hgH (hg_eq ▸ H.mul_mem hhH hmem)
      let N : Subgroup G := H ⊓ Z
      have hN_norm : N.Normal := Subgroup.normal_of_le_center inf_le_right
      let πN : G →* G ⧸ N := QuotientGroup.mk' N
      have hπNz_ne : πN z ≠ 1 := fun h1 ↦ hzH ((QuotientGroup.eq_one_iff z).mp h1).1
      have : ResiduallyFinite (G ⧸ N) := hrf N
      obtain ⟨Kbar, hKbar⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (πN z) hπNz_ne
      let K : Subgroup G := Kbar.toSubgroup.comap πN
      let M₀ : Subgroup G := K ⊓ Z
      have hM₀_le_Z : M₀ ≤ Z := inf_le_right
      have hM₀_norm : M₀.Normal := Subgroup.normal_of_le_center hM₀_le_Z
      have hN_le_M₀ : N ≤ M₀ := le_inf
        (fun x hx ↦ by
          change πN x ∈ Kbar.toSubgroup
          have hx1 : πN x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
          rw [hx1]
          exact Kbar.toSubgroup.one_mem)
        inf_le_right
      have hz_notMem_M₀ : z ∉ M₀ := fun hmem ↦ hKbar hmem.1
      -- Step 4: Embed `Q = G ⧸ M₀` into the ERF direct product `(Q ⧸ L) × (Q ⧸ Zbar)`.
      let Q := G ⧸ M₀
      let πM : G →* Q := QuotientGroup.mk' M₀
      let Zbar : Subgroup Q := Z.map πM
      have hZbar_fin : Finite Zbar := by
        have hsub : M₀.subgroupOf Z = K.subgroupOf Z := by
          ext x
          simp [M₀, Subgroup.mem_subgroupOf]
        have hM₀Z_fi : (M₀.subgroupOf Z).FiniteIndex := by
          rw [hsub]; infer_instance
        have : Finite (Z ⧸ M₀.subgroupOf Z) := Subgroup.finite_quotient_of_finiteIndex
        exact finite_map_mk'_of_finite_quotient
      have hQ_rf : ResiduallyFinite Q := hrf M₀
      let W := { w : Zbar // (w : Q) ≠ 1 }
      choose Lw hLw using fun w : W ↦ Group.exists_finiteIndexNormalSubgroup_notMem (w.1 : Q) w.2
      let L : Subgroup Q := ⨅ w : W, (Lw w).toSubgroup
      have hL_fi : L.FiniteIndex := Subgroup.finiteIndex_iInf fun _ ↦ inferInstance
      have hL_norm : L.Normal := ⟨fun q hq g ↦ Subgroup.mem_iInf.mpr fun w ↦
        (inferInstance : (Lw w).toSubgroup.Normal).conj_mem q (Subgroup.mem_iInf.mp hq w) g⟩
      have hLZ_disj : L ⊓ Zbar = ⊥ := by
        rw [eq_bot_iff]
        intro q ⟨hqL, hqZ⟩
        by_contra hq1
        exact hLw ⟨⟨q, hqZ⟩, hq1⟩ (Subgroup.mem_iInf.mp hqL ⟨⟨q, hqZ⟩, hq1⟩)
      let Φ : Q →* (Q ⧸ L) × (Q ⧸ Zbar) :=
        (QuotientGroup.mk' L).prod (QuotientGroup.mk' Zbar)
      have hΦ_inj : Function.Injective Φ := (MonoidHom.ker_eq_bot_iff Φ).mp <| by
        rw [eq_bot_iff]
        intro q hq
        have hqL : q ∈ L := (QuotientGroup.eq_one_iff q).mp (congrArg Prod.fst hq)
        have hqZ : q ∈ Zbar := (QuotientGroup.eq_one_iff q).mp (congrArg Prod.snd hq)
        exact hLZ_disj ▸ ⟨hqL, hqZ⟩
      have hQL_erf : IsERF (Q ⧸ L) := by
        have : Finite (Q ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
        exact isERF_of_finite
      have hQZ_erf : IsERF (Q ⧸ Zbar) :=
        (isERF_congr (QuotientGroup.quotientQuotientEquivQuotient M₀ Z hM₀_le_Z)).mpr hGZ_erf
      have hQ_erf : IsERF Q := (hQL_erf.prod hQZ_erf).of_injective Φ hΦ_inj
      -- Step 5: Pull back a separator of `πM g ∉ πM(H)` from the ERF quotient `Q`.
      have hπMg_notMem : πM g ∉ H.map πM := by
        rintro ⟨h', hh'H, hπMeq⟩
        have hmM₀ : h'⁻¹ * g ∈ M₀ := QuotientGroup.eq.mp hπMeq
        have hzm_H : z * (h'⁻¹ * g)⁻¹ ∈ H := by
          have heq : z * (h'⁻¹ * g)⁻¹ = h⁻¹ * h' := by dsimp only [z]; group
          rw [heq]
          exact H.mul_mem (H.inv_mem hhH) hh'H
        have hzm_Z : z * (h'⁻¹ * g)⁻¹ ∈ Z := Z.mul_mem hzZ (Z.inv_mem (hM₀_le_Z hmM₀))
        have hzm_M₀ : z * (h'⁻¹ * g)⁻¹ ∈ M₀ := hN_le_M₀ ⟨hzm_H, hzm_Z⟩
        have hz_eq : z = (z * (h'⁻¹ * g)⁻¹) * (h'⁻¹ * g) := by group
        exact hz_notMem_M₀ (hz_eq ▸ M₀.mul_mem hzm_M₀ hmM₀)
      obtain ⟨Ubar, hUbar_fi, hHUbar, hgUbar⟩ :=
        (Subgroup.isSeparable_iff (H.map πM)).mp (isERF_iff.mp hQ_erf (H.map πM))
          (πM g) hπMg_notMem
      exact ⟨Ubar.comap πM, inferInstance, fun x hx ↦ hHUbar ⟨x, hx, rfl⟩, hgUbar⟩
    · obtain ⟨Kbar, hKbar_fi, hHKbar, hgKbar⟩ :=
        (Subgroup.isSeparable_iff (H.map πZ)).mp (isERF_iff.mp hGZ_erf (H.map πZ)) (πZ g) hπZg
      exact ⟨Kbar.comap πZ, inferInstance, fun x hx ↦ hHKbar ⟨x, hx, rfl⟩, hgKbar⟩

/-- **Smirnov (1963) / Robinson--Russo--Vincenzi (2009) criterion**: a nilpotent group `G`
(not necessarily finitely generated) is extended residually finite if and only if every quotient
`G ⧸ N` of `G` is residually finite. -/
theorem isERF_iff_forall_residuallyFinite_quotient {G : Type u} [Group G] [Group.IsNilpotent G] :
    IsERF G ↔ ∀ (N : Subgroup G) [N.Normal], ResiduallyFinite (G ⧸ N) :=
  ⟨fun hG N _ ↦ hG.residuallyFinite_quotient N,
   fun hrf ↦ isERF_of_upperCentralSeries_eq_top (Group.nilpotencyClass G)
     (Subgroup.upperCentralSeries_nilpotencyClass (G := G)) hrf⟩

end Group

/-! ### 5. Non-Nilpotent Solvable Separation Witness on `BaumslagSolitar 1 2` -/

namespace BaumslagSolitar

private lemma exists_eq_two_pow_mul_odd :
    ∀ n : ℕ, n ≠ 0 → ∃ s d : ℕ, Odd d ∧ n = 2 ^ s * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases heven : Even n
    · obtain ⟨k, rfl⟩ := heven
      have hk : k ≠ 0 := by omega
      have hlt : k < k + k := by omega
      obtain ⟨s, d, hodd, hkd⟩ := ih k hlt hk
      exact ⟨s + 1, d, hodd, by rw [pow_succ', mul_assoc, ← hkd]; ring⟩
    · exact ⟨0, n, Nat.not_even_iff_odd.mp heven, by simp⟩

private noncomputable def localizationAwayTwoToRat : Localization.Away (2 : ℤ) →+* ℚ :=
  IsLocalization.Away.lift (2 : ℤ) (by norm_num : IsUnit (algebraMap ℤ ℚ 2))

private lemma localizationAwayTwoToRat_intCast (k : ℤ) :
    localizationAwayTwoToRat (k : Localization.Away (2 : ℤ)) = (k : ℚ) :=
  map_intCast localizationAwayTwoToRat k

/-- The metabelian Baumslag--Solitar group `BaumslagSolitar 1 2` is not extended residually
finite: the cyclic subgroup `⟨a⟩` is not separable from `t⁻¹ a t`. -/
theorem not_isERF_one_two : ¬ Group.IsERF (BaumslagSolitar 1 2) := by
  intro hERF
  -- Step 1: Show `g = t⁻¹ a t ∉ ⟨a⟩` via the semidirect-product model `ℤ[1/2] ⋊ ℤ`.
  let H : Subgroup (BaumslagSolitar 1 2) := Subgroup.zpowers (a 1 2)
  let g : BaumslagSolitar 1 2 := (t 1 2)⁻¹ * a 1 2 * t 1 2
  have hgH : g ∉ H := by
    rintro ⟨k, hk⟩
    have hconj : t 1 2 * a 1 2 * (t 1 2)⁻¹ = (a 1 2) ^ (2 : ℤ) := by
      simpa using conj_t_a_zpow 1 2
    have ha_eq : a 1 2 = (a 1 2) ^ (2 * k) := by
      calc a 1 2
          = t 1 2 * g * (t 1 2)⁻¹ := by simp [g, mul_assoc]
        _ = t 1 2 * (a 1 2) ^ k * (t 1 2)⁻¹ := by rw [← hk]
        _ = (t 1 2 * a 1 2 * (t 1 2)⁻¹) ^ k := by simp
        _ = ((a 1 2) ^ (2 : ℤ)) ^ k := by rw [hconj]
        _ = (a 1 2) ^ (2 * k) := (zpow_mul (a 1 2) 2 k).symm
    have h2 : (2 : ℤ) ≠ 0 := by decide
    have he := congrArg (fun x ↦ Multiplicative.toAdd (oneRightMulEquiv h2 x).left) ha_eq
    have hlhs : Multiplicative.toAdd (oneRightMulEquiv h2 (a 1 2)).left =
        (1 : Localization.Away (2 : ℤ)) := by simp
    have hrhs : Multiplicative.toAdd (oneRightMulEquiv h2 ((a 1 2) ^ (2 * k))).left =
        ((2 * k : ℤ) : Localization.Away (2 : ℤ)) := by
      rw [map_zpow, oneRightMulEquiv_a,
        ← (SemidirectProduct.inl (φ := localizationScaleAction 2)).map_zpow]
      change Multiplicative.toAdd ((Multiplicative.ofAdd (1 : Localization.Away (2 : ℤ))) ^ (2 * k))
        = _
      simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    rw [hlhs, hrhs] at he
    have hrat := congrArg localizationAwayTwoToRat he
    rw [map_one, localizationAwayTwoToRat_intCast] at hrat
    have hint : (1 : ℤ) = 2 * k := Int.cast_injective (by simpa using hrat : ((1 : ℤ) : ℚ) = _)
    omega
  -- Step 2: In any finite quotient `φ : BS(1, 2) →* Q`, `φ(a)` has odd order, so `φ(g) ∈ φ(H)`.
  obtain ⟨Q, _, _, φ, _, hφg⟩ :=
    (Subgroup.isSeparable_iff_exists_finite_quotient H).mp (Group.isERF_iff.mp hERF H) g hgH
  let x : Q := φ (a 1 2)
  let y : Q := φ (t 1 2)
  have hrel : y * x * y⁻¹ = x ^ (2 : ℕ) := by
    have h := congrArg φ (conj_t_a_zpow 1 2)
    simpa [x, y, map_mul, map_inv, map_zpow] using h
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  let m : ℕ := orderOf x
  have hm_pos : 0 < m := hfin.orderOf_pos
  have hord_conj : orderOf (y * x * y⁻¹) = m := by
    simpa [MulAut.conj_apply, m] using orderOf_injective (MulAut.conj y).toMonoidHom
      (MulAut.conj y).injective x
  have hord_sq : orderOf (x ^ (2 : ℕ)) = m / m.gcd 2 := orderOf_pow (n := 2) x
  have hdiv : m = m / m.gcd 2 := calc
    m = orderOf (y * x * y⁻¹) := hord_conj.symm
    _ = orderOf (x ^ (2 : ℕ)) := by rw [hrel]
    _ = m / m.gcd 2 := hord_sq
  have hgcd_le : m.gcd 2 ≤ 2 := Nat.gcd_le_right m (by decide)
  have hgcd_pos : 0 < m.gcd 2 := Nat.gcd_pos_of_pos_right m (by decide)
  have hgcd_one : m.gcd 2 = 1 := by
    by_contra hne
    have hgcd2 : m.gcd 2 = 2 := by omega
    rw [hgcd2] at hdiv
    omega
  have hodd : Odd m := by
    rw [← Nat.coprime_two_left]
    simpa [Nat.Coprime, Nat.gcd_comm] using hgcd_one
  obtain ⟨r, hr⟩ := hodd
  have hyxy : y * x ^ (r + 1) * y⁻¹ = x := by
    calc y * x ^ (r + 1) * y⁻¹
        = (y * x * y⁻¹) ^ (r + 1) := by simp
      _ = (x ^ (2 : ℕ)) ^ (r + 1) := by rw [hrel]
      _ = x ^ (2 * r + 1 + 1) := by rw [← pow_mul]; rfl
      _ = x ^ m * x := by rw [← hr, pow_succ]
      _ = x := by rw [pow_orderOf_eq_one, one_mul]
  have hφg_eq : φ g = x ^ (r + 1) := by
    calc φ g = y⁻¹ * x * y := by simp [g, x, y, map_mul, map_inv]
      _ = y⁻¹ * (y * x ^ (r + 1) * y⁻¹) * y := by rw [hyxy]
      _ = x ^ (r + 1) := by group
  refine hφg ⟨(a 1 2) ^ ((r + 1 : ℕ) : ℤ), Subgroup.zpow_mem_zpowers (a 1 2) _, ?_⟩
  rw [map_zpow, zpow_natCast, hφg_eq]

private lemma eq_bot_of_comap_inl_eq_bot
    (M : Subgroup (Multiplicative (Localization.Away (2 : ℤ)) ⋊[localizationScaleAction 2]
      Multiplicative ℤ))
    [M.Normal] (hK : M.comap SemidirectProduct.inl = ⊥) : M = ⊥ := by
  let A := Multiplicative (Localization.Away (2 : ℤ))
  let G := A ⋊[localizationScaleAction 2] Multiplicative ℤ
  let K : Subgroup A := M.comap SemidirectProduct.inl
  rw [eq_bot_iff]
  intro w hwM
  -- Step 1: Commutating `w` with `(1, 0)` yields `(2^k - 1, 0) ∈ M`, hence `2^k = 1` in `ℚ`.
  let u : A := Multiplicative.ofAdd (1 : Localization.Away (2 : ℤ))
  have hcomm_M : w * SemidirectProduct.inl u * w⁻¹ * (SemidirectProduct.inl u)⁻¹ ∈ M := by
    have hconj : SemidirectProduct.inl u * w⁻¹ * (SemidirectProduct.inl u)⁻¹ ∈ M :=
      ‹M.Normal›.conj_mem _ (M.inv_mem hwM) _
    have hmul : w * (SemidirectProduct.inl u * w⁻¹ * (SemidirectProduct.inl u)⁻¹) ∈ M :=
      M.mul_mem hwM hconj
    simpa [mul_assoc] using hmul
  have hcomm_eq :
      w * SemidirectProduct.inl u * w⁻¹ * (SemidirectProduct.inl u)⁻¹ =
        SemidirectProduct.inl (localizationScaleAction 2 w.right u * u⁻¹) := by
    have hw : w = SemidirectProduct.inl w.left * SemidirectProduct.inr w.right := by
      ext <;> simp
    conv_lhs => rw [hw]
    have hconj_inr :
        (SemidirectProduct.inr w.right * SemidirectProduct.inl u *
          (SemidirectProduct.inr w.right)⁻¹ : G) =
        SemidirectProduct.inl (localizationScaleAction 2 w.right u) := by
      rw [← map_inv SemidirectProduct.inr]
      exact (SemidirectProduct.inl_aut w.right u).symm
    calc SemidirectProduct.inl w.left * SemidirectProduct.inr w.right *
          SemidirectProduct.inl u *
          (SemidirectProduct.inl w.left * SemidirectProduct.inr w.right)⁻¹ *
          (SemidirectProduct.inl u)⁻¹
        = SemidirectProduct.inl w.left *
            (SemidirectProduct.inr w.right * SemidirectProduct.inl u *
              (SemidirectProduct.inr w.right)⁻¹) *
            (SemidirectProduct.inl w.left)⁻¹ * (SemidirectProduct.inl u)⁻¹ := by group
      _ = SemidirectProduct.inl w.left *
            SemidirectProduct.inl (localizationScaleAction 2 w.right u) *
            (SemidirectProduct.inl w.left)⁻¹ * (SemidirectProduct.inl u)⁻¹ := by
              rw [hconj_inr]
      _ = SemidirectProduct.inl (localizationScaleAction 2 w.right u * u⁻¹) := by
            rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
            congr 1
            rw [mul_comm w.left]; group
  have hmemK : localizationScaleAction 2 w.right u * u⁻¹ ∈ K := by
    change SemidirectProduct.inl (localizationScaleAction 2 w.right u * u⁻¹) ∈ M
    rwa [← hcomm_eq]
  have hfix : localizationScaleAction 2 w.right u = u :=
    mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hK ▸ hmemK))
  let k : ℤ := Multiplicative.toAdd w.right
  have hunit_eq : ((localizationScaleUnit (2 : ℤ) ^ k : (Localization.Away (2 : ℤ))ˣ) :
      Localization.Away (2 : ℤ)) = 1 := by
    have h := congrArg Multiplicative.toAdd hfix
    rw [show w.right = Multiplicative.ofAdd k from rfl] at h
    simpa [u, localizationScaleAction_apply_ofAdd] using h
  have hrat_pow : (2 : ℚ) ^ k = 1 := by
    have hunit_rat : Units.map localizationAwayTwoToRat.toMonoidHom
        (localizationScaleUnit (2 : ℤ)) = Units.mk0 (2 : ℚ) (by norm_num) := by
      ext
      simpa using localizationAwayTwoToRat_intCast 2
    have h1 := congrArg localizationAwayTwoToRat hunit_eq
    have h2 : localizationAwayTwoToRat
        ((localizationScaleUnit (2 : ℤ) ^ k : (Localization.Away (2 : ℤ))ˣ) :
          Localization.Away (2 : ℤ)) =
        ((Units.map localizationAwayTwoToRat.toMonoidHom
          (localizationScaleUnit (2 : ℤ)) ^ k : ℚˣ) : ℚ) := by
      rw [← map_zpow]; rfl
    rw [h2, hunit_rat, map_one] at h1
    simpa [Units.val_zpow_eq_zpow_val] using h1
  -- Step 2: Deduce `w.right = 1` and hence `w.left = 1` from `K = ⊥`.
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : (0 : ℤ) < -k := neg_pos.mpr hlt
      have hpow : (1 : ℚ) < (2 : ℚ) ^ (-k) := one_lt_zpow₀ (by norm_num) hpos
      rw [zpow_neg, hrat_pow, inv_one] at hpow
      exact lt_irrefl 1 hpow
    · have hpow : (1 : ℚ) < (2 : ℚ) ^ k := one_lt_zpow₀ (by norm_num) hgt
      rw [hrat_pow] at hpow
      exact lt_irrefl 1 hpow
  have hright1 : w.right = 1 := Multiplicative.toAdd.injective hk0
  have hw_inl : w = SemidirectProduct.inl w.left := by
    ext
    · simp
    · simpa using hright1
  have hw_inl_mem : SemidirectProduct.inl w.left ∈ M := hw_inl ▸ hwM
  have hleft1 : w.left = 1 := Subgroup.mem_bot.mp (hK ▸ hw_inl_mem)
  exact Subgroup.mem_bot.mpr (SemidirectProduct.ext hleft1 hright1)

private lemma exists_odd_natCast_mem_of_ne_bot
    {K : Subgroup (Multiplicative (Localization.Away (2 : ℤ)))}
    (hK_ne : K ≠ ⊥)
    (hK_inv : ∀ (k : ℤ) {a : Multiplicative (Localization.Away (2 : ℤ))},
      a ∈ K → localizationScaleAction 2 (Multiplicative.ofAdd k) a ∈ K) :
    ∃ d : ℕ, Odd d ∧ Multiplicative.ofAdd ((d : ℤ) : Localization.Away (2 : ℤ)) ∈ K := by
  have hne_bot : ∃ a₀ ∈ K, a₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hK_ne (eq_bot_iff.mpr h)
  obtain ⟨a₀, ha₀K, ha₀_ne⟩ := hne_bot
  let x : Localization.Away (2 : ℤ) := Multiplicative.toAdd a₀
  have hx_ne : x ≠ 0 := fun hx0 ↦ ha₀_ne (Multiplicative.toAdd.injective hx0)
  obtain ⟨r₀, p, hr₀⟩ := IsLocalization.Away.surj (2 : ℤ) x
  have hp_ne : p ≠ 0 := fun hp0 ↦ hx_ne <| by
    have h0 := congrArg (· * (((localizationScaleUnit (2 : ℤ))⁻¹ ^ r₀ :
        (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)))
      (by simpa [hp0] using hr₀ :
        x * ((localizationScaleUnit (2 : ℤ) ^ r₀ : (Localization.Away (2 : ℤ))ˣ) :
          Localization.Away (2 : ℤ)) = 0)
    rwa [mul_assoc, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one, mul_one,
      zero_mul] at h0
  have hp_memK : Multiplicative.ofAdd (p : Localization.Away (2 : ℤ)) ∈ K := by
    have hact := hK_inv (r₀ : ℤ) ha₀K
    have heq : localizationScaleAction 2 (Multiplicative.ofAdd (r₀ : ℤ)) a₀ =
        Multiplicative.ofAdd (p : Localization.Away (2 : ℤ)) := by
      rw [show a₀ = Multiplicative.ofAdd x from rfl, localizationScaleAction_apply_ofAdd]
      congr 1
      simpa [zpow_natCast, mul_comm] using hr₀
    rwa [heq] at hact
  have hnatAbs_memK : Multiplicative.ofAdd ((p.natAbs : ℤ) : Localization.Away (2 : ℤ)) ∈ K := by
    rcases Int.natAbs_eq p with hpos | hneg
    · rwa [← hpos]
    · have hinv : Multiplicative.ofAdd (-(p : Localization.Away (2 : ℤ))) ∈ K :=
        K.inv_mem hp_memK
      have hcast : ((p.natAbs : ℤ) : Localization.Away (2 : ℤ)) =
          -(p : Localization.Away (2 : ℤ)) := by
        have : (p.natAbs : ℤ) = -p := by omega
        rw [this, Int.cast_neg]
      rwa [← hcast] at hinv
  obtain ⟨s, d, hd_odd, hpd⟩ := exists_eq_two_pow_mul_odd p.natAbs (Int.natAbs_ne_zero.mpr hp_ne)
  refine ⟨d, hd_odd, ?_⟩
  have hact := hK_inv (-(s : ℤ)) hnatAbs_memK
  have heq : localizationScaleAction 2 (Multiplicative.ofAdd (-(s : ℤ)))
      (Multiplicative.ofAdd ((p.natAbs : ℤ) : Localization.Away (2 : ℤ))) =
      Multiplicative.ofAdd ((d : ℤ) : Localization.Away (2 : ℤ)) := by
    rw [localizationScaleAction_apply_ofAdd]
    congr 1
    have hcast : ((p.natAbs : ℤ) : Localization.Away (2 : ℤ)) =
        ((localizationScaleUnit (2 : ℤ) ^ (s : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
          Localization.Away (2 : ℤ)) * ((d : ℤ) : Localization.Away (2 : ℤ)) := by
      rw [hpd]
      simp [zpow_natCast]
    rw [hcast, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]
  rwa [heq] at hact

private lemma finite_quotient_of_odd_natCast_mem
    {K : Subgroup (Multiplicative (Localization.Away (2 : ℤ)))}
    {d : ℕ} (hd_odd : Odd d)
    (hd_memK : Multiplicative.ofAdd ((d : ℤ) : Localization.Away (2 : ℤ)) ∈ K)
    (hK_inv : ∀ (k : ℤ) {a : Multiplicative (Localization.Away (2 : ℤ))},
      a ∈ K → localizationScaleAction 2 (Multiplicative.ofAdd k) a ∈ K) :
    Finite (Multiplicative (Localization.Away (2 : ℤ)) ⧸ K) := by
  let A := Multiplicative (Localization.Away (2 : ℤ))
  have hd_pos : 0 < d := by
    obtain ⟨t, ht⟩ := hd_odd
    omega
  let f : Multiplicative ℤ →* A ⧸ K :=
    (QuotientGroup.mk' K).comp
      (AddMonoidHom.toMultiplicative (Int.castAddHom (Localization.Away (2 : ℤ))))
  have hf_d : f (Multiplicative.ofAdd (d : ℤ)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hd_memK
  -- Step 1: Show `ℤ → A ⧸ K` is surjective using Bézout's identity for `gcd(2^r, d) = 1`.
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    let y : Localization.Away (2 : ℤ) := Multiplicative.toAdd a
    obtain ⟨r, m, hrm⟩ := IsLocalization.Away.surj (2 : ℤ) y
    have hcop : Nat.Coprime (2 ^ r) d := (Nat.coprime_two_left.mpr hd_odd).pow_left r
    have hgcd : Int.gcd ((2 ^ r : ℕ) : ℤ) (d : ℤ) = 1 := by
      simpa [Int.gcd] using hcop
    let u : ℤ := Int.gcdA ((2 ^ r : ℕ) : ℤ) (d : ℤ)
    let v : ℤ := Int.gcdB ((2 ^ r : ℕ) : ℤ) (d : ℤ)
    have hbez : ((2 ^ r : ℕ) : ℤ) * u + (d : ℤ) * v = 1 := by
      have := Int.gcd_eq_gcd_ab ((2 ^ r : ℕ) : ℤ) (d : ℤ)
      rw [hgcd] at this
      exact this.symm
    refine ⟨Multiplicative.ofAdd (m * u), ?_⟩
    change ((Multiplicative.ofAdd ((m * u : ℤ) : Localization.Away (2 : ℤ)) : A) : A ⧸ K) =
      (a : A ⧸ K)
    rw [QuotientGroup.eq]
    have hdiff_mem :
        Multiplicative.ofAdd (y - ((m * u : ℤ) : Localization.Away (2 : ℤ))) ∈ K := by
      have h2inv_d : Multiplicative.ofAdd
          (((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) : (Localization.Away (2 : ℤ))ˣ) :
            Localization.Away (2 : ℤ)) * ((d : ℤ) : Localization.Away (2 : ℤ))) ∈ K := by
        have hact := hK_inv (-(r : ℤ)) hd_memK
        rwa [localizationScaleAction_apply_ofAdd] at hact
      have hzpow_mem := K.zpow_mem h2inv_d (m * v)
      have hy_diff : y - ((m * u : ℤ) : Localization.Away (2 : ℤ)) =
          ((m * v : ℤ) : Localization.Away (2 : ℤ)) *
            (((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) : (Localization.Away (2 : ℤ))ˣ) :
              Localization.Away (2 : ℤ)) * ((d : ℤ) : Localization.Away (2 : ℤ))) := by
        have hbez' : ((2 : Localization.Away (2 : ℤ)) ^ r) * (u : Localization.Away (2 : ℤ)) +
            ((d : ℤ) : Localization.Away (2 : ℤ)) * (v : Localization.Away (2 : ℤ)) = 1 := by
          have h := congrArg (Int.cast : ℤ → Localization.Away (2 : ℤ)) hbez
          simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h
        have hrm' : y * ((localizationScaleUnit (2 : ℤ) ^ (r : ℤ) :
            (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)) =
            (m : Localization.Away (2 : ℤ)) := by
          simpa [zpow_natCast] using hrm
        have hy_eq : y = (m : Localization.Away (2 : ℤ)) *
            ((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) : (Localization.Away (2 : ℤ))ˣ) :
              Localization.Away (2 : ℤ)) := by
          calc y = y * (((localizationScaleUnit (2 : ℤ) ^ (r : ℤ) :
                  (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)) *
                ((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) :
                  (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ))) := by
                rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
                  mul_one]
            _ = (m : Localization.Away (2 : ℤ)) *
                ((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) :
                  (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)) := by
                rw [← mul_assoc, hrm']
        have h1 : y = y * (((2 : Localization.Away (2 : ℤ)) ^ r) *
            (u : Localization.Away (2 : ℤ)) +
            ((d : ℤ) : Localization.Away (2 : ℤ)) * (v : Localization.Away (2 : ℤ))) := by
          rw [hbez', mul_one]
        calc y - ((m * u : ℤ) : Localization.Away (2 : ℤ))
            = (y * ((2 : Localization.Away (2 : ℤ)) ^ r)) * (u : Localization.Away (2 : ℤ)) +
                y * (((d : ℤ) : Localization.Away (2 : ℤ)) * (v : Localization.Away (2 : ℤ))) -
                ((m : Localization.Away (2 : ℤ)) * (u : Localization.Away (2 : ℤ))) := by
              conv_lhs => rw [h1]
              rw [Int.cast_mul]; ring
          _ = y * (((d : ℤ) : Localization.Away (2 : ℤ)) *
                (v : Localization.Away (2 : ℤ))) := by
              have hrm2 : y * ((2 : Localization.Away (2 : ℤ)) ^ r) =
                  (m : Localization.Away (2 : ℤ)) := by simpa using hrm
              rw [hrm2]; ring
          _ = ((m * v : ℤ) : Localization.Away (2 : ℤ)) *
                (((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) :
                  (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)) *
                  ((d : ℤ) : Localization.Away (2 : ℤ))) := by
              rw [hy_eq, Int.cast_mul]; ring
      have hzpow_eq : (Multiplicative.ofAdd
          (((localizationScaleUnit (2 : ℤ) ^ (-(r : ℤ)) : (Localization.Away (2 : ℤ))ˣ) :
            Localization.Away (2 : ℤ)) * ((d : ℤ) : Localization.Away (2 : ℤ)))) ^ (m * v) =
          Multiplicative.ofAdd (y - ((m * u : ℤ) : Localization.Away (2 : ℤ))) := by
        rw [hy_diff]
        apply Multiplicative.toAdd.injective
        simp [zsmul_eq_mul]
      rwa [← hzpow_eq]
    have heq_mul : (Multiplicative.ofAdd ((m * u : ℤ) : Localization.Away (2 : ℤ)))⁻¹ * a =
        Multiplicative.ofAdd (y - ((m * u : ℤ) : Localization.Away (2 : ℤ))) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
      simp [y, sub_eq_add_neg, add_comm]
    rwa [heq_mul]
  -- Step 2: Reduce modulo `d` to obtain a surjection `Fin d → A ⧸ K`.
  let g : Fin d → A ⧸ K := fun i ↦ f (Multiplicative.ofAdd (i.1 : ℤ))
  refine Finite.of_surjective g fun q ↦ ?_
  obtain ⟨z, rfl⟩ := hf_surj q
  let n : ℤ := Multiplicative.toAdd z
  have hrem_nonneg : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hd_pos.ne')
  have hrem_lt : n % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hd_pos)
  let i : Fin d := ⟨(n % (d : ℤ)).toNat, by omega⟩
  refine ⟨i, ?_⟩
  have hdecomp : n = (d : ℤ) * (n / (d : ℤ)) + (i.1 : ℤ) := by
    have hcast : (i.1 : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    rw [hcast]
    exact (Int.mul_ediv_add_emod n (d : ℤ)).symm
  have hz_eq : z = (Multiplicative.ofAdd (d : ℤ)) ^ (n / (d : ℤ)) *
      Multiplicative.ofAdd (i.1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
    rw [mul_comm (n / (d : ℤ))]
    exact hdecomp
  rw [hz_eq, map_mul, map_zpow, hf_d, one_zpow, one_mul]

private lemma residuallyFinite_quotient_semidirect_two
    (M : Subgroup (Multiplicative (Localization.Away (2 : ℤ)) ⋊[localizationScaleAction 2]
      Multiplicative ℤ))
    [M.Normal] :
    Group.ResiduallyFinite
      ((Multiplicative (Localization.Away (2 : ℤ)) ⋊[localizationScaleAction 2]
        Multiplicative ℤ) ⧸ M) := by
  let A := Multiplicative (Localization.Away (2 : ℤ))
  let B := Multiplicative ℤ
  let G := A ⋊[localizationScaleAction 2] B
  let K : Subgroup A := M.comap SemidirectProduct.inl
  by_cases hK : K = ⊥
  · -- Case 1: `M ∩ A = 1` forces `M = 1`, so `G ⧸ M ≃* BS(1, 2)` is residually finite.
    have hM_bot : M = ⊥ := eq_bot_of_comap_inl_eq_bot M hK
    have h2 : (2 : ℤ) ≠ 0 := by decide
    have e : G ⧸ M ≃* BaumslagSolitar 1 2 :=
      (QuotientGroup.quotientMulEquivOfEq hM_bot).trans
        ((QuotientGroup.quotientBot).trans (oneRightMulEquiv h2).symm)
    exact (MulEquiv.residuallyFinite_iff e).mpr (instResiduallyFiniteOneLeft 2)
  · -- Case 2: `M ∩ A ≠ 1` makes `A ⧸ K` finite, so `G ⧸ M` is a quotient of a polycyclic group.
    have hK_inv : ∀ (k : ℤ) {a : A},
        a ∈ K → localizationScaleAction 2 (Multiplicative.ofAdd k) a ∈ K := by
      intro k a ha
      change SemidirectProduct.inl (localizationScaleAction 2 (Multiplicative.ofAdd k) a) ∈ M
      rw [SemidirectProduct.inl_aut, map_inv SemidirectProduct.inr]
      exact ‹M.Normal›.conj_mem _ ha _
    obtain ⟨d, hd_odd, hd_memK⟩ := exists_odd_natCast_mem_of_ne_bot hK hK_inv
    have hAK_fin : Finite (A ⧸ K) := finite_quotient_of_odd_natCast_mem hd_odd hd_memK hK_inv
    let R : Subgroup G := SemidirectProduct.inl.range
    have hR_norm : R.Normal := by
      change SemidirectProduct.inl.range.Normal
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      exact MonoidHom.normal_ker _
    let I : Subgroup G := M ⊓ R
    have hI_norm : I.Normal := Subgroup.normal_inf_normal M R
    let Q := G ⧸ I
    let πI : G →* Q := QuotientGroup.mk' I
    let Rbar : Subgroup Q := R.map πI
    have hRbar_norm : Rbar.Normal := ⟨fun y hy q ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective I q
      exact ⟨g * x * g⁻¹, hR_norm.conj_mem x hx g, by rw [map_mul, map_mul, map_inv]⟩⟩
    have hRbar_fin : Finite Rbar := by
      let θ : A →* Rbar := (πI.comp SemidirectProduct.inl).codRestrict Rbar fun a ↦
        ⟨SemidirectProduct.inl a, ⟨a, rfl⟩, rfl⟩
      let ψ : A ⧸ K →* Rbar := QuotientGroup.lift K θ fun a ha ↦ Subtype.ext <| by
        change πI (SemidirectProduct.inl a) = 1
        exact (QuotientGroup.eq_one_iff _).mpr ⟨ha, ⟨a, rfl⟩⟩
      refine Finite.of_surjective ψ ?_
      rintro ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩⟩
      exact ⟨QuotientGroup.mk a, rfl⟩
    have hRbar_comm : IsMulCommutative Rbar := by
      refine ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩
      obtain ⟨_, ⟨a, rfl⟩, hx⟩ := x.2
      obtain ⟨_, ⟨b, rfl⟩, hy⟩ := y.2
      change x.1 * y.1 = y.1 * x.1
      rw [← hx, ← hy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm a b]
    have hRbar_poly : Group.IsPolycyclic Rbar := Group.IsPolycyclic.of_finite_isSolvable
    have hQR_poly : Group.IsPolycyclic (Q ⧸ Rbar) := by
      have e1 : Q ⧸ Rbar ≃* G ⧸ R :=
        QuotientGroup.quotientQuotientEquivQuotient I R inf_le_right
      have hker : SemidirectProduct.rightHom.ker = R :=
        SemidirectProduct.range_inl_eq_ker_rightHom.symm
      have e2 : G ⧸ R ≃* B :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
            SemidirectProduct.rightHom_surjective)
      exact (Group.isPolycyclic_congr (e1.trans e2)).mpr inferInstance
    have hQ_poly : Group.IsPolycyclic Q := Group.IsPolycyclic.of_normal_of_quotient Rbar
    let qmap : Q →* G ⧸ M := QuotientGroup.map I M (MonoidHom.id G) (fun _ hx ↦ hx.1)
    have hqmap_surj : Function.Surjective qmap := by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk g, rfl⟩
    have : Group.IsPolycyclic (G ⧸ M) := Group.IsPolycyclic.of_surjective qmap hqmap_surj
    exact Group.IsPolycyclic.isERF.isCyclicSubgroupSeparable.residuallyFinite

/-- Every quotient of `BaumslagSolitar 1 2` is residually finite. Together with
`BaumslagSolitar.not_isERF_one_two`, this shows that the nilpotency hypothesis in
`Group.isERF_iff_forall_residuallyFinite_quotient` cannot be weakened to solvability. -/
theorem residuallyFinite_quotient_one_two (N : Subgroup (BaumslagSolitar 1 2)) [N.Normal] :
    Group.ResiduallyFinite (BaumslagSolitar 1 2 ⧸ N) := by
  have h2 : (2 : ℤ) ≠ 0 := by decide
  let e := oneRightMulEquiv h2
  let M := N.map e.toMonoidHom
  have hM_norm : M.Normal := MulEquiv.normal_map_iff.mpr ‹N.Normal›
  let qEquiv : BaumslagSolitar 1 2 ⧸ N ≃*
      (Multiplicative (Localization.Away (2 : ℤ)) ⋊[localizationScaleAction 2]
        Multiplicative ℤ) ⧸ M :=
    (QuotientGroup.map N M e.toMonoidHom (Subgroup.le_comap_map e.toMonoidHom N)).toMulEquiv
      (QuotientGroup.map M N e.symm.toMonoidHom (by
        rintro _ ⟨x, hx, rfl⟩
        simpa using hx))
      (MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun x ↦ by simp [e])
      (MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun x ↦ by simp [e])
  exact (MulEquiv.residuallyFinite_iff qEquiv).mpr (residuallyFinite_quotient_semidirect_two M)

end BaumslagSolitar
