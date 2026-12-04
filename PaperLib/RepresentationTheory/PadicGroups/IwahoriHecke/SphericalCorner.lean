module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs
public import PaperLib.RepresentationTheory.Reductive.Satake
public import PaperLib.RepresentationTheory.Reductive.Spherical
public import TauCeti.NumberTheory.HeckeRing.Degree

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# General Open-Subgroup Spherical Idempotents and the Hecke Corner Isomorphism

For any topological group `G` and nested open subgroups `I ≤ K` with `K` compact, the relative index
`[K : I] = Subgroup.relIndex I.toSubgroup K.toSubgroup` is finite and nonzero
(`openSubgroupCorner_one_le_relIndex`). Whenever a unit `u_KI : Rˣ` in a commutative ring `R`
represents `[K : I]`, we construct the normalized indicator element
`PadicGroups.openSubgroupSphericalIdem` in `𝕋 (⊤ : Submonoid G) I.toSubgroup R`, prove its
idempotence `PadicGroups.isIdempotentElem_openSubgroupSphericalIdem` via the faithful right action
on `LeftCosetModule`, and establish the canonical `R`-algebra isomorphism
`PadicGroups.openSubgroupCornerAlgEquiv` identifying `e_K 𝕋 (⊤) I R e_K` with the `K`-spherical
Hecke algebra `𝕋 (⊤ : Submonoid G) K.toSubgroup R`.
-/

@[expose] public section

namespace PadicGroups

open DoubleCoset
open scoped Pointwise HeckeCosetModule

/-! ### 1. General Open-Subgroup Spherical Idempotent and Corner Algebra Isomorphism -/

section OpenSubgroupCorner

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For an open subgroup `I` and compact open subgroup `K` of `G`, the quotient `K / (I ∩ K)` is
finite. -/
theorem openSubgroupCorner_finite_quotient (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) := by
  have _ : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp hK
  have hopen : IsOpen ((I.toSubgroup.subgroupOf K.toSubgroup : Subgroup K.toSubgroup) :
      Set K.toSubgroup) :=
    Subgroup.subgroupOf_isOpen K.toSubgroup I.toSubgroup I.isOpen
  exact Subgroup.quotient_finite_of_isOpen _ hopen

/-- For any open subgroup `I` and compact open subgroup `K` of a topological group `G`, the
relative index `Subgroup.relIndex I.toSubgroup K.toSubgroup` is nonzero. -/
theorem openSubgroupCorner_relIndex_ne_zero (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    Subgroup.relIndex I.toSubgroup K.toSubgroup ≠ 0 := by
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  exact Subgroup.index_ne_zero_of_finite

/-- The relative index `[K : I]` of open subgroups with `K` compact satisfies `1 ≤ [K : I]`. -/
theorem openSubgroupCorner_one_le_relIndex (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    1 ≤ Subgroup.relIndex I.toSubgroup K.toSubgroup :=
  Nat.pos_of_ne_zero (openSubgroupCorner_relIndex_ne_zero I K hK)

/-- Finite fiber of left `I`-cosets lying over a fixed left `K`-coset `qK`. -/
noncomputable def openSubgroupCornerCosetFiber (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G))
    (qK : HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup) :
    Finset (HeckeCoset (⊤ : Submonoid G) ⊥ I.toSubgroup) := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  exact Finset.univ.image
    (Quotient.lift
      (fun k : K.toSubgroup ↦
        HeckeCoset.mk ⊥ I.toSubgroup ⟨(qK.rep : G) * (k : G), Submonoid.mem_top _⟩)
      (fun k₁ k₂ h ↦ by
        rw [HeckeCoset.mk_bot_eq_mk_bot]
        have hk : (k₁⁻¹ * k₂ : K.toSubgroup) ∈ I.toSubgroup.subgroupOf K.toSubgroup :=
          QuotientGroup.leftRel_apply.mp h
        have hval : ((qK.rep : G) * (k₁ : G))⁻¹ * ((qK.rep : G) * (k₂ : G)) =
            (k₁ : G)⁻¹ * (k₂ : G) := by
          group
        rw [hval]
        exact Subgroup.mem_subgroupOf.mp hk))

/-- Membership in `openSubgroupCornerCosetFiber`: a left `I`-coset lies in the fiber over `qK`
iff its canonical projection to `G / K` equals `qK`. -/
@[simp]
theorem mem_openSubgroupCornerCosetFiber_iff {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    {qK : HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup}
    {x : HeckeCoset (⊤ : Submonoid G) ⊥ I.toSubgroup} :
    x ∈ openSubgroupCornerCosetFiber I K hK qK ↔
      HeckeCoset.map le_rfl le_rfl hIK x = qK := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  unfold openSubgroupCornerCosetFiber
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  induction x using HeckeCoset.induction with
  | h ξ =>
    rw [HeckeCoset.map_mk]
    constructor
    · rintro ⟨⟨k⟩, hk⟩
      change HeckeCoset.mk ⊥ I.toSubgroup ⟨(qK.rep : G) * (k : G), Submonoid.mem_top _⟩ =
        HeckeCoset.mk ⊥ I.toSubgroup ξ at hk
      have hmemI : ((qK.rep : G) * (k : G))⁻¹ * (ξ : G) ∈ I.toSubgroup :=
        HeckeCoset.mk_bot_eq_mk_bot.mp hk
      have hmemK : (qK.rep : G)⁻¹ * (ξ : G) ∈ K.toSubgroup := by
        have hrew : (qK.rep : G)⁻¹ * (ξ : G) =
            (k : G) * (((qK.rep : G) * (k : G))⁻¹ * (ξ : G)) := by
          group
        rw [hrew]
        exact K.toSubgroup.mul_mem k.2 (hIK hmemI)
      conv_rhs => rw [← HeckeCoset.mk_rep qK]
      symm
      exact HeckeCoset.mk_bot_eq_mk_bot.mpr hmemK
    · intro hmap
      have hmap' : HeckeCoset.mk ⊥ K.toSubgroup qK.rep =
          HeckeCoset.mk ⊥ K.toSubgroup (Submonoid.inclusion le_rfl ξ) := by
        rw [HeckeCoset.mk_rep]
        exact hmap.symm
      have hkK : (qK.rep : G)⁻¹ * (ξ : G) ∈ K.toSubgroup :=
        HeckeCoset.mk_bot_eq_mk_bot.mp hmap'
      refine ⟨QuotientGroup.mk ⟨(qK.rep : G)⁻¹ * (ξ : G), hkK⟩, ?_⟩
      change HeckeCoset.mk ⊥ I.toSubgroup
        ⟨(qK.rep : G) * ((qK.rep : G)⁻¹ * (ξ : G)), Submonoid.mem_top _⟩ =
        HeckeCoset.mk ⊥ I.toSubgroup ξ
      rw [HeckeCoset.mk_bot_eq_mk_bot]
      have h1 : ((qK.rep : G) * ((qK.rep : G)⁻¹ * (ξ : G)))⁻¹ * (ξ : G) = 1 := by
        group
      rw [h1]
      exact I.toSubgroup.one_mem

/-- Every fiber `openSubgroupCornerCosetFiber I K hK qK` has cardinality `[K : I]`. -/
@[simp]
theorem card_openSubgroupCornerCosetFiber (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G))
    (qK : HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup) :
    (openSubgroupCornerCosetFiber I K hK qK).card =
      Subgroup.relIndex I.toSubgroup K.toSubgroup := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  unfold openSubgroupCornerCosetFiber
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm
  · rintro ⟨k₁⟩ ⟨k₂⟩ h
    change HeckeCoset.mk ⊥ I.toSubgroup ⟨(qK.rep : G) * (k₁ : G), Submonoid.mem_top _⟩ =
      HeckeCoset.mk ⊥ I.toSubgroup ⟨(qK.rep : G) * (k₂ : G), Submonoid.mem_top _⟩ at h
    rw [HeckeCoset.mk_bot_eq_mk_bot] at h
    have hval : ((qK.rep : G) * (k₁ : G))⁻¹ * ((qK.rep : G) * (k₂ : G)) =
        (k₁ : G)⁻¹ * (k₂ : G) := by
      group
    rw [hval] at h
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr h)

/-- Finite set of `I`-double cosets `I \ K / I` contained in a compact open subgroup `K`. -/
noncomputable def openSubgroupCornerDoubleCosetsInSubgroup (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    Finset (HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup) := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  exact Finset.univ.image
    (Quotient.lift
      (fun k : K.toSubgroup ↦
        HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨(k : G), Submonoid.mem_top _⟩)
      (fun k₁ k₂ h ↦ by
        have hk : (k₁⁻¹ * k₂ : K.toSubgroup) ∈ I.toSubgroup.subgroupOf K.toSubgroup :=
          QuotientGroup.leftRel_apply.mp h
        symm
        refine HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr ?_)
        refine ⟨1, I.toSubgroup.one_mem, (k₁ : G)⁻¹ * (k₂ : G),
          Subgroup.mem_subgroupOf.mp hk, ?_⟩
        group))

/-- An `I`-double coset `D` lies in `openSubgroupCornerDoubleCosetsInSubgroup I K hK` iff its
representative lies in `K` (assuming `I ≤ K`). -/
@[simp]
theorem mem_openSubgroupCornerDoubleCosetsInSubgroup_iff {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    {D : HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup} :
    D ∈ openSubgroupCornerDoubleCosetsInSubgroup I K hK ↔ (D.rep : G) ∈ K.toSubgroup := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  unfold openSubgroupCornerDoubleCosetsInSubgroup
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k⟩, hk⟩
    change HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨(k : G), Submonoid.mem_top _⟩ = D at hk
    rw [← hk]
    have hmem := HeckeCoset.rep_mk_mem_doubleCoset (H₁ := I.toSubgroup) (H₂ := I.toSubgroup)
      (⟨(k : G), Submonoid.mem_top _⟩ : (⊤ : Submonoid G))
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    rw [heq]
    exact K.toSubgroup.mul_mem (K.toSubgroup.mul_mem (hIK hi₁) k.2) (hIK hi₂)
  · intro hrep
    refine ⟨QuotientGroup.mk ⟨(D.rep : G), hrep⟩, ?_⟩
    exact HeckeCoset.mk_rep D

/-- At `I = K`, `openSubgroupCornerDoubleCosetsInSubgroup K K hK` is the singleton `{1}`. -/
@[simp]
theorem openSubgroupCornerDoubleCosetsInSubgroup_self (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) :
    openSubgroupCornerDoubleCosetsInSubgroup K K hK = {1} := by
  classical
  ext D
  rw [mem_openSubgroupCornerDoubleCosetsInSubgroup_iff le_rfl hK, Finset.mem_singleton]
  constructor
  · intro hrep
    rw [← HeckeCoset.mk_rep D]
    exact HeckeCoset.mem_toSet_iff.mp (by rwa [HeckeCoset.toSet_one])
  · rintro rfl
    exact HeckeCoset.rep_one_mem

/-- Finite set of `I`-double cosets contained in a `K`-double coset `E`. -/
noncomputable def openSubgroupCornerDoubleCosetsOver (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    (E : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup) :
    Finset (HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup) := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  exact Finset.univ.image
    (fun p : DecompQuotient K.toSubgroup K.toSubgroup (E.rep : G) ×
        (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) ↦
      Quotient.lift
        (fun k : K.toSubgroup ↦
          HeckeCoset.mk I.toSubgroup I.toSubgroup
            ⟨(p.1.out : G) * (E.rep : G) * (k : G), Submonoid.mem_top _⟩)
        (fun k₁ k₂ h ↦ by
          have hk : (k₁⁻¹ * k₂ : K.toSubgroup) ∈ I.toSubgroup.subgroupOf K.toSubgroup :=
            QuotientGroup.leftRel_apply.mp h
          symm
          refine HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr ?_)
          refine ⟨1, I.toSubgroup.one_mem, (k₁ : G)⁻¹ * (k₂ : G),
            Subgroup.mem_subgroupOf.mp hk, ?_⟩
          group)
        p.2)

/-- An `I`-double coset `D` lies in `openSubgroupCornerDoubleCosetsOver I K hK E` iff its
projection to `K \ G / K` equals `E`. -/
@[simp]
theorem mem_openSubgroupCornerDoubleCosetsOver_iff {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {E : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup}
    {D : HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup} :
    D ∈ openSubgroupCornerDoubleCosetsOver I K hK E ↔
      HeckeCoset.map le_rfl hIK hIK D = E := by
  classical
  have _ : Finite (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    openSubgroupCorner_finite_quotient I K hK
  let _ : Fintype (K.toSubgroup ⧸ I.toSubgroup.subgroupOf K.toSubgroup) :=
    Fintype.ofFinite _
  unfold openSubgroupCornerDoubleCosetsOver
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, ⟨k⟩⟩, hD⟩
    rw [← hD]
    change HeckeCoset.map le_rfl hIK hIK
      (HeckeCoset.mk I.toSubgroup I.toSubgroup
        ⟨(j.out : G) * (E.rep : G) * (k : G), Submonoid.mem_top _⟩) = E
    rw [HeckeCoset.map_mk]
    conv_rhs => rw [← HeckeCoset.mk_rep E]
    refine HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr ?_)
    exact ⟨(j.out : G), j.out.2, (k : G), k.2, rfl⟩
  · intro hmap
    have hmap' : HeckeCoset.mk K.toSubgroup K.toSubgroup D.rep = E := by
      have hmk : HeckeCoset.map le_rfl hIK hIK
          (HeckeCoset.mk I.toSubgroup I.toSubgroup D.rep) = E := by
        rw [HeckeCoset.mk_rep]
        exact hmap
      rw [HeckeCoset.map_mk] at hmk
      exact hmk
    have hmemDC : (D.rep : G) ∈
        DoubleCoset.doubleCoset (E.rep : G) (K.toSubgroup : Set G) K.toSubgroup := by
      rw [← hmap', HeckeCoset.doubleCoset_rep_mk]
      exact DoubleCoset.mem_doubleCoset_self K.toSubgroup K.toSubgroup (D.rep : G)
    have horb : HeckeCoset.mk ⊥ K.toSubgroup D.rep ∈
        HeckeCoset.smulOrbit K.toSubgroup E.rep ⟨1, Submonoid.mem_top 1⟩ := by
      rw [HeckeCoset.mk_bot_mem_smulOrbit_iff]
      simpa using hmemDC
    obtain ⟨j, hj⟩ := HeckeCoset.mem_smulOrbit.mp horb
    have hkK : ((1 : G) * (j.out : G) * (E.rep : G))⁻¹ * (D.rep : G) ∈ K.toSubgroup :=
      HeckeCoset.mk_bot_eq_mk_bot.mp hj
    have hkK' : ((j.out : G) * (E.rep : G))⁻¹ * (D.rep : G) ∈ K.toSubgroup := by
      simpa [one_mul] using hkK
    refine ⟨(j, QuotientGroup.mk ⟨((j.out : G) * (E.rep : G))⁻¹ * (D.rep : G), hkK'⟩), ?_⟩
    change HeckeCoset.mk I.toSubgroup I.toSubgroup
      ⟨(j.out : G) * (E.rep : G) * (((j.out : G) * (E.rep : G))⁻¹ * (D.rep : G)),
        Submonoid.mem_top _⟩ = D
    have hsub : (⟨(j.out : G) * (E.rep : G) * (((j.out : G) * (E.rep : G))⁻¹ * (D.rep : G)),
        Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) = D.rep := by
      apply Subtype.ext
      change (j.out : G) * (E.rep : G) * (((j.out : G) * (E.rep : G))⁻¹ * (D.rep : G)) =
        (D.rep : G)
      group
    rw [hsub, HeckeCoset.mk_rep]

/-- Over the unit double coset `1 ∈ K \ G / K`, `openSubgroupCornerDoubleCosetsOver` agrees with
`openSubgroupCornerDoubleCosetsInSubgroup`. -/
@[simp]
theorem openSubgroupCornerDoubleCosetsOver_one {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] :
    openSubgroupCornerDoubleCosetsOver I K hK
        (1 : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup) =
      openSubgroupCornerDoubleCosetsInSubgroup I K hK := by
  ext D
  rw [mem_openSubgroupCornerDoubleCosetsOver_iff hIK hK,
    mem_openSubgroupCornerDoubleCosetsInSubgroup_iff hIK hK]
  constructor
  · intro h1
    have hmk : HeckeCoset.mk K.toSubgroup K.toSubgroup D.rep = 1 := by
      have hm : HeckeCoset.map le_rfl hIK hIK
          (HeckeCoset.mk I.toSubgroup I.toSubgroup D.rep) = 1 := by
        rw [HeckeCoset.mk_rep]
        exact h1
      rw [HeckeCoset.map_mk] at hm
      exact hm
    have hmem : (D.rep : G) ∈
        (1 : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup).toSet :=
      HeckeCoset.mem_toSet_iff.mpr hmk
    rwa [HeckeCoset.toSet_one] at hmem
  · intro hrep
    have hmem : (D.rep : G) ∈
        (1 : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup).toSet := by
      rwa [HeckeCoset.toSet_one]
    have hmk : HeckeCoset.mk K.toSubgroup K.toSubgroup D.rep = 1 :=
      HeckeCoset.mem_toSet_iff.mp hmem
    conv_lhs => rw [← HeckeCoset.mk_rep D, HeckeCoset.map_mk]
    exact hmk

/-- The normalized spherical idempotent `e_K = [K : I]⁻¹ ∑_{D ⊆ K} [D]` in the open-subgroup
Hecke algebra `𝕋 (⊤ : Submonoid G) I.toSubgroup R`, parameterized by a unit `u_KI : Rˣ`
representing the relative index `[K : I]`. -/
noncomputable def openSubgroupSphericalIdem (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) {R : Type*} [CommRing R] (u_KI : Rˣ) :
    𝕋 (⊤ : Submonoid G) I.toSubgroup R :=
  ∑ D ∈ openSubgroupCornerDoubleCosetsInSubgroup I K hK,
    HeckeCosetModule.single R D (↑u_KI⁻¹ : R)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem finset_sum_hecke_apply {H : Subgroup G} {R : Type*} [CommRing R]
    {ι : Type*} (s : Finset ι) (f : ι → 𝕋 (⊤ : Submonoid G) H R)
    (D : HeckeCoset (⊤ : Submonoid G) H H) :
    (∑ i ∈ s, f i) D = ∑ i ∈ s, f i D := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, HeckeCosetModule.add_apply, ih]

/-- Coefficient of `openSubgroupSphericalIdem` on any `I`-double coset contained in `K`. -/
@[simp]
theorem openSubgroupSphericalIdem_apply_of_mem {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    {D : HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup}
    (hD : (D.rep : G) ∈ K.toSubgroup) :
    openSubgroupSphericalIdem I K hK u_KI D = (↑u_KI⁻¹ : R) := by
  classical
  have hmem : D ∈ openSubgroupCornerDoubleCosetsInSubgroup I K hK :=
    (mem_openSubgroupCornerDoubleCosetsInSubgroup_iff hIK hK).mpr hD
  unfold openSubgroupSphericalIdem
  rw [finset_sum_hecke_apply, Finset.sum_eq_single_of_mem D hmem]
  · simp
  · intro D' _ hne
    rw [HeckeCosetModule.single_apply]
    simp only [hne, ↓reduceIte]

/-- Coefficient of `openSubgroupSphericalIdem` vanishes on `I`-double cosets outside `K`. -/
@[simp]
theorem openSubgroupSphericalIdem_apply_of_notMem {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    {D : HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup}
    (hD : (D.rep : G) ∉ K.toSubgroup) :
    openSubgroupSphericalIdem I K hK u_KI D = 0 := by
  classical
  have hnot : D ∉ openSubgroupCornerDoubleCosetsInSubgroup I K hK := fun hm ↦
    hD ((mem_openSubgroupCornerDoubleCosetsInSubgroup_iff hIK hK).mp hm)
  unfold openSubgroupSphericalIdem
  rw [finset_sum_hecke_apply]
  refine Finset.sum_eq_zero fun D' hD' ↦ ?_
  have hne : D' ≠ D := fun h ↦ hnot (h ▸ hD')
  rw [HeckeCosetModule.single_apply]
  simp only [hne, ↓reduceIte]

/-- At `I = K` and `u_KK = 1`, `openSubgroupSphericalIdem K K hK 1` is the multiplicative identity
of `𝕋 (⊤ : Submonoid G) K.toSubgroup R`. -/
@[simp]
theorem openSubgroupSphericalIdem_self (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {R : Type*} [CommRing R] :
    openSubgroupSphericalIdem K K hK (1 : Rˣ) = 1 := by
  unfold openSubgroupSphericalIdem
  rw [openSubgroupCornerDoubleCosetsInSubgroup_self K hK, Finset.sum_singleton, inv_one,
    Units.val_one, HeckeCosetModule.one_def]

private noncomputable def cosetProjLinear {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (R : Type*) [CommRing R] :
    LeftCosetModule (⊤ : Submonoid G) I.toSubgroup R →ₗ[R]
      LeftCosetModule (⊤ : Submonoid G) K.toSubgroup R :=
  Finsupp.lmapDomain R R (HeckeCoset.map le_rfl le_rfl hIK)

private noncomputable def cosetAvgLinear (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) {R : Type*} [CommRing R] (u_KI : Rˣ) :
    LeftCosetModule (⊤ : Submonoid G) K.toSubgroup R →ₗ[R]
      LeftCosetModule (⊤ : Submonoid G) I.toSubgroup R :=
  Finsupp.linearCombination R fun qK : HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup ↦
    ∑ x ∈ openSubgroupCornerCosetFiber I K hK qK, Finsupp.single x (↑u_KI⁻¹ : R)

private theorem cosetAvgLinear_single (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) {R : Type*} [CommRing R] (u_KI : Rˣ)
    (qK : HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup) (c : R) :
    cosetAvgLinear I K hK u_KI (Finsupp.single qK c) =
      ∑ x ∈ openSubgroupCornerCosetFiber I K hK qK, Finsupp.single x (c * (↑u_KI⁻¹ : R)) := by
  simp only [cosetAvgLinear, Finsupp.linearCombination_single]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul]

private theorem cosetAvgLinear_apply {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (w : LeftCosetModule (⊤ : Submonoid G) K.toSubgroup R)
    (x : HeckeCoset (⊤ : Submonoid G) ⊥ I.toSubgroup) :
    cosetAvgLinear I K hK u_KI w x =
      w (HeckeCoset.map le_rfl le_rfl hIK x) * (↑u_KI⁻¹ : R) := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => simp [cosetAvgLinear]
  | add w₁ w₂ hw₁ hw₂ =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hw₁, hw₂, add_mul]
  | single qK c =>
    rw [cosetAvgLinear_single, Finset.sum_apply']
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq' (openSubgroupCornerCosetFiber I K hK qK) x]
    have hiff := mem_openSubgroupCornerCosetFiber_iff hIK hK (qK := qK) (x := x)
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.mp h₁).symm h₂
    · exact absurd (hiff.mpr h₂.symm) h₁
    · rw [zero_mul]

private theorem cosetProjLinear_comp_cosetAvgLinear {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    (m : LeftCosetModule (⊤ : Submonoid G) K.toSubgroup R) :
    cosetProjLinear hIK R (cosetAvgLinear I K hK u_KI m) = m := by
  induction m using Finsupp.induction_linear with
  | zero => simp [cosetAvgLinear, cosetProjLinear]
  | add m₁ m₂ hm₁ hm₂ => rw [map_add, map_add, hm₁, hm₂]
  | single qK c =>
    rw [cosetAvgLinear_single, map_sum]
    have hconst : ∀ x ∈ openSubgroupCornerCosetFiber I K hK qK,
        cosetProjLinear hIK R (Finsupp.single x (c * (↑u_KI⁻¹ : R))) =
          Finsupp.single qK (c * (↑u_KI⁻¹ : R)) := by
      intro x hx
      rw [cosetProjLinear, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        (mem_openSubgroupCornerCosetFiber_iff hIK hK).mp hx]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_openSubgroupCornerCosetFiber I K hK qK]
    rw [Finsupp.smul_single, nsmul_eq_mul, ← hu]
    refine congrArg (Finsupp.single qK) ?_
    calc
      (u_KI : R) * (c * (↑u_KI⁻¹ : R)) = c * ((u_KI : R) * (↑u_KI⁻¹ : R)) := by ring
      _ = c * 1 := by rw [Units.mul_inv]
      _ = c := mul_one c

private theorem biUnion_smulOrbit_doubleCosetsOver {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    [DecidableEq (HeckeCoset (⊤ : Submonoid G) ⊥ I.toSubgroup)]
    (E : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup)
    (qI : HeckeCoset (⊤ : Submonoid G) ⊥ I.toSubgroup) :
    (openSubgroupCornerDoubleCosetsOver I K hK E).biUnion
        (fun D ↦ HeckeCoset.smulOrbit I.toSubgroup D.rep qI.rep) =
      (HeckeCoset.smulOrbit K.toSubgroup E.rep
          (HeckeCoset.map le_rfl le_rfl hIK qI).rep).biUnion
        (fun zK ↦ openSubgroupCornerCosetFiber I K hK zK) := by
  ext x
  simp only [Finset.mem_biUnion]
  have hqK_eq : HeckeCoset.mk ⊥ K.toSubgroup (HeckeCoset.map le_rfl le_rfl hIK qI).rep =
      HeckeCoset.mk ⊥ K.toSubgroup qI.rep := by
    rw [HeckeCoset.mk_rep]
    conv_lhs => rw [← HeckeCoset.mk_rep qI, HeckeCoset.map_mk]
    rfl
  constructor
  · rintro ⟨D, hD, hxD⟩
    have hDE : HeckeCoset.map le_rfl hIK hIK D = E :=
      (mem_openSubgroupCornerDoubleCosetsOver_iff hIK hK).mp hD
    have hD_in_E : (D.rep : G) ∈
        DoubleCoset.doubleCoset (E.rep : G) (K.toSubgroup : Set G) K.toSubgroup := by
      have hmk : HeckeCoset.mk K.toSubgroup K.toSubgroup D.rep = E := by
        have hm : HeckeCoset.map le_rfl hIK hIK
            (HeckeCoset.mk I.toSubgroup I.toSubgroup D.rep) = E := by
          rw [HeckeCoset.mk_rep]
          exact hDE
        rw [HeckeCoset.map_mk] at hm
        exact hm
      rw [← hmk, HeckeCoset.doubleCoset_rep_mk]
      exact DoubleCoset.mem_doubleCoset_self K.toSubgroup K.toSubgroup (D.rep : G)
    have hx_in_D : (qI.rep : G)⁻¹ * (x.rep : G) ∈
        DoubleCoset.doubleCoset (D.rep : G) (I.toSubgroup : Set G) I.toSubgroup :=
      HeckeCoset.mk_bot_mem_smulOrbit_iff.mp (by rwa [HeckeCoset.mk_rep])
    obtain ⟨i₁, hi₁, i₂, hi₂, hzx⟩ := DoubleCoset.mem_doubleCoset.mp hx_in_D
    obtain ⟨k₁, hk₁, k₂, hk₂, hdE⟩ := DoubleCoset.mem_doubleCoset.mp hD_in_E
    have hx_in_E : (qI.rep : G)⁻¹ * (x.rep : G) ∈
        DoubleCoset.doubleCoset (E.rep : G) (K.toSubgroup : Set G) K.toSubgroup := by
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨i₁ * k₁, K.toSubgroup.mul_mem (hIK hi₁) hk₁,
         k₂ * i₂, K.toSubgroup.mul_mem hk₂ (hIK hi₂), ?_⟩
      rw [hzx, hdE]
      group
    refine ⟨HeckeCoset.map le_rfl le_rfl hIK x, ?_,
      (mem_openSubgroupCornerCosetFiber_iff hIK hK).mpr rfl⟩
    rw [HeckeCoset.smulOrbit_congr E.rep hqK_eq]
    have hmapx : HeckeCoset.map le_rfl le_rfl hIK x = HeckeCoset.mk ⊥ K.toSubgroup x.rep := by
      conv_lhs => rw [← HeckeCoset.mk_rep x, HeckeCoset.map_mk]
      rfl
    rw [hmapx, HeckeCoset.mk_bot_mem_smulOrbit_iff]
    exact hx_in_E
  · rintro ⟨zK, hzK, hxz⟩
    have hzK_eq : zK = HeckeCoset.map le_rfl le_rfl hIK x :=
      ((mem_openSubgroupCornerCosetFiber_iff hIK hK).mp hxz).symm
    rw [hzK_eq, HeckeCoset.smulOrbit_congr E.rep hqK_eq] at hzK
    have hmapx : HeckeCoset.map le_rfl le_rfl hIK x = HeckeCoset.mk ⊥ K.toSubgroup x.rep := by
      conv_lhs => rw [← HeckeCoset.mk_rep x, HeckeCoset.map_mk]
      rfl
    rw [hmapx, HeckeCoset.mk_bot_mem_smulOrbit_iff] at hzK
    set g : (⊤ : Submonoid G) := ⟨(qI.rep : G)⁻¹ * (x.rep : G), Submonoid.mem_top _⟩
    refine ⟨HeckeCoset.mk I.toSubgroup I.toSubgroup g, ?_, ?_⟩
    · rw [mem_openSubgroupCornerDoubleCosetsOver_iff hIK hK, HeckeCoset.map_mk]
      conv_rhs => rw [← HeckeCoset.mk_rep E]
      exact HeckeCoset.mk_eq_mk_of_mem hzK
    · have hxmem : HeckeCoset.mk ⊥ I.toSubgroup x.rep ∈
          HeckeCoset.smulOrbit I.toSubgroup
            (HeckeCoset.mk I.toSubgroup I.toSubgroup g).rep qI.rep :=
        HeckeCoset.mk_bot_mem_smulOrbit_iff.mpr (HeckeCoset.mem_doubleCoset_rep_mk g)
      rwa [HeckeCoset.mk_rep] at hxmem

/-- `R`-linear inflation map `𝕋 (⊤) K R →ₗ[R] 𝕋 (⊤) I R` sending `[E]` to
`[K : I]⁻¹ ∑_{D ⊆ E} [D]`. -/
noncomputable def openSubgroupCornerInflateLinear (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ) :
    𝕋 (⊤ : Submonoid G) K.toSubgroup R →ₗ[R] 𝕋 (⊤ : Submonoid G) I.toSubgroup R where
  toFun f := f.sum fun E c ↦
    c • ∑ D ∈ openSubgroupCornerDoubleCosetsOver I K hK E,
      HeckeCosetModule.single R D (↑u_KI⁻¹ : R)
  map_add' _ _ :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' r f :=
    (HeckeCosetModule.sum_smul_index r f
      (fun E c ↦ c • ∑ D ∈ openSubgroupCornerDoubleCosetsOver I K hK E,
        HeckeCosetModule.single R D (↑u_KI⁻¹ : R))
      (fun _ ↦ zero_smul R _)).trans <|
      (Finset.sum_congr rfl fun E _ ↦ mul_smul r (f E) _).trans
        Finset.smul_sum.symm

private theorem inflateLinear_single (I K : OpenSubgroup G)
    (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (E : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup) (c : R) :
    openSubgroupCornerInflateLinear I K hK u_KI (HeckeCosetModule.single R E c) =
      c • ∑ D ∈ openSubgroupCornerDoubleCosetsOver I K hK E,
        HeckeCosetModule.single R D (↑u_KI⁻¹ : R) :=
  HeckeCosetModule.sum_single_index R (D := E) (b := c)
    (F := fun E' c' ↦ c' • ∑ D ∈ openSubgroupCornerDoubleCosetsOver I K hK E',
      HeckeCosetModule.single R D (↑u_KI⁻¹ : R))
    (zero_smul R _)

/-- Inflation sends the unit of `𝕋 (⊤) K R` to `openSubgroupSphericalIdem`. -/
theorem openSubgroupCornerInflateLinear_one {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ) :
    openSubgroupCornerInflateLinear I K hK u_KI 1 =
      openSubgroupSphericalIdem I K hK u_KI := by
  rw [HeckeCosetModule.one_def, inflateLinear_single, one_smul]
  unfold openSubgroupSphericalIdem
  rw [openSubgroupCornerDoubleCosetsOver_one hIK hK]

private theorem op_inflateLinear_smul {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (f : 𝕋 (⊤ : Submonoid G) K.toSubgroup R)
    (m : LeftCosetModule (⊤ : Submonoid G) I.toSubgroup R) :
    MulOpposite.op (openSubgroupCornerInflateLinear I K hK u_KI f) • m =
      cosetAvgLinear I K hK u_KI (MulOpposite.op f • cosetProjLinear hIK R m) := by
  classical
  induction f using HeckeCosetModule.induction_linear with
  | h0 =>
    rw [map_zero, MulOpposite.op_zero, zero_smul, MulOpposite.op_zero, zero_smul, map_zero]
  | hadd f₁ f₂ hf₁ hf₂ =>
    rw [map_add, MulOpposite.op_add, LeftCosetModule.add_smul, hf₁, hf₂,
      MulOpposite.op_add, LeftCosetModule.add_smul, map_add]
  | hsingle E c =>
    induction m using Finsupp.induction_linear with
    | zero =>
      rw [smul_zero, map_zero, smul_zero, map_zero]
    | add m₁ m₂ hm₁ hm₂ =>
      rw [smul_add, hm₁, hm₂, map_add, smul_add, map_add]
    | single qI b =>
      rw [inflateLinear_single, MulOpposite.op_smul, smul_assoc]
      have hproj : cosetProjLinear hIK R (Finsupp.single qI b) =
          Finsupp.single (HeckeCoset.map le_rfl le_rfl hIK qI) b :=
        Finsupp.mapDomain_single
      rw [hproj, LeftCosetModule.single_smul_single, map_sum]
      have hsum_op :
          MulOpposite.op
              (∑ D ∈ openSubgroupCornerDoubleCosetsOver I K hK E,
                HeckeCosetModule.single R D (↑u_KI⁻¹ : R)) •
              Finsupp.single qI b =
            ∑ D ∈ openSubgroupCornerDoubleCosetsOver I K hK E,
              ∑ x ∈ HeckeCoset.smulOrbit I.toSubgroup D.rep qI.rep,
                Finsupp.single x (b * (↑u_KI⁻¹ : R)) := by
        have hop_sum : ∀ s : Finset (HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup),
            MulOpposite.op (∑ D ∈ s, HeckeCosetModule.single R D (↑u_KI⁻¹ : R)) •
                Finsupp.single qI b =
              ∑ D ∈ s, MulOpposite.op (HeckeCosetModule.single R D (↑u_KI⁻¹ : R)) •
                Finsupp.single qI b := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons d t _ ih =>
            rw [Finset.sum_cons, Finset.sum_cons, MulOpposite.op_add,
              LeftCosetModule.add_smul, ih]
        rw [hop_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        exact LeftCosetModule.single_smul_single D qI (↑u_KI⁻¹ : R) b
      rw [hsum_op]
      have hdisj₁ :
          ((openSubgroupCornerDoubleCosetsOver I K hK E :
            Finset (HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup)) :
              Set (HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup)).PairwiseDisjoint
            (fun D ↦ HeckeCoset.smulOrbit I.toSubgroup D.rep qI.rep) := by
        intro D₁ _ D₂ _ hne
        refine HeckeCoset.smulOrbit_disjoint qI.rep ?_
        rwa [HeckeCoset.mk_rep, HeckeCoset.mk_rep]
      have hdisj₂ :
          ((HeckeCoset.smulOrbit K.toSubgroup E.rep
              (HeckeCoset.map le_rfl le_rfl hIK qI).rep :
            Finset (HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup)) :
              Set (HeckeCoset (⊤ : Submonoid G) ⊥ K.toSubgroup)).PairwiseDisjoint
            (fun zK ↦ openSubgroupCornerCosetFiber I K hK zK) := by
        intro z₁ _ z₂ _ hne
        change Disjoint (openSubgroupCornerCosetFiber I K hK z₁)
          (openSubgroupCornerCosetFiber I K hK z₂)
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne (((mem_openSubgroupCornerCosetFiber_iff hIK hK).mp hx₁).symm.trans
          ((mem_openSubgroupCornerCosetFiber_iff hIK hK).mp hx₂))
      rw [← Finset.sum_biUnion hdisj₁, biUnion_smulOrbit_doubleCosetsOver hIK hK E qI,
        Finset.sum_biUnion hdisj₂, Finset.smul_sum]
      refine Finset.sum_congr rfl fun zK _ ↦ ?_
      rw [cosetAvgLinear_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul]
      exact congrArg (Finsupp.single x) (by ring)

/-- Action of `openSubgroupSphericalIdem` on a left `I`-coset basis vector averages uniformly
across the `[K : I]` left `I`-cosets in its ambient left `K`-coset. -/
theorem openSubgroupSphericalIdem_smul_single {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (qI : HeckeCoset (⊤ : Submonoid G) ⊥ I.toSubgroup) (c : R) :
    MulOpposite.op (openSubgroupSphericalIdem I K hK u_KI) • Finsupp.single qI c =
      ∑ x ∈ openSubgroupCornerCosetFiber I K hK (HeckeCoset.map le_rfl le_rfl hIK qI),
        Finsupp.single x (c * (↑u_KI⁻¹ : R)) := by
  have _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K hK
  rw [← openSubgroupCornerInflateLinear_one hIK hK u_KI, op_inflateLinear_smul hIK hK u_KI 1]
  have hproj : cosetProjLinear hIK R (Finsupp.single qI c) =
      Finsupp.single (HeckeCoset.map le_rfl le_rfl hIK qI) c :=
    Finsupp.mapDomain_single
  rw [hproj, MulOpposite.op_one, one_smul, cosetAvgLinear_single]

private theorem op_openSubgroupSphericalIdem_smul {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (m : LeftCosetModule (⊤ : Submonoid G) I.toSubgroup R) :
    MulOpposite.op (openSubgroupSphericalIdem I K hK u_KI) • m =
      cosetAvgLinear I K hK u_KI (cosetProjLinear hIK R m) := by
  have _ : IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
    OpenSubgroup.isHeckeTriple_top K hK
  rw [← openSubgroupCornerInflateLinear_one hIK hK u_KI, op_inflateLinear_smul hIK hK u_KI 1,
    MulOpposite.op_one, one_smul]

/-- When `(u_KI : R)` equals the relative index `[K : I]`, `openSubgroupSphericalIdem I K hK u_KI`
is an idempotent element of `𝕋 (⊤ : Submonoid G) I.toSubgroup R`. -/
theorem isIdempotentElem_openSubgroupSphericalIdem (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R)) :
    IsIdempotentElem (openSubgroupSphericalIdem I K hK u_KI) := by
  change openSubgroupSphericalIdem I K hK u_KI * openSubgroupSphericalIdem I K hK u_KI =
    openSubgroupSphericalIdem I K hK u_KI
  refine LeftCosetModule.eq_of_smul_eq_smul fun m ↦ ?_
  rw [MulOpposite.op_mul, mul_smul,
    op_openSubgroupSphericalIdem_smul hIK hK u_KI m,
    op_openSubgroupSphericalIdem_smul hIK hK u_KI,
    cosetProjLinear_comp_cosetAvgLinear hIK hK u_KI hu]

/-- Multiplicativity of `openSubgroupCornerInflateLinear` under convolution. -/
theorem openSubgroupCornerInflateLinear_mul {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    (f₁ f₂ : 𝕋 (⊤ : Submonoid G) K.toSubgroup R) :
    openSubgroupCornerInflateLinear I K hK u_KI (f₁ * f₂) =
      openSubgroupCornerInflateLinear I K hK u_KI f₁ *
        openSubgroupCornerInflateLinear I K hK u_KI f₂ := by
  refine LeftCosetModule.eq_of_smul_eq_smul fun m ↦ ?_
  rw [MulOpposite.op_mul, mul_smul,
    op_inflateLinear_smul hIK hK u_KI f₁ m,
    op_inflateLinear_smul hIK hK u_KI f₂,
    cosetProjLinear_comp_cosetAvgLinear hIK hK u_KI hu,
    ← mul_smul, ← MulOpposite.op_mul,
    op_inflateLinear_smul hIK hK u_KI (f₁ * f₂) m]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem leftCoset_smul_apply_mk {H : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) H H] {R : Type*} [CommRing R]
    (t : 𝕋 (⊤ : Submonoid G) H R) (β ξ : G) :
    (MulOpposite.op t •
        Finsupp.single (HeckeCoset.mk ⊥ H ⟨β, Submonoid.mem_top β⟩) (1 : R))
        (HeckeCoset.mk ⊥ H ⟨ξ, Submonoid.mem_top ξ⟩) =
      t (HeckeCoset.mk H H ⟨β⁻¹ * ξ, Submonoid.mem_top (β⁻¹ * ξ)⟩) := by
  classical
  induction t using HeckeCosetModule.induction_linear with
  | h0 =>
    rw [MulOpposite.op_zero, zero_smul, Finsupp.zero_apply, HeckeCosetModule.zero_apply]
  | hadd t₁ t₂ ht₁ ht₂ =>
    rw [MulOpposite.op_add, LeftCosetModule.add_smul, Finsupp.add_apply, ht₁, ht₂,
      HeckeCosetModule.add_apply]
  | hsingle D c =>
    rw [LeftCosetModule.single_smul_single, Finset.sum_apply']
    simp only [one_mul, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    have hqrep : HeckeCoset.mk ⊥ H
        (HeckeCoset.mk ⊥ H (⟨β, Submonoid.mem_top β⟩ : (⊤ : Submonoid G))).rep =
        HeckeCoset.mk ⊥ H ⟨β, Submonoid.mem_top β⟩ :=
      HeckeCoset.mk_rep _
    have horb : HeckeCoset.mk ⊥ H ⟨ξ, Submonoid.mem_top ξ⟩ ∈
          HeckeCoset.smulOrbit H D.rep
            (HeckeCoset.mk ⊥ H ⟨β, Submonoid.mem_top β⟩).rep ↔
        D = HeckeCoset.mk H H ⟨β⁻¹ * ξ, Submonoid.mem_top (β⁻¹ * ξ)⟩ := by
      rw [HeckeCoset.smulOrbit_congr D.rep hqrep, HeckeCoset.mk_bot_mem_smulOrbit_iff,
        ← HeckeCoset.toSet_eq_doubleCoset_rep D]
      change ((⟨β⁻¹ * ξ, Submonoid.mem_top (β⁻¹ * ξ)⟩ : (⊤ : Submonoid G)) : G) ∈ D.toSet ↔ _
      rw [HeckeCoset.mem_toSet_iff, eq_comm]
    rw [HeckeCosetModule.single_apply]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (horb.mp h₁) h₂
    · exact absurd (horb.mpr h₂) h₁
    · rfl

private theorem corner_coeff_biInvariant {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] {u_KI : Rˣ}
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    (b : (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu).Corner)
    (g : G) {k₁ k₂ : G} (hk₁ : k₁ ∈ K.toSubgroup) (hk₂ : k₂ ∈ K.toSubgroup) :
    b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨k₁ * g * k₂, Submonoid.mem_top _⟩) =
      b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨g, Submonoid.mem_top g⟩) := by
  have he := isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu
  have hleft : ∀ x : G,
      b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨k₁ * x, Submonoid.mem_top _⟩) =
        b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨x, Submonoid.mem_top x⟩) := by
    intro x
    set qk := HeckeCoset.mk (Δ := (⊤ : Submonoid G)) ⊥ I.toSubgroup ⟨k₁⁻¹, Submonoid.mem_top _⟩
    set q1 := HeckeCoset.mk (Δ := (⊤ : Submonoid G)) ⊥ I.toSubgroup ⟨1, Submonoid.mem_top 1⟩
    have hmap_eq : HeckeCoset.map le_rfl le_rfl hIK qk = HeckeCoset.map le_rfl le_rfl hIK q1 := by
      rw [HeckeCoset.map_mk, HeckeCoset.map_mk, HeckeCoset.mk_bot_eq_mk_bot]
      change (k₁⁻¹)⁻¹ * 1 ∈ K.toSubgroup
      simpa using hk₁
    have he_eq :
        MulOpposite.op (openSubgroupSphericalIdem I K hK u_KI) • Finsupp.single qk (1 : R) =
          MulOpposite.op (openSubgroupSphericalIdem I K hK u_KI) • Finsupp.single q1 (1 : R) := by
      rw [openSubgroupSphericalIdem_smul_single hIK hK u_KI qk 1,
        openSubgroupSphericalIdem_smul_single hIK hK u_KI q1 1, hmap_eq]
    have hb_eq : MulOpposite.op b.1 • Finsupp.single qk (1 : R) =
        MulOpposite.op b.1 • Finsupp.single q1 (1 : R) := by
      conv_lhs => rw [← he.mul_corner_val b]
      conv_rhs => rw [← he.mul_corner_val b]
      rw [MulOpposite.op_mul, mul_smul, mul_smul, he_eq]
    have heval := congrArg (fun m ↦ m (HeckeCoset.mk ⊥ I.toSubgroup ⟨x, Submonoid.mem_top x⟩)) hb_eq
    rw [leftCoset_smul_apply_mk b.1 k₁⁻¹ x, leftCoset_smul_apply_mk b.1 1 x] at heval
    simpa [inv_inv, inv_one, one_mul] using heval
  have hright :
      b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨g * k₂, Submonoid.mem_top _⟩) =
        b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨g, Submonoid.mem_top g⟩) := by
    set q1 := HeckeCoset.mk (Δ := (⊤ : Submonoid G)) ⊥ I.toSubgroup ⟨1, Submonoid.mem_top 1⟩
    set v := MulOpposite.op b.1 • Finsupp.single q1 (1 : R)
    have hv_fix : cosetAvgLinear I K hK u_KI (cosetProjLinear hIK R v) = v := by
      rw [← op_openSubgroupSphericalIdem_smul hIK hK u_KI v]
      change MulOpposite.op (openSubgroupSphericalIdem I K hK u_KI) •
        (MulOpposite.op b.1 • Finsupp.single q1 (1 : R)) = v
      rw [← mul_smul, ← MulOpposite.op_mul, he.corner_val_mul b]
    set x₁ := HeckeCoset.mk (Δ := (⊤ : Submonoid G)) ⊥ I.toSubgroup ⟨g * k₂, Submonoid.mem_top _⟩
    set x₂ := HeckeCoset.mk (Δ := (⊤ : Submonoid G)) ⊥ I.toSubgroup ⟨g, Submonoid.mem_top g⟩
    have hmap_x : HeckeCoset.map le_rfl le_rfl hIK x₁ = HeckeCoset.map le_rfl le_rfl hIK x₂ := by
      rw [HeckeCoset.map_mk, HeckeCoset.map_mk, HeckeCoset.mk_bot_eq_mk_bot]
      change (g * k₂)⁻¹ * g ∈ K.toSubgroup
      have hrew : (g * k₂)⁻¹ * g = k₂⁻¹ := by group
      rw [hrew]
      exact K.toSubgroup.inv_mem hk₂
    have hv_eq : v x₁ = v x₂ := by
      rw [← hv_fix, cosetAvgLinear_apply hIK hK u_KI _ x₁,
        cosetAvgLinear_apply hIK hK u_KI _ x₂, hmap_x]
    have hv₁ : v x₁ =
        b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨g * k₂, Submonoid.mem_top _⟩) := by
      simpa [v, q1, x₁, inv_one, one_mul] using leftCoset_smul_apply_mk b.1 1 (g * k₂)
    have hv₂ : v x₂ = b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup ⟨g, Submonoid.mem_top g⟩) := by
      simpa [v, q1, x₂, inv_one, one_mul] using leftCoset_smul_apply_mk b.1 1 g
    exact hv₁.symm.trans (hv_eq.trans hv₂)
  rw [mul_assoc k₁ g k₂, hleft (g * k₂), hright]

/-- Every element in the image of `openSubgroupCornerInflateLinear` lies in the corner of
`openSubgroupSphericalIdem`. -/
theorem openSubgroupCornerInflateLinear_mem_corner {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    (f : 𝕋 (⊤ : Submonoid G) K.toSubgroup R) :
    openSubgroupCornerInflateLinear I K hK u_KI f ∈
      Subsemigroup.corner (openSubgroupSphericalIdem I K hK u_KI) := by
  rw [IsIdempotentElem.mem_corner_iff_mul_mul
    (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu)]
  rw [← openSubgroupCornerInflateLinear_one hIK hK u_KI,
    ← openSubgroupCornerInflateLinear_mul hIK hK u_KI hu,
    ← openSubgroupCornerInflateLinear_mul hIK hK u_KI hu, one_mul, mul_one]

/-- Canonical `R`-algebra embedding of the `K`-spherical Hecke algebra
`𝕋 (⊤ : Submonoid G) K.toSubgroup R` onto the idempotent corner
`(isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu).Corner`. -/
noncomputable def openSubgroupCornerEmbed (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R)) :
    𝕋 (⊤ : Submonoid G) K.toSubgroup R →ₐ[R]
      (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu).Corner where
  toFun f := ⟨openSubgroupCornerInflateLinear I K hK u_KI f,
    openSubgroupCornerInflateLinear_mem_corner hIK hK u_KI hu f⟩
  map_one' := Subtype.ext (openSubgroupCornerInflateLinear_one hIK hK u_KI)
  map_mul' f₁ f₂ := Subtype.ext (openSubgroupCornerInflateLinear_mul hIK hK u_KI hu f₁ f₂)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f₁ f₂ := Subtype.ext (map_add _ f₁ f₂)
  commutes' r := Subtype.ext <| by
    rw [IsIdempotentElem.Corner.val_algebraMap]
    change openSubgroupCornerInflateLinear I K hK u_KI
        (algebraMap R (𝕋 (⊤ : Submonoid G) K.toSubgroup R) r) =
      r • openSubgroupSphericalIdem I K hK u_KI
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      openSubgroupCornerInflateLinear_one hIK hK u_KI]

private theorem inflateLinear_apply {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (f : 𝕋 (⊤ : Submonoid G) K.toSubgroup R)
    (D : HeckeCoset (⊤ : Submonoid G) I.toSubgroup I.toSubgroup) :
    openSubgroupCornerInflateLinear I K hK u_KI f D =
      f (HeckeCoset.map le_rfl hIK hIK D) * (↑u_KI⁻¹ : R) := by
  classical
  induction f using HeckeCosetModule.induction_linear with
  | h0 =>
    rw [map_zero, HeckeCosetModule.zero_apply, HeckeCosetModule.zero_apply, zero_mul]
  | hadd f₁ f₂ hf₁ hf₂ =>
    rw [map_add, HeckeCosetModule.add_apply, HeckeCosetModule.add_apply, hf₁, hf₂, add_mul]
  | hsingle E c =>
    rw [inflateLinear_single, HeckeCosetModule.smul_apply, finset_sum_hecke_apply,
      HeckeCosetModule.single_apply]
    by_cases hDE : HeckeCoset.map le_rfl hIK hIK D = E
    · have hmem : D ∈ openSubgroupCornerDoubleCosetsOver I K hK E :=
        (mem_openSubgroupCornerDoubleCosetsOver_iff hIK hK).mpr hDE
      rw [Finset.sum_eq_single_of_mem D hmem]
      · simp only [HeckeCosetModule.single_apply, ↓reduceIte, hDE.symm]
      · intro D' _ hne
        rw [HeckeCosetModule.single_apply]
        simp only [hne, ↓reduceIte]
    · have hsum0 : (∑ x ∈ openSubgroupCornerDoubleCosetsOver I K hK E,
          HeckeCosetModule.single R x (↑u_KI⁻¹ : R) D) = 0 := by
        refine Finset.sum_eq_zero fun D' hD' ↦ ?_
        have hne : D' ≠ D := fun h ↦
          hDE (h ▸ (mem_openSubgroupCornerDoubleCosetsOver_iff hIK hK).mp hD')
        rw [HeckeCosetModule.single_apply]
        simp only [hne, ↓reduceIte]
      have hne' : E ≠ HeckeCoset.map le_rfl hIK hIK D := Ne.symm hDE
      rw [hsum0, mul_zero]
      simp only [hne', ↓reduceIte, zero_mul]

/-- `openSubgroupCornerEmbed` is bijective whenever `(u_KI : R) = [K : I]`. -/
theorem openSubgroupCornerEmbed_bijective (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R)) :
    Function.Bijective (openSubgroupCornerEmbed I K hIK hK u_KI hu) := by
  classical
  constructor
  · intro f₁ f₂ hf
    have hval : openSubgroupCornerInflateLinear I K hK u_KI f₁ =
        openSubgroupCornerInflateLinear I K hK u_KI f₂ :=
      congrArg Subtype.val hf
    ext E
    have hE := congrArg
      (fun t : 𝕋 (⊤ : Submonoid G) I.toSubgroup R ↦
        t (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep))
      hval
    have hmapE : HeckeCoset.map le_rfl hIK hIK
        (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) = E := by
      rw [HeckeCoset.map_mk]
      exact HeckeCoset.mk_rep E
    rw [inflateLinear_apply hIK hK u_KI f₁, inflateLinear_apply hIK hK u_KI f₂, hmapE] at hE
    have hmul := congrArg (fun r : R ↦ r * (u_KI : R)) hE
    simpa only [mul_assoc, Units.inv_mul, mul_one] using hmul
  · intro b
    set suppK : Finset (HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup) :=
      (Finsupp.support b.1).image (HeckeCoset.map le_rfl hIK hIK)
    let f : 𝕋 (⊤ : Submonoid G) K.toSubgroup R :=
      Finsupp.onFinset suppK
        (fun E ↦ (u_KI : R) * b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep))
        (fun E hE ↦ by
          refine Finset.mem_image.mpr
            ⟨HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep, ?_, ?_⟩
          · rw [HeckeCosetModule.mem_support_iff]
            intro hb0
            exact hE (by rw [hb0, mul_zero])
          · rw [HeckeCoset.map_mk]
            exact HeckeCoset.mk_rep E)
    refine ⟨f, Subtype.ext ?_⟩
    ext D
    change openSubgroupCornerInflateLinear I K hK u_KI f D = b.1 D
    rw [inflateLinear_apply hIK hK u_KI f D]
    set E := HeckeCoset.map le_rfl hIK hIK D
    have hfE : f E = (u_KI : R) * b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) := rfl
    rw [hfE]
    have hsameK : (D.rep : G) ∈
        DoubleCoset.doubleCoset (E.rep : G) (K.toSubgroup : Set G) K.toSubgroup := by
      have hmk : HeckeCoset.mk K.toSubgroup K.toSubgroup D.rep = E := by
        have hm : HeckeCoset.map le_rfl hIK hIK
            (HeckeCoset.mk I.toSubgroup I.toSubgroup D.rep) = E := by
          rw [HeckeCoset.mk_rep]
        rw [HeckeCoset.map_mk] at hm
        exact hm
      rw [← hmk, HeckeCoset.doubleCoset_rep_mk]
      exact DoubleCoset.mem_doubleCoset_self K.toSubgroup K.toSubgroup (D.rep : G)
    obtain ⟨k₁, hk₁, k₂, hk₂, hrep_eq⟩ := DoubleCoset.mem_doubleCoset.mp hsameK
    have hb_eq : b.1 D = b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) := by
      conv_lhs => rw [← HeckeCoset.mk_rep D]
      have hsub : D.rep = ⟨k₁ * (E.rep : G) * k₂, Submonoid.mem_top _⟩ :=
        Subtype.ext hrep_eq
      rw [hsub]
      exact corner_coeff_biInvariant hIK hK hu b (E.rep : G) hk₁ hk₂
    rw [hb_eq]
    calc
      ((u_KI : R) * b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep)) * (↑u_KI⁻¹ : R)
        = b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) *
            ((u_KI : R) * (↑u_KI⁻¹ : R)) := by ring
      _ = b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) * 1 := by rw [Units.mul_inv]
      _ = b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) := mul_one _

/-- Canonical `R`-algebra isomorphism identifying the spherical idempotent corner
`e_K 𝕋 (⊤ : Submonoid G) I.toSubgroup R e_K` with the `K`-spherical Hecke algebra
`𝕋 (⊤ : Submonoid G) K.toSubgroup R` whenever `(u_KI : R) = [K : I]`. -/
noncomputable def openSubgroupCornerAlgEquiv (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R)) :
    (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu).Corner ≃ₐ[R]
      𝕋 (⊤ : Submonoid G) K.toSubgroup R :=
  (AlgEquiv.ofBijective (openSubgroupCornerEmbed I K hIK hK u_KI hu)
    (openSubgroupCornerEmbed_bijective I K hIK hK u_KI hu)).symm

/-- Inverse evaluation of `openSubgroupCornerAlgEquiv` on `f` agrees with
`openSubgroupCornerEmbed`. -/
@[simp]
theorem openSubgroupCornerAlgEquiv_symm_apply {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    (f : 𝕋 (⊤ : Submonoid G) K.toSubgroup R) :
    (openSubgroupCornerAlgEquiv I K hIK hK u_KI hu).symm f =
      openSubgroupCornerEmbed I K hIK hK u_KI hu f :=
  rfl

/-- Pointwise evaluation of `openSubgroupCornerAlgEquiv` at a `K`-double coset `E`: it rescales the
`I`-double coset coefficient at `E.rep` by `[K : I] = u_KI`. -/
@[simp]
theorem openSubgroupCornerAlgEquiv_apply {I K : OpenSubgroup G}
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    (b : (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu).Corner)
    (E : HeckeCoset (⊤ : Submonoid G) K.toSubgroup K.toSubgroup) :
    openSubgroupCornerAlgEquiv I K hIK hK u_KI hu b E =
      (u_KI : R) * b.1 (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) := by
  set f := openSubgroupCornerAlgEquiv I K hIK hK u_KI hu b
  have hsymm : openSubgroupCornerEmbed I K hIK hK u_KI hu f = b :=
    (openSubgroupCornerAlgEquiv I K hIK hK u_KI hu).symm_apply_apply b
  have hval : openSubgroupCornerInflateLinear I K hK u_KI f = b.1 :=
    congrArg Subtype.val hsymm
  have hE := congrArg
    (fun t : 𝕋 (⊤ : Submonoid G) I.toSubgroup R ↦
      t (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep))
    hval
  have hmapE : HeckeCoset.map le_rfl hIK hIK
      (HeckeCoset.mk I.toSubgroup I.toSubgroup E.rep) = E := by
    rw [HeckeCoset.map_mk]
    exact HeckeCoset.mk_rep E
  rw [inflateLinear_apply hIK hK u_KI f, hmapE] at hE
  rw [← hE]
  calc
    f E = f E * 1 := (mul_one _).symm
    _ = f E * ((↑u_KI⁻¹ : R) * (u_KI : R)) := by rw [Units.inv_mul]
    _ = (u_KI : R) * (f E * (↑u_KI⁻¹ : R)) := by ring

/-- Restriction of any `𝕋 ⊤ I R`-linear equivalence `V₁ ≃ₗ[𝕋 ⊤ I R] V₂` to an equivalence of
`e_K`-spherical submodules via `IsIdempotentElem.sphericalSubmoduleCongr`. -/
noncomputable def sphericalCornerSubmoduleCongr (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [Module (𝕋 ⊤ I.toSubgroup R) V₁]
    [IsScalarTower R (𝕋 ⊤ I.toSubgroup R) V₁]
    [AddCommGroup V₂] [Module R V₂]
    [Module (𝕋 ⊤ I.toSubgroup R) V₂]
    [IsScalarTower R (𝕋 ⊤ I.toSubgroup R) V₂]
    (φ : V₁ ≃ₗ[𝕋 (⊤ : Submonoid G) I.toSubgroup R] V₂) :
    IsIdempotentElem.sphericalSubmodule R (openSubgroupSphericalIdem I K hK u_KI) V₁ ≃ₗ[
        (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu).Corner]
      IsIdempotentElem.sphericalSubmodule R (openSubgroupSphericalIdem I K hK u_KI) V₂ :=
  IsIdempotentElem.sphericalSubmoduleCongr R
    (isIdempotentElem_openSubgroupSphericalIdem I K hIK hK u_KI hu) φ

/-- Symmetry of `sphericalCornerSubmoduleCongr`. -/
@[simp]
theorem sphericalCornerSubmoduleCongr_symm (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [Module (𝕋 ⊤ I.toSubgroup R) V₁]
    [IsScalarTower R (𝕋 ⊤ I.toSubgroup R) V₁]
    [AddCommGroup V₂] [Module R V₂]
    [Module (𝕋 ⊤ I.toSubgroup R) V₂]
    [IsScalarTower R (𝕋 ⊤ I.toSubgroup R) V₂]
    (φ : V₁ ≃ₗ[𝕋 (⊤ : Submonoid G) I.toSubgroup R] V₂) :
    (sphericalCornerSubmoduleCongr I K hIK hK u_KI hu φ).symm =
      sphericalCornerSubmoduleCongr I K hIK hK u_KI hu φ.symm :=
  IsIdempotentElem.sphericalSubmoduleCongr_symm φ

/-- Underlying vector value of `sphericalCornerSubmoduleCongr`. -/
@[simp]
theorem sphericalCornerSubmoduleCongr_coe_apply (I K : OpenSubgroup G)
    (hIK : I.toSubgroup ≤ K.toSubgroup) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) I.toSubgroup I.toSubgroup]
    {R : Type*} [CommRing R] (u_KI : Rˣ)
    (hu : (u_KI : R) = (Subgroup.relIndex I.toSubgroup K.toSubgroup : R))
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [Module (𝕋 ⊤ I.toSubgroup R) V₁]
    [IsScalarTower R (𝕋 ⊤ I.toSubgroup R) V₁]
    [AddCommGroup V₂] [Module R V₂]
    [Module (𝕋 ⊤ I.toSubgroup R) V₂]
    [IsScalarTower R (𝕋 ⊤ I.toSubgroup R) V₂]
    (φ : V₁ ≃ₗ[𝕋 (⊤ : Submonoid G) I.toSubgroup R] V₂)
    (v : IsIdempotentElem.sphericalSubmodule R (openSubgroupSphericalIdem I K hK u_KI) V₁) :
    (sphericalCornerSubmoduleCongr I K hIK hK u_KI hu φ v : V₂) = φ (v : V₁) :=
  IsIdempotentElem.coe_sphericalSubmoduleCongr_apply φ v

end OpenSubgroupCorner

end PadicGroups
