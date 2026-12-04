module

public import PaperLib.Topology.Connected.Continuum

/-!
# Connected Unions, Complement-of-Component Connectedness, and the Boundary Bumping Theorem

This module develops core point-set connectedness theorems in continuum theory built on
`PaperLib.Topology.Connected.Continuum`:

1. **Connected unions meeting a core set**: if `B` is connected and every member of a family `ℱ`
   (or indexed family `S : ι → Set X`) is connected and meets `B`, then `B ∪ ⋃₀ ℱ` (respectively
   `B ∪ ⋃ i, S i`) is connected.
2. **Dugundji's complement-of-component connectedness theorem**: in a connected Hausdorff space `X`,
   if `Q ⊆ X` is open and connected with compact complement `Qᶜ`, then for every `x ∈ Qᶜ` the
   complement `(connectedComponentIn Qᶜ x)ᶜ` is connected.
3. **Boundary Bumping Theorem**: in a compact connected Hausdorff space `X`, for every nonempty
   closed subset `K ⊆ X` and every `x ∈ Kᶜ`, the closure of the connected component
   `connectedComponentIn Kᶜ x` meets both `K` and `frontier K`. Equivalently, for every nonempty
   open subset `U ⊆ X` with `Uᶜ` nonempty and every `x ∈ U`, `closure (connectedComponentIn U x)`
   meets both `Uᶜ` and `frontier U`.
4. **Subcontinuum enlargement avoiding a closed set**: in a Hausdorff space `X`, if `A₀ ⊆ E` are
   continua and `F ⊆ X` is a closed set disjoint from `A₀` that meets `E`, then there exists a
   continuum `B` strictly containing `A₀` such that `B ⊆ E` and `Disjoint B F`.

## Main declarations

- `TopologicalSpace.IsConnected.sUnion_of_forall_inter_nonempty`,
  `TopologicalSpace.IsConnected.iUnion_of_forall_inter_nonempty`.
- `TopologicalSpace.IsConnected.isConnected_compl_connectedComponentIn_compl`.
- `TopologicalSpace.closure_inter_nonempty_of_connectedComponentIn_compl`,
  `TopologicalSpace.closure_inter_frontier_nonempty_of_connectedComponentIn_compl`,
  `TopologicalSpace.closure_inter_compl_nonempty_of_connectedComponentIn`,
  `TopologicalSpace.closure_inter_frontier_nonempty_of_connectedComponentIn`.
- `TopologicalSpace.IsContinuum.exists_strict_superset_subcontinuum_disjoint`.
- Witnesses on `ℝ` and `unitInterval`:
  `TopologicalSpace.isConnected_Icc_union_Icc_real`,
  `TopologicalSpace.not_isConnected_Icc_union_Icc_disjoint_real`,
  `TopologicalSpace.isConnected_compl_connectedComponentIn_Ioo_compl_unitInterval`,
  `TopologicalSpace.not_isConnected_compl_connectedComponentIn_union_Ioo_compl_real`,
  `TopologicalSpace.closure_inter_frontier_nonempty_unitInterval`,
  `TopologicalSpace.not_closure_inter_nonempty_Ioi_real`,
  `TopologicalSpace.exists_strict_superset_subcontinuum_disjoint_Icc_real`,
  `TopologicalSpace.not_exists_strict_superset_subcontinuum_disjoint_Ioi_real`.
-/

@[expose] public section

namespace TopologicalSpace

section ConnectedUnions

open Set

variable {X : Type*} [TopologicalSpace X]

/-- If `B` is connected and every set `S ∈ ℱ` is connected and meets `B`, then `B ∪ ⋃₀ ℱ` is
connected. -/
theorem IsConnected.sUnion_of_forall_inter_nonempty {B : Set X} {ℱ : Set (Set X)}
    (hB : IsConnected B) (hℱ : ∀ S ∈ ℱ, IsConnected S)
    (hinter : ∀ S ∈ ℱ, (B ∩ S).Nonempty) :
    IsConnected (B ∪ ⋃₀ ℱ) := by
  obtain ⟨x₀, hx₀B⟩ := hB.nonempty
  have heq : B ∪ ⋃₀ ℱ = ⋃₀ (insert B ((fun S ↦ B ∪ S) '' ℱ)) := by
    ext x
    simp only [mem_union, mem_sUnion, mem_insert_iff, mem_image, exists_eq_or_imp,
      exists_exists_and_eq_and]
    exact ⟨Or.imp_right fun ⟨S, hS, hxS⟩ ↦ ⟨S, hS, Or.inr hxS⟩,
      fun h ↦ h.elim Or.inl fun ⟨S, hS, hxBS⟩ ↦ hxBS.elim Or.inl fun hxS ↦ Or.inr ⟨S, hS, hxS⟩⟩
  rw [heq]
  refine ⟨⟨x₀, mem_sUnion_of_mem hx₀B (mem_insert B _)⟩,
    isPreconnected_sUnion x₀ (insert B ((fun S ↦ B ∪ S) '' ℱ)) ?_ ?_⟩
  · rintro _ (rfl | ⟨S, _, rfl⟩)
    · exact hx₀B
    · exact Or.inl hx₀B
  · rintro _ (rfl | ⟨S, hS, rfl⟩)
    · exact hB.isPreconnected
    · obtain ⟨y, hyB, hyS⟩ := hinter S hS
      exact hB.isPreconnected.union y hyB hyS (hℱ S hS).isPreconnected

/-- Indexed union form of `TopologicalSpace.IsConnected.sUnion_of_forall_inter_nonempty`: if `B` is
connected and every `S i` is connected and meets `B`, then `B ∪ ⋃ i, S i` is connected. -/
theorem IsConnected.iUnion_of_forall_inter_nonempty {ι : Type*} {B : Set X} {S : ι → Set X}
    (hB : IsConnected B) (hS : ∀ i, IsConnected (S i))
    (hinter : ∀ i, (B ∩ S i).Nonempty) :
    IsConnected (B ∪ ⋃ i, S i) := by
  rw [← sUnion_range]
  exact IsConnected.sUnion_of_forall_inter_nonempty hB (forall_mem_range.mpr hS)
    (forall_mem_range.mpr hinter)

end ConnectedUnions

section DugundjiComplement

open Set

variable {X : Type*} [TopologicalSpace X]

private lemma isClosed_connectedComponentIn_of_isCompact_isClosed [T2Space X]
    {K : Set X} (hKcomp : IsCompact K) (hKc : IsClosed K) (y : X) :
    IsClosed (connectedComponentIn K y) := by
  by_cases hy : y ∈ K
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
    have hcomp_eq : connectedComponentIn K y = Subtype.val '' connectedComponent (⟨y, hy⟩ : K) :=
      connectedComponentIn_eq_image hy
    rw [hcomp_eq]
    exact hKc.isClosedMap_subtype_val _ isClosed_connectedComponent
  · simp [connectedComponentIn_eq_empty hy]

/-- **Dugundji's complement-of-component connectedness theorem** (Dugundji, *Topology*, Ch. V,
§3.3, p. 118): in a connected Hausdorff space `X`, if `Q ⊆ X` is open and connected with compact
complement `Qᶜ`, then for every `x ∈ Qᶜ` the complement `(connectedComponentIn Qᶜ x)ᶜ` is
connected. -/
theorem IsConnected.isConnected_compl_connectedComponentIn_compl
    [ConnectedSpace X] [T2Space X] {Q : Set X}
    (hQo : IsOpen Q) (hQc : IsConnected Q) (hQcomp : IsCompact Qᶜ)
    {x : X} (hx : x ∈ Qᶜ) :
    IsConnected (connectedComponentIn Qᶜ x)ᶜ := by
  let K : Set X := Qᶜ
  let C : Set X := connectedComponentIn K x
  have hKc : IsClosed K := hQo.isClosed_compl
  have hC_sub_K : C ⊆ K := connectedComponentIn_subset K x
  have hQ_sub_Cc : Q ⊆ Cᶜ := fun y hyQ hyC ↦ hC_sub_K hyC hyQ
  have hCc_ne : Cᶜ.Nonempty := hQc.nonempty.mono hQ_sub_Cc
  have hC_closed : IsClosed C := isClosed_connectedComponentIn_of_isCompact_isClosed hQcomp hKc x
  have hK_compact : CompactSpace K := isCompact_iff_compactSpace.mp hQcomp
  have hsymm : ∀ {U V : Set X}, IsOpen U → IsOpen V → Cᶜ ⊆ U ∪ V →
      (Cᶜ ∩ V).Nonempty → Cᶜ ∩ (U ∩ V) = ∅ → Q ⊆ U → False := by
    intro U V hU hV hsub hCV hdisj hQU
    let W : Set X := Cᶜ ∩ V
    have hWo : IsOpen W := hC_closed.isOpen_compl.inter hV
    have hW_sub_Ucompl : W ⊆ Uᶜ := fun y ⟨hyCc, hyV⟩ hyU ↦ by
      have : y ∈ Cᶜ ∩ (U ∩ V) := ⟨hyCc, hyU, hyV⟩
      rw [hdisj] at this
      exact this
    have hW_sub_K : W ⊆ K := hW_sub_Ucompl.trans (compl_subset_compl.mpr hQU)
    have hclW_sub_Ucompl : closure W ⊆ Uᶜ :=
      hU.isClosed_compl.closure_subset_iff.mpr hW_sub_Ucompl
    have hfrW_sub_C : closure W \ W ⊆ C := by
      intro y ⟨hy_clW, hy_nW⟩
      by_contra hy_nC
      have hy_U : y ∈ U := (hsub hy_nC).resolve_right fun hyV ↦ hy_nW ⟨hy_nC, hyV⟩
      exact hclW_sub_Ucompl hy_clW hy_U
    obtain ⟨w, hwW⟩ := hCV
    have hwK : w ∈ K := hW_sub_K hwW
    let D : Set X := connectedComponentIn K w
    have hwD : w ∈ D := mem_connectedComponentIn hwK
    have hD_conn : IsConnected D := isConnected_connectedComponentIn_iff.mpr hwK
    have hD_sub_K : D ⊆ K := connectedComponentIn_subset K w
    have hD_closed : IsClosed D := isClosed_connectedComponentIn_of_isCompact_isClosed hQcomp hKc w
    have hD_disj_C : Disjoint D C := by
      rw [disjoint_left]
      intro z hzD hzC
      have hDC : D = C :=
        (connectedComponentIn_eq hzD).trans (connectedComponentIn_eq hzC).symm
      exact hwW.1 (hDC ▸ hwD)
    by_cases hDW : D ⊆ W
    · let D' : Set K := Subtype.val ⁻¹' D
      let W' : Set K := Subtype.val ⁻¹' W
      have hD'_closed : IsClosed D' := hD_closed.preimage continuous_subtype_val
      have hW'_open : IsOpen W' := hWo.preimage continuous_subtype_val
      have hD'_disj : Disjoint D' W'ᶜ := disjoint_compl_right.mono_left fun _ hp ↦ hDW hp
      have hD'_sat : ∀ p ∈ D', connectedComponent p ⊆ D' := by
        intro p hp q hq
        have hpD : (p : X) ∈ D := hp
        have hq_pre : IsPreconnected (Subtype.val '' connectedComponent p) :=
          isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
        have hq_sub_K : Subtype.val '' connectedComponent p ⊆ K := Subtype.coe_image_subset K _
        have hp_mem : (p : X) ∈ Subtype.val '' connectedComponent p :=
          ⟨p, mem_connectedComponent, rfl⟩
        have hsub_D : Subtype.val '' connectedComponent p ⊆ D :=
          (hq_pre.subset_connectedComponentIn hp_mem hq_sub_K).trans
            (le_of_eq (connectedComponentIn_eq hpD).symm)
        exact hsub_D ⟨q, hq, rfl⟩
      obtain ⟨A, B, hA_clopen, _, hAB_disj, _, hD'A, hW'cB⟩ :=
        exists_isClopen_bipartition_of_saturated_isClosed hD'_closed hW'_open.isClosed_compl
          hD'_disj hD'_sat
      have hAW' : A ⊆ W' := fun p hpA ↦ by_contra fun hpW' ↦
        disjoint_left.mp hAB_disj hpA (hW'cB hpW')
      let A_X : Set X := Subtype.val '' A
      have hAX_closed : IsClosed A_X := hKc.isClosedMap_subtype_val A hA_clopen.isClosed
      obtain ⟨O, hOo, hOA⟩ := isOpen_induced_iff.mp hA_clopen.isOpen
      have hAX_eq_OW : A_X = O ∩ W := by
        ext y
        simp only [A_X, mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨hyK, hyA⟩
          have hyO : y ∈ O := by
            have : (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' O := hOA ▸ hyA
            exact this
          have hyW : y ∈ W := hAW' hyA
          exact ⟨hyO, hyW⟩
        · rintro ⟨hyO, hyW⟩
          have hyK : y ∈ K := hW_sub_K hyW
          refine ⟨hyK, ?_⟩
          rw [← hOA]
          exact hyO
      have hAX_open : IsOpen A_X := hAX_eq_OW ▸ hOo.inter hWo
      have hAX_clopen : IsClopen A_X := ⟨hAX_closed, hAX_open⟩
      have hAX_ne : A_X.Nonempty := ⟨w, ⟨w, hwK⟩, hD'A hwD, rfl⟩
      have hAX_univ : A_X = univ := hAX_clopen.eq_univ hAX_ne
      have hx_in_AX : x ∈ A_X := hAX_univ ▸ mem_univ x
      obtain ⟨k, hkA, hkx⟩ := hx_in_AX
      have hxW : (k : X) ∈ W := hAW' hkA
      rw [hkx] at hxW
      exact hxW.1 (mem_connectedComponentIn (F := K) hx)
    · have hD_n_clW : ¬ (D ⊆ W ∪ (closure W)ᶜ) := by
        intro hcov
        have hdisj_W : D ∩ (W ∩ (closure W)ᶜ) = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
            not_not]
          exact fun _ hyW ↦ subset_closure hyW
        rcases isPreconnected_iff_subset_of_disjoint.mp hD_conn.isPreconnected W (closure W)ᶜ
          hWo isClosed_closure.isOpen_compl hcov hdisj_W with hsub1 | hsub2
        · exact hDW hsub1
        · exact hsub2 hwD (subset_closure hwW)
      rw [not_subset] at hD_n_clW
      obtain ⟨z, hzD, hz_not⟩ := hD_n_clW
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hz_not
      exact disjoint_left.mp hD_disj_C hzD (hfrW_sub_C ⟨hz_not.2, hz_not.1⟩)
  refine ⟨hCc_ne, fun U V hU hV hsub hCU hCV ↦ ?_⟩
  by_contra hdisj_ne
  have hdisj : Cᶜ ∩ (U ∩ V) = ∅ := not_nonempty_iff_eq_empty.mp hdisj_ne
  have hQ_cov : Q ⊆ U ∪ V := hQ_sub_Cc.trans hsub
  have hQ_disj : Q ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset (inter_subset_inter_left (U ∩ V) hQ_sub_Cc) hdisj
  rcases isPreconnected_iff_subset_of_disjoint.mp hQc.isPreconnected U V hU hV hQ_cov hQ_disj with
    hQU | hQV
  · exact False.elim (hsymm hU hV hsub hCV hdisj hQU)
  · have hdisj' : Cᶜ ∩ (V ∩ U) = ∅ := by rwa [inter_comm V U]
    exact False.elim (hsymm hV hU (union_comm U V ▸ hsub) hCU hdisj' hQV)

end DugundjiComplement

section BoundaryBumping

open Set

variable {X : Type*} [TopologicalSpace X]

/-- **Boundary Bumping Theorem** (Nadler, *Continuum Theory*, Theorem 5.7, p. 75): in a compact
connected Hausdorff space `X`, for every nonempty closed subset `K ⊆ X` and every `x ∈ Kᶜ`, the
closure of the connected component `connectedComponentIn Kᶜ x` meets `K`. -/
theorem closure_inter_nonempty_of_connectedComponentIn_compl
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {K : Set X}
    (hKne : K.Nonempty) (hKc : IsClosed K) {x : X} (hx : x ∈ Kᶜ) :
    (closure (connectedComponentIn Kᶜ x) ∩ K).Nonempty := by
  by_contra h_empty
  have hdisj : Disjoint (closure (connectedComponentIn Kᶜ x)) K :=
    disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h_empty)
  obtain ⟨W, U, hWo, hUo, hclV_W, hKU, hWU⟩ :=
    normal_separation isClosed_closure hKc hdisj
  have hW_sub_Ucompl : W ⊆ Uᶜ := hWU.subset_compl_right
  have hclW_sub_Ucompl : closure W ⊆ Uᶜ :=
    hUo.isClosed_compl.closure_subset_iff.mpr hW_sub_Ucompl
  have hclW_sub_Kc : closure W ⊆ Kᶜ := hclW_sub_Ucompl.trans (compl_subset_compl.mpr hKU)
  let Kc : Set X := Kᶜ
  let V : Set X := connectedComponentIn Kc x
  have hV_sub_clW : V ⊆ closure W := subset_closure.trans (hclV_W.trans subset_closure)
  have hV_closed : IsClosed V := by
    have hxKc : x ∈ Kc := hx
    have hV_eq : V = Subtype.val '' connectedComponent (⟨x, hxKc⟩ : Kc) :=
      connectedComponentIn_eq_image hxKc
    obtain ⟨F, hFc, hFK⟩ := isClosed_induced_iff.mp
      (isClosed_connectedComponent (x := (⟨x, hxKc⟩ : Kc)))
    have hV_eq_FK : V = F ∩ Kc := by
      rw [hV_eq]
      ext y
      simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨hyKc, hy_conn⟩
        have : (⟨y, hyKc⟩ : Kc) ∈ Subtype.val ⁻¹' F := hFK ▸ hy_conn
        exact ⟨this, hyKc⟩
      · rintro ⟨hyF, hyKc⟩
        refine ⟨hyKc, ?_⟩
        rw [← hFK]
        exact hyF
    have hclV_sub_F : closure V ⊆ F := hFc.closure_subset_iff.mpr (hV_eq_FK ▸ inter_subset_left)
    have hclV_eq_V : closure V = V := by
      refine Subset.antisymm (fun y hy ↦ ?_) subset_closure
      rw [hV_eq_FK]
      exact ⟨hclV_sub_F hy, hclW_sub_Kc (hclV_W.trans subset_closure hy)⟩
    exact hclV_eq_V ▸ isClosed_closure
  let M : Set X := closure W
  have hM_closed : IsClosed M := isClosed_closure
  have hM_compact : CompactSpace M := isCompact_iff_compactSpace.mp hM_closed.isCompact
  let V' : Set M := Subtype.val ⁻¹' V
  let Wc' : Set M := Subtype.val ⁻¹' Wᶜ
  have hV'_closed : IsClosed V' := hV_closed.preimage continuous_subtype_val
  have hWc'_closed : IsClosed Wc' := hWo.isClosed_compl.preimage continuous_subtype_val
  have hV'_disj : Disjoint V' Wc' :=
    disjoint_left.mpr fun p hpV hpWc ↦ hpWc (hclV_W (subset_closure hpV))
  have hV'_sat : ∀ p ∈ V', connectedComponent p ⊆ V' := by
    intro p hp q hq
    have hpV : (p : X) ∈ V := hp
    have hq_pre : IsPreconnected (Subtype.val '' connectedComponent p) :=
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    have hq_sub_Kc : Subtype.val '' connectedComponent p ⊆ Kc :=
      (Subtype.coe_image_subset M _).trans hclW_sub_Kc
    have hp_mem : (p : X) ∈ Subtype.val '' connectedComponent p :=
      ⟨p, mem_connectedComponent, rfl⟩
    have hsub_V : Subtype.val '' connectedComponent p ⊆ V :=
      (hq_pre.subset_connectedComponentIn hp_mem hq_sub_Kc).trans
        (le_of_eq (connectedComponentIn_eq hpV).symm)
    exact hsub_V ⟨q, hq, rfl⟩
  obtain ⟨A, B, hA_clopen, _, hAB_disj, _, hV'A, hWc'B⟩ :=
    exists_isClopen_bipartition_of_saturated_isClosed hV'_closed hWc'_closed hV'_disj hV'_sat
  have hAW : ∀ p ∈ A, (p : X) ∈ W := fun p hpA ↦ by_contra fun hpW ↦
    disjoint_left.mp hAB_disj hpA (hWc'B hpW)
  let A_X : Set X := Subtype.val '' A
  have hAX_closed : IsClosed A_X := hM_closed.isClosedMap_subtype_val A hA_clopen.isClosed
  obtain ⟨O, hOo, hOA⟩ := isOpen_induced_iff.mp hA_clopen.isOpen
  have hAX_eq_OW : A_X = O ∩ W := by
    ext y
    simp only [A_X, mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hyM, hyA⟩
      have hyO : y ∈ O := by
        have : (⟨y, hyM⟩ : M) ∈ Subtype.val ⁻¹' O := hOA ▸ hyA
        exact this
      have hyW : y ∈ W := hAW ⟨y, hyM⟩ hyA
      exact ⟨hyO, hyW⟩
    · rintro ⟨hyO, hyW⟩
      have hyM : y ∈ M := subset_closure hyW
      refine ⟨hyM, ?_⟩
      rw [← hOA]
      exact hyO
  have hAX_open : IsOpen A_X := hAX_eq_OW ▸ hOo.inter hWo
  have hAX_clopen : IsClopen A_X := ⟨hAX_closed, hAX_open⟩
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hAX_ne : A_X.Nonempty := ⟨x, ⟨x, hV_sub_clW hxV⟩, hV'A hxV, rfl⟩
  have hAX_univ : A_X = univ := hAX_clopen.eq_univ hAX_ne
  obtain ⟨k, hkK⟩ := hKne
  have hk_in_AX : k ∈ A_X := hAX_univ ▸ mem_univ k
  obtain ⟨p, hpA, rfl⟩ := hk_in_AX
  exact hW_sub_Ucompl (hAW p hpA) (hKU hkK)

/-- Frontier form of the Boundary Bumping Theorem: in a compact connected Hausdorff space `X`, for
every nonempty closed subset `K ⊆ X` and every `x ∈ Kᶜ`, the closure of
`connectedComponentIn Kᶜ x` meets `frontier K`. -/
theorem closure_inter_frontier_nonempty_of_connectedComponentIn_compl
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {K : Set X}
    (hKne : K.Nonempty) (hKc : IsClosed K) {x : X} (hx : x ∈ Kᶜ) :
    (closure (connectedComponentIn Kᶜ x) ∩ frontier K).Nonempty := by
  obtain ⟨z, hz_cl, hzK⟩ :=
    closure_inter_nonempty_of_connectedComponentIn_compl hKne hKc hx
  refine ⟨z, hz_cl, ?_⟩
  rw [frontier_eq_closure_inter_closure, hKc.closure_eq]
  refine ⟨hzK, mem_closure_iff.mpr fun O hOo hzO ↦ ?_⟩
  obtain ⟨y, hyO, hyV⟩ := mem_closure_iff.mp hz_cl O hOo hzO
  exact ⟨y, hyO, connectedComponentIn_subset Kᶜ x hyV⟩

/-- Open-set form of the Boundary Bumping Theorem: in a compact connected Hausdorff space `X`, for
every open subset `U ⊆ X` with `Uᶜ` nonempty and every `x ∈ U`, the closure of
`connectedComponentIn U x` meets `Uᶜ`. -/
theorem closure_inter_compl_nonempty_of_connectedComponentIn
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {U : Set X}
    (hUo : IsOpen U) (hUne : Uᶜ.Nonempty) {x : X} (hx : x ∈ U) :
    (closure (connectedComponentIn U x) ∩ Uᶜ).Nonempty := by
  have h := closure_inter_nonempty_of_connectedComponentIn_compl hUne hUo.isClosed_compl
    (compl_compl U ▸ hx)
  rwa [compl_compl] at h

/-- Open-set frontier form of the Boundary Bumping Theorem: in a compact connected Hausdorff space
`X`, for every open subset `U ⊆ X` with `Uᶜ` nonempty and every `x ∈ U`, the closure of
`connectedComponentIn U x` meets `frontier U`. -/
theorem closure_inter_frontier_nonempty_of_connectedComponentIn
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {U : Set X}
    (hUo : IsOpen U) (hUne : Uᶜ.Nonempty) {x : X} (hx : x ∈ U) :
    (closure (connectedComponentIn U x) ∩ frontier U).Nonempty := by
  have h := closure_inter_frontier_nonempty_of_connectedComponentIn_compl hUne hUo.isClosed_compl
    (compl_compl U ▸ hx)
  rwa [compl_compl, frontier_compl] at h

end BoundaryBumping

section SubcontinuumEnlargement

open Set

variable {X : Type*} [TopologicalSpace X]

/-- **Proper subcontinuum enlargement avoiding a closed set**: in a Hausdorff space `X`, if
`A₀ ⊆ E` are continua and `F ⊆ X` is a closed set disjoint from `A₀` that meets `E`, then there
exists a continuum `B ⊆ E` strictly containing `A₀` and disjoint from `F`. -/
theorem IsContinuum.exists_strict_superset_subcontinuum_disjoint [T2Space X]
    {E A₀ F : Set X} (hE : IsContinuum E) (hA₀ : IsContinuum A₀) (hsub : A₀ ⊆ E)
    (hFc : IsClosed F) (hdisj : Disjoint A₀ F) (hEF : (E ∩ F).Nonempty) :
    ∃ B : Set X, IsContinuum B ∧ A₀ ⊂ B ∧ B ⊆ E ∧ Disjoint B F := by
  have hE_compact : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  have hE_connected : ConnectedSpace E := isConnected_iff_connectedSpace.mp hE.isConnected
  let A₀' : Set E := Subtype.val ⁻¹' A₀
  let F' : Set E := Subtype.val ⁻¹' F
  have hA₀'_closed : IsClosed A₀' := hA₀.isClosed.preimage continuous_subtype_val
  have hF'_closed : IsClosed F' := hFc.preimage continuous_subtype_val
  have hdisj' : Disjoint A₀' F' := hdisj.preimage Subtype.val
  obtain ⟨y_F, hy_FE, hy_FF⟩ := hEF
  have hF'_ne : F'.Nonempty := ⟨⟨y_F, hy_FE⟩, hy_FF⟩
  obtain ⟨x₀, hx₀A₀⟩ := hA₀.nonempty
  let p₀ : E := ⟨x₀, hsub hx₀A₀⟩
  have hp₀A₀' : p₀ ∈ A₀' := hx₀A₀
  have hA₀'_conn : IsConnected A₀' := by
    refine ⟨⟨p₀, hp₀A₀'⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    have himg : Subtype.val '' A₀' = A₀ :=
      (Subtype.image_preimage_val E A₀).trans (inter_eq_right.mpr hsub)
    rw [himg]
    exact hA₀.isPreconnected
  obtain ⟨W, U, hWo, hUo, hA₀'W, hF'U, hWU⟩ :=
    normal_separation hA₀'_closed hF'_closed hdisj'
  have hW_sub_Ucompl : W ⊆ Uᶜ := hWU.subset_compl_right
  have hclW_sub_Ucompl : closure W ⊆ Uᶜ :=
    hUo.isClosed_compl.closure_subset_iff.mpr hW_sub_Ucompl
  have hF'_sub_Wc : F' ⊆ Wᶜ := fun p hpF hpW ↦ disjoint_left.mp hWU hpW (hF'U hpF)
  have hWc_ne : Wᶜ.Nonempty := hF'_ne.mono hF'_sub_Wc
  have hp₀W : p₀ ∈ W := hA₀'W hp₀A₀'
  let V : Set E := connectedComponentIn W p₀
  obtain ⟨q, hq_clV, hq_nW⟩ :=
    closure_inter_compl_nonempty_of_connectedComponentIn hWo hWc_ne hp₀W
  have hA₀'_sub_V : A₀' ⊆ V := hA₀'_conn.isPreconnected.subset_connectedComponentIn hp₀A₀' hA₀'W
  have hA₀'_sub_clV : A₀' ⊆ closure V := hA₀'_sub_V.trans subset_closure
  have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hp₀W
  have hclV_cont : IsContinuum (closure V) := IsContinuum.of_closure hV_conn
  let B : Set X := Subtype.val '' closure V
  refine ⟨B, hclV_cont.image continuous_subtype_val.continuousOn, ?_,
    Subtype.coe_image_subset E (closure V), ?_⟩
  · rw [ssubset_iff_subset_ne]
    refine ⟨?_, fun h_eq ↦ ?_⟩
    · calc
        A₀ = Subtype.val '' A₀' :=
          ((Subtype.image_preimage_val E A₀).trans (inter_eq_right.mpr hsub)).symm
        _ ⊆ Subtype.val '' closure V := image_mono hA₀'_sub_clV
    · have hqB : (q : X) ∈ B := mem_image_of_mem Subtype.val hq_clV
      have hqA₀ : (q : X) ∈ A₀ := h_eq ▸ hqB
      exact hq_nW (hA₀'W hqA₀)
  · rw [disjoint_left]
    rintro _ ⟨p, hp_clV, rfl⟩ hpF
    exact hclW_sub_Ucompl (closure_mono (connectedComponentIn_subset W p₀) hp_clV) (hF'U hpF)

end SubcontinuumEnlargement

section Witnesses

open Set

/-- Positive witness on `ℝ` for `TopologicalSpace.IsConnected.sUnion_of_forall_inter_nonempty`:
`[0, 1] ∪ ([1, 2] ∪ [0, 3])` is connected. -/
theorem isConnected_Icc_union_Icc_real :
    IsConnected (Icc (0 : ℝ) 1 ∪ ⋃₀ {Icc (1 : ℝ) 2, Icc (0 : ℝ) 3}) := by
  refine IsConnected.sUnion_of_forall_inter_nonempty (isConnected_Icc zero_le_one) ?_ ?_
  · rintro S (rfl | rfl)
    · exact isConnected_Icc (by norm_num)
    · exact isConnected_Icc (by norm_num)
  · rintro S (rfl | rfl)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩

/-- Negative witness on `ℝ` showing the non-disjointness assumption in
`TopologicalSpace.IsConnected.sUnion_of_forall_inter_nonempty` cannot be dropped: `[0, 1] ∪ [2, 3]`
is not connected. -/
theorem not_isConnected_Icc_union_Icc_disjoint_real :
    ¬ IsConnected (Icc (0 : ℝ) 1 ∪ ⋃₀ {Icc (2 : ℝ) 3}) := by
  intro h
  obtain ⟨x, hxU, hx_lt, hx_gt⟩ := h.isPreconnected (Iio (3 / 2 : ℝ)) (Ioi (3 / 2 : ℝ))
    isOpen_Iio isOpen_Ioi
    (by
      rintro y (⟨_, hy1⟩ | ⟨S, rfl, hy2, _⟩)
      · exact Or.inl (lt_of_le_of_lt hy1 (by norm_num))
      · exact Or.inr (lt_of_lt_of_le (by norm_num) hy2))
    ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩, by norm_num⟩
    ⟨2, Or.inr ⟨Icc 2 3, rfl, ⟨le_rfl, by norm_num⟩⟩, by norm_num⟩
  exact lt_asymm hx_lt hx_gt

/-- Positive witness on `unitInterval` (`[0, 1]`) for
`TopologicalSpace.IsConnected.isConnected_compl_connectedComponentIn_compl`: for `Q = (0, 1)`,
`(connectedComponentIn Qᶜ 0)ᶜ` is connected. -/
theorem isConnected_compl_connectedComponentIn_Ioo_compl_unitInterval :
    IsConnected (connectedComponentIn (Ioo (0 : unitInterval) 1)ᶜ (0 : unitInterval))ᶜ :=
  IsConnected.isConnected_compl_connectedComponentIn_compl (Q := Ioo (0 : unitInterval) 1)
    isOpen_Ioo (isConnected_Ioo zero_lt_one) isOpen_Ioo.isClosed_compl.isCompact
    fun h0 ↦ lt_irrefl (0 : unitInterval) h0.1

/-- Negative witness on `ℝ` showing connectedness of `Q` cannot be dropped in
`TopologicalSpace.IsConnected.isConnected_compl_connectedComponentIn_compl`: for the disconnected
open set `Q = (0, 1) ∪ (1, 2)`, `(connectedComponentIn Qᶜ 1)ᶜ` is disconnected. -/
theorem not_isConnected_compl_connectedComponentIn_union_Ioo_compl_real :
    ¬ IsConnected (connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ (1 : ℝ))ᶜ := by
  have h1_mem : (1 : ℝ) ∈ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ := by simp
  have hcomp_eq : connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ (1 : ℝ) = {1} := by
    refine Subset.antisymm (fun x hx ↦ by_contra fun hx1 ↦ ?_)
      (singleton_subset_iff.mpr (mem_connectedComponentIn h1_mem))
    have hconn := isConnected_connectedComponentIn_iff.mpr h1_mem
    rcases lt_or_gt_of_ne hx1 with hlt | hgt
    · obtain ⟨z, hzC, hz_gt, hz_lt⟩ := hconn.isPreconnected (Ioi (1 / 2 : ℝ)) (Iio (1 / 2 : ℝ))
        isOpen_Ioi isOpen_Iio
        (fun y hy ↦ by
          by_cases hy_half : y = 1 / 2
          · exfalso
            have hy_mem : y ∈ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ :=
              connectedComponentIn_subset _ _ hy
            exact hy_mem (Or.inl ⟨by norm_num [hy_half], by norm_num [hy_half]⟩)
          · exact (lt_or_gt_of_ne hy_half).symm)
        ⟨1, mem_connectedComponentIn h1_mem, by norm_num⟩
        ⟨x, hx, by
          by_contra hx_ge
          have hx_mem : x ∈ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ :=
            connectedComponentIn_subset _ _ hx
          exact hx_mem (Or.inl ⟨lt_of_lt_of_le (by norm_num) (not_lt.mp hx_ge), hlt⟩)⟩
      exact lt_asymm hz_gt hz_lt
    · obtain ⟨z, hzC, hz_lt, hz_gt⟩ := hconn.isPreconnected (Iio (3 / 2 : ℝ)) (Ioi (3 / 2 : ℝ))
        isOpen_Iio isOpen_Ioi
        (fun y hy ↦ by
          by_cases hy_half : y = 3 / 2
          · exfalso
            have hy_mem : y ∈ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ :=
              connectedComponentIn_subset _ _ hy
            exact hy_mem (Or.inr ⟨by norm_num [hy_half], by norm_num [hy_half]⟩)
          · exact lt_or_gt_of_ne hy_half)
        ⟨1, mem_connectedComponentIn h1_mem, by norm_num⟩
        ⟨x, hx, by
          by_contra hx_le
          have hx_mem : x ∈ (Ioo (0 : ℝ) 1 ∪ Ioo 1 2)ᶜ :=
            connectedComponentIn_subset _ _ hx
          exact hx_mem (Or.inr ⟨hgt, lt_of_le_of_lt (not_lt.mp hx_le) (by norm_num)⟩)⟩
      exact lt_asymm hz_lt hz_gt
  rw [hcomp_eq]
  intro h
  obtain ⟨z, hz_ne, hz_lt, hz_gt⟩ := h.isPreconnected (Iio (1 : ℝ)) (Ioi (1 : ℝ))
    isOpen_Iio isOpen_Ioi (fun y hy ↦ lt_or_gt_of_ne hy)
    ⟨0, zero_ne_one, zero_lt_one⟩ ⟨2, by norm_num, one_lt_two⟩
  exact lt_asymm hz_lt hz_gt

/-- Positive witness on `unitInterval` (`[0, 1]`) for
`TopologicalSpace.closure_inter_frontier_nonempty_of_connectedComponentIn_compl`: for `K = {1}`,
`closure (connectedComponentIn Kᶜ 0)` meets `frontier K`. -/
theorem closure_inter_frontier_nonempty_unitInterval :
    (closure (connectedComponentIn ({(1 : unitInterval)}ᶜ) (0 : unitInterval)) ∩
      frontier {(1 : unitInterval)}).Nonempty :=
  closure_inter_frontier_nonempty_of_connectedComponentIn_compl
    (singleton_nonempty 1) isClosed_singleton (by simp)

/-- Negative witness on `ℝ` showing closedness of `K` cannot be dropped in
`TopologicalSpace.closure_inter_nonempty_of_connectedComponentIn_compl`: for `K = (0, ∞)`,
`closure (connectedComponentIn Kᶜ 0) ∩ K = ∅`. -/
theorem not_closure_inter_nonempty_Ioi_real :
    ¬ (closure (connectedComponentIn ((Ioi (0 : ℝ))ᶜ) 0) ∩ Ioi 0).Nonempty := by
  have hsub : connectedComponentIn ((Ioi (0 : ℝ))ᶜ) 0 ⊆ Iic 0 :=
    (connectedComponentIn_subset _ 0).trans (by rw [compl_Ioi])
  have hcl : closure (connectedComponentIn ((Ioi (0 : ℝ))ᶜ) 0) ⊆ Iic 0 :=
    isClosed_Iic.closure_subset_iff.mpr hsub
  rintro ⟨x, hx_cl, hx_pos⟩
  exact not_le.mpr hx_pos (hcl hx_cl)

/-- Positive witness on `ℝ` for
`TopologicalSpace.IsContinuum.exists_strict_superset_subcontinuum_disjoint`: `[0, 1] ⊂ [0, 2]` can
be enlarged strictly inside `[0, 2]` while avoiding `{2}`. -/
theorem exists_strict_superset_subcontinuum_disjoint_Icc_real :
    ∃ B : Set ℝ, IsContinuum B ∧ Icc (0 : ℝ) 1 ⊂ B ∧ B ⊆ Icc 0 2 ∧ Disjoint B {2} :=
  (isContinuum_Icc_real (by norm_num)).exists_strict_superset_subcontinuum_disjoint
    (isContinuum_Icc_real zero_le_one) (Icc_subset_Icc_right (by norm_num))
    isClosed_singleton (disjoint_singleton_right.mpr (by norm_num))
    ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩

/-- Negative witness on `ℝ` showing closedness of `F` cannot be dropped in
`TopologicalSpace.IsContinuum.exists_strict_superset_subcontinuum_disjoint`: for `E = [0, 2]`,
`A₀ = [0, 1]`, and `F = (1, ∞)`, no continuum `B` satisfies `A₀ ⊂ B ⊆ E` and `Disjoint B F`. -/
theorem not_exists_strict_superset_subcontinuum_disjoint_Ioi_real :
    ¬ ∃ B : Set ℝ, IsContinuum B ∧ Icc (0 : ℝ) 1 ⊂ B ∧ B ⊆ Icc 0 2 ∧ Disjoint B (Ioi 1) := by
  rintro ⟨B, _, hsub_strict, hB_E, hB_disj⟩
  obtain ⟨b, hbB, hb_not⟩ := exists_of_ssubset hsub_strict
  have hb_le2 : b ≤ 2 := (hB_E hbB).2
  have hb_gt1 : 1 < b := by
    by_contra hb_le1
    push Not at hb_le1
    have hb_ge0 : 0 ≤ b := (hB_E hbB).1
    exact hb_not ⟨hb_ge0, hb_le1⟩
  exact disjoint_left.mp hB_disj hbB hb_gt1

end Witnesses

end TopologicalSpace
