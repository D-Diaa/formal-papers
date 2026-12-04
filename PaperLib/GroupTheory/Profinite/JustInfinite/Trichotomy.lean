module

public import PaperLib.GroupTheory.Profinite.JustInfinite.CosetTree

/-!
# The Wilson--Grigorchuk Trichotomy Theorem for Just Infinite Groups

This module proves the **Wilson--Grigorchuk Trichotomy Theorem** for just infinite groups,
completing the structural classification developed in `Basic`, `HomogeneousTree`, `FiniteResidual`,
`StructureLattice`, and `CosetTree`.

## Main definitions

All auxiliary finite-lattice and subgroup-transfer lemmas are kept private to this module; it
operates directly on `_root_.Group.IsJustInfinite`, `PaperLib.Group.IsHereditarilyJustInfinite`,
`PaperLib.Group.IsBranchGroup`, and `PaperLib.Group.StructureLattice`.

## Main results

All public declarations live in `namespace PaperLib.Group`:

- `IsJustInfinite.exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite_of_exists_isAtom`
  — atomic structure lattice case yielding a normal finite-index direct power of a hereditarily
  just infinite group.
- `PaperLib.Group.IsBranchGroup.residuallyFinite`,
  `PaperLib.Group.IsBranchGroup.not_isAtom_structureLattice`,
  `PaperLib.Group.not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup`,
  `not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite`,
  `PaperLib.Group.not_exists_isHereditarilyJustInfinite_and_isSimpleGroup_pi`:
  residual finiteness and atomlessness of branch groups and mutual exclusivity of the three
  trichotomy branches.
- `PaperLib.Group.IsJustInfinite.trichotomy`,
  `PaperLib.Group.IsJustInfinite.trichotomy_type`,
  `PaperLib.Group.IsJustInfinite.trichotomy_twoWay`,
  `PaperLib.Group.IsJustInfinite.trichotomy_iff_exists_or`:
  the Wilson--Grigorchuk Trichotomy Theorem and its condensed and exclusive reformulations.
- `PaperLib.Group.not_isAtom_structureLattice_treeAut`: concrete non-atomic branch-group theorem
  for `TreeAut (Fin 2)`.

## References

- J. S. Wilson, *Groups with every proper quotient finite*, Math. Proc. Cambridge Philos. Soc.
  **69** (1971), 373–391. DOI: 10.1017/S0305004100046818.
- R. I. Grigorchuk, *Just Infinite Branch Groups*, in *New Horizons in pro-p Groups*, Progr.
  Math. **184**, Birkhäuser Boston, 2000, pp. 121–179. DOI: 10.1007/978-1-4612-1380-2_4.
- J. S. Wilson, *On Just Infinite Abstract and Profinite Groups*, in *New Horizons in pro-p
  Groups*, Progr. Math. **184**, Birkhäuser Boston, 2000, pp. 181–203.
  DOI: 10.1007/978-1-4612-1380-2_5.
- L. Bartholdi, R. I. Grigorchuk, and Z. Šunić, *Branch groups*, in *Handbook of Algebra*,
  Vol. 3, Elsevier, 2003, pp. 989–1112. DOI: 10.1016/S1570-7954(03)80078-5.
-/

public section

universe u

open scoped Pointwise commutatorElement

namespace PaperLib.Group

open PaperLib _root_.Group

/-! ### 1. Finite Lattice Lifting Helpers -/

section Helpers

private lemma inf_finset_sup_distrib' {G : Type*} [Group G] (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) {ι : Type*} (x : StructureLattice G) (s : Finset ι)
    (f : ι → StructureLattice G) : x ⊓ s.sup f = s.sup (fun i ↦ x ⊓ f i) := by
  classical
  let ba := StructureLattice.booleanAlgebra hG hva
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, @inf_sup_left _ ba.toDistribLattice, ih]

private lemma mk_finset_iInf_eq' {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    (f : ι → Subgroup G) (hf : ∀ i, IsVirtualNormal G (f i)) :
    ∃ hvn : IsVirtualNormal G (⨅ i ∈ s, f i),
      StructureLattice.mk (⨅ i ∈ s, f i) hvn =
        s.inf (fun i ↦ StructureLattice.mk (f i) (hf i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (⨅ i ∈ (∅ : Finset ι), f i) = ⊤ := by simp
    exact ⟨hemp ▸ isVirtualNormal_top G, by simp [StructureLattice.top_def]⟩
  | @insert a s _ ih =>
    obtain ⟨hvn_s, heq_s⟩ := ih
    have hins : (⨅ i ∈ insert a s, f i) = f a ⊓ (⨅ i ∈ s, f i) := Finset.iInf_insert _ _ _
    refine ⟨hins ▸ (hf a).inf hvn_s, ?_⟩
    rw [Finset.inf_insert, ← heq_s, StructureLattice.mk_inf_mk]
    exact StructureLattice.mk_eq_mk_iff.mpr (by rw [hins])

private lemma mk_finset_iSup_eq' {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    (f : ι → Subgroup G) (hf : ∀ i, IsVirtualNormal G (f i)) :
    ∃ hvn : IsVirtualNormal G (⨆ i ∈ s, f i),
      StructureLattice.mk (⨆ i ∈ s, f i) hvn =
        s.sup (fun i ↦ StructureLattice.mk (f i) (hf i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ := by simp
    exact ⟨hemp ▸ isVirtualNormal_bot G, by simp [StructureLattice.bot_def]⟩
  | @insert a s _ ih =>
    obtain ⟨hvn_s, heq_s⟩ := ih
    have hins : (⨆ i ∈ insert a s, f i) = f a ⊔ (⨆ i ∈ s, f i) := Finset.iSup_insert _ _ _
    refine ⟨hins ▸ (hf a).sup hvn_s, ?_⟩
    rw [Finset.sup_insert, ← heq_s, StructureLattice.mk_sup_mk]
    exact StructureLattice.mk_eq_mk_iff.mpr (by rw [hins])

private lemma inf_eq_bot_of_mk_inf_eq_bot' {G : Type*} [Group G] (hG : IsJustInfinite G)
    {M A B : Subgroup G} [M.FiniteIndex] (hAM : A ≤ M) (hBM : B ≤ M)
    (hAn : (A.subgroupOf M).Normal) (hBn : (B.subgroupOf M).Normal)
    {hAvn : IsVirtualNormal G A} {hBvn : IsVirtualNormal G B}
    (hbot : StructureLattice.mk A hAvn ⊓ StructureLattice.mk B hBvn = ⊥) : A ⊓ B = ⊥ := by
  have hfin : Finite ↥(A ⊓ B) :=
    StructureLattice.mk_eq_bot_iff.mp (StructureLattice.mk_inf_mk A B hAvn hBvn ▸ hbot)
  have hsub_norm : ((A ⊓ B).subgroupOf M).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer (inf_le_left.trans hAM)]
    exact (le_inf ((Subgroup.normal_subgroupOf_iff_le_normalizer hAM).mp hAn)
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hBM).mp hBn)).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  have : IsJustInfinite G := hG
  exact IsJustInfinite.eq_bot_of_finite_of_normal_finiteIndex
    (inf_le_left.trans hAM) hsub_norm hfin

end Helpers

/-! ### 2. Atomic Case: Virtually a Direct Power of a Hereditarily Just Infinite Group -/

section AtomCase

namespace IsJustInfinite

/-- **Atom case of Wilson's structure theorem**: if `G` is just infinite, residually finite, and
not virtually abelian, and its structure lattice `Group.StructureLattice G` possesses an atom, then
`G` contains a normal finite-index subgroup `N` isomorphic to a finite direct power `Fin k → L`
(`1 ≤ k`) of a hereditarily just infinite group `L`. -/
theorem exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite_of_exists_isAtom
    {G : Type u} [Group G] (hG : IsJustInfinite G) (hRF : ResiduallyFinite G)
    (hva : ¬ IsVirtuallyAbelian G)
    (hatom : ∃ a : StructureLattice G,
      @IsAtom _ (StructureLattice.booleanAlgebra hG hva).toPreorder _ a) :
    ∃ (k : ℕ) (N : Subgroup G) (L : Type u),
      1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
        ∃ (_ : Group L), IsHereditarilyJustInfinite L ∧ Nonempty (N ≃* (Fin k → L)) := by
  classical
  obtain ⟨a, ha_atom⟩ := hatom
  have ha_at : IsAtom a := ha_atom
  obtain ⟨B, hB_vn, hB_mk⟩ := StructureLattice.exists_rep a
  let S_a : Subgroup G := MulAction.stabilizer G a
  have hSa_fi : S_a.FiniteIndex := StructureLattice.finiteIndex_stabilizer a
  have : (Subgroup.normalizer (B : Set G)).FiniteIndex := hB_vn
  let M : Subgroup G := S_a.normalCore
  have hM_norm : M.Normal := S_a.normalCore_normal
  have hM_fi : M.FiniteIndex := inferInstance
  let Q_S := S_a ⧸ (Subgroup.normalizer (B : Set G)).subgroupOf S_a
  have : Finite Q_S := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype Q_S := Fintype.ofFinite Q_S
  have hconjB_QS : ∀ s : S_a,
      MulAut.conj s.1 • B = MulAut.conj (Quotient.out (QuotientGroup.mk s : Q_S)).1 • B :=
    fun s ↦ by
      let q : Q_S := QuotientGroup.mk s
      have hrel : (Quotient.out q)⁻¹ * s ∈ (Subgroup.normalizer (B : Set G)).subgroupOf S_a :=
        QuotientGroup.eq.mp (Quotient.out_eq' q)
      have hfix : MulAut.conj ((Quotient.out q).1⁻¹ * s.1) • B = B :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp hrel
      conv_lhs => rw [show s.1 = (Quotient.out q).1 * ((Quotient.out q).1⁻¹ * s.1) by group,
        map_mul, mul_smul, hfix]
  let B₁ : Subgroup G := ⨅ q ∈ (Finset.univ : Finset Q_S), MulAut.conj (Quotient.out q).1 • B
  obtain ⟨hB₁_vn, hB₁_mk_eq⟩ := mk_finset_iInf_eq' (Finset.univ : Finset Q_S)
    (fun q ↦ MulAut.conj (Quotient.out q).1 • B) (fun _ ↦ hB_vn.conj_smul _)
  have hB₁_class : StructureLattice.mk B₁ hB₁_vn = a := by
    rw [hB₁_mk_eq]
    have hconst : (Finset.univ.inf fun q : Q_S ↦
          StructureLattice.mk (MulAut.conj (Quotient.out q).1 • B) (hB_vn.conj_smul _)) =
        Finset.univ.inf (fun _ : Q_S ↦ a) :=
      Finset.inf_congr rfl fun q _ ↦ by
        rw [← StructureLattice.smul_mk (Quotient.out q).1 B hB_vn, hB_mk]; exact (Quotient.out q).2
    rw [hconst, Finset.inf_const Finset.univ_nonempty]
  have hSa_norm_B₁ : S_a ≤ Subgroup.normalizer (B₁ : Set G) := fun s hs ↦ by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hsub : ∀ t : S_a, MulAut.conj t.1 • B₁ ≤ B₁ := fun t ↦ le_iInf₂ fun q _ ↦ by
      let q' : Q_S := QuotientGroup.mk (t⁻¹ * Quotient.out q)
      have hle : B₁ ≤ MulAut.conj (Quotient.out q').1 • B :=
        iInf₂_le (f := fun r (_ : r ∈ (Finset.univ : Finset Q_S)) ↦
          MulAut.conj (Quotient.out r).1 • B) q' (Finset.mem_univ q')
      have hsmul := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj t.1).mpr hle
      rwa [← hconjB_QS (t⁻¹ * Quotient.out q), Subgroup.coe_mul, Subgroup.coe_inv,
        ← mul_smul, ← map_mul, mul_inv_cancel_left] at hsmul
    exact le_antisymm (hsub ⟨s, hs⟩) fun x hx ↦
      ⟨s⁻¹ * x * s, hsub ⟨s, hs⟩⁻¹ ⟨x, hx, by simp⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
  let L₀ : Subgroup G := M ⊓ B₁
  have hM_vn : IsVirtualNormal G M := isVirtualNormal_of_normal M
  have hL₀_vn : IsVirtualNormal G L₀ := hM_vn.inf hB₁_vn
  have hL₀_class : StructureLattice.mk L₀ hL₀_vn = a := by
    rw [← StructureLattice.mk_inf_mk M B₁ hM_vn hB₁_vn,
      StructureLattice.mk_eq_top_iff.mpr hM_fi, top_inf_eq, hB₁_class]
  have hSa_norm_L₀ : S_a ≤ Subgroup.normalizer (L₀ : Set G) :=
    (le_inf Subgroup.le_normalizer_of_normal hSa_norm_B₁).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  let T := G ⧸ S_a
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  let k : ℕ := Fintype.card T
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
  let eFin : Fin k ≃ T := (Fintype.equivFin T).symm
  let g_rep : Fin k → G := fun i ↦ Quotient.out (eFin i)
  let L_fam : Fin k → Subgroup G := fun i ↦ MulAut.conj (g_rep i) • L₀
  have hconj_L₀ : ∀ g : G, MulAut.conj g • L₀ = L_fam (eFin.symm (QuotientGroup.mk g)) :=
    fun g ↦ by
      let q : T := QuotientGroup.mk g
      have hrel : (g_rep (eFin.symm q))⁻¹ * g ∈ S_a := by
        dsimp only [g_rep]; rw [eFin.apply_symm_apply q]
        exact QuotientGroup.eq.mp (Quotient.out_eq' q)
      have hfix : MulAut.conj ((g_rep (eFin.symm q))⁻¹ * g) • L₀ = L₀ :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp (hSa_norm_L₀ hrel)
      dsimp only [L_fam]
      conv_lhs => rw [show g = g_rep (eFin.symm q) * ((g_rep (eFin.symm q))⁻¹ * g) by group,
        map_mul, mul_smul, hfix]
  have hL_le_M : ∀ i, L_fam i ≤ M := fun i ↦ by
    have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj (g_rep i)).mpr
      (inf_le_left : L₀ ≤ M)
    rwa [Subgroup.Normal.conj_smul_eq_self (g_rep i) M] at h
  have hL_norm_M : ∀ i, ((L_fam i).subgroupOf M).Normal := fun i ↦ by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer (hL_le_M i), normalizer_conj_smul]
    have h := Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj (g_rep i)).mpr
      (S_a.normalCore_le.trans hSa_norm_L₀)
    rwa [Subgroup.Normal.conj_smul_eq_self (g_rep i) M] at h
  have hL_vn : ∀ i, IsVirtualNormal G (L_fam i) := fun i ↦ hL₀_vn.conj_smul (g_rep i)
  have hL_class : ∀ i, StructureLattice.mk (L_fam i) (hL_vn i) = g_rep i • a := fun i ↦ by
    rw [← hL₀_class, StructureLattice.smul_mk]
  have hclass_inj : Function.Injective (fun i : Fin k ↦ g_rep i • a) := fun i j hij ↦ by
    have hmem : (g_rep i)⁻¹ * g_rep j ∈ S_a := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact hij.symm
    exact eFin.injective ((Quotient.out_eq' (eFin i)).symm.trans
      ((QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq' (eFin j))))
  have hga_atom : ∀ i, IsAtom (g_rep i • a) := fun i ↦
    ⟨fun h0 ↦ ha_at.1 (by simpa [← mul_smul] using congrArg ((g_rep i)⁻¹ • ·) h0),
      fun b hb ↦ by
        have hb' : (g_rep i)⁻¹ • b < a := lt_of_le_of_ne
          (by simpa [← mul_smul] using (StructureLattice.smul_le_smul_iff (g_rep i)⁻¹).mpr hb.le)
          fun heq ↦ hb.ne (by simpa [← mul_smul] using congrArg (g_rep i • ·) heq)
        simpa [← mul_smul] using congrArg (g_rep i • ·) (ha_at.2 _ hb')⟩
  have hL_disj : Pairwise fun i j : Fin k ↦ L_fam i ⊓ L_fam j = ⊥ := fun i j hij ↦ by
    have hlat_disj : (g_rep i • a) ⊓ (g_rep j • a) = ⊥ := by
      by_contra hne
      exact hij (hclass_inj (((hga_atom i).le_iff_eq hne |>.mp inf_le_left).symm.trans
        ((hga_atom j).le_iff_eq hne |>.mp inf_le_right)))
    exact inf_eq_bot_of_mk_inf_eq_bot' hG (hL_le_M i) (hL_le_M j) (hL_norm_M i) (hL_norm_M j)
      (hAvn := hL_vn i) (hBvn := hL_vn j) (by rw [hL_class i, hL_class j]; exact hlat_disj)
  have hcomm_L : Pairwise fun i j : Fin k ↦
      ∀ x y : G, x ∈ L_fam i → y ∈ L_fam j → Commute x y := fun i j hij x y hx hy ↦
    (Subgroup.mem_centralizer_iff.mp (le_centralizer_of_normal_subgroupOf_of_inf_eq_bot
      (hL_le_M i) (hL_le_M j) (hL_norm_M i) (hL_norm_M j) (hL_disj hij) hx) y hy).symm
  have hind_L : iSupIndep L_fam := fun i ↦ by
    rw [disjoint_iff]
    let S_oth : Finset (Fin k) := Finset.univ.erase i
    let K_oth : Subgroup G := ⨆ j ∈ S_oth, L_fam j
    have hsup_eq : (⨆ (j : Fin k) (_ : j ≠ i), L_fam j) = K_oth :=
      le_antisymm
        (iSup₂_le fun j hji ↦ le_biSup L_fam (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
        (iSup₂_le fun j hj ↦ le_iSup₂_of_le j (Finset.mem_erase.mp hj).1 le_rfl)
    rw [hsup_eq]
    obtain ⟨hK_vn, hK_mk⟩ := mk_finset_iSup_eq' S_oth L_fam hL_vn
    have hlat_bot : StructureLattice.mk (L_fam i) (hL_vn i) ⊓
        StructureLattice.mk K_oth hK_vn = ⊥ := by
      rw [hK_mk, inf_finset_sup_distrib' hG hva]
      refine le_bot_iff.mp (Finset.sup_le fun j hj ↦ ?_)
      rw [StructureLattice.mk_inf_mk (L_fam i) (L_fam j) (hL_vn i) (hL_vn j),
        StructureLattice.mk_eq_bot_iff.mpr
          (by rw [hL_disj (Finset.mem_erase.mp hj).1.symm]; infer_instance)]
    have hK_le_M : K_oth ≤ M := iSup₂_le fun j _ ↦ hL_le_M j
    have hK_norm_M : (K_oth.subgroupOf M).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hK_le_M]
      refine fun m hm ↦ Subgroup.mem_normalizer_iff_map_conj_eq.mpr ?_
      have hsub : ∀ u ∈ M, K_oth.map (MulAut.conj u).toMonoidHom ≤ K_oth := fun u hu ↦ by
        rw [Subgroup.map_le_iff_le_comap]
        refine iSup₂_le fun j hj ↦ Subgroup.map_le_iff_le_comap.mp ?_
        have hnorm_j := (Subgroup.normal_subgroupOf_iff_le_normalizer (hL_le_M j)).mp (hL_norm_M j)
        have heq_j : MulAut.conj u • L_fam j = L_fam j :=
          Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm_j hu)
        change MulAut.conj u • L_fam j ≤ K_oth
        rw [heq_j]; exact le_biSup L_fam hj
      exact le_antisymm (hsub m hm) fun x hx ↦
        ⟨m⁻¹ * x * m, hsub m⁻¹ (M.inv_mem hm) ⟨x, hx, by simp⟩,
          by simp [MulAut.conj_apply, mul_assoc]⟩
    exact inf_eq_bot_of_mk_inf_eq_bot' hG (hL_le_M i) hK_le_M (hL_norm_M i) hK_norm_M hlat_bot
  let N : Subgroup G := ⨆ i : Fin k, L_fam i
  have hN_norm : N.Normal := ⟨fun x hx g ↦
    (iSup_le (a := N.comap (MulAut.conj g).toMonoidHom) fun i ↦
      Subgroup.map_le_iff_le_comap.mp <| by
        change MulAut.conj g • (MulAut.conj (g_rep i) • L₀) ≤ N
        rw [← mul_smul, ← map_mul, hconj_L₀ (g * g_rep i)]; exact le_iSup L_fam _) hx⟩
  have hN_ne_bot : N ≠ ⊥ := fun h0 ↦ ha_at.1 <| by
    let i₀ : Fin k := eFin.symm (QuotientGroup.mk 1)
    have hL₀_eq : L_fam i₀ = L₀ := by rw [← hconj_L₀ 1, map_one, one_smul]
    have hL₀_bot : L₀ = ⊥ := le_bot_iff.mp (h0 ▸ hL₀_eq ▸ le_iSup L_fam i₀)
    exact hL₀_class ▸ StructureLattice.mk_eq_bot_iff.mpr (by rw [hL₀_bot]; infer_instance)
  have hN_fi : N.FiniteIndex :=
    IsJustInfinite.finiteIndex_of_normal_of_ne_bot (hG := hG) hN_norm hN_ne_bot
  let coprodHom := Subgroup.noncommPiCoprod hcomm_L
  have hcoprod_inj : Function.Injective coprodHom :=
    Subgroup.injective_noncommPiCoprod_of_iSupIndep hind_L
  let eProdN : (∀ i : Fin k, L_fam i) ≃* N :=
    (MonoidHom.ofInjective hcoprod_inj).trans
      (_root_.MulEquiv.subgroupCongr Subgroup.noncommPiCoprod_range)
  let eNPi : N ≃* (Fin k → L₀) :=
    eProdN.symm.trans
      (_root_.MulEquiv.piCongrRight fun i ↦ (L₀.equivSMul (MulAut.conj (g_rep i))).symm)
  have hL₀_HJI : IsHereditarilyJustInfinite L₀ := by
    have _ : ResiduallyFinite G := hRF
    refine isHereditarilyJustInfinite_iff.mpr ⟨inferInstance, fun U hU_fi ↦ ?_⟩
    have hL₀_inf : Infinite L₀ := not_finite_iff_infinite.mp fun hfin ↦
      ha_at.1 (hL₀_class ▸ StructureLattice.mk_eq_bot_iff.mpr hfin)
    have hU_inf : Infinite U := not_finite_iff_infinite.mp fun hfin ↦ by
      have : Finite L₀ := U.finite_iff_finite_and_finiteIndex.mpr ⟨hfin, hU_fi⟩
      exact hL₀_inf.false
    let i₀ : Fin k := eFin.symm (QuotientGroup.mk 1)
    have hg_i₀_S : g_rep i₀ ∈ S_a := by
      have hrel : (Quotient.out (eFin i₀))⁻¹ * 1 ∈ S_a :=
        QuotientGroup.eq.mp ((Quotient.out_eq' (eFin i₀)).trans (eFin.apply_symm_apply _))
      simpa using S_a.inv_mem hrel
    have hL_i₀_eq : L_fam i₀ = L₀ :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (hSa_norm_L₀ hg_i₀_S)
    let U_G : Subgroup G := U.map L₀.subtype
    have hUG_rel : U_G.IsFiniteRelIndex L₀ := by
      rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
      have heq : U_G.subgroupOf L₀ = U := Subgroup.ext fun x ↦
        ⟨fun ⟨_, hy, hyx⟩ ↦ L₀.subtype_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rwa [heq]
    let P_U : Subgroup (∀ i : Fin k, L_fam i) :=
      (U_G.subgroupOf (L_fam i₀)).comap (Pi.evalMonoidHom (fun i ↦ L_fam i) i₀)
    have : (U_G.subgroupOf (L_fam i₀)).FiniteIndex := by
      have : (U_G.subgroupOf L₀).FiniteIndex := hUG_rel.to_finiteIndex_subgroupOf
      rwa [hL_i₀_eq]
    have : P_U.FiniteIndex := inferInstance
    let M_U : Subgroup G := (P_U.map eProdN.toMonoidHom).map N.subtype
    have hMU_fi : M_U.FiniteIndex := ⟨by
      rw [Subgroup.index_map_subtype]
      exact mul_ne_zero
        (Subgroup.FiniteIndex.map_of_surjective P_U eProdN.surjective).index_ne_zero
        hN_fi.index_ne_zero⟩
    refine isJustInfinite_iff_finiteIndex.mpr ⟨hU_inf, fun K hK_norm hK_ne ↦ ?_⟩
    let K_G : Subgroup G := (K.map U.subtype).map L₀.subtype
    have hKG_le_UG : K_G ≤ U_G := by rintro _ ⟨_, ⟨⟨y, hyU⟩, _, rfl⟩, rfl⟩; exact ⟨y, hyU, rfl⟩
    have hKG_ne : K_G ≠ ⊥ := fun h0 ↦ hK_ne <| eq_bot_iff.mpr fun x hxK ↦
      Subgroup.mem_bot.mpr <| Subtype.ext <| Subtype.ext <|
        Subgroup.mem_bot.mp (h0 ▸ (⟨x.1, ⟨x, hxK, rfl⟩, rfl⟩ : x.1.1 ∈ K_G))
    have hMU_norm_KG : M_U ≤ Subgroup.normalizer (K_G : Set G) := by
      rintro _ ⟨_, ⟨f, hfP, rfl⟩, rfl⟩
      change coprodHom f ∈ Subgroup.normalizer (K_G : Set G)
      rw [Subgroup.mem_normalizer_iff_map_conj_eq]
      obtain ⟨u_L₀, hu_U, hu₀_eq⟩ := (hfP : (f i₀).1 ∈ U_G)
      let u₀ : U := ⟨u_L₀, hu_U⟩
      have hdecomp : f = Pi.mulSingle i₀ (f i₀) * Function.update f i₀ 1 := by
        ext j; by_cases hji : j = i₀ <;> [subst hji; skip] <;> simp [*]
      have hsingle : coprodHom (Pi.mulSingle i₀ (f i₀)) = u₀.1.1 :=
        (Subgroup.noncommPiCoprod_mulSingle i₀ (f i₀)).trans hu₀_eq.symm
      have hrest_comm : ∀ x ∈ K_G, Commute (coprodHom (Function.update f i₀ 1)) x :=
        fun x hx ↦ by
          have hx_Li₀ : x ∈ L_fam i₀ :=
            hL_i₀_eq.symm ▸ ((hKG_le_UG hx).elim fun z hz ↦ hz.2 ▸ z.2)
          rw [Subgroup.noncommPiCoprod_apply]
          refine (Finset.noncommProd_induction _ _ _ (fun a ↦ Commute x a)
            (fun _ _ ↦ Commute.mul_right) (Commute.one_right x) fun j _ ↦ ?_).symm
          by_cases hji : j = i₀
          · subst hji; simp [Commute.one_right]
          · exact hcomm_L (Ne.symm hji) x _ hx_Li₀ (Function.update f i₀ 1 j).2
      have hconj_u₀ : ∀ (v : U) {x : G}, x ∈ K_G → v.1.1 * x * v.1.1⁻¹ ∈ K_G := by
        rintro v _ ⟨_, ⟨k_el, hkK, rfl⟩, rfl⟩
        exact ⟨_, ⟨v * k_el * v⁻¹, hK_norm.conj_mem k_el hkK v, rfl⟩, by simp [mul_assoc]⟩
      ext z
      rw [Subgroup.mem_map]
      refine ⟨?_, fun hz ↦ ⟨(coprodHom f)⁻¹ * z * coprodHom f, ?_,
        by simp [MulAut.conj_apply, mul_assoc]⟩⟩
      · rintro ⟨x, hx, rfl⟩
        change coprodHom f * x * (coprodHom f)⁻¹ ∈ K_G
        rw [hdecomp, map_mul, hsingle]
        have hc := (hrest_comm x hx).eq
        have heq_conj : (u₀.1.1 * coprodHom (Function.update f i₀ 1)) * x *
            (u₀.1.1 * coprodHom (Function.update f i₀ 1))⁻¹ = u₀.1.1 * x * u₀.1.1⁻¹ := by
          calc
            (u₀.1.1 * coprodHom (Function.update f i₀ 1)) * x *
                (u₀.1.1 * coprodHom (Function.update f i₀ 1))⁻¹
              = u₀.1.1 * (coprodHom (Function.update f i₀ 1) * x) *
                  (coprodHom (Function.update f i₀ 1))⁻¹ * u₀.1.1⁻¹ := by group
            _ = u₀.1.1 * (x * coprodHom (Function.update f i₀ 1)) *
                  (coprodHom (Function.update f i₀ 1))⁻¹ * u₀.1.1⁻¹ := by rw [hc]
            _ = u₀.1.1 * x * u₀.1.1⁻¹ := by group
        rw [heq_conj]; exact hconj_u₀ u₀ hx
      · have huz : u₀.1.1⁻¹ * z * u₀.1.1 ∈ K_G := by simpa using hconj_u₀ u₀⁻¹ hz
        have hc := (hrest_comm (u₀.1.1⁻¹ * z * u₀.1.1) huz).eq
        have hdecomp_inv : (coprodHom f)⁻¹ * z * coprodHom f = u₀.1.1⁻¹ * z * u₀.1.1 := by
          rw [hdecomp, map_mul, hsingle]
          calc
            (u₀.1.1 * coprodHom (Function.update f i₀ 1))⁻¹ * z *
                (u₀.1.1 * coprodHom (Function.update f i₀ 1))
              = (coprodHom (Function.update f i₀ 1))⁻¹ *
                  ((u₀.1.1⁻¹ * z * u₀.1.1) * coprodHom (Function.update f i₀ 1)) := by group
            _ = (coprodHom (Function.update f i₀ 1))⁻¹ *
                  (coprodHom (Function.update f i₀ 1) * (u₀.1.1⁻¹ * z * u₀.1.1)) := by rw [← hc]
            _ = u₀.1.1⁻¹ * z * u₀.1.1 := by group
        rwa [hdecomp_inv]
    have hKG_vn : IsVirtualNormal G K_G := Subgroup.finiteIndex_of_le hMU_norm_KG
    have hKG_not_bot : StructureLattice.mk K_G hKG_vn ≠ ⊥ := fun hfin_mk ↦ by
      have hUG_le_MU : U_G ≤ M_U := by
        rintro _ ⟨u, huU, rfl⟩
        let p : ∀ i : Fin k, L_fam i := Pi.mulSingle i₀ ⟨u.1, hL_i₀_eq.symm ▸ u.2⟩
        have hp_mem : p ∈ P_U := by
          change (p i₀).1 ∈ U_G; simp only [p, Pi.mulSingle_eq_same]; exact ⟨u, huU, rfl⟩
        exact ⟨eProdN p, ⟨p, hp_mem, rfl⟩,
          by change coprodHom p = u.1; exact Subgroup.noncommPiCoprod_mulSingle i₀ _⟩
      have : IsJustInfinite G := hG
      exact hKG_ne (IsJustInfinite.eq_bot_of_finite_of_normal_finiteIndex
        (hKG_le_UG.trans hUG_le_MU)
        ((Subgroup.normal_subgroupOf_iff_le_normalizer (hKG_le_UG.trans hUG_le_MU)).mpr hMU_norm_KG)
        (StructureLattice.mk_eq_bot_iff.mp hfin_mk))
    have hKG_le_L₀ : K_G ≤ L₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hmk_le : StructureLattice.mk K_G hKG_vn ≤ a := by
      rw [← hL₀_class, StructureLattice.mk_le_mk_iff]
      exact ⟨by rw [Subgroup.relIndex_eq_one.mpr hKG_le_L₀]; exact one_ne_zero⟩
    have hmk_eq := StructureLattice.mk_eq_mk_iff.mp
      ((ha_at.le_iff_eq hKG_not_bot).mp hmk_le |>.trans hL₀_class.symm)
    have : K_G.IsFiniteRelIndex L₀ := hmk_eq.1
    have hUG_le_L₀ : U_G ≤ L₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hKG_fi_UG : K_G.IsFiniteRelIndex U_G :=
      Subgroup.isFiniteRelIndex_of_le_right K_G hUG_le_L₀
    have : (K_G.subgroupOf U_G).FiniteIndex := hKG_fi_UG.to_finiteIndex_subgroupOf
    have : Finite (U_G ⧸ K_G.subgroupOf U_G) := Subgroup.finite_quotient_of_finiteIndex
    let barQ : U ⧸ K → U_G ⧸ K_G.subgroupOf U_G :=
      Quotient.lift (fun u : U ↦ QuotientGroup.mk ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩) fun x y hxy ↦
        QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <|
          ⟨x.1⁻¹ * y.1, ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy, rfl⟩, rfl⟩
    have hbar_inj : Function.Injective barQ := fun q₁ q₂ hq ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
      apply QuotientGroup.eq.mpr
      obtain ⟨_, ⟨z, hzK, hzx⟩, hval⟩ := QuotientGroup.eq.mp hq
      have hxy_eq : z = x⁻¹ * y := Subtype.ext (Subtype.ext ((congrArg Subtype.val hzx).trans hval))
      exact hxy_eq ▸ hzK
    have : Finite (U ⧸ K) := Finite.of_injective barQ hbar_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  exact ⟨k, N, L₀, hk_pos, hN_norm, hN_fi, inferInstance, hL₀_HJI, ⟨eNPi⟩⟩

end IsJustInfinite

end AtomCase

/-! ### 3. Residual Finiteness, Atomless Structure Lattice of Branch Groups, and Exclusivity -/

section MutualExclusivity

/-- Every branch group is residually finite. -/
theorem IsBranchGroup.residuallyFinite {G : Type*} [Group G] (hG : IsBranchGroup G) :
    ResiduallyFinite G := by
  obtain ⟨m, _, ρ, hρ_inj, _, _⟩ := hG.exists_branchAction
  refine residuallyFinite_iff_forall_finiteIndex.mpr fun g hg ↦ hρ_inj <| by
    rw [map_one]; ext1 v
    exact HomogeneousTree.mem_levelStabilizer_iff.mp
      (hg (HomogeneousTree.levelStabilizer ρ v.1.length)) ⟨v, rfl⟩

private lemma residuallyFinite_pi {ι L : Type*} [Group L] [ResiduallyFinite L] :
    ResiduallyFinite (ι → L) :=
  residuallyFinite_iff_forall_finiteIndex.mpr fun f hf ↦ funext fun i ↦
    (residuallyFinite_iff_forall_finiteIndex.mp ‹ResiduallyFinite L›) (f i) fun H _ ↦
      hf (H.comap (Pi.evalMonoidHom (fun _ : ι ↦ L) i))

private lemma residuallyFinite_of_subgroup_finiteIndex {G : Type*} [Group G]
    (N : Subgroup G) [hN_fi : N.FiniteIndex] [ResiduallyFinite N] : ResiduallyFinite G :=
  residuallyFinite_iff_forall_finiteIndex.mpr fun g hg ↦ by
    by_cases hgN : g ∈ N
    · have h1 : (⟨g, hgN⟩ : N) = 1 :=
        (residuallyFinite_iff_forall_finiteIndex.mp ‹ResiduallyFinite N›) ⟨g, hgN⟩ fun H hH ↦ by
          have hmap_fi : (H.map N.subtype).FiniteIndex := ⟨by
            rw [Subgroup.index_map_subtype]
            exact mul_ne_zero hH.index_ne_zero hN_fi.index_ne_zero⟩
          obtain ⟨x, hxH, hxg⟩ := @hg (H.map N.subtype) hmap_fi
          exact (Subtype.ext hxg : x = ⟨g, hgN⟩) ▸ hxH
      exact congrArg Subtype.val h1
    · exact False.elim (hgN (N.normalCore_le (hg N.normalCore)))

private lemma not_residuallyFinite_of_normal_finiteIndex_pi_isSimpleGroup {G : Type*} [Group G]
    {k : ℕ} {N : Subgroup G} {L : Type*} (hk : 1 ≤ k)
    [Group L] [IsSimpleGroup L] [Infinite L] (e : N ≃* (Fin k → L)) :
    ¬ ResiduallyFinite G := fun _ ↦ by
  have _ : ResiduallyFinite N := inferInstance
  let i₀ : Fin k := ⟨0, by omega⟩
  let ι_L : L →* N := e.symm.toMonoidHom.comp
    { toFun := fun x j ↦ if j = i₀ then x else 1
      map_one' := by ext j; simp
      map_mul' := fun x y ↦ by ext j; by_cases h : j = i₀ <;> simp [h] }
  have hι_inj : Function.Injective ι_L := fun x y hxy ↦ by
    simpa [ι_L] using congrFun (congrArg e hxy) i₀
  have hRF_L : ResiduallyFinite L :=
    residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun x hx ↦
      hι_inj <| by
        rw [map_one]
        exact eq_one_of_forall_finiteIndexNormalSubgroup (ι_L x) fun K ↦ hx (K.comap ι_L)
  exact PaperLib.IsSimpleGroup.not_residuallyFinite hRF_L

/-- **Atomlessness of `StructureLattice G` for branch groups**: for any branch group `G`, its
Wilson structure lattice `PaperLib.Group.StructureLattice G` contains no atoms. -/
theorem IsBranchGroup.not_isAtom_structureLattice {G : Type*} [Group G]
    (hG : IsBranchGroup G) (a : StructureLattice G) : ¬ IsAtom a := by
  classical
  intro ha_atom
  have hG_inf : Infinite G := hG.infinite
  obtain ⟨m, hm, ρ, hρ_inj, htrans, hrist⟩ := hG.exists_branchAction
  obtain ⟨H, hH_vn, hH_mk⟩ := StructureLattice.exists_rep a
  let N_H : Subgroup G := Subgroup.normalizer (H : Set G)
  have hNH_fi : N_H.FiniteIndex := hH_vn
  have hRv_vn : ∀ (k : ℕ) (v : HomogeneousTree.LevelVertex m k),
      IsVirtualNormal G (HomogeneousTree.rigidVertexStabilizer ρ v.1) := fun k v ↦ by
    have : (HomogeneousTree.levelStabilizer ρ k).FiniteIndex := inferInstance
    refine Subgroup.finiteIndex_of_le (H := HomogeneousTree.levelStabilizer ρ k) fun g hg ↦ ?_
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hconj := HomogeneousTree.rigidVertexStabilizer_conj ρ g v.1
    have hfix : ρ g v.1 = v.1 := HomogeneousTree.mem_levelStabilizer_iff.mp hg v
    simpa [hfix, HomogeneousTree.Aut.smul_vertex_def] using hconj
  have hRv_inf : ∀ (k : ℕ) (v : HomogeneousTree.LevelVertex m k),
      Infinite (HomogeneousTree.rigidVertexStabilizer ρ v.1) := fun k v ↦ by
    by_contra hfin_v; rw [not_infinite_iff_finite] at hfin_v
    have hfin_w : ∀ w : HomogeneousTree.LevelVertex m k,
        Finite (HomogeneousTree.rigidVertexStabilizer ρ w.1) := fun w ↦ by
      obtain ⟨g, hg⟩ := htrans.exists_smul_eq v w
      have hconj : (HomogeneousTree.rigidVertexStabilizer ρ v.1).map
          (MulAut.conj g).toMonoidHom = HomogeneousTree.rigidVertexStabilizer ρ w.1 := by
        rw [HomogeneousTree.rigidVertexStabilizer_conj]
        exact congrArg (fun x : HomogeneousTree.LevelVertex m k ↦
          HomogeneousTree.rigidVertexStabilizer ρ x.1) hg
      exact Finite.of_equiv (HomogeneousTree.rigidVertexStabilizer ρ v.1)
        (((HomogeneousTree.rigidVertexStabilizer ρ v.1).equivMapOfInjective
          (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).trans
            (_root_.MulEquiv.subgroupCongr hconj)).toEquiv
    have : Finite (∀ w : HomogeneousTree.LevelVertex m k,
        HomogeneousTree.rigidVertexStabilizer ρ w.1) := Pi.finite
    have : Finite (HomogeneousTree.rigidLevelStabilizer ρ k) :=
      Finite.of_equiv _ (HomogeneousTree.rigidLevelStabilizerMulEquiv hρ_inj k).toEquiv
    have : (HomogeneousTree.rigidLevelStabilizer ρ k).FiniteIndex := hrist k
    exact (HomogeneousTree.rigidLevelStabilizer_infinite_of_finiteIndex ρ k).false
  have hex_level_le : ∀ n : ℕ,
      ∃ v : HomogeneousTree.LevelVertex m n,
        a ≤ StructureLattice.mk (HomogeneousTree.rigidVertexStabilizer ρ v.1) (hRv_vn n v) := by
    intro n
    have hH_inf : Infinite H := not_finite_iff_infinite.mp fun hfin ↦
      ha_atom.1 (hH_mk ▸ StructureLattice.mk_eq_bot_iff.mpr hfin)
    let K_n : Subgroup G := HomogeneousTree.levelStabilizer ρ n
    have hHKn_inf : Infinite ↥(H ⊓ K_n) := not_finite_iff_infinite.mp fun hfin ↦ by
      have hrel : K_n.IsFiniteRelIndex H := Subgroup.isFiniteRelIndex_of_finiteIndex
      have hfi_sub : ((H ⊓ K_n).subgroupOf H).FiniteIndex := by
        have heq : (H ⊓ K_n).subgroupOf H = K_n.subgroupOf H := by ext x; simp
        rw [heq]; exact hrel.to_finiteIndex_subgroupOf
      have hfin_sub : Finite ((H ⊓ K_n).subgroupOf H) := Finite.of_injective
        (fun x : (H ⊓ K_n).subgroupOf H ↦ (⟨x.1.1, x.2⟩ : ↥(H ⊓ K_n)))
        fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥(H ⊓ K_n) ↦ z.1) hxy))
      have : Finite H := ((H ⊓ K_n).subgroupOf H).finite_iff_finite_and_finiteIndex.mpr
        ⟨hfin_sub, hfi_sub⟩
      exact hH_inf.false
    obtain ⟨⟨x, hxH, hxKn⟩, hx_ne⟩ : ∃ z : ↥(H ⊓ K_n), z ≠ 1 := exists_ne 1
    have hx1 : x ≠ 1 := fun h0 ↦ hx_ne (Subtype.ext h0)
    have hmove : ∃ w : HomogeneousTree.Vertex m, ρ x w ≠ w := by
      by_contra hall; push Not at hall
      exact hx1 (hρ_inj (by rw [map_one]; exact HomogeneousTree.Aut.ext hall))
    obtain ⟨w, hw_move⟩ := hmove
    let r := max n w.1.length
    have hmove_r : ∃ u : HomogeneousTree.LevelVertex m r, ρ x u.1 ≠ u.1 := by
      let pad : List ℕ := List.replicate (r - w.1.length) 0
      let u : HomogeneousTree.LevelVertex m r :=
        ⟨⟨w.1 ++ pad, fun i hi ↦ by
          rw [List.length_append, List.length_replicate] at hi
          by_cases hiw : i < w.1.length
          · rw [List.getElem_append_left hiw]; exact w.2 i hiw
          · rw [List.getElem_append_right (Nat.le_of_not_lt hiw), List.getElem_replicate]
            exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (hm i)⟩,
          by rw [List.length_append, List.length_replicate]; omega⟩
      refine ⟨u, fun hfix_u ↦ hw_move ?_⟩
      have hpref : (ρ x w).1 <+: u.1.1 := by
        rw [← hfix_u]; exact (ρ x).isPrefix_apply (List.prefix_append w.1 pad)
      have hlen_xw : (ρ x w).1.length = w.1.length := (ρ x).length_apply w
      have htake : (ρ x w).1 = u.1.1.take w.1.length := by
        simpa [hlen_xw] using List.prefix_iff_eq_take.mp hpref
      have htake_u : u.1.1.take w.1.length = w.1 := List.take_left
      exact HomogeneousTree.Vertex.ext (htake.trans htake_u)
    obtain ⟨u, hu_move⟩ := hmove_r
    let v : HomogeneousTree.LevelVertex m n :=
      ⟨u.1.take n,
        HomogeneousTree.Vertex.length_take_of_le u.1 (by rw [u.2]; exact le_max_left _ _)⟩
    refine ⟨v, ?_⟩
    let Ru : Subgroup G := HomogeneousTree.rigidVertexStabilizer ρ u.1
    let Rv : Subgroup G := HomogeneousTree.rigidVertexStabilizer ρ v.1
    have hRu_le_Rv : Ru ≤ Rv := fun g hg z hz ↦
      hg z (fun hp ↦ hz ((u.1.take_prefix n).trans hp))
    let Ru' : Subgroup G := Ru ⊓ N_H
    have hRu'_inf : Infinite Ru' := not_finite_iff_infinite.mp fun hfin ↦ by
      have hrel : N_H.IsFiniteRelIndex Ru := Subgroup.isFiniteRelIndex_of_finiteIndex
      have hfi_sub : (Ru'.subgroupOf Ru).FiniteIndex := by
        have heq : Ru'.subgroupOf Ru = N_H.subgroupOf Ru := by ext z; simp [Ru']
        rw [heq]; exact hrel.to_finiteIndex_subgroupOf
      have hfin_sub : Finite (Ru'.subgroupOf Ru) := Finite.of_injective
        (fun z : Ru'.subgroupOf Ru ↦ (⟨z.1.1, z.2⟩ : Ru'))
        fun z₁ z₂ hz ↦ Subtype.ext (Subtype.ext (congrArg (fun w : Ru' ↦ w.1) hz))
      have : Finite Ru := (Ru'.subgroupOf Ru).finite_iff_finite_and_finiteIndex.mpr
        ⟨hfin_sub, hfi_sub⟩
      exact (hRv_inf r u).false
    have hcomm_mem : ∀ y ∈ Ru', x * y * x⁻¹ * y⁻¹ ∈ H ⊓ Rv := fun y hy ↦ by
      refine ⟨?_, ?_⟩
      · have hy_norm : y * x⁻¹ * y⁻¹ ∈ H :=
          (Subgroup.mem_normalizer_iff.mp hy.2 x⁻¹).mp (H.inv_mem hxH)
        simpa [mul_assoc] using H.mul_mem hxH hy_norm
      · have hx_Ru : x * y * x⁻¹ ∈ HomogeneousTree.rigidVertexStabilizer ρ (ρ x • u.1) := by
          rw [← HomogeneousTree.rigidVertexStabilizer_conj]
          exact ⟨y, hy.1, rfl⟩
        have hxu_pref : v.1.1 <+: (ρ x u.1).1 := by
          have hfix_v : ρ x v.1 = v.1 := HomogeneousTree.mem_levelStabilizer_iff.mp hxKn v
          have hp := (ρ x).isPrefix_apply (u := v.1) (v := u.1) (u.1.take_prefix n)
          rwa [hfix_v] at hp
        have hxu_le_Rv : HomogeneousTree.rigidVertexStabilizer ρ (ρ x • u.1) ≤ Rv :=
          fun g hg z hz ↦ hg z (fun hp ↦ hz (hxu_pref.trans hp))
        exact Rv.mul_mem (hxu_le_Rv hx_Ru) (Rv.inv_mem (hRu_le_Rv hy.1))
    have hcomm_inj : Function.Injective (fun y : Ru' ↦
        (⟨x * y.1 * x⁻¹ * y.1⁻¹, hcomm_mem y.1 y.2⟩ : ↥(H ⊓ Rv))) := by
      intro y₁ y₂ heq
      have hval : x * y₁.1 * x⁻¹ * y₁.1⁻¹ = x * y₂.1 * x⁻¹ * y₂.1⁻¹ := congrArg Subtype.val heq
      have hconj_eq : x * (y₁.1⁻¹ * y₂.1) * x⁻¹ = y₁.1⁻¹ * y₂.1 := by
        have h1 : x * y₁.1 * x⁻¹ = x * y₂.1 * x⁻¹ * (y₂.1⁻¹ * y₁.1) := by
          calc
            x * y₁.1 * x⁻¹ = (x * y₁.1 * x⁻¹ * y₁.1⁻¹) * y₁.1 := by group
            _ = (x * y₂.1 * x⁻¹ * y₂.1⁻¹) * y₁.1 := by rw [hval]
            _ = x * y₂.1 * x⁻¹ * (y₂.1⁻¹ * y₁.1) := by group
        calc
          x * (y₁.1⁻¹ * y₂.1) * x⁻¹ = (x * y₁.1 * x⁻¹)⁻¹ * (x * y₂.1 * x⁻¹) := by group
          _ = (x * y₂.1 * x⁻¹ * (y₂.1⁻¹ * y₁.1))⁻¹ * (x * y₂.1 * x⁻¹) := by rw [h1]
          _ = y₁.1⁻¹ * y₂.1 := by group
      let d : G := y₁.1⁻¹ * y₂.1
      have hd_Ru : d ∈ Ru := Ru.mul_mem (Ru.inv_mem y₁.2.1) y₂.2.1
      have hd_xRu : d ∈ HomogeneousTree.rigidVertexStabilizer ρ (ρ x • u.1) := by
        change x * d * x⁻¹ = d at hconj_eq
        rw [← hconj_eq, ← HomogeneousTree.rigidVertexStabilizer_conj]
        exact ⟨d, hd_Ru, rfl⟩
      let xu_lv : HomogeneousTree.LevelVertex m r :=
        ⟨ρ x u.1, ((ρ x).length_apply u.1).trans u.2⟩
      have hxu_ne : xu_lv ≠ u := fun h ↦ hu_move (congrArg Subtype.val h)
      have hd_bot : d ∈ HomogeneousTree.rigidVertexStabilizer ρ u.1 ⊓
          HomogeneousTree.rigidVertexStabilizer ρ xu_lv.1 := ⟨hd_Ru, hd_xRu⟩
      rw [HomogeneousTree.rigidVertexStabilizer_inf_eq_bot_of_ne hρ_inj hxu_ne.symm,
        Subgroup.mem_bot] at hd_bot
      exact Subtype.ext (inv_mul_eq_one.mp hd_bot)
    have hHRv_inf : Infinite ↥(H ⊓ Rv) := Infinite.of_injective _ hcomm_inj
    have hmeet_ne : a ⊓ StructureLattice.mk Rv (hRv_vn n v) ≠ ⊥ := fun h0 ↦ by
      rw [← hH_mk, StructureLattice.mk_inf_mk, StructureLattice.mk_eq_bot_iff] at h0
      exact hHRv_inf.false
    have heq_a := (ha_atom.le_iff_eq hmeet_ne).mp inf_le_left
    exact heq_a ▸ inf_le_right
  let n : ℕ := N_H.index
  obtain ⟨v₀, hv₀_le⟩ := hex_level_le n
  have hNH_le_stab : N_H ≤ HomogeneousTree.vertexStabilizer ρ v₀.1 := fun g hg ↦ by
    rw [HomogeneousTree.mem_vertexStabilizer_iff]
    by_contra hgv_ne
    have hlv_ne : ρ g • v₀ ≠ v₀ := fun h ↦ hgv_ne (congrArg Subtype.val h)
    have hgH_eq : MulAut.conj g • H = H := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
    have hga_eq : g • a = a := by
      rw [← hH_mk, StructureLattice.smul_mk]
      exact StructureLattice.mk_eq_mk_iff.mpr (by rw [hgH_eq])
    have hle_gv₀ : a ≤ StructureLattice.mk
        (HomogeneousTree.rigidVertexStabilizer ρ (ρ g • v₀).1) (hRv_vn n (ρ g • v₀)) := by
      have hsmul := (StructureLattice.smul_le_smul_iff g).mpr hv₀_le
      rw [hga_eq, StructureLattice.smul_mk] at hsmul
      refine hsmul.trans_eq (StructureLattice.mk_eq_mk_iff.mpr ?_)
      have hconj := HomogeneousTree.rigidVertexStabilizer_conj ρ g v₀.1
      change (MulAut.conj g • HomogeneousTree.rigidVertexStabilizer ρ v₀.1).Commensurable _
      have heq_map : MulAut.conj g • HomogeneousTree.rigidVertexStabilizer ρ v₀.1 =
          HomogeneousTree.rigidVertexStabilizer ρ (ρ g • v₀).1 := hconj
      rw [heq_map]
    have ha_le_bot : a ≤ ⊥ := (le_inf hv₀_le hle_gv₀).trans_eq <| by
      rw [StructureLattice.mk_inf_mk, StructureLattice.mk_eq_bot_iff,
        HomogeneousTree.rigidVertexStabilizer_inf_eq_bot_of_ne hρ_inj hlv_ne.symm]
      infer_instance
    exact ha_atom.1 (le_bot_iff.mp ha_le_bot)
  let fQ : G ⧸ HomogeneousTree.vertexStabilizer ρ v₀.1 → HomogeneousTree.LevelVertex m n :=
    Quotient.lift (fun g : G ↦ ρ g • v₀) fun g₁ g₂ hrel ↦ HomogeneousTree.LevelVertex.ext <| by
      have hfix : ρ (g₁⁻¹ * g₂) v₀.1 = v₀.1 := QuotientGroup.leftRel_apply.mp hrel
      change ρ g₁ v₀.1 = ρ g₂ v₀.1
      calc
        ρ g₁ v₀.1 = ρ g₁ (ρ (g₁⁻¹ * g₂) v₀.1) := by rw [hfix]
        _ = ρ g₂ v₀.1 := by rw [← HomogeneousTree.Aut.mul_apply, ← map_mul, mul_inv_cancel_left]
  have hfQ_surj : Function.Surjective fQ := fun w ↦
    (htrans.exists_smul_eq v₀ w).elim fun g hg ↦ ⟨QuotientGroup.mk g, hg⟩
  have : Finite (G ⧸ HomogeneousTree.vertexStabilizer ρ v₀.1) :=
    @Subgroup.finite_quotient_of_finiteIndex G _ _ (Subgroup.finiteIndex_of_le hNH_le_stab)
  have hcard_le : Fintype.card (HomogeneousTree.LevelVertex m n) ≤ N_H.index := calc
    Fintype.card (HomogeneousTree.LevelVertex m n)
      = Nat.card (HomogeneousTree.LevelVertex m n) := Nat.card_eq_fintype_card.symm
    _ ≤ Nat.card (G ⧸ HomogeneousTree.vertexStabilizer ρ v₀.1) :=
        Nat.card_le_card_of_surjective fQ hfQ_surj
    _ ≤ N_H.index := Subgroup.index_antitone hNH_le_stab
  exact Nat.not_lt.mpr
    ((HomogeneousTree.two_pow_le_card_levelVertex hm n).trans hcard_le)
    Nat.lt_two_pow_self

/-- **Mutual exclusivity (Branch 1 vs Branch 3)**: no group containing a finite-index subgroup
isomorphic to a finite direct power `Fin k → L` (`1 ≤ k`) of an infinite simple group `L` is a
branch group. -/
theorem not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup
    {G : Type u} [Group G]
    (hS : ∃ (k : ℕ) (N : Subgroup G) (L : Type u),
      1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
        ∃ (_ : Group L), IsSimpleGroup L ∧ Infinite L ∧ Nonempty (N ≃* (Fin k → L))) :
    ¬ IsBranchGroup G := by
  rintro hB
  obtain ⟨k, N, L, hk, _, _, instL, hSimple, hInf, ⟨e⟩⟩ := hS
  exact @not_residuallyFinite_of_normal_finiteIndex_pi_isSimpleGroup G _ k N L hk
    instL hSimple hInf e hB.residuallyFinite

/-- **Mutual exclusivity (Branch 1 vs Branch 2)**: no group containing a finite-index subgroup
isomorphic to a finite direct power `Fin k → L` (`1 ≤ k`) of a hereditarily just infinite group `L`
is a branch group. -/
theorem not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite
    {G : Type u} [Group G]
    (hHJI : ∃ (k : ℕ) (N : Subgroup G) (L : Type u),
      1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
        ∃ (_ : Group L), IsHereditarilyJustInfinite L ∧ Nonempty (N ≃* (Fin k → L))) :
    ¬ IsBranchGroup G := by
  rintro hB
  obtain ⟨k, N, L, hk, _, hN_fi, instL, hL_hji, ⟨e⟩⟩ := hHJI
  let _ : Group L := instL
  have hL_inf : Infinite L := hL_hji.infinite
  let i₀ : Fin k := ⟨0, by omega⟩
  let ι₀ : L →* (Fin k → L) :=
    { toFun := fun x j ↦ if j = i₀ then x else 1
      map_one' := by ext j; simp
      map_mul' := fun x y ↦ by ext j; by_cases h : j = i₀ <;> simp [h] }
  have hι₀_inj : Function.Injective ι₀ := fun x y hxy ↦ by simpa [ι₀] using congrFun hxy i₀
  let L_N : Subgroup N := (ι₀.range).comap e.toMonoidHom
  have hLN_norm : L_N.Normal := by
    have hrange_eq : ι₀.range =
        ⨅ (j : Fin k) (_ : j ≠ i₀), (Pi.evalMonoidHom (fun _ : Fin k ↦ L) j).ker := by
      ext f
      simp only [MonoidHom.mem_range, Subgroup.mem_iInf, MonoidHom.mem_ker, Pi.evalMonoidHom_apply]
      refine ⟨?_, fun hf ↦ ⟨f i₀, funext fun j ↦ ?_⟩⟩
      · rintro ⟨x, rfl⟩ j hj; simp [ι₀, hj]
      · by_cases hj : j = i₀
        · subst hj; simp [ι₀]
        · simp [ι₀, hj, hf j hj]
    have : ι₀.range.Normal := by
      rw [hrange_eq]
      exact Subgroup.normal_iInf_normal fun j ↦
        Subgroup.normal_iInf_normal fun _ ↦ MonoidHom.normal_ker _
    exact Subgroup.Normal.comap inferInstance e.toMonoidHom
  let L_G : Subgroup G := L_N.map N.subtype
  have hN_le_norm : N ≤ Subgroup.normalizer (L_G : Set G) := fun n hn ↦ by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hsub : ∀ u : N, L_G.map (MulAut.conj u.1).toMonoidHom ≤ L_G := fun u ↦ by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨u * x * u⁻¹, hLN_norm.conj_mem x hx u, by simp [MulAut.conj_apply, mul_assoc]⟩
    exact le_antisymm (hsub ⟨n, hn⟩) fun x hx ↦
      ⟨n⁻¹ * x * n, hsub ⟨n, hn⟩⁻¹ ⟨x, hx, by simp⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
  have hLG_vn : IsVirtualNormal G L_G := @Subgroup.finiteIndex_of_le G _ N _ hN_fi hN_le_norm
  let fLG : L →* G := N.subtype.comp (e.symm.toMonoidHom.comp ι₀)
  have hfLG_inj : Function.Injective fLG :=
    N.subtype_injective.comp (e.symm.injective.comp hι₀_inj)
  have hfLG_range : fLG.range = L_G := by
    ext g
    simp only [fLG, L_G, L_N, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.mem_map,
      Subgroup.mem_comap, Subgroup.coe_subtype]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm (ι₀ x), ⟨x, by simp⟩, rfl⟩
    · rintro ⟨n, ⟨x, hxn⟩, rfl⟩
      have heq_n : e.symm (ι₀ x) = n := e.symm_apply_eq.mpr hxn
      exact ⟨x, congrArg Subtype.val heq_n⟩
  let eL_LG : L ≃* L_G :=
    (MonoidHom.ofInjective hfLG_inj).trans (_root_.MulEquiv.subgroupCongr hfLG_range)
  have hLG_hji : IsHereditarilyJustInfinite L_G := hL_hji.of_mulEquiv eL_LG
  have ha_atom : IsAtom (StructureLattice.mk L_G hLG_vn) := by
    refine isAtom_iff_le_of_ge.mpr ⟨fun h0 ↦ ?_, fun b hb_ne hb_le ↦ ?_⟩
    · have : Finite L_G := StructureLattice.mk_eq_bot_iff.mp h0
      have : Finite L := Finite.of_equiv _ eL_LG.symm.toEquiv
      exact hL_inf.false
    · obtain ⟨K, hK_vn, rfl⟩ := StructureLattice.exists_rep b
      let K₀ : Subgroup L_G := K.subgroupOf L_G
      have hK₀_inf : Infinite K₀ := not_finite_iff_infinite.mp fun hfin ↦ hb_ne <| by
        have hfin_inf : Finite ↥(K ⊓ L_G) := Finite.of_injective
          (fun z : ↥(K ⊓ L_G) ↦ (⟨⟨z.1, z.2.2⟩, z.2.1⟩ : K₀))
          fun z₁ z₂ hz ↦ Subtype.ext (congrArg (fun w : K₀ ↦ w.1.1) hz)
        have hbot : StructureLattice.mk K hK_vn ⊓ StructureLattice.mk L_G hLG_vn = ⊥ := by
          rw [StructureLattice.mk_inf_mk, StructureLattice.mk_eq_bot_iff]; exact hfin_inf
        rwa [inf_eq_left.mpr hb_le] at hbot
      let N_K : Subgroup G := Subgroup.normalizer (K : Set G)
      have : N_K.FiniteIndex := hK_vn
      let U : Subgroup L_G := N_K.subgroupOf L_G
      have hU_fi : U.FiniteIndex := inferInstance
      have hU_ji : IsJustInfinite U := hLG_hji.isJustInfinite_of_finiteIndex U hU_fi
      let K_U : Subgroup U := K₀.subgroupOf U
      have hKU_norm : K_U.Normal := ⟨fun x hx u ↦ by
        change (u.1.1 * x.1.1 * u.1.1⁻¹) ∈ K
        exact (Subgroup.mem_normalizer_iff.mp u.2 x.1.1).mp hx⟩
      have hKU_ne : K_U ≠ ⊥ := fun h0 ↦ by
        have hrel_UK : U.IsFiniteRelIndex K₀ := Subgroup.isFiniteRelIndex_of_finiteIndex
        have hUK_fi : (U.subgroupOf K₀).FiniteIndex := hrel_UK.to_finiteIndex_subgroupOf
        have hUK_bot : U.subgroupOf K₀ = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
          have hmem : (⟨x.1, hx⟩ : U) ∈ K_U := x.2
          rw [h0, Subgroup.mem_bot] at hmem
          exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (fun w : U ↦ w.1) hmem))
        rw [hUK_bot] at hUK_fi
        have : Finite K₀ := Subgroup.finiteIndex_bot_iff.mp hUK_fi
        exact hK₀_inf.false
      have hKU_fi : K_U.FiniteIndex :=
        IsJustInfinite.finiteIndex_of_normal_of_ne_bot (hG := hU_ji) hKU_norm hKU_ne
      have hK₀_fi : K₀.FiniteIndex := by
        have hmap_fi : (K_U.map U.subtype).FiniteIndex := ⟨by
          rw [Subgroup.index_map_subtype]
          exact mul_ne_zero hKU_fi.index_ne_zero hU_fi.index_ne_zero⟩
        exact Subgroup.finiteIndex_of_le (H := K_U.map U.subtype)
          (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      rw [StructureLattice.mk_le_mk_iff]
      exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hK₀_fi
  exact hB.not_isAtom_structureLattice _ ha_atom

/-- **Mutual exclusivity (Branch 2 vs Branch 3)**: no group can simultaneously contain a
finite-index subgroup isomorphic to a finite direct power of a hereditarily just infinite group and
a finite-index subgroup isomorphic to a finite direct power (`1 ≤ k₂`) of an infinite simple
group. -/
theorem not_exists_isHereditarilyJustInfinite_and_isSimpleGroup_pi {G : Type u} [Group G]
    (hHJI : ∃ (k₁ : ℕ) (N₁ : Subgroup G) (L₁ : Type u),
      1 ≤ k₁ ∧ N₁.Normal ∧ N₁.FiniteIndex ∧
        ∃ (_ : Group L₁), IsHereditarilyJustInfinite L₁ ∧ Nonempty (N₁ ≃* (Fin k₁ → L₁)))
    (hS : ∃ (k₂ : ℕ) (N₂ : Subgroup G) (L₂ : Type u),
      1 ≤ k₂ ∧ N₂.Normal ∧ N₂.FiniteIndex ∧
        ∃ (_ : Group L₂), IsSimpleGroup L₂ ∧ Infinite L₂ ∧ Nonempty (N₂ ≃* (Fin k₂ → L₂))) :
    False := by
  obtain ⟨k₁, N₁, L₁, _, _, hN₁_fi, instL₁, hL₁_hji, ⟨e₁⟩⟩ := hHJI
  obtain ⟨k₂, N₂, L₂, hk₂, _, _, instL₂, hSimple₂, hInf₂, ⟨e₂⟩⟩ := hS
  let _ : Group L₁ := instL₁
  have _ : ResiduallyFinite L₁ := hL₁_hji.residuallyFinite
  have hRF_pi : ResiduallyFinite (Fin k₁ → L₁) := residuallyFinite_pi
  have hRF_N₁ : ResiduallyFinite N₁ :=
    residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun x hx ↦
      e₁.injective <| by
        rw [map_one]
        exact eq_one_of_forall_finiteIndexNormalSubgroup (e₁ x) fun K ↦ hx (K.comap e₁.toMonoidHom)
  have hRF_G : ResiduallyFinite G := @residuallyFinite_of_subgroup_finiteIndex G _ N₁ hN₁_fi hRF_N₁
  exact @not_residuallyFinite_of_normal_finiteIndex_pi_isSimpleGroup G _ k₂ N₂ L₂ hk₂
    instL₂ hSimple₂ hInf₂ e₂ hRF_G

end MutualExclusivity

/-! ### 4. The Wilson--Grigorchuk Trichotomy Theorem -/

section TrichotomyTheorem

open PaperLib.Group.IsJustInfinite

/-- **Wilson--Grigorchuk Trichotomy Theorem**: every just infinite group `G` is either:
1. a branch group (`PaperLib.Group.IsBranchGroup G`);
2. virtually a finite direct power `Fin k → L` (`1 ≤ k`) of a hereditarily just infinite group
   `L`; or
3. virtually a finite direct power `Fin k → L` (`1 ≤ k`) of an infinite simple group `L` (when `G`
   is not residually finite). -/
theorem IsJustInfinite.trichotomy {G : Type u} [Group G] (hG : IsJustInfinite G) :
    IsBranchGroup G ∨
      (∃ (k : ℕ) (N : Subgroup G) (L : Type u),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L), IsHereditarilyJustInfinite L ∧ Nonempty (N ≃* (Fin k → L))) ∨
      (∃ (k : ℕ) (N : Subgroup G) (L : Type u),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L), IsSimpleGroup L ∧ Infinite L ∧ Nonempty (N ≃* (Fin k → L))) := by
  classical
  have : IsJustInfinite G := hG
  by_cases hRF : ResiduallyFinite G
  · by_cases hva : IsVirtuallyAbelian G
    · refine Or.inr (Or.inl ?_)
      obtain ⟨k, N, hk, hN_norm, hN_fi, ⟨e⟩⟩ :=
        exists_normal_finiteIndex_mulEquiv_pi_ulift_int_of_isVirtuallyAbelian hva
      have hULift_hji : IsHereditarilyJustInfinite (ULift.{u} (Multiplicative ℤ)) :=
        isHereditarilyJustInfinite_multiplicative_int.of_mulEquiv _root_.MulEquiv.ulift.symm
      exact ⟨k, N, ULift.{u} (Multiplicative ℤ), hk, hN_norm, hN_fi, inferInstance,
        hULift_hji, ⟨e⟩⟩
    · by_cases hatom : ∃ a : StructureLattice G,
          @IsAtom _ (StructureLattice.booleanAlgebra hG hva).toPreorder _ a
      · exact Or.inr (Or.inl
          (exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite_of_exists_isAtom
            hG hRF hva hatom))
      · push Not at hatom
        exact Or.inl (isBranchGroup_of_isAtomless hG hva hatom)
  · exact Or.inr (Or.inr
      (exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup_of_not_residuallyFinite hRF))

/-- Universe-`0` specialization of the **Wilson--Grigorchuk Trichotomy Theorem**, in which the
virtually abelian case yields the literal infinite cyclic group `L = Multiplicative ℤ`. -/
theorem IsJustInfinite.trichotomy_type {G : Type} [Group G] (hG : IsJustInfinite G) :
    IsBranchGroup G ∨
      (∃ (k : ℕ) (N : Subgroup G) (L : Type),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L), IsHereditarilyJustInfinite L ∧ Nonempty (N ≃* (Fin k → L))) ∨
      (∃ (k : ℕ) (N : Subgroup G) (L : Type),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L), IsSimpleGroup L ∧ Infinite L ∧ Nonempty (N ≃* (Fin k → L))) := by
  classical
  have : IsJustInfinite G := hG
  by_cases hRF : ResiduallyFinite G
  · by_cases hva : IsVirtuallyAbelian G
    · refine Or.inr (Or.inl ?_)
      obtain ⟨k, N, hk, hN_norm, hN_fi, ⟨e⟩⟩ :=
        exists_normal_finiteIndex_mulEquiv_pi_multiplicative_int_of_isVirtuallyAbelian hva
      exact ⟨k, N, Multiplicative ℤ, hk, hN_norm, hN_fi, inferInstance,
        isHereditarilyJustInfinite_multiplicative_int, ⟨e⟩⟩
    · by_cases hatom : ∃ a : StructureLattice G,
          @IsAtom _ (StructureLattice.booleanAlgebra hG hva).toPreorder _ a
      · exact Or.inr (Or.inl
          (exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite_of_exists_isAtom
            hG hRF hva hatom))
      · push Not at hatom
        exact Or.inl (isBranchGroup_of_isAtomless hG hva hatom)
  · exact Or.inr (Or.inr
      (exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup_of_not_residuallyFinite hRF))

/-- Two-way condensed formulation of the **Wilson--Grigorchuk Trichotomy Theorem**: every just
infinite group `G` is either a branch group or contains a normal finite-index subgroup isomorphic to
`Fin k → L` (`1 ≤ k`) where `L` is either simple or hereditarily just infinite. -/
theorem IsJustInfinite.trichotomy_twoWay {G : Type u} [Group G] (hG : IsJustInfinite G) :
    IsBranchGroup G ∨
      ∃ (k : ℕ) (N : Subgroup G) (L : Type u),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L),
            (IsSimpleGroup L ∨ IsHereditarilyJustInfinite L) ∧ Nonempty (N ≃* (Fin k → L)) := by
  rcases IsJustInfinite.trichotomy hG with hB | ⟨k, N, L, hk, hNn, hNfi, instL, hHJI, hEq⟩ |
      ⟨k, N, L, hk, hNn, hNfi, instL, hS, _, hEq⟩
  · exact Or.inl hB
  · exact Or.inr ⟨k, N, L, hk, hNn, hNfi, instL, Or.inr hHJI, hEq⟩
  · exact Or.inr ⟨k, N, L, hk, hNn, hNfi, instL, Or.inl hS, hEq⟩

/-- Exclusive equivalence between the non-branch alternative in `IsJustInfinite.trichotomy_twoWay`
and `¬ IsBranchGroup G` for just infinite groups. -/
theorem IsJustInfinite.trichotomy_iff_exists_or {G : Type u} [Group G] (hG : IsJustInfinite G) :
    ¬ IsBranchGroup G ↔
      ∃ (k : ℕ) (N : Subgroup G) (L : Type u),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L),
            (IsSimpleGroup L ∧ Infinite L ∨ IsHereditarilyJustInfinite L) ∧
              Nonempty (N ≃* (Fin k → L)) := by
  refine ⟨fun hnB ↦ ?_, ?_⟩
  · rcases IsJustInfinite.trichotomy hG with hB | ⟨k, N, L, hk, hNn, hNfi, instL, hHJI, hEq⟩ |
        ⟨k, N, L, hk, hNn, hNfi, instL, hS, hInf, hEq⟩
    · exact (hnB hB).elim
    · exact ⟨k, N, L, hk, hNn, hNfi, instL, Or.inr hHJI, hEq⟩
    · exact ⟨k, N, L, hk, hNn, hNfi, instL, Or.inl ⟨hS, hInf⟩, hEq⟩
  · rintro ⟨k, N, L, hk, hNn, hNfi, instL, ⟨hS, hInf⟩ | hHJI, hEq⟩
    · exact not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isSimpleGroup
        ⟨k, N, L, hk, hNn, hNfi, instL, hS, hInf, hEq⟩
    · exact not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite
        ⟨k, N, L, hk, hNn, hNfi, instL, hHJI, hEq⟩

end TrichotomyTheorem

/-! ### 5. Concrete Trichotomy Classification Witnesses -/

section ConcreteWitnesses

private theorem trichotomy_multiplicative_int_witness :
    IsJustInfinite (Multiplicative ℤ) ∧
    ¬ IsBranchGroup (Multiplicative ℤ) ∧
    (∃ N : Subgroup (Multiplicative ℤ),
      N.Normal ∧ N.FiniteIndex ∧ IsHereditarilyJustInfinite (Multiplicative ℤ) ∧
        Nonempty (N ≃* (Fin 1 → Multiplicative ℤ))) := by
  refine ⟨isJustInfinite_multiplicative_int, not_isBranchGroup_multiplicative_int, ⊤,
    inferInstance, inferInstance, isHereditarilyJustInfinite_multiplicative_int, ?_⟩
  exact ⟨Subgroup.topEquiv.trans (_root_.MulEquiv.funUnique (Fin 1) (Multiplicative ℤ)).symm⟩

private theorem trichotomy_dihedralGroup_zero_witness :
    IsJustInfinite (DihedralGroup 0) ∧
    ¬ IsBranchGroup (DihedralGroup 0) ∧
    (∃ N : Subgroup (DihedralGroup 0),
      N.Normal ∧ N.FiniteIndex ∧ IsHereditarilyJustInfinite (Multiplicative ℤ) ∧
        Nonempty (N ≃* (Fin 1 → Multiplicative ℤ))) := by
  let rot : Subgroup (DihedralGroup 0) :=
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 0)))
  have hrot_norm : rot.Normal := ⟨fun x hx g ↦ by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    rcases g with i | i
    · refine Subgroup.mem_zpowers_iff.mpr ⟨z, ?_⟩
      rw [DihedralGroup.r_zpow, DihedralGroup.inv_r, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
      exact congrArg DihedralGroup.r (by ring)
    · refine Subgroup.mem_zpowers_iff.mpr ⟨-z, ?_⟩
      rw [DihedralGroup.r_zpow, DihedralGroup.r_zpow, DihedralGroup.inv_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      exact congrArg DihedralGroup.r (by simp)⟩
  have hrot_ne : rot ≠ ⊥ := fun h0 ↦ by
    have hmem : DihedralGroup.r (1 : ZMod 0) ∈ (⊥ : Subgroup (DihedralGroup 0)) :=
      h0 ▸ Subgroup.mem_zpowers _
    rw [Subgroup.mem_bot, DihedralGroup.one_def] at hmem
    exact (by decide : (1 : ZMod 0) ≠ 0) (DihedralGroup.r.inj hmem)
  have hrot_fi : rot.FiniteIndex :=
    IsJustInfinite.finiteIndex_of_normal_of_ne_bot
      (hG := DihedralGroup.instIsJustInfiniteZero) hrot_norm hrot_ne
  let f : Multiplicative ℤ →* rot :=
    { toFun := fun z ↦ ⟨(DihedralGroup.r (1 : ZMod 0)) ^ Multiplicative.toAdd z,
        Subgroup.zpow_mem_zpowers _ _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [zpow_add]) }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hval : (DihedralGroup.r (1 : ZMod 0)) ^ Multiplicative.toAdd a =
          (DihedralGroup.r (1 : ZMod 0)) ^ Multiplicative.toAdd b := congrArg Subtype.val hab
      rw [DihedralGroup.r_zpow, DihedralGroup.r_zpow, DihedralGroup.r.injEq] at hval
      exact Multiplicative.toAdd.injective
        (Int.cast_injective (α := ZMod 0) (by simpa [zsmul_eq_mul] using hval))
    · obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨Multiplicative.ofAdd z, Subtype.ext (by simp [f])⟩
  let e : rot ≃* (Fin 1 → Multiplicative ℤ) :=
    (_root_.MulEquiv.ofBijective f hf_bij).symm.trans
      (_root_.MulEquiv.funUnique (Fin 1) (Multiplicative ℤ)).symm
  exact ⟨DihedralGroup.instIsJustInfiniteZero, not_isBranchGroup_dihedralGroup_zero,
    rot, hrot_norm, hrot_fi, isHereditarilyJustInfinite_multiplicative_int, ⟨e⟩⟩

private theorem trichotomy_z2Rot4Group_witness :
    IsJustInfinite z2Rot4Group ∧
    ¬ IsHereditarilyJustInfinite z2Rot4Group ∧
    ¬ IsBranchGroup z2Rot4Group ∧
    (∃ N : Subgroup z2Rot4Group,
      N.Normal ∧ N.FiniteIndex ∧ IsHereditarilyJustInfinite (Multiplicative ℤ) ∧
        Nonempty (N ≃* (Fin 2 → Multiplicative ℤ))) := by
  let N : Subgroup z2Rot4Group := (SemidirectProduct.inl (φ := z2Rot4Aut)).range
  have hN_norm : N.Normal := by
    dsimp only [N]; rw [SemidirectProduct.range_inl_eq_ker_rightHom]; exact MonoidHom.normal_ker _
  have hN_fi : N.FiniteIndex := by
    dsimp only [N]; rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Subgroup.finiteIndex_ker _
  let e₁ : Multiplicative (Fin 2 → ℤ) ≃* N :=
    MonoidHom.ofInjective (f := SemidirectProduct.inl (φ := z2Rot4Aut))
      SemidirectProduct.inl_injective
  let e₂ : Multiplicative (Fin 2 → ℤ) ≃* (Fin 2 → Multiplicative ℤ) :=
    { toFun := fun v i ↦ Multiplicative.ofAdd (Multiplicative.toAdd v i)
      invFun := fun f ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hex : ∃ (k : ℕ) (M : Subgroup z2Rot4Group) (L : Type),
      1 ≤ k ∧ M.Normal ∧ M.FiniteIndex ∧
        ∃ (_ : Group L), IsHereditarilyJustInfinite L ∧ Nonempty (M ≃* (Fin k → L)) :=
    ⟨2, N, Multiplicative ℤ, by decide, hN_norm, hN_fi, inferInstance,
      isHereditarilyJustInfinite_multiplicative_int, ⟨e₁.symm.trans e₂⟩⟩
  exact ⟨isJustInfinite_z2Rot4Group, not_isHereditarilyJustInfinite_z2Rot4Group,
    not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite hex,
    N, hN_norm, hN_fi, isHereditarilyJustInfinite_multiplicative_int, ⟨e₁.symm.trans e₂⟩⟩

/-- `TreeAut (Fin 2)` is a branch group whose structure lattice
`PaperLib.Group.StructureLattice (TreeAut (Fin 2))` is atomless and which contains no normal
finite-index subgroup isomorphic to a finite direct power of a hereditarily just infinite group.
-/
theorem not_isAtom_structureLattice_treeAut :
    IsBranchGroup (TreeAut (Fin 2)) ∧
    (∀ a : StructureLattice (TreeAut (Fin 2)), ¬ IsAtom a) ∧
    ¬ (∃ (k : ℕ) (N : Subgroup (TreeAut (Fin 2))) (L : Type),
        1 ≤ k ∧ N.Normal ∧ N.FiniteIndex ∧
          ∃ (_ : Group L), IsHereditarilyJustInfinite L ∧ Nonempty (N ≃* (Fin k → L))) :=
  ⟨isBranchGroup_treeAut, isBranchGroup_treeAut.not_isAtom_structureLattice,
    fun h ↦ not_isBranchGroup_of_exists_normal_finiteIndex_mulEquiv_pi_isHereditarilyJustInfinite
      h isBranchGroup_treeAut⟩

end ConcreteWitnesses

end PaperLib.Group
