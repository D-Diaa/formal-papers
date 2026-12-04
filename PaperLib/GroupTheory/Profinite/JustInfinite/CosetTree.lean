module

public import PaperLib.GroupTheory.Profinite.JustInfinite.StructureLattice

/-!
# Equivariant Boolean Partitions, Coset Trees, and Atomless Just Infinite Groups

This module constructs equivariant towers of finite Boolean partitions of Wilson's structure lattice
`PaperLib.Group.StructureLattice G` and proves Grigorchuk's geometric reformulation of the
non-atomic half of Wilson's dichotomy: every non-virtually-abelian just infinite group whose
structure lattice has no atoms is a branch group
(`PaperLib.Group.IsJustInfinite.isBranchGroup_of_isAtomless`).

## Main definitions

All auxiliary partition-refinement and coset-tree constructions are kept private to this module;
it operates directly on `PaperLib.Group.StructureLattice`, `PaperLib.HomogeneousTree.Aut`, and
`PaperLib.Group.IsBranchGroup`.

## Main results

- `PaperLib.Group.StructureLattice.finiteIndex_stabilizer`: every element of
  `PaperLib.Group.StructureLattice G` has a finite-index conjugation stabilizer in `G`.
- `PaperLib.Group.IsJustInfinite.isBranchGroup_of_isAtomless`: every non-virtually-abelian just
  infinite group whose structure lattice has no atoms is a branch group
  (`PaperLib.Group.IsBranchGroup G`).

## References

- J. S. Wilson, *Groups with every proper quotient finite*, Math. Proc. Cambridge Philos. Soc.
  **69** (1971), 373–391. DOI: 10.1017/S0305004100046818.
- R. I. Grigorchuk, *Just Infinite Branch Groups*, in *New Horizons in pro-p Groups*, Progr.
  Math. **184**, Birkhäuser Boston, 2000, pp. 121–179. DOI: 10.1007/978-1-4612-1380-2_4.
- J. S. Wilson, *On Just Infinite Abstract and Profinite Groups*, in *New Horizons in pro-p
  Groups*, Progr. Math. **184**, Birkhäuser Boston, 2000, pp. 181–203.
  DOI: 10.1007/978-1-4612-1380-2_5.
-/

public section

open scoped Pointwise commutatorElement

namespace PaperLib.Group

open PaperLib _root_.Group

/-! ### 1. Boolean Algebra and Subgroup Helpers on `StructureLattice G` -/

section LatticeHelpers

/-- For every `x : PaperLib.Group.StructureLattice G`, its conjugation stabilizer in `G` has finite
index. -/
theorem StructureLattice.finiteIndex_stabilizer {G : Type*} [Group G]
    (x : StructureLattice G) : (MulAction.stabilizer G x).FiniteIndex := by
  obtain ⟨B, hB, rfl⟩ := StructureLattice.exists_rep x
  have : (Subgroup.normalizer (B : Set G)).FiniteIndex := hB
  refine Subgroup.finiteIndex_of_le (H := Subgroup.normalizer (B : Set G)) fun g hg ↦ ?_
  have heq : MulAut.conj g • B = B := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  rw [MulAction.mem_stabilizer_iff, StructureLattice.smul_mk]
  exact StructureLattice.mk_eq_mk_iff.mpr (by rw [heq])

private lemma smul_finset_sup {G : Type*} [Group G] {ι : Type*} (g : G) (s : Finset ι)
    (f : ι → StructureLattice G) : g • s.sup f = s.sup (fun i ↦ g • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp [Finset.sup_insert, StructureLattice.smul_sup, ih]

private lemma smul_finset_inf {G : Type*} [Group G] {ι : Type*} (g : G) (s : Finset ι)
    (f : ι → StructureLattice G) : g • s.inf f = s.inf (fun i ↦ g • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simp [Finset.inf_insert, StructureLattice.smul_inf, ih]

private lemma top_ne_bot_structureLattice {G : Type*} [Group G] [Infinite G] :
    (⊤ : StructureLattice G) ≠ ⊥ := fun h0 ↦ by
  have : Finite (⊤ : Subgroup G) := StructureLattice.mk_eq_bot_iff.mp h0
  have : Finite G := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  exact not_finite G

private lemma inf_finset_sup_distrib {G : Type*} [Group G] (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) {ι : Type*} (x : StructureLattice G) (s : Finset ι)
    (f : ι → StructureLattice G) : x ⊓ s.sup f = s.sup (fun i ↦ x ⊓ f i) := by
  classical
  let ba := StructureLattice.booleanAlgebra hG hva
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, @inf_sup_left _ ba.toDistribLattice, ih]

private lemma mk_finset_iSup_eq {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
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

private lemma inf_eq_bot_of_mk_inf_eq_bot {G : Type*} [Group G] (hG : IsJustInfinite G)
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

end LatticeHelpers

/-! ### 2. Equivariant Partition Tower and Branch Group Action -/

section AtomlessCase

private structure IsInvariantPartition {G : Type*} [Group G]
    (P : Finset (StructureLattice G)) : Prop where
  nonempty : P.Nonempty
  ne_bot : ∀ a ∈ P, a ≠ ⊥
  disjoint : (↑P : Set (StructureLattice G)).Pairwise fun a b ↦ a ⊓ b = ⊥
  sup_eq_top : P.sup id = ⊤
  smul_mem : ∀ (g : G) {a : StructureLattice G}, a ∈ P → g • a ∈ P

private lemma isInvariantPartition_singleton_top {G : Type*} [Group G] [Infinite G] :
    IsInvariantPartition ({⊤} : Finset (StructureLattice G)) where
  nonempty := Finset.singleton_nonempty ⊤
  ne_bot _ ha := (Finset.mem_singleton.mp ha) ▸ top_ne_bot_structureLattice
  disjoint _ ha _ hb hab := (hab ((Finset.mem_singleton.mp ha).trans
    (Finset.mem_singleton.mp hb).symm)).elim
  sup_eq_top := by simp
  smul_mem _ _ ha := by rw [Finset.mem_singleton.mp ha, StructureLattice.smul_top]; simp

private lemma isInvariantPartition_trans {G : Type*} [Group G] (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) {P : Finset (StructureLattice G)}
    (hP : IsInvariantPartition P) {a b : StructureLattice G} (ha : a ∈ P) (hb : b ∈ P) :
    ∃ g : G, g • a = b := by
  classical
  let S_a : Subgroup G := MulAction.stabilizer G a
  have : S_a.FiniteIndex := StructureLattice.finiteIndex_stabilizer a
  let T := G ⧸ S_a
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  have hout : ∀ g : G, g • a = Quotient.out (QuotientGroup.mk g : T) • a := fun g ↦ by
    let q : T := QuotientGroup.mk g
    have hrel : (Quotient.out q)⁻¹ * g ∈ S_a := QuotientGroup.eq.mp (Quotient.out_eq' q)
    calc
      g • a = (Quotient.out q * ((Quotient.out q)⁻¹ * g)) • a := by group
      _ = Quotient.out q • (((Quotient.out q)⁻¹ * g) • a) := mul_smul _ _ _
      _ = Quotient.out q • a := by rw [MulAction.mem_stabilizer_iff.mp hrel]
  let orb : Finset (StructureLattice G) := Finset.univ.image (fun q : T ↦ Quotient.out q • a)
  have horb_sub : orb ⊆ P := fun _ hx ↦ by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx; exact hP.smul_mem _ ha
  have ha_orb : a ∈ orb := Finset.mem_image.mpr
    ⟨QuotientGroup.mk (1 : G), Finset.mem_univ _, by rw [← hout 1, one_smul]⟩
  have horb_inv : ∀ g : G, g • orb.sup id = orb.sup id := fun g ↦ by
    rw [smul_finset_sup]
    refine le_antisymm (Finset.sup_le fun _ hx ↦ ?_) (Finset.sup_le fun _ hx ↦ ?_)
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      change g • (Quotient.out q • a) ≤ orb.sup id
      rw [← mul_smul, hout (g * Quotient.out q)]
      exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      have hq : id (Quotient.out q • a) =
          g • id (Quotient.out (QuotientGroup.mk (g⁻¹ * Quotient.out q) : T) • a) := by
        dsimp only [id]; rw [← hout (g⁻¹ * Quotient.out q), ← mul_smul, mul_inv_cancel_left]
      rw [hq]
      exact Finset.le_sup (f := fun z ↦ g • id z) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have horb_ne_bot : orb.sup id ≠ ⊥ := fun h0 ↦
    hP.ne_bot a ha (le_bot_iff.mp (h0 ▸ Finset.le_sup (f := id) ha_orb))
  have horb_top : orb.sup id = ⊤ :=
    (StructureLattice.eq_bot_or_eq_top_of_forall_smul_eq hG horb_inv).resolve_left horb_ne_bot
  by_contra hno; push Not at hno
  have hb_not_orb : b ∉ orb := fun hmem ↦ by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem; exact hno (Quotient.out q) hq
  have hbot_b : b ⊓ orb.sup id = ⊥ := by
    rw [inf_finset_sup_distrib hG hva]
    refine le_bot_iff.mp (Finset.sup_le fun x hx ↦ ?_)
    exact (hP.disjoint hb (horb_sub hx) fun h ↦ hb_not_orb (h ▸ hx)).le
  rw [horb_top, inf_top_eq] at hbot_b
  exact hP.ne_bot b hb hbot_b

private noncomputable def refineByFinset {G : Type*} [Group G] (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) (P S : Finset (StructureLattice G)) :
    Finset (StructureLattice G) := by
  classical
  let c := StructureLattice.centralizerCompl hG hva
  let choices : Finset (∀ z ∈ S, Bool) := S.pi fun _ ↦ ({true, false} : Finset Bool)
  exact (P.biUnion fun a ↦
    choices.image fun f ↦ a ⊓ S.attach.inf fun z ↦ if f z.1 z.2 then z.1 else c z.1).erase ⊥

private lemma refineByFinset_spec {G : Type*} [Group G] (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) {P S : Finset (StructureLattice G)}
    (hP : IsInvariantPartition P)
    (hS_inv : ∀ (g : G) {z : StructureLattice G}, z ∈ S → g • z ∈ S) :
    IsInvariantPartition (refineByFinset hG hva P S) ∧
    (∀ b ∈ refineByFinset hG hva P S, ∃ a ∈ P, b ≤ a) ∧
    (∀ a ∈ P, a = (by classical exact ((refineByFinset hG hva P S).filter (· ≤ a)).sup id)) ∧
    (∀ z ∈ S, ∀ b ∈ refineByFinset hG hva P S, b ≤ z ∨ b ⊓ z = ⊥) := by
  classical
  let c := StructureLattice.centralizerCompl hG hva
  let choices : Finset (∀ z ∈ S, Bool) := S.pi fun _ ↦ ({true, false} : Finset Bool)
  let term : (∀ z ∈ S, Bool) → StructureLattice G :=
    fun f ↦ S.attach.inf fun z ↦ if f z.1 z.2 then z.1 else c z.1
  let Q := refineByFinset hG hva P S
  have hQ_mem : ∀ {b : StructureLattice G}, b ∈ Q ↔
      b ≠ ⊥ ∧ ∃ a ∈ P, ∃ f ∈ choices, b = a ⊓ term f := by
    intro b
    simp only [Q, refineByFinset, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_image]
    exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  have hchoices_mem : ∀ f : ∀ z ∈ S, Bool, f ∈ choices := fun f ↦
    Finset.mem_pi.mpr fun z hz ↦ by cases f z hz <;> simp
  have hzc_disj : ∀ z : StructureLattice G, z ⊓ c z = ⊥ := fun z ↦ by
    rw [inf_comm, StructureLattice.inf_eq_bot_iff_le_centralizerCompl hG hva]
  have hzc_top : ∀ z : StructureLattice G, z ⊔ c z = ⊤ :=
    StructureLattice.sup_centralizerCompl_eq_top hG hva
  have hterm_disj : ∀ {f₁ f₂ : ∀ z ∈ S, Bool}, f₁ ≠ f₂ → term f₁ ⊓ term f₂ = ⊥ := by
    intro f₁ f₂ hne
    have hex : ∃ (z : StructureLattice G) (hz : z ∈ S), f₁ z hz ≠ f₂ z hz := by
      by_contra hall; push Not at hall; exact hne (funext fun z ↦ funext fun hz ↦ hall z hz)
    obtain ⟨z, hz, hfz⟩ := hex
    have hle1 : term f₁ ≤ if f₁ z hz then z else c z := Finset.inf_le (Finset.mem_attach S ⟨z, hz⟩)
    have hle2 : term f₂ ≤ if f₂ z hz then z else c z := Finset.inf_le (Finset.mem_attach S ⟨z, hz⟩)
    refine le_bot_iff.mp ((inf_le_inf hle1 hle2).trans_eq ?_)
    cases hb1 : f₁ z hz <;> cases hb2 : f₂ z hz
    · exact (hfz (hb1.trans hb2.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, inf_comm]; exact hzc_disj z
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hzc_disj z
    · exact (hfz (hb1.trans hb2.symm)).elim
  have hchoices_sup : ∀ T_set : Finset (StructureLattice G),
      (T_set.pi fun _ ↦ ({true, false} : Finset Bool)).sup
        (fun f ↦ T_set.attach.inf fun z ↦ if f z.1 z.2 then z.1 else c z.1) = ⊤ := by
    intro T_set
    induction T_set using Finset.induction_on with
    | empty =>
      have hmem0 : (fun z (hz : z ∈ (∅ : Finset (StructureLattice G))) ↦ False.elim
            (Finset.notMem_empty z hz)) ∈
          (∅ : Finset (StructureLattice G)).pi fun _ ↦ ({true, false} : Finset Bool) :=
        Finset.mem_pi.mpr fun z hz ↦ (Finset.notMem_empty z hz).elim
      have hle := Finset.le_sup
        (f := fun f : ∀ z ∈ (∅ : Finset (StructureLattice G)), Bool ↦
          (∅ : Finset (StructureLattice G)).attach.inf fun z ↦ if f z.1 z.2 then z.1 else c z.1)
        hmem0
      exact top_unique ((by simp : (⊤ : StructureLattice G) ≤ _).trans hle)
    | @insert w s hw ih =>
      let cs := s.pi fun _ ↦ ({true, false} : Finset Bool)
      let ts : (∀ z ∈ s, Bool) → StructureLattice G :=
        fun g ↦ s.attach.inf fun z ↦ if g z.1 z.2 then z.1 else c z.1
      let lhs := ((insert w s).pi fun _ ↦ ({true, false} : Finset Bool)).sup
        (fun f ↦ (insert w s).attach.inf fun z ↦ if f z.1 z.2 then z.1 else c z.1)
      have hbranch : ∀ b : Bool, (if b then w else c w) ⊓ cs.sup ts ≤ lhs := fun b ↦ by
        rw [inf_finset_sup_distrib hG hva]
        refine Finset.sup_le fun g _ ↦ ?_
        let f_b : ∀ z ∈ insert w s, Bool := fun z hz ↦
          if hzw : z = w then b else g z (Finset.mem_of_mem_insert_of_ne hz hzw)
        have hf_b : f_b ∈ (insert w s).pi fun _ ↦ ({true, false} : Finset Bool) :=
          Finset.mem_pi.mpr fun z _ ↦ by
            by_cases h : z = w
            · subst h; simp only [f_b, ↓reduceDIte]; cases b <;> simp
            · simp only [f_b, h, ↓reduceDIte]; cases g z _ <;> simp
        refine le_trans (Finset.le_inf fun z _ ↦ ?_)
          (Finset.le_sup (f := fun f ↦ (insert w s).attach.inf fun u ↦
            if f u.1 u.2 then u.1 else c u.1) hf_b)
        rcases Finset.mem_insert.mp z.2 with hzw | hzs
        · have hz_eq : z.1 = w := hzw
          simp only [f_b, hz_eq, ↓reduceDIte]; exact inf_le_left
        · have hne : z.1 ≠ w := fun h ↦ hw (h ▸ hzs)
          simp only [f_b, hne, ↓reduceDIte]
          exact inf_le_right.trans (Finset.inf_le (Finset.mem_attach s ⟨z.1, hzs⟩))
      have h1 := hbranch true; have h2 := hbranch false
      rw [ih, inf_top_eq] at h1 h2
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      exact top_unique (hzc_top w ▸ sup_le h1 h2)
  have ha_decomp : ∀ a ∈ P, a = (Q.filter (· ≤ a)).sup id := fun a ha ↦ by
    refine le_antisymm ?_ (Finset.sup_le fun b hb ↦ (Finset.mem_filter.mp hb).2)
    have ha_eq : a = a ⊓ choices.sup term := by rw [hchoices_sup S, inf_top_eq]
    conv_lhs => rw [ha_eq, inf_finset_sup_distrib hG hva]
    refine Finset.sup_le fun f hf ↦ ?_
    by_cases h0 : a ⊓ term f = ⊥
    · rw [h0]; exact bot_le
    · exact Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨hQ_mem.mpr ⟨h0, a, ha, f, hf, rfl⟩, inf_le_left⟩)
  have hQ_sup_top : Q.sup id = ⊤ := top_unique <| by
    rw [← hP.sup_eq_top]
    exact Finset.sup_le fun a ha ↦ (ha_decomp a ha).le.trans
      (Finset.sup_mono (Finset.filter_subset _ Q))
  have hQ_ne : Q.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact top_ne_bot_structureLattice (by rw [← hQ_sup_top, hemp, Finset.sup_empty])
  have hQ_disj : (↑Q : Set (StructureLattice G)).Pairwise fun u v ↦ u ⊓ v = ⊥ := by
    intro u hu v hv huv
    obtain ⟨_, a₁, ha₁, f₁, _, rfl⟩ := hQ_mem.mp hu
    obtain ⟨_, a₂, ha₂, f₂, _, rfl⟩ := hQ_mem.mp hv
    by_cases ha12 : a₁ = a₂
    · subst ha12
      exact le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans_eq
        (hterm_disj fun hf_eq ↦ huv (by rw [hf_eq])))
    · exact le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq (hP.disjoint ha₁ ha₂ ha12))
  have hQ_smul : ∀ (g : G) {b : StructureLattice G}, b ∈ Q → g • b ∈ Q := by
    intro g b hb
    obtain ⟨hb_ne, a, ha, f, _, rfl⟩ := hQ_mem.mp hb
    let f' : ∀ z ∈ S, Bool := fun z hz ↦ f (g⁻¹ • z) (hS_inv g⁻¹ hz)
    have hsmul_term : g • term f = term f' := by
      dsimp only [term]; rw [smul_finset_inf]
      refine le_antisymm (Finset.le_inf fun z _ ↦ ?_) (Finset.le_inf fun z _ ↦ ?_)
      · let w : { x // x ∈ S } := ⟨g⁻¹ • z.1, hS_inv g⁻¹ z.2⟩
        have hle : S.attach.inf (fun u : { x // x ∈ S } ↦
            g • if f u.1 u.2 then u.1 else c u.1) ≤
            g • if f w.1 w.2 then w.1 else c w.1 :=
          Finset.inf_le (f := fun u : { x // x ∈ S } ↦ g • if f u.1 u.2 then u.1 else c u.1)
            (Finset.mem_attach S w)
        refine hle.trans_eq ?_
        dsimp only [w, f']
        split_ifs <;> simp [c, StructureLattice.smul_centralizerCompl, smul_inv_smul]
      · let w : { x // x ∈ S } := ⟨g • z.1, hS_inv g z.2⟩
        have hle := Finset.inf_le
          (f := fun u : { x // x ∈ S } ↦ if f' u.1 u.2 then u.1 else c u.1)
          (Finset.mem_attach S w)
        refine hle.trans_eq ?_
        have hfw : f' w.1 w.2 = f z.1 z.2 := by
          dsimp only [f', w]; congr 1; exact inv_smul_smul g z.1
        rw [hfw]
        cases f z.1 z.2 <;> simp [w, c, StructureLattice.smul_centralizerCompl]
    refine hQ_mem.mpr ⟨fun h0 ↦ hb_ne (by simpa [← mul_smul] using congrArg (g⁻¹ • ·) h0),
      g • a, hP.smul_mem g ha, f', hchoices_mem f', ?_⟩
    rw [StructureLattice.smul_inf, hsmul_term]
  have href : ∀ b ∈ Q, ∃ a ∈ P, b ≤ a := fun b hb ↦ by
    obtain ⟨_, a, ha, _, _, rfl⟩ := hQ_mem.mp hb; exact ⟨a, ha, inf_le_left⟩
  have hsplit_S : ∀ z ∈ S, ∀ b ∈ Q, b ≤ z ∨ b ⊓ z = ⊥ := fun z hz b hb ↦ by
    obtain ⟨_, a, _, f, _, rfl⟩ := hQ_mem.mp hb
    have hle : term f ≤ if f z hz then z else c z := Finset.inf_le (Finset.mem_attach S ⟨z, hz⟩)
    cases hfz : f z hz
    · refine Or.inr (le_bot_iff.mp ?_)
      have hle_cz : a ⊓ term f ≤ c z := inf_le_right.trans (hle.trans_eq (by simp [hfz]))
      exact (inf_le_inf_right z hle_cz).trans_eq (inf_comm z (c z) ▸ hzc_disj z)
    · exact Or.inl (inf_le_right.trans (hle.trans_eq (by simp [hfz])))
  exact ⟨⟨hQ_ne, fun b hb ↦ (hQ_mem.mp hb).1, hQ_disj, hQ_sup_top, hQ_smul⟩,
    href, ha_decomp, hsplit_S⟩

private lemma exists_strict_refinement_step {G : Type*} [Group G] (hG : IsJustInfinite G)
    (hva : ¬ IsVirtuallyAbelian G) (hatomless : ∀ x : StructureLattice G, ¬ IsAtom x)
    {P : Finset (StructureLattice G)} (hP : IsInvariantPartition P) :
    ∃ Q : Finset (StructureLattice G), IsInvariantPartition Q ∧
      (∀ b ∈ Q, ∃ a ∈ P, b ≤ a) ∧
      (∀ a ∈ P, a = (by classical exact (Q.filter (· ≤ a)).sup id)) ∧
      (∀ a ∈ P, 2 ≤ (by classical exact (Q.filter (· ≤ a)).card)) := by
  classical
  let c := StructureLattice.centralizerCompl hG hva
  obtain ⟨a₀, ha₀⟩ := hP.nonempty
  have hna := hatomless a₀
  rw [IsAtom, not_and, not_forall] at hna
  obtain ⟨y, hy⟩ := hna (hP.ne_bot a₀ ha₀)
  rw [Classical.not_imp] at hy
  obtain ⟨hy_lt, hy_ne⟩ := hy
  have ha₀_cy_ne : a₀ ⊓ c y ≠ ⊥ := fun h0 ↦ hy_lt.ne <| le_antisymm hy_lt.le <| by
    have hle := (StructureLattice.inf_eq_bot_iff_le_centralizerCompl hG hva a₀ (c y)).mp h0
    rwa [StructureLattice.centralizerCompl_centralizerCompl hG hva y] at hle
  let S_y : Subgroup G := MulAction.stabilizer G y
  have : S_y.FiniteIndex := StructureLattice.finiteIndex_stabilizer y
  let T := G ⧸ S_y
  have : Finite T := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype T := Fintype.ofFinite T
  have hout_y : ∀ g : G, g • y = Quotient.out (QuotientGroup.mk g : T) • y := fun g ↦ by
    let q : T := QuotientGroup.mk g
    have hrel : (Quotient.out q)⁻¹ * g ∈ S_y := QuotientGroup.eq.mp (Quotient.out_eq' q)
    calc
      g • y = (Quotient.out q * ((Quotient.out q)⁻¹ * g)) • y := by group
      _ = Quotient.out q • (((Quotient.out q)⁻¹ * g) • y) := mul_smul _ _ _
      _ = Quotient.out q • y := by rw [MulAction.mem_stabilizer_iff.mp hrel]
  let S : Finset (StructureLattice G) := Finset.univ.image (fun q : T ↦ Quotient.out q • y)
  have hy_S : y ∈ S := Finset.mem_image.mpr
    ⟨QuotientGroup.mk (1 : G), Finset.mem_univ _, by rw [← hout_y 1, one_smul]⟩
  have hS_inv : ∀ (g : G) {z : StructureLattice G}, z ∈ S → g • z ∈ S := fun g _ hz ↦ by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
    rw [← mul_smul, hout_y (g * Quotient.out q)]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let Q := refineByFinset hG hva P S
  obtain ⟨hQ_part, hQ_ref, hQ_dec, hQ_split⟩ := refineByFinset_spec hG hva hP hS_inv
  refine ⟨Q, hQ_part, hQ_ref, hQ_dec, fun a ha ↦ ?_⟩
  have hcard_a₀ : 2 ≤ (Q.filter (· ≤ a₀)).card := by
    have hex_le_y : ∃ b₁ ∈ Q.filter (· ≤ a₀), b₁ ≤ y := by
      have hy_eq : y = y ⊓ (Q.filter (· ≤ a₀)).sup id := by
        rw [← hQ_dec a₀ ha₀, inf_eq_left.mpr hy_lt.le]
      rw [inf_finset_sup_distrib hG hva] at hy_eq
      have hne : (Q.filter (· ≤ a₀)).sup (fun b ↦ y ⊓ b) ≠ ⊥ := hy_eq ▸ hy_ne
      obtain ⟨b₁, hb₁, hb₁_ne⟩ : ∃ b₁ ∈ Q.filter (· ≤ a₀), y ⊓ b₁ ≠ ⊥ := by
        by_contra hall; push Not at hall
        exact hne (le_bot_iff.mp (Finset.sup_le fun b hb ↦ (hall b hb).le))
      rcases hQ_split y hy_S b₁ (Finset.mem_filter.mp hb₁).1 with hle | hdisj
      · exact ⟨b₁, hb₁, hle⟩
      · exact (hb₁_ne (inf_comm b₁ y ▸ hdisj)).elim
    have hex_disj_y : ∃ b₂ ∈ Q.filter (· ≤ a₀), b₂ ⊓ y = ⊥ := by
      have hcy_eq : a₀ ⊓ c y = (a₀ ⊓ c y) ⊓ (Q.filter (· ≤ a₀)).sup id := by
        rw [← hQ_dec a₀ ha₀, inf_eq_left.mpr inf_le_left]
      rw [inf_finset_sup_distrib hG hva] at hcy_eq
      have hne : (Q.filter (· ≤ a₀)).sup (fun b ↦ (a₀ ⊓ c y) ⊓ b) ≠ ⊥ := hcy_eq ▸ ha₀_cy_ne
      obtain ⟨b₂, hb₂, hb₂_ne⟩ : ∃ b₂ ∈ Q.filter (· ≤ a₀), (a₀ ⊓ c y) ⊓ b₂ ≠ ⊥ := by
        by_contra hall; push Not at hall
        exact hne (le_bot_iff.mp (Finset.sup_le fun b hb ↦ (hall b hb).le))
      rcases hQ_split y hy_S b₂ (Finset.mem_filter.mp hb₂).1 with hle | hdisj
      · exfalso
        have hbot : (a₀ ⊓ c y) ⊓ b₂ = ⊥ := le_bot_iff.mp <|
          (inf_le_inf inf_le_right hle).trans_eq
            (by rw [StructureLattice.inf_eq_bot_iff_le_centralizerCompl hG hva])
        exact hb₂_ne hbot
      · exact ⟨b₂, hb₂, hdisj⟩
    obtain ⟨b₁, hb₁, hb₁_le⟩ := hex_le_y
    obtain ⟨b₂, hb₂, hb₂_disj⟩ := hex_disj_y
    exact Finset.one_lt_card_iff.mpr ⟨b₁, b₂, hb₁, hb₂, fun heq ↦
      hQ_part.ne_bot b₁ (Finset.mem_filter.mp hb₁).1
        ((inf_eq_left.mpr hb₁_le).symm.trans (heq ▸ hb₂_disj))⟩
  obtain ⟨g, rfl⟩ := isInvariantPartition_trans hG hva hP ha₀ ha
  have himg : (Q.filter (· ≤ a₀)).image (g • ·) = Q.filter (· ≤ g • a₀) := by
    ext x; rw [Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, hb, rfl⟩; rw [Finset.mem_filter] at hb
      exact ⟨hQ_part.smul_mem g hb.1, (StructureLattice.smul_le_smul_iff g).mpr hb.2⟩
    · rintro ⟨hxQ, hx_le⟩
      refine ⟨g⁻¹ • x, Finset.mem_filter.mpr ⟨hQ_part.smul_mem g⁻¹ hxQ, ?_⟩,
        by simp [← mul_smul]⟩
      simpa [inv_smul_smul] using (StructureLattice.smul_le_smul_iff g⁻¹).mpr hx_le
  rw [← himg, Finset.card_image_of_injective _ (MulAction.injective g)]
  exact hcard_a₀

private def treePathElem {G : Type*} [Group G] {m : ℕ → ℕ}
    (t : ∀ n : ℕ, Fin (m n) → G) : ℕ → List ℕ → G
  | _, [] => 1
  | i, a :: l => (if h : a < m i then t i ⟨a, h⟩ else 1) * treePathElem t (i + 1) l

private lemma treePathElem_append {G : Type*} [Group G] {m : ℕ → ℕ}
    (t : ∀ n : ℕ, Fin (m n) → G) (i : ℕ) (l₁ l₂ : List ℕ) :
    treePathElem t i (l₁ ++ l₂) = treePathElem t i l₁ * treePathElem t (i + l₁.length) l₂ := by
  induction l₁ generalizing i with
  | nil => simp [treePathElem]
  | cons a l₁ ih =>
    simp only [List.cons_append, List.length_cons, treePathElem]
    rw [ih (i + 1), mul_assoc, Nat.add_right_comm, Nat.add_assoc]

/-- **Atomless case of the Wilson--Grigorchuk theorem**: if `G` is a non-virtually-abelian just
infinite group whose structure lattice `PaperLib.Group.StructureLattice G` has no atoms, then `G`
is a branch group (`PaperLib.Group.IsBranchGroup G`). -/
theorem IsJustInfinite.isBranchGroup_of_isAtomless {G : Type*} [Group G]
    (hG : IsJustInfinite G) (hva : ¬ IsVirtuallyAbelian G)
    (hatomless : ∀ a : StructureLattice G,
      ¬ @IsAtom _ (StructureLattice.booleanAlgebra hG hva).toPreorder _ a) :
    IsBranchGroup G := by
  classical
  have hatomless' : ∀ a : StructureLattice G, ¬ IsAtom a := hatomless
  let TowerStep (P : { P : Finset (StructureLattice G) // IsInvariantPartition P }) :
      { Q : Finset (StructureLattice G) // IsInvariantPartition Q } :=
    let h := exists_strict_refinement_step hG hva hatomless' P.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let tower : ℕ → { P : Finset (StructureLattice G) // IsInvariantPartition P } :=
    Nat.rec ⟨{⊤}, isInvariantPartition_singleton_top⟩ (fun _ Pn ↦ TowerStep Pn)
  let P : ℕ → Finset (StructureLattice G) := fun n ↦ (tower n).1
  have hP_part : ∀ n, IsInvariantPartition (P n) := fun n ↦ (tower n).2
  have hP_step : ∀ n,
      (∀ b ∈ P (n + 1), ∃ a ∈ P n, b ≤ a) ∧
      (∀ a ∈ P n, a = ((P (n + 1)).filter (· ≤ a)).sup id) ∧
      (∀ a ∈ P n, 2 ≤ ((P (n + 1)).filter (· ≤ a)).card) := fun n ↦
    (Classical.choose_spec (exists_strict_refinement_step hG hva hatomless' (tower n).2)).2
  have hP_le_uniq : ∀ {n : ℕ} {b a₁ a₂ : StructureLattice G},
      b ∈ P (n + 1) → a₁ ∈ P n → a₂ ∈ P n → b ≤ a₁ → b ≤ a₂ → a₁ = a₂ := by
    intro n b a₁ a₂ hb ha₁ ha₂ hle1 hle2
    by_contra hne
    exact (hP_part (n + 1)).ne_bot b hb
      (le_bot_iff.mp ((le_inf hle1 hle2).trans_eq ((hP_part n).disjoint ha₁ ha₂ hne)))
  have hex_child : ∀ (n : ℕ) (a : { x // x ∈ P n }),
      ∃ b : { y // y ∈ P (n + 1) }, b.1 ≤ a.1 := fun n a ↦ by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) ((hP_step n).2.2 a.1 a.2))
    exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2⟩
  let ray : ∀ n : ℕ, { x // x ∈ P n } :=
    Nat.rec ⟨⊤, Finset.mem_singleton_self ⊤⟩ (fun n vn ↦ Classical.choose (hex_child n vn))
  let v : ℕ → StructureLattice G := fun n ↦ (ray n).1
  have hv_mem : ∀ n, v n ∈ P n := fun n ↦ (ray n).2
  have hv_anti : ∀ n, v (n + 1) ≤ v n := fun n ↦ Classical.choose_spec (hex_child n (ray n))
  have hv_zero : v 0 = ⊤ := rfl
  let H : ℕ → Subgroup G := fun n ↦ MulAction.stabilizer G (v n)
  have hH_anti : ∀ n, H (n + 1) ≤ H n := fun n g hg ↦ by
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    exact hP_le_uniq (hv_mem (n + 1)) ((hP_part n).smul_mem g (hv_mem n)) (hv_mem n)
      (hg ▸ (StructureLattice.smul_le_smul_iff g).mpr (hv_anti n)) (hv_anti n)
  have hH_le : ∀ {i j : ℕ}, i ≤ j → H j ≤ H i := fun hij ↦ by
    induction hij with | refl => exact le_rfl | @step k _ ih => exact (hH_anti k).trans ih
  let fiber : ∀ n, Finset (StructureLattice G) := fun n ↦ (P (n + 1)).filter (· ≤ v n)
  let m : ℕ → ℕ := fun n ↦ (fiber n).card
  have hm_ge : ∀ n, 2 ≤ m n := fun n ↦ (hP_step n).2.2 (v n) (hv_mem n)
  have hfiber_bij : ∀ n : ℕ,
      Nonempty ((H n ⧸ (H (n + 1)).subgroupOf (H n)) ≃ { b // b ∈ fiber n }) := fun n ↦ by
    let mapQ : (H n ⧸ (H (n + 1)).subgroupOf (H n)) → { b // b ∈ fiber n } := fun q ↦
      ⟨(Quotient.out q).1 • v (n + 1), Finset.mem_filter.mpr
        ⟨(hP_part (n + 1)).smul_mem (Quotient.out q).1 (hv_mem (n + 1)), by
          have h := (StructureLattice.smul_le_smul_iff (Quotient.out q).1).mpr (hv_anti n)
          rwa [(Quotient.out q).2] at h⟩⟩
    refine ⟨Equiv.ofBijective mapQ ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩⟩
    · have hmem : ((Quotient.out q₁)⁻¹ * Quotient.out q₂).1 ∈ H (n + 1) := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, MulAction.mem_stabilizer_iff, mul_smul,
          inv_smul_eq_iff]
        exact (congrArg Subtype.val hq).symm
      have hq_eq : QuotientGroup.mk (Quotient.out q₁) =
          (QuotientGroup.mk (Quotient.out q₂) : H n ⧸ (H (n + 1)).subgroupOf (H n)) :=
        QuotientGroup.eq.mpr hmem
      exact (Quotient.out_eq' q₁).symm.trans (hq_eq.trans (Quotient.out_eq' q₂))
    · obtain ⟨hb_P, hb_le⟩ := Finset.mem_filter.mp hb
      obtain ⟨g, rfl⟩ := isInvariantPartition_trans hG hva (hP_part (n + 1)) (hv_mem (n + 1)) hb_P
      have hg_Hn : g ∈ H n := hP_le_uniq hb_P ((hP_part n).smul_mem g (hv_mem n)) (hv_mem n)
        ((StructureLattice.smul_le_smul_iff g).mpr (hv_anti n)) hb_le
      let q : H n ⧸ (H (n + 1)).subgroupOf (H n) := QuotientGroup.mk ⟨g, hg_Hn⟩
      have hfix : ((Quotient.out q).1⁻¹ * g) • v (n + 1) = v (n + 1) :=
        QuotientGroup.eq.mp (Quotient.out_eq' q)
      refine ⟨q, Subtype.ext ?_⟩
      dsimp only [mapQ]
      calc
        (Quotient.out q).1 • v (n + 1)
          = (Quotient.out q).1 • (((Quotient.out q).1⁻¹ * g) • v (n + 1)) := by rw [hfix]
        _ = g • v (n + 1) := by rw [← mul_smul, mul_inv_cancel_left]
  let eCoset : ∀ n, Fin (m n) ≃ (H n ⧸ (H (n + 1)).subgroupOf (H n)) := fun n ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe (fiber n))).symm.trans
      (Classical.choice (hfiber_bij n)).symm
  let t : ∀ n : ℕ, Fin (m n) → G := fun n x ↦ (Quotient.out (eCoset n x)).1
  have ht_mem : ∀ (n : ℕ) (x : Fin (m n)), t n x ∈ H n := fun n x ↦ (Quotient.out (eCoset n x)).2
  have ht_coset_inj : ∀ {n : ℕ} {x y : Fin (m n)},
      (t n x)⁻¹ * t n y ∈ H (n + 1) → x = y := fun {n x y} hmem ↦ by
    have hq : QuotientGroup.mk (⟨t n x, ht_mem n x⟩ : H n) =
        (QuotientGroup.mk (⟨t n y, ht_mem n y⟩ : H n) : H n ⧸ (H (n + 1)).subgroupOf (H n)) :=
      QuotientGroup.eq.mpr hmem
    exact (eCoset n).injective (by simpa [t, Quotient.out_eq'] using hq)
  have ht_cover : ∀ (n : ℕ) (h : G), h ∈ H n → ∃ x : Fin (m n), (t n x)⁻¹ * h ∈ H (n + 1) :=
    fun n h hh ↦ by
      let q : H n ⧸ (H (n + 1)).subgroupOf (H n) := QuotientGroup.mk ⟨h, hh⟩
      refine ⟨(eCoset n).symm q, ?_⟩
      have hrel : (Quotient.out (eCoset n ((eCoset n).symm q)))⁻¹ * ⟨h, hh⟩ ∈
          (H (n + 1)).subgroupOf (H n) := by
        rw [(eCoset n).apply_symm_apply q]; exact QuotientGroup.eq.mp (Quotient.out_eq' q)
      exact hrel
  have hlistElem_mem : ∀ (i : ℕ) (l : List ℕ),
      (∀ j (hj : j < l.length), l[j] < m (i + j)) → treePathElem t i l ∈ H i := by
    intro i l
    induction l generalizing i with
    | nil => intro _; exact (H i).one_mem
    | cons a l ih =>
      intro hbound
      have ha : a < m i := by
        have h0 := hbound 0 (by simp)
        simpa using h0
      have hhead : (if h : a < m i then t i ⟨a, h⟩ else 1) ∈ H i := by
        simp only [ha, ↓reduceDIte]; exact ht_mem i ⟨a, ha⟩
      have htail : treePathElem t (i + 1) l ∈ H (i + 1) := ih (i + 1) fun j hj ↦ by
        have h1 := hbound (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
      exact (H i).mul_mem hhead (hH_anti i htail)
  have hlevel_coset_bij : ∀ n : ℕ,
      Function.Bijective (fun u : HomogeneousTree.LevelVertex m n ↦
        (QuotientGroup.mk (treePathElem t 0 u.1.1) : G ⧸ H n)) := by
    intro n
    induction n with
    | zero =>
      have hH0_top : H 0 = ⊤ := by ext g; simp [H, hv_zero]
      refine ⟨fun u₁ u₂ _ ↦ HomogeneousTree.LevelVertex.ext <| HomogeneousTree.Vertex.ext <|
          (List.length_eq_zero_iff.mp u₁.2).trans (List.length_eq_zero_iff.mp u₂.2).symm,
        fun q ↦ ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨HomogeneousTree.Vertex.root m, by simp⟩,
        QuotientGroup.eq.mpr (by rw [hH0_top]; exact Subgroup.mem_top _)⟩
    | succ n ih =>
      refine ⟨fun u₁ u₂ hq ↦ ?_, fun q ↦ ?_⟩
      · have hrel_n1 : (treePathElem t 0 u₁.1.1)⁻¹ * treePathElem t 0 u₂.1.1 ∈ H (n + 1) :=
          QuotientGroup.eq.mp hq
        have hlen₁ : u₁.1.1.length = n + 1 := u₁.2
        have hlen₂ : u₂.1.1.length = n + 1 := u₂.2
        let u₁' : HomogeneousTree.LevelVertex m n :=
          ⟨u₁.1.take n, HomogeneousTree.Vertex.length_take_of_le u₁.1 (by omega)⟩
        let u₂' : HomogeneousTree.LevelVertex m n :=
          ⟨u₂.1.take n, HomogeneousTree.Vertex.length_take_of_le u₂.1 (by omega)⟩
        have hlen₁' : u₁'.1.1.length = n := u₁'.2
        have hlen₂' : u₂'.1.1.length = n := u₂'.2
        have hu₁_split : u₁.1.1 = u₁'.1.1 ++ [u₁.1.1[n]'(by omega)] := by
          rw [show u₁'.1.1 = u₁.1.1.take n from HomogeneousTree.Vertex.take_val u₁.1 n]
          conv_lhs => rw [← List.take_append_drop n u₁.1.1]
          congr 1
          exact (List.drop_eq_getElem_cons (by omega)).trans
            (by rw [List.drop_eq_nil_of_le (by omega)])
        have hu₂_split : u₂.1.1 = u₂'.1.1 ++ [u₂.1.1[n]'(by omega)] := by
          rw [show u₂'.1.1 = u₂.1.1.take n from HomogeneousTree.Vertex.take_val u₂.1 n]
          conv_lhs => rw [← List.take_append_drop n u₂.1.1]
          congr 1
          exact (List.drop_eq_getElem_cons (by omega)).trans
            (by rw [List.drop_eq_nil_of_le (by omega)])
        let x₁ : Fin (m n) := ⟨u₁.1.1[n]'(by omega), u₁.1.2 n (by omega)⟩
        let x₂ : Fin (m n) := ⟨u₂.1.1[n]'(by omega), u₂.1.2 n (by omega)⟩
        have helem₁ : treePathElem t 0 u₁.1.1 = treePathElem t 0 u₁'.1.1 * t n x₁ := by
          conv_lhs => rw [hu₁_split, treePathElem_append t 0 u₁'.1.1 [x₁.1], zero_add, hlen₁']
          simp [treePathElem, x₁.2]
        have helem₂ : treePathElem t 0 u₂.1.1 = treePathElem t 0 u₂'.1.1 * t n x₂ := by
          conv_lhs => rw [hu₂_split, treePathElem_append t 0 u₂'.1.1 [x₂.1], zero_add, hlen₂']
          simp [treePathElem, x₂.2]
        have hrel_n : (treePathElem t 0 u₁'.1.1)⁻¹ * treePathElem t 0 u₂'.1.1 ∈ H n := by
          have hmid : t n x₁ * ((treePathElem t 0 u₁.1.1)⁻¹ * treePathElem t 0 u₂.1.1) *
              (t n x₂)⁻¹ ∈ H n :=
            (H n).mul_mem ((H n).mul_mem (ht_mem n x₁) (hH_anti n hrel_n1))
              ((H n).inv_mem (ht_mem n x₂))
          convert hmid using 1
          rw [helem₁, helem₂]; group
        have hu'_list : u₁'.1.1 = u₂'.1.1 :=
          congrArg (fun w ↦ w.1.1) (ih.1 (QuotientGroup.eq.mpr hrel_n))
        rw [helem₁, helem₂, hu'_list] at hrel_n1
        have hx_eq : x₁ = x₂ := ht_coset_inj (by simpa [mul_assoc] using hrel_n1)
        have hx_val : u₁.1.1[n]'(by omega) = u₂.1.1[n]'(by omega) := congrArg Fin.val hx_eq
        refine HomogeneousTree.LevelVertex.ext <| HomogeneousTree.Vertex.ext ?_
        rw [hu₁_split, hu₂_split, hu'_list, hx_val]
      · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨u', hu'⟩ := ih.2 (QuotientGroup.mk g)
        have hlen' : u'.1.1.length = n := u'.2
        obtain ⟨x, hx⟩ := ht_cover n ((treePathElem t 0 u'.1.1)⁻¹ * g) (QuotientGroup.eq.mp hu')
        let u : HomogeneousTree.LevelVertex m (n + 1) :=
          ⟨⟨u'.1.1 ++ [x.1], fun i hi ↦ by
            rw [List.length_append, hlen', List.length_singleton] at hi
            by_cases hin : i < n
            · rw [List.getElem_append_left (by omega)]
              exact u'.1.2 i (by omega)
            · have hieq : i = n := by omega
              subst hieq; simp [hlen', x.2]⟩,
            by rw [List.length_append, hlen', List.length_singleton]⟩
        have helem_u : treePathElem t 0 u.1.1 = treePathElem t 0 u'.1.1 * t n x := by
          dsimp only [u]; rw [treePathElem_append t 0 u'.1.1 [x.1], zero_add, hlen']
          simp [treePathElem, x.2]
        refine ⟨u, QuotientGroup.eq.mpr ?_⟩
        rw [helem_u]; simpa [mul_assoc] using hx
  let levelCosetEquiv : ∀ n : ℕ, (G ⧸ H n) ≃ HomogeneousTree.LevelVertex m n := fun n ↦
    (Equiv.ofBijective _ (hlevel_coset_bij n)).symm
  have hlevelCoset_spec : ∀ (n : ℕ) (g : G),
      (treePathElem t 0 (levelCosetEquiv n (QuotientGroup.mk g)).1.1)⁻¹ * g ∈ H n := fun n g ↦
    QuotientGroup.eq.mp ((levelCosetEquiv n).symm_apply_apply (QuotientGroup.mk g))
  let actVertex : G → HomogeneousTree.Vertex m → HomogeneousTree.Vertex m := fun g u ↦
    (levelCosetEquiv u.1.length (QuotientGroup.mk (g * treePathElem t 0 u.1))).1
  have hact_len : ∀ (g : G) (u : HomogeneousTree.Vertex m),
      (actVertex g u).1.length = u.1.length := fun g u ↦
    (levelCosetEquiv u.1.length (QuotientGroup.mk (g * treePathElem t 0 u.1))).2
  have hact_coset : ∀ (g : G) (u : HomogeneousTree.Vertex m),
      (treePathElem t 0 (actVertex g u).1)⁻¹ * (g * treePathElem t 0 u.1) ∈ H u.1.length :=
    fun g u ↦ hlevelCoset_spec u.1.length (g * treePathElem t 0 u.1)
  have hvertex_eq_of_coset : ∀ {n : ℕ} {u w : HomogeneousTree.Vertex m}
      (hu : u.1.length = n) (hw : w.1.length = n),
      (treePathElem t 0 u.1)⁻¹ * treePathElem t 0 w.1 ∈ H n → u = w :=
    fun hu hw hrel ↦ congrArg Subtype.val
      ((hlevel_coset_bij _).1 (a₁ := ⟨_, hu⟩) (a₂ := ⟨_, hw⟩) (QuotientGroup.eq.mpr hrel))
  have hact_one : ∀ u : HomogeneousTree.Vertex m, actVertex 1 u = u := fun u ↦
    hvertex_eq_of_coset (hact_len 1 u) rfl (by simpa using hact_coset 1 u)
  have hact_mul : ∀ (g₁ g₂ : G) (u : HomogeneousTree.Vertex m),
      actVertex (g₁ * g₂) u = actVertex g₁ (actVertex g₂ u) := fun g₁ g₂ u ↦ by
    let n := u.1.length
    have hlen2 : (actVertex g₂ u).1.length = n := hact_len g₂ u
    have hc1 : (treePathElem t 0 (actVertex g₁ (actVertex g₂ u)).1)⁻¹ *
        (g₁ * treePathElem t 0 (actVertex g₂ u).1) ∈ H n := hlen2 ▸ hact_coset g₁ (actVertex g₂ u)
    have hprod := (H n).mul_mem (hact_coset (g₁ * g₂) u)
      ((H n).inv_mem ((H n).mul_mem hc1 (hact_coset g₂ u)))
    exact hvertex_eq_of_coset (hact_len (g₁ * g₂) u)
      ((hact_len g₁ (actVertex g₂ u)).trans hlen2) (by convert hprod using 1; group)
  have hprefix_iff_coset : ∀ {u w : HomogeneousTree.Vertex m},
      u.1 <+: w.1 ↔ u.1.length ≤ w.1.length ∧
        (treePathElem t 0 u.1)⁻¹ * treePathElem t 0 w.1 ∈ H u.1.length := by
    intro u w
    refine ⟨fun hpref ↦ ⟨hpref.length_le, ?_⟩, fun ⟨hlen, hrel⟩ ↦ ?_⟩
    · obtain ⟨tail, htail⟩ := hpref
      have hbound_tail : ∀ j (hj : j < tail.length), tail[j] < m (u.1.length + j) := fun j hj ↦ by
        have hlen_w : u.1.length + j < w.1.length := by rw [← htail, List.length_append]; omega
        have hq := congrArg (fun s : List ℕ ↦ s[u.1.length + j]?) htail
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hlen_w] at hq
        rw [← Option.some.inj hq.symm]; exact w.2 _ hlen_w
      have hw_elem : treePathElem t 0 w.1 = treePathElem t 0 u.1 * treePathElem t u.1.length tail :=
        by conv_lhs => rw [← htail, treePathElem_append t 0 u.1 tail, zero_add]
      rw [hw_elem, inv_mul_cancel_left]
      exact hlistElem_mem u.1.length tail hbound_tail
    · let n := u.1.length
      let w_n : HomogeneousTree.Vertex m := w.take n
      have hwn_len : w_n.1.length = n := HomogeneousTree.Vertex.length_take_of_le w hlen
      have hwn_pref : w_n.1 <+: w.1 := w.take_prefix n
      obtain ⟨tail, htail⟩ := hwn_pref
      have hbound_tail : ∀ j (hj : j < tail.length), tail[j] < m (n + j) := fun j hj ↦ by
        have hlen_w : n + j < w.1.length := by rw [← htail, List.length_append, hwn_len]; omega
        have hq := congrArg (fun s : List ℕ ↦ s[w_n.1.length + j]?) htail
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj, hwn_len, List.getElem?_eq_getElem hlen_w] at hq
        rw [← Option.some.inj hq.symm]; exact w.2 _ hlen_w
      have hw_elem : treePathElem t 0 w.1 = treePathElem t 0 w_n.1 * treePathElem t n tail := by
        conv_lhs => rw [← htail, treePathElem_append t 0 w_n.1 tail, zero_add, hwn_len]
      have hprod := (H n).mul_mem hrel ((H n).inv_mem (hlistElem_mem n tail hbound_tail))
      rw [hw_elem] at hprod
      have hu_eq_wn : u = w_n := hvertex_eq_of_coset rfl hwn_len (by simpa [mul_assoc] using hprod)
      rw [hu_eq_wn]; exact w.take_prefix n
  have hact_pref : ∀ (g : G) {u w : HomogeneousTree.Vertex m},
      u.1 <+: w.1 → (actVertex g u).1 <+: (actVertex g w).1 := fun g {u w} hpref ↦ by
    rw [hprefix_iff_coset] at hpref ⊢
    obtain ⟨hlen, hrel⟩ := hpref
    have hgu_len : (actVertex g u).1.length = u.1.length := hact_len g u
    have hgw_len : (actVertex g w).1.length = w.1.length := hact_len g w
    refine ⟨by omega, ?_⟩
    rw [hgu_len]
    have hprod := (H u.1.length).mul_mem ((H u.1.length).mul_mem (hact_coset g u) hrel)
      ((H u.1.length).inv_mem (hH_le hlen (hact_coset g w)))
    convert hprod using 1; group
  let ρ : G →* HomogeneousTree.Aut m :=
    { toFun := fun g ↦
        ⟨{ toFun := actVertex g
           invFun := actVertex g⁻¹
           left_inv := fun u ↦ by rw [← hact_mul, inv_mul_cancel, hact_one]
           right_inv := fun u ↦ by rw [← hact_mul, mul_inv_cancel, hact_one] },
          hact_len g, fun {_ _} hp ↦ hact_pref g hp⟩
      map_one' := HomogeneousTree.Aut.ext hact_one
      map_mul' := fun g₁ g₂ ↦ HomogeneousTree.Aut.ext (hact_mul g₁ g₂) }
  let vertAtom : HomogeneousTree.Vertex m → StructureLattice G := fun u ↦
    treePathElem t 0 u.1 • v u.1.length
  have hvertAtom_mem : ∀ (n : ℕ) (u : HomogeneousTree.LevelVertex m n),
      vertAtom u.1 ∈ P n := fun n u ↦ by
    dsimp only [vertAtom]; rw [u.2]; exact (hP_part n).smul_mem _ (hv_mem n)
  have hvertAtom_equiv : ∀ (g : G) (u : HomogeneousTree.Vertex m),
      vertAtom (ρ g u) = g • vertAtom u := fun g u ↦ by
    dsimp only [vertAtom]; rw [(ρ g).length_apply u]
    have hfix : ((treePathElem t 0 (ρ g u).1)⁻¹ * (g * treePathElem t 0 u.1)) • v u.1.length =
        v u.1.length := hact_coset g u
    calc
      treePathElem t 0 (ρ g u).1 • v u.1.length
        = treePathElem t 0 (ρ g u).1 •
            (((treePathElem t 0 (ρ g u).1)⁻¹ * (g * treePathElem t 0 u.1)) • v u.1.length) := by
              rw [hfix]
      _ = g • (treePathElem t 0 u.1 • v u.1.length) := by
            rw [← mul_smul, mul_inv_cancel_left, mul_smul]
  have hvertAtom_inj : ∀ {n : ℕ} {u w : HomogeneousTree.LevelVertex m n},
      vertAtom u.1 = vertAtom w.1 → u = w := fun {n u w} heq ↦ by
    dsimp only [vertAtom] at heq; rw [u.2, w.2] at heq
    have hrel : (treePathElem t 0 u.1.1)⁻¹ * treePathElem t 0 w.1.1 ∈ H n := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact heq.symm
    exact HomogeneousTree.LevelVertex.ext (hvertex_eq_of_coset u.2 w.2 hrel)
  have hvertAtom_surj : ∀ (n : ℕ) (a : StructureLattice G),
      a ∈ P n → ∃ u : HomogeneousTree.LevelVertex m n, vertAtom u.1 = a := fun n a ha ↦ by
    obtain ⟨g, rfl⟩ := isInvariantPartition_trans hG hva (hP_part n) (hv_mem n) ha
    let u := levelCosetEquiv n (QuotientGroup.mk g)
    refine ⟨u, ?_⟩
    dsimp only [vertAtom]; rw [u.2]
    have hfix : ((treePathElem t 0 u.1.1)⁻¹ * g) • v n = v n := hlevelCoset_spec n g
    calc
      treePathElem t 0 u.1.1 • v n
        = treePathElem t 0 u.1.1 • (((treePathElem t 0 u.1.1)⁻¹ * g) • v n) := by rw [hfix]
      _ = g • v n := by rw [← mul_smul, mul_inv_cancel_left]
  have hρ_trans : HomogeneousTree.IsSphericallyTransitive ρ := by
    rw [HomogeneousTree.isSphericallyTransitive_iff]; intro n u w
    obtain ⟨g, hg⟩ := isInvariantPartition_trans hG hva (hP_part n)
      (hvertAtom_mem n u) (hvertAtom_mem n w)
    exact ⟨g, hvertAtom_inj (by change vertAtom (ρ g u.1) = vertAtom w.1; rw [hvertAtom_equiv, hg])⟩
  have hρ_inj : Function.Injective ρ := by
    rw [← MonoidHom.ker_eq_bot_iff]; by_contra hker_ne
    have hker_fi : ρ.ker.FiniteIndex :=
      IsJustInfinite.finiteIndex_of_normal_of_ne_bot (hG := hG) ρ.normal_ker hker_ne
    let M_idx : ℕ := ρ.ker.index
    obtain ⟨u₀⟩ := HomogeneousTree.nonempty_levelVertex
      (fun i ↦ Nat.lt_of_lt_of_le (by decide : 0 < 2) (hm_ge i)) M_idx
    have hker_le_u₀ : ρ.ker ≤ HomogeneousTree.vertexStabilizer ρ u₀.1 := fun g hg ↦ by
      have hg1 : ρ g = 1 := hg; simp [hg1]
    let fQ : G ⧸ HomogeneousTree.vertexStabilizer ρ u₀.1 →
        HomogeneousTree.LevelVertex m M_idx :=
      Quotient.lift (fun g : G ↦ ρ g • u₀) fun g₁ g₂ hrel ↦ HomogeneousTree.LevelVertex.ext <| by
        have hfix : ρ (g₁⁻¹ * g₂) u₀.1 = u₀.1 := QuotientGroup.leftRel_apply.mp hrel
        change ρ g₁ u₀.1 = ρ g₂ u₀.1
        calc
          ρ g₁ u₀.1 = ρ g₁ (ρ (g₁⁻¹ * g₂) u₀.1) := by rw [hfix]
          _ = ρ g₂ u₀.1 := by rw [← HomogeneousTree.Aut.mul_apply, ← map_mul, mul_inv_cancel_left]
    have hfQ_surj : Function.Surjective fQ := fun w ↦
      (hρ_trans.exists_smul_eq u₀ w).elim fun g hg ↦ ⟨QuotientGroup.mk g, hg⟩
    have : Finite (G ⧸ HomogeneousTree.vertexStabilizer ρ u₀.1) :=
      @Subgroup.finite_quotient_of_finiteIndex G _ _ (Subgroup.finiteIndex_of_le hker_le_u₀)
    have hcard_le : Fintype.card (HomogeneousTree.LevelVertex m M_idx) ≤ M_idx := calc
      Fintype.card (HomogeneousTree.LevelVertex m M_idx)
        = Nat.card (HomogeneousTree.LevelVertex m M_idx) := Nat.card_eq_fintype_card.symm
      _ ≤ Nat.card (G ⧸ HomogeneousTree.vertexStabilizer ρ u₀.1) :=
          Nat.card_le_card_of_surjective fQ hfQ_surj
      _ ≤ ρ.ker.index := Subgroup.index_antitone hker_le_u₀
    exact Nat.not_lt.mpr
      ((HomogeneousTree.two_pow_le_card_levelVertex hm_ge M_idx).trans hcard_le)
      Nat.lt_two_pow_self
  have hv_le_anti : ∀ {i j : ℕ}, i ≤ j → v j ≤ v i := fun hij ↦ by
    induction hij with | refl => exact le_rfl | @step k _ ih => exact (hv_anti k).trans ih
  have hvertAtom_le_of_prefix : ∀ {u w : HomogeneousTree.Vertex m},
      u.1 <+: w.1 → vertAtom w ≤ vertAtom u := fun {u w} hpref ↦ by
    obtain ⟨hlen, hrel⟩ := hprefix_iff_coset.mp hpref
    dsimp only [vertAtom]
    have hsmul := (StructureLattice.smul_le_smul_iff
      ((treePathElem t 0 u.1)⁻¹ * treePathElem t 0 w.1)).mpr (hv_le_anti hlen)
    rw [show ((treePathElem t 0 u.1)⁻¹ * treePathElem t 0 w.1) • v u.1.length =
      v u.1.length from hrel] at hsmul
    simpa [← mul_smul, mul_inv_cancel_left] using
      (StructureLattice.smul_le_smul_iff (treePathElem t 0 u.1)).mpr hsmul
  have hrist_fi : ∀ n : ℕ, (HomogeneousTree.rigidLevelStabilizer ρ n).FiniteIndex := fun n ↦ by
    let L_n := HomogeneousTree.LevelVertex m n
    choose B_rep hB_vn hB_mk using fun u : L_n ↦ StructureLattice.exists_rep (vertAtom u.1)
    let K_n : Subgroup G := HomogeneousTree.levelStabilizer ρ n
    have : (⨅ u : L_n, Subgroup.normalizer (B_rep u : Set G)).FiniteIndex :=
      Subgroup.finiteIndex_iInf fun u ↦ hB_vn u
    let M_base : Subgroup G := K_n ⊓ (⨅ u : L_n, Subgroup.normalizer (B_rep u : Set G))
    have : M_base.FiniteIndex := inferInstance
    let N : Subgroup G := M_base.normalCore
    have hN_fi : N.FiniteIndex := inferInstance
    have hN_vn : IsVirtualNormal G N := isVirtualNormal_of_normal N
    have hN_le_Kn : N ≤ K_n := M_base.normalCore_le.trans inf_le_left
    let H_u : L_n → Subgroup G := fun u ↦ N ⊓ B_rep u
    have hHu_vn : ∀ u : L_n, IsVirtualNormal G (H_u u) := fun u ↦ hN_vn.inf (hB_vn u)
    have hHu_class : ∀ u : L_n, StructureLattice.mk (H_u u) (hHu_vn u) = vertAtom u.1 := fun u ↦ by
      rw [← StructureLattice.mk_inf_mk N (B_rep u) hN_vn (hB_vn u),
        StructureLattice.mk_eq_top_iff.mpr hN_fi, top_inf_eq, hB_mk u]
    have hHu_norm_N : ∀ u : L_n, ((H_u u).subgroupOf N).Normal := fun u ↦
      (Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left).mpr <|
        (le_inf Subgroup.le_normalizer
          (M_base.normalCore_le.trans (inf_le_right.trans (iInf_le _ u)))).trans
          Subgroup.inf_normalizer_le_normalizer_inf
    have hHu_comm : ∀ {u₁ u₂ : L_n}, u₁ ≠ u₂ → H_u u₁ ≤ Subgroup.centralizer (H_u u₂ : Set G) :=
      fun {u₁ u₂} hu12 ↦ le_centralizer_of_normal_subgroupOf_of_inf_eq_bot inf_le_left inf_le_left
        (hHu_norm_N u₁) (hHu_norm_N u₂) <|
        inf_eq_bot_of_mk_inf_eq_bot hG inf_le_left inf_le_left (hHu_norm_N u₁) (hHu_norm_N u₂)
          (hAvn := hHu_vn u₁) (hBvn := hHu_vn u₂) <| by
            rw [hHu_class u₁, hHu_class u₂]
            exact (hP_part n).disjoint (hvertAtom_mem n u₁) (hvertAtom_mem n u₂)
              fun h ↦ hu12 (hvertAtom_inj h)
    have hdecomp_le : ∀ {r s : ℕ}, r ≤ s → ∀ a ∈ P r, a = ((P s).filter (· ≤ a)).sup id := by
      intro r s hrs
      induction hrs with
      | refl =>
        intro a ha
        exact le_antisymm (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨ha, le_rfl⟩))
          (Finset.sup_le fun _ hb ↦ (Finset.mem_filter.mp hb).2)
      | @step k _ ih =>
        intro a ha
        have h_ih := ih a ha
        refine le_antisymm ?_ (Finset.sup_le fun _ hc ↦ (Finset.mem_filter.mp hc).2)
        conv_lhs => rw [h_ih]
        refine Finset.sup_le fun b hb ↦ ?_
        obtain ⟨hb_Pk, hb_le⟩ := Finset.mem_filter.mp hb
        dsimp only [id]
        rw [(hP_step k).2.1 b hb_Pk]
        exact Finset.sup_mono fun c hc ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2.trans hb_le⟩
    have hHu_le_rist : ∀ u : L_n, H_u u ≤ HomogeneousTree.rigidVertexStabilizer ρ u.1 := by
      intro u x hx; rw [HomogeneousTree.mem_rigidVertexStabilizer_iff]; intro w hnot_pref
      let k := w.1.length
      suffices hfix_atom : vertAtom (ρ x w) = vertAtom w by
        exact congrArg Subtype.val
          (hvertAtom_inj (u := ⟨ρ x w, (ρ x).length_apply w⟩) (w := ⟨w, rfl⟩) hfix_atom)
      rw [hvertAtom_equiv]
      by_cases hkn : k ≤ n
      · have hx_Kn : x ∈ K_n := hN_le_Kn hx.1
        have hfix_Pn : ∀ a ∈ P n, x • a = a := fun a ha ↦ by
          obtain ⟨v_n, rfl⟩ := hvertAtom_surj n a ha
          rw [← hvertAtom_equiv, HomogeneousTree.mem_levelStabilizer_iff.mp hx_Kn v_n]
        have hw_dec := hdecomp_le hkn (vertAtom w) (hvertAtom_mem k ⟨w, rfl⟩)
        conv_lhs => rw [hw_dec, smul_finset_sup]
        conv_rhs => rw [hw_dec]
        exact Finset.sup_congr rfl fun a ha ↦ hfix_Pn a (Finset.mem_filter.mp ha).1
      · have hnk : n < k := Nat.lt_of_not_ge hkn
        let u' : L_n := ⟨w.take n, HomogeneousTree.Vertex.length_take_of_le w hnk.le⟩
        have hu'_pref : u'.1.1 <+: w.1 := w.take_prefix n
        obtain ⟨D, hD_vn, hD_mk⟩ := StructureLattice.exists_rep (vertAtom w)
        let D₀ : Subgroup G := D ⊓ H_u u'
        have hD₀_vn : IsVirtualNormal G D₀ := hD_vn.inf (hHu_vn u')
        have hD₀_mk : StructureLattice.mk D₀ hD₀_vn = vertAtom w := by
          rw [← StructureLattice.mk_inf_mk D (H_u u') hD_vn (hHu_vn u'), hD_mk, hHu_class u']
          exact inf_eq_left.mpr (hvertAtom_le_of_prefix hu'_pref)
        have hx_cent : x ∈ Subgroup.centralizer (H_u u' : Set G) :=
          hHu_comm (fun heq : u = u' ↦ hnot_pref (heq.symm ▸ hu'_pref)) hx
        have hconj_eq : ∀ d ∈ D₀, x * d * x⁻¹ = d := fun d hd ↦ by
          have hc := Subgroup.mem_centralizer_iff.mp hx_cent d hd.2
          calc
            x * d * x⁻¹ = (x * d) * x⁻¹ := by group
            _ = (d * x) * x⁻¹ := by rw [← hc]
            _ = d := mul_inv_cancel_right d x
        have hx_conj_D₀ : MulAut.conj x • D₀ = D₀ := le_antisymm
          (by rintro _ ⟨d, hd, rfl⟩; change x * d * x⁻¹ ∈ D₀; rwa [hconj_eq d hd])
          (fun d hd ↦ ⟨d, hd, hconj_eq d hd⟩)
        rw [← hD₀_mk, StructureLattice.smul_mk]
        exact StructureLattice.mk_eq_mk_iff.mpr (by rw [hx_conj_D₀])
    let H_join : Subgroup G := ⨆ u ∈ (Finset.univ : Finset L_n), H_u u
    obtain ⟨hHj_vn, hHj_mk⟩ := mk_finset_iSup_eq (Finset.univ : Finset L_n) H_u hHu_vn
    have hHj_top : StructureLattice.mk H_join hHj_vn = ⊤ := by
      rw [hHj_mk]
      have hsup_eq : (Finset.univ.sup fun u : L_n ↦ StructureLattice.mk (H_u u) (hHu_vn u)) =
          (P n).sup id := le_antisymm
        (Finset.sup_le fun u _ ↦ (hHu_class u).le.trans
          (Finset.le_sup (f := id) (hvertAtom_mem n u)))
        (Finset.sup_le fun a ha ↦ (hvertAtom_surj n a ha).elim fun u hu ↦ by
          change a ≤ _; rw [← hu, ← hHu_class u]
          exact Finset.le_sup (f := fun w : L_n ↦ StructureLattice.mk (H_u w) (hHu_vn w))
            (Finset.mem_univ u))
      rw [hsup_eq, (hP_part n).sup_eq_top]
    have : H_join.FiniteIndex := StructureLattice.mk_eq_top_iff.mp hHj_top
    have hHj_le : H_join ≤ HomogeneousTree.rigidLevelStabilizer ρ n :=
      iSup₂_le fun u _ ↦ (hHu_le_rist u).trans
        (HomogeneousTree.rigidVertexStabilizer_le_rigidLevelStabilizer ρ u)
    exact Subgroup.finiteIndex_of_le hHj_le
  exact ⟨⟨m, hm_ge, ρ, hρ_inj, hρ_trans, hrist_fi⟩⟩

end AtomlessCase

end PaperLib.Group
