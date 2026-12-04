module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SevenTriangles
public import PaperLib.AlgebraicTopology.SimplicialComplex.MayerVietoris
public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedBetti
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.FaceCount
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Simplicial Collapsibility of $\mathbb{Z}_2$-Acyclic Complexes on at Most Seven Vertices

Proof of Lemma 3.6 of Bagchi and Datta (*Discrete Math.* **305** (2005), 1–17): every nonempty
simplicial precomplex on at most `7` vertices whose reduced $\mathbb{Z}_2$-Betti numbers vanish is
simplicially collapsible (`PreAbstractSimplicialComplex.Collapsible`). We establish Betti-number
invariance under elementary and multi-step simplicial collapses and injective vertex relabelings,
reduce any free-face-free $\mathbb{Z}_2$-acyclic precomplex on `Fin 7` of positive dimension `d` to
a blocked `(d + 1)`-uniform top family (`IsBlockedTopFamily d`), deduce both finite-carrier and
induced-restriction collapsibility theorems, and verify a non-cone `7`-vertex `2`-complex witness.

## Main declarations

- `PreAbstractSimplicialComplex.ElementaryCollapsesTo.ne_bot`,
  `PreAbstractSimplicialComplex.CollapsesTo.ne_bot`,
  `PreAbstractSimplicialComplex.ElementaryCollapsesTo.orderFreeReducedBetti_eq`,
  `PreAbstractSimplicialComplex.CollapsesTo.orderFreeReducedBetti_eq`.
- `PreAbstractSimplicialComplex.totalReducedBetti_eq_zero_iff_orderFreeReducedBetti`,
  `PreAbstractSimplicialComplex.ElementaryCollapsesTo.totalReducedBetti_eq`,
  `PreAbstractSimplicialComplex.CollapsesTo.totalReducedBetti_eq`,
  `PreAbstractSimplicialComplex.totalReducedBetti_map_of_injective`.
- `collapsible_of_orderFreeReducedBetti_zmod2_eq_zero_of_card_le_seven`,
  `collapsible_restrict_of_orderFreeReducedBetti_zmod2_eq_zero_of_ncard_le_seven`,
  `collapsible_of_totalReducedBetti_zmod2_eq_zero_of_card_le_seven`,
  `collapsible_restrict_of_totalReducedBetti_zmod2_eq_zero_of_ncard_le_seven`
  (in `PreAbstractSimplicialComplex`).
- `PreAbstractSimplicialComplex.sevenVertexTwoFan`,
  `PreAbstractSimplicialComplex.sevenVertexTwoFan_def`,
  `PreAbstractSimplicialComplex.sevenVertexTwoFan_ne_bot`,
  `PreAbstractSimplicialComplex.not_isCone_sevenVertexTwoFan`,
  `PreAbstractSimplicialComplex.totalReducedBetti_sevenVertexTwoFan_zmod2`,
  `PreAbstractSimplicialComplex.collapsible_sevenVertexTwoFan`.
-/

@[expose] public section

noncomputable section

universe u v w

namespace PreAbstractSimplicialComplex

open PaperLib.PreAbstractSimplicialComplex
  (IsBlockedTopFamily not_isBlockedTopFamily_three
    not_isBlockedTopFamily_of_card_eq_add_two not_isBlockedTopFamily_of_card_le_succ)

/-! ### 1. Simplicial collapse homology invariance and injective relabeling -/

section CollapseInvariance

private theorem exists_freePair_deletion {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (h : ElementaryCollapsesTo K L) :
    ∃ (σ τ : Finset ι), IsFreePair K σ τ ∧ L = deletion K σ := by
  obtain ⟨σ, τ, hfree, _, hmem⟩ := h.exists_pair
  exact ⟨σ, τ, hfree, SetLike.ext fun ω ↦
    (hmem ω).trans ((mem_deletion_of_isFreePair K hfree).symm.trans mem_deletion.symm)⟩

/-- An elementary simplicial collapse never reaches the void precomplex `⊥`. -/
theorem ElementaryCollapsesTo.ne_bot {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (h : ElementaryCollapsesTo K L) : L ≠ ⊥ := by
  obtain ⟨σ, τ, hfree, rfl⟩ := exists_freePair_deletion h
  obtain ⟨a, haτ, haσ⟩ := Finset.exists_of_ssubset hfree.lower_ssubset_upper
  intro hbot
  have hnot : ¬ σ ⊆ {a} := fun hsub ↦ by
    obtain ⟨b, hb⟩ := (K.isRelLowerSet_faces hfree.lower_mem).1
    exact haσ (Finset.mem_singleton.mp (hsub hb) ▸ hb)
  have hmem : ({a} : Finset ι) ∈ deletion K σ :=
    mem_deletion.mpr ⟨singleton_mem_of_mem hfree.upper_mem haτ, hnot⟩
  rw [hbot] at hmem
  exact hmem

/-- A finite collapse sequence starting at a nonempty precomplex never reaches `⊥`. -/
theorem CollapsesTo.ne_bot {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) (hK : K ≠ ⊥) : L ≠ ⊥ :=
  CollapsesTo.property_of_elementaryCollapsesTo (p := fun M ↦ M ≠ ⊥)
    (fun _ _ hAB _ ↦ hAB.ne_bot) h hK

private theorem IsFreePair.simplex_sup_deletion {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι} (hfree : IsFreePair K σ τ) :
    simplex τ ⊔ deletion K σ = K := by
  refine le_antisymm (sup_le (fun ω hω ↦ ?_) deletion_le) (fun ω hω ↦ ?_)
  · obtain ⟨hne, hsub⟩ := mem_simplex.mp hω
    exact (K.isRelLowerSet_faces hfree.upper_mem).2 hsub hne
  · by_cases hσω : σ ⊆ ω
    · exact (mem_sup).mpr (Or.inl (mem_simplex.mpr ⟨(K.isRelLowerSet_faces hω).1,
        hfree.subset_upper_of_lower_subset hω hσω⟩))
    · exact (mem_sup).mpr (Or.inr (mem_deletion.mpr ⟨hω, hσω⟩))

private theorem IsFreePair.isCone_simplex_inf_deletion {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ τ : Finset ι} (hfree : IsFreePair K σ τ)
    {a : ι} (haτ : a ∈ τ) (haσ : a ∉ σ) :
    IsCone (simplex τ ⊓ deletion K σ) a := by
  refine ⟨(mem_inf).mpr ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty a,
      Finset.singleton_subset_iff.mpr haτ⟩,
    mem_deletion.mpr ⟨singleton_mem_of_mem hfree.upper_mem haτ, fun hsub ↦ ?_⟩⟩,
    fun ω hω ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (K.isRelLowerSet_faces hfree.lower_mem).1
    exact haσ (Finset.mem_singleton.mp (hsub hb) ▸ hb)
  · obtain ⟨hωτ, hωd⟩ := (mem_inf).mp hω
    have hinsτ : insert a ω ⊆ τ := Finset.insert_subset haτ (mem_simplex.mp hωτ).2
    exact (mem_inf).mpr ⟨mem_simplex.mpr ⟨Finset.insert_nonempty a ω, hinsτ⟩,
      mem_deletion.mpr ⟨(K.isRelLowerSet_faces hfree.upper_mem).2 hinsτ
        (Finset.insert_nonempty a ω),
        fun hσins ↦ (mem_deletion.mp hωd).2 ((Finset.subset_insert_iff_of_notMem haσ).mp hσins)⟩⟩

/-- An elementary simplicial collapse preserves every order-free reduced Betti number. -/
theorem ElementaryCollapsesTo.orderFreeReducedBetti_eq {ι : Type u}
    {K L : PreAbstractSimplicialComplex ι} (h : ElementaryCollapsesTo K L)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L.toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d := by
  classical
  obtain ⟨σ, τ, hfree, rfl⟩ := exists_freePair_deletion h
  obtain ⟨a, haτ, haσ⟩ := Finset.exists_of_ssubset hfree.lower_ssubset_upper
  have heq := mayerVietoris_orderFreeReducedBetti_eq_of_acyclic_left
    (simplex τ) (deletion K σ) 𝔽 (isCone_simplex haτ)
    (hfree.isCone_simplex_inf_deletion haτ haσ) d
  rwa [hfree.simplex_sup_deletion] at heq

/-- Any finite sequence of elementary collapses preserves every order-free reduced Betti number. -/
theorem CollapsesTo.orderFreeReducedBetti_eq {ι : Type u}
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L.toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d :=
  h.trans_induction_on (fun _ ↦ rfl) (fun hstep ↦ hstep.orderFreeReducedBetti_eq 𝔽 d)
    (fun _ _ ih1 ih2 ↦ ih2.trans ih1)

private def activeVertexMapEquiv {ι : Type u} {κ : Type w} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) {f : ι → κ} (hf : Function.Injective f) :
    K.ActiveVertex ≃ (K.map f).ActiveVertex where
  toFun v := ⟨f v.1, mem_map_iff.mpr ⟨{v.1}, v.2, Finset.image_singleton f v.1⟩⟩
  invFun w :=
    let hex : ∃ v : ι, ({v} : Finset ι) ∈ K ∧ f v = w.1 := by
      obtain ⟨ρ, hρK, hρf⟩ := mem_map_iff.mp w.2
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hρK).1
      exact ⟨v, singleton_mem_of_mem hρK hv,
        Finset.mem_singleton.mp (hρf ▸ Finset.mem_image_of_mem f hv)⟩
    ⟨hex.choose, hex.choose_spec.1⟩
  left_inv v := Subtype.ext (hf (show ∃ u : ι, ({u} : Finset ι) ∈ K ∧ f u = f v.1 from
    ⟨v.1, v.2, rfl⟩).choose_spec.2)
  right_inv w := Subtype.ext (by
    obtain ⟨ρ, hρK, hρf⟩ := mem_map_iff.mp w.2
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hρK).1
    exact (show ∃ u : ι, ({u} : Finset ι) ∈ K ∧ f u = w.1 from
      ⟨v, singleton_mem_of_mem hρK hv,
        Finset.mem_singleton.mp (hρf ▸ Finset.mem_image_of_mem f hv)⟩).choose_spec.2)

private theorem orderFreeReducedBetti_map_of_injective_asc {ι : Type u} {κ : Type w} [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) {f : ι → κ} (hf : Function.Injective f)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti (K.map f).toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d := by
  classical
  symm
  refine PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv
    (activeVertexMapEquiv K hf) (fun σ ↦ ?_) 𝔽 d
  rw [mem_toActiveComplex_iff, mem_toActiveComplex_iff, mem_map_iff]
  have himg : (σ.map (activeVertexMapEquiv K hf).toEmbedding).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      (σ.map ⟨Subtype.val, Subtype.val_injective⟩).image f := by
    ext y
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ ⟨v.1, ⟨v, hv, rfl⟩, hy⟩,
      fun ⟨_, ⟨v, hv, rfl⟩, hy⟩ ↦ ⟨activeVertexMapEquiv K hf v, ⟨v, hv, rfl⟩, hy⟩⟩
  rw [himg]
  exact ⟨fun ⟨τ, hτ, hτeq⟩ ↦ (Finset.image_inj hf).mp hτeq ▸ hτ, fun hσ ↦ ⟨_, hσ, rfl⟩⟩

private theorem activeVertex_nonempty_of_ne_bot {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hK : K ≠ ⊥) : Nonempty K.ActiveVertex := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  refine hK (SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, False.elim⟩)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact hemp.false ⟨v, singleton_mem_of_mem hσ hv⟩

private theorem activeVertex_finite_of_finite {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) : Finite K.ActiveVertex := by
  have _ : Finite K.faces := hfin.to_subtype
  exact Finite.of_injective (fun v : K.ActiveVertex ↦ (⟨{v.1}, v.2⟩ : K.faces))
    fun _ _ h ↦ Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h))

private theorem reducedBettiNumber_eq_orderFreeReducedBetti_asc {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hK : K ≠ ⊥)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    K.reducedBettiNumber 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d := by
  have hact_eq : K.toActiveComplex = PaperLib.PreAbstractSimplicialComplex.activeComplex K := rfl
  rw [hact_eq, PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
  cases d with
  | zero =>
    have _ : Nonempty K.ActiveVertex := activeVertex_nonempty_of_ne_bot hK
    have _ : Finite K.ActiveVertex := activeVertex_finite_of_finite hfin
    have h0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one
      (PaperLib.PreAbstractSimplicialComplex.activeComplex K) 𝔽
    rw [reducedBettiNumber_zero, ite_eq_right hK]
    omega
  | succ m =>
    rw [reducedBettiNumber_succ, PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ]

/-- For a precomplex `K` with finitely many faces on a linearly ordered vertex type,
`K.totalReducedBetti 𝔽 = 0` iff `K ≠ ⊥` and every order-free reduced Betti number vanishes. -/
theorem totalReducedBetti_eq_zero_iff_orderFreeReducedBetti {ι : Type u} [LinearOrder ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    K.totalReducedBetti 𝔽 = 0 ↔
      K ≠ ⊥ ∧ ∀ d : ℕ,
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d = 0 := by
  let B := hfin.toFinset.sup Finset.card
  have hB : ∀ σ ∈ K, σ.card ≤ B := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hfin.mem_toFinset.mpr hσ)
  rw [totalReducedBetti_eq_add_sum 𝔽 hB, Nat.add_eq_zero_iff, reducedBettiMinusOne_eq_zero_iff,
    Finset.sum_eq_zero_iff]
  refine ⟨fun ⟨hne, hsum⟩ ↦ ⟨hne, fun d ↦ ?_⟩, fun ⟨hne, hall⟩ ↦ ⟨hne, fun d _ ↦ ?_⟩⟩
  · rw [← reducedBettiNumber_eq_orderFreeReducedBetti_asc hfin hne 𝔽 d]
    by_cases hd : d < B
    · exact hsum d (Finset.mem_range.mpr hd)
    · exact K.reducedBettiNumber_eq_zero_of_bound 𝔽 hB (Nat.le_of_not_lt hd)
  · rw [reducedBettiNumber_eq_orderFreeReducedBetti_asc hfin hne 𝔽 d]
    exact hall d

private theorem totalReducedBetti_eq_of_orderFree {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ] {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} (hKfin : K.faces.Finite) (hLfin : L.faces.Finite)
    (hK : K ≠ ⊥) (hL : L ≠ ⊥) (𝔽 : Type v) [DivisionRing 𝔽]
    (heq : ∀ d : ℕ,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti L.toActiveComplex 𝔽 d =
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti K.toActiveComplex 𝔽 d) :
    L.totalReducedBetti 𝔽 = K.totalReducedBetti 𝔽 := by
  let B := max (hKfin.toFinset.sup Finset.card) (hLfin.toFinset.sup Finset.card)
  have hBK : ∀ σ ∈ K, σ.card ≤ B := fun σ hσ ↦
    (Finset.le_sup (f := Finset.card) (hKfin.mem_toFinset.mpr hσ)).trans (le_max_left _ _)
  have hBL : ∀ σ ∈ L, σ.card ≤ B := fun σ hσ ↦
    (Finset.le_sup (f := Finset.card) (hLfin.mem_toFinset.mpr hσ)).trans (le_max_right _ _)
  rw [totalReducedBetti_eq_add_sum 𝔽 hBL, totalReducedBetti_eq_add_sum 𝔽 hBK,
    reducedBettiMinusOne_of_ne_bot hL, reducedBettiMinusOne_of_ne_bot hK]
  refine congrArg (0 + ·) (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [reducedBettiNumber_eq_orderFreeReducedBetti_asc hLfin hL 𝔽 d,
    reducedBettiNumber_eq_orderFreeReducedBetti_asc hKfin hK 𝔽 d, heq d]

/-- An elementary collapse of a finite precomplex preserves `totalReducedBetti`. -/
theorem ElementaryCollapsesTo.totalReducedBetti_eq {ι : Type u} [LinearOrder ι]
    {K L : PreAbstractSimplicialComplex ι} (h : ElementaryCollapsesTo K L)
    (hfin : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    L.totalReducedBetti 𝔽 = K.totalReducedBetti 𝔽 :=
  totalReducedBetti_eq_of_orderFree hfin (hfin.subset h.le)
    (fun hbot ↦ h.ne_bot (le_bot_iff.mp (hbot ▸ h.le))) h.ne_bot 𝔽 (h.orderFreeReducedBetti_eq 𝔽)

/-- A finite collapse sequence on a finite precomplex preserves `totalReducedBetti`. -/
theorem CollapsesTo.totalReducedBetti_eq {ι : Type u} [LinearOrder ι]
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L)
    (hfin : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    L.totalReducedBetti 𝔽 = K.totalReducedBetti 𝔽 :=
  (CollapsesTo.property_of_elementaryCollapsesTo
    (p := fun M ↦ M.faces.Finite ∧ M.totalReducedBetti 𝔽 = K.totalReducedBetti 𝔽)
    (fun _ _ hAB ⟨hAfin, hAtot⟩ ↦
      ⟨hAfin.subset hAB.le, (hAB.totalReducedBetti_eq hAfin 𝔽).trans hAtot⟩)
    h ⟨hfin, rfl⟩).2

/-- An injective vertex relabeling of a finite precomplex preserves `totalReducedBetti`. -/
theorem totalReducedBetti_map_of_injective {ι : Type u} {κ : Type w}
    [LinearOrder ι] [LinearOrder κ] {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {f : ι → κ} (hf : Function.Injective f)
    (𝔽 : Type v) [DivisionRing 𝔽] :
    (K.map f).totalReducedBetti 𝔽 = K.totalReducedBetti 𝔽 := by
  by_cases hK : K = ⊥
  · subst hK
    have hmap_bot : (⊥ : PreAbstractSimplicialComplex ι).map f = ⊥ :=
      SetLike.ext fun _ ↦ ⟨fun h ↦ (mem_map_iff.mp h).choose_spec.1, False.elim⟩
    rw [hmap_bot, totalReducedBetti_bot, totalReducedBetti_bot]
  · have hmap_ne : K.map f ≠ ⊥ := by
      obtain ⟨v⟩ := activeVertex_nonempty_of_ne_bot hK
      intro hbot
      have hmem : ({f v.1} : Finset κ) ∈ K.map f :=
        mem_map_iff.mpr ⟨{v.1}, v.2, Finset.image_singleton f v.1⟩
      rw [hbot] at hmem
      exact hmem
    have hmap_fin : (K.map f).faces.Finite :=
      (hfin.image (Finset.image f)).subset fun _ hω ↦ by
        obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hω
        exact ⟨σ, hσ, rfl⟩
    exact totalReducedBetti_eq_of_orderFree hfin hmap_fin hK hmap_ne 𝔽
      (orderFreeReducedBetti_map_of_injective_asc K hf 𝔽)

end CollapseInvariance

/-! ### 2. Pure-hypergraph reduction and refutations on `Fin 7` -/

section FinSevenHypergraphs

private theorem eq_point_of_max_card_one {K : PreAbstractSimplicialComplex (Fin 7)}
    (hne : K ≠ ⊥) (hcard1 : ∀ σ ∈ K, σ.card ≤ 1)
    (h0 : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      K.toActiveComplex (ZMod 2) 0 = 0) :
    ∃ v : Fin 7, K = point v := by
  have _ : Nonempty K.ActiveVertex := activeVertex_nonempty_of_ne_bot hne
  obtain ⟨v₀⟩ := ‹Nonempty K.ActiveVertex›
  have hcc :=
    PaperLib.AbstractSimplicialComplex.natCard_connectedComponent_oneSkeleton_eq
      K.toActiveComplex (ZMod 2)
  rw [h0, zero_add] at hcc
  have _ : Finite K.toActiveComplex.oneSkeleton.ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype K.toActiveComplex.oneSkeleton.ConnectedComponent :=
    Fintype.ofFinite K.toActiveComplex.oneSkeleton.ConnectedComponent
  rw [Nat.card_eq_fintype_card] at hcc
  have hsub : Subsingleton K.toActiveComplex.oneSkeleton.ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp hcc.le
  have hbot_skel : K.toActiveComplex.oneSkeleton = ⊥ := by
    ext u w
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hadj
    obtain ⟨huw, hmem⟩ := oneSkeleton_adj.mp hadj
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_toActiveComplex_iff] at hmem
    have h2 : (({u, w} : Finset K.ActiveVertex).map
        ⟨Subtype.val, Subtype.val_injective⟩).card = 2 := by
      rw [Finset.card_map, Finset.card_pair huw]
    have hle := hcard1 _ hmem
    omega
  refine ⟨v₀.1, SetLike.ext fun σ ↦ ?_⟩
  rw [mem_point]
  refine ⟨fun hσ ↦ ?_, fun h ↦ h ▸ v₀.2⟩
  have hc1 : σ.card = 1 := by
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces hσ).1
    have := hcard1 σ hσ
    omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
  have hreach : K.toActiveComplex.oneSkeleton.Reachable ⟨x, hσ⟩ v₀ :=
    SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  rw [hbot_skel] at hreach
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim hadj

private def activeEmb {K : PreAbstractSimplicialComplex (Fin 7)} {σ : Finset (Fin 7)}
    (hσK : σ ∈ K) : {x : Fin 7 // x ∈ σ} ↪ K.ActiveVertex where
  toFun x := ⟨x.1, singleton_mem_of_mem hσK x.2⟩
  inj' _ _ h := Subtype.ext (congrArg (Subtype.val : K.ActiveVertex → Fin 7) h)

private theorem map_attach_activeEmb {K : PreAbstractSimplicialComplex (Fin 7)}
    {σ : Finset (Fin 7)} (hσK : σ ∈ K) :
    (σ.attach.map (activeEmb hσK)).map ⟨Subtype.val, Subtype.val_injective⟩ = σ := by
  ext y
  simp only [Finset.mem_map, Finset.mem_attach, true_and, activeEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, ⟨⟨a, ha⟩, hw⟩, rfl⟩
    exact congrArg Subtype.val hw.symm ▸ ha
  · exact fun hy ↦ ⟨⟨y, singleton_mem_of_mem hσK hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

private def liftActiveCell {K : PreAbstractSimplicialComplex (Fin 7)} {m : ℕ}
    {σ : Finset (Fin 7)} (hσK : σ ∈ K) (hσc : σ.card = m + 1) :
    K.toActiveComplex.RealizationCell m :=
  ⟨⟨σ.attach.map (activeEmb hσK), mem_toActiveComplex_iff.mpr
    ((map_attach_activeEmb hσK).symm ▸ hσK)⟩,
    by rw [Finset.card_map, Finset.card_attach, hσc]⟩

private theorem isBlockedTopFamily_of_no_free_pair {K : PreAbstractSimplicialComplex (Fin 7)}
    {d : ℕ} (hd1 : 1 ≤ d) (hmax : ∀ ω ∈ K, ω.card ≤ d + 1)
    (hex : ∃ σ₀ ∈ K, σ₀.card = d + 1)
    (hnofree : ∀ σ τ : Finset (Fin 7), ¬ IsFreePair K σ τ)
    (hacyc_d : PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      K.toActiveComplex (ZMod 2) d = 0)
    [DecidablePred (· ∈ K)] :
    IsBlockedTopFamily d
      (Finset.univ.filter (fun σ : Finset (Fin 7) ↦ σ ∈ K ∧ σ.card = d + 1)) := by
  let F := Finset.univ.filter (fun σ : Finset (Fin 7) ↦ σ ∈ K ∧ σ.card = d + 1)
  obtain ⟨σ₀, hσ₀K, hσ₀c⟩ := hex
  refine ⟨⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀K, hσ₀c⟩⟩,
    fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.2,
    fun σ hσ x hx ↦ ?_, fun C hCF hCne ↦ ?_⟩
  · obtain ⟨_, hσK, hσc⟩ := Finset.mem_filter.mp hσ
    by_contra hno
    push Not at hno
    let ρ := σ.erase x
    have hρc : ρ.card = d := by
      rw [Finset.card_erase_of_mem hx, hσc]
      omega
    have hρK : ρ ∈ K := (K.isRelLowerSet_faces hσK).2 (Finset.erase_subset x σ)
      (Finset.card_pos.mp (by omega))
    refine hnofree ρ σ ⟨hρK, hσK, Finset.erase_ssubset hx, fun ω hωK hρω ↦ ?_⟩
    have hle1 : d ≤ ω.card := hρc ▸ Finset.card_le_card hρω
    have hle2 : ω.card ≤ d + 1 := hmax ω hωK
    rcases Nat.eq_or_lt_of_le hle1 with h_eq | h_lt
    · exact Or.inl (Finset.eq_of_subset_of_card_le hρω (by omega)).symm
    · have hωF : ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hωK, by omega⟩
      exact if hωσ : ω = σ then Or.inr hωσ else False.elim (hno ω hωF hωσ hρω)
  · by_contra hall
    push Not at hall
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    let _ : DecidableEq K.ActiveVertex := LinearOrder.toDecidableEq
    let _ : Fintype K.ActiveVertex := Fintype.ofFinite K.ActiveVertex
    let _ : Fintype (K.toActiveComplex.RealizationCell (m + 1)) := Fintype.ofFinite _
    let emb : K.ActiveVertex ↪ Fin 7 := ⟨Subtype.val, Subtype.val_injective⟩
    have hcell_empty : IsEmpty (K.toActiveComplex.RealizationCell (m + 2)) := ⟨fun c ↦ by
      have hcK : c.1.1.map emb ∈ K := mem_toActiveComplex_iff.mp c.1.2
      have hcc : (c.1.1.map emb).card = m + 3 := (Finset.card_map emb).trans c.2
      have hle := hmax _ hcK
      omega⟩
    have hrange_bot :
        LinearMap.range
          (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary
            K.toActiveComplex (ZMod 2) (m + 2)) = ⊥ :=
      LinearMap.range_eq_bot.mpr (Finsupp.lhom_ext' fun c ↦ hcell_empty.elim c)
    have hker_zero : Module.finrank (ZMod 2)
        (LinearMap.ker (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary
          K.toActiveComplex (ZMod 2) (m + 1))) = 0 := by
      have hbetti :
          PaperLib.AbstractSimplicialComplex.reducedBettiNumber
            K.toActiveComplex (ZMod 2) (m + 1) = 0 := by
        rwa [← PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
      rw [PaperLib.AbstractSimplicialComplex.reducedBettiNumber_def,
        (PaperLib.AbstractSimplicialComplex.reducedSimplicialHomologyEquivQuotient
          K.toActiveComplex (ZMod 2) (m + 1)).finrank_eq,
        hrange_bot, Submodule.comap_bot, Submodule.ker_subtype] at hbetti
      rwa [(Submodule.quotEquivOfEqBot _ rfl).finrank_eq] at hbetti
    have hsub_ker :
        Subsingleton (LinearMap.ker (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary
          K.toActiveComplex (ZMod 2) (m + 1))) :=
      Module.finrank_zero_iff.mp hker_zero
    let S : Finset (K.toActiveComplex.RealizationCell (m + 1)) :=
      Finset.univ.filter (fun c ↦ c.1.1.map emb ∈ C)
    let z : PaperLib.AbstractSimplicialComplex.AugmentedChain
        K.toActiveComplex (ZMod 2) (m + 2) :=
      ∑ c ∈ S, Finsupp.single c (1 : ZMod 2)
    have hz_ne : z ≠ 0 := by
      obtain ⟨τ₀, hτ₀C⟩ := hCne
      obtain ⟨_, hτ₀K, hτ₀card⟩ := Finset.mem_filter.mp (hCF hτ₀C)
      let c₀ := liftActiveCell hτ₀K hτ₀card
      have hc₀S : c₀ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ c₀, (map_attach_activeEmb hτ₀K).symm ▸ hτ₀C⟩
      intro hz0
      have hval := congrArg (fun f : K.toActiveComplex.RealizationCell (m + 1) →₀ ZMod 2 ↦ f c₀) hz0
      simp only [z, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        hc₀S, ite_true, Finsupp.coe_zero, Pi.zero_apply, one_ne_zero] at hval
    have hneg1 : ∀ k : ℕ, (-1 : ZMod 2) ^ k = 1 := fun k ↦ by
      rw [show (-1 : ZMod 2) = 1 from rfl, one_pow]
    have hz_ker :
        z ∈ LinearMap.ker (PaperLib.AbstractSimplicialComplex.augmentedChainBoundary
          K.toActiveComplex (ZMod 2) (m + 1)) := by
      rw [LinearMap.mem_ker, PaperLib.AbstractSimplicialComplex.augmentedChainBoundary_succ]
      change TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m z = 0
      ext r
      simp only [z, map_sum, TauCeti.OrderedSimplicialChain.boundary_single, hneg1,
        one_smul, Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      let ρ : Finset (Fin 7) := r.1.1.map emb
      have hρcard : ρ.card = m + 1 := (Finset.card_map emb).trans r.2
      have hterm : ∀ c ∈ S,
          (∑ j : Fin (m + 2), if c.face j = r then (1 : ZMod 2) else 0) =
            if ρ ⊆ c.1.1.map emb then 1 else 0 := fun c _ ↦ by
        rw [if_congr Finset.map_subset_map rfl rfl]
        by_cases hrc : r.1.1 ⊆ c.1.1
        · rw [ite_eq_left hrc]
          have hsdiff : (c.1.1 \ r.1.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hrc, c.2, r.2]
            omega
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hsdiff
          obtain ⟨hv_c, _⟩ := Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)
          rw [← c.image_vertexEmbedding] at hv_c
          obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hv_c
          have hj_iff : ∀ j : Fin (m + 2), c.face j = r ↔ j = j₀ := fun j ↦
            ⟨fun hfj ↦ by
              have hval : c.1.1.erase (c.vertexEmbedding j) = r.1.1 :=
                (AbstractSimplicialComplex.RealizationCell.face_val c j).symm.trans
                  (congrArg (·.1.1) hfj)
              have hj_sdiff : c.vertexEmbedding j ∈ c.1.1 \ r.1.1 :=
                Finset.mem_sdiff.mpr ⟨c.vertexEmbedding_mem j, hval ▸ Finset.notMem_erase _ _⟩
              rw [hv_eq, Finset.mem_singleton] at hj_sdiff
              exact c.vertexEmbedding.injective hj_sdiff,
             fun h_eq ↦ by
              subst h_eq
              apply AbstractSimplicialComplex.RealizationCell.ext
              rw [AbstractSimplicialComplex.RealizationCell.face_val]
              have hcard_er : r.1.1.card ≤ (c.1.1.erase (c.vertexEmbedding j)).card := by
                rw [r.2, Finset.card_erase_of_mem (c.vertexEmbedding_mem j), c.2]
                omega
              refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) hcard_er
              obtain ⟨hw_ne, hw_c⟩ := Finset.mem_erase.mp hw
              by_contra hw_r
              have hws : w ∈ c.1.1 \ r.1.1 := Finset.mem_sdiff.mpr ⟨hw_c, hw_r⟩
              rw [hv_eq, Finset.mem_singleton] at hws
              exact hw_ne hws⟩
          simp_rw [hj_iff]
          simp
        · rw [ite_eq_right hrc]
          refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun hfj ↦ hrc ?_
          have hval : (c.face j).1.1 = r.1.1 := congrArg (·.1.1) hfj
          rw [AbstractSimplicialComplex.RealizationCell.face_val] at hval
          exact hval ▸ Finset.erase_subset _ _
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hcard_eq : (S.filter (fun c ↦ ρ ⊆ c.1.1.map emb)).card =
          (C.filter (fun σ ↦ ρ ⊆ σ)).card :=
        Finset.card_bij (fun c _ ↦ c.1.1.map emb)
          (fun _ hc ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h ↦ AbstractSimplicialComplex.RealizationCell.ext (Finset.map_inj.mp h))
          (fun σ hσ ↦ by
            obtain ⟨hσC, hρσ⟩ := Finset.mem_filter.mp hσ
            obtain ⟨_, hσK, hσcard⟩ := Finset.mem_filter.mp (hCF hσC)
            let c := liftActiveCell hσK hσcard
            have hm := map_attach_activeEmb hσK
            exact ⟨c, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hm.symm ▸ hσC⟩, hm.symm ▸ hρσ⟩, hm⟩)
      rw [Finset.sum_const, nsmul_one, hcard_eq]
      obtain ⟨q, hq⟩ := hall ρ hρcard
      rw [hq, Nat.cast_add]
      exact CharTwo.add_self_eq_zero (q : ZMod 2)
    exact hz_ne (congrArg Subtype.val (hsub_ker.elim ⟨z, hz_ker⟩ ⟨0, map_zero _⟩))

end FinSevenHypergraphs

/-! ### 3. Collapsibility of $\mathbb{Z}_2$-acyclic complexes on at most `7` vertices -/

section CollapsibleAcyclicSeven

private theorem collapsible_fin_seven_of_ncard :
    ∀ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin 7)),
      K.faces.ncard = n → K ≠ ⊥ →
      (∀ d : ℕ, PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        K.toActiveComplex (ZMod 2) d = 0) →
      K.Collapsible := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hn hne hacyc
    classical
    by_cases hfree_ex : ∃ (σ τ : Finset (Fin 7)), IsFreePair K σ τ
    · obtain ⟨σ, τ, hfree⟩ := hfree_ex
      have hstep : ElementaryCollapsesTo K (deletion K σ) :=
        ElementaryCollapsesTo.of_isFreePair hfree rfl
      have hlt : (deletion K σ).faces.ncard < n :=
        hn ▸ hstep.ncard_faces_lt (Set.toFinite K.faces)
      have hLacyc : ∀ d : ℕ,
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (deletion K σ).toActiveComplex (ZMod 2) d = 0 :=
        fun d ↦ (hstep.orderFreeReducedBetti_eq (ZMod 2) d).trans (hacyc d)
      exact Collapsible.of_elementaryCollapsesTo hstep
        (ih _ hlt (deletion K σ) rfl hstep.ne_bot hLacyc)
    · push Not at hfree_ex
      let S_faces := (Set.toFinite K.faces).toFinset
      have hS_ne : S_faces.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hne (SetLike.ext fun ω ↦ ⟨fun hω ↦ ?_, False.elim⟩)
        exact Finset.notMem_empty ω (hemp ▸ (Set.toFinite K.faces).mem_toFinset.mpr hω)
      obtain ⟨σ₀, hσ₀S, hsup⟩ := Finset.exists_mem_eq_sup S_faces hS_ne Finset.card
      have hσ₀K : σ₀ ∈ K := (Set.toFinite K.faces).mem_toFinset.mp hσ₀S
      let k := S_faces.sup Finset.card
      have hk_eq : k = σ₀.card := hsup
      have hk1 : 1 ≤ k := hk_eq ▸ Finset.card_pos.mpr (K.isRelLowerSet_faces hσ₀K).1
      have hk7 : k ≤ 7 := hk_eq ▸ (Finset.card_le_univ σ₀).trans (Fintype.card_fin 7).le
      have hmax : ∀ ω ∈ K, ω.card ≤ k := fun ω hω ↦
        Finset.le_sup (f := Finset.card) ((Set.toFinite K.faces).mem_toFinset.mpr hω)
      by_cases hk_one : k = 1
      · obtain ⟨v, rfl⟩ := eq_point_of_max_card_one hne (hk_one ▸ hmax) (hacyc 0)
        exact Collapsible.point v
      · let d := k - 1
        have hd1 : 1 ≤ d := by omega
        have hdk : d + 1 = k := by omega
        have hblk := isBlockedTopFamily_of_no_free_pair hd1 (hdk.symm ▸ hmax)
          ⟨σ₀, hσ₀K, hk_eq.symm.trans hdk.symm⟩ hfree_ex (hacyc d)
        rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
          hd | hd | hd | hd | hd | hd
        · exact False.elim (not_isBlockedTopFamily_one (hd ▸ hblk))
        · exact False.elim (not_isBlockedTopFamily_two (hd ▸ hblk))
        · exact False.elim (not_isBlockedTopFamily_three (hd ▸ hblk))
        · exact False.elim (not_isBlockedTopFamily_four (hd ▸ hblk))
        · exact False.elim
            (not_isBlockedTopFamily_of_card_eq_add_two (Fintype.card_fin 7) (hd ▸ hblk))
        · exact False.elim
            (not_isBlockedTopFamily_of_card_le_succ (Fintype.card_fin 7).le (hd ▸ hblk))

/-- Every nonempty simplicial precomplex on a finite vertex type of cardinality at most `7` whose
order-free reduced $\mathbb{Z}_2$-Betti numbers all vanish is simplicially collapsible. -/
theorem collapsible_of_orderFreeReducedBetti_zmod2_eq_zero_of_card_le_seven
    {β : Type*} [Fintype β] {K : PreAbstractSimplicialComplex β}
    (hcard : Fintype.card β ≤ 7) (hne : K ≠ ⊥)
    (hacyc : ∀ d : ℕ, PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      K.toActiveComplex (ZMod 2) d = 0) :
    K.Collapsible := by
  let f : β → Fin 7 := Fin.castLE hcard ∘ Fintype.equivFin β
  have hf : Function.Injective f :=
    (Fin.castLE_injective hcard).comp (Fintype.equivFin β).injective
  have hmap_ne : K.map f ≠ ⊥ := by
    obtain ⟨v⟩ := activeVertex_nonempty_of_ne_bot hne
    intro hbot
    have hmem : ({f v.1} : Finset (Fin 7)) ∈ K.map f :=
      mem_map_iff.mpr ⟨{v.1}, v.2, Finset.image_singleton f v.1⟩
    rw [hbot] at hmem
    exact hmem
  have hmap_acyc : ∀ d : ℕ,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (K.map f).toActiveComplex (ZMod 2) d = 0 :=
    fun d ↦ (orderFreeReducedBetti_map_of_injective_asc K hf (ZMod 2) d).trans (hacyc d)
  exact (Collapsible.map_iff_of_injective f hf).mp
    (collapsible_fin_seven_of_ncard _ (K.map f) rfl hmap_ne hmap_acyc)

/-- Every nonempty induced restriction `K.induceOn S` to a finite vertex set `S` with `S.ncard ≤ 7`
whose order-free reduced $\mathbb{Z}_2$-Betti numbers all vanish is simplicially collapsible. -/
theorem collapsible_restrict_of_orderFreeReducedBetti_zmod2_eq_zero_of_ncard_le_seven
    {α : Type*} {K : PreAbstractSimplicialComplex α} {S : Set α}
    (hSfin : S.Finite) (hcard : S.ncard ≤ 7) (hne : K.induceOn S ≠ ⊥)
    (hacyc : ∀ d : ℕ, PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      (K.induceOn S).toActiveComplex (ZMod 2) d = 0) :
    (K.induceOn S).Collapsible := by
  classical
  let _ : Fintype ↥S := hSfin.fintype
  have hcardS : Fintype.card ↥S ≤ 7 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard
  let KS : PreAbstractSimplicialComplex ↥S :=
    { faces := {σ | σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K}
      isRelLowerSet_faces := fun {σ} hσ ↦
        ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces hσ).1,
          fun {τ} hτσ hτne ↦ (K.isRelLowerSet_faces hσ).2
            (Finset.map_subset_map.mpr hτσ) (Finset.map_nonempty.mpr hτne)⟩ }
  have hmap_eq : KS.map Subtype.val = K.induceOn S := by
    refine SetLike.ext fun ω ↦ ?_
    rw [mem_map_iff, mem_induceOn_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      have hval : σ.image Subtype.val = σ.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        rw [Finset.map_eq_image]
        rfl
      have hσK : σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K := hσ
      exact ⟨hval ▸ hσK, fun x hx ↦ by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.2⟩
    · rintro ⟨hωK, hωS⟩
      let embS : {x : α // x ∈ ω} ↪ ↥S :=
        ⟨fun x ↦ ⟨x.1, hωS x.2⟩,
          fun _ _ h1 ↦ Subtype.ext (congrArg (Subtype.val : ↥S → α) h1)⟩
      let σ : Finset ↥S := ω.attach.map embS
      have himg : σ.image Subtype.val = ω := by
        ext z
        simp only [σ, embS, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨w, ⟨⟨a, ha⟩, hw⟩, rfl⟩
          exact congrArg Subtype.val hw.symm ▸ ha
        · exact fun hz ↦ ⟨⟨z, hωS hz⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      have hmap : σ.map ⟨Subtype.val, Subtype.val_injective⟩ = ω := by
        rw [Finset.map_eq_image]
        exact himg
      have hσKS : σ ∈ KS := by
        change σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K
        rwa [hmap]
      exact ⟨σ, hσKS, himg⟩
  have hKS_ne : KS ≠ ⊥ := fun hbot ↦ hne (by
    rw [← hmap_eq, hbot]
    exact SetLike.ext fun _ ↦ ⟨fun h ↦ (mem_map_iff.mp h).choose_spec.1, False.elim⟩)
  have hKS_acyc : ∀ d : ℕ,
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        KS.toActiveComplex (ZMod 2) d = 0 := fun d ↦ by
    rw [← orderFreeReducedBetti_map_of_injective_asc KS Subtype.val_injective (ZMod 2) d, hmap_eq]
    exact hacyc d
  exact hmap_eq ▸
    (collapsible_of_orderFreeReducedBetti_zmod2_eq_zero_of_card_le_seven
      hcardS hKS_ne hKS_acyc).map Subtype.val Subtype.val_injective

/-- Bagchi–Datta Lemma 3.6: every nonempty simplicial precomplex on a finite linearly ordered
vertex type of cardinality at most `7` with `K.totalReducedBetti (ZMod 2) = 0` is simplicially
collapsible. -/
theorem collapsible_of_totalReducedBetti_zmod2_eq_zero_of_card_le_seven
    {β : Type*} [LinearOrder β] [Fintype β] {K : PreAbstractSimplicialComplex β}
    (hcard : Fintype.card β ≤ 7) (hne : K ≠ ⊥)
    (hacyc : K.totalReducedBetti (ZMod 2) = 0) :
    K.Collapsible :=
  collapsible_of_orderFreeReducedBetti_zmod2_eq_zero_of_card_le_seven hcard hne
    ((totalReducedBetti_eq_zero_iff_orderFreeReducedBetti
      (Set.toFinite K.faces) (ZMod 2)).mp hacyc).2

/-- Induced-restriction form of Bagchi–Datta Lemma 3.6: for any finite subset `S` of a linearly
ordered vertex type with `S.ncard ≤ 7`, if `K.induceOn S ≠ ⊥` and
`(K.induceOn S).totalReducedBetti (ZMod 2) = 0`, then `K.induceOn S` is simplicially collapsible. -/
theorem collapsible_restrict_of_totalReducedBetti_zmod2_eq_zero_of_ncard_le_seven
    {α : Type*} [LinearOrder α] {K : PreAbstractSimplicialComplex α} {S : Set α}
    (hSfin : S.Finite) (hcard : S.ncard ≤ 7) (hne : K.induceOn S ≠ ⊥)
    (hacyc : (K.induceOn S).totalReducedBetti (ZMod 2) = 0) :
    (K.induceOn S).Collapsible := by
  have hfin_faces : (K.induceOn S).faces.Finite :=
    (Finset.finite_toSet hSfin.toFinset.powerset).subset fun σ hσ ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun x hx ↦
        hSfin.mem_toFinset.mpr ((mem_induceOn_iff.mp hσ).2 hx))
  exact collapsible_restrict_of_orderFreeReducedBetti_zmod2_eq_zero_of_ncard_le_seven
    hSfin hcard hne
    ((totalReducedBetti_eq_zero_iff_orderFreeReducedBetti hfin_faces (ZMod 2)).mp hacyc).2

end CollapsibleAcyclicSeven

/-! ### 4. Concrete `7`-vertex `2`-complex witness -/

/-- A non-cone `2`-dimensional simplicial precomplex on `Fin 7` spanning all `7` vertices, formed
by gluing two `3`-triangle fans along the shared triangle `{0, 3, 4}`. -/
def sevenVertexTwoFan : PreAbstractSimplicialComplex (Fin 7) :=
  (simplex {0, 1, 2} ⊔ simplex {0, 2, 3} ⊔ simplex {0, 3, 4}) ⊔
    (simplex {0, 3, 4} ⊔ simplex {3, 4, 5} ⊔ simplex {4, 5, 6})

/-- Definitional equation for `PreAbstractSimplicialComplex.sevenVertexTwoFan`. -/
theorem sevenVertexTwoFan_def :
    sevenVertexTwoFan =
      (simplex {0, 1, 2} ⊔ simplex {0, 2, 3} ⊔ simplex {0, 3, 4}) ⊔
        (simplex {0, 3, 4} ⊔ simplex {3, 4, 5} ⊔ simplex {4, 5, 6}) :=
  rfl

/-- `sevenVertexTwoFan` is nonempty (`≠ ⊥`). -/
@[simp]
theorem sevenVertexTwoFan_ne_bot : sevenVertexTwoFan ≠ ⊥ := by
  intro hbot
  have hmem : ({0} : Finset (Fin 7)) ∈ sevenVertexTwoFan :=
    (mem_sup).mpr (Or.inl ((mem_sup).mpr (Or.inl ((mem_sup).mpr
      (Or.inl (mem_simplex.mpr ⟨Finset.singleton_nonempty 0, by decide⟩))))))
  rw [hbot] at hmem
  exact hmem

/-- `sevenVertexTwoFan` is not a cone from any apex in `Fin 7`. -/
theorem not_isCone_sevenVertexTwoFan (v : Fin 7) : ¬ IsCone sevenVertexTwoFan v := by
  intro hcone
  have ht1 : ({0, 1, 2} : Finset (Fin 7)) ∈ sevenVertexTwoFan :=
    (mem_sup).mpr (Or.inl ((mem_sup).mpr (Or.inl ((mem_sup).mpr
      (Or.inl (mem_simplex.mpr ⟨by decide, Finset.Subset.rfl⟩))))))
  have ht2 : ({4, 5, 6} : Finset (Fin 7)) ∈ sevenVertexTwoFan :=
    (mem_sup).mpr (Or.inr ((mem_sup).mpr (Or.inr (mem_simplex.mpr ⟨by decide, Finset.Subset.rfl⟩))))
  have hm1 := hcone.insert_mem ht1
  have hm2 := hcone.insert_mem ht2
  rw [sevenVertexTwoFan_def] at hm1 hm2
  simp only [mem_sup, mem_simplex] at hm1 hm2
  clear hcone ht1 ht2
  revert v hm1 hm2
  decide

private theorem isCone_sup_three {a b c : Finset (Fin 7)} {v : Fin 7}
    (ha : v ∈ a) (hb : v ∈ b) (hc : v ∈ c) :
    IsCone (simplex a ⊔ simplex b ⊔ simplex c) v := by
  refine ⟨(mem_sup).mpr (Or.inl ((mem_sup).mpr (Or.inl
      (mem_simplex.mpr ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr ha⟩)))),
    fun σ hσ ↦ ?_⟩
  simp only [mem_sup, mem_simplex] at hσ ⊢
  rcases hσ with ((⟨_, hs⟩ | ⟨_, hs⟩) | ⟨_, hs⟩)
  · exact Or.inl (Or.inl ⟨Finset.insert_nonempty _ _, Finset.insert_subset ha hs⟩)
  · exact Or.inl (Or.inr ⟨Finset.insert_nonempty _ _, Finset.insert_subset hb hs⟩)
  · exact Or.inr ⟨Finset.insert_nonempty _ _, Finset.insert_subset hc hs⟩

/-- The total reduced $\mathbb{Z}_2$-Betti number of `sevenVertexTwoFan` vanishes. -/
@[simp]
theorem totalReducedBetti_sevenVertexTwoFan_zmod2 :
    sevenVertexTwoFan.totalReducedBetti (ZMod 2) = 0 := by
  let A : PreAbstractSimplicialComplex (Fin 7) :=
    simplex {0, 1, 2} ⊔ simplex {0, 2, 3} ⊔ simplex {0, 3, 4}
  let B : PreAbstractSimplicialComplex (Fin 7) :=
    simplex {0, 3, 4} ⊔ simplex {3, 4, 5} ⊔ simplex {4, 5, 6}
  have hA : IsCone A 0 := isCone_sup_three (by decide) (by decide) (by decide)
  have hB : IsCone B 4 := isCone_sup_three (by decide) (by decide) (by decide)
  have hinter : A ⊓ B = simplex ({0, 3, 4} : Finset (Fin 7)) := by
    refine le_antisymm (fun σ hσ ↦ ?_) (le_inf le_sup_right (le_sup_left.trans le_sup_left))
    obtain ⟨hσA, hσB⟩ := (mem_inf).mp hσ
    have hne : σ.Nonempty := (A.isRelLowerSet_faces hσA).1
    have hsub1 : σ ⊆ {0, 1, 2, 3, 4} := by
      simp only [A, mem_sup, mem_simplex] at hσA
      exact hσA.elim (fun h1 ↦ h1.elim (fun h2 ↦ h2.2.trans (by decide))
        (fun h2 ↦ h2.2.trans (by decide))) (fun h2 ↦ h2.2.trans (by decide))
    have hsub2 : σ ⊆ {0, 3, 4, 5, 6} := by
      simp only [B, mem_sup, mem_simplex] at hσB
      exact hσB.elim (fun h1 ↦ h1.elim (fun h2 ↦ h2.2.trans (by decide))
        (fun h2 ↦ h2.2.trans (by decide))) (fun h2 ↦ h2.2.trans (by decide))
    have h034 : ∀ x : Fin 7, x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 7)) →
        x ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)) → x ∈ ({0, 3, 4} : Finset (Fin 7)) := by decide
    exact mem_simplex.mpr ⟨hne, fun x hx ↦ h034 x (hsub1 hx) (hsub2 hx)⟩
  have hAB : IsCone (A ⊓ B) 0 := hinter ▸ isCone_simplex (by decide)
  rw [totalReducedBetti_eq_zero_iff_orderFreeReducedBetti (Set.toFinite _)]
  refine ⟨sevenVertexTwoFan_ne_bot, fun d ↦ ?_⟩
  rw [sevenVertexTwoFan_def]
  change PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
    (A ⊔ B).toActiveComplex (ZMod 2) d = 0
  rw [← mayerVietoris_orderFreeReducedBetti_eq_of_acyclic_left A B (ZMod 2) hA hAB d]
  exact PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_cone
    B.toActiveComplex (ZMod 2) (mem_toActiveComplex_insert_of_isCone hB _) d

/-- Concrete benchmark witness: `sevenVertexTwoFan` is simplicially collapsible despite not being a
cone from any vertex. -/
theorem collapsible_sevenVertexTwoFan : sevenVertexTwoFan.Collapsible :=
  collapsible_of_totalReducedBetti_zmod2_eq_zero_of_card_le_seven
    (Fintype.card_fin 7).le sevenVertexTwoFan_ne_bot totalReducedBetti_sevenVertexTwoFan_zmod2

end PreAbstractSimplicialComplex

end
