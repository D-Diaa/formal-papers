module

public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NonEvasive
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold

/-!
# Barycentric Vertex-Set Neighborhoods, Cone-Link Evaporation, and Boundary Partitions

Vertex-set neighborhoods `barycentricNhds K S` inside the first barycentric subdivision
`barycentricSubdivision K` of a simplicial precomplex `K`: cone-link vertex evaporation in
increasing order of face cardinality (establishing both inheritance of non-evasiveness from
`barycentricSubdivision (K.induceOn S)` and invariance of order-free, degreewise, and total reduced
Betti numbers), complementary vertex-set partitions `barycentricNhds K S ⊔ barycentricNhds K Sᶜ`,
preservation of purity and weak/closed-weak pseudomanifolds under barycentric subdivision, the
common pseudomanifold boundary identity `barycentricNhds K S ⊓ barycentricNhds K Sᶜ =
∂_k (barycentricNhds K S) = ∂_k (barycentricNhds K Sᶜ)` on closed weak `k`-pseudomanifold
subdivisions (`1 ≤ k`), and one-vertex insertion decompositions along vertex links.

## Main declarations

- `barycentricNhds`, `barycentricNhds_def`, `mem_barycentricNhds_iff`, `barycentricNhds_le`,
  `barycentricNhds_mono`, `derivedSubcomplex_restrict_le_barycentricNhds`, `barycentricNhds_empty`,
  `barycentricNhds_univ`, `barycentricNhds_eq_bot_iff`.
- `nonEvasive_barycentricNhds_of_nonEvasive_barycentricSubdivision_restrict`,
  `nonEvasive_barycentricNhds_coe_of_mem`, `orderFreeReducedBetti_barycentricNhds_eq`,
  `reducedBettiNumber_barycentricNhds_eq`, `totalReducedBetti_barycentricNhds_eq`.
- `barycentricNhds_sup_compl`, `IsPure.barycentricNhds`, `isPure_barycentricSubdivision_iff`,
  `disjoint_facets_barycentricNhds_compl`, `IsWeakPseudomanifold.barycentricSubdivision_of_one_le`,
  `IsClosedWeakPseudomanifold.barycentricSubdivision_of_one_le`,
  `IsWeakPseudomanifold.barycentricNhds`,
  `barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_left`,
  `barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_right`,
  `pseudomanifoldBoundary_barycentricNhds_compl`,
  `barycentricNhds_inf_compl_eq_pseudomanifoldBoundary`.
- `barycentricNhds_insert`, `barycentricNhds_inf_closedStar_singleton_eq_inf_link`,
  `barycentricNhds_inf_closedStar_singleton_le_link`, `insertVertexFace`, `insertVertexFace_coe`,
  `injective_insertVertexFace`, `map_insertVertexFace_barycentricNhds_link`,
  `nonEvasive_barycentricNhds_fin3_witness`.
-/

@[expose] public section

open Finset
open TauCeti.SetLike (Face)
open TauCeti.PreAbstractSimplicialComplex
  (barycentricSubdivision mem_barycentricSubdivision_iff'
    pair_mem_barycentricSubdivision_iff subset_or_subset_of_mem_barycentricSubdivision)

universe u v

namespace PreAbstractSimplicialComplex

/-! ### 1. Barycentric vertex-set neighborhoods, cone-link evaporation, and Betti invariance -/

section BarycentricNhds

/-- The **barycentric vertex-set neighborhood** `barycentricNhds K S` of `S : Set ι` in `K`: the
induced subcomplex of `barycentricSubdivision K` on all faces `σ ∈ K` meeting `S`. -/
noncomputable def barycentricNhds {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    (S : Set ι) : PreAbstractSimplicialComplex (Face K) :=
  ((barycentricSubdivision K).toPreAbstractSimplicialComplex).induceOn
    {σ | ((σ.1 : Set ι) ∩ S).Nonempty}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.barycentricNhds`. -/
theorem barycentricNhds_def {ι : Type*} (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    barycentricNhds K S =
      ((barycentricSubdivision K).toPreAbstractSimplicialComplex).induceOn
        {σ | ((σ.1 : Set ι) ∩ S).Nonempty} :=
  rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.barycentricNhds`. -/
@[simp, grind =]
theorem mem_barycentricNhds_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {S : Set ι}
    {ρ : Finset (Face K)} :
    ρ ∈ barycentricNhds K S ↔
      ρ ∈ barycentricSubdivision K ∧ ∀ σ ∈ ρ, ((σ.1 : Set ι) ∩ S).Nonempty := by
  rw [barycentricNhds_def, mem_induceOn_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  exact and_congr_right fun _ ↦ Iff.rfl

/-- `barycentricNhds K S` is a subcomplex of `barycentricSubdivision K`. -/
theorem barycentricNhds_le {ι : Type*} (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    barycentricNhds K S ≤ (barycentricSubdivision K).toPreAbstractSimplicialComplex :=
  fun _ h ↦ (mem_barycentricNhds_iff.mp h).1

/-- `barycentricNhds K` is monotone in the vertex subset `S`. -/
theorem barycentricNhds_mono {ι : Type*} {K : PreAbstractSimplicialComplex ι} {S T : Set ι}
    (hST : S ⊆ T) : barycentricNhds K S ≤ barycentricNhds K T := by
  intro ρ hρ
  obtain ⟨hρsd, hρS⟩ := mem_barycentricNhds_iff.mp hρ
  exact mem_barycentricNhds_iff.mpr
    ⟨hρsd, fun σ hσ ↦ (hρS σ hσ).mono (Set.inter_subset_inter_right _ hST)⟩

/-- `derivedSubcomplex (K.induceOn S) K` is contained in `barycentricNhds K S`. -/
theorem derivedSubcomplex_restrict_le_barycentricNhds {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    derivedSubcomplex (K.induceOn S) K ≤ barycentricNhds K S := by
  intro ρ hρ
  obtain ⟨hρsd, hρres⟩ := mem_derivedSubcomplex_iff.mp hρ
  refine mem_barycentricNhds_iff.mpr ⟨hρsd, fun σ hσ ↦ ?_⟩
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces σ.2).1
  exact ⟨x, hx, (mem_induceOn_iff.mp (hρres σ hσ)).2 hx⟩

/-- The barycentric neighborhood of the empty vertex set is `⊥`. -/
@[simp]
theorem barycentricNhds_empty {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    barycentricNhds K ∅ = ⊥ := by
  refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨hρsd, hρS⟩ := mem_barycentricNhds_iff.mp hρ
  obtain ⟨σ, hσ⟩ := (mem_barycentricSubdivision_iff'.mp hρsd).1
  obtain ⟨_, hx⟩ := hρS σ hσ
  exact hx.2

/-- The barycentric neighborhood of `Set.univ` is the entire barycentric subdivision. -/
@[simp]
theorem barycentricNhds_univ {ι : Type*} (K : PreAbstractSimplicialComplex ι) :
    barycentricNhds K Set.univ = (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
  refine le_antisymm (barycentricNhds_le K Set.univ) fun ρ hρ ↦ ?_
  refine mem_barycentricNhds_iff.mpr ⟨hρ, fun σ _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces σ.2).1
  exact ⟨x, hx, trivial⟩

/-- `barycentricNhds K S = ⊥` if and only if `K.induceOn S = ⊥`. -/
@[simp]
theorem barycentricNhds_eq_bot_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {S : Set ι} :
    barycentricNhds K S = ⊥ ↔ K.induceOn S = ⊥ := by
  rw [restrict_eq_bot_iff]
  constructor
  · intro hbot
    rw [Set.disjoint_left]
    intro v hvK hvS
    have hmem : ({⟨{v}, mem_vertices.mp hvK⟩} : Finset (Face K)) ∈ barycentricNhds K S := by
      rw [mem_barycentricNhds_iff]
      refine ⟨(barycentricSubdivision K).singleton_mem _, fun σ hσ ↦ ?_⟩
      rw [Finset.mem_singleton.mp hσ]
      exact ⟨v, Finset.mem_singleton_self v, hvS⟩
    rw [hbot] at hmem
    exact hmem
  · intro hdisj
    refine eq_bot_iff.mpr fun ρ hρ ↦ ?_
    obtain ⟨hρsd, hρS⟩ := mem_barycentricNhds_iff.mp hρ
    obtain ⟨σ, hσ⟩ := (mem_barycentricSubdivision_iff'.mp hρsd).1
    obtain ⟨x, hxσ, hxS⟩ := hρS σ hσ
    exact Set.disjoint_left.mp hdisj (mem_vertices.mpr (singleton_mem_of_mem σ.2 hxσ)) hxS

private lemma deletion_restrict_singleton {α : Type*}
    (M : PreAbstractSimplicialComplex α) (W : Set α) (x : α) :
    deletion (M.induceOn W) {x} = M.induceOn (W \ {x}) := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_deletion, mem_induceOn_iff, mem_induceOn_iff, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨hρM, hρW⟩, hxρ⟩
    exact ⟨hρM, fun y hy ↦ ⟨hρW hy, fun hyx ↦ hxρ (hyx ▸ hy)⟩⟩
  · rintro ⟨hρM, hρW⟩
    exact ⟨⟨hρM, fun y hy ↦ (hρW hy).1⟩, fun hxρ ↦ (hρW hxρ).2 rfl⟩

private lemma restrict_barycentricSubdivision_der {ι : Type*}
    (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    ((barycentricSubdivision K).toPreAbstractSimplicialComplex).induceOn
        {σ : Face K | (σ.1 : Set ι) ⊆ S} =
      derivedSubcomplex (K.induceOn S) K := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_induceOn_iff, mem_derivedSubcomplex_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h σ hσ ↦ mem_induceOn_iff.mpr ⟨σ.2, h hσ⟩,
    fun h σ hσ ↦ (mem_induceOn_iff.mp (h σ hσ)).2⟩

private lemma map_barycentricSubdivision_restrict_eq_derivedSubcomplex {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    ((barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex).map
        (fun σ : Face (K.induceOn S) ↦ (⟨σ.1, K.induceOn_le S σ.2⟩ : Face K)) =
      derivedSubcomplex (K.induceOn S) K := by
  let j : Face (K.induceOn S) → Face K := fun σ ↦ ⟨σ.1, K.induceOn_le S σ.2⟩
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_map_iff, mem_derivedSubcomplex_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hτne, hτchain⟩ := mem_barycentricSubdivision_iff'.mp hτ
    refine ⟨mem_barycentricSubdivision_iff'.mpr ⟨hτne.image j, fun a ha b hb ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact hτchain x hx y hy
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hσ
      exact x.2
  · rintro ⟨hρsd, hρres⟩
    obtain ⟨hρne, hchain⟩ := mem_barycentricSubdivision_iff'.mp hρsd
    let τ : Finset (Face (K.induceOn S)) := ρ.attach.image fun σ ↦ ⟨σ.1.1, hρres σ.1 σ.2⟩
    refine ⟨τ, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_barycentricSubdivision_iff']
      refine ⟨hρne.attach.image _, fun x hx y hy ↦ ?_⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      exact hchain u.1 u.2 w.1 w.2
    · rw [Finset.image_image]
      have hfn : (j ∘ fun σ : {s // s ∈ ρ} ↦
          (⟨σ.1.1, hρres σ.1 σ.2⟩ : Face (K.induceOn S))) = Subtype.val := rfl
      rw [hfn, Finset.attach_image_val]

private lemma isCone_link_evaporate_step {ι : Type*} [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (S : Set ι) {W : Set (Face K)}
    (hWder : {σ : Face K | (σ.1 : Set ι) ⊆ S} ⊆ W)
    (hWnhds : W ⊆ {σ : Face K | ((σ.1 : Set ι) ∩ S).Nonempty})
    {τ : Face K} (hτW : τ ∈ W) (hτnot : ¬ (τ.1 : Set ι) ⊆ S)
    (hτmin : ∀ σ ∈ W, σ.1.card < τ.1.card → (σ.1 : Set ι) ⊆ S) :
    ∃ τ₀ : Face K,
      (link (((barycentricSubdivision K).toPreAbstractSimplicialComplex).induceOn W) {τ}).IsCone
        τ₀ := by
  classical
  obtain ⟨x, hxτ, hxS⟩ := hWnhds hτW
  have hflt_ne : (τ.1.filter (· ∈ S)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxτ, hxS⟩⟩
  have hflt_sub : τ.1.filter (· ∈ S) ⊆ τ.1 := Finset.filter_subset _ _
  have hflt_K : τ.1.filter (· ∈ S) ∈ K := (K.isRelLowerSet_faces τ.2).2 hflt_sub hflt_ne
  let τ₀ : Face K := ⟨τ.1.filter (· ∈ S), hflt_K⟩
  have hτ₀_der : (τ₀.1 : Set ι) ⊆ S := fun y hy ↦ (Finset.mem_filter.mp hy).2
  have hτ₀_W : τ₀ ∈ W := hWder hτ₀_der
  have hτ₀_ne_τ : τ₀ ≠ τ := fun heq ↦ hτnot (heq ▸ hτ₀_der)
  refine ⟨τ₀, ?_, ?_⟩
  · refine mem_link_nonempty.mpr
      ⟨Finset.singleton_nonempty τ₀, Finset.disjoint_singleton.mpr hτ₀_ne_τ, ?_⟩
    rw [mem_induceOn_iff, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      Finset.singleton_union, pair_mem_barycentricSubdivision_iff]
    refine ⟨Or.inl hflt_sub, fun σ hσ ↦ ?_⟩
    rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · exact hτ₀_W
    · rw [Finset.mem_singleton.mp hσ']
      exact hτW
  · intro ρ hρ
    obtain ⟨_, hdis, hρτ⟩ := mem_link_nonempty.mp hρ
    obtain ⟨hρτ_sd, hρτ_W⟩ := mem_induceOn_iff.mp hρτ
    have hchain := (mem_barycentricSubdivision_iff'.mp hρτ_sd).2
    refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty τ₀ ρ,
      Finset.disjoint_insert_left.mpr ⟨Finset.mem_singleton.not.mpr hτ₀_ne_τ, hdis⟩, ?_⟩
    rw [Finset.insert_union, mem_induceOn_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_barycentricSubdivision_iff']
    refine ⟨⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · have hcmp_τ₀ : ∀ σ ∈ ρ ∪ {τ}, σ.1 ⊆ τ₀.1 ∨ τ₀.1 ⊆ σ.1 := by
        intro σ hσ
        rcases Finset.mem_union.mp hσ with hσρ | hστ
        · have hσ_ne_τ : σ ≠ τ := fun heq ↦
            Finset.disjoint_singleton_right.mp hdis (heq ▸ hσρ)
          rcases hchain σ hσ τ (Finset.mem_union_right ρ (Finset.mem_singleton_self τ)) with
            hle | hge
          · have hss : σ.1 ⊂ τ.1 :=
              Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun heq ↦ hσ_ne_τ (Subtype.ext heq)⟩
            have hσS : (σ.1 : Set ι) ⊆ S := hτmin σ (hρτ_W hσ) (Finset.card_lt_card hss)
            exact Or.inl fun z hz ↦ Finset.mem_filter.mpr ⟨hle hz, hσS hz⟩
          · exact Or.inr (hflt_sub.trans hge)
        · rw [Finset.mem_singleton.mp hστ]
          exact Or.inr hflt_sub
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl Subset.rfl
        · exact (hcmp_τ₀ b hb').symm
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hcmp_τ₀ a ha'
        · exact hchain a ha' b hb'
    · rcases Finset.mem_insert.mp hσ with rfl | hσ'
      · exact hτ₀_W
      · exact hρτ_W hσ'

private lemma barycentricNhds_evaporate_induction {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) (S : Set ι)
    {P : PreAbstractSimplicialComplex (Face K) → Prop}
    (hbase : P (derivedSubcomplex (K.induceOn S) K))
    (hstep : ∀ (M : PreAbstractSimplicialComplex (Face K)) (τ τ₀ : Face K),
      ({τ} : Finset (Face K)) ∈ M →
      (link M {τ}).IsCone τ₀ →
      M.faces.Finite →
      P (deletion M {τ}) → P M) :
    P (barycentricNhds K S) := by
  classical
  let sdK := (barycentricSubdivision K).toPreAbstractSimplicialComplex
  let Vder : Set (Face K) := {σ | (σ.1 : Set ι) ⊆ S}
  let Vnhds : Set (Face K) := {σ | ((σ.1 : Set ι) ∩ S).Nonempty}
  have _ : Finite (Face K) := hfin.to_subtype
  have hsd_fin : sdK.faces.Finite := finite_faces_barycentricSubdivision_of_finite hfin
  suffices hind : ∀ n : ℕ, ∀ W : Set (Face K),
      Vder ⊆ W → W ⊆ Vnhds → (W \ Vder).ncard = n → P (sdK.induceOn W) by
    exact hind (Vnhds \ Vder).ncard Vnhds
      (fun σ hσ ↦ by
        obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces σ.2).1
        exact ⟨x, hx, hσ hx⟩)
      Set.Subset.rfl rfl
  intro n
  induction n with
  | zero =>
    intro W hWder _ hncard
    have hdiff_empty : W \ Vder = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hncard
    have hWeq : W = Vder := Set.Subset.antisymm (Set.sdiff_eq_empty.mp hdiff_empty) hWder
    rw [hWeq, restrict_barycentricSubdivision_der K S]
    exact hbase
  | succ m ih =>
    intro W hWder hWnhds hncard
    let D := (Set.toFinite (W \ Vder)).toFinset
    have hDne : D.Nonempty :=
      (Set.Finite.toFinset_nonempty _).mpr (Set.nonempty_of_ncard_ne_zero (by omega))
    obtain ⟨τ, hτD, hτminD⟩ := D.exists_min_image (fun σ : Face K ↦ σ.1.card) hDne
    have hτ_mem : τ ∈ W \ Vder := (Set.Finite.mem_toFinset _).mp hτD
    have hτmin : ∀ σ ∈ W, σ.1.card < τ.1.card → (σ.1 : Set ι) ⊆ S := by
      intro σ hσW hlt
      by_contra hσnot
      exact not_le_of_gt hlt (hτminD σ ((Set.Finite.mem_toFinset _).mpr ⟨hσW, hσnot⟩))
    obtain ⟨τ₀, hcone⟩ :=
      isCone_link_evaporate_step K S hWder hWnhds hτ_mem.1 hτ_mem.2 hτmin
    have hτ_in_M : ({τ} : Finset (Face K)) ∈ sdK.induceOn W :=
      mem_induceOn_iff.mpr ⟨(barycentricSubdivision K).singleton_mem τ,
        fun _ h ↦ (Finset.mem_singleton.mp h) ▸ hτ_mem.1⟩
    have hW'_der : Vder ⊆ W \ {τ} := fun σ hσ ↦ ⟨hWder hσ, fun heq ↦ hτ_mem.2 (heq ▸ hσ)⟩
    have hW'_nhds : W \ {τ} ⊆ Vnhds := Set.sdiff_subset.trans hWnhds
    have hW'_diff : (W \ {τ}) \ Vder = (W \ Vder) \ {τ} := by
      ext σ
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    have hW'_ncard : ((W \ {τ}) \ Vder).ncard = m := by
      rw [hW'_diff, Set.ncard_sdiff_singleton_of_mem hτ_mem, hncard]
      rfl
    refine hstep (sdK.induceOn W) τ τ₀ hτ_in_M hcone (hsd_fin.subset (sdK.induceOn_le W)) ?_
    rw [deletion_restrict_singleton sdK W τ]
    exact ih (W \ {τ}) hW'_der hW'_nhds hW'_ncard

/-- **Cone-link evaporation preserves non-evasiveness**: for any finite-face precomplex `K` and
`S : Set ι`, if `barycentricSubdivision (K.induceOn S)` is non-evasive, then `barycentricNhds K S`
is non-evasive. -/
theorem nonEvasive_barycentricNhds_of_nonEvasive_barycentricSubdivision_restrict
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {S : Set ι}
    (hfin : K.faces.Finite)
    (hS : (barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex.NonEvasive) :
    (barycentricNhds K S).NonEvasive := by
  have hder : (derivedSubcomplex (K.induceOn S) K).NonEvasive := by
    rw [← map_barycentricSubdivision_restrict_eq_derivedSubcomplex K S]
    exact hS.map fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  exact barycentricNhds_evaporate_induction hfin S hder
    fun M τ _ hτM hcone hMfin hdel ↦
      .step τ hτM (NonEvasive.of_isCone hcone (hMfin.subset link_le)) hdel

/-- For any face `σ₀ ∈ K` of a finite-face precomplex `K`, the barycentric neighborhood
`barycentricNhds K (σ₀ : Set ι)` is non-evasive. -/
theorem nonEvasive_barycentricNhds_coe_of_mem {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ₀ : Finset ι}
    (hfin : K.faces.Finite) (hσ₀ : σ₀ ∈ K) :
    (barycentricNhds K (σ₀ : Set ι)).NonEvasive := by
  have hres : K.induceOn (σ₀ : Set ι) = simplex σ₀ := by
    refine SetLike.ext fun τ ↦ ?_
    rw [mem_induceOn_iff, mem_simplex, Finset.coe_subset]
    exact ⟨fun ⟨hτK, hsub⟩ ↦ ⟨(K.isRelLowerSet_faces hτK).1, hsub⟩,
      fun ⟨hne, hsub⟩ ↦ ⟨(K.isRelLowerSet_faces hσ₀).2 hsub hne, hsub⟩⟩
  refine nonEvasive_barycentricNhds_of_nonEvasive_barycentricSubdivision_restrict hfin ?_
  rw [hres]
  exact (collapsible_simplex (K.isRelLowerSet_faces hσ₀).1).nonEvasive_barycentricSubdivision

/-- **Order-free reduced Betti invariance of `barycentricNhds`**: for any finite-face precomplex
`K`, vertex subset `S : Set ι`, division ring `𝔽`, and degree `d : ℕ`, `barycentricNhds K S` and
`barycentricSubdivision (K.induceOn S)` have identical order-free reduced Betti numbers. -/
theorem orderFreeReducedBetti_barycentricNhds_eq {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} {S : Set ι} (hfin : K.faces.Finite)
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (barycentricNhds K S).toActiveComplex 𝔽 d =
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
        (barycentricSubdivision (K.induceOn S)) 𝔽 d := by
  classical
  have hstep_betti :
      PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (barycentricNhds K S).toActiveComplex 𝔽 d =
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (derivedSubcomplex (K.induceOn S) K).toActiveComplex 𝔽 d := by
    refine barycentricNhds_evaporate_induction hfin S
      (P := fun M ↦
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti M.toActiveComplex 𝔽 d =
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            (derivedSubcomplex (K.induceOn S) K).toActiveComplex 𝔽 d)
      rfl fun M τ τ₀ hτM hcone _ ih ↦ ?_
    let A := closedStar M {τ}
    let B := deletion M {τ}
    have hA : IsCone A τ := isCone_closedStar hτM (Finset.mem_singleton_self τ)
    have hAB : IsCone (A ⊓ B) τ₀ := by
      rw [closedStar_singleton_inf_deletion M τ]
      exact hcone
    have hmv := mayerVietoris_orderFreeReducedBetti_eq_of_acyclic_left A B 𝔽 hA hAB d
    rw [closedStar_sup_deletion] at hmv
    exact hmv.symm.trans ih
  rw [hstep_betti, ← map_barycentricSubdivision_restrict_eq_derivedSubcomplex K S,
    orderFreeReducedBetti_map_of_injective _
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) 𝔽 d]
  exact toActiveComplex_orderFreeReducedBetti_eq_of_isAbstract
    (barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex
    (barycentricSubdivision (K.induceOn S)).singleton_mem 𝔽 d

/-- **Reduced Betti invariance of `barycentricNhds`**: for any finite-face precomplex `K`, vertex
subset `S : Set ι`, division ring `𝔽`, and degree `d : ℕ`, `barycentricNhds K S` and
`barycentricSubdivision (K.induceOn S)` have equal `d`-th reduced Betti numbers. -/
theorem reducedBettiNumber_barycentricNhds_eq {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} {S : Set ι}
    [LinearOrder (Face K)] [LinearOrder (Face (K.induceOn S))]
    (hfin : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    (barycentricNhds K S).reducedBettiNumber 𝔽 d =
      ((barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex).reducedBettiNumber
        𝔽 d := by
  by_cases hbot : K.induceOn S = ⊥
  · have hb1 : barycentricNhds K S = ⊥ := barycentricNhds_eq_bot_iff.mpr hbot
    have hb2 : (barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex = ⊥ :=
      barycentricSubdivision_eq_bot_iff.mpr hbot
    rw [hb1, hb2, reducedBettiNumber_bot, reducedBettiNumber_bot]
  · have hne1 : barycentricNhds K S ≠ ⊥ := fun h ↦ hbot (barycentricNhds_eq_bot_iff.mp h)
    have hne2 : (barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex ≠ ⊥ :=
      fun h ↦ hbot (barycentricSubdivision_eq_bot_iff.mp h)
    have hfin1 : (barycentricNhds K S).faces.Finite :=
      (finite_faces_barycentricSubdivision_of_finite hfin).subset (barycentricNhds_le K S)
    have hfin2 :
        (barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex.faces.Finite :=
      finite_faces_barycentricSubdivision_of_finite (hfin.subset (K.induceOn_le S))
    rw [reducedBettiNumber_eq_orderFreeReducedBetti_of_ne_bot hfin1 hne1 𝔽 d,
      reducedBettiNumber_eq_orderFreeReducedBetti_of_ne_bot hfin2 hne2 𝔽 d,
      orderFreeReducedBetti_barycentricNhds_eq hfin 𝔽 d,
      toActiveComplex_orderFreeReducedBetti_eq_of_isAbstract
        (barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex
        (barycentricSubdivision (K.induceOn S)).singleton_mem 𝔽 d]
    rfl

/-- **Total reduced Betti invariance of `barycentricNhds`**: for any finite-face precomplex `K`,
vertex subset `S : Set ι`, and division ring `𝔽`, `barycentricNhds K S` and
`barycentricSubdivision (K.induceOn S)` have equal total reduced Betti numbers. -/
theorem totalReducedBetti_barycentricNhds_eq {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} {S : Set ι}
    [LinearOrder (Face K)] [LinearOrder (Face (K.induceOn S))]
    (hfin : K.faces.Finite) (𝔽 : Type v) [DivisionRing 𝔽] :
    (barycentricNhds K S).totalReducedBetti 𝔽 =
      ((barycentricSubdivision (K.induceOn S)).toPreAbstractSimplicialComplex).totalReducedBetti
        𝔽 := by
  rw [totalReducedBetti_def, totalReducedBetti_def]
  have hm1 : (barycentricNhds K S).reducedBettiMinusOne =
      ((barycentricSubdivision
        (K.induceOn S)).toPreAbstractSimplicialComplex).reducedBettiMinusOne := by
    rw [reducedBettiMinusOne_def, reducedBettiMinusOne_def,
      barycentricNhds_eq_bot_iff, barycentricSubdivision_eq_bot_iff]
  rw [hm1]
  congr 1
  exact finsum_congr fun n ↦ reducedBettiNumber_barycentricNhds_eq hfin 𝔽 n

end BarycentricNhds

/-! ### 2. Complementary vertex partition, purity, and pseudomanifold boundary in `sd K` -/

section ComplementaryPartition

private lemma exists_min_max_of_mem_barycentricSubdivision {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {ρ : Finset (Face K)}
    (hρ : ρ ∈ barycentricSubdivision K) :
    ∃ τmin ∈ ρ, ∃ τmax ∈ ρ,
      (∀ σ ∈ ρ, τmin.1 ⊆ σ.1) ∧ (∀ σ ∈ ρ, σ.1 ⊆ τmax.1) := by
  classical
  obtain ⟨hρne, hchain⟩ := mem_barycentricSubdivision_iff'.mp hρ
  obtain ⟨τmin, hminρ, hmin⟩ := ρ.exists_min_image (fun σ : Face K ↦ σ.1.card) hρne
  obtain ⟨τmax, hmaxρ, hmax⟩ := ρ.exists_max_image (fun σ : Face K ↦ σ.1.card) hρne
  refine ⟨τmin, hminρ, τmax, hmaxρ, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · exact (hchain τmin hminρ σ hσ).elim id
      fun hge ↦ (Finset.eq_of_subset_of_card_le hge (hmin σ hσ)).symm.subset
  · exact (hchain σ hσ τmax hmaxρ).elim id
      fun hge ↦ (Finset.eq_of_subset_of_card_le hge (hmax σ hσ)).symm.subset

/-- **Complementary vertex partition in `barycentricSubdivision`**: for any precomplex `K` and
vertex subset `S : Set ι`, `barycentricNhds K S ⊔ barycentricNhds K Sᶜ` covers the entire
barycentric subdivision of `K`. -/
theorem barycentricNhds_sup_compl {ι : Type*} (K : PreAbstractSimplicialComplex ι) (S : Set ι) :
    barycentricNhds K S ⊔ barycentricNhds K Sᶜ =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
  refine le_antisymm (sup_le (barycentricNhds_le K S) (barycentricNhds_le K Sᶜ)) fun ρ hρ ↦ ?_
  obtain ⟨τ₀, _, _, _, hτ₀_sub, _⟩ := exists_min_max_of_mem_barycentricSubdivision hρ
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces τ₀.2).1
  by_cases hxS : x ∈ S
  · exact Or.inl (mem_barycentricNhds_iff.mpr ⟨hρ, fun σ hσ ↦ ⟨x, hτ₀_sub σ hσ hx, hxS⟩⟩)
  · exact Or.inr (mem_barycentricNhds_iff.mpr ⟨hρ, fun σ hσ ↦ ⟨x, hτ₀_sub σ hσ hx, hxS⟩⟩)

private lemma injOn_card_of_mem_barycentricSubdivision {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {ρ : Finset (Face K)}
    (hρ : ρ ∈ barycentricSubdivision K) :
    Set.InjOn (fun σ : Face K ↦ σ.1.card) ρ := by
  intro σ hσ τ hτ hcard
  apply Subtype.ext
  rcases subset_or_subset_of_mem_barycentricSubdivision hρ hσ hτ with h | h
  · exact Finset.eq_of_subset_of_card_le h hcard.ge
  · exact (Finset.eq_of_subset_of_card_le h hcard.le).symm

private lemma extend_chain_between {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {A F : Face K} (hAF : A.1 ⊆ F.1) :
    ∀ r : ℕ, ∀ C : Finset (Face K),
      C ∈ barycentricSubdivision K → A ∈ C → F ∈ C →
      (∀ σ ∈ C, A.1 ⊆ σ.1 ∧ σ.1 ⊆ F.1) →
      (F.1.card + 1 - A.1.card) - C.card = r →
      ∃ η : Finset (Face K),
        η ∈ barycentricSubdivision K ∧ C ⊆ η ∧
        (∀ σ ∈ η, A.1 ⊆ σ.1 ∧ σ.1 ⊆ F.1) ∧
        η.card = F.1.card + 1 - A.1.card := by
  classical
  intro r
  induction r with
  | zero =>
    intro C hCsd _ _ hCAF hrem
    have hinj := injOn_card_of_mem_barycentricSubdivision hCsd
    have hmaps : ∀ σ ∈ C, σ.1.card ∈ Finset.Icc A.1.card F.1.card := fun σ hσ ↦
      Finset.mem_Icc.mpr ⟨Finset.card_le_card (hCAF σ hσ).1, Finset.card_le_card (hCAF σ hσ).2⟩
    have hle : C.card ≤ F.1.card + 1 - A.1.card := by
      have hc := Finset.card_le_card_of_injOn (fun σ : Face K ↦ σ.1.card) hmaps hinj
      rwa [Nat.card_Icc] at hc
    exact ⟨C, hCsd, Subset.rfl, hCAF, by omega⟩
  | succ r ih =>
    intro C hCsd hAC hFC hCAF hrem
    have hinj := injOn_card_of_mem_barycentricSubdivision hCsd
    have hchain := (mem_barycentricSubdivision_iff'.mp hCsd).2
    let cards := C.image fun σ : Face K ↦ σ.1.card
    have hcards_card : cards.card = C.card := Finset.card_image_of_injOn hinj
    have hlt_card : cards.card < (Finset.Icc A.1.card F.1.card).card := by
      rw [hcards_card, Nat.card_Icc]
      have hAFc : A.1.card ≤ F.1.card := Finset.card_le_card hAF
      omega
    obtain ⟨m, hm⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      not_le_of_gt hlt_card (Finset.card_le_card hsub)
    obtain ⟨hmIcc, hm_not⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hAm, hmF⟩ := Finset.mem_Icc.mp hmIcc
    have hAm_lt : A.1.card < m :=
      lt_of_le_of_ne hAm fun heq ↦ hm_not (heq ▸ Finset.mem_image_of_mem _ hAC)
    have hmF_lt : m < F.1.card :=
      lt_of_le_of_ne hmF fun heq ↦ hm_not (heq.symm ▸ Finset.mem_image_of_mem _ hFC)
    let Clow := C.filter fun σ : Face K ↦ σ.1.card < m
    let Chigh := C.filter fun σ : Face K ↦ m < σ.1.card
    obtain ⟨σL, hσL, hσLmax⟩ := Clow.exists_max_image (fun σ : Face K ↦ σ.1.card)
      ⟨A, Finset.mem_filter.mpr ⟨hAC, hAm_lt⟩⟩
    obtain ⟨σH, hσH, hσHmin⟩ := Chigh.exists_min_image (fun σ : Face K ↦ σ.1.card)
      ⟨F, Finset.mem_filter.mpr ⟨hFC, hmF_lt⟩⟩
    obtain ⟨hσLC, hσLm⟩ := Finset.mem_filter.mp hσL
    obtain ⟨hσHC, hσHm⟩ := Finset.mem_filter.mp hσH
    have hLH_sub : σL.1 ⊆ σH.1 := (hchain σL hσLC σH hσHC).resolve_right fun hge ↦ by
      have := Finset.card_le_card hge
      omega
    obtain ⟨ω, hσLω, hωσH, hωc⟩ := Finset.exists_subsuperset_card_eq hLH_sub hσLm.le hσHm.le
    have hAω : A.1 ⊆ ω := (hCAF σL hσLC).1.trans hσLω
    have hωF : ω ⊆ F.1 := hωσH.trans (hCAF σH hσHC).2
    let bω : Face K :=
      ⟨ω, (K.isRelLowerSet_faces F.2).2 hωF ((K.isRelLowerSet_faces A.2).1.mono hAω)⟩
    have hbω_not : bω ∉ C := fun hmem ↦
      hm_not (hωc ▸ Finset.mem_image_of_mem (fun σ : Face K ↦ σ.1.card) hmem)
    have hcmp_ω : ∀ τ ∈ C, τ.1 ⊆ ω ∨ ω ⊆ τ.1 := by
      intro τ hτ
      have hτne_m : τ.1.card ≠ m := fun heq ↦ hm_not (heq ▸ Finset.mem_image_of_mem _ hτ)
      rcases lt_or_gt_of_ne hτne_m with hlt | hgt
      · rcases hchain τ hτ σL hσLC with hle | hge
        · exact Or.inl (hle.trans hσLω)
        · exact Or.inl (Finset.eq_of_subset_of_card_le hge
            (hσLmax τ (Finset.mem_filter.mpr ⟨hτ, hlt⟩)) ▸ hσLω)
      · rcases hchain σH hσHC τ hτ with hle | hge
        · exact Or.inr (hωσH.trans hle)
        · exact Or.inr ((Finset.eq_of_subset_of_card_le hge
            (hσHmin τ (Finset.mem_filter.mpr ⟨hτ, hgt⟩))).symm ▸ hωσH)
    have hins_sd : insert bω C ∈ barycentricSubdivision K := by
      rw [mem_barycentricSubdivision_iff']
      refine ⟨Finset.insert_nonempty _ _, fun u hu w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Or.inl Subset.rfl
        · exact (hcmp_ω w hw').symm
      · rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hcmp_ω u hu'
        · exact hchain u hu' w hw'
    have hins_AF : ∀ σ ∈ insert bω C, A.1 ⊆ σ.1 ∧ σ.1 ⊆ F.1 := fun σ hσ ↦
      (Finset.mem_insert.mp hσ).elim (fun h ↦ h ▸ ⟨hAω, hωF⟩) (hCAF σ)
    have hins_rem : (F.1.card + 1 - A.1.card) - (insert bω C).card = r := by
      rw [Finset.card_insert_of_notMem hbω_not]
      omega
    obtain ⟨η, hηsd, hins_sub, hηAF, hηc⟩ :=
      ih (insert bω C) hins_sd (Finset.mem_insert_of_mem hAC) (Finset.mem_insert_of_mem hFC)
        hins_AF hins_rem
    exact ⟨η, hηsd, (Finset.subset_insert bω C).trans hins_sub, hηAF, hηc⟩

private lemma extend_chain_sandwich {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {ρ : Finset (Face K)}
    (hρ : ρ ∈ barycentricSubdivision K) {A F : Face K}
    (hAF : A.1 ⊆ F.1) (hA : ∀ σ ∈ ρ, A.1 ⊆ σ.1) (hF : ∀ σ ∈ ρ, σ.1 ⊆ F.1) :
    ∃ η : Finset (Face K),
      η ∈ barycentricSubdivision K ∧ ρ ⊆ η ∧
      (∀ σ ∈ η, A.1 ⊆ σ.1 ∧ σ.1 ⊆ F.1) ∧
      η.card = F.1.card + 1 - A.1.card := by
  classical
  have hchain := (mem_barycentricSubdivision_iff'.mp hρ).2
  let C := insert A (insert F ρ)
  have hCAF : ∀ σ ∈ C, A.1 ⊆ σ.1 ∧ σ.1 ⊆ F.1 := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · exact ⟨Subset.rfl, hAF⟩
    · rcases Finset.mem_insert.mp hσ' with rfl | hσρ
      · exact ⟨hAF, Subset.rfl⟩
      · exact ⟨hA σ hσρ, hF σ hσρ⟩
  have hCsd : C ∈ barycentricSubdivision K := by
    rw [mem_barycentricSubdivision_iff']
    refine ⟨Finset.insert_nonempty _ _, fun u hu w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Or.inl (hCAF w hw).1
    · rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inr (hCAF u hu).1
      · rcases Finset.mem_insert.mp hu' with rfl | huρ
        · exact Or.inr (hCAF w hw).2
        · rcases Finset.mem_insert.mp hw' with rfl | hwρ
          · exact Or.inl (hCAF u hu).2
          · exact hchain u huρ w hwρ
  obtain ⟨η, hηsd, hCη, hηAF, hηc⟩ :=
    extend_chain_between hAF ((F.1.card + 1 - A.1.card) - C.card) C hCsd
      (Finset.mem_insert_self A _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self F ρ)) hCAF rfl
  exact ⟨η, hηsd, ((Finset.subset_insert F ρ).trans (Finset.subset_insert A _)).trans hCη,
    hηAF, hηc⟩

/-- If `K` is pure of dimension `k`, then `barycentricNhds K S` is pure of dimension `k` for every
vertex subset `S : Set ι`. -/
theorem IsPure.barycentricNhds {ι : Type*} {K : PreAbstractSimplicialComplex ι} {k : ℕ}
    (hK : K.IsPure k) (S : Set ι) : (K.barycentricNhds S).IsPure k := by
  classical
  refine isPure_iff.mpr fun ρ hρ ↦ ?_
  obtain ⟨hρsd, hρS⟩ := mem_barycentricNhds_iff.mp hρ
  obtain ⟨τmin, hτminρ, τmax, hτmaxρ, hmin_sub, hmax_sub⟩ :=
    exists_min_max_of_mem_barycentricSubdivision hρsd
  obtain ⟨x, hxτ, hxS⟩ := hρS τmin hτminρ
  obtain ⟨F₀, hF₀K, hmaxF₀, hF₀c⟩ := hK.exists_coface τmax.2
  let A : Face K := ⟨{x}, singleton_mem_of_mem τmin.2 hxτ⟩
  let F : Face K := ⟨F₀, hF₀K⟩
  have hAF : A.1 ⊆ F.1 :=
    (Finset.singleton_subset_iff.mpr hxτ).trans ((hmin_sub τmax hτmaxρ).trans hmaxF₀)
  obtain ⟨η, hηsd, hρη, hηAF, hηc⟩ := extend_chain_sandwich hρsd hAF
    (fun σ hσ ↦ (Finset.singleton_subset_iff.mpr hxτ).trans (hmin_sub σ hσ))
    (fun σ hσ ↦ (hmax_sub σ hσ).trans hmaxF₀)
  refine ⟨η, mem_barycentricNhds_iff.mpr ⟨hηsd, fun σ hσ ↦
    ⟨x, (hηAF σ hσ).1 (Finset.mem_singleton_self x), hxS⟩⟩, hρη, ?_⟩
  have hAc : A.1.card = 1 := Finset.card_singleton x
  have hFc : F.1.card = k + 1 := hF₀c
  omega

private lemma exists_full_chain_of_nonempty {ι : Type*} :
    ∀ s : Finset ι, s.Nonempty →
      ∃ C : Finset (Finset ι),
        (∀ x ∈ C, x.Nonempty ∧ x ⊆ s) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ⊆ y ∨ y ⊆ x) ∧
        s ∈ C ∧ C.card = s.card := by
  classical
  intro s hs
  refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a t hat _ ih ↦ ?_) hs
  · refine ⟨{{a}}, ?_, ?_, Finset.mem_singleton_self {a}, by simp⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact ⟨Finset.singleton_nonempty a, Subset.rfl⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact Or.inl Subset.rfl
  · obtain ⟨C, hCsub, hCchain, _, hCcard⟩ := ih
    have hnotMem : t.cons a hat ∉ C := fun hmem ↦
      hat ((hCsub _ hmem).2 (Finset.mem_cons_self a t))
    refine ⟨insert (t.cons a hat) C, ?_, ?_, Finset.mem_insert_self _ C, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · exact ⟨Finset.cons_nonempty hat, Subset.rfl⟩
      · exact ⟨(hCsub x hxC).1, (hCsub x hxC).2.trans (Finset.subset_cons hat)⟩
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · rcases Finset.mem_insert.mp hy with rfl | hyC
        · exact Or.inl Subset.rfl
        · exact Or.inr ((hCsub y hyC).2.trans (Finset.subset_cons hat))
      · rcases Finset.mem_insert.mp hy with rfl | hyC
        · exact Or.inl ((hCsub x hxC).2.trans (Finset.subset_cons hat))
        · exact hCchain x hxC y hyC
    · rw [Finset.card_insert_of_notMem hnotMem, hCcard, Finset.card_cons]

/-- `barycentricSubdivision K` is pure of dimension `k` if and only if `K` is pure of dimension
`k`. -/
theorem isPure_barycentricSubdivision_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {k : ℕ} :
    ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsPure k ↔ K.IsPure k := by
  classical
  constructor
  · intro hsd
    have hbound : ∀ τ ∈ K, τ.card ≤ k + 1 := by
      intro τ hτ
      obtain ⟨C, hCsub, hCchain, _, hCcard⟩ :=
        exists_full_chain_of_nonempty τ (K.isRelLowerSet_faces hτ).1
      let f : {x // x ∈ C} ↪ Face K :=
        ⟨fun x ↦ ⟨x.1, (K.isRelLowerSet_faces hτ).2 (hCsub x.1 x.2).2 (hCsub x.1 x.2).1⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      let ρ : Finset (Face K) := C.attach.map f
      have hρsd : ρ ∈ (barycentricSubdivision K).toPreAbstractSimplicialComplex := by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_barycentricSubdivision_iff']
        have hCne : C.Nonempty := Finset.card_pos.mp (by
          rw [hCcard]
          exact Finset.card_pos.mpr (K.isRelLowerSet_faces hτ).1)
        refine ⟨hCne.attach.map, fun a ha b hb ↦ ?_⟩
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hb
        exact hCchain x.1 x.2 y.1 y.2
      have hle := hsd.card_le hρsd
      rwa [Finset.card_map, Finset.card_attach, hCcard] at hle
    refine isPure_iff.mpr fun σ hσ ↦ ?_
    let bσ : Face K := ⟨σ, hσ⟩
    obtain ⟨η, hηsd, hsub, hηc⟩ :=
      hsd.exists_coface ((barycentricSubdivision K).singleton_mem bσ)
    have hinj := injOn_card_of_mem_barycentricSubdivision hηsd
    let cards := η.image fun x : Face K ↦ x.1.card
    have hcards_sub : cards ⊆ Finset.Icc 1 (k + 1) := by
      intro c hc
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces x.2).1, hbound x.1 x.2⟩
    have hcards_eq : cards = Finset.Icc 1 (k + 1) :=
      Finset.eq_of_subset_of_card_le hcards_sub (by
        rw [Finset.card_image_of_injOn hinj, hηc, Nat.card_Icc]
        omega)
    obtain ⟨τ, hτη, hτc⟩ :=
      Finset.mem_image.mp (hcards_eq.symm ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases subset_or_subset_of_mem_barycentricSubdivision
        hηsd (hsub (Finset.mem_singleton_self bσ)) hτη with hστ | hτσ
    · exact ⟨τ.1, τ.2, hστ, hτc⟩
    · have hτσ' : τ.1 ⊆ σ := hτσ
      have heq := Finset.eq_of_subset_of_card_le hτσ' (by
        have := hbound σ hσ
        omega)
      exact ⟨τ.1, τ.2, heq ▸ Subset.rfl, hτc⟩
  · intro hK
    rw [← barycentricNhds_univ K]
    exact hK.barycentricNhds Set.univ

/-- **Disjoint top-dimensional simplices of complementary barycentric neighborhoods**: when every
face of `K` has cardinality at most `k + 1`, no `(k + 1)`-vertex simplex of
`barycentricSubdivision K` belongs to both `barycentricNhds K S` and `barycentricNhds K Sᶜ`. -/
theorem disjoint_facets_barycentricNhds_compl {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ k + 1)
    (S : Set ι) {η : Finset (Face K)} (hηc : η.card = k + 1) :
    ¬ (η ∈ barycentricNhds K S ∧ η ∈ barycentricNhds K Sᶜ) := by
  classical
  rintro ⟨hηS, hηSc⟩
  obtain ⟨hηsd, hS⟩ := mem_barycentricNhds_iff.mp hηS
  obtain ⟨_, hSc⟩ := mem_barycentricNhds_iff.mp hηSc
  have hinj := injOn_card_of_mem_barycentricSubdivision hηsd
  let cards := η.image fun σ : Face K ↦ σ.1.card
  have hcards_sub : cards ⊆ Finset.Icc 1 (k + 1) := by
    intro c hc
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1, hd σ.1 σ.2⟩
  have hcards_eq : cards = Finset.Icc 1 (k + 1) :=
    Finset.eq_of_subset_of_card_le hcards_sub (by
      rw [Finset.card_image_of_injOn hinj, hηc, Nat.card_Icc]
      omega)
  obtain ⟨τ₁, hτ₁η, hτ₁c⟩ :=
    Finset.mem_image.mp (hcards_eq.symm ▸ Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hτ₁c
  obtain ⟨x, hx₁, hxS⟩ := hS τ₁ hτ₁η
  obtain ⟨y, hy₁, hySc⟩ := hSc τ₁ hτ₁η
  rw [hv] at hx₁ hy₁
  exact hySc ((Finset.mem_singleton.mp hy₁).symm ▸ (Finset.mem_singleton.mp hx₁) ▸ hxS)

private lemma incidentFacets_barycentricSubdivision_encard {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k) (hK : K.IsPure k)
    {ρ : Finset (Face K)}
    (hρ : ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsRidge k ρ) :
    (((barycentricSubdivision K).toPreAbstractSimplicialComplex).incidentFacets k ρ).encard = 2 ∨
      ∃ σk ∈ ρ, K.IsRidge k σk.1 ∧
        (((barycentricSubdivision K).toPreAbstractSimplicialComplex).incidentFacets k ρ).encard =
          (K.incidentFacets k σk.1).encard := by
  classical
  let M := (barycentricSubdivision K).toPreAbstractSimplicialComplex
  obtain ⟨hρsd, hρc⟩ := isRidge_iff.mp hρ
  have hchain := (mem_barycentricSubdivision_iff'.mp hρsd).2
  have hinj := injOn_card_of_mem_barycentricSubdivision hρsd
  let cards := ρ.image fun σ : Face K ↦ σ.1.card
  have hcards_sub : cards ⊆ Finset.Icc 1 (k + 1) := by
    intro c hc
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1, hK.card_le σ.2⟩
  have hsdiff_card : (Finset.Icc 1 (k + 1) \ cards).card = 1 := by
    rw [Finset.card_sdiff_of_subset hcards_sub, Nat.card_Icc,
      Finset.card_image_of_injOn hinj, hρc]
    omega
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  obtain ⟨hmIcc, hm_not⟩ := Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)
  obtain ⟨hm1, hmk1⟩ := Finset.mem_Icc.mp hmIcc
  have hmem_cards_of_ne : ∀ c ∈ Finset.Icc 1 (k + 1), c ≠ m → c ∈ cards := by
    intro c hc hne
    by_contra hc_not
    exact hne (Finset.mem_singleton.mp (hm_eq ▸ Finset.mem_sdiff.mpr ⟨hc, hc_not⟩))
  have hfacet_char : ∀ {η : Finset (Face K)},
      η ∈ M.incidentFacets k ρ ↔
        ∃ τ : Face K, τ ∉ ρ ∧ τ.1.card = m ∧
          (∀ σ ∈ ρ, σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1) ∧ η = insert τ ρ := by
    intro η
    rw [mem_incidentFacets_iff]
    constructor
    · rintro ⟨hηsd, hρη, hηc⟩
      have hsdiff_η : (η \ ρ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hρη, hηc, hρc]
        omega
      obtain ⟨τ, hτeq⟩ := Finset.card_eq_one.mp hsdiff_η
      obtain ⟨hτη, hτρ⟩ := Finset.mem_sdiff.mp (hτeq ▸ Finset.mem_singleton_self τ)
      have hη_ins : η = insert τ ρ := by
        rw [← Finset.sdiff_union_of_subset hρη, hτeq, Finset.singleton_union]
      have hinj_η := injOn_card_of_mem_barycentricSubdivision hηsd
      have hτc_not : τ.1.card ∉ cards := by
        intro hc
        obtain ⟨σ, hσρ, hσc⟩ := Finset.mem_image.mp hc
        exact hτρ (hinj_η hτη (hρη hσρ) hσc.symm ▸ hσρ)
      have hτc_Icc : τ.1.card ∈ Finset.Icc 1 (k + 1) :=
        Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (K.isRelLowerSet_faces τ.2).1, hK.card_le τ.2⟩
      have hτc_m : τ.1.card = m :=
        Finset.mem_singleton.mp (hm_eq ▸ Finset.mem_sdiff.mpr ⟨hτc_Icc, hτc_not⟩)
      have hη_ch := (mem_barycentricSubdivision_iff'.mp hηsd).2
      exact ⟨τ, hτρ, hτc_m, fun σ hσ ↦ hη_ch σ (hρη hσ) τ hτη, hη_ins⟩
    · rintro ⟨τ, hτρ, _, hcmp, rfl⟩
      refine ⟨?_, Finset.subset_insert τ ρ, by rw [Finset.card_insert_of_notMem hτρ, hρc]⟩
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_barycentricSubdivision_iff']
      refine ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl Subset.rfl
        · exact (hcmp b hb').symm
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hcmp a ha'
        · exact hchain a ha' b hb'
  rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
  · left
    obtain ⟨σ₂, hσ₂ρ, hσ₂c⟩ := Finset.mem_image.mp
      (hmem_cards_of_ne 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
    obtain ⟨u, w, huw, huw_eq⟩ := Finset.card_eq_two.mp hσ₂c
    let bu : Face K :=
      ⟨{u}, singleton_mem_of_mem σ₂.2 (huw_eq ▸ Finset.mem_insert_self u {w})⟩
    let bw : Face K :=
      ⟨{w}, singleton_mem_of_mem σ₂.2
        (huw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩
    have hσ₂_min : ∀ σ ∈ ρ, σ₂.1 ⊆ σ.1 := by
      intro σ hσ
      have hσ_ne1 : σ.1.card ≠ 1 := fun h1 ↦ hm_not (h1 ▸ Finset.mem_image_of_mem _ hσ)
      have hσ_pos : 0 < σ.1.card := Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1
      exact (hchain σ₂ hσ₂ρ σ hσ).elim id
        fun hge ↦ (Finset.eq_of_subset_of_card_le hge (by omega)).symm.subset
    have hbu_not : bu ∉ ρ := fun h ↦ hm_not
      (Finset.card_singleton u ▸ Finset.mem_image_of_mem (fun σ : Face K ↦ σ.1.card) h)
    have hbw_not : bw ∉ ρ := fun h ↦ hm_not
      (Finset.card_singleton w ▸ Finset.mem_image_of_mem (fun σ : Face K ↦ σ.1.card) h)
    have hne_ins : insert bu ρ ≠ insert bw ρ := fun heq ↦ by
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self bu ρ) with hbuw | hbuρ
      · exact huw (Finset.singleton_injective (congrArg Subtype.val hbuw))
      · exact hbu_not hbuρ
    suffices hset : M.incidentFacets k ρ = {insert bu ρ, insert bw ρ} by
      rw [hset, Set.encard_pair hne_ins]
    ext η
    rw [hfacet_char, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, _, hτc, hcmp, rfl⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hτc
      have hx_σ₂ : x ∈ σ₂.1 := by
        rcases hcmp σ₂ hσ₂ρ with hge | hle
        · have := Finset.card_le_card hge
          omega
        · exact hle (hx ▸ Finset.mem_singleton_self x)
      rw [huw_eq] at hx_σ₂
      rcases Finset.mem_insert.mp hx_σ₂ with rfl | hxw
      · exact Or.inl (by rw [show τ = bu from Subtype.ext hx])
      · rw [Finset.mem_singleton] at hxw
        subst hxw
        exact Or.inr (by rw [show τ = bw from Subtype.ext hx])
    · rintro (rfl | rfl)
      · exact ⟨bu, hbu_not, Finset.card_singleton u, fun σ hσ ↦
          Or.inr ((Finset.singleton_subset_iff.mpr
            (huw_eq ▸ Finset.mem_insert_self u {w})).trans (hσ₂_min σ hσ)), rfl⟩
      · exact ⟨bw, hbw_not, Finset.card_singleton w, fun σ hσ ↦
          Or.inr ((Finset.singleton_subset_iff.mpr
            (huw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).trans
              (hσ₂_min σ hσ)), rfl⟩
  · rcases eq_or_lt_of_le hmk1 with rfl | hm_ltk1
    · right
      obtain ⟨σk, hσkρ, hσkc⟩ := Finset.mem_image.mp
        (hmem_cards_of_ne k (Finset.mem_Icc.mpr ⟨hk, by omega⟩) (by omega))
      have hσk_max : ∀ σ ∈ ρ, σ.1 ⊆ σk.1 := by
        intro σ hσ
        have hσ_nek1 : σ.1.card ≠ k + 1 := fun hc ↦ hm_not (hc ▸ Finset.mem_image_of_mem _ hσ)
        have hσ_le : σ.1.card ≤ k + 1 := hK.card_le σ.2
        exact (hchain σ hσ σk hσkρ).elim id
          fun hge ↦ (Finset.eq_of_subset_of_card_le hge (by omega)).symm.subset
      refine ⟨σk, hσkρ, isRidge_iff.mpr ⟨σk.2, hσkc⟩, ?_⟩
      let Φ : {F : Finset ι // F ∈ K.incidentFacets k σk.1} →
          {η : Finset (Face K) // η ∈ M.incidentFacets k ρ} :=
        fun F ↦
          let hF := mem_incidentFacets_iff.mp F.2
          ⟨insert ⟨F.1, hF.1⟩ ρ, hfacet_char.mpr
            ⟨⟨F.1, hF.1⟩, fun hmem ↦ hm_not (hF.2.2 ▸
              Finset.mem_image_of_mem (fun σ : Face K ↦ σ.1.card) hmem),
              hF.2.2, fun σ hσ ↦ Or.inl ((hσk_max σ hσ).trans hF.2.1), rfl⟩⟩
      have hbij : Function.Bijective Φ := by
        refine ⟨fun F₁ F₂ h ↦ ?_, fun η ↦ ?_⟩
        · have hF₁ := mem_incidentFacets_iff.mp F₁.2
          have hF₂ := mem_incidentFacets_iff.mp F₂.2
          have hins : insert (⟨F₁.1, hF₁.1⟩ : Face K) ρ = insert ⟨F₂.1, hF₂.1⟩ ρ :=
            congrArg Subtype.val h
          rcases Finset.mem_insert.mp (hins ▸ Finset.mem_insert_self _ ρ) with heq | hρ'
          · exact Subtype.ext (Subtype.mk.inj heq)
          · exact False.elim (hm_not (hF₁.2.2 ▸
              Finset.mem_image_of_mem (fun σ : Face K ↦ σ.1.card) hρ'))
        · obtain ⟨τ, _, hτc, hcmp, hηeq⟩ := hfacet_char.mp η.2
          have hσkτ : σk.1 ⊆ τ.1 := (hcmp σk hσkρ).resolve_right fun hge ↦ by
            have := Finset.card_le_card hge
            omega
          exact ⟨⟨τ.1, mem_incidentFacets_iff.mpr ⟨τ.2, hσkτ, hτc⟩⟩, Subtype.ext hηeq.symm⟩
      exact Set.encard_congr (Equiv.ofBijective Φ hbij).symm
    · left
      obtain ⟨σL, hσLρ, hσLc⟩ := Finset.mem_image.mp
        (hmem_cards_of_ne (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
      obtain ⟨σH, hσHρ, hσHc⟩ := Finset.mem_image.mp
        (hmem_cards_of_ne (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega))
      have hLH : σL.1 ⊆ σH.1 := (hchain σL hσLρ σH hσHρ).resolve_right fun hge ↦ by
        have := Finset.card_le_card hge
        omega
      have hsdiff2 : (σH.1 \ σL.1).card = 2 := by
        rw [Finset.card_sdiff_of_subset hLH, hσHc, hσLc]
        omega
      obtain ⟨u, w, huw, huw_eq⟩ := Finset.card_eq_two.mp hsdiff2
      obtain ⟨huH, huL⟩ := Finset.mem_sdiff.mp (huw_eq ▸ Finset.mem_insert_self u {w})
      obtain ⟨hwH, hwL⟩ := Finset.mem_sdiff.mp
        (huw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      let bu : Face K := ⟨insert u σL.1,
        (K.isRelLowerSet_faces σH.2).2 (Finset.insert_subset huH hLH) (Finset.insert_nonempty _ _)⟩
      let bw : Face K := ⟨insert w σL.1,
        (K.isRelLowerSet_faces σH.2).2 (Finset.insert_subset hwH hLH) (Finset.insert_nonempty _ _)⟩
      have hbu_c : bu.1.card = m := by
        change (insert u σL.1).card = m
        rw [Finset.card_insert_of_notMem huL, hσLc]
        omega
      have hbw_c : bw.1.card = m := by
        change (insert w σL.1).card = m
        rw [Finset.card_insert_of_notMem hwL, hσLc]
        omega
      have hbu_not : bu ∉ ρ := fun h ↦ hm_not (hbu_c ▸ Finset.mem_image_of_mem _ h)
      have hbw_not : bw ∉ ρ := fun h ↦ hm_not (hbw_c ▸ Finset.mem_image_of_mem _ h)
      have hcmp_mk : ∀ {ω : Finset ι}, σL.1 ⊆ ω → ω ⊆ σH.1 →
          ∀ σ ∈ ρ, σ.1 ⊆ ω ∨ ω ⊆ σ.1 := by
        intro ω hLω hωH σ hσ
        have hσ_nem : σ.1.card ≠ m := fun hc ↦ hm_not (hc ▸ Finset.mem_image_of_mem _ hσ)
        rcases lt_or_gt_of_ne hσ_nem with hlt | hgt
        · exact (hchain σ hσ σL hσLρ).elim (fun hle ↦ Or.inl (hle.trans hLω))
            fun hge ↦ Or.inl (Finset.eq_of_subset_of_card_le hge (by omega) ▸ hLω)
        · exact (hchain σH hσHρ σ hσ).elim (fun hle ↦ Or.inr (hωH.trans hle))
            fun hge ↦ Or.inr ((Finset.eq_of_subset_of_card_le hge (by omega)).symm ▸ hωH)
      have hne_ins : insert bu ρ ≠ insert bw ρ := fun heq ↦ by
        rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self bu ρ) with hbuw | hbuρ
        · have hbw_eq : insert u σL.1 = insert w σL.1 := Subtype.mk.inj hbuw
          exact (Finset.mem_insert.mp (hbw_eq ▸ Finset.mem_insert_self u σL.1)).elim huw huL
        · exact hbu_not hbuρ
      suffices hset : M.incidentFacets k ρ = {insert bu ρ, insert bw ρ} by
        rw [hset, Set.encard_pair hne_ins]
      ext η
      rw [hfacet_char, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨τ, _, hτc, hcmp, rfl⟩
        have hLτ : σL.1 ⊆ τ.1 := (hcmp σL hσLρ).resolve_right fun hge ↦ by
          have := Finset.card_le_card hge
          omega
        have hτH : τ.1 ⊆ σH.1 := (hcmp σH hσHρ).resolve_left fun hge ↦ by
          have := Finset.card_le_card hge
          omega
        have hsdiff1 : (τ.1 \ σL.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hLτ, hτc, hσLc]
          omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff1
        have hx_sdiff2 : x ∈ σH.1 \ σL.1 := Finset.sdiff_subset_sdiff hτH Subset.rfl
          (hx ▸ Finset.mem_singleton_self x)
        have hτ_eq : τ.1 = insert x σL.1 := by
          rw [← Finset.sdiff_union_of_subset hLτ, hx, Finset.singleton_union]
        rw [huw_eq] at hx_sdiff2
        rcases Finset.mem_insert.mp hx_sdiff2 with rfl | hxw
        · exact Or.inl (by rw [show τ = bu from Subtype.ext hτ_eq])
        · rw [Finset.mem_singleton] at hxw
          subst hxw
          exact Or.inr (by rw [show τ = bw from Subtype.ext hτ_eq])
      · rintro (rfl | rfl)
        · exact ⟨bu, hbu_not, hbu_c,
            hcmp_mk (Finset.subset_insert u σL.1) (Finset.insert_subset huH hLH), rfl⟩
        · exact ⟨bw, hbw_not, hbw_c,
            hcmp_mk (Finset.subset_insert w σL.1) (Finset.insert_subset hwH hLH), rfl⟩

/-- Barycentric subdivision preserves weak `k`-pseudomanifolds (`1 ≤ k`). -/
theorem IsWeakPseudomanifold.barycentricSubdivision_of_one_le {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k) (hK : K.IsWeakPseudomanifold k) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsWeakPseudomanifold k := by
  refine isWeakPseudomanifold_iff.mpr
    ⟨isPure_barycentricSubdivision_iff.mpr hK.isPure, fun ρ hρ ↦ ?_⟩
  rcases incidentFacets_barycentricSubdivision_encard hk hK.isPure hρ with h2 | ⟨σk, _, hσk, heq⟩
  · rw [h2]
  · rw [heq]
    exact (isWeakPseudomanifold_iff.mp hK).2 hσk

/-- Barycentric subdivision preserves closed weak `k`-pseudomanifolds (`1 ≤ k`). -/
theorem IsClosedWeakPseudomanifold.barycentricSubdivision_of_one_le {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ}
    (hk : 1 ≤ k) (hK : K.IsClosedWeakPseudomanifold k) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold k := by
  obtain ⟨hKw, hKbot⟩ := isClosedWeakPseudomanifold_iff.mp hK
  refine isClosedWeakPseudomanifold_iff.mpr
    ⟨hKw.barycentricSubdivision_of_one_le hk, pseudomanifoldBoundary_eq_bot_iff.mpr fun ρ hρ ↦ ?_⟩
  obtain ⟨hρ_rid, hρ_enc⟩ := isBoundaryRidge_iff.mp hρ
  rcases incidentFacets_barycentricSubdivision_encard hk hKw.isPure hρ_rid with
    h2 | ⟨σk, _, hσk, heq⟩
  · exact absurd (hρ_enc.symm.trans h2) (by decide)
  · have hint : K.IsInteriorRidge k σk.1 :=
      (hKw.isBoundaryRidge_or_isInteriorRidge hσk).resolve_left
        (pseudomanifoldBoundary_eq_bot_iff.mp hKbot σk.1)
    rw [heq, (isInteriorRidge_iff.mp hint).2] at hρ_enc
    exact absurd hρ_enc (by decide)

/-- Every barycentric vertex-set neighborhood inside a weak `k`-pseudomanifold barycentric
subdivision is itself a weak `k`-pseudomanifold. -/
theorem IsWeakPseudomanifold.barycentricNhds {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ}
    (hM : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.IsWeakPseudomanifold k) (S : Set ι) :
    (K.barycentricNhds S).IsWeakPseudomanifold k := by
  have hK : K.IsPure k := isPure_barycentricSubdivision_iff.mp hM.isPure
  refine isWeakPseudomanifold_iff.mpr ⟨hK.barycentricNhds S, fun ρ hρ ↦ ?_⟩
  have hsub : (K.barycentricNhds S).incidentFacets k ρ ⊆
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex).incidentFacets k ρ :=
    fun _ hη ↦ mem_incidentFacets_iff.mpr
      ⟨barycentricNhds_le K S (mem_incidentFacets_iff.mp hη).1, (mem_incidentFacets_iff.mp hη).2⟩
  exact (Set.encard_mono hsub).trans ((isWeakPseudomanifold_iff.mp hM).2
    (isRidge_iff.mpr ⟨barycentricNhds_le K S (isRidge_iff.mp hρ).1, (isRidge_iff.mp hρ).2⟩))

/-- **Left boundary identity for complementary barycentric neighborhoods**: if
`barycentricSubdivision K` is a closed weak `k`-pseudomanifold (`1 ≤ k`), then
`barycentricNhds K S ⊓ barycentricNhds K Sᶜ` coincides with
`(barycentricNhds K S).pseudomanifoldBoundary k`. -/
theorem barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_left {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hM : ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsClosedWeakPseudomanifold k)
    (S : Set ι) :
    barycentricNhds K S ⊓ barycentricNhds K Sᶜ =
      (barycentricNhds K S).pseudomanifoldBoundary k := by
  classical
  let M := (barycentricSubdivision K).toPreAbstractSimplicialComplex
  let N₁ := barycentricNhds K S
  let N₂ := barycentricNhds K Sᶜ
  obtain ⟨hMw, hMbot⟩ := isClosedWeakPseudomanifold_iff.mp hM
  have hK : K.IsPure k := isPure_barycentricSubdivision_iff.mp hMw.isPure
  have hN₁_pure : N₁.IsPure k := hK.barycentricNhds S
  have hN₂_pure : N₂.IsPure k := hK.barycentricNhds Sᶜ
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_inf, mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨hτ₁, hτ₂⟩
    obtain ⟨hτsd, hτS⟩ := mem_barycentricNhds_iff.mp hτ₁
    obtain ⟨_, hτSc⟩ := mem_barycentricNhds_iff.mp hτ₂
    have hτne := (mem_barycentricSubdivision_iff'.mp hτsd).1
    obtain ⟨τmin, hτminτ, τmax, hτmaxτ, hmin_sub, hmax_sub⟩ :=
      exists_min_max_of_mem_barycentricSubdivision hτsd
    obtain ⟨x, hxτ, hxS⟩ := hτS τmin hτminτ
    obtain ⟨y, hyτ, hySc⟩ := hτSc τmin hτminτ
    have hxy : x ≠ y := fun h ↦ hySc (h ▸ hxS)
    have hxy_sub : ({x, y} : Finset ι) ⊆ τmin.1 :=
      Finset.insert_subset hxτ (Finset.singleton_subset_iff.mpr hyτ)
    obtain ⟨F₀, hF₀K, hmaxF₀, hF₀c⟩ := hK.exists_coface τmax.2
    let A : Face K :=
      ⟨{x, y}, (K.isRelLowerSet_faces τmin.2).2 hxy_sub (Finset.insert_nonempty x {y})⟩
    let F : Face K := ⟨F₀, hF₀K⟩
    have hAF : A.1 ⊆ F.1 := hxy_sub.trans ((hmin_sub τmax hτmaxτ).trans hmaxF₀)
    obtain ⟨ρ, hρsd, hτρ, hρAF, hρc_raw⟩ := extend_chain_sandwich hτsd hAF
      (fun σ hσ ↦ hxy_sub.trans (hmin_sub σ hσ))
      (fun σ hσ ↦ (hmax_sub σ hσ).trans hmaxF₀)
    have hρc : ρ.card = k := by
      have hAc : A.1.card = 2 := Finset.card_pair hxy
      have hFc : F.1.card = k + 1 := hF₀c
      omega
    have hρ₁ : ρ ∈ N₁ := mem_barycentricNhds_iff.mpr ⟨hρsd, fun σ hσ ↦
      ⟨x, (hρAF σ hσ).1 (Finset.mem_insert_self x {y}), hxS⟩⟩
    have hρ₂ : ρ ∈ N₂ := mem_barycentricNhds_iff.mpr ⟨hρsd, fun σ hσ ↦
      ⟨y, (hρAF σ hσ).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)), hySc⟩⟩
    obtain ⟨η₁, hη₁, hρη₁, hη₁c⟩ := hN₁_pure.exists_coface hρ₁
    obtain ⟨η₂, hη₂, hρη₂, hη₂c⟩ := hN₂_pure.exists_coface hρ₂
    have hη₂_not : η₂ ∉ N₁.incidentFacets k ρ := fun hmem ↦
      disjoint_facets_barycentricNhds_compl (fun _ hσ ↦ hK.card_le hσ) S hη₂c
        ⟨(mem_incidentFacets_iff.mp hmem).1, hη₂⟩
    have hpair_sub : insert η₂ (N₁.incidentFacets k ρ) ⊆ M.incidentFacets k ρ :=
      Set.insert_subset (mem_incidentFacets_iff.mpr ⟨barycentricNhds_le K Sᶜ hη₂, hρη₂, hη₂c⟩)
        fun _ h ↦ mem_incidentFacets_iff.mpr
          ⟨barycentricNhds_le K S (mem_incidentFacets_iff.mp h).1, (mem_incidentFacets_iff.mp h).2⟩
    have henc_le2 : (insert η₂ (N₁.incidentFacets k ρ)).encard ≤ 2 :=
      (Set.encard_mono hpair_sub).trans
        ((isWeakPseudomanifold_iff.mp hMw).2 (isRidge_iff.mpr ⟨barycentricNhds_le K S hρ₁, hρc⟩))
    rw [Set.encard_insert_of_notMem hη₂_not] at henc_le2
    have henc_ge1 : 1 ≤ (N₁.incidentFacets k ρ).encard :=
      Set.one_le_encard_iff_nonempty.mpr ⟨η₁, mem_incidentFacets_iff.mpr ⟨hη₁, hρη₁, hη₁c⟩⟩
    have henc1 : (N₁.incidentFacets k ρ).encard = 1 := by
      by_cases hfin_inc : (N₁.incidentFacets k ρ).Finite
      · rw [← hfin_inc.cast_ncard_eq] at henc_le2 henc_ge1 ⊢
        have hle_nat : (N₁.incidentFacets k ρ).ncard + 1 ≤ 2 := by exact_mod_cast henc_le2
        have hge_nat : 1 ≤ (N₁.incidentFacets k ρ).ncard := by exact_mod_cast henc_ge1
        exact_mod_cast (by omega : (N₁.incidentFacets k ρ).ncard = 1)
      · rw [Set.Infinite.encard_eq hfin_inc] at henc_le2
        exact absurd henc_le2 (by decide)
    exact ⟨hτne, ρ, isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨hρ₁, hρc⟩, henc1⟩, hτρ⟩
  · rintro ⟨hτne, ρ, hρ_bdry, hτρ⟩
    obtain ⟨hρ_rid, henc1⟩ := isBoundaryRidge_iff.mp hρ_bdry
    obtain ⟨hρ₁, hρc⟩ := isRidge_iff.mp hρ_rid
    have hτ₁ : τ ∈ N₁ := (N₁.isRelLowerSet_faces hρ₁).2 hτρ hτne
    have hρM_int : M.IsInteriorRidge k ρ :=
      (hMw.isBoundaryRidge_or_isInteriorRidge
        (isRidge_iff.mpr ⟨barycentricNhds_le K S hρ₁, hρc⟩)).resolve_left
        (pseudomanifoldBoundary_eq_bot_iff.mp hMbot ρ)
    obtain ⟨_, ηa, ηb, hne_ab, hsetM⟩ := isInteriorRidge_iff_exists_pair.mp hρM_int
    have hnot_both : ¬ (ηa ∈ N₁.incidentFacets k ρ ∧ ηb ∈ N₁.incidentFacets k ρ) := by
      rintro ⟨ha, hb⟩
      have hsub : ({ηa, ηb} : Set _) ⊆ N₁.incidentFacets k ρ := by
        rintro z (rfl | rfl)
        · exact ha
        · exact hb
      have h2le : (2 : ℕ∞) ≤ (N₁.incidentFacets k ρ).encard := by
        simpa [Set.encard_pair hne_ab] using Set.encard_mono hsub
      rw [henc1] at h2le
      exact absurd h2le (by decide)
    obtain ⟨hηa_M, hρηa, hηa_c⟩ :=
      mem_incidentFacets_iff.mp (hsetM.symm ▸ Set.mem_insert ηa {ηb})
    obtain ⟨hηb_M, hρηb, hηb_c⟩ :=
      mem_incidentFacets_iff.mp (hsetM.symm ▸ Set.mem_insert_of_mem ηa (Set.mem_singleton ηb))
    have hex_N₂ : ∃ η ∈ N₂, ρ ⊆ η := by
      by_cases ha₁ : ηa ∈ N₁.incidentFacets k ρ
      · have hb_not : ηb ∉ N₁.incidentFacets k ρ := fun hb₁ ↦ hnot_both ⟨ha₁, hb₁⟩
        have hb_notN₁ : ηb ∉ N₁ := fun h ↦ hb_not (mem_incidentFacets_iff.mpr ⟨h, hρηb, hηb_c⟩)
        have hb_sup : ηb ∈ N₁ ⊔ N₂ := by
          rw [barycentricNhds_sup_compl]
          exact hηb_M
        exact ⟨ηb, (mem_sup.mp hb_sup).resolve_left hb_notN₁, hρηb⟩
      · have ha_notN₁ : ηa ∉ N₁ := fun h ↦ ha₁ (mem_incidentFacets_iff.mpr ⟨h, hρηa, hηa_c⟩)
        have ha_sup : ηa ∈ N₁ ⊔ N₂ := by
          rw [barycentricNhds_sup_compl]
          exact hηa_M
        exact ⟨ηa, (mem_sup.mp ha_sup).resolve_left ha_notN₁, hρηa⟩
    obtain ⟨η, hη₂, hρη⟩ := hex_N₂
    exact ⟨hτ₁, (N₂.isRelLowerSet_faces hη₂).2 (hτρ.trans hρη) hτne⟩

/-- **Right boundary identity for complementary barycentric neighborhoods**: if
`barycentricSubdivision K` is a closed weak `k`-pseudomanifold (`1 ≤ k`), then
`barycentricNhds K S ⊓ barycentricNhds K Sᶜ = (barycentricNhds K Sᶜ).pseudomanifoldBoundary k`. -/
theorem barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_right {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hM : ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsClosedWeakPseudomanifold k)
    (S : Set ι) :
    barycentricNhds K S ⊓ barycentricNhds K Sᶜ =
      (barycentricNhds K Sᶜ).pseudomanifoldBoundary k := by
  have h := barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_left hk hM Sᶜ
  rwa [compl_compl, inf_comm] at h

/-- Complementary barycentric neighborhoods in a closed weak `k`-pseudomanifold subdivision share
the same `k`-dimensional pseudomanifold boundary. -/
theorem pseudomanifoldBoundary_barycentricNhds_compl {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hM : ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsClosedWeakPseudomanifold k)
    (S : Set ι) :
    (barycentricNhds K S).pseudomanifoldBoundary k =
      (barycentricNhds K Sᶜ).pseudomanifoldBoundary k := by
  rw [← barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_left hk hM S,
    ← barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_right hk hM S]

/-- **Combined pseudomanifold boundary identity for complementary barycentric neighborhoods**. -/
theorem barycentricNhds_inf_compl_eq_pseudomanifoldBoundary {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hM : ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsClosedWeakPseudomanifold k)
    (S : Set ι) :
    barycentricNhds K S ⊓ barycentricNhds K Sᶜ =
        (barycentricNhds K S).pseudomanifoldBoundary k ∧
      (barycentricNhds K S).pseudomanifoldBoundary k =
        (barycentricNhds K Sᶜ).pseudomanifoldBoundary k :=
  ⟨barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_left hk hM S,
    pseudomanifoldBoundary_barycentricNhds_compl hk hM S⟩

end ComplementaryPartition

/-! ### 3. One-vertex insertion decomposition and link-restriction isomorphism in `sd X` -/

section InsertVertexLink

/-- **One-vertex insertion formula for `barycentricNhds`**: for any active vertex `{v} ∈ X` and set
`W : Set ι`, adjoining `v` to `W` adjoins the closed star of `{⟨{v}, hv⟩}` in
`barycentricSubdivision X`. -/
theorem barycentricNhds_insert {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) (W : Set ι) {v : ι}
    (hv : ({v} : Finset ι) ∈ X) :
    barycentricNhds X (insert v W) =
      barycentricNhds X W ⊔
        closedStar ((barycentricSubdivision X).toPreAbstractSimplicialComplex) {⟨{v}, hv⟩} := by
  let bv : Face X := ⟨{v}, hv⟩
  refine le_antisymm ?_ (sup_le (barycentricNhds_mono (Set.subset_insert v W)) ?_)
  · intro ρ hρ
    obtain ⟨hρsd, hρvW⟩ := mem_barycentricNhds_iff.mp hρ
    obtain ⟨hρne, hchain⟩ := mem_barycentricSubdivision_iff'.mp hρsd
    obtain ⟨τ₀, hτ₀ρ, _, _, hτ₀_sub, _⟩ := exists_min_max_of_mem_barycentricSubdivision hρsd
    obtain ⟨x, hxτ₀, hxvW⟩ := hρvW τ₀ hτ₀ρ
    rcases Set.mem_insert_iff.mp hxvW with rfl | hxW
    · refine Or.inr (mem_closedStar.mpr ⟨hρsd, ?_⟩)
      change ρ ∪ {bv} ∈ barycentricSubdivision X
      rw [mem_barycentricSubdivision_iff']
      refine ⟨hρne.mono subset_union_left, fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_union.mp ha with haρ | habv
      · rcases Finset.mem_union.mp hb with hbρ | hbbv
        · exact hchain a haρ b hbρ
        · rw [Finset.mem_singleton.mp hbbv]
          exact Or.inr (Finset.singleton_subset_iff.mpr (hτ₀_sub a haρ hxτ₀))
      · rw [Finset.mem_singleton.mp habv]
        rcases Finset.mem_union.mp hb with hbρ | hbbv
        · exact Or.inl (Finset.singleton_subset_iff.mpr (hτ₀_sub b hbρ hxτ₀))
        · rw [Finset.mem_singleton.mp hbbv]
          exact Or.inl Subset.rfl
    · exact Or.inl (mem_barycentricNhds_iff.mpr ⟨hρsd, fun σ hσ ↦ ⟨x, hτ₀_sub σ hσ hxτ₀, hxW⟩⟩)
  · intro ρ hρ
    obtain ⟨hρsd, hρbv⟩ := mem_closedStar.mp hρ
    have hchain := (mem_barycentricSubdivision_iff'.mp hρbv).2
    refine mem_barycentricNhds_iff.mpr ⟨hρsd, fun σ hσ ↦ ?_⟩
    have hcmp := hchain σ (Finset.mem_union_left _ hσ) bv
      (Finset.mem_union_right _ (Finset.mem_singleton_self bv))
    have hvσ : v ∈ σ.1 := by
      rcases hcmp with hle | hge
      · obtain ⟨y, hy⟩ := (X.isRelLowerSet_faces σ.2).1
        exact Finset.mem_singleton.mp (hle hy) ▸ hy
      · exact hge (Finset.mem_singleton_self v)
    exact ⟨v, hvσ, Set.mem_insert v W⟩

/-- When `v ∉ W`, intersecting `barycentricNhds X W` with `closedStar sdX {⟨{v}, hv⟩}` equals
intersecting `barycentricNhds X W` with `link sdX {⟨{v}, hv⟩}`. -/
theorem barycentricNhds_inf_closedStar_singleton_eq_inf_link {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) {W : Set ι} {v : ι}
    (hvW : v ∉ W) (hv : ({v} : Finset ι) ∈ X) :
    barycentricNhds X W ⊓
        closedStar ((barycentricSubdivision X).toPreAbstractSimplicialComplex) {⟨{v}, hv⟩} =
      barycentricNhds X W ⊓
        link ((barycentricSubdivision X).toPreAbstractSimplicialComplex) {⟨{v}, hv⟩} := by
  let bv : Face X := ⟨{v}, hv⟩
  refine le_antisymm ?_ (inf_le_inf_left _ link_le_closedStar)
  intro ρ hρ
  obtain ⟨hρW, hρst⟩ := mem_inf.mp hρ
  obtain ⟨hρsd, hρbv⟩ := mem_closedStar.mp hρst
  refine mem_inf.mpr ⟨hρW, mem_link.mpr
    ⟨hρsd, Finset.disjoint_singleton_right.mpr fun hmem ↦ ?_, hρbv⟩⟩
  obtain ⟨x, hxbv, hxW⟩ := (mem_barycentricNhds_iff.mp hρW).2 bv hmem
  exact hvW (Finset.mem_singleton.mp hxbv ▸ hxW)

/-- When `v ∉ W`, the intersection `barycentricNhds X W ⊓ closedStar sdX {⟨{v}, hv⟩}` lies inside
`link sdX {⟨{v}, hv⟩}`. -/
theorem barycentricNhds_inf_closedStar_singleton_le_link {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) {W : Set ι} {v : ι}
    (hvW : v ∉ W) (hv : ({v} : Finset ι) ∈ X) :
    barycentricNhds X W ⊓
        closedStar ((barycentricSubdivision X).toPreAbstractSimplicialComplex) {⟨{v}, hv⟩} ≤
      link ((barycentricSubdivision X).toPreAbstractSimplicialComplex) {⟨{v}, hv⟩} := by
  rw [barycentricNhds_inf_closedStar_singleton_eq_inf_link X hvW hv]
  exact inf_le_right

/-- Canonical vertex map `Face (link X {v}) → Face X` sending a link face `η` to `insert v η.1`. -/
def insertVertexFace {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) (v : ι)
    (η : Face (link X {v})) : Face X :=
  ⟨insert v η.1, by
    have h := (mem_link_nonempty.mp η.2).2.2
    rwa [Finset.union_comm, Finset.singleton_union] at h⟩

/-- Underlying finite vertex set of `insertVertexFace X v η`. -/
@[simp]
theorem insertVertexFace_coe {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) (v : ι) (η : Face (link X {v})) :
    (insertVertexFace X v η).1 = insert v η.1 :=
  rfl

/-- `insertVertexFace X v` is injective. -/
theorem injective_insertVertexFace {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) (v : ι) :
    Function.Injective (insertVertexFace X v) := by
  intro η₁ η₂ h
  apply Subtype.ext
  have hins : insert v η₁.1 = insert v η₂.1 := Subtype.mk.inj h
  have hv₁ : v ∉ η₁.1 := Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp η₁.2).2.1
  have hv₂ : v ∉ η₂.1 := Finset.disjoint_singleton_right.mp (mem_link_nonempty.mp η₂.2).2.1
  have her : (insert v η₁.1).erase v = (insert v η₂.1).erase v := congrArg (·.erase v) hins
  rwa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] at her

/-- **Link-restriction isomorphism in `barycentricSubdivision`**: for `v ∉ W` and `{v} ∈ X`,
mapping `barycentricNhds (link X {v}) W` along the injective relabeling `insertVertexFace X v`
identifies it with `barycentricNhds X W ⊓ closedStar sdX {⟨{v}, hv⟩}`. -/
theorem map_insertVertexFace_barycentricNhds_link {ι : Type*} [DecidableEq ι]
    (X : PreAbstractSimplicialComplex ι) {W : Set ι} {v : ι}
    (hvW : v ∉ W) (hv : ({v} : Finset ι) ∈ X) :
    (barycentricNhds (link X {v}) W).map (insertVertexFace X v) =
      barycentricNhds X W ⊓
        closedStar ((barycentricSubdivision X).toPreAbstractSimplicialComplex) {⟨{v}, hv⟩} := by
  let bv : Face X := ⟨{v}, hv⟩
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_map_iff, mem_inf, mem_barycentricNhds_iff, mem_closedStar]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hτsd, hτW⟩ := mem_barycentricNhds_iff.mp hτ
    obtain ⟨hτne, hτchain⟩ := mem_barycentricSubdivision_iff'.mp hτsd
    have hρsd : τ.image (insertVertexFace X v) ∈ barycentricSubdivision X := by
      rw [mem_barycentricSubdivision_iff']
      refine ⟨hτne.image _, fun a ha b hb ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact (hτchain x hx y hy).imp
        (Finset.insert_subset_insert v) (Finset.insert_subset_insert v)
    refine ⟨⟨hρsd, fun σ hσ ↦ ?_⟩, hρsd, ?_⟩
    · obtain ⟨η, hητ, rfl⟩ := Finset.mem_image.mp hσ
      obtain ⟨w, hwη, hwW⟩ := hτW η hητ
      exact ⟨w, Finset.mem_insert_of_mem hwη, hwW⟩
    · change τ.image (insertVertexFace X v) ∪ {bv} ∈ barycentricSubdivision X
      rw [mem_barycentricSubdivision_iff']
      refine ⟨(hτne.image _).mono subset_union_left, fun a ha b hb ↦ ?_⟩
      rcases Finset.mem_union.mp ha with ha' | habv
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha'
        rcases Finset.mem_union.mp hb with hb' | hbbv
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb'
          exact (hτchain x hx y hy).imp
            (Finset.insert_subset_insert v) (Finset.insert_subset_insert v)
        · rw [Finset.mem_singleton.mp hbbv]
          exact Or.inr (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v x.1))
      · rw [Finset.mem_singleton.mp habv]
        rcases Finset.mem_union.mp hb with hb' | hbbv
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb'
          exact Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v y.1))
        · rw [Finset.mem_singleton.mp hbbv]
          exact Or.inl Subset.rfl
  · rintro ⟨⟨hρsd, hρW⟩, _, hρbv⟩
    obtain ⟨hρne, hchain⟩ := mem_barycentricSubdivision_iff'.mp hρsd
    have hchain_bv := (mem_barycentricSubdivision_iff'.mp hρbv).2
    have hmem_lk : ∀ σ ∈ ρ, v ∈ σ.1 ∧ σ.1.erase v ∈ link X {v} ∧
        (((σ.1.erase v : Finset ι) : Set ι) ∩ W).Nonempty := by
      intro σ hσ
      obtain ⟨w, hwσ, hwW⟩ := hρW σ hσ
      have hwv : w ≠ v := fun heq ↦ hvW (heq ▸ hwW)
      have hcmp := hchain_bv σ (Finset.mem_union_left _ hσ) bv
        (Finset.mem_union_right _ (Finset.mem_singleton_self bv))
      have hvσ : v ∈ σ.1 :=
        hcmp.elim (fun hle ↦ False.elim (hwv (Finset.mem_singleton.mp (hle hwσ))))
          (fun hge ↦ hge (Finset.mem_singleton_self v))
      have hw_er : w ∈ σ.1.erase v := Finset.mem_erase.mpr ⟨hwv, hwσ⟩
      refine ⟨hvσ, mem_link_nonempty.mpr ⟨⟨w, hw_er⟩,
        Finset.disjoint_singleton_right.mpr (Finset.notMem_erase v σ.1), ?_⟩,
        ⟨w, hw_er, hwW⟩⟩
      rw [Finset.union_singleton, Finset.insert_erase hvσ]
      exact σ.2
    let τ : Finset (Face (link X {v})) :=
      ρ.attach.image fun σ ↦ ⟨σ.1.1.erase v, (hmem_lk σ.1 σ.2).2.1⟩
    refine ⟨τ, mem_barycentricNhds_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_barycentricSubdivision_iff']
      refine ⟨hρne.attach.image _, fun x hx y hy ↦ ?_⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hchain u.1 u.2 w.1 w.2).imp (Finset.erase_subset_erase v) (Finset.erase_subset_erase v)
    · intro η hη
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hη
      exact (hmem_lk σ.1 σ.2).2.2
    · rw [Finset.image_image]
      refine (Finset.image_congr fun σ _ ↦ ?_).trans ρ.attach_image_val
      exact Subtype.ext (Finset.insert_erase (hmem_lk σ.1 σ.2).1)

end InsertVertexLink

/-! ### 4. Concrete benchmark witness on `Fin 3` -/

section Witness

/-- **Hollow-triangle barycentric neighborhood witness (`Fin 3`)**: on the `1`-sphere
`K = simplexBoundary univ` on `Fin 3` with `S = ({0, 1} : Set (Fin 3))`:
1. `K` itself is NOT non-evasive,
2. both `barycentricNhds K S` and `barycentricNhds K Sᶜ` ARE non-evasive (with vanishing
   order-free reduced Betti numbers in all degrees), and
3. `barycentricNhds K S` and `barycentricNhds K Sᶜ` cover `barycentricSubdivision K` and meet
   along their common `1`-dimensional pseudomanifold boundary. -/
theorem nonEvasive_barycentricNhds_fin3_witness :
    let K : PreAbstractSimplicialComplex (Fin 3) :=
      simplexBoundary (Finset.univ : Finset (Fin 3))
    let S : Set (Fin 3) := ({0, 1} : Finset (Fin 3))
    ¬ K.NonEvasive ∧
    (barycentricNhds K S).NonEvasive ∧
    (barycentricNhds K Sᶜ).NonEvasive ∧
    (∀ d : ℕ, PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
      (barycentricNhds K S).toActiveComplex (ZMod 2) d = 0) ∧
    barycentricNhds K S ⊔ barycentricNhds K Sᶜ =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex ∧
    barycentricNhds K S ⊓ barycentricNhds K Sᶜ =
      (barycentricNhds K S).pseudomanifoldBoundary 1 ∧
    (barycentricNhds K S).pseudomanifoldBoundary 1 =
      (barycentricNhds K Sᶜ).pseudomanifoldBoundary 1 := by
  intro K S
  have hKfin : K.faces.Finite := finite_faces_simplexBoundary _
  have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ K := by
    change ({0, 1} : Finset (Fin 3)) ∈ simplexBoundary Finset.univ
    rw [mem_simplexBoundary]
    exact ⟨by decide, by decide⟩
  have hS_ne : (barycentricNhds K S).NonEvasive :=
    nonEvasive_barycentricNhds_coe_of_mem hKfin h01_mem
  have hSc_eq : Sᶜ = (({2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext x
    change x ∉ ({0, 1} : Finset (Fin 3)) ↔ x ∈ ({2} : Finset (Fin 3))
    fin_cases x
    · decide
    · decide
    · decide
  have h2_mem : ({2} : Finset (Fin 3)) ∈ K := by
    change ({2} : Finset (Fin 3)) ∈ simplexBoundary Finset.univ
    rw [mem_simplexBoundary]
    exact ⟨by decide, by decide⟩
  have hSc_ne : (barycentricNhds K Sᶜ).NonEvasive := by
    rw [hSc_eq]
    exact nonEvasive_barycentricNhds_coe_of_mem hKfin h2_mem
  have hclosed :
      ((barycentricSubdivision K).toPreAbstractSimplicialComplex).IsClosedWeakPseudomanifold 1 :=
    (isClosedWeakPseudomanifold_simplexBoundary (by decide)).barycentricSubdivision_of_one_le
      (by decide)
  obtain ⟨hbdry1, hbdry2⟩ :=
    barycentricNhds_inf_compl_eq_pseudomanifoldBoundary (by decide : 1 ≤ 1) hclosed S
  exact ⟨nonEvasive_fin3_witness.2.2, hS_ne, hSc_ne,
    fun d ↦ hS_ne.orderFreeReducedBetti_eq_zero (ZMod 2) d,
    barycentricNhds_sup_compl K S, hbdry1, hbdry2⟩

end Witness

end PreAbstractSimplicialComplex
