/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.RadiusTwoCore

/-!
# Complete-Equipartite Template Step for Universal Radius-Two Trees

This module proves the complete-equipartite inductive step (`p → p + 1`, for `p ≥ 2`) for
universal radius-two trees `SimpleGraph.radiusTwoTree` under standard Lean axioms only, using a
greedy template extraction and an eight-stage bounded-out-degree cleaning hierarchy followed by a
product coloring decomposition.

## Main results

- `PaperLib.SimpleGraph.exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph_succ`

## References

- H. A. Kierstead and S. G. Penrice, *Radius two trees specify $\chi$-bounded classes*,
  J. Combin. Theory Ser. B **60** (1994), 305–325.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*,
  J. Graph Theory **95** (2020), 473–504.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PrivateHelpers

variable {V : Type*}

private lemma ncard_rel_out_eq_card_filter {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (R : ι → ι → Prop) [DecidableRel R] (x : ι) :
    ({y ∈ (I : Set ι) | y ≠ x ∧ R x y} : Set ι).ncard =
      (I.filter (fun y ↦ y ≠ x ∧ R x y)).card := by
  have h : ({y ∈ (I : Set ι) | y ≠ x ∧ R x y} : Set ι) =
      ((I.filter (fun y ↦ y ≠ x ∧ R x y) : Finset ι) : Set ι) := by
    ext y; simp
  rw [h, Set.ncard_coe_finset]

private lemma exists_subset_indep_image_of_injOn {ι : Type*}
    {G : SimpleGraph V} {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hcf : G.CliqueFree r)
    {I : Finset ι} {f : ι → V} (hf : Set.InjOn f I)
    (hI : (r + k - 2).choose (r - 1) ≤ I.card) :
    ∃ J ⊆ I, J.card = k ∧ ∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj (f i) (f j) := by
  classical
  have hcard : (r + k - 2).choose (r - 1) ≤ (I.image f).card := by
    rwa [Finset.card_image_of_injOn hf]
  obtain ⟨B, hBsub, hBind, hBcard⟩ := exists_isNIndepSet_subset_of_cliqueFree hr hk hcf hcard
  let J : Finset ι := I.filter (fun i ↦ f i ∈ B)
  have hJsub : J ⊆ I := Finset.filter_subset _ _
  have hJimg : J.image f = B := by
    ext v; simp only [Finset.mem_image, J, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, h⟩, e⟩ ↦ e ▸ h, fun hv ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hBsub hv); exact ⟨i, ⟨hi, hv⟩, rfl⟩⟩
  have hJcard : J.card = k := by
    have h1 := Finset.card_image_of_injOn (hf.mono (by exact_mod_cast hJsub))
    rw [hJimg, hBcard] at h1; exact h1.symm
  exact ⟨J, hJsub, hJcard, fun i hi j hj hadj ↦
    hBind (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hadj.ne hadj⟩

private lemma card_biUnion_le_card_mul {α β : Type*} [DecidableEq β] {A : Finset α}
    {f : α → Finset β} {k : ℕ} (h : ∀ a ∈ A, (f a).card ≤ k) :
    (A.biUnion f).card ≤ A.card * k :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum h).trans (by simp))

private lemma exists_pigeonhole_filter {α β : Type*} [DecidableEq α]
    {A : Finset α} {B : Finset β} {f : β → α} {k : ℕ} (hA : A.Nonempty)
    (hf : ∀ b ∈ B, f b ∈ A) (hcard : A.card * k ≤ B.card) :
    ∃ a ∈ A, k ≤ (B.filter (fun b ↦ f b = a)).card := by
  classical
  by_contra hall
  push Not at hall
  have hsum : B.card ≤ ∑ a ∈ A, (B.filter (fun b ↦ f b = a)).card :=
    (Finset.card_le_card fun b hb ↦ Finset.mem_biUnion.mpr
      ⟨f b, hf b hb, by simp [hb]⟩).trans Finset.card_biUnion_le
  have hlt := Finset.sum_lt_sum_of_nonempty hA hall
  rw [Finset.sum_const, smul_eq_mul] at hlt
  omega

/-- Lift a `CompleteEquipartiteSubgraph` of `G.induce S` to `G` with all vertices inside `S`. -/
private noncomputable def liftCompleteEquipartiteSubgraph {G : SimpleGraph V} {S : Set V}
    {p t : ℕ} (ht : 1 ≤ t) (K : (G.induce S).CompleteEquipartiteSubgraph p t) :
    {K' : G.CompleteEquipartiteSubgraph p t // ∀ P ∈ K'.parts, ∀ v ∈ P, v ∈ S} := by
  classical
  let lift : Finset S → Finset V := fun P ↦ P.map (Function.Embedding.subtype _)
  have hlift_inj : Set.InjOn lift K.parts := fun _ _ _ _ h ↦
    Finset.map_injective (Function.Embedding.subtype _) h
  refine ⟨⟨K.parts.image lift,
    Or.inl (by rw [Finset.card_image_of_injOn hlift_inj, K.card_parts.resolve_right (by omega)]),
    fun {P} hP ↦ by
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      simpa [lift] using K.card_mem_parts hQ,
    fun P₁ hP₁ P₂ hP₂ hne u hu v hv ↦ by
      obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hP₁
      obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp hP₂
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact K.isCompleteBetween hQ₁ hQ₂ (fun h ↦ hne (congrArg lift h)) hu' hv'⟩,
    fun P hP v hv ↦ by
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨⟨v, hvS⟩, _, rfl⟩ := Finset.mem_map.mp hv; exact hvS⟩

/-- A complete `p`-partite equipartite subgraph of width `w` whose parts are independent sets. -/
private structure StableCore (G : SimpleGraph V) (p w : ℕ) where
  core : G.CompleteEquipartiteSubgraph p w
  indep : ∀ A ∈ core.parts, G.IsIndepSet (A : Set V)

private lemma StableCore.card_parts {G : SimpleGraph V} {p w : ℕ} (C : StableCore G p w)
    (hw : 1 ≤ w) : C.core.parts.card = p :=
  C.core.card_parts.resolve_right (by omega)

private lemma StableCore.exists_other_part {G : SimpleGraph V} {p w : ℕ} (C : StableCore G p w)
    (hp : 2 ≤ p) (hw : 1 ≤ w) {A : Finset V} :
    ∃ B ∈ C.core.parts, B ≠ A :=
  Finset.exists_mem_ne (by rw [C.card_parts hw]; omega) A

private lemma exists_stableCore_of_completeEquipartiteGraph_induce
    {G : SimpleGraph V} {p w Nω : ℕ} (hNω : 1 ≤ Nω) (hw : 1 ≤ w) (hcf : G.CliqueFree Nω)
    {R : Finset V}
    (hK : completeEquipartiteGraph p ((Nω + w - 2).choose (Nω - 1)) ⊑ G.induce (R : Set V)) :
    ∃ C : StableCore G p w, C.core.verts ⊆ R := by
  classical
  let W : ℕ := (Nω + w - 2).choose (Nω - 1)
  have hW : 1 ≤ W := Nat.choose_pos (by omega)
  obtain ⟨K0⟩ := completeEquipartiteGraph_isContained_iff.mp hK
  obtain ⟨K, hKR⟩ := liftCompleteEquipartiteSubgraph hW K0
  have hex : ∀ A ∈ K.parts, ∃ B : Finset V, B ⊆ A ∧ G.IsNIndepSet w B := fun A hA ↦
    exists_isNIndepSet_subset_of_cliqueFree hNω hw hcf (by rw [K.card_mem_parts hA])
  let pick : Finset V → Finset V := fun A ↦ if hA : A ∈ K.parts then (hex A hA).choose else ∅
  have hsub : ∀ A ∈ K.parts, pick A ⊆ A := fun A hA ↦ by
    simpa [pick, hA] using (hex A hA).choose_spec.1
  have hind : ∀ A ∈ K.parts, G.IsNIndepSet w (pick A) := fun A hA ↦ by
    simpa [pick, hA] using (hex A hA).choose_spec.2
  have hinj : Set.InjOn pick K.parts := by
    intro A₁ hA₁ A₂ hA₂ heq
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(hind A₁ hA₁).2]; omega : 0 < (pick A₁).card)
    exact Finset.disjoint_left.mp (K.disjoint hA₁ hA₂ hne) (hsub A₁ hA₁ hx)
      (hsub A₂ hA₂ (heq ▸ hx))
  let K' : G.CompleteEquipartiteSubgraph p w :=
    { parts := K.parts.image pick
      card_parts := Or.inl (by
        rw [Finset.card_image_of_injOn hinj, K.card_parts.resolve_right (by omega)])
      card_mem_parts := fun {P} hP ↦ by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
        exact (hind A hA).2
      isCompleteBetween := fun P₁ hP₁ P₂ hP₂ hne u hu v hv ↦ by
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hP₂
        exact K.isCompleteBetween hA₁ hA₂ (fun h ↦ hne (congrArg pick h))
          (hsub A₁ hA₁ hu) (hsub A₂ hA₂ hv) }
  refine ⟨⟨K', fun P hP ↦ by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP; exact (hind A hA).1⟩, fun v hv ↦ ?_⟩
  obtain ⟨P, hP, hvP⟩ := K'.mem_verts.mp hv
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
  exact hKR A hA v (hsub A hA hvP)

/-- A template built around a `StableCore` together with external vertices having both many
neighbors and many non-neighbors in parts of the core. -/
private structure Tpl [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p w θ q : ℕ) where
  core : StableCore G p w
  verts : Finset V
  core_subset : core.core.verts ⊆ verts
  many_nbrs : ∀ v ∈ verts, v ∉ core.core.verts →
    ∃ A ∈ core.core.parts, θ ≤ (A.filter (G.Adj v)).card
  many_nonnbrs : ∀ v ∈ verts, v ∉ core.core.verts →
    ∃ A ∈ core.core.parts, q ≤ (A.filter (fun u ↦ ¬ G.Adj v u)).card

private lemma Tpl.colorable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w θ q t c : ℕ} (T : Tpl G p w θ q) (hw : 1 ≤ w) (ht : 1 ≤ t) (htθ : t ≤ θ)
    (hnot : ¬ (completeEquipartiteGraph (p + 1) t ⊑ G))
    (hcol : ∀ S : Set V, ¬ (completeEquipartiteGraph p t ⊑ G.induce S) →
      (G.induce S).Colorable c) :
    (G.induce (T.verts : Set V)).Colorable (p + p * w.choose t * c) := by
  classical
  have hcore_col : (G.induce (T.core.core.verts : Set V)).Colorable p := by
    have hsub : (T.core.core.verts : Set V) ⊆ ⋃ A ∈ T.core.core.parts, (A : Set V) := by
      intro v hv
      obtain ⟨A, hA, hvA⟩ := T.core.core.mem_verts.mp hv
      exact Set.mem_biUnion hA hvA
    have hpart_col : ∀ A ∈ T.core.core.parts, (G.induce (A : Set V)).Colorable 1 := fun A hA ↦
      ⟨Coloring.mk (fun _ ↦ (0 : Fin 1)) fun {u v} hadj _ ↦
        T.core.indep A hA u.2 v.2 (fun h ↦ hadj.ne (Subtype.ext h)) hadj⟩
    simpa [T.core.card_parts hw] using colorable_induce_of_subset_biUnion hsub hpart_col
  let I : Finset (Finset V) := T.core.core.parts.biUnion (fun A ↦ A.powersetCard t)
  let M : Finset V → Set V := fun S ↦ {v : V | ∀ u ∈ S, G.Adj u v}
  have hM_col : ∀ S ∈ I, (G.induce (M S)).Colorable c := by
    intro S hS
    obtain ⟨_, _, hSA⟩ := Finset.mem_biUnion.mp hS
    have hScard : S.card = t := (Finset.mem_powersetCard.mp hSA).2
    refine hcol (M S) fun hK ↦ hnot ?_
    obtain ⟨K0⟩ := completeEquipartiteGraph_isContained_iff.mp hK
    obtain ⟨K', hK'M⟩ := liftCompleteEquipartiteSubgraph ht K0
    exact completeEquipartiteGraph_succ_isContained_iff.mpr
      ⟨K', S, hScard, fun P hP u hu v hv ↦ (hK'M P hP u hu v hv).symm⟩
  have hext_sub : ((T.verts \ T.core.core.verts : Finset V) : Set V) ⊆ ⋃ S ∈ I, M S := by
    intro v hv
    obtain ⟨hvT, hvC⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨A, hA, hdeg⟩ := T.many_nbrs v hvT hvC
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (htθ.trans hdeg)
    refine Set.mem_biUnion (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_powersetCard.mpr
      ⟨hSsub.trans (Finset.filter_subset _ _), hScard⟩⟩) fun u hu ↦
      (Finset.mem_filter.mp (hSsub hu)).2.symm
  have hI_card : I.card ≤ p * w.choose t := by
    calc I.card ≤ ∑ A ∈ T.core.core.parts, (A.powersetCard t).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ T.core.core.parts, w.choose t := Finset.sum_congr rfl fun A hA ↦ by
          rw [Finset.card_powersetCard, T.core.core.card_mem_parts hA]
      _ = p * w.choose t := by rw [Finset.sum_const, T.core.card_parts hw, smul_eq_mul]
  have hext_col :
      (G.induce ((T.verts \ T.core.core.verts : Finset V) : Set V)).Colorable
        (p * w.choose t * c) :=
    (colorable_induce_of_subset_biUnion hext_sub hM_col).mono (by
      simpa using Nat.mul_le_mul_right c hI_card)
  refine colorable_induce_of_subset_union (fun v hv ↦ ?_) hcore_col hext_col
  by_cases h : v ∈ T.core.core.verts
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv, h⟩)

/-- An ordered, pairwise-disjoint sequence of templates indexed by a subset of `Fin n`. -/
private structure TplSeq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p w θ q : ℕ) where
  n : ℕ
  indices : Finset (Fin n)
  tpl : Fin n → Tpl G p w θ q
  pairwiseDisjoint : (indices : Set (Fin n)).PairwiseDisjoint (fun i ↦ (tpl i).verts)
  ordered : ∀ i ∈ indices, ∀ j ∈ indices, i < j → ∀ v ∈ (tpl j).verts,
    (∀ A ∈ (tpl i).core.core.parts, (A.filter (G.Adj v)).card < θ) ∨
    (∀ A ∈ (tpl i).core.core.parts, (A.filter (fun u ↦ ¬ G.Adj v u)).card < q)

private def TplSeq.vertexSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w θ q : ℕ} (S : TplSeq G p w θ q) : Finset V :=
  S.indices.biUnion (fun i ↦ (S.tpl i).verts)

private lemma TplSeq.mem_vertexSet [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w θ q : ℕ} (S : TplSeq G p w θ q) {v : V} :
    v ∈ S.vertexSet ↔ ∃ i ∈ S.indices, v ∈ (S.tpl i).verts := by
  simp [TplSeq.vertexSet]

private def TplSeq.restrict [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w θ q : ℕ} (S : TplSeq G p w θ q) (J : Finset (Fin S.n)) (hJ : J ⊆ S.indices) :
    TplSeq G p w θ q where
  n := S.n
  indices := J
  tpl := S.tpl
  pairwiseDisjoint := S.pairwiseDisjoint.subset hJ
  ordered := fun i hi j hj ↦ S.ordered i (hJ hi) j (hJ hj)

private lemma TplSeq.restrict_vertexSet_subset [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p w θ q : ℕ} (S : TplSeq G p w θ q) (J : Finset (Fin S.n))
    (hJ : J ⊆ S.indices) : (S.restrict J hJ).vertexSet ⊆ S.vertexSet :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hJ

private lemma TplSeq.not_mem_verts_of_ne [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p w θ q : ℕ} (S : TplSeq G p w θ q) {i j : Fin S.n}
    (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hne : i ≠ j) {v : V}
    (hv : v ∈ (S.tpl i).verts) : v ∉ (S.tpl j).verts :=
  Finset.disjoint_left.mp (S.pairwiseDisjoint hi hj hne) hv

private lemma TplSeq.not_mem_core_of_ne [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p w θ q : ℕ} (S : TplSeq G p w θ q) {i j : Fin S.n}
    (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hne : i ≠ j) {v : V}
    (hv : v ∈ (S.tpl i).verts) : v ∉ (S.tpl j).core.core.verts :=
  fun h ↦ S.not_mem_verts_of_ne hi hj hne hv ((S.tpl j).core_subset h)

private lemma TplSeq.colorable_of_cover_restrict [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p w θ q m C : ℕ} (S : TplSeq G p w θ q)
    (P : Fin m → Finset (Fin S.n)) (hsub : ∀ c, P c ⊆ S.indices)
    (hcov : ∀ i ∈ S.indices, ∃ c, i ∈ P c)
    (hcol : ∀ c, (G.induce ((S.restrict (P c) (hsub c)).vertexSet : Set V)).Colorable C) :
    (G.induce (S.vertexSet : Set V)).Colorable (m * C) := by
  have hunion : (S.vertexSet : Set V) ⊆
      ⋃ c ∈ (Finset.univ : Finset (Fin m)), ((S.restrict (P c) (hsub c)).vertexSet : Set V) := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := S.mem_vertexSet.mp hv
    obtain ⟨c, hc⟩ := hcov i hi
    exact Set.mem_biUnion (Finset.mem_univ c) ((S.restrict (P c) (hsub c)).mem_vertexSet.mpr
      ⟨i, hc, hvi⟩)
  simpa using colorable_induce_of_subset_biUnion hunion (fun c _ ↦ hcol c)

/-- Greedy extraction of a template sequence exhausting all stable `p`-cores of width `w` in `R`. -/
private lemma exists_tplSeq_exhaust [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w θ q : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) (R : Finset V) :
    ∃ S : TplSeq G p w θ q, S.vertexSet ⊆ R ∧
      ∀ C : StableCore G p w, ¬ (C.core.verts ⊆ R \ S.vertexSet) := by
  classical
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
    by_cases hC : ∃ C : StableCore G p w, C.core.verts ⊆ R
    · obtain ⟨C, hCR⟩ := hC
      let U : Finset V := C.core.verts ∪ R.filter (fun v ↦ v ∉ C.core.verts ∧
        (∃ A ∈ C.core.parts, θ ≤ (A.filter (G.Adj v)).card) ∧
        (∃ A ∈ C.core.parts, q ≤ (A.filter (fun u ↦ ¬ G.Adj v u)).card))
      have hCU : C.core.verts ⊆ U := Finset.subset_union_left
      have hUR : U ⊆ R := Finset.union_subset hCR (Finset.filter_subset _ _)
      let T : Tpl G p w θ q :=
        { core := C
          verts := U
          core_subset := hCU
          many_nbrs := fun v hv hvC ↦
            (Finset.mem_filter.mp ((Finset.mem_union.mp hv).resolve_left hvC)).2.2.1
          many_nonnbrs := fun v hv hvC ↦
            (Finset.mem_filter.mp ((Finset.mem_union.mp hv).resolve_left hvC)).2.2.2 }
      have hUpos : 0 < U.card :=
        (by rw [C.core.card_verts]; exact Nat.mul_pos (by omega) (by omega) :
          0 < C.core.verts.card).trans_le (Finset.card_le_card hCU)
      have hR'lt : (R \ U).card < k := by
        rw [← hcard, Finset.card_sdiff_of_subset hUR]
        have := Finset.card_le_card hUR
        omega
      obtain ⟨S', hS'sub, hS'ex⟩ := ih (R \ U).card hR'lt (R \ U) rfl
      let emb : Fin S'.n ↪ Fin (S'.n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      let S : TplSeq G p w θ q :=
        { n := S'.n + 1
          indices := insert 0 (S'.indices.map emb)
          tpl := Fin.cons T S'.tpl
          pairwiseDisjoint := by
            intro i hi j hj hne
            rcases Finset.mem_insert.mp hi with rfl | hi' <;>
              rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact (hne rfl).elim
            · obtain ⟨j', hj'I, rfl⟩ := Finset.mem_map.mp hj'
              exact Finset.disjoint_left.mpr fun v hvU hvj ↦
                (Finset.mem_sdiff.mp (hS'sub (S'.mem_vertexSet.mpr ⟨j', hj'I, hvj⟩))).2 hvU
            · obtain ⟨i', hi'I, rfl⟩ := Finset.mem_map.mp hi'
              exact Finset.disjoint_left.mpr fun v hvi hvU ↦
                (Finset.mem_sdiff.mp (hS'sub (S'.mem_vertexSet.mpr ⟨i', hi'I, hvi⟩))).2 hvU
            · obtain ⟨i', hi'I, rfl⟩ := Finset.mem_map.mp hi'
              obtain ⟨j', hj'I, rfl⟩ := Finset.mem_map.mp hj'
              simpa [Function.onFun, emb] using
                S'.pairwiseDisjoint hi'I hj'I (fun h ↦ hne (congrArg emb h))
          ordered := by
            intro i hi j hj hij v hv
            rcases Finset.mem_insert.mp hi with rfl | hi' <;>
              rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact (lt_irrefl _ hij).elim
            · obtain ⟨j', hj'I, rfl⟩ := Finset.mem_map.mp hj'
              simp only [emb, Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ] at hv ⊢
              obtain ⟨hvR, hvU⟩ :=
                Finset.mem_sdiff.mp (hS'sub (S'.mem_vertexSet.mpr ⟨j', hj'I, hv⟩))
              have hnot : ¬ ((∃ A ∈ C.core.parts, θ ≤ (A.filter (G.Adj v)).card) ∧
                  (∃ A ∈ C.core.parts, q ≤ (A.filter (fun u ↦ ¬ G.Adj v u)).card)) := fun h ↦
                hvU (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨hvR, fun hc ↦ hvU (hCU hc), h⟩))
              push Not at hnot
              by_cases h1 : ∀ A ∈ C.core.parts, (A.filter (G.Adj v)).card < θ
              · exact Or.inl h1
              · push Not at h1; exact Or.inr (hnot h1)
            · exact (Fin.not_lt_zero _ hij).elim
            · obtain ⟨i', hi'I, rfl⟩ := Finset.mem_map.mp hi'
              obtain ⟨j', hj'I, rfl⟩ := Finset.mem_map.mp hj'
              simp only [emb, Function.Embedding.coeFn_mk, Fin.cons_succ] at hv ⊢
              exact S'.ordered i' hi'I j' hj'I (Fin.succ_lt_succ_iff.mp hij) v hv }
      have hSverts : S.vertexSet = U ∪ S'.vertexSet := by
        ext v
        simp only [TplSeq.mem_vertexSet, S, Finset.mem_insert, Finset.mem_map, emb,
          Function.Embedding.coeFn_mk, Finset.mem_union]
        constructor
        · rintro ⟨_, rfl | ⟨j, hj, rfl⟩, hv⟩
          · exact Or.inl hv
          · exact Or.inr ⟨j, hj, hv⟩
        · rintro (hv | ⟨j, hj, hv⟩)
          · exact ⟨0, Or.inl rfl, hv⟩
          · exact ⟨j.succ, Or.inr ⟨j, hj, rfl⟩, hv⟩
      refine ⟨S, by rw [hSverts]; exact Finset.union_subset hUR (hS'sub.trans Finset.sdiff_subset),
        fun C' hC' ↦ hS'ex C' fun v hv ↦ ?_⟩
      have h1 := hC' hv
      rw [hSverts] at h1
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at h1 ⊢
      exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩
    · exact ⟨⟨0, ∅, Fin.elim0, by simp, by simp⟩, by simp [TplSeq.vertexSet],
        fun C hC' ↦ hC ⟨C, by simpa [TplSeq.vertexSet] using hC'⟩⟩

end PrivateHelpers

section CleaningHierarchy

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Fewer than `t` vertices can have fewer than `q` non-neighbors in every part of a `StableCore`
of width `w ≥ t * q`, assuming `K_{t, …, t}` (`p + 1` parts) is excluded. -/
private lemma card_few_nonnbrs_lt {p w q t : ℕ} (hw : 1 ≤ w) (ht : 1 ≤ t) (hq : 1 ≤ q)
    (htq : t * q ≤ w) (hnot : ¬ (completeEquipartiteGraph (p + 1) t ⊑ G))
    (C : StableCore G p w) (X : Finset V) :
    (X.filter (fun v ↦ ∀ A ∈ C.core.parts, (A.filter (fun u ↦ ¬ G.Adj v u)).card < q)).card <
      t := by
  classical
  by_contra hge; push Not at hge
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
  have hex : ∀ A ∈ C.core.parts, ∃ A' ⊆ A, A'.card = t ∧ ∀ u ∈ A', ∀ v ∈ T, G.Adj u v := by
    intro A hA
    let Good : Finset V := A.filter (fun u ↦ ∀ v ∈ T, G.Adj u v)
    have hdiff : A \ Good ⊆ T.biUnion (fun v ↦ A.filter (fun u ↦ ¬ G.Adj v u)) := fun u hu ↦ by
      obtain ⟨huA, huG⟩ := Finset.mem_sdiff.mp hu
      have hne : ¬ ∀ v ∈ T, G.Adj u v := fun h ↦ huG (Finset.mem_filter.mpr ⟨huA, h⟩)
      push Not at hne
      obtain ⟨v, hvT, huv⟩ := hne
      exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_filter.mpr ⟨huA, fun h ↦ huv h.symm⟩⟩
    have hbad : (A \ Good).card ≤ t * (q - 1) :=
      (Finset.card_le_card hdiff).trans ((card_biUnion_le_card_mul fun v hv ↦
        Nat.le_sub_one_of_lt ((Finset.mem_filter.mp (hTsub hv)).2 A hA)).trans (by rw [hTcard]))
    have hGood : t ≤ Good.card := by
      have hsub : Good ⊆ A := Finset.filter_subset _ _
      have hsplit : Good.card + (A \ Good).card = w := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.add_sub_of_le (Finset.card_le_card hsub),
          C.core.card_mem_parts hA]
      have : (q - 1) + 1 = q := Nat.sub_add_cancel hq
      nlinarith
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hGood
    exact ⟨A', hA'sub.trans (Finset.filter_subset _ _), hA'card,
      fun u hu ↦ (Finset.mem_filter.mp (hA'sub hu)).2⟩
  let pick : Finset V → Finset V := fun A ↦ if hA : A ∈ C.core.parts then (hex A hA).choose else ∅
  have hspec : ∀ A ∈ C.core.parts, pick A ⊆ A ∧ (pick A).card = t ∧
      ∀ u ∈ pick A, ∀ v ∈ T, G.Adj u v := fun A hA ↦ by
    simpa [pick, hA] using (hex A hA).choose_spec
  have hinj : Set.InjOn pick C.core.parts := fun A₁ hA₁ A₂ hA₂ heq ↦ by
    by_contra hne
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [(hspec A₁ hA₁).2.1]; omega : 0 < (pick A₁).card)
    exact Finset.disjoint_left.mp (C.core.disjoint hA₁ hA₂ hne)
      ((hspec A₁ hA₁).1 hu) ((hspec A₂ hA₂).1 (heq ▸ hu))
  let K' : G.CompleteEquipartiteSubgraph p t :=
    { parts := C.core.parts.image pick
      card_parts := Or.inl (by rw [Finset.card_image_of_injOn hinj, C.card_parts hw])
      card_mem_parts := fun {P} hP ↦ by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP; exact (hspec A hA).2.1
      isCompleteBetween := fun P₁ hP₁ P₂ hP₂ hne u hu v hv ↦ by
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hP₂
        exact C.core.isCompleteBetween hA₁ hA₂ (fun h ↦ hne (congrArg pick h))
          ((hspec A₁ hA₁).1 hu) ((hspec A₂ hA₂).1 hv) }
  refine hnot (completeEquipartiteGraph_succ_isContained_iff.mpr ⟨K', T, hTcard,
    fun P hP u hu v hv ↦ ?_⟩)
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
  exact (hspec A hA).2.2 u hu v hv

/-! ### Stage 1: 1-Nice -/

variable [DecidableEq V]

private def TplSeq.IsOneNice {p w θ q : ℕ} (S : TplSeq G p w θ q) : Prop :=
  ∀ i ∈ S.indices, ∀ v ∈ S.vertexSet, v ∉ (S.tpl i).core.core.verts →
    ∃ A ∈ (S.tpl i).core.core.parts, q ≤ (A.filter (fun u ↦ ¬ G.Adj v u)).card

private lemma TplSeq.IsOneNice.card_filter_adj_lt_of_lt {p w θ q : ℕ} {S : TplSeq G p w θ q}
    (h1 : S.IsOneNice) {i j : Fin S.n} (hi : i ∈ S.indices) (hj : j ∈ S.indices) (hij : i < j)
    {v : V} (hv : v ∈ (S.tpl j).verts) {A : Finset V} (hA : A ∈ (S.tpl i).core.core.parts) :
    (A.filter (G.Adj v)).card < θ := by
  have hvC : v ∉ (S.tpl i).core.core.verts := S.not_mem_core_of_ne hj hi hij.ne' hv
  obtain ⟨B, hB, hq⟩ := h1 i hi v (S.mem_vertexSet.mpr ⟨j, hj, hv⟩) hvC
  rcases S.ordered i hi j hj hij v hv with hlt | hbad
  · exact hlt A hA
  · exact (Nat.not_lt.mpr hq (hbad B hB)).elim

private lemma TplSeq.exists_cover_isOneNice {p w θ q t : ℕ} (S : TplSeq G p w θ q)
    (hp : 1 ≤ p) (hw : 1 ≤ w) (ht : 1 ≤ t) (hq : 1 ≤ q) (htq : t * q ≤ w)
    (hnot : ¬ (completeEquipartiteGraph (p + 1) t ⊑ G)) :
    ∃ P : Fin (2 * (t - 1) + 1) → Finset (Fin S.n),
      ∃ hsub : ∀ c, P c ⊆ S.indices,
        (∀ i ∈ S.indices, ∃ c, i ∈ P c) ∧ ∀ c, (S.restrict (P c) (hsub c)).IsOneNice := by
  classical
  let R₁ : Fin S.n → Fin S.n → Prop := fun i j ↦
    ∃ v ∈ (S.tpl j).verts,
      ∀ A ∈ (S.tpl i).core.core.parts, (A.filter (fun u ↦ ¬ G.Adj v u)).card < q
  have hdeg : ∀ i ∈ S.indices,
      ({j ∈ (S.indices : Set (Fin S.n)) | j ≠ i ∧ R₁ i j} : Set (Fin S.n)).ncard ≤ t - 1 := by
    intro i _
    rw [ncard_rel_out_eq_card_filter]
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp
      (by rw [(S.tpl i).core.core.card_verts]; exact Nat.mul_pos (by omega) (by omega) :
        0 < (S.tpl i).core.core.verts.card)
    let pick : Fin S.n → V := fun j ↦ if h : R₁ i j then h.choose else v₀
    have hJle : (S.indices.filter (fun j ↦ j ≠ i ∧ R₁ i j)).card ≤
        (S.vertexSet.filter (fun v ↦
          ∀ A ∈ (S.tpl i).core.core.parts, (A.filter (fun u ↦ ¬ G.Adj v u)).card < q)).card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro j hj
        obtain ⟨hjI, _, hR⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨S.mem_vertexSet.mpr ⟨j, hjI, ?_⟩, ?_⟩
        · simpa [pick, hR] using hR.choose_spec.1
        · simpa [pick, hR] using hR.choose_spec.2
      · intro j₁ hj₁ j₂ hj₂ heq
        by_contra hne
        obtain ⟨hj₁I, _, hR₁⟩ := Finset.mem_filter.mp hj₁
        obtain ⟨hj₂I, _, hR₂⟩ := Finset.mem_filter.mp hj₂
        have hv₁ : pick j₁ ∈ (S.tpl j₁).verts := by simpa [pick, hR₁] using hR₁.choose_spec.1
        have hv₂ : pick j₂ ∈ (S.tpl j₂).verts := by simpa [pick, hR₂] using hR₂.choose_spec.1
        exact S.not_mem_verts_of_ne hj₁I hj₂I hne hv₁ (heq ▸ hv₂)
    have hlt := card_few_nonnbrs_lt hw ht hq htq hnot (S.tpl i).core S.vertexSet
    omega
  obtain ⟨P, hsub, hcov, hind⟩ := exists_cover_indep_of_rel_outDegree_le S.indices R₁ hdeg
  refine ⟨P, hsub, hcov, fun c i hi v hv hvC ↦ ?_⟩
  obtain ⟨j, hj, hvj⟩ := (S.restrict (P c) (hsub c)).mem_vertexSet.mp hv
  by_cases hij : i = j
  · subst hij; exact (S.tpl i).many_nonnbrs v hvj hvC
  · by_contra hall; push Not at hall; exact hind c i hi j hj hij ⟨v, hvj, hall⟩

/-! ### Stage 2: 1-Nice ⇒ 2-Nice -/

private def TplSeq.IsTwoNice {p w θ q : ℕ} (S : TplSeq G p w θ q) (s θ₂ : ℕ) : Prop :=
  ∀ v ∈ S.vertexSet,
    (S.indices.filter (fun j ↦ v ∉ (S.tpl j).core.core.verts ∧
      ∃ A ∈ (S.tpl j).core.core.parts, θ₂ ≤ (A.filter (G.Adj v)).card)).card < s

private lemma TplSeq.IsTwoNice.restrict {p w θ q s θ₂ : ℕ} {S : TplSeq G p w θ q}
    (h2 : S.IsTwoNice s θ₂) (J : Finset (Fin S.n)) (hJ : J ⊆ S.indices) :
    (S.restrict J hJ).IsTwoNice s θ₂ := fun v hv ↦
  (Finset.card_le_card (Finset.filter_subset_filter _ hJ)).trans_lt
    (h2 v (S.restrict_vertexSet_subset J hJ hv))

private lemma TplSeq.IsOneNice.isTwoNice {p w θ q s θ₂ : ℕ} {S : TplSeq G p w θ q}
    (h1 : S.IsOneNice) (hp : 2 ≤ p) (hw : 1 ≤ w)
    (hθ₂ : θ₂ = s * (s + 1) * θ + 1) (hq : q = s * (s + 1) * θ + s) (hqw : q + θ₂ ≤ w)
    (hfree : G.IsInducedSubgraphFree (radiusTwoTree s s)) :
    S.IsTwoNice s θ₂ := by
  classical
  intro v hvS; by_contra hge; push Not at hge
  let J := S.indices.filter (fun j ↦ v ∉ (S.tpl j).core.core.verts ∧
    ∃ A ∈ (S.tpl j).core.core.parts, θ₂ ≤ (A.filter (G.Adj v)).card)
  obtain ⟨J', hJ'sub, hJ'card⟩ := Finset.exists_subset_card_eq hge
  let emb : Fin s ↪o Fin S.n := J'.orderEmbOfFin hJ'card
  let ridx : Fin s → Fin S.n := fun r ↦ emb ⟨s - 1 - r.1, by omega⟩
  have hridx_mem : ∀ r : Fin s, ridx r ∈ J := fun r ↦
    hJ'sub (J'.orderEmbOfFin_mem hJ'card ⟨s - 1 - r.1, by omega⟩)
  have hridx_anti : ∀ r₁ r₂ : Fin s, r₁ < r₂ → ridx r₂ < ridx r₁ := fun r₁ r₂ hlt ↦
    emb.strictMono (show (⟨s - 1 - r₂.1, by omega⟩ : Fin s) < ⟨s - 1 - r₁.1, by omega⟩ by
      simp only [Fin.lt_def]; have := r₁.isLt; have := r₂.isLt; omega)
  have hridx_inj : Function.Injective ridx := fun r₁ r₂ h ↦ by
    have h1 := congrArg Fin.val (emb.injective h); have := r₁.isLt; have := r₂.isLt
    exact Fin.ext (by dsimp at h1; omega)
  have hPQ_ex : ∀ r : Fin s, ∃ P Q : Finset V,
      P ∈ (S.tpl (ridx r)).core.core.parts ∧ Q ∈ (S.tpl (ridx r)).core.core.parts ∧
      P ≠ Q ∧ θ₂ ≤ (P.filter (G.Adj v)).card ∧ q ≤ (Q.filter (fun u ↦ ¬ G.Adj v u)).card := by
    intro r
    obtain ⟨hjI, hvC, A, hA, hAdeg⟩ := Finset.mem_filter.mp (hridx_mem r)
    obtain ⟨B, hB, hBdeg⟩ := h1 (ridx r) hjI v hvS hvC
    by_cases hAB : A = B
    · subst hAB
      obtain ⟨A', hA', hne⟩ := (S.tpl (ridx r)).core.exists_other_part hp hw (A := A)
      by_cases hhi : θ₂ ≤ (A'.filter (G.Adj v)).card
      · exact ⟨A', A, hA', hA, hne, hhi, hBdeg⟩
      · have htot : (A'.filter (G.Adj v)).card + (A'.filter (fun u ↦ ¬ G.Adj v u)).card = w := by
          rw [Finset.card_filter_add_card_filter_not, (S.tpl (ridx r)).core.core.card_mem_parts hA']
        exact ⟨A, A', hA, hA', hne.symm, hAdeg, by omega⟩
    · exact ⟨A, B, hA, hB, hAB, hAdeg, hBdeg⟩
  let P : Fin s → Finset V := fun r ↦ (hPQ_ex r).choose
  let Q : Fin s → Finset V := fun r ↦ (hPQ_ex r).choose_spec.choose
  have hPQ : ∀ r : Fin s,
      P r ∈ (S.tpl (ridx r)).core.core.parts ∧ Q r ∈ (S.tpl (ridx r)).core.core.parts ∧
      P r ≠ Q r ∧ θ₂ ≤ ((P r).filter (G.Adj v)).card ∧
      q ≤ ((Q r).filter (fun u ↦ ¬ G.Adj v u)).card :=
    fun r ↦ (hPQ_ex r).choose_spec.choose_spec
  have hbuild : ∀ (m : ℕ) (hm : m ≤ s), ∃ (c : Fin m → V) (L : Fin m → Finset V),
      (∀ i : Fin m, c i ∈ P (Fin.castLE hm i) ∧ G.Adj v (c i)) ∧
      (∀ i : Fin m, L i ⊆ Q (Fin.castLE hm i) ∧ (L i).card = s ∧ ∀ u ∈ L i, ¬ G.Adj v u) ∧
      (∀ i j : Fin m, i < j → ¬ G.Adj (c i) (c j) ∧ (∀ u ∈ L i, ¬ G.Adj u (c j)) ∧
        (∀ u ∈ L j, ¬ G.Adj (c i) u) ∧ (∀ u ∈ L i, ∀ u' ∈ L j, ¬ G.Adj u u')) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨c, L, hc, hL, hsep⟩ := ih (by omega)
      let idxM : Fin s := ⟨m, by omega⟩
      let Prev : Finset V := Finset.univ.image c ∪ Finset.univ.biUnion L
      have hPrev_card : Prev.card ≤ s * (s + 1) := by
        have h1' : (Finset.univ.image c).card ≤ m := Finset.card_image_le.trans (by simp)
        have h2' : (Finset.univ.biUnion L).card ≤ m * s := by
          simpa using card_biUnion_le_card_mul (A := Finset.univ) (f := L) (k := s)
            (fun i _ ↦ le_of_eq (hL i).2.1)
        calc Prev.card ≤ (Finset.univ.image c).card + (Finset.univ.biUnion L).card :=
              Finset.card_union_le _ _
          _ ≤ m + m * s := Nat.add_le_add h1' h2'
          _ = m * (s + 1) := by ring
          _ ≤ s * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have hPrev_lt : ∀ x ∈ Prev, ∀ A ∈ (S.tpl (ridx idxM)).core.core.parts,
          (A.filter (G.Adj x)).card < θ := by
        intro x hx A hA
        have hmem : ∃ i : Fin m, x ∈ (S.tpl (ridx (Fin.castLE (by omega) i))).verts := by
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
            exact ⟨i, (S.tpl _).core_subset ((S.tpl _).core.core.mem_verts.mpr
              ⟨P _, (hPQ _).1, (hc i).1⟩)⟩
          · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx2
            exact ⟨i, (S.tpl _).core_subset ((S.tpl _).core.core.mem_verts.mpr
              ⟨Q _, (hPQ _).2.1, (hL i).1 hxi⟩)⟩
        obtain ⟨i, hxi⟩ := hmem
        exact h1.card_filter_adj_lt_of_lt (Finset.mem_filter.mp (hridx_mem idxM)).1
          (Finset.mem_filter.mp (hridx_mem _)).1 (hridx_anti _ idxM (by simp [idxM, Fin.lt_def]))
          hxi hA
      let BadP : Finset V := Prev.biUnion (fun x ↦ (P idxM).filter (G.Adj x))
      have hBadP : BadP.card ≤ s * (s + 1) * θ :=
        (card_biUnion_le_card_mul fun x hx ↦ le_of_lt (hPrev_lt x hx (P idxM) (hPQ idxM).1)).trans
          (Nat.mul_le_mul_right θ hPrev_card)
      obtain ⟨cNew, hcNew⟩ := Finset.card_pos.mp (by
        have := (hPQ idxM).2.2.2.1; have := Finset.le_card_sdiff BadP ((P idxM).filter (G.Adj v))
        omega : 0 < (((P idxM).filter (G.Adj v)) \ BadP).card)
      obtain ⟨hcNewF, hcNewBad⟩ := Finset.mem_sdiff.mp hcNew
      obtain ⟨hcNewP, hcNewAdj⟩ := Finset.mem_filter.mp hcNewF
      let BadQ : Finset V := Prev.biUnion (fun x ↦ (Q idxM).filter (G.Adj x))
      have hBadQ : BadQ.card ≤ s * (s + 1) * θ :=
        (card_biUnion_le_card_mul fun x hx ↦ le_of_lt (hPrev_lt x hx (Q idxM) (hPQ idxM).2.1)).trans
          (Nat.mul_le_mul_right θ hPrev_card)
      obtain ⟨LNew, hLNewSub, hLNewCard⟩ := Finset.exists_subset_card_eq (by
        have := (hPQ idxM).2.2.2.2
        have := Finset.le_card_sdiff BadQ ((Q idxM).filter (fun u ↦ ¬ G.Adj v u))
        omega : s ≤ (((Q idxM).filter (fun u ↦ ¬ G.Adj v u)) \ BadQ).card)
      have hnot_Prev_c : ∀ x ∈ Prev, ¬ G.Adj x cNew := fun x hx hadj ↦
        hcNewBad (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hcNewP, hadj⟩⟩)
      have hnot_Prev_L : ∀ x ∈ Prev, ∀ u ∈ LNew, ¬ G.Adj x u := fun x hx u hu hadj ↦ by
        obtain ⟨huF, huBad⟩ := Finset.mem_sdiff.mp (hLNewSub hu)
        exact huBad (Finset.mem_biUnion.mpr
          ⟨x, hx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huF).1, hadj⟩⟩)
      refine ⟨Fin.snoc c cNew, Fin.snoc L LNew,
        fun i ↦ Fin.lastCases (by simpa [idxM] using ⟨hcNewP, hcNewAdj⟩)
          (fun i' ↦ by simpa using hc i') i,
        fun i ↦ Fin.lastCases
          ⟨fun u hu ↦ by
            simp only [Fin.snoc_last] at hu
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hLNewSub hu)).1).1,
           by simpa using hLNewCard, fun u hu ↦ by
            simp only [Fin.snoc_last] at hu
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hLNewSub hu)).1).2⟩
          (fun i' ↦ by simpa using hL i') i, ?_⟩
      · intro i j hij
        refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
        · refine Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim) (fun i' _ ↦ ?_) i hij
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hciP : c i' ∈ Prev :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ i'))
          have hLiP : ∀ u ∈ L i', u ∈ Prev := fun u hu ↦
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', hu⟩)
          exact ⟨hnot_Prev_c _ hciP, fun u hu ↦ hnot_Prev_c u (hLiP u hu),
            fun u hu ↦ hnot_Prev_L _ hciP u hu, fun u hu u' hu' ↦ hnot_Prev_L u (hLiP u hu) u' hu'⟩
        · refine Fin.lastCases (fun h ↦ (not_lt_of_ge (Fin.le_last _) h).elim)
            (fun i' hlt ↦ ?_) i hij
          simp only [Fin.snoc_castSucc]
          exact hsep i' j' (Fin.castSucc_lt_castSucc_iff.mp hlt)
  obtain ⟨c, L, hc, hL, hsep⟩ := hbuild s le_rfl
  have hc_mem : ∀ i : Fin s, c i ∈ (S.tpl (ridx i)).verts := fun i ↦
    (S.tpl _).core_subset ((S.tpl _).core.core.mem_verts.mpr ⟨P i, (hPQ i).1, (hc i).1⟩)
  have hL_mem : ∀ i : Fin s, ∀ u ∈ L i, u ∈ (S.tpl (ridx i)).core.core.verts := fun i u hu ↦
    (S.tpl _).core.core.mem_verts.mpr ⟨Q i, (hPQ i).2.1, (hL i).1 hu⟩
  apply hfree
  refine radiusTwoTree_isIndContained_of_finset_leaves v c L (fun i ↦ (hc i).2)
    (fun i j heq ↦ by
      by_contra hne
      exact S.not_mem_verts_of_ne (Finset.mem_filter.mp (hridx_mem i)).1
        (Finset.mem_filter.mp (hridx_mem j)).1 (hridx_inj.ne hne) (hc_mem i) (heq ▸ hc_mem j))
    (fun i j ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hsep i j h).1
      · exact G.loopless.irrefl _
      · exact fun hadj ↦ (hsep j i h).1 hadj.symm)
    (fun i ↦ le_of_eq (hL i).2.1.symm)
    (fun i u hu ↦ (S.tpl (ridx i)).core.core.isCompleteBetween (hPQ i).1 (hPQ i).2.1 (hPQ i).2.2.1
      (hc i).1 ((hL i).1 hu))
    (fun i u hu ↦ ⟨fun heq ↦ (Finset.mem_filter.mp (hridx_mem i)).2.1 (heq ▸ hL_mem i u hu),
      (hL i).2.2 u hu⟩)
    (fun i i' hne u hu ↦ ⟨fun heq ↦ S.not_mem_verts_of_ne (Finset.mem_filter.mp (hridx_mem i)).1
      (Finset.mem_filter.mp (hridx_mem i')).1 (hridx_inj.ne hne)
      ((S.tpl _).core_subset (hL_mem i u hu)) (heq ▸ hc_mem i'),
      (lt_or_gt_of_ne hne).elim (fun h hadj ↦ (hsep i i' h).2.1 u hu hadj.symm)
        (fun h ↦ (hsep i' i h).2.2.1 u hu)⟩)
    (fun i ↦ ((S.tpl (ridx i)).core.indep (Q i) (hPQ i).2.1).mono (by exact_mod_cast (hL i).1))
    (fun i i' hne ↦ ⟨Finset.disjoint_left.mpr fun u hu hu' ↦
      S.not_mem_verts_of_ne (Finset.mem_filter.mp (hridx_mem i)).1
        (Finset.mem_filter.mp (hridx_mem i')).1 (hridx_inj.ne hne)
        ((S.tpl _).core_subset (hL_mem i u hu)) ((S.tpl _).core_subset (hL_mem i' u hu')),
      fun u hu u' hu' ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ (hsep i i' h).2.2.2 u hu u' hu')
        (fun h hadj ↦ (hsep i' i h).2.2.2 u' hu' u hu hadj.symm)⟩)

/-! ### Stage 3: 2-Nice ⇒ 3-Nice -/

private def TplSeq.IsThreeNice {p w θ q : ℕ} (S : TplSeq G p w θ q) (θ₂ : ℕ) : Prop :=
  ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
    ∀ v ∈ (S.tpl i).core.core.verts, ∀ A ∈ (S.tpl j).core.core.parts,
      (A.filter (G.Adj v)).card < θ₂

private lemma TplSeq.IsTwoNice.exists_cover_isThreeNice {p w θ q s θ₂ : ℕ}
    {S : TplSeq G p w θ q} (h2 : S.IsTwoNice s θ₂) :
    ∃ P : Fin (2 * (p * w * s) + 1) → Finset (Fin S.n),
      ∃ hsub : ∀ c, P c ⊆ S.indices,
        (∀ i ∈ S.indices, ∃ c, i ∈ P c) ∧
        ∀ c, (S.restrict (P c) (hsub c)).IsThreeNice θ₂ := by
  classical
  let R₃ : Fin S.n → Fin S.n → Prop := fun i j ↦
    ∃ v ∈ (S.tpl i).core.core.verts,
      ∃ A ∈ (S.tpl j).core.core.parts, θ₂ ≤ (A.filter (G.Adj v)).card
  have hdeg : ∀ i ∈ S.indices,
      ({j ∈ (S.indices : Set (Fin S.n)) | j ≠ i ∧ R₃ i j} : Set (Fin S.n)).ncard ≤
        p * w * s := by
    intro i hi
    rw [ncard_rel_out_eq_card_filter]
    have hsub : S.indices.filter (fun j ↦ j ≠ i ∧ R₃ i j) ⊆
        (S.tpl i).core.core.verts.biUnion (fun v ↦
          S.indices.filter (fun j ↦ v ∉ (S.tpl j).core.core.verts ∧
            ∃ A ∈ (S.tpl j).core.core.parts, θ₂ ≤ (A.filter (G.Adj v)).card)) := by
      intro j hj
      obtain ⟨hjI, hji, v, hvC, A, hA, hdegA⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_biUnion.mpr ⟨v, hvC, Finset.mem_filter.mpr
        ⟨hjI, S.not_mem_core_of_ne hi hjI hji.symm ((S.tpl i).core_subset hvC), A, hA, hdegA⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun v hvC ↦
        le_of_lt (h2 v (S.mem_vertexSet.mpr ⟨i, hi, (S.tpl i).core_subset hvC⟩))).trans
        (by rw [Finset.sum_const, (S.tpl i).core.core.card_verts, smul_eq_mul])))
  obtain ⟨P, hsub, hcov, hind⟩ := exists_cover_indep_of_rel_outDegree_le S.indices R₃ hdeg
  refine ⟨P, hsub, hcov, fun c i hi j hj hij v hvC A hA ↦ ?_⟩
  by_contra hge
  push Not at hge
  exact hind c i hi j hj hij ⟨v, hvC, A, hA, hge⟩

/-! ### Stage 4: 3-Nice ⇒ 4-Nice -/

private def TplSeq.IsFourNice {p w θ q : ℕ} (S : TplSeq G p w θ q) (K₄ : ℕ) : Prop :=
  ∀ v ∈ S.vertexSet,
    (S.indices.filter (fun j ↦ v ∉ (S.tpl j).verts ∧
      ∃ u ∈ (S.tpl j).core.core.verts, G.Adj v u)).card < K₄

private lemma TplSeq.IsFourNice.restrict {p w θ q K₄ : ℕ} {S : TplSeq G p w θ q}
    (h4 : S.IsFourNice K₄) (J : Finset (Fin S.n)) (hJ : J ⊆ S.indices) :
    (S.restrict J hJ).IsFourNice K₄ := fun v hv ↦
  (Finset.card_le_card (Finset.filter_subset_filter _ hJ)).trans_lt
    (h4 v (S.restrict_vertexSet_subset J hJ hv))

private lemma TplSeq.IsThreeNice.isFourNice {p w θ q s θ₂ Nω : ℕ} {S : TplSeq G p w θ q}
    (h2 : S.IsTwoNice s θ₂) (h3 : S.IsThreeNice θ₂) (hp : 2 ≤ p) (hs : 2 ≤ s) (hw : 1 ≤ w)
    (hNω : 1 ≤ Nω) (hsw : s * s * θ₂ + s ≤ w) (hcf : G.CliqueFree Nω)
    (hfree : G.IsInducedSubgraphFree (radiusTwoTree s s)) :
    S.IsFourNice (s + (Nω + s - 2).choose (Nω - 1)) := by
  classical
  intro v hvS
  by_contra hge
  push Not at hge
  let J := S.indices.filter (fun j ↦ v ∉ (S.tpl j).verts ∧
    ∃ u ∈ (S.tpl j).core.core.verts, G.Adj v u)
  let Jhi := S.indices.filter (fun j ↦ v ∉ (S.tpl j).core.core.verts ∧
    ∃ A ∈ (S.tpl j).core.core.parts, θ₂ ≤ (A.filter (G.Adj v)).card)
  have hJhi : Jhi.card < s := h2 v hvS
  let J₁ := J \ Jhi
  have hJ₁_card : (Nω + s - 2).choose (Nω - 1) ≤ J₁.card := by
    have h1 : J.card - Jhi.card ≤ J₁.card := Finset.le_card_sdiff Jhi J
    have h2' : s + (Nω + s - 2).choose (Nω - 1) ≤ J.card := hge
    omega
  let a : Fin S.n → V := fun j ↦
    if h : ∃ u ∈ (S.tpl j).core.core.verts, G.Adj v u then h.choose else v
  have ha_mem : ∀ j ∈ J₁, a j ∈ (S.tpl j).core.core.verts ∧ G.Adj v (a j) := fun j hj ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2
    dsimp only [a]; split_ifs; exact h.choose_spec
  have ha_inj : Set.InjOn a J₁ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    by_contra hne
    exact S.not_mem_core_of_ne (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₁).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₂).1).1 hne
      ((S.tpl j₁).core_subset (ha_mem j₁ hj₁).1) (heq ▸ (ha_mem j₂ hj₂).1)
  obtain ⟨J₂, hJ₂sub, hJ₂card, hJ₂ind⟩ :=
    exists_subset_indep_image_of_injOn hNω (by omega : 1 ≤ s) hcf ha_inj hJ₁_card
  let emb : Fin s ↪o Fin S.n := J₂.orderEmbOfFin hJ₂card
  let idx : Fin s → Fin S.n := fun r ↦ emb r
  have hidx_mem : ∀ r : Fin s, idx r ∈ J₁ := fun r ↦ hJ₂sub (J₂.orderEmbOfFin_mem hJ₂card r)
  have hidx_I : ∀ r : Fin s, idx r ∈ S.indices := fun r ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hidx_mem r)).1).1
  let c : Fin s → V := fun r ↦ a (idx r)
  have hPQ_ex : ∀ r : Fin s, ∃ P Q : Finset V,
      P ∈ (S.tpl (idx r)).core.core.parts ∧ Q ∈ (S.tpl (idx r)).core.core.parts ∧
      P ≠ Q ∧ c r ∈ P := fun r ↦ by
    obtain ⟨P, hP, hcP⟩ := (S.tpl (idx r)).core.core.mem_verts.mp (ha_mem (idx r) (hidx_mem r)).1
    obtain ⟨Q, hQ, hne⟩ := (S.tpl (idx r)).core.exists_other_part hp hw (A := P)
    exact ⟨P, Q, hP, hQ, hne.symm, hcP⟩
  let P : Fin s → Finset V := fun r ↦ (hPQ_ex r).choose
  let Q : Fin s → Finset V := fun r ↦ (hPQ_ex r).choose_spec.choose
  have hPQ : ∀ r : Fin s, P r ∈ (S.tpl (idx r)).core.core.parts ∧
      Q r ∈ (S.tpl (idx r)).core.core.parts ∧ P r ≠ Q r ∧ c r ∈ P r :=
    fun r ↦ (hPQ_ex r).choose_spec.choose_spec
  have hbuild : ∀ (m : ℕ) (hm : m ≤ s), ∃ L : Fin m → Finset V,
      (∀ i : Fin m, L i ⊆ Q (Fin.castLE hm i) ∧ (L i).card = s ∧ ∀ u ∈ L i, ¬ G.Adj v u) ∧
      (∀ i : Fin m, ∀ r : Fin s, r.1 ≠ i.1 → ∀ u ∈ L i, ¬ G.Adj (c r) u) ∧
      (∀ i' i : Fin m, i' < i → ∀ u' ∈ L i', ∀ u ∈ L i, ¬ G.Adj u' u) := by
    intro m hm
    induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨L, hL, hLc, hLsep⟩ := ih (by omega)
      let idxM : Fin s := ⟨m, by omega⟩
      let Qm := Q idxM
      let BadV : Finset V := Qm.filter (G.Adj v)
      have hBadV : BadV.card < θ₂ := by
        have hnotHi : idx idxM ∉ Jhi := (Finset.mem_sdiff.mp (hidx_mem idxM)).2
        have hvnotV : v ∉ (S.tpl (idx idxM)).verts :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hidx_mem idxM)).1).2.1
        by_contra hge'; push Not at hge'
        exact hnotHi (Finset.mem_filter.mpr
          ⟨hidx_I idxM, fun h ↦ hvnotV ((S.tpl _).core_subset h), Qm, (hPQ idxM).2.1, hge'⟩)
      let OtherR : Finset (Fin s) := Finset.univ.filter (fun r : Fin s ↦ r.1 ≠ m)
      have hOtherR : OtherR.card ≤ s - 1 :=
        (Finset.card_le_card (show OtherR ⊆ Finset.univ.erase idxM from fun r hr ↦
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hr).2 (congrArg Fin.val h),
            Finset.mem_univ _⟩)).trans (by simp [Finset.card_erase_of_mem])
      let BadC : Finset V := OtherR.biUnion (fun r ↦ Qm.filter (G.Adj (c r)))
      have hBadC : BadC.card ≤ (s - 1) * θ₂ :=
        (card_biUnion_le_card_mul fun r hr ↦ by
          have hrne : idx r ≠ idx idxM :=
            emb.injective.ne (fun h ↦ (Finset.mem_filter.mp hr).2 (congrArg Fin.val h))
          exact le_of_lt (h3 (idx r) (hidx_I r) (idx idxM) (hidx_I idxM) hrne
            (c r) (ha_mem (idx r) (hidx_mem r)).1 Qm (hPQ idxM).2.1)).trans
          (Nat.mul_le_mul_right θ₂ hOtherR)
      let PrevL : Finset V := Finset.univ.biUnion L
      have hPrevL : PrevL.card ≤ (s - 1) * s :=
        (card_biUnion_le_card_mul (k := s) fun i _ ↦ le_of_eq (hL i).2.1).trans
          (by simpa using Nat.mul_le_mul_right s (by omega : m ≤ s - 1))
      let BadL : Finset V := PrevL.biUnion (fun u' ↦ Qm.filter (G.Adj u'))
      have hBadL : BadL.card ≤ (s - 1) * s * θ₂ :=
        (card_biUnion_le_card_mul fun u' hu' ↦ by
          obtain ⟨i', _, hui'⟩ := Finset.mem_biUnion.mp hu'
          have hne' : idx (Fin.castLE (by omega) i') ≠ idx idxM :=
            emb.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp [idxM] at this; omega)
          exact le_of_lt (h3 _ (hidx_I _) (idx idxM) (hidx_I idxM) hne' u'
            ((S.tpl _).core.core.mem_verts.mpr ⟨Q _, (hPQ _).2.1, (hL i').1 hui'⟩)
            Qm (hPQ idxM).2.1)).trans (Nat.mul_le_mul_right θ₂ hPrevL)
      have hTotBad : (BadV ∪ (BadC ∪ BadL)).card ≤ s * s * θ₂ := by
        have h1 := (Finset.card_union_le BadV (BadC ∪ BadL)).trans
          (Nat.add_le_add_left (Finset.card_union_le BadC BadL) _)
        have hs1 : (s - 1) + 1 = s := Nat.sub_add_cancel (by omega)
        have hmul : θ₂ + (s - 1) * θ₂ + (s - 1) * s * θ₂ = s * s * θ₂ := by nlinarith
        omega
      obtain ⟨LNew, hLNewSub, hLNewCard⟩ := Finset.exists_subset_card_eq (by
        have hQm : Qm.card = w := (S.tpl (idx idxM)).core.core.card_mem_parts (hPQ idxM).2.1
        have := Finset.le_card_sdiff (BadV ∪ (BadC ∪ BadL)) Qm
        omega : s ≤ (Qm \ (BadV ∪ (BadC ∪ BadL))).card)
      refine ⟨Fin.snoc L LNew, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ by simpa using hL i') i
        refine ⟨fun u hu ↦ ?_, by simpa using hLNewCard, fun u hu hadj ↦ ?_⟩
        · simp only [Fin.snoc_last] at hu
          exact (Finset.mem_sdiff.mp (hLNewSub hu)).1
        simp only [Fin.snoc_last] at hu
        obtain ⟨huQ, huBad⟩ := Finset.mem_sdiff.mp (hLNewSub hu)
        exact huBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huQ, hadj⟩))
      · intro i r hrne u hu
        refine Fin.lastCases (fun hrne hu ↦ ?_) (fun i' hrne hu ↦ ?_) i hrne hu
        · simp only [Fin.snoc_last] at hu
          obtain ⟨huQ, huBad⟩ := Finset.mem_sdiff.mp (hLNewSub hu)
          exact fun hadj ↦ huBad (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrne⟩,
              Finset.mem_filter.mpr ⟨huQ, hadj⟩⟩)))
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc] at hrne hu
          exact hLc i' r hrne u hu
      · intro i' i hlt u' hu' u hu
        refine Fin.lastCases (fun hlt hu ↦ ?_) (fun i₀ hlt hu ↦ ?_) i hlt hu
        · refine Fin.lastCases (fun h _ ↦ (lt_irrefl _ h).elim) (fun i'₀ _ hu' ↦ ?_) i' hlt hu'
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hu' hu
          obtain ⟨huQ, huBad⟩ := Finset.mem_sdiff.mp (hLNewSub hu)
          exact fun hadj ↦ huBad (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨u', Finset.mem_biUnion.mpr ⟨i'₀, Finset.mem_univ _, hu'⟩,
              Finset.mem_filter.mpr ⟨huQ, hadj⟩⟩)))
        · refine Fin.lastCases (fun h _ ↦ (not_lt_of_ge (Fin.le_last _) h).elim)
            (fun i'₀ hlt hu' ↦ ?_) i' hlt hu'
          simp only [Fin.snoc_castSucc] at hu' hu
          exact hLsep i'₀ i₀ (Fin.castSucc_lt_castSucc_iff.mp hlt) u' hu' u hu
  obtain ⟨L, hL, hLc, hLsep⟩ := hbuild s le_rfl
  have hL_mem : ∀ i : Fin s, ∀ u ∈ L i, u ∈ (S.tpl (idx i)).core.core.verts := fun i u hu ↦
    (S.tpl _).core.core.mem_verts.mpr ⟨Q i, (hPQ i).2.1, (hL i).1 hu⟩
  apply hfree
  refine radiusTwoTree_isIndContained_of_finset_leaves v c L
    (fun i ↦ (ha_mem (idx i) (hidx_mem i)).2)
    (fun i j heq ↦ emb.injective (ha_inj (hidx_mem i) (hidx_mem j) heq))
    (fun i j ↦ hJ₂ind (idx i) (J₂.orderEmbOfFin_mem hJ₂card i)
      (idx j) (J₂.orderEmbOfFin_mem hJ₂card j))
    (fun i ↦ le_of_eq (hL i).2.1.symm)
    (fun i u hu ↦ (S.tpl (idx i)).core.core.isCompleteBetween (hPQ i).1 (hPQ i).2.1 (hPQ i).2.2.1
      (hPQ i).2.2.2 ((hL i).1 hu))
    (fun i u hu ↦ ⟨fun heq ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hidx_mem i)).1).2.1
      ((S.tpl _).core_subset (heq ▸ hL_mem i u hu)), (hL i).2.2 u hu⟩)
    (fun i i' hne u hu ↦ ⟨fun heq ↦ S.not_mem_verts_of_ne (hidx_I i) (hidx_I i')
      (emb.injective.ne hne) ((S.tpl _).core_subset (hL_mem i u hu))
      ((S.tpl _).core_subset (heq ▸ (ha_mem (idx i') (hidx_mem i')).1)),
      hLc i i' (fun h ↦ hne (Fin.ext h.symm)) u hu⟩)
    (fun i ↦ ((S.tpl (idx i)).core.indep (Q i) (hPQ i).2.1).mono (by exact_mod_cast (hL i).1))
    (fun i i' hne ↦ ⟨Finset.disjoint_left.mpr fun u hu hu' ↦
      S.not_mem_verts_of_ne (hidx_I i) (hidx_I i') (emb.injective.ne hne)
        ((S.tpl _).core_subset (hL_mem i u hu)) ((S.tpl _).core_subset (hL_mem i' u hu')),
      fun u hu u' hu' ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ hLsep i i' h u hu u' hu')
        (fun h hadj ↦ hLsep i' i h u' hu' u hu hadj.symm)⟩)

/-! ### Stage 5: 4-Nice ⇒ 5-Nice -/

private def TplSeq.IsFiveNice {p w θ q : ℕ} (S : TplSeq G p w θ q) : Prop :=
  ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
    ∀ u ∈ (S.tpl i).core.core.verts, ∀ v ∈ (S.tpl j).core.core.verts, ¬ G.Adj u v

private lemma TplSeq.IsFourNice.exists_cover_isFiveNice {p w θ q K₄ : ℕ}
    {S : TplSeq G p w θ q} (h4 : S.IsFourNice K₄) :
    ∃ P : Fin (2 * (p * w * K₄) + 1) → Finset (Fin S.n),
      ∃ hsub : ∀ c, P c ⊆ S.indices,
        (∀ i ∈ S.indices, ∃ c, i ∈ P c) ∧
        ∀ c, (S.restrict (P c) (hsub c)).IsFiveNice := by
  classical
  let R₅ : Fin S.n → Fin S.n → Prop := fun i j ↦
    ∃ u ∈ (S.tpl i).core.core.verts, ∃ v ∈ (S.tpl j).core.core.verts, G.Adj u v
  have hdeg : ∀ i ∈ S.indices,
      ({j ∈ (S.indices : Set (Fin S.n)) | j ≠ i ∧ R₅ i j} : Set (Fin S.n)).ncard ≤
        p * w * K₄ := by
    intro i hi
    rw [ncard_rel_out_eq_card_filter]
    have hsub : S.indices.filter (fun j ↦ j ≠ i ∧ R₅ i j) ⊆
        (S.tpl i).core.core.verts.biUnion (fun u ↦
          S.indices.filter (fun j ↦ u ∉ (S.tpl j).verts ∧
            ∃ v ∈ (S.tpl j).core.core.verts, G.Adj u v)) := by
      intro j hj
      obtain ⟨hjI, hji, u, huC, v, hvC, hadj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_biUnion.mpr ⟨u, huC, Finset.mem_filter.mpr
        ⟨hjI, S.not_mem_verts_of_ne hi hjI hji.symm ((S.tpl i).core_subset huC), v, hvC, hadj⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun u huC ↦
        le_of_lt (h4 u (S.mem_vertexSet.mpr ⟨i, hi, (S.tpl i).core_subset huC⟩))).trans
        (by rw [Finset.sum_const, (S.tpl i).core.core.card_verts, smul_eq_mul])))
  obtain ⟨P, hsub, hcov, hind⟩ := exists_cover_indep_of_rel_outDegree_le S.indices R₅ hdeg
  exact ⟨P, hsub, hcov, fun c i hi j hj hij u hu v hv hadj ↦
    hind c i hi j hj hij ⟨u, hu, v, hv, hadj⟩⟩

/-! ### Stage 6: 5-Nice ⇒ 6-Nice -/

private def TplSeq.IsSixNice {p w θ q : ℕ} (S : TplSeq G p w θ q) (K₆ : ℕ) : Prop :=
  ∀ v ∈ S.vertexSet,
    (S.indices.filter (fun j ↦ v ∉ (S.tpl j).verts ∧
      ∃ u ∈ (S.tpl j).verts, G.Adj v u)).card < K₆

private lemma TplSeq.IsSixNice.restrict {p w θ q K₆ : ℕ} {S : TplSeq G p w θ q}
    (h6 : S.IsSixNice K₆) (J : Finset (Fin S.n)) (hJ : J ⊆ S.indices) :
    (S.restrict J hJ).IsSixNice K₆ := fun v hv ↦
  (Finset.card_le_card (Finset.filter_subset_filter _ hJ)).trans_lt
    (h6 v (S.restrict_vertexSet_subset J hJ hv))

private lemma TplSeq.IsFiveNice.isSixNice {p w θ q s K₄ Nω : ℕ} {S : TplSeq G p w θ q}
    (h4 : S.IsFourNice K₄) (h5 : S.IsFiveNice) (hs : 2 ≤ s) (hsθ : s ≤ θ) (hNω : 1 ≤ Nω)
    (hcf : G.CliqueFree Nω) (hfree : G.IsInducedSubgraphFree (radiusTwoTree s s)) :
    S.IsSixNice (K₄ + (Nω + (2 * K₄ + 1) * s - 2).choose (Nω - 1)) := by
  classical
  have hM : 1 ≤ (2 * K₄ + 1) * s := Nat.mul_pos (by omega) (by omega)
  intro v hvS
  by_contra hge
  push Not at hge
  let J := S.indices.filter (fun j ↦ v ∉ (S.tpl j).verts ∧ ∃ u ∈ (S.tpl j).verts, G.Adj v u)
  let Jcore := S.indices.filter (fun j ↦ v ∉ (S.tpl j).verts ∧
    ∃ u ∈ (S.tpl j).core.core.verts, G.Adj v u)
  have hJcore : Jcore.card < K₄ := h4 v hvS
  let J₁ := J \ Jcore
  have hJ₁_card : (Nω + (2 * K₄ + 1) * s - 2).choose (Nω - 1) ≤ J₁.card := by
    have h1 : J.card - Jcore.card ≤ J₁.card := Finset.le_card_sdiff Jcore J
    have h2' : K₄ + (Nω + (2 * K₄ + 1) * s - 2).choose (Nω - 1) ≤ J.card := hge
    omega
  let uOf : Fin S.n → V := fun j ↦
    if h : ∃ u ∈ (S.tpl j).verts, G.Adj v u then h.choose else v
  have hu_mem : ∀ j ∈ J₁, uOf j ∈ (S.tpl j).verts ∧ G.Adj v (uOf j) := fun j hj ↦ by
    have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2
    simpa [uOf, h] using h.choose_spec
  have hu_notCore : ∀ j ∈ J₁, uOf j ∉ (S.tpl j).core.core.verts := fun j hj hC ↦ by
    obtain ⟨hjJ, hjnot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjI, hvnot, _⟩ := Finset.mem_filter.mp hjJ
    exact hjnot (Finset.mem_filter.mpr ⟨hjI, hvnot, uOf j, hC, (hu_mem j hj).2⟩)
  have hu_inj : Set.InjOn uOf J₁ := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    exact S.not_mem_verts_of_ne (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₁).1).1
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₂).1).1 hne
      (hu_mem j₁ hj₁).1 (heq ▸ (hu_mem j₂ hj₂).1)
  obtain ⟨J₂, hJ₂sub, hJ₂card, hJ₂ind⟩ :=
    exists_subset_indep_image_of_injOn hNω hM hcf hu_inj hJ₁_card
  let R : Fin S.n → Fin S.n → Prop := fun j₁ j₂ ↦
    ∃ x ∈ (S.tpl j₂).core.core.verts, G.Adj (uOf j₁) x
  have hRdeg : ∀ j₁ ∈ J₂,
      ({j₂ ∈ (J₂ : Set (Fin S.n)) | j₂ ≠ j₁ ∧ R j₁ j₂} : Set (Fin S.n)).ncard ≤ K₄ := by
    intro j₁ hj₁
    rw [ncard_rel_out_eq_card_filter]
    have hj₁I : j₁ ∈ S.indices := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hJ₂sub hj₁)).1).1
    have hsub : J₂.filter (fun j₂ ↦ j₂ ≠ j₁ ∧ R j₁ j₂) ⊆
        S.indices.filter (fun j₂ ↦ uOf j₁ ∉ (S.tpl j₂).verts ∧
          ∃ x ∈ (S.tpl j₂).core.core.verts, G.Adj (uOf j₁) x) := by
      intro j₂ hj₂
      obtain ⟨hj₂J₂, hne, x, hxC, hadj⟩ := Finset.mem_filter.mp hj₂
      have hj₂I : j₂ ∈ S.indices := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hJ₂sub hj₂J₂)).1).1
      exact Finset.mem_filter.mpr ⟨hj₂I, S.not_mem_verts_of_ne hj₁I hj₂I hne.symm
        (hu_mem j₁ (hJ₂sub hj₁)).1, x, hxC, hadj⟩
    exact (Finset.card_le_card hsub).trans
      (le_of_lt (h4 (uOf j₁) (S.mem_vertexSet.mpr ⟨j₁, hj₁I, (hu_mem j₁ (hJ₂sub hj₁)).1⟩)))
  obtain ⟨J₃, hJ₃sub, hJ₃card, hJ₃ind⟩ := exists_finset_indep_of_rel_outDegree_le J₂ R hRdeg
  have hJ₃s : s ≤ J₃.card := by
    rw [hJ₂card] at hJ₃card
    exact Nat.le_of_mul_le_mul_left hJ₃card (by omega : 0 < 2 * K₄ + 1)
  obtain ⟨J₄, hJ₄sub, hJ₄card⟩ := Finset.exists_subset_card_eq hJ₃s
  let emb : Fin s ↪o Fin S.n := J₄.orderEmbOfFin hJ₄card
  let idx : Fin s → Fin S.n := fun r ↦ emb r
  have hidx_J₃ : ∀ r, idx r ∈ J₃ := fun r ↦ hJ₄sub (J₄.orderEmbOfFin_mem hJ₄card r)
  have hidx_J₁ : ∀ r, idx r ∈ J₁ := fun r ↦ hJ₂sub (hJ₃sub (hidx_J₃ r))
  have hidx_I : ∀ r, idx r ∈ S.indices := fun r ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hidx_J₁ r)).1).1
  let c : Fin s → V := fun r ↦ uOf (idx r)
  have hL_ex : ∀ r : Fin s, ∃ A ∈ (S.tpl (idx r)).core.core.parts,
      ∃ L ⊆ A.filter (G.Adj (c r)), L.card = s := by
    intro r
    obtain ⟨A, hA, hdeg⟩ := (S.tpl (idx r)).many_nbrs (c r)
      (hu_mem (idx r) (hidx_J₁ r)).1 (hu_notCore (idx r) (hidx_J₁ r))
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (hsθ.trans hdeg)
    exact ⟨A, hA, L, hLsub, hLcard⟩
  let A : Fin s → Finset V := fun r ↦ (hL_ex r).choose
  let L : Fin s → Finset V := fun r ↦ (hL_ex r).choose_spec.2.choose
  have hAL : ∀ r : Fin s, A r ∈ (S.tpl (idx r)).core.core.parts ∧
      L r ⊆ (A r).filter (G.Adj (c r)) ∧ (L r).card = s := fun r ↦
    ⟨(hL_ex r).choose_spec.1, (hL_ex r).choose_spec.2.choose_spec⟩
  have hL_core : ∀ r : Fin s, ∀ u ∈ L r, u ∈ (S.tpl (idx r)).core.core.verts := fun r u hu ↦
    (S.tpl _).core.core.mem_verts.mpr ⟨A r, (hAL r).1, (Finset.mem_filter.mp ((hAL r).2.1 hu)).1⟩
  apply hfree
  refine radiusTwoTree_isIndContained_of_finset_leaves v c L
    (fun r ↦ (hu_mem (idx r) (hidx_J₁ r)).2)
    (fun i j heq ↦ emb.injective (hu_inj (hidx_J₁ i) (hidx_J₁ j) heq))
    (fun i j ↦ hJ₂ind (idx i) (hJ₃sub (hidx_J₃ i)) (idx j) (hJ₃sub (hidx_J₃ j)))
    (fun r ↦ le_of_eq (hAL r).2.2.symm)
    (fun i u hu ↦ (Finset.mem_filter.mp ((hAL i).2.1 hu)).2)
    (fun i u hu ↦ by
      obtain ⟨hjJ, hjnot⟩ := Finset.mem_sdiff.mp (hidx_J₁ i)
      obtain ⟨hjI, hvnot, _⟩ := Finset.mem_filter.mp hjJ
      exact ⟨fun heq ↦ hvnot ((S.tpl _).core_subset (heq ▸ hL_core i u hu)),
        fun hadj ↦ hjnot (Finset.mem_filter.mpr ⟨hjI, hvnot, u, hL_core i u hu, hadj⟩)⟩)
    (fun i i' hne u hu ↦ ⟨fun heq ↦ S.not_mem_verts_of_ne (hidx_I i) (hidx_I i')
      (emb.injective.ne hne) ((S.tpl _).core_subset (hL_core i u hu))
      (heq ▸ (hu_mem (idx i') (hidx_J₁ i')).1),
      fun hadj ↦ hJ₃ind (idx i') (hidx_J₃ i') (idx i) (hidx_J₃ i)
        (emb.injective.ne hne.symm) ⟨u, hL_core i u hu, hadj⟩⟩)
    (fun i ↦ ((S.tpl (idx i)).core.indep (A i) (hAL i).1).mono
      (by exact_mod_cast (hAL i).2.1.trans (Finset.filter_subset _ _)))
    (fun i i' hne ↦ ⟨Finset.disjoint_left.mpr fun u hu hu' ↦
      S.not_mem_verts_of_ne (hidx_I i) (hidx_I i') (emb.injective.ne hne)
        ((S.tpl _).core_subset (hL_core i u hu)) ((S.tpl _).core_subset (hL_core i' u hu')),
      fun u hu u' hu' ↦ h5 (idx i) (hidx_I i) (idx i') (hidx_I i') (emb.injective.ne hne)
        u (hL_core i u hu) u' (hL_core i' u' hu')⟩)

/-! ### Stage 7: 6-Nice ⇒ 7-Nice -/

private def TplSeq.IsSevenNice {p w θ q : ℕ} (S : TplSeq G p w θ q) (r K₇ : ℕ) : Prop :=
  ∀ i ∈ S.indices,
    (S.indices.filter (fun j ↦ j ≠ i ∧
      ∃ v ∈ (S.tpl i).verts, r ≤ ((S.tpl j).verts.filter (G.Adj v)).card)).card < K₇

private lemma TplSeq.IsSixNice.isSevenNice {p w θ q s K₆ Nω : ℕ} {S : TplSeq G p w θ q}
    (h6 : S.IsSixNice K₆) (hp : 2 ≤ p) (hs : 2 ≤ s) (hw : 1 ≤ w) (hθ : 1 ≤ θ)
    (hK₆ : 1 ≤ K₆) (hNω : 1 ≤ Nω) (hcf : G.CliqueFree Nω)
    (hfree : G.IsInducedSubgraphFree (radiusTwoTree s s)) :
    S.IsSevenNice ((Nω + s - 2).choose (Nω - 1))
      (p * w * K₆ + p * w * (K₆ + K₆ *
        (Nω + (2 * K₆ + 1) * (s * (s * K₆ + 1)) - 2).choose (Nω - 1))) := by
  classical
  let ramS := (Nω + s - 2).choose (Nω - 1)
  let M₃ := (2 * K₆ + 1) * (s * (s * K₆ + 1))
  let ramM₃ := (Nω + M₃ - 2).choose (Nω - 1)
  have hramS : 1 ≤ ramS := Nat.choose_pos (by omega)
  have hM₃ : 1 ≤ M₃ := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  intro i hi
  by_contra hge
  push Not at hge
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp
    (by rw [(S.tpl i).core.core.card_verts]; exact Nat.mul_pos (by omega) (by omega) :
      0 < (S.tpl i).core.core.verts.card)
  let J := S.indices.filter (fun j ↦ j ≠ i ∧
    ∃ v ∈ (S.tpl i).verts, ramS ≤ ((S.tpl j).verts.filter (G.Adj v)).card)
  let vOf : Fin S.n → V := fun j ↦
    if h : ∃ v ∈ (S.tpl i).verts, ramS ≤ ((S.tpl j).verts.filter (G.Adj v)).card
    then h.choose else v₀
  have hv_spec : ∀ j ∈ J, vOf j ∈ (S.tpl i).verts ∧
      ramS ≤ ((S.tpl j).verts.filter (G.Adj (vOf j))).card := fun j hj ↦ by
    have h := (Finset.mem_filter.mp hj).2.2
    simpa [vOf, h] using h.choose_spec
  have hv_adj : ∀ j ∈ J, ∃ u ∈ (S.tpl j).verts, G.Adj (vOf j) u := fun j hj ↦ by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hramS.trans (hv_spec j hj).2)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  let Jin := J.filter (fun j ↦ vOf j ∈ (S.tpl i).core.core.verts)
  have hJin : Jin.card ≤ p * w * K₆ := by
    have hsub : Jin ⊆ (S.tpl i).core.core.verts.biUnion (fun x ↦
        S.indices.filter (fun j ↦ x ∉ (S.tpl j).verts ∧ ∃ u ∈ (S.tpl j).verts, G.Adj x u)) := by
      intro j hj
      obtain ⟨hjJ, hvin⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjI, hji, _⟩ := Finset.mem_filter.mp hjJ
      exact Finset.mem_biUnion.mpr ⟨vOf j, hvin, Finset.mem_filter.mpr
        ⟨hjI, S.not_mem_verts_of_ne hi hjI hji.symm ((S.tpl i).core_subset hvin), hv_adj j hjJ⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun x hx ↦
        le_of_lt (h6 x (S.mem_vertexSet.mpr ⟨i, hi, (S.tpl i).core_subset hx⟩))).trans
        (by rw [Finset.sum_const, (S.tpl i).core.core.card_verts, smul_eq_mul])))
  let J₁ := J \ Jin
  have hJ₁ : p * w * (K₆ + K₆ * ramM₃) ≤ J₁.card := by
    have h1 : J.card - Jin.card ≤ J₁.card := Finset.le_card_sdiff Jin J
    have h2' : p * w * K₆ + p * w * (K₆ + K₆ * ramM₃) ≤ J.card := hge
    omega
  have hz_ex : ∀ j ∈ J₁, ∃ z ∈ (S.tpl i).core.core.verts, G.Adj z (vOf j) := fun j hj ↦ by
    obtain ⟨hjJ, hjnot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨A, hA, hdeg⟩ := (S.tpl i).many_nbrs (vOf j) (hv_spec j hjJ).1
      (fun h ↦ hjnot (Finset.mem_filter.mpr ⟨hjJ, h⟩))
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hθ.trans hdeg)
    obtain ⟨hzA, hadj⟩ := Finset.mem_filter.mp hz
    exact ⟨z, (S.tpl i).core.core.mem_verts.mpr ⟨A, hA, hzA⟩, hadj.symm⟩
  let zOf : Fin S.n → V := fun j ↦
    if h : ∃ z ∈ (S.tpl i).core.core.verts, G.Adj z (vOf j) then h.choose else v₀
  have hz_spec : ∀ j ∈ J₁, zOf j ∈ (S.tpl i).core.core.verts ∧ G.Adj (zOf j) (vOf j) :=
    fun j hj ↦ by
      have h := hz_ex j hj
      dsimp only [zOf]; split_ifs; exact h.choose_spec
  obtain ⟨z, hzC, hJ₂⟩ := exists_pigeonhole_filter
    (Finset.card_pos.mp (by
      rw [(S.tpl i).core.core.card_verts]; exact Nat.mul_pos (by omega) (by omega)))
    (fun j hj ↦ (hz_spec j hj).1) (by rw [(S.tpl i).core.core.card_verts]; exact hJ₁)
  let J₂ := J₁.filter (fun j ↦ zOf j = z)
  let Jz := S.indices.filter (fun j ↦ z ∉ (S.tpl j).verts ∧ ∃ u ∈ (S.tpl j).verts, G.Adj z u)
  have hJz : Jz.card < K₆ := h6 z (S.mem_vertexSet.mpr ⟨i, hi, (S.tpl i).core_subset hzC⟩)
  let J₃ := J₂ \ Jz
  have hJ₃ : K₆ * ramM₃ ≤ J₃.card := by
    have : J₂.card - Jz.card ≤ J₃.card := Finset.le_card_sdiff Jz J₂
    have : K₆ + K₆ * ramM₃ ≤ J₂.card := hJ₂
    omega
  have hJ₃_J : ∀ j ∈ J₃, j ∈ J := fun j hj ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1).1
  let Vimg : Finset V := J₃.image vOf
  have hVimg : ramM₃ ≤ Vimg.card := by
    have hfib : ∀ x ∈ Vimg, (J₃.filter (fun j ↦ vOf j = x)).card ≤ K₆ := fun x hx ↦ by
      obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hx
      have hsub : J₃.filter (fun j ↦ vOf j = vOf j₀) ⊆
          S.indices.filter (fun j ↦ vOf j₀ ∉ (S.tpl j).verts ∧
            ∃ u ∈ (S.tpl j).verts, G.Adj (vOf j₀) u) := fun j hj ↦ by
        obtain ⟨hj₃, hvj⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjI, hji, _⟩ := Finset.mem_filter.mp (hJ₃_J j hj₃)
        exact Finset.mem_filter.mpr ⟨hjI, S.not_mem_verts_of_ne hi hjI hji.symm
          (hv_spec j₀ (hJ₃_J j₀ hj₀)).1, by simpa [hvj] using hv_adj j (hJ₃_J j hj₃)⟩
      exact (Finset.card_le_card hsub).trans
        (le_of_lt (h6 (vOf j₀) (S.mem_vertexSet.mpr ⟨i, hi, (hv_spec j₀ (hJ₃_J j₀ hj₀)).1⟩)))
    have hsum : J₃.card ≤ Vimg.card * K₆ :=
      (Finset.card_le_card fun j hj ↦ Finset.mem_biUnion.mpr
        ⟨vOf j, Finset.mem_image_of_mem vOf hj, by simp [hj]⟩).trans
        (card_biUnion_le_card_mul hfib)
    exact Nat.le_of_mul_le_mul_left (by nlinarith : K₆ * ramM₃ ≤ K₆ * Vimg.card) (by omega)
  obtain ⟨B, hBsub, hBind, hBcard⟩ := exists_isNIndepSet_subset_of_cliqueFree hNω hM₃ hcf hVimg
  let jOf : V → Fin S.n := fun x ↦ if h : ∃ j ∈ J₃, vOf j = x then h.choose else i
  have hjOf_spec : ∀ x ∈ B, jOf x ∈ J₃ ∧ vOf (jOf x) = x := fun x hx ↦ by
    have h : ∃ j ∈ J₃, vOf j = x := Finset.mem_image.mp (hBsub hx)
    simpa [jOf, h] using h.choose_spec
  let J₅ : Finset (Fin S.n) := B.image jOf
  have hJ₅_sub : J₅ ⊆ J₃ := fun j hj ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj; exact (hjOf_spec x hx).1
  have hJ₅_card : J₅.card = M₃ := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy ↦ by
      rw [← (hjOf_spec x hx).2, ← (hjOf_spec y hy).2, hxy]), hBcard]
  have hJ₅_v_inj : Set.InjOn vOf J₅ := fun j₁ hj₁ j₂ hj₂ hveq ↦ by
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hj₂
    rw [(hjOf_spec x₁ hx₁).2, (hjOf_spec x₂ hx₂).2] at hveq; rw [hveq]
  have hJ₅_v_ind : ∀ j₁ ∈ J₅, ∀ j₂ ∈ J₅, ¬ G.Adj (vOf j₁) (vOf j₂) := fun j₁ hj₁ j₂ hj₂ hadj ↦ by
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hj₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hj₂
    rw [(hjOf_spec x₁ hx₁).2, (hjOf_spec x₂ hx₂).2] at hadj
    exact hBind hx₁ hx₂ hadj.ne hadj
  let R : Fin S.n → Fin S.n → Prop := fun j₁ j₂ ↦ ∃ u ∈ (S.tpl j₂).verts, G.Adj (vOf j₁) u
  have hRdeg : ∀ j₁ ∈ J₅,
      ({j₂ ∈ (J₅ : Set (Fin S.n)) | j₂ ≠ j₁ ∧ R j₁ j₂} : Set (Fin S.n)).ncard ≤ K₆ := by
    intro j₁ hj₁
    rw [ncard_rel_out_eq_card_filter]
    have hsub : J₅.filter (fun j₂ ↦ j₂ ≠ j₁ ∧ R j₁ j₂) ⊆
        S.indices.filter (fun j₂ ↦ vOf j₁ ∉ (S.tpl j₂).verts ∧
          ∃ u ∈ (S.tpl j₂).verts, G.Adj (vOf j₁) u) := fun j₂ hj₂ ↦ by
      obtain ⟨hj₂J₅, _, u, hu, hadj⟩ := Finset.mem_filter.mp hj₂
      obtain ⟨hj₂I, hj₂i, _⟩ := Finset.mem_filter.mp (hJ₃_J j₂ (hJ₅_sub hj₂J₅))
      exact Finset.mem_filter.mpr ⟨hj₂I, S.not_mem_verts_of_ne hi hj₂I hj₂i.symm
        (hv_spec j₁ (hJ₃_J j₁ (hJ₅_sub hj₁))).1, u, hu, hadj⟩
    exact (Finset.card_le_card hsub).trans
      (le_of_lt (h6 (vOf j₁) (S.mem_vertexSet.mpr ⟨i, hi,
        (hv_spec j₁ (hJ₃_J j₁ (hJ₅_sub hj₁))).1⟩)))
  obtain ⟨J₆, hJ₆sub, hJ₆card, hJ₆ind⟩ := exists_finset_indep_of_rel_outDegree_le J₅ R hRdeg
  have hJ₆_ge : s * (s * K₆ + 1) ≤ J₆.card := by
    rw [hJ₅_card] at hJ₆card
    exact Nat.le_of_mul_le_mul_left hJ₆card (by omega : 0 < 2 * K₆ + 1)
  have hJ₆_J : ∀ j ∈ J₆, j ∈ J := fun j hj ↦ hJ₃_J j (hJ₅_sub (hJ₆sub hj))
  have hbuild : ∀ m ≤ s, ∃ (idx : Fin m → Fin S.n) (L : Fin m → Finset V),
      (∀ r : Fin m, idx r ∈ J₆) ∧ Function.Injective idx ∧
      (∀ r : Fin m, L r ⊆ (S.tpl (idx r)).verts.filter (G.Adj (vOf (idx r))) ∧
        G.IsNIndepSet s (L r)) ∧
      (∀ r₁ r₂ : Fin m, r₁ < r₂ → ∀ u₁ ∈ L r₁, ∀ u₂ ∈ (S.tpl (idx r₂)).verts, ¬ G.Adj u₁ u₂) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
        fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
    | succ m ih =>
      obtain ⟨idx, L, hidx, hidx_inj, hL, hsep⟩ := ih (by omega)
      let Used : Finset (Fin S.n) := Finset.univ.image idx
      let AllL : Finset V := Finset.univ.biUnion L
      let Hit : Finset (Fin S.n) := AllL.biUnion (fun u ↦
        S.indices.filter (fun j ↦ u ∉ (S.tpl j).verts ∧ ∃ w ∈ (S.tpl j).verts, G.Adj u w))
      have hAllL : AllL.card ≤ m * s := by
        simpa using card_biUnion_le_card_mul (A := Finset.univ) (f := L) (k := s)
          fun r _ ↦ le_of_eq (hL r).2.2
      have hHit : Hit.card ≤ m * s * K₆ :=
        (card_biUnion_le_card_mul fun u hu ↦ by
          obtain ⟨r, _, hur⟩ := Finset.mem_biUnion.mp hu
          exact le_of_lt (h6 u (S.mem_vertexSet.mpr ⟨idx r, (Finset.mem_filter.mp
            (hJ₆_J (idx r) (hidx r))).1, (Finset.mem_filter.mp ((hL r).1 hur)).1⟩))).trans
          (Nat.mul_le_mul_right K₆ hAllL)
      have hBad : (Used ∪ Hit).card < J₆.card := by
        have hUsed : Used.card ≤ m := Finset.card_image_le.trans (by simp)
        have := (Finset.card_union_le Used Hit).trans (Nat.add_le_add hUsed hHit)
        have : m + m * s * K₆ = m * (s * K₆ + 1) := by ring
        have := Nat.mul_lt_mul_of_pos_right (by omega : m < s) (by omega : 0 < s * K₆ + 1)
        omega
      obtain ⟨jNew, hjNew⟩ := Finset.card_pos.mp (by
        have := Finset.le_card_sdiff (Used ∪ Hit) J₆; omega : 0 < (J₆ \ (Used ∪ Hit)).card)
      obtain ⟨hjNew₆, hjNewNot⟩ := Finset.mem_sdiff.mp hjNew
      obtain ⟨LNew, hLNewSub, hLNewInd⟩ := exists_isNIndepSet_subset_of_cliqueFree hNω
        (by omega : 1 ≤ s) hcf (hv_spec jNew (hJ₆_J jNew hjNew₆)).2
      refine ⟨Fin.snoc idx jNew, Fin.snoc L LNew,
        fun r ↦ Fin.lastCases (by simpa using hjNew₆) (fun r' ↦ by simpa using hidx r') r,
        fun r₁ r₂ heq ↦ Fin.lastCases (fun heq ↦ Fin.lastCases (fun _ ↦ rfl) (fun r₁' heq ↦ by
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
          exact (hjNewNot (Finset.mem_union_left _
            (heq ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r₁')))).elim) r₁ heq)
          (fun r₂' heq ↦ Fin.lastCases (fun heq ↦ by
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact (hjNewNot (Finset.mem_union_left _
              (heq.symm ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r₂')))).elim)
            (fun r₁' heq ↦ by
              simp only [Fin.snoc_castSucc] at heq
              exact congrArg Fin.castSucc (hidx_inj heq)) r₁ heq) r₂ heq,
        fun r ↦ Fin.lastCases (by simpa using ⟨hLNewSub, hLNewInd⟩)
          (fun r' ↦ by simpa using hL r') r, ?_⟩
      intro r₁ r₂ hlt u₁ hu₁ u₂ hu₂
      refine Fin.lastCases (fun hlt hu₂ ↦ ?_) (fun r₂' hlt hu₂ ↦ ?_) r₂ hlt hu₂
      · refine Fin.lastCases (fun h _ ↦ (lt_irrefl _ h).elim) (fun r₁' _ hu₁ ↦ ?_) r₁ hlt hu₁
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hu₁ hu₂
        intro hadj
        have hne : idx r₁' ≠ jNew := fun h ↦
          hjNewNot (Finset.mem_union_left _
            (h ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r₁')))
        have hrI : idx r₁' ∈ S.indices := (Finset.mem_filter.mp (hJ₆_J _ (hidx r₁'))).1
        have hjI : jNew ∈ S.indices := (Finset.mem_filter.mp (hJ₆_J jNew hjNew₆)).1
        have hu₁not : u₁ ∉ (S.tpl jNew).verts :=
          S.not_mem_verts_of_ne hrI hjI hne (Finset.mem_filter.mp ((hL r₁').1 hu₁)).1
        exact hjNewNot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u₁, Finset.mem_biUnion.mpr ⟨r₁', Finset.mem_univ _, hu₁⟩,
            Finset.mem_filter.mpr ⟨hjI, hu₁not, u₂, hu₂, hadj⟩⟩))
      · refine Fin.lastCases (fun h _ ↦ (not_lt_of_ge (Fin.le_last _) h).elim)
          (fun r₁' hlt hu₁ ↦ ?_) r₁ hlt hu₁
        simp only [Fin.snoc_castSucc] at hu₁ hu₂
        exact hsep r₁' r₂' (Fin.castSucc_lt_castSucc_iff.mp hlt) u₁ hu₁ u₂ hu₂
  obtain ⟨idx, L, hidx, hidx_inj, hL, hsep⟩ := hbuild s le_rfl
  let c : Fin s → V := fun r ↦ vOf (idx r)
  have hidx_I : ∀ r, idx r ∈ S.indices := fun r ↦ (Finset.mem_filter.mp (hJ₆_J _ (hidx r))).1
  have hidx_ne_i : ∀ r, idx r ≠ i := fun r ↦ (Finset.mem_filter.mp (hJ₆_J _ (hidx r))).2.1
  have hL_verts : ∀ r, ∀ u ∈ L r, u ∈ (S.tpl (idx r)).verts := fun r u hu ↦
    (Finset.mem_filter.mp ((hL r).1 hu)).1
  apply hfree
  refine radiusTwoTree_isIndContained_of_finset_leaves z c L
    (fun r ↦ by
      obtain ⟨hr₁, hzeq⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp (hJ₅_sub (hJ₆sub (hidx r)))).1
      exact hzeq ▸ (hz_spec (idx r) hr₁).2)
    (fun r₁ r₂ heq ↦ hidx_inj (hJ₅_v_inj (hJ₆sub (hidx r₁)) (hJ₆sub (hidx r₂)) heq))
    (fun r₁ r₂ ↦ hJ₅_v_ind (idx r₁) (hJ₆sub (hidx r₁)) (idx r₂) (hJ₆sub (hidx r₂)))
    (fun r ↦ le_of_eq (hL r).2.2.symm)
    (fun r u hu ↦ (Finset.mem_filter.mp ((hL r).1 hu)).2)
    (fun r u hu ↦ by
      have hznot : z ∉ (S.tpl (idx r)).verts :=
        S.not_mem_verts_of_ne hi (hidx_I r) (hidx_ne_i r).symm ((S.tpl i).core_subset hzC)
      have hrnotJz : idx r ∉ Jz := (Finset.mem_sdiff.mp (hJ₅_sub (hJ₆sub (hidx r)))).2
      exact ⟨fun heq ↦ hznot (heq ▸ hL_verts r u hu),
        fun hadj ↦ hrnotJz (Finset.mem_filter.mpr ⟨hidx_I r, hznot, u, hL_verts r u hu, hadj⟩)⟩)
    (fun r r' hne u hu ↦ ⟨fun heq ↦ S.not_mem_verts_of_ne (hidx_I r) hi (hidx_ne_i r)
      (hL_verts r u hu) (heq ▸ (hv_spec (idx r') (hJ₆_J _ (hidx r'))).1),
      fun hadj ↦ hJ₆ind (idx r') (hidx r') (idx r) (hidx r)
        (hidx_inj.ne hne.symm) ⟨u, hL_verts r u hu, hadj⟩⟩)
    (fun r ↦ (hL r).2.1)
    (fun r₁ r₂ hne ↦ ⟨Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
      S.not_mem_verts_of_ne (hidx_I r₁) (hidx_I r₂) (hidx_inj.ne hne)
        (hL_verts r₁ u hu₁) (hL_verts r₂ u hu₂),
      fun u₁ hu₁ u₂ hu₂ ↦ (lt_or_gt_of_ne hne).elim
        (fun h ↦ hsep r₁ r₂ h u₁ hu₁ u₂ (hL_verts r₂ u₂ hu₂))
        (fun h hadj ↦ hsep r₂ r₁ h u₂ hu₂ u₁ (hL_verts r₁ u₁ hu₁) hadj.symm)⟩)

/-! ### Stage 8: 7-Nice ⇒ 8-Nice ⇒ Product Coloring -/

private def TplSeq.IsEightNice {p w θ q : ℕ} (S : TplSeq G p w θ q) (r : ℕ) : Prop :=
  ∀ i ∈ S.indices, ∀ j ∈ S.indices, i ≠ j →
    ∀ v ∈ (S.tpl i).verts, ((S.tpl j).verts.filter (G.Adj v)).card < r

private lemma TplSeq.IsSevenNice.exists_cover_isEightNice {p w θ q r K₇ : ℕ}
    {S : TplSeq G p w θ q} (h7 : S.IsSevenNice r K₇) :
    ∃ P : Fin (2 * K₇ + 1) → Finset (Fin S.n),
      ∃ hsub : ∀ c, P c ⊆ S.indices,
        (∀ i ∈ S.indices, ∃ c, i ∈ P c) ∧
        ∀ c, (S.restrict (P c) (hsub c)).IsEightNice r := by
  classical
  let R₈ : Fin S.n → Fin S.n → Prop := fun i j ↦
    ∃ v ∈ (S.tpl i).verts, r ≤ ((S.tpl j).verts.filter (G.Adj v)).card
  have hdeg : ∀ i ∈ S.indices,
      ({j ∈ (S.indices : Set (Fin S.n)) | j ≠ i ∧ R₈ i j} : Set (Fin S.n)).ncard ≤ K₇ := by
    intro i hi
    rw [ncard_rel_out_eq_card_filter]
    exact le_of_lt (h7 i hi)
  obtain ⟨P, hsub, hcov, hind⟩ := exists_cover_indep_of_rel_outDegree_le S.indices R₈ hdeg
  refine ⟨P, hsub, hcov, fun c i hi j hj hij v hv ↦ ?_⟩
  by_contra hge
  push Not at hge
  exact hind c i hi j hj hij ⟨v, hv, hge⟩

private lemma TplSeq.IsEightNice.colorable [Finite V] {p w θ q r K₆ B : ℕ}
    {S : TplSeq G p w θ q} (h6 : S.IsSixNice K₆) (h8 : S.IsEightNice r) (hr : 1 ≤ r)
    (hB : ∀ i ∈ S.indices, (G.induce ((S.tpl i).verts : Set V)).Colorable B) :
    (G.induce (S.vertexSet : Set V)).Colorable (B * (K₆ * r)) := by
  classical
  let H := G.induce (S.vertexSet : Set V)
  let G₁ : SimpleGraph (S.vertexSet : Set V) :=
    { Adj x y := G.Adj x.1 y.1 ∧ ∃ i ∈ S.indices, x.1 ∈ (S.tpl i).verts ∧ y.1 ∈ (S.tpl i).verts
      symm := ⟨fun _ _ ⟨h, i, hi, hx, hy⟩ ↦ ⟨h.symm, i, hi, hy, hx⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x.1 h⟩ }
  let G₂ : SimpleGraph (S.vertexSet : Set V) :=
    { Adj x y := G.Adj x.1 y.1 ∧ ∀ i ∈ S.indices, ¬ (x.1 ∈ (S.tpl i).verts ∧ y.1 ∈ (S.tpl i).verts)
      symm := ⟨fun _ _ ⟨h, hnot⟩ ↦ ⟨h.symm, fun i hi ⟨hy, hx⟩ ↦ hnot i hi ⟨hx, hy⟩⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x.1 h⟩ }
  have hHle : H ≤ G₁ ⊔ G₂ := by
    intro x y hxy
    by_cases h : ∃ i ∈ S.indices, x.1 ∈ (S.tpl i).verts ∧ y.1 ∈ (S.tpl i).verts
    · exact Or.inl ⟨hxy, h⟩
    · push Not at h
      exact Or.inr ⟨hxy, fun i hi ⟨hx, hy⟩ ↦ h i hi hx hy⟩
  let idxOf (x : (S.vertexSet : Set V)) : Fin S.n := (S.mem_vertexSet.mp x.2).choose
  have hidxOf_mem : ∀ x, idxOf x ∈ S.indices := fun x ↦ (S.mem_vertexSet.mp x.2).choose_spec.1
  have hidxOf_v : ∀ x, x.1 ∈ (S.tpl (idxOf x)).verts :=
    fun x ↦ (S.mem_vertexSet.mp x.2).choose_spec.2
  have hidxOf_eq : ∀ x i, i ∈ S.indices → x.1 ∈ (S.tpl i).verts → idxOf x = i := by
    intro x i hi hx
    by_contra hne
    exact S.not_mem_verts_of_ne (hidxOf_mem x) hi hne (hidxOf_v x) hx
  have hG₁ : G₁.Colorable B := by
    let col : ∀ i : Fin S.n, (i ∈ S.indices) →
        (G.induce ((S.tpl i).verts : Set V)).Coloring (Fin B) :=
      fun i hi ↦ Classical.choice (hB i hi)
    refine ⟨Coloring.mk (fun x ↦ col (idxOf x) (hidxOf_mem x) ⟨x.1, hidxOf_v x⟩) ?_⟩
    intro x y ⟨hadj, i, hi, hx, hy⟩
    have hxeq : col (idxOf x) (hidxOf_mem x) ⟨x.1, hidxOf_v x⟩ = col i hi ⟨x.1, hx⟩ := by
      cases hidxOf_eq x i hi hx; rfl
    have hyeq : col (idxOf y) (hidxOf_mem y) ⟨y.1, hidxOf_v y⟩ = col i hi ⟨y.1, hy⟩ := by
      cases hidxOf_eq y i hi hy; rfl
    rw [hxeq, hyeq]
    exact (col i hi).valid hadj
  have hG₂ : G₂.Colorable (K₆ * r) := by
    refine colorable_of_forall_natCard_neighborSet_lt fun x ↦ ?_
    let Jnbr := S.indices.filter (fun j ↦ x.1 ∉ (S.tpl j).verts ∧
      ∃ u ∈ (S.tpl j).verts, G.Adj x.1 u)
    have hJnbr : Jnbr.card < K₆ := h6 x.1 x.2
    let Nfin : Finset V := Jnbr.biUnion (fun j ↦ (S.tpl j).verts.filter (G.Adj x.1))
    have hNfin_card : Nfin.card < K₆ * r :=
      (card_biUnion_le_card_mul fun j hj ↦ by
        obtain ⟨hjI, hxnot, _⟩ := Finset.mem_filter.mp hj
        exact le_of_lt (h8 (idxOf x) (hidxOf_mem x) j hjI (fun h ↦ hxnot (h ▸ hidxOf_v x))
          x.1 (hidxOf_v x))).trans_lt (Nat.mul_lt_mul_of_pos_right hJnbr (by omega))
    have hcard_le : Nat.card (G₂.neighborSet x) ≤ Nfin.card := by
      have : Fintype (G₂.neighborSet x) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Nfin]
      let f : G₂.neighborSet x → Nfin := fun y ↦ ⟨y.1.1, by
        obtain ⟨hadj, hnot⟩ := y.2
        have hxj : x.1 ∉ (S.tpl (idxOf y.1)).verts :=
          fun hx ↦ hnot (idxOf y.1) (hidxOf_mem y.1) ⟨hx, hidxOf_v y.1⟩
        exact Finset.mem_biUnion.mpr
          ⟨idxOf y.1, Finset.mem_filter.mpr ⟨hidxOf_mem y.1, hxj, y.1.1, hidxOf_v y.1, hadj⟩,
            Finset.mem_filter.mpr ⟨hidxOf_v y.1, hadj⟩⟩⟩
      exact Fintype.card_le_of_injective f fun _ _ h ↦
        Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val h))
    exact hcard_le.trans_lt hNfin_card
  exact (Colorable.sup_mul hG₁ hG₂).of_hom (Hom.ofLE hHle)

end CleaningHierarchy

section MainTheorem

private lemma colorable_transfer_universe {p s t' C : ℕ}
    (h : ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (radiusTwoTree s s) →
        ¬ (completeEquipartiteGraph p t' ⊑ G) → G.Colorable C)
    {W : Type*} [Finite W] (H : SimpleGraph W)
    (hfree : H.IsInducedSubgraphFree (radiusTwoTree s s))
    (hnot : ¬ (completeEquipartiteGraph p t' ⊑ H)) : H.Colorable C := by
  let e : ULift (Fin (Nat.card W)) ≃ W := Equiv.ulift.trans (Finite.equivFin W).symm
  let iso : H.comap e ≃g H := Iso.comap e H
  exact (h (H.comap e) ((iso.isInducedSubgraphFree_iff_left _).mpr hfree)
    fun ⟨f⟩ ↦ hnot ⟨iso.toCopy.comp f⟩).of_hom iso.symm.toHom

/-- Complete-equipartite inductive step for universal radius-two trees: if excluding
`radiusTwoTree s s` and `completeEquipartiteGraph p t'` (`p ≥ 2`, `s ≥ 2`) bounds the chromatic
number for every `t' ≥ 1`, then excluding `radiusTwoTree s s` and
`completeEquipartiteGraph (p + 1) t` (`t ≥ 1`) also bounds the chromatic number. -/
theorem exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph_succ
    {p s : ℕ} (hp : 2 ≤ p) (hs : 2 ≤ s)
    (ih : ∀ t' : ℕ, 1 ≤ t' → ∃ C : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (radiusTwoTree s s) →
        ¬ (completeEquipartiteGraph p t' ⊑ G) → G.Colorable C)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (radiusTwoTree s s) →
        ¬ (completeEquipartiteGraph (p + 1) t ⊑ G) → G.Colorable C := by
  let F : ∀ t' : ℕ, 1 ≤ t' → ℕ := fun t' ht' ↦ (ih t' ht').choose
  let Nω : ℕ := (p + 1) * t
  have hNω : 1 ≤ Nω := Nat.mul_pos (by omega) (by omega)
  let ram : ℕ → ℕ := fun k ↦ (Nω + k - 2).choose (Nω - 1)
  have hram_pos : ∀ k, 1 ≤ k → 1 ≤ ram k := fun k hk ↦ Nat.choose_pos (by omega)
  let θ : ℕ := s + t
  let θ₂ : ℕ := s * (s + 1) * θ + 1
  let q : ℕ := s * (s + 1) * θ + s
  let w : ℕ := max (t * q) (s * s * θ₂ + s + θ₂)
  have hw : 1 ≤ w := le_trans (by omega : 1 ≤ s * s * θ₂ + s + θ₂) (le_max_right _ _)
  have hqw : q + θ₂ ≤ w := by
    have hq_le : q ≤ s * s * θ₂ + s := by
      have : s * (s + 1) * θ ≤ θ₂ := Nat.le_succ _
      have : θ₂ ≤ s * s * θ₂ := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
      omega
    exact (Nat.add_le_add_right hq_le θ₂).trans (le_max_right _ _)
  let W : ℕ := ram w
  have hW : 1 ≤ W := hram_pos w hw
  let B : ℕ := p + p * w.choose t * F t ht
  let K₄ : ℕ := s + ram s
  let K₆ : ℕ := K₄ + ram ((2 * K₄ + 1) * s)
  let M₃ : ℕ := (2 * K₆ + 1) * (s * (s * K₆ + 1))
  let K₇ : ℕ := p * w * K₆ + p * w * (K₆ + K₆ * ram M₃)
  let Cseq : ℕ :=
    (2 * (t - 1) + 1) * ((2 * (p * w * s) + 1) *
      ((2 * (p * w * K₄) + 1) * ((2 * K₇ + 1) * (B * (K₆ * ram s)))))
  refine ⟨Cseq + F W hW, fun {V} _ G hfree hnot ↦ ?_⟩
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcf : G.CliqueFree Nω := cliqueFree_mul_of_not_completeEquipartiteGraph hnot
  have hind_free : ∀ S : Set V, (G.induce S).IsInducedSubgraphFree (radiusTwoTree s s) :=
    fun S h ↦ hfree (h.trans (Embedding.induce S).isIndContained)
  obtain ⟨S, -, hSex⟩ := exists_tplSeq_exhaust (G := G) (p := p) (w := w) (θ := θ) (q := q)
    (by omega) hw Finset.univ
  have hB : ∀ T : Tpl G p w θ q, (G.induce (T.verts : Set V)).Colorable B := fun T ↦
    T.colorable hw ht (by omega : t ≤ θ) hnot
      (fun U hU ↦ colorable_transfer_universe (ih t ht).choose_spec (G.induce U) (hind_free U) hU)
  have hSeq_col : (G.induce (S.vertexSet : Set V)).Colorable Cseq := by
    obtain ⟨P₁, hsub₁, hcov₁, h1⟩ :=
      S.exists_cover_isOneNice (by omega) hw ht (by omega) (le_max_left _ _) hnot
    refine S.colorable_of_cover_restrict P₁ hsub₁ hcov₁ fun c₁ ↦ ?_
    let S₁ := S.restrict (P₁ c₁) (hsub₁ c₁)
    have h2₁ : S₁.IsTwoNice s θ₂ := (h1 c₁).isTwoNice hp hw rfl rfl hqw hfree
    obtain ⟨P₃, hsub₃, hcov₃, h3⟩ := h2₁.exists_cover_isThreeNice
    refine S₁.colorable_of_cover_restrict P₃ hsub₃ hcov₃ fun c₃ ↦ ?_
    let S₃ := S₁.restrict (P₃ c₃) (hsub₃ c₃)
    have h4₃ : S₃.IsFourNice K₄ := (h3 c₃).isFourNice (h2₁.restrict _ _) hp hs hw hNω
      (le_trans (Nat.le_add_right _ _) (le_max_right _ _)) hcf hfree
    obtain ⟨P₅, hsub₅, hcov₅, h5⟩ := h4₃.exists_cover_isFiveNice
    refine S₃.colorable_of_cover_restrict P₅ hsub₅ hcov₅ fun c₅ ↦ ?_
    let S₅ := S₃.restrict (P₅ c₅) (hsub₅ c₅)
    have h6₅ : S₅.IsSixNice K₆ :=
      (h5 c₅).isSixNice (h4₃.restrict _ _) hs (by omega : s ≤ θ) hNω hcf hfree
    have h7₅ : S₅.IsSevenNice (ram s) K₇ :=
      h6₅.isSevenNice hp hs hw (by omega) (by omega) hNω hcf hfree
    obtain ⟨P₈, hsub₈, hcov₈, h8⟩ := h7₅.exists_cover_isEightNice
    refine S₅.colorable_of_cover_restrict P₈ hsub₈ hcov₈ fun c₈ ↦ ?_
    let S₈ := S₅.restrict (P₈ c₈) (hsub₈ c₈)
    exact (h8 c₈).colorable (h6₅.restrict _ _) (hram_pos s (by omega)) (fun i _ ↦ hB (S₈.tpl i))
  have hRem_col :
      (G.induce ((Finset.univ \ S.vertexSet : Finset V) : Set V)).Colorable (F W hW) := by
    refine colorable_transfer_universe (ih W hW).choose_spec _ (hind_free _) fun hK ↦ ?_
    obtain ⟨C, hCR⟩ := exists_stableCore_of_completeEquipartiteGraph_induce hNω hw hcf hK
    exact hSex C hCR
  refine colorable_of_union_induce (fun v ↦ ?_) hSeq_col hRem_col
  by_cases hv : v ∈ S.vertexSet
  · exact Or.inl hv
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)

end MainTheorem

end PaperLib.SimpleGraph
