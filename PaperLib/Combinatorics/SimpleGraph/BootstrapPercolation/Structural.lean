module

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

/-!
# Structural Graph Bootstrap Percolation Lemmas

This module develops structural results for $H$-bootstrap percolation on `SimpleGraph V`:

1. **Copy sequences and self-percolation**: `SimpleGraph.exists_bootstrap_copy_seq` extracts
   a chain of copies completed at steps `1, …, G.bootstrapTime H` sharing at least two vertices;
   `SimpleGraph.bootstrapClosure_eq_top_of_self` and
   `SimpleGraph.bootstrapIter_choose_two_eq_top_of_self` handle self-percolating targets.
2. **Process simulation**: `SimpleGraph.IsBootstrapSimulation` captures induced subgraphs whose
   bootstrap dynamics mimic a smaller target process, preserving `SimpleGraph.bootstrapTime`
   (`SimpleGraph.IsBootstrapSimulation.bootstrapTime_eq`).
3. **Growing cliques and star targets**: `SimpleGraph.growing_clique` propagates cliques along
   vertex orderings with preceding degree at least `H.minDegree - 1` (assuming `1 ≤ H.minDegree`),
   and `SimpleGraph.maxBootstrapTime_starGraph_le` bounds star bootstrap time by `t - 1`.

## Main declarations

- `SimpleGraph.exists_bootstrap_copy_seq`
- `SimpleGraph.bootstrapClosure_eq_top_of_self`,
  `SimpleGraph.bootstrapIter_choose_two_eq_bootstrapClosure`,
  `SimpleGraph.bootstrapIter_choose_two_eq_top_of_self`
- `SimpleGraph.IsBootstrapSimulation`, `SimpleGraph.isBootstrapSimulation_def`,
  `SimpleGraph.isBootstrapSimulation_iff`, `SimpleGraph.IsBootstrapSimulation.bootstrapTime_eq`
- `SimpleGraph.growing_clique`, `SimpleGraph.bootstrapTime_starGraph_le_of_finite`,
  `SimpleGraph.maxBootstrapTime_starGraph_le_of_finite`, `SimpleGraph.maxBootstrapTime_starGraph_le`
- `SimpleGraph.exists_nontrivial_isBootstrapSimulation_and_not`,
  `SimpleGraph.exists_growing_clique_sharpness_minDegree_zero`
-/

@[expose] public section

namespace SimpleGraph

section Structural

variable {V W V' W' : Type*}

private def IsStepCopy (G : SimpleGraph V) (H : SimpleGraph W) (t : ℕ) (φ : W ↪ V) : Prop :=
  ∃ a b : W, H.Adj a b ∧ ¬ (G.bootstrapIter H t).Adj (φ a) (φ b) ∧
    ∀ ⦃x y : W⦄, H.Adj x y → s(x, y) ≠ s(a, b) → (G.bootstrapIter H t).Adj (φ x) (φ y)

private lemma exists_isStepCopy_of_ne {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    (hne : G.bootstrapIter H t ≠ G.bootstrapIter H (t + 1)) : ∃ φ : W ↪ V, IsStepCopy G H t φ := by
  obtain ⟨u, v, huv1, huv0⟩ : ∃ u v, (G.bootstrapIter H (t + 1)).Adj u v ∧
      ¬ (G.bootstrapIter H t).Adj u v := by
    by_contra! hall; exact hne (le_antisymm (le_bootstrapStep _ _) fun u v huv ↦ hall u v huv)
  rw [bootstrapIter_succ, bootstrapStep_adj] at huv1
  rcases huv1 with h | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
  exacts [absurd h huv0, ⟨φ, a, b, hab, huv0, hφ⟩]

private lemma exists_prev_isStepCopy {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ}
    {φ' : W ↪ V} (hφ' : IsStepCopy G H (t + 1) φ') : ∃ φ : W ↪ V, IsStepCopy G H t φ ∧
      ∃ x₀ y₀ : W, x₀ ≠ y₀ ∧ φ' x₀ ∈ Set.range φ ∧ φ' y₀ ∈ Set.range φ := by
  obtain ⟨a', b', ha'b', hnot', hall'⟩ := hφ'
  obtain ⟨x₀, y₀, hx₀y₀, hne_edge, hnot_t⟩ : ∃ x₀ y₀ : W, H.Adj x₀ y₀ ∧ s(x₀, y₀) ≠ s(a', b') ∧
      ¬ (G.bootstrapIter H t).Adj (φ' x₀) (φ' y₀) := by
    by_contra! hprev
    exact hnot' (bootstrapStep_adj.mpr (.inr ⟨a', b', ha'b', φ', rfl, rfl, hprev⟩))
  have hadj_succ := hall' hx₀y₀ hne_edge; rw [bootstrapIter_succ, bootstrapStep_adj] at hadj_succ
  rcases hadj_succ with h | ⟨a, b, hab, φ, ha, hb, hφ⟩
  · exact absurd h hnot_t
  · refine ⟨φ, ⟨a, b, hab, ?_, hφ⟩, x₀, y₀, hx₀y₀.ne, ⟨a, ha⟩, ⟨b, hb⟩⟩
    simpa [ha, hb] using hnot_t

private noncomputable def stepBackCopy (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    ℕ → (W ↪ V) → (W ↪ V) := by
  classical exact fun k prev ↦
    if h : IsStepCopy G H (m - k) prev then
      if h0 : 0 < m - k then
        Classical.choose (exists_prev_isStepCopy
          (by rwa [show m - (k + 1) + 1 = m - k by omega] :
            IsStepCopy G H ((m - (k + 1)) + 1) prev))
      else prev
    else prev

private lemma stepBackCopy_spec {G : SimpleGraph V} {H : SimpleGraph W} {m k : ℕ} {prev : W ↪ V}
    (h1 : IsStepCopy G H (m - k) prev) (h0 : 0 < m - k) :
    IsStepCopy G H (m - (k + 1)) (stepBackCopy G H m k prev) ∧
      ∃ x₀ y₀ : W, x₀ ≠ y₀ ∧ prev x₀ ∈ Set.range (stepBackCopy G H m k prev) ∧
        prev y₀ ∈ Set.range (stepBackCopy G H m k prev) := by
  classical
  have h' : IsStepCopy G H ((m - (k + 1)) + 1) prev := by
    rwa [show m - (k + 1) + 1 = m - k by omega]
  have hstep : stepBackCopy G H m k prev = Classical.choose (exists_prev_isStepCopy h') := by
    simp only [stepBackCopy, h1, h0, ↓reduceDIte]
  rw [hstep]; exact Classical.choose_spec (exists_prev_isStepCopy h')

private lemma isStepCopy_map_rel {G : SimpleGraph V} {H : SimpleGraph W} {t : ℕ} {φ : W ↪ V}
    (h : IsStepCopy G H t φ) {x y : W} (hxy : H.Adj x y) :
    (G.bootstrapIter H (t + 1)).Adj (φ x) (φ y) := by
  rcases h with ⟨a, b, hab, _, hφ⟩; by_cases heq : s(x, y) = s(a, b)
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bootstrapStep_adj.mpr (.inr ⟨x, y, hab, φ, rfl, rfl, hφ⟩)
    · exact (bootstrapStep_adj.mpr (.inr ⟨y, x, hab, φ, rfl, rfl, hφ⟩)).symm
  · exact le_bootstrapStep _ _ (hφ hxy heq)

/-- Every `H`-bootstrap process admits a sequence of `H`-copies completed at steps
`1, …, G.bootstrapTime H` such that consecutive copies share at least two vertices. -/
theorem exists_bootstrap_copy_seq [Finite V] (G : SimpleGraph V) (H : SimpleGraph W) :
    ∃ c : Fin (G.bootstrapTime H) → H.Copy (G.bootstrapIter H (G.bootstrapTime H)),
      (∀ i : Fin (G.bootstrapTime H),
        ∃ c' : H.Copy (G.bootstrapIter H (i.1 + 1)),
          c i = (Copy.ofLE _ _ (G.bootstrapIter_mono_nat H i.2)).comp c' ∧
          ∃ a b : W, H.Adj a b ∧ ¬ (G.bootstrapIter H i.1).Adj (c i a) (c i b) ∧
            ∀ ⦃x y : W⦄, H.Adj x y → s(x, y) ≠ s(a, b) →
              (G.bootstrapIter H i.1).Adj (c i x) (c i y)) ∧
      ∀ (i : ℕ) (hi : i + 1 < G.bootstrapTime H),
        2 ≤ (Set.range (c ⟨i, Nat.lt_of_succ_lt hi⟩) ∩ Set.range (c ⟨i + 1, hi⟩)).ncard := by
  classical
  rcases Nat.eq_zero_or_pos (G.bootstrapTime H) with h0 | hpos
  · refine ⟨fun i ↦ Fin.elim0 (h0 ▸ i), fun i ↦ Fin.elim0 (h0 ▸ i), fun _ hi ↦ by omega⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hne_last : G.bootstrapIter H m ≠ G.bootstrapIter H (m + 1) :=
    le_bootstrapTime_iff.mp le_rfl m (by omega)
  let build : ℕ → (W ↪ V) :=
    Nat.rec (Classical.choose (exists_isStepCopy_of_ne hne_last)) (stepBackCopy G H m)
  have hbuild_spec : ∀ k ≤ m, IsStepCopy G H (m - k) (build k) := fun k hk ↦ by induction k with
    | zero => exact Classical.choose_spec (exists_isStepCopy_of_ne hne_last)
    | succ k ih => exact (stepBackCopy_spec (ih (Nat.le_of_succ_le hk)) (by omega)).1
  let c₀ : ∀ i : Fin (G.bootstrapTime H), H.Copy (G.bootstrapIter H (i.1 + 1)) := fun i ↦
    ⟨⟨build (m - i.1), fun {x y} hxy ↦ by
      have hik : m - (m - i.1) = i.1 := by omega
      simpa [hik] using isStepCopy_map_rel (hbuild_spec (m - i.1) (Nat.sub_le m i.1)) hxy⟩,
      (build (m - i.1)).injective⟩
  let c : Fin (G.bootstrapTime H) → H.Copy (G.bootstrapIter H (G.bootstrapTime H)) :=
    fun i ↦ (Copy.ofLE _ _ (G.bootstrapIter_mono_nat H i.2)).comp (c₀ i)
  have hc_coe : ∀ i : Fin (G.bootstrapTime H), ⇑(c i) = ⇑(build (m - i.1)) := fun _ ↦ rfl
  refine ⟨c, fun i ↦ ⟨c₀ i, rfl, ?_⟩, fun i hi ↦ ?_⟩
  · have hik : m - (m - i.1) = i.1 := by omega
    obtain ⟨a, b, hab, hnot, hall⟩ := hbuild_spec (m - i.1) (Nat.sub_le m i.1)
    rw [hc_coe]; exact ⟨a, b, hab, by simpa [hik] using hnot,
      fun x y hxy hne ↦ by simpa [hik] using hall hxy hne⟩
  · have hk_eq : m - i = (m - (i + 1)) + 1 := by omega
    obtain ⟨-, x₀, y₀, hne, hx₀, hy₀⟩ :=
      stepBackCopy_spec (hbuild_spec (m - (i + 1)) (Nat.sub_le m _)) (by omega)
    let u := build (m - (i + 1)) x₀; let v := build (m - (i + 1)) y₀
    have hsub : {u, v} ⊆
        Set.range (c ⟨i, Nat.lt_of_succ_lt hi⟩) ∩ Set.range (c ⟨i + 1, hi⟩) := by
      rw [hc_coe, hc_coe]; dsimp only; rw [hk_eq]; intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | rfl; exacts [⟨hx₀, ⟨x₀, rfl⟩⟩, ⟨hy₀, ⟨y₀, rfl⟩⟩]
    rw [← Set.ncard_pair ((build (m - (i + 1))).injective.ne hne)]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- If `H` is self-percolating (`H.bootstrapClosure H = ⊤`), then so is every supergraph `G` of `H`
on the same vertex type. -/
theorem bootstrapClosure_eq_top_of_self [Finite W] {H : SimpleGraph W}
    (hH : H.bootstrapClosure H = ⊤) {G : SimpleGraph W} (hHG : H ≤ G) :
    G.bootstrapClosure H = ⊤ := by
  let m := max (H.bootstrapTime H) (G.bootstrapTime H)
  have h1 : H.bootstrapIter H m = ⊤ := by
    rw [bootstrapIter_eq_of_bootstrapTime_le (le_max_left _ _), ← bootstrapClosure_def, hH]
  have h2 : G.bootstrapIter H m = G.bootstrapClosure H :=
    bootstrapIter_eq_of_bootstrapTime_le (le_max_right _ _)
  exact le_antisymm le_top (h1 ▸ h2 ▸ bootstrapIter_mono_left hHG m)

/-- On a finite vertex type, the iterate at `(Nat.card V).choose 2` equals
`G.bootstrapClosure H`. -/
theorem bootstrapIter_choose_two_eq_bootstrapClosure [Finite V] (G : SimpleGraph V)
    (H : SimpleGraph W) : G.bootstrapIter H ((Nat.card V).choose 2) = G.bootstrapClosure H :=
  bootstrapIter_eq_of_bootstrapTime_le (G.bootstrapTime_le_choose_two H)

/-- If `H` is self-percolating, any supergraph `G` of `H` becomes complete within
`(Nat.card W).choose 2` steps. -/
theorem bootstrapIter_choose_two_eq_top_of_self [Finite W] {H : SimpleGraph W}
    (hH : H.bootstrapClosure H = ⊤) {G : SimpleGraph W} (hHG : H ≤ G) :
    G.bootstrapIter H ((Nat.card W).choose 2) = ⊤ := by
  rw [bootstrapIter_choose_two_eq_bootstrapClosure, bootstrapClosure_eq_top_of_self hH hHG]

/-- The `H`-bootstrap process on `G` simulates the `H'`-bootstrap process on `G'` via
`ι : V' ↪ V` if `G.comap ι = G'` and newly added edges of `G.bootstrapIter H i` are the
`ι`-images of newly added edges of `G'.bootstrapIter H' i`. -/
def IsBootstrapSimulation (G : SimpleGraph V) (H : SimpleGraph W) (G' : SimpleGraph V')
    (H' : SimpleGraph W') (ι : V' ↪ V) : Prop :=
  G.comap ι = G' ∧ ∀ i : ℕ, (G.bootstrapIter H i).edgeSet \ G.edgeSet =
    Sym2.map ι '' ((G'.bootstrapIter H' i).edgeSet \ G'.edgeSet)

/-- Definitional expansion of `SimpleGraph.IsBootstrapSimulation`. -/
lemma isBootstrapSimulation_def (G : SimpleGraph V) (H : SimpleGraph W) (G' : SimpleGraph V')
    (H' : SimpleGraph W') (ι : V' ↪ V) :
    IsBootstrapSimulation G H G' H' ι = (G.comap ι = G' ∧ ∀ i : ℕ,
      (G.bootstrapIter H i).edgeSet \ G.edgeSet =
        Sym2.map ι '' ((G'.bootstrapIter H' i).edgeSet \ G'.edgeSet)) := rfl

/-- Logical characterization of `SimpleGraph.IsBootstrapSimulation`. -/
@[simp, grind =] theorem isBootstrapSimulation_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'} {ι : V' ↪ V} :
    IsBootstrapSimulation G H G' H' ι ↔ G.comap ι = G' ∧ ∀ i : ℕ,
      (G.bootstrapIter H i).edgeSet \ G.edgeSet =
        Sym2.map ι '' ((G'.bootstrapIter H' i).edgeSet \ G'.edgeSet) := Iff.rfl

private lemma edgeSet_eq_iff_sdiff_eq {U : Type*} {K K₁ K₂ : SimpleGraph U}
    (h1 : K ≤ K₁) (h2 : K ≤ K₂) :
    K₁.edgeSet = K₂.edgeSet ↔ K₁.edgeSet \ K.edgeSet = K₂.edgeSet \ K.edgeSet :=
  ⟨fun h ↦ by rw [h], fun h ↦ by
    rw [← Set.union_sdiff_cancel (edgeSet_mono h1),
      ← Set.union_sdiff_cancel (edgeSet_mono h2), h]⟩

/-- Simulating processes have identical bootstrap running times. -/
theorem IsBootstrapSimulation.bootstrapTime_eq {G : SimpleGraph V} {H : SimpleGraph W}
    {G' : SimpleGraph V'} {H' : SimpleGraph W'} {ι : V' ↪ V}
    (h : IsBootstrapSimulation G H G' H' ι) : G.bootstrapTime H = G'.bootstrapTime H' := by
  refine bootstrapTime_eq_of_iter_iff fun i ↦ ?_
  rw [← edgeSet_inj, ← edgeSet_inj,
    edgeSet_eq_iff_sdiff_eq (le_bootstrapIter G H i) (le_bootstrapIter G H (i + 1)),
    edgeSet_eq_iff_sdiff_eq (le_bootstrapIter G' H' i) (le_bootstrapIter G' H' (i + 1)),
    h.2 i, h.2 (i + 1), (Set.image_injective.mpr (Sym2.map.injective ι.injective)).eq_iff]

private lemma growing_clique_step [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hδ : 1 ≤ H.minDegree) {n m : ℕ} (v : Fin n ≃ V) (hm : Fintype.card W - 1 ≤ m) (hmn : m < n)
    {G K : SimpleGraph V} (hGK : G ≤ K) (hKcl : K.IsClique (v '' {j : Fin n | j.1 < m}))
    (hdeg : H.minDegree - 1 ≤ {j : Fin n | j.1 < m ∧ G.Adj (v j) (v ⟨m, hmn⟩)}.ncard) :
    (K.bootstrapStep H).IsClique (v '' {j : Fin n | j.1 < m + 1}) := by
  classical
  have hnonemptyW : Nonempty W := by by_contra! h; have := H.minDegree_of_subsingleton; omega
  let k₀ : Fin n := ⟨m, hmn⟩; let S : Set V := v '' {j : Fin n | j.1 < m}
  have hset_eq : v '' {j : Fin n | j.1 < m + 1} = insert (v k₀) S := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, S]; constructor
    · rintro ⟨j, hj, rfl⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      exacts [.inr ⟨j, hlt, rfl⟩, .inl (congrArg v (Fin.ext heq))]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [⟨k₀, Nat.lt_succ_self _, rfl⟩, ⟨j, Nat.lt_succ_of_lt hj, rfl⟩]
  rw [hset_eq, isClique_insert]; refine ⟨hKcl.mono (le_bootstrapStep _ _), fun u hu hne ↦ ?_⟩
  obtain ⟨j₀, hj₀, rfl⟩ := hu; by_cases hadj_K : K.Adj (v k₀) (v j₀)
  · exact le_bootstrapStep _ _ hadj_K
  rw [bootstrapStep_adj]; obtain ⟨w₀, hw₀⟩ := H.exists_minimal_degree_vertex
  obtain ⟨b₀, hb₀⟩ := (H.degree_pos_iff_exists_adj w₀).mp (by omega : 0 < H.degree w₀)
  let Nprev : Finset (Fin n) := Finset.univ.filter fun j ↦ j.1 < m ∧ G.Adj (v j) (v k₀)
  have hNprev_card : H.minDegree - 1 ≤ Nprev.card := by
    have hcoe : (Nprev : Set (Fin n)) = {j : Fin n | j.1 < m ∧ G.Adj (v j) (v k₀)} := by
      ext j; simp [Nprev]
    rwa [← Set.ncard_coe_finset, hcoe]
  obtain ⟨A, hAN, hA_card⟩ := Finset.exists_subset_card_eq hNprev_card
  have hj₀_not_A : j₀ ∉ A := fun h ↦ hadj_K (hGK (Finset.mem_filter.mp (hAN h)).2.2.symm)
  let N_w₀ : Finset W := (H.neighborFinset w₀).erase b₀
  have hN_w₀_card : N_w₀.card = H.minDegree - 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset w₀ b₀).mpr hb₀),
      card_neighborFinset_eq_degree, hw₀]
  let eA : N_w₀ ≃ A := Fintype.equivOfCardEq (by simp [hN_w₀_card, hA_card])
  let usedV : Finset V := insert (v j₀) (A.image v)
  have husedV_card : usedV.card = H.minDegree := by
    rw [Finset.card_insert_of_notMem fun hm' ↦ by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm'; exact hj₀_not_A (v.injective heq ▸ hj),
      Finset.card_image_of_injective A v.injective, hA_card]; omega
  let Sfin : Finset V := (Finset.univ.filter fun j : Fin n ↦ j.1 < m).image v
  have hSfin_coe : (Sfin : Set V) = S := by ext x; simp [Sfin, S]
  have husedV_sub : usedV ⊆ Sfin := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩)
    · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hxA; exact Finset.mem_image_of_mem v
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hAN hjA)).2.1⟩)
  have hSfin_card : Sfin.card = m := by
    rw [Finset.card_image_of_injective _ v.injective]
    exact (Finset.card_bij (fun j _ ↦ j.1) (fun _ hj ↦ by simpa using (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun q hq ↦ ⟨⟨q, (Finset.mem_range.mp hq).trans hmn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hq⟩, rfl⟩).trans
      (Finset.card_range m)
  let remW : Finset W := Finset.univ \ insert w₀ (H.neighborFinset w₀)
  have hrem_le : remW.card ≤ (Sfin \ usedV).card := by
    have hsub := Finset.card_le_univ (insert w₀ (H.neighborFinset w₀))
    rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w₀),
      card_neighborFinset_eq_degree, ← hw₀] at hsub
    have hremW_card : remW.card = Fintype.card W - 1 - H.minDegree := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem (H.notMem_neighborFinset_self w₀),
        card_neighborFinset_eq_degree, ← hw₀]; omega
    rw [hremW_card, Finset.card_sdiff_of_subset husedV_sub, hSfin_card, husedV_card]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem_le
  let eB : remW ≃ B := Fintype.equivOfCardEq (by simp [hBcard])
  have hmem_rem : ∀ {w : W}, w ≠ w₀ → w ≠ b₀ → w ∉ N_w₀ → w ∈ remW := fun h1 h2 h3 ↦ by
    simp only [remW, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      mem_neighborFinset, not_or, true_and]
    exact ⟨h1, fun hadj ↦ h3 (Finset.mem_erase.mpr ⟨h2, (H.mem_neighborFinset _ _).mpr hadj⟩)⟩
  let φFun : W → V := fun w ↦ if hw : w = w₀ then v k₀ else if hb : w = b₀ then v j₀
    else if hnw : w ∈ N_w₀ then v (eA ⟨w, hnw⟩).1 else (eB ⟨w, hmem_rem hw hb hnw⟩).1
  have hφ_w₀ : φFun w₀ = v k₀ := by simp [φFun]
  have hφ_b₀ : φFun b₀ = v j₀ := by simp [φFun, hb₀.ne']
  have hφ_A : ∀ {w : W} (hw : w ∈ N_w₀), φFun w = v (eA ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have h1 : w ≠ w₀ := fun h ↦ H.notMem_neighborFinset_self w₀ (h ▸ (Finset.mem_erase.mp hw).2)
    change (if h : w = w₀ then _ else if hb : w = b₀ then _
      else if hnw : w ∈ N_w₀ then v (eA ⟨w, hnw⟩).1 else _) = _
    simp only [h1, (Finset.mem_erase.mp hw).1, hw, ↓reduceDIte]
  have hφ_B : ∀ {w : W} (hw : w ∈ remW), φFun w = (eB ⟨w, hw⟩).1 := fun {w} hw ↦ by
    have hm := Finset.mem_sdiff.mp hw
    have h1 : w ≠ w₀ := fun h ↦ hm.2 (h ▸ Finset.mem_insert_self _ _)
    have h2 : w ≠ b₀ :=
      fun h ↦ hm.2 (Finset.mem_insert_of_mem (h ▸ (H.mem_neighborFinset _ _).mpr hb₀))
    have h3 : w ∉ N_w₀ := fun h ↦ hm.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mp h).2)
    change (if h : w = w₀ then _ else if hb : w = b₀ then _
      else if hnw : w ∈ N_w₀ then _ else (eB ⟨w, _⟩).1) = _
    simp only [h1, h2, h3, ↓reduceDIte]
  have hφ_mem_S : ∀ {w : W}, w ≠ w₀ → φFun w ∈ S := fun {w} hw ↦ by
    by_cases hb : w = b₀
    · rw [hb, hφ_b₀]; exact ⟨j₀, hj₀, rfl⟩
    · by_cases hnw : w ∈ N_w₀
      · rw [hφ_A hnw]; exact ⟨_, (Finset.mem_filter.mp (hAN (eA ⟨w, hnw⟩).2)).2.1, rfl⟩
      · rw [hφ_B (hmem_rem hw hb hnw), ← hSfin_coe]
        exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hBsub (eB ⟨w, hmem_rem hw hb hnw⟩).2)).1
  have hφ_inj : Function.Injective φFun := fun w₁ w₂ heq ↦ by
    have hne_k₀ : ∀ {w : W}, w ≠ w₀ → φFun w ≠ v k₀ := fun {w} hw h ↦ by
      obtain ⟨j, hj, hje⟩ := hφ_mem_S hw; rw [Set.mem_ofPred_eq] at hj
      have hv := congrArg Fin.val (v.injective (hje.trans h)); dsimp only [k₀] at hv; omega
    have hB_not : ∀ {w : W} (hw : w ∈ remW), (eB ⟨w, hw⟩).1 ∉ usedV :=
      fun {w} hw ↦ (Finset.mem_sdiff.mp (hBsub (eB ⟨w, hw⟩).2)).2
    have hmem_j₀ : v j₀ ∈ usedV := Finset.mem_insert_self _ _
    by_cases hw₁ : w₁ = w₀ <;> by_cases hw₂ : w₂ = w₀
    · exact hw₁.trans hw₂.symm
    · exact absurd (heq.symm.trans (hφ_w₀ ▸ hw₁ ▸ rfl)) (hne_k₀ hw₂)
    · exact absurd (heq.trans (hφ_w₀ ▸ hw₂ ▸ rfl)) (hne_k₀ hw₁)
    · by_cases hb₁ : w₁ = b₀ <;> by_cases hb₂ : w₂ = b₀
      · exact hb₁.trans hb₂.symm
      · rw [hb₁, hφ_b₀] at heq; by_cases hnw₂ : w₂ ∈ N_w₀
        · rw [hφ_A hnw₂] at heq; exact absurd (v.injective heq ▸ (eA ⟨w₂, hnw₂⟩).2) hj₀_not_A
        · rw [hφ_B (hmem_rem hw₂ hb₂ hnw₂)] at heq; exact absurd (heq ▸ hmem_j₀) (hB_not _)
      · rw [hb₂, hφ_b₀] at heq; by_cases hnw₁ : w₁ ∈ N_w₀
        · rw [hφ_A hnw₁] at heq; exact absurd ((v.injective heq).symm ▸ (eA ⟨w₁, hnw₁⟩).2) hj₀_not_A
        · rw [hφ_B (hmem_rem hw₁ hb₁ hnw₁)] at heq; exact absurd (heq.symm ▸ hmem_j₀) (hB_not _)
      · by_cases hnw₁ : w₁ ∈ N_w₀ <;> by_cases hnw₂ : w₂ ∈ N_w₀
        · rw [hφ_A hnw₁, hφ_A hnw₂] at heq
          exact congrArg Subtype.val (eA.injective (Subtype.ext (v.injective heq)))
        · rw [hφ_A hnw₁, hφ_B (hmem_rem hw₂ hb₂ hnw₂)] at heq; exact absurd (heq ▸
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (eA ⟨w₁, hnw₁⟩).2)) (hB_not _)
        · rw [hφ_B (hmem_rem hw₁ hb₁ hnw₁), hφ_A hnw₂] at heq; exact absurd (heq.symm ▸
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (eA ⟨w₂, hnw₂⟩).2)) (hB_not _)
        · rw [hφ_B (hmem_rem hw₁ hb₁ hnw₁), hφ_B (hmem_rem hw₂ hb₂ hnw₂)] at heq
          exact congrArg Subtype.val (eB.injective (Subtype.ext heq))
  refine .inr ⟨w₀, b₀, hb₀, ⟨φFun, hφ_inj⟩, hφ_w₀, hφ_b₀, fun x y hxy hne_e ↦ ?_⟩
  dsimp only [Function.Embedding.coeFn_mk]; by_cases hx : x = w₀
  · subst hx; have hynw : y ∈ N_w₀ :=
      Finset.mem_erase.mpr ⟨fun hy ↦ hne_e (by simp [hy]), (H.mem_neighborFinset _ _).mpr hxy⟩
    rw [hφ_w₀, hφ_A hynw]; exact hGK (Finset.mem_filter.mp (hAN (eA ⟨y, hynw⟩).2)).2.2.symm
  · by_cases hy : y = w₀
    · subst hy; have hxnw : x ∈ N_w₀ := Finset.mem_erase.mpr
        ⟨fun hx' ↦ hne_e (by simp [hx', Sym2.eq_swap]), (H.mem_neighborFinset _ _).mpr hxy.symm⟩
      rw [hφ_w₀, hφ_A hxnw]; exact hGK (Finset.mem_filter.mp (hAN (eA ⟨x, hxnw⟩).2)).2.2
    · exact hKcl (hφ_mem_S hx) (hφ_mem_S hy) (hφ_inj.ne hxy.ne)

/-- Growing-clique lemma (`Paper_II.tex` Lemma `lem:growing_clique`, requiring `1 ≤ H.minDegree`):
if the first `r = Fintype.card W - 1` vertices under `v : Fin n ≃ V` form a clique in `G` and every
subsequent vertex `v k` (`r ≤ k`) has at least `H.minDegree - 1` neighbours preceding it, then at
time `i` the first `min (r + i) n` vertices form a clique in `G.bootstrapIter H i`, and
`G.bootstrapIter H (n - r) = ⊤`. -/
theorem growing_clique [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hδ : 1 ≤ H.minDegree) {n : ℕ} (v : Fin n ≃ V) (hn : Fintype.card W ≤ n)
    {G : SimpleGraph V} (hcl₀ : G.IsClique (v '' {k : Fin n | k.1 < Fintype.card W - 1}))
    (hdeg : ∀ k : Fin n, Fintype.card W - 1 ≤ k.1 →
      H.minDegree - 1 ≤ {j : Fin n | j.1 < k.1 ∧ G.Adj (v j) (v k)}.ncard) :
    (∀ i : ℕ, (G.bootstrapIter H i).IsClique
        (v '' {k : Fin n | k.1 < min (Fintype.card W - 1 + i) n})) ∧
      G.bootstrapIter H (n - (Fintype.card W - 1)) = ⊤ := by
  set r : ℕ := Fintype.card W - 1; have hr_le : r ≤ n := (Nat.sub_le _ _).trans hn
  have hcl : ∀ i : ℕ,
      (G.bootstrapIter H i).IsClique (v '' {k : Fin n | k.1 < min (r + i) n}) := fun i ↦ by
    induction i with
    | zero => simpa [min_eq_left hr_le] using hcl₀
    | succ i ih =>
      by_cases hni : n ≤ r + i
      · rw [show min (r + (i + 1)) n = min (r + i) n by omega, bootstrapIter_succ]
        exact ih.mono (le_bootstrapStep _ _)
      have hri_lt : r + i < n := Nat.lt_of_not_ge hni
      rw [min_eq_left hri_lt.le] at ih; rw [min_eq_left hri_lt, bootstrapIter_succ]
      exact growing_clique_step hδ v (Nat.le_add_right r i) hri_lt (G.le_bootstrapIter H i) ih
        (hdeg ⟨r + i, hri_lt⟩ (Nat.le_add_right r i))
  refine ⟨hcl, isClique_univ.mp ?_⟩
  have hspec := hcl (n - r); have huniv : v '' {k : Fin n | k.1 < n} = Set.univ := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨v.symm x, (v.symm x).2, by simp⟩
  rwa [show min (r + (n - r)) n = n by omega, huniv] at hspec

private lemma bootstrapStep_starGraph_isUniversal_center {t : ℕ} {r b : Fin t}
    {G : SimpleGraph V} {φ : Fin t ↪ V} (hab : (starGraph r).Adj r b) (hnot : ¬ G.Adj (φ r) (φ b))
    (hφ : ∀ ⦃x y : Fin t⦄, (starGraph r).Adj x y → s(x, y) ≠ s(r, b) → G.Adj (φ x) (φ y)) :
    ¬ G.IsUniversal (φ r) ∧ (G.bootstrapStep (starGraph r)).IsUniversal (φ r) := by
  have hrb : r ≠ b := hab.1; refine ⟨fun hu ↦ hnot (hu (φ.injective.ne hrb)), fun w hne ↦ ?_⟩
  by_cases hmem : w ∈ Set.range φ
  · obtain ⟨c, rfl⟩ := hmem; have hcr : c ≠ r := fun hc ↦ hne (congrArg φ hc.symm)
    by_cases hcb : c = b
    · subst hcb; exact bootstrapStep_adj.mpr (.inr ⟨r, c, hab, φ, rfl, rfl, hφ⟩)
    · refine le_bootstrapStep _ _ (hφ (starGraph_center_adj hcr.symm) fun heq ↦ ?_)
      rcases Sym2.eq_iff.mp heq with ⟨_, hcb'⟩ | ⟨_, hcr'⟩; exacts [hcb hcb', hcr hcr']
  · let φ' : Fin t ↪ V := ⟨fun x ↦ if x = b then w else φ x, fun x y hxy ↦ by
      dsimp only at hxy; split_ifs at hxy with hx hy
      exacts [hx.trans hy.symm, absurd ⟨y, hxy.symm⟩ hmem, absurd ⟨x, hxy⟩ hmem, φ.injective hxy]⟩
    have hφ'r : φ' r = φ r := by change (if r = b then w else φ r) = φ r; simp [hrb]
    have hφ'b : φ' b = w := by change (if b = b then w else φ b) = w; simp
    refine bootstrapStep_adj.mpr (.inr ⟨r, b, hab, φ', hφ'r, hφ'b, fun x y hxy hne_e ↦ ?_⟩)
    have hne_b : ∀ {z : Fin t}, z ≠ b → φ' z = φ z := fun {z} hzb ↦ by
      change (if z = b then w else φ z) = φ z; simp [hzb]
    rcases (starGraph_adj.mp hxy).2 with rfl | rfl
    · rw [hφ'r, hne_b (fun h ↦ hne_e (by simp [h]))]; exact hφ hxy hne_e
    · rw [hφ'r, hne_b (fun h ↦ hne_e (by simp [h, Sym2.eq_swap]))]; exact hφ hxy hne_e

private lemma bootstrapStep_starGraph_isUniversal_of_not_adj {t : ℕ} {r : Fin t}
    {G : SimpleGraph V} {u v : V} (hnot : ¬ G.Adj u v)
    (hadj : (G.bootstrapStep (starGraph r)).Adj u v) :
    ∃ z : V, ¬ G.IsUniversal z ∧ (G.bootstrapStep (starGraph r)).IsUniversal z := by
  rw [bootstrapStep_adj] at hadj; rcases hadj with hG | ⟨a, b, hab, φ, rfl, rfl, hφ⟩
  · exact absurd hG hnot
  rcases (starGraph_adj.mp hab).2 with rfl | rfl
  · exact ⟨φ a, bootstrapStep_starGraph_isUniversal_center hab hnot hφ⟩
  · exact ⟨φ b, bootstrapStep_starGraph_isUniversal_center hab.symm (fun h ↦ hnot h.symm)
      fun x y hxy hne ↦ hφ hxy (by simpa [Sym2.eq_swap] using hne)⟩

private lemma bootstrapStep_starGraph_eq_top_of_finset_universalVerts {t : ℕ} (ht : 2 ≤ t)
    {r : Fin t} {G : SimpleGraph V} {S : Finset V} (hSsub : (S : Set V) ⊆ G.universalVerts)
    (hScard : S.card = t - 2) : G.bootstrapStep (starGraph r) = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x y hne ↦ ?_
  by_cases hx : x ∈ S; · exact le_bootstrapStep _ _ (hSsub hx hne)
  by_cases hy : y ∈ S; · exact le_bootstrapStep _ _ (hSsub hy hne.symm).symm
  obtain ⟨b, hb⟩ : ∃ b : Fin t, b ≠ r :=
    ⟨⟨if r.1 = 0 then 1 else 0, by have := ht; split_ifs <;> omega⟩, fun h ↦ by
      have hval := congrArg Fin.val h; dsimp only at hval; split_ifs at hval with hr <;> omega⟩
  let remF : Finset (Fin t) := Finset.univ \ {r, b}
  let eS : remF ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hb.symm, hScard])
  let φFun : Fin t → V := fun z ↦
    if hzr : z = r then x else if hzb : z = b then y else (eS ⟨z, by simp [remF, hzr, hzb]⟩).1
  have hφ_r : φFun r = x := by simp [φFun]
  have hφ_b : φFun b = y := by simp [φFun, hb]
  have hφ_mem : ∀ (z : Fin t), z ≠ r → z ≠ b → φFun z ∈ S := fun z hzr hzb ↦ by
    change (if h : z = r then x else if h' : z = b then y else (eS ⟨z, _⟩).1) ∈ S
    simp only [hzr, hzb, ↓reduceDIte]; exact (eS ⟨z, by simp [remF, hzr, hzb]⟩).2
  have hφ_inj : Function.Injective φFun := fun z₁ z₂ heq ↦ by
    by_cases hr₁ : z₁ = r <;> by_cases hr₂ : z₂ = r
    · exact hr₁.trans hr₂.symm
    · rw [hr₁, hφ_r] at heq; by_cases hb₂ : z₂ = b
      exacts [absurd (heq.trans (hb₂ ▸ hφ_b)) hne, absurd (heq ▸ hφ_mem z₂ hr₂ hb₂) hx]
    · rw [hr₂, hφ_r] at heq; by_cases hb₁ : z₁ = b
      exacts [absurd (heq.symm.trans (hb₁ ▸ hφ_b)) hne, absurd (heq.symm ▸ hφ_mem z₁ hr₁ hb₁) hx]
    · by_cases hb₁ : z₁ = b <;> by_cases hb₂ : z₂ = b
      · exact hb₁.trans hb₂.symm
      · rw [hb₁, hφ_b] at heq; exact absurd (heq ▸ hφ_mem z₂ hr₂ hb₂) hy
      · rw [hb₂, hφ_b] at heq; exact absurd (heq.symm ▸ hφ_mem z₁ hr₁ hb₁) hy
      · dsimp only [φFun] at heq; simp only [hr₁, hr₂, hb₁, hb₂, ↓reduceDIte] at heq
        exact congrArg Subtype.val (eS.injective (Subtype.ext heq))
  refine bootstrapStep_adj.mpr (.inr ⟨r, b, starGraph_center_adj hb.symm, ⟨φFun, hφ_inj⟩,
    hφ_r, hφ_b, fun z₁ z₂ hz hne_e ↦ ?_⟩)
  dsimp only [Function.Embedding.coeFn_mk]
  have aux : ∀ {v : Fin t}, (starGraph r).Adj r v → s(r, v) ≠ s(r, b) →
      G.Adj (φFun r) (φFun v) := fun {v} hrv hne' ↦ by
    rw [hφ_r]; exact (hSsub (hφ_mem v hrv.1.symm (fun h ↦ hne' (by simp [h])))
      (hφ_r ▸ hφ_inj.ne hrv.1.symm)).symm
  rcases (starGraph_adj.mp hz).2 with rfl | rfl
  exacts [aux hz hne_e, (aux hz.symm (by simpa [Sym2.eq_swap] using hne_e)).symm]

/-- Every `V`-graph has `starGraph r`-bootstrap running time at most `Nat.card W - 1`. -/
theorem bootstrapTime_starGraph_le_of_finite [Finite W] (r : W) (G : SimpleGraph V) :
    G.bootstrapTime (starGraph r) ≤ Nat.card W - 1 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W; let t : ℕ := Fintype.card W
  rw [Nat.card_eq_fintype_card]; change G.bootstrapTime (starGraph r) ≤ t - 1
  rcases Nat.eq_or_lt_of_le (Fintype.card_pos_iff.mpr ⟨r⟩ : 1 ≤ t) with ht1 | ht2
  · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp ht1.symm.le
    have hbot : starGraph r = ⊥ := Subsingleton.elim _ _; simp [hbot]
  let eW := Fintype.equivFin W; let r' : Fin t := eW r
  rw [bootstrapTime_congr_right G (⟨eW, by simp [starGraph_adj, r']⟩ : starGraph r ≃g starGraph r')]
  have hU : ∀ i : ℕ,
      (∀ j < i, G.bootstrapIter (starGraph r') j ≠ G.bootstrapIter (starGraph r') (j + 1)) →
        ∃ S : Finset V, (S : Set V) ⊆ (G.bootstrapIter (starGraph r') i).universalVerts ∧
          S.card = i := fun i ↦ by
    induction i with
    | zero => intro _; exact ⟨∅, by simp, rfl⟩
    | succ i ih =>
      intro hdiff; obtain ⟨S, hSsub, hScard⟩ := ih fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj)
      obtain ⟨u, v, huv1, huv0⟩ : ∃ u v, (G.bootstrapIter (starGraph r') (i + 1)).Adj u v ∧
          ¬ (G.bootstrapIter (starGraph r') i).Adj u v := by
        by_contra! hall; exact hdiff i (Nat.lt_succ_self i)
          (le_antisymm (le_bootstrapStep _ _) fun u v h ↦ hall u v h)
      obtain ⟨z, hz0, hz1⟩ := bootstrapStep_starGraph_isUniversal_of_not_adj huv0 huv1
      refine ⟨insert z S, fun w hw ↦ ?_,
        by rw [Finset.card_insert_of_notMem (fun h ↦ hz0 (hSsub h)), hScard]⟩
      rcases Finset.mem_insert.mp hw with rfl | hwS
      exacts [hz1, fun x hwx ↦ le_bootstrapStep _ _ (hSsub hwS hwx)]
  have hstab : ∃ k ≤ t - 1,
      G.bootstrapIter (starGraph r') k = G.bootstrapIter (starGraph r') (k + 1) := by
    by_cases hdiff : ∀ j < t - 2,
        G.bootstrapIter (starGraph r') j ≠ G.bootstrapIter (starGraph r') (j + 1)
    · obtain ⟨S, hSsub, hScard⟩ := hU (t - 2) hdiff
      have htop : G.bootstrapIter (starGraph r') (t - 1) = ⊤ := by
        rw [show t - 1 = (t - 2) + 1 by omega, bootstrapIter_succ]
        exact bootstrapStep_starGraph_eq_top_of_finset_universalVerts ht2 hSsub hScard
      exact ⟨t - 1, le_rfl, by rw [htop, bootstrapIter_succ, htop, bootstrapStep_top]⟩
    · push Not at hdiff; obtain ⟨j, hjlt, hj⟩ := hdiff; exact ⟨j, by omega, hj⟩
  obtain ⟨k, hk_le, hkeq⟩ := hstab
  exact (bootstrapTime_le_of_iter_eq hkeq).trans hk_le

/-- Every finite graph on `n` vertices has `starGraph r`-bootstrap running time at most
`Nat.card W - 1`. -/
theorem maxBootstrapTime_starGraph_le_of_finite [Finite W] (r : W) (n : ℕ) :
    maxBootstrapTime (starGraph r) n ≤ Nat.card W - 1 :=
  maxBootstrapTime_le_iff.mpr fun G ↦ bootstrapTime_starGraph_le_of_finite r G

/-- For `t ≥ 1` (`[NeZero t]`), `maxBootstrapTime (starGraph (0 : Fin t)) n ≤ t - 1`. -/
theorem maxBootstrapTime_starGraph_le {t : ℕ} [NeZero t] (n : ℕ) :
    maxBootstrapTime (starGraph (0 : Fin t)) n ≤ t - 1 := by
  simpa using maxBootstrapTime_starGraph_le_of_finite (0 : Fin t) n

end Structural

/-! ### `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private lemma isBootstrapSimulation_sum_bot {V W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hδ : 2 ≤ H.minDegree) (G : SimpleGraph V) (U : Type*) :
    IsBootstrapSimulation (G ⊕g (⊥ : SimpleGraph U)) H G H ⟨Sum.inl, Sum.inl_injective⟩ := by
  rw [isBootstrapSimulation_iff]; refine ⟨by ext u v; simp, fun i ↦ ?_⟩
  rw [bootstrapIter_sum_bot hδ]; ext e; induction e using Sym2.ind with | _ x y =>
  simp only [Set.mem_sdiff, mem_edgeSet, Set.mem_image]; constructor
  · rintro ⟨h1, h2⟩; rcases x with x | x <;> rcases y with y | y
    exacts [⟨s(x, y), ⟨by simpa using h1, by simpa using h2⟩, rfl⟩, by simp at h1,
      by simp at h1, by simp at h1]
  · rintro ⟨e', ⟨h1, h2⟩, he⟩; induction e' using Sym2.ind with | _ a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨by simpa using h1, by simpa using h2⟩,
      ⟨by simpa using h1.symm, fun h ↦ by simp at h; exact h2 h.symm⟩]

/-- `[Nontrivial]` positive and negative witness for `SimpleGraph.IsBootstrapSimulation`, together
with sharpness of `2 ≤ H.minDegree` in `SimpleGraph.bootstrapTime_sum_bot`. -/
theorem exists_nontrivial_isBootstrapSimulation_and_not :
    Nontrivial (Fin 3 ⊕ Fin 1) ∧
      IsBootstrapSimulation ((starGraph (0 : Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))
        (completeGraph (Fin 3)) (starGraph (0 : Fin 3)) (completeGraph (Fin 3))
        ⟨Sum.inl, Sum.inl_injective⟩ ∧
      ¬ IsBootstrapSimulation ((completeGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)))
        (starGraph (0 : Fin 3)) (completeGraph (Fin 3)) (starGraph (0 : Fin 3))
        ⟨Sum.inl, Sum.inl_injective⟩ ∧
      ((completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).bootstrapTime
          (starGraph (0 : Fin 3)) ≠
        (completeGraph (Fin 3)).bootstrapTime (starGraph (0 : Fin 3))) := by
  have hδK3 : 2 ≤ (completeGraph (Fin 3)).minDegree := by rw [minDegree_top, Fintype.card_fin]
  have hadj_P3 : ((completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).bootstrapStep
      (starGraph (0 : Fin 3))).Adj (.inl 0) (.inr 0) := by
    let φ : Fin 3 ↪ Fin 3 ⊕ Fin 1 :=
      ⟨![.inl 0, .inr 0, .inl 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    have hφ0 : φ 0 = .inl 0 := rfl; have hφ1 : φ 1 = .inr 0 := rfl; have hφ2 : φ 2 = .inl 1 := rfl
    refine bootstrapStep_adj.mpr (.inr ⟨0, 1, by simp [starGraph_adj], φ, hφ0, hφ1, fun x y _ _ ↦
      by fin_cases x <;> fin_cases y <;> simp_all [starGraph_adj, sum_adj]⟩)
  refine ⟨inferInstance, isBootstrapSimulation_sum_bot hδK3 _ _, fun hsim ↦ ?_, fun htime ↦ ?_⟩
  · have hmem : s(Sum.inl (0 : Fin 3), Sum.inr (0 : Fin 1)) ∈
        ((completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).bootstrapIter
          (starGraph (0 : Fin 3)) 1).edgeSet \
        (completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).edgeSet := ⟨hadj_P3, by simp⟩
    rw [hsim.2 1] at hmem; rcases hmem with ⟨e', -, he⟩
    induction e' using Sym2.ind with | _ a b => simp at he
  · rw [show (completeGraph (Fin 3)).bootstrapTime (starGraph (0 : Fin 3)) = 0 by simp,
      bootstrapTime_eq_zero_iff, isBootstrapStable_iff] at htime
    exact (by simp : ¬ (completeGraph (Fin 3) ⊕g (⊥ : SimpleGraph (Fin 1))).Adj (.inl 0) (.inr 0))
      (htime ▸ hadj_P3)

/-- Sharpness witness for `SimpleGraph.growing_clique`: omitting `1 ≤ H.minDegree` fails for
`H = ⊥ : SimpleGraph (Fin 2)` and `G = ⊥ : SimpleGraph (Fin 3)`. -/
theorem exists_growing_clique_sharpness_minDegree_zero :
    (⊥ : SimpleGraph (Fin 2)).minDegree = 0 ∧
      (⊥ : SimpleGraph (Fin 3)).IsClique {k | k.1 < Fintype.card (Fin 2) - 1} ∧
      (∀ k : Fin 3, Fintype.card (Fin 2) - 1 ≤ k.1 →
        (⊥ : SimpleGraph (Fin 2)).minDegree - 1 ≤
          {j : Fin 3 | j.1 < k.1 ∧ (⊥ : SimpleGraph (Fin 3)).Adj j k}.ncard) ∧
      (⊥ : SimpleGraph (Fin 3)).bootstrapIter (⊥ : SimpleGraph (Fin 2))
        (3 - (Fintype.card (Fin 2) - 1)) ≠ ⊤ := by
  refine ⟨by simp, IsClique.of_subsingleton ?_, fun _ _ ↦ Nat.zero_le _, fun htop ↦ ?_⟩
  · intro a ha b hb; simp at ha hb; exact Fin.ext (by omega)
  · rw [bootstrapIter_bot_right] at htop
    have h01 : (⊥ : SimpleGraph (Fin 3)).Adj 0 1 := htop ▸ (by decide); simp at h01

end Witnesses

end SimpleGraph
