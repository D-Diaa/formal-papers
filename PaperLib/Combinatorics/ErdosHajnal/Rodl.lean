module

public import PaperLib.Combinatorics.ErdosHajnal.Basic

/-!
# Rödl's Theorem via Iterative Sparse Bipartite Splitting

Reusable Layer-3 proof of Rödl's universal $\varepsilon$-restricted subgraph theorem completely from
first principles via iterative sparse bipartite splitting (without regularity lemmas).

## Main declarations

- `SimpleGraph.rodl_theorem_uniform`: for every natural number $h$ and every $\xi > 0$, there exists
  $\delta = \delta(h, \xi) > 0$ such that every finite graph $G$ omitting a fixed $h$-vertex induced
  subgraph $H$ contains a $\xi$-restricted subset $S \subseteq V(G)$ with $|S| \ge \delta |V(G)|$.
- `SimpleGraph.rodl_theorem`: single-graph specialization for an arbitrary finite graph `H`.
-/

@[expose] public section

namespace SimpleGraph

section RodlTheorem

private noncomputable def neighborIn {V : Type*} (G : SimpleGraph V) (u : V) (B : Finset V) :
    Finset V := by
  classical
  exact B.filter (fun w ↦ G.Adj u w)

private lemma mem_neighborIn {V : Type*} {G : SimpleGraph V} {u w : V} {B : Finset V} :
    w ∈ neighborIn G u B ↔ w ∈ B ∧ G.Adj u w := by
  classical
  simp [neighborIn]

private lemma neighborIn_subset {V : Type*} (G : SimpleGraph V) (u : V) (B : Finset V) :
    neighborIn G u B ⊆ B := fun _ hw ↦ (mem_neighborIn.mp hw).1

private lemma induce_neighborSet_ncard_eq {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (v : (S : Set V)) :
    ((G.induce (S : Set V)).neighborSet v).ncard = (neighborIn G v.1 S).card := by
  classical
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1; ext w
  simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Finset.mem_coe,
    exists_and_right, exists_eq_right, exists_prop, mem_neighborIn]

private noncomputable def crossEdges {V : Type*} (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (neighborIn G u B).card

private lemma crossEdges_comm {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  classical
  simp only [crossEdges, neighborIn, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [G.adj_comm]

private lemma crossEdges_union_left {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A₁ A₂ B : Finset V} (hdisj : Disjoint A₁ A₂) :
    crossEdges G (A₁ ∪ A₂) B = crossEdges G A₁ B + crossEdges G A₂ B :=
  Finset.sum_union hdisj

private lemma crossEdges_union_right {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    crossEdges G A (B₁ ∪ B₂) = crossEdges G A B₁ + crossEdges G A B₂ := by
  rw [crossEdges_comm, crossEdges_union_left G hdisj, crossEdges_comm G B₁ A,
    crossEdges_comm G B₂ A]

private lemma crossEdges_union_self {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {X U : Finset V} (hdisj : Disjoint X U) :
    crossEdges G (X ∪ U) (X ∪ U) =
      crossEdges G X X + 2 * crossEdges G X U + crossEdges G U U := by
  rw [crossEdges_union_left G hdisj, crossEdges_union_right G hdisj,
    crossEdges_union_right G hdisj, crossEdges_comm G U X]
  ring

private lemma crossEdges_self_le {V : Type*} (G : SimpleGraph V) (X : Finset V) :
    crossEdges G X X ≤ X.card * X.card := by
  calc crossEdges G X X
      ≤ ∑ _u ∈ X, X.card :=
        Finset.sum_le_sum fun u _ ↦ Finset.card_le_card (neighborIn_subset G u X)
    _ = X.card * X.card := by simp

private lemma exists_subset_card_eq_sum_le {V : Type*} (R : Finset V) (w : V → ℕ)
    {m : ℕ} (hm1 : 1 ≤ m) (hmR : m ≤ R.card) :
    ∃ X ⊆ R, X.card = m ∧ R.card * ∑ v ∈ X, w v ≤ m * ∑ v ∈ R, w v := by
  classical
  have hne : (R.powersetCard m).Nonempty := by
    obtain ⟨X, hXR, hXc⟩ := Finset.exists_subset_card_eq hmR
    exact ⟨X, Finset.mem_powersetCard.mpr ⟨hXR, hXc⟩⟩
  obtain ⟨X₀, hX₀, hmin⟩ := Finset.exists_min_image (R.powersetCard m) (fun X ↦ ∑ v ∈ X, w v) hne
  refine ⟨X₀, (Finset.mem_powersetCard.mp hX₀).1, (Finset.mem_powersetCard.mp hX₀).2, ?_⟩
  have hsum : ∑ X ∈ R.powersetCard m, ∑ v ∈ X, w v =
      (R.card - 1).choose (m - 1) * ∑ v ∈ R, w v := by
    have h1 : ∀ X ∈ R.powersetCard m,
        ∑ v ∈ X, w v = ∑ v ∈ R, if v ∈ X then w v else 0 := fun X hX ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hX).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    have heq : (R.powersetCard m).filter (fun X ↦ v ∈ X) =
        ((R.erase v).powersetCard (m - 1)).image (insert v) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨hXR, hXc⟩, hvX⟩
        refine ⟨X.erase v, ⟨Finset.erase_subset_erase v hXR, ?_⟩, Finset.insert_erase hvX⟩
        rw [Finset.card_erase_of_mem hvX, hXc]
      · rintro ⟨Y, ⟨hYR, hYc⟩, rfl⟩
        have hvY : v ∉ Y := fun h ↦ (Finset.mem_erase.mp (hYR h)).1 rfl
        refine ⟨⟨Finset.insert_subset hv (hYR.trans (Finset.erase_subset v R)), ?_⟩,
          Finset.mem_insert_self v Y⟩
        rw [Finset.card_insert_of_notMem hvY, hYc]; omega
    rw [heq, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem hv]
    intro Y₁ hY₁ Y₂ hY₂ h_ins
    have hv₁ : v ∉ Y₁ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hY₁).1 h)).1 rfl
    have hv₂ : v ∉ Y₂ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hY₂).1 h)).1 rfl
    have := congrArg (fun s ↦ s.erase v) h_ins
    simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using this
  have hmul_id : R.card * (R.card - 1).choose (m - 1) = m * R.card.choose m := by
    have h := Nat.add_one_mul_choose_eq (R.card - 1) (m - 1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hm1] at h
    linarith
  have hbound : R.card.choose m * (R.card * ∑ v ∈ X₀, w v) ≤
      R.card.choose m * (m * ∑ v ∈ R, w v) := by
    calc R.card.choose m * (R.card * ∑ v ∈ X₀, w v)
        = R.card * ((R.powersetCard m).card * ∑ v ∈ X₀, w v) := by
            rw [Finset.card_powersetCard]; ring
      _ ≤ R.card * ∑ X ∈ R.powersetCard m, ∑ v ∈ X, w v := by
            apply Nat.mul_le_mul_left
            rw [← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun X hX ↦ hmin X hX
      _ = R.card * ((R.card - 1).choose (m - 1) * ∑ v ∈ R, w v) := by rw [hsum]
      _ = (R.card * (R.card - 1).choose (m - 1)) * ∑ v ∈ R, w v := by ring
      _ = (m * R.card.choose m) * ∑ v ∈ R, w v := by rw [hmul_id]
      _ = R.card.choose m * (m * ∑ v ∈ R, w v) := by ring
  exact Nat.le_of_mul_le_mul_left hbound (Nat.choose_pos hmR)

private lemma exists_pairwiseDisjoint_finset_card_eq {V : Type*} (Y : Finset V) (m₀ : ℕ) :
    ∀ k : ℕ, k * m₀ ≤ Y.card →
      ∃ U : Fin k → Finset V,
        (∀ i, U i ⊆ Y) ∧ (∀ i, (U i).card = m₀) ∧ Pairwise fun i j ↦ Disjoint (U i) (U j) := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    intro hkm
    obtain ⟨U', hU'Y, hU'c, hU'd⟩ := ih (le_trans (Nat.mul_le_mul_right m₀ (Nat.le_succ k)) hkm)
    let S := Finset.univ.biUnion U'
    have hSY : S ⊆ Y := Finset.biUnion_subset.mpr fun i _ ↦ hU'Y i
    have hSc : S.card ≤ k * m₀ := Finset.card_biUnion_le.trans (by simp [hU'c])
    have hdiff : m₀ ≤ (Y \ S).card := by
      rw [Finset.card_sdiff_of_subset hSY]
      have hmul : k * m₀ + m₀ = (k + 1) * m₀ := by ring
      omega
    obtain ⟨A, hAY, hAc⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨Fin.snoc U' A, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simpa using hAY.trans Finset.sdiff_subset)
        (fun j ↦ by simpa using hU'Y j) i
    · intro i
      refine Fin.lastCases (by simpa using hAc) (fun j ↦ by simpa using hU'c j) i
    · intro i
      refine Fin.lastCases (fun j ↦ Fin.lastCases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j)
        (fun i' j ↦ Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j) i
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact Disjoint.mono hAY (Finset.subset_biUnion_of_mem U' (Finset.mem_univ j'))
          Finset.sdiff_disjoint
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact (Disjoint.mono hAY (Finset.subset_biUnion_of_mem U' (Finset.mem_univ i'))
          Finset.sdiff_disjoint).symm
      · simp only [Fin.snoc_castSucc]
        exact hU'd (fun h ↦ hij (congrArg Fin.castSucc h))

private lemma rodl_step1_pair_size {h m₀ yc i : ℕ} {x₀ : ℝ} (hh : 2 ≤ h) (hx₀0 : 0 < x₀)
    (hx₀1 : x₀ ≤ 1) (hm₀_pos : (0 : ℝ) < (m₀ : ℝ)) (hY_le : (yc : ℝ) ≤ 2 * (h : ℝ) * (m₀ : ℝ))
    (hi : i < h) {lc rc : ℝ} (hL : x₀ ^ i * (m₀ : ℝ) / (h : ℝ) ≤ lc)
    (hR : x₀ ^ i * (m₀ : ℝ) ≤ rc) :
    x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (yc : ℝ) ≤ lc ∧
    x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (yc : ℝ) ≤ rc := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hpow : x₀ ^ (h - 1) ≤ x₀ ^ i := pow_le_pow_of_le_one hx₀0.le hx₀1 (by omega)
  have hmulY : x₀ ^ (h - 1) * (yc : ℝ) ≤ x₀ ^ (h - 1) * (2 * (h : ℝ) * (m₀ : ℝ)) :=
    mul_le_mul_of_nonneg_left hY_le (by positivity)
  have hL_aux : x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (yc : ℝ) ≤
      x₀ ^ (h - 1) * (m₀ : ℝ) / (h : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hh_pos]; nlinarith
  have hL_out : x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (yc : ℝ) ≤ lc :=
    hL_aux.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow hm₀_pos.le) hh_pos.le).trans hL)
  have hR_aux : x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (yc : ℝ) ≤ x₀ ^ (h - 1) * (m₀ : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h2h : 2 * (h : ℝ) ≤ 2 * (h : ℝ) ^ 2 := by nlinarith
    have hstep := mul_le_mul_of_nonneg_left h2h (mul_nonneg (pow_nonneg hx₀0.le (h - 1)) hm₀_pos.le)
    linarith
  exact ⟨hL_out, hR_aux.trans ((mul_le_mul_of_nonneg_right hpow hm₀_pos.le).trans hR)⟩

private lemma rodl_step1_pair {V : Type*} (G : SimpleGraph V) {h : ℕ} (hh : 2 ≤ h)
    (H : SimpleGraph (Fin h)) (hG : G.IsInducedSubgraphFree H) {x₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ ≤ 1) (Y : Finset V) (hY : 2 * h ≤ Y.card) :
    ∃ L R : Finset V, L ⊆ Y ∧ R ⊆ Y ∧ Disjoint L R ∧
      x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (Y.card : ℝ) ≤ (L.card : ℝ) ∧
      x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (Y.card : ℝ) ≤ (R.card : ℝ) ∧
      ((∀ u ∈ L, ((neighborIn G u R).card : ℝ) ≤ x₀ * (R.card : ℝ)) ∨
       (∀ u ∈ L, ((neighborIn Gᶜ u R).card : ℝ) ≤ x₀ * (R.card : ℝ))) := by
  classical
  let m₀ : ℕ := Y.card / h
  have hm₀_ge : 2 ≤ m₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hY_le_m₀ : (Y.card : ℝ) ≤ 2 * (h : ℝ) * (m₀ : ℝ) := by
    have h1 : Y.card < h * m₀ + h := by
      simpa [m₀, Nat.mul_comm] using Nat.lt_div_mul_add (a := Y.card) (by omega : 0 < h)
    exact_mod_cast (by nlinarith : Y.card ≤ 2 * h * m₀)
  let GoodPair : Prop :=
    ∃ L R : Finset V, L ⊆ Y ∧ R ⊆ Y ∧ Disjoint L R ∧
      x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (Y.card : ℝ) ≤ (L.card : ℝ) ∧
      x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2) * (Y.card : ℝ) ≤ (R.card : ℝ) ∧
      ((∀ u ∈ L, ((neighborIn G u R).card : ℝ) ≤ x₀ * (R.card : ℝ)) ∨
       (∀ u ∈ L, ((neighborIn Gᶜ u R).card : ℝ) ≤ x₀ * (R.card : ℝ)))
  have hstep : ∀ i : ℕ, i ≤ h →
      GoodPair ∨ ∃ (v : Fin h → V) (U : Fin h → Finset V),
        (∀ a b : Fin h, a.1 < i → b.1 < i →
          (v a = v b → a = b) ∧ (G.Adj (v a) (v b) ↔ H.Adj a b)) ∧
        (∀ j : Fin h, i ≤ j.1 → U j ⊆ Y ∧ x₀ ^ i * (m₀ : ℝ) ≤ ((U j).card : ℝ)) ∧
        (∀ j₁ j₂ : Fin h, i ≤ j₁.1 → i ≤ j₂.1 → j₁ ≠ j₂ → Disjoint (U j₁) (U j₂)) ∧
        (∀ a j : Fin h, a.1 < i → i ≤ j.1 → ∀ u ∈ U j,
          v a ≠ u ∧ (G.Adj (v a) u ↔ H.Adj a j)) := by
    intro i
    induction i with
    | zero =>
      intro _
      right
      obtain ⟨y₀, _⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      obtain ⟨U₀, hU₀Y, hU₀c, hU₀d⟩ :=
        exists_pairwiseDisjoint_finset_card_eq Y m₀ h (Nat.mul_div_le Y.card h)
      refine ⟨fun _ ↦ y₀, U₀, fun _ _ ha ↦ absurd ha (Nat.not_lt_zero _),
        fun j _ ↦ ⟨hU₀Y j, by simp [hU₀c j]⟩, fun j₁ j₂ _ _ hne ↦ hU₀d hne,
        fun _ _ ha ↦ absurd ha (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi_le
      rcases ih (Nat.le_of_succ_le hi_le) with hgood | ⟨v, U, hv, hU, hUd, hUv⟩
      · exact Or.inl hgood
      · let i₀ : Fin h := ⟨i, hi_le⟩
        let compat : Fin h → V → Finset V :=
          fun j u ↦ (U j).filter (fun w ↦ G.Adj u w ↔ H.Adj i₀ j)
        let B : Fin h → Finset V :=
          fun j ↦ (U i₀).filter (fun u ↦ ((compat j u).card : ℝ) < x₀ * ((U j).card : ℝ))
        have hUi₀_pos : (0 : ℝ) < ((U i₀).card : ℝ) :=
          lt_of_lt_of_le (by positivity) (hU i₀ le_rfl).2
        by_cases hex : ∃ j : Fin h, i < j.1 ∧ ((U i₀).card : ℝ) / (h : ℝ) ≤ ((B j).card : ℝ)
        · left
          obtain ⟨j, hij, hBj⟩ := hex
          have hne : i₀ ≠ j := fun heq ↦ by
            have := congrArg Fin.val heq; simp only [i₀] at this; omega
          have hsz := rodl_step1_pair_size hh hx₀0 hx₀1 hm₀_pos hY_le_m₀ hi_le
            ((div_le_div_of_nonneg_right (hU i₀ le_rfl).2 (by positivity)).trans hBj)
            (hU j hij.le).2
          have hdisj_LR : Disjoint (B j) (U j) :=
            Disjoint.mono_left (Finset.filter_subset _ _) (hUd i₀ j le_rfl hij.le hne)
          refine ⟨B j, U j, (Finset.filter_subset _ _).trans (hU i₀ le_rfl).1,
            (hU j hij.le).1, hdisj_LR, hsz.1, hsz.2, ?_⟩
          by_cases hadj : H.Adj i₀ j
          · left; intro u hu
            have heq : neighborIn G u (U j) = compat j u := by
              ext w; simp [mem_neighborIn, compat, hadj]
            rw [heq]; exact (Finset.mem_filter.mp hu).2.le
          · right; intro u hu
            have heq : neighborIn Gᶜ u (U j) = compat j u := by
              ext w
              simp only [mem_neighborIn, compl_adj, compat, Finset.mem_filter, hadj, iff_false]
              exact ⟨fun ⟨hw, _, hna⟩ ↦ ⟨hw, hna⟩, fun ⟨hw, hna⟩ ↦ ⟨hw,
                fun heq ↦ Finset.disjoint_left.mp hdisj_LR hu (heq ▸ hw), hna⟩⟩
            rw [heq]; exact (Finset.mem_filter.mp hu).2.le
        · right
          push Not at hex
          let J : Finset (Fin h) := Finset.univ.filter (fun j : Fin h ↦ i < j.1)
          let bad : Finset V := J.biUnion B
          have hJ_lt : J.card < h := by
            have hnot : i₀ ∉ J := by simp [J, i₀]
            have hsub : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_univ _, fun heq ↦ hnot (heq ▸ Finset.mem_univ i₀)⟩
            simpa using Finset.card_lt_card hsub
          have hbad_lt : bad.card < (U i₀).card := by
            have hreal : (bad.card : ℝ) < ((U i₀).card : ℝ) := by
              calc (bad.card : ℝ)
                  ≤ ∑ j ∈ J, ((B j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
                _ ≤ ∑ _j ∈ J, ((U i₀).card : ℝ) / (h : ℝ) :=
                    Finset.sum_le_sum fun j hj ↦ (hex j (Finset.mem_filter.mp hj).2).le
                _ = (J.card : ℝ) * (((U i₀).card : ℝ) / (h : ℝ)) := by simp
                _ < (h : ℝ) * (((U i₀).card : ℝ) / (h : ℝ)) :=
                    mul_lt_mul_of_pos_right (by exact_mod_cast hJ_lt) (by positivity)
                _ = ((U i₀).card : ℝ) := mul_div_cancel₀ _ (by positivity)
            exact_mod_cast hreal
          have hdiff_ne : (U i₀ \ bad).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
            omega
          obtain ⟨w, hw⟩ := hdiff_ne
          have hwU : w ∈ U i₀ := (Finset.mem_sdiff.mp hw).1
          have hw_not_bad : w ∉ bad := (Finset.mem_sdiff.mp hw).2
          let v' : Fin h → V := Function.update v i₀ w
          let U' : Fin h → Finset V := fun j ↦ if i < j.1 then compat j w else U j
          refine ⟨v', U', ?_, ?_, ?_, ?_⟩
          · intro a b ha hb
            by_cases ha0 : a = i₀
            · subst ha0
              by_cases hb0 : b = i₀
              · subst hb0; simp [v']
              · have hbi : b.1 < i := by
                  have := Fin.ext_iff.not.mp hb0; dsimp [i₀] at this; omega
                have hbw := hUv b i₀ hbi le_rfl w hwU
                simp only [v', Function.update_self, Function.update_of_ne hb0]
                exact ⟨fun heq ↦ absurd heq.symm hbw.1,
                  by rw [G.adj_comm, H.adj_comm]; exact hbw.2⟩
            · have hai : a.1 < i := by
                have := Fin.ext_iff.not.mp ha0; dsimp [i₀] at this; omega
              by_cases hb0 : b = i₀
              · subst hb0
                have haw := hUv a i₀ hai le_rfl w hwU
                simp only [v', Function.update_self, Function.update_of_ne ha0]
                exact ⟨fun heq ↦ absurd heq haw.1, haw.2⟩
              · have hbi : b.1 < i := by
                  have := Fin.ext_iff.not.mp hb0; dsimp [i₀] at this; omega
                simp only [v', Function.update_of_ne ha0, Function.update_of_ne hb0]
                exact hv a b hai hbi
          · intro j hj
            have hij : i < j.1 := by omega
            have hw_not_Bj : w ∉ B j := fun hmem ↦
              hw_not_bad (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
                hmem⟩)
            have hge : x₀ * ((U j).card : ℝ) ≤ ((compat j w).card : ℝ) := by
              by_contra hlt; push Not at hlt
              exact hw_not_Bj (Finset.mem_filter.mpr ⟨hwU, hlt⟩)
            simp only [U', hij, ↓reduceIte]
            refine ⟨(Finset.filter_subset _ _).trans (hU j hij.le).1, ?_⟩
            calc x₀ ^ (i + 1) * (m₀ : ℝ)
                = x₀ * (x₀ ^ i * (m₀ : ℝ)) := by rw [pow_succ']; ring
              _ ≤ x₀ * ((U j).card : ℝ) := mul_le_mul_of_nonneg_left (hU j hij.le).2 hx₀0.le
              _ ≤ ((compat j w).card : ℝ) := hge
          · intro j₁ j₂ hj₁ hj₂ hne
            have h1 : U' j₁ ⊆ U j₁ := by
              dsimp [U']; split_ifs <;> [exact Finset.filter_subset _ _; exact Finset.Subset.rfl]
            have h2 : U' j₂ ⊆ U j₂ := by
              dsimp [U']; split_ifs <;> [exact Finset.filter_subset _ _; exact Finset.Subset.rfl]
            exact Disjoint.mono h1 h2 (hUd j₁ j₂ (by omega) (by omega) hne)
          · intro a j ha hj u hu
            have hij : i < j.1 := by omega
            simp only [U', hij, ↓reduceIte] at hu
            have huU : u ∈ U j := (Finset.mem_filter.mp hu).1
            by_cases ha0 : a = i₀
            · subst ha0
              have hne : i₀ ≠ j := fun heq ↦ by
                have := congrArg Fin.val heq; simp only [i₀] at this; omega
              simp only [v', Function.update_self]
              exact ⟨fun heq ↦ Finset.disjoint_left.mp (hUd i₀ j le_rfl hij.le hne) hwU
                (heq ▸ huU), (Finset.mem_filter.mp hu).2⟩
            · have hai : a.1 < i := by
                have := Fin.ext_iff.not.mp ha0; dsimp [i₀] at this; omega
              simp only [v', Function.update_of_ne ha0]
              exact hUv a j hai hij.le u huU
  rcases hstep h le_rfl with hgood | ⟨v, _, hv, _, _, _⟩
  · exact hgood
  · exfalso
    rw [isInducedSubgraphFree_iff] at hG
    exact hG.false ⟨⟨v, fun a b heq ↦ (hv a b a.2 b.2).1 heq⟩, fun {a b} ↦ (hv a b a.2 b.2).2⟩

private lemma rodl_extend_low_edge {V : Type*} (J : SimpleGraph V)
    (Y L R U' : Finset V) {p' m : ℕ} {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hm : 1 ≤ m) (hLY : L ⊆ Y)
    (hRY : R ⊆ Y) (hdisj : Disjoint L R) (hmR : m ≤ R.card)
    (hLR : ∀ u ∈ L, ((neighborIn J u R).card : ℝ) ≤ x₀ * (R.card : ℝ))
    (hU'L : U' ⊆ L) (hU'c : U'.card = p' * m)
    (hU'e : (crossEdges J U' U' : ℝ) ≤ ((p' : ℝ) + (p' : ℝ) ^ 2 * x₀) * (m : ℝ) ^ 2) :
    ∃ U ⊆ Y, U.card = (p' + 1) * m ∧
      (crossEdges J U U : ℝ) ≤
        (((p' + 1 : ℕ) : ℝ) + ((p' + 1 : ℕ) : ℝ) ^ 2 * x₀) * (m : ℝ) ^ 2 := by
  classical
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (by omega : 0 < R.card)
  have hcross_RU' : (crossEdges J R U' : ℝ) ≤ (U'.card : ℝ) * (x₀ * (R.card : ℝ)) := by
    rw [crossEdges_comm J R U', crossEdges]
    push_cast
    calc ∑ u ∈ U', ((neighborIn J u R).card : ℝ)
        ≤ ∑ _u ∈ U', x₀ * (R.card : ℝ) := Finset.sum_le_sum fun u hu ↦ hLR u (hU'L hu)
      _ = (U'.card : ℝ) * (x₀ * (R.card : ℝ)) := by simp
  obtain ⟨X, hXR, hXc, hXsum⟩ :=
    exists_subset_card_eq_sum_le R (fun v ↦ (neighborIn J v U').card) hm hmR
  have hcross_XU' : (crossEdges J X U' : ℝ) ≤ (p' : ℝ) * x₀ * (m : ℝ) ^ 2 := by
    have hmul : (R.card : ℝ) * (crossEdges J X U' : ℝ) ≤
        (R.card : ℝ) * ((p' : ℝ) * x₀ * (m : ℝ) ^ 2) := by
      have hXsum_r : (R.card : ℝ) * (crossEdges J X U' : ℝ) ≤
          (m : ℝ) * (crossEdges J R U' : ℝ) := by exact_mod_cast hXsum
      calc (R.card : ℝ) * (crossEdges J X U' : ℝ)
          ≤ (m : ℝ) * (crossEdges J R U' : ℝ) := hXsum_r
        _ ≤ (m : ℝ) * ((U'.card : ℝ) * (x₀ * (R.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hcross_RU' (Nat.cast_nonneg _)
        _ = (R.card : ℝ) * ((p' : ℝ) * x₀ * (m : ℝ) ^ 2) := by
            rw [hU'c]; push_cast; ring
    exact le_of_mul_le_mul_left hmul hR_pos
  have hdisj_XU' : Disjoint X U' := Disjoint.mono hXR hU'L hdisj.symm
  refine ⟨X ∪ U', Finset.union_subset (hXR.trans hRY) (hU'L.trans hLY), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_XU', hXc, hU'c]; ring
  · have hXX : (crossEdges J X X : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1 : (crossEdges J X X : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        exact_mod_cast (hXc ▸ crossEdges_self_le J X : crossEdges J X X ≤ m * m)
      linarith [sq (m : ℝ)]
    have hunion : (crossEdges J (X ∪ U') (X ∪ U') : ℝ) =
        (crossEdges J X X : ℝ) + 2 * (crossEdges J X U' : ℝ) + (crossEdges J U' U' : ℝ) := by
      exact_mod_cast crossEdges_union_self J hdisj_XU'
    rw [hunion]
    have hx₀m : 0 ≤ x₀ * (m : ℝ) ^ 2 := by positivity
    push_cast
    nlinarith

private lemma rodl_step2_ramsey {V : Type*} (G : SimpleGraph V) {h : ℕ}
    (hh : 2 ≤ h) (H : SimpleGraph (Fin h)) (hG : G.IsInducedSubgraphFree H) {x₀ w₀ : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ ≤ 1) (hw₀ : 2 * (h : ℝ) ≤ w₀) :
    let m := Nat.ceil w₀
    let c₁ := x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2)
    ∀ (N p q : ℕ), 1 ≤ p → 1 ≤ q → p + q = N →
      ∀ Y : Finset V, w₀ ≤ c₁ ^ (p + q - 2) * (Y.card : ℝ) →
        (∃ U ⊆ Y, U.card = p * m ∧
          (crossEdges G U U : ℝ) ≤ ((p : ℝ) + (p : ℝ) ^ 2 * x₀) * (m : ℝ) ^ 2) ∨
        (∃ U ⊆ Y, U.card = q * m ∧
          (crossEdges Gᶜ U U : ℝ) ≤ ((q : ℝ) + (q : ℝ) ^ 2 * x₀) * (m : ℝ) ^ 2) := by
  classical
  intro m c₁ N
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_le_one : c₁ ≤ 1 := by
    dsimp [c₁]
    rw [div_le_one (by positivity)]
    have hpow : x₀ ^ (h - 1) ≤ 1 := pow_le_one₀ hx₀0.le hx₀1
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
    nlinarith
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) hw₀)
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p q hp hq hN Y hY_card
    have hw₀_le_Y : w₀ ≤ (Y.card : ℝ) := hY_card.trans <| by
      simpa using mul_le_mul_of_nonneg_right
        (pow_le_one₀ hc₁_pos.le hc₁_le_one (n := p + q - 2)) (Nat.cast_nonneg Y.card)
    have hm_le_Y : m ≤ Y.card := Nat.ceil_le.mpr hw₀_le_Y
    have hY_2h : 2 * h ≤ Y.card := by
      have : ((2 * h : ℕ) : ℝ) ≤ (Y.card : ℝ) := by push_cast; exact hw₀.trans hw₀_le_Y
      exact_mod_cast this
    rcases Nat.eq_or_lt_of_le hp with rfl | hp2
    · left
      obtain ⟨U, hUY, hUc⟩ := Finset.exists_subset_card_eq hm_le_Y
      refine ⟨U, hUY, by simpa using hUc, ?_⟩
      have h1 : (crossEdges G U U : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
        exact_mod_cast (hUc ▸ crossEdges_self_le G U : crossEdges G U U ≤ m * m)
      have : 0 ≤ x₀ * (m : ℝ) ^ 2 := by positivity
      simp only [Nat.cast_one, one_pow, one_mul]; nlinarith [sq (m : ℝ)]
    · rcases Nat.eq_or_lt_of_le hq with rfl | hq2
      · right
        obtain ⟨U, hUY, hUc⟩ := Finset.exists_subset_card_eq hm_le_Y
        refine ⟨U, hUY, by simpa using hUc, ?_⟩
        have h1 : (crossEdges Gᶜ U U : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
          exact_mod_cast (hUc ▸ crossEdges_self_le Gᶜ U : crossEdges Gᶜ U U ≤ m * m)
        have : 0 ≤ x₀ * (m : ℝ) ^ 2 := by positivity
        simp only [Nat.cast_one, one_pow, one_mul]; nlinarith [sq (m : ℝ)]
      · obtain ⟨L, R, hLY, hRY, hdisj, hLc, hRc, hsp⟩ :=
          rodl_step1_pair G hh H hG hx₀0 hx₀1 Y hY_2h
        have hexp : p + q - 2 = (p + q - 3) + 1 := by omega
        have hw₀_L : w₀ ≤ c₁ ^ (p + q - 3) * (L.card : ℝ) := by
          calc w₀
              ≤ c₁ ^ ((p + q - 3) + 1) * (Y.card : ℝ) := hexp ▸ hY_card
            _ = c₁ ^ (p + q - 3) * (c₁ * (Y.card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ c₁ ^ (p + q - 3) * (L.card : ℝ) :=
                mul_le_mul_of_nonneg_left hLc (by positivity)
        have hmR : m ≤ R.card := Nat.ceil_le.mpr <| by
          calc w₀
              ≤ c₁ ^ ((p + q - 3) + 1) * (Y.card : ℝ) := hexp ▸ hY_card
            _ = c₁ ^ (p + q - 3) * (c₁ * (Y.card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ 1 * (R.card : ℝ) :=
                mul_le_mul (pow_le_one₀ hc₁_pos.le hc₁_le_one) hRc (by positivity) zero_le_one
            _ = (R.card : ℝ) := one_mul _
        rcases hsp with hspG | hspGc
        · have hsub := ih (p - 1 + q) (by omega) (p - 1) q (by omega) hq rfl L
            (by rwa [show p - 1 + q - 2 = p + q - 3 by omega])
          rcases hsub with ⟨U', hU'L, hU'c, hU'e⟩ | ⟨U, hUL, hUc, hUe⟩
          · left
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
              rodl_extend_low_edge G Y L R U' hx₀0.le hm1 hLY hRY hdisj hmR hspG hU'L hU'c hU'e
          · exact Or.inr ⟨U, hUL.trans hLY, hUc, hUe⟩
        · have hsub := ih (p + (q - 1)) (by omega) p (q - 1) hp (by omega) rfl L
            (by rwa [show p + (q - 1) - 2 = p + q - 3 by omega])
          rcases hsub with ⟨U, hUL, hUc, hUe⟩ | ⟨U', hU'L, hU'c, hU'e⟩
          · exact Or.inl ⟨U, hUL.trans hLY, hUc, hUe⟩
          · right
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ q)] using
              rodl_extend_low_edge Gᶜ Y L R U' hx₀0.le hm1 hLY hRY hdisj hmR hspGc hU'L hU'c hU'e

private lemma rodl_sparse_of_low_edge {V : Type*} (J : SimpleGraph V) (U : Finset V) {ξ : ℝ}
    (hξ : 0 < ξ) (hU_pos : 0 < U.card)
    (hlow : (crossEdges J U U : ℝ) ≤ (ξ / 4) * (U.card : ℝ) ^ 2) :
    ∃ S : Finset V, (J.induce (S : Set V)).IsEpsSparse ξ ∧ (U.card : ℝ) / 2 ≤ (S.card : ℝ) := by
  classical
  let S := U.filter (fun u ↦ ((neighborIn J u U).card : ℝ) ≤ (ξ / 2) * (U.card : ℝ))
  let B := U.filter (fun u ↦ (ξ / 2) * (U.card : ℝ) < ((neighborIn J u U).card : ℝ))
  have hSB : (S.card : ℝ) + (B.card : ℝ) = (U.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := U)
      (p := fun u ↦ ((neighborIn J u U).card : ℝ) ≤ (ξ / 2) * (U.card : ℝ))
    exact_mod_cast (by simpa only [not_le, S, B] using h : S.card + B.card = U.card)
  have hU_r : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos
  have hB_le : (B.card : ℝ) ≤ (U.card : ℝ) / 2 := by
    have hsum_B : (B.card : ℝ) * ((ξ / 2) * (U.card : ℝ)) ≤ (crossEdges J U U : ℝ) := by
      calc (B.card : ℝ) * ((ξ / 2) * (U.card : ℝ))
          = ∑ _u ∈ B, (ξ / 2) * (U.card : ℝ) := by simp
        _ ≤ ∑ u ∈ B, ((neighborIn J u U).card : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2.le
        _ ≤ ∑ u ∈ U, ((neighborIn J u U).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
        _ = (crossEdges J U U : ℝ) := by simp [crossEdges]
    have hmul : (B.card : ℝ) * ((ξ / 2) * (U.card : ℝ)) ≤
        ((U.card : ℝ) / 2) * ((ξ / 2) * (U.card : ℝ)) := by nlinarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hS_ge : (U.card : ℝ) / 2 ≤ (S.card : ℝ) := by linarith
  refine ⟨S, ?_, hS_ge⟩
  rw [isEpsSparse_def]
  intro v
  have hsub : neighborIn J v.1 S ⊆ neighborIn J v.1 U := fun w hw ↦
    mem_neighborIn.mpr ⟨(Finset.filter_subset _ _) (mem_neighborIn.mp hw).1,
      (mem_neighborIn.mp hw).2⟩
  rw [induce_neighborSet_ncard_eq, show (Nat.card (S : Set V) : ℝ) = (S.card : ℝ) by simp]
  calc ((neighborIn J v.1 S).card : ℝ)
      ≤ ((neighborIn J v.1 U).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ (ξ / 2) * (U.card : ℝ) := (Finset.mem_filter.mp v.2).2
    _ ≤ (ξ / 2) * (2 * (S.card : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ξ * (S.card : ℝ) := by ring

/-- **Uniform Rödl's Theorem.** For every natural number `h` and every $\xi > 0$, there exists
$\delta = \delta(h, \xi) > 0$ such that for every finite graph `H` on `h` vertices and every
induced-`H`-free finite graph `G`, there exists a $\xi$-restricted subset $S \subseteq V(G)$ of
size $|S| \ge \delta |V(G)|$. -/
theorem rodl_theorem_uniform.{u, v} (h : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {W : Type u} [Finite W] (H : SimpleGraph W), Nat.card W = h →
      ∀ {V : Type v} [Fintype V] (G : SimpleGraph V), G.IsInducedSubgraphFree H →
        ∃ S : Finset V, (G.induce (S : Set V)).IsEpsRestricted ξ ∧
          δ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
  by_cases hξ1 : 1 ≤ ξ
  · refine ⟨1, zero_lt_one, fun {W} _ H _ {V} _ G _ ↦ ⟨Finset.univ, Or.inl ?_, by simp⟩⟩
    rw [isEpsSparse_def]
    intro v
    have hle : ((G.induce ((Finset.univ : Finset V) : Set V)).neighborSet v).ncard ≤
        Fintype.card V := by
      rw [induce_neighborSet_ncard_eq]
      exact (Finset.card_le_card (neighborIn_subset G v.1 Finset.univ)).trans (by simp)
    rw [show (Nat.card ((Finset.univ : Finset V) : Set V) : ℝ) = (Fintype.card V : ℝ) by simp]
    calc (((G.induce ((Finset.univ : Finset V) : Set V)).neighborSet v).ncard : ℝ)
        ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hle
      _ ≤ ξ * (Fintype.card V : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hξ1
  · push Not at hξ1
    by_cases hh : h < 2
    · refine ⟨1, zero_lt_one, fun {W} _ H hcard {V} _ G hfree ↦ ?_⟩
      rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
      · refine ⟨∅, Or.inl fun v ↦ False.elim (by simpa using v.2), by simp [hV0]⟩
      · exfalso
        rw [isInducedSubgraphFree_iff] at hfree
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
        have : Fintype W := Fintype.ofFinite W
        have hsub : Subsingleton W :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
        exact hfree.false ⟨⟨fun _ ↦ v₀, fun a b _ ↦ Subsingleton.elim a b⟩, fun {a b} ↦ by
          rw [Subsingleton.elim a b]; simp⟩
    · push Not at hh
      let x₀ : ℝ := ξ / 8
      let c₁ : ℝ := x₀ ^ (h - 1) / (2 * (h : ℝ) ^ 2)
      let ℓ : ℕ := Nat.ceil (8 / ξ)
      let δ : ℝ := c₁ ^ (2 * ℓ - 2) / (2 * (h : ℝ))
      have hx₀0 : 0 < x₀ := by dsimp [x₀]; positivity
      have hx₀1 : x₀ ≤ 1 := by dsimp [x₀]; linarith
      have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
      have hℓ1 : 1 ≤ ℓ := Nat.ceil_pos.mpr (by positivity)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      refine ⟨δ, hδ_pos, fun {W} _ H hcard {V} _ G hfree ↦ ?_⟩
      classical
      rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
      · refine ⟨∅, Or.inl fun v ↦ False.elim (by simpa using v.2), by simp [hV0]⟩
      · have eW : W ≃ Fin h := (Finite.equivFin W).trans (finCongr hcard)
        let H' : SimpleGraph (Fin h) := H.comap eW.symm
        let iso : H' ≃g H := Iso.comap eW.symm H
        have hfree' : G.IsInducedSubgraphFree H' :=
          (iso.isInducedSubgraphFree_iff_right G).mpr hfree
        let w₀ : ℝ := c₁ ^ (2 * ℓ - 2) * (Fintype.card V : ℝ)
        by_cases hsmall : w₀ < 2 * (h : ℝ)
        · obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
          refine ⟨{v₀}, Or.inl (Finset.coe_singleton v₀ ▸
            isEpsSparse_induce_singleton G v₀ hξ.le), ?_⟩
          simp only [Finset.card_singleton, Nat.cast_one]
          have h1 : δ * (Fintype.card V : ℝ) = w₀ / (2 * (h : ℝ)) := by dsimp [δ, w₀]; ring
          rw [h1, div_le_one (by positivity)]
          exact hsmall.le
        · push Not at hsmall
          have hram := rodl_step2_ramsey G hh H' hfree' hx₀0 hx₀1 hsmall (ℓ + ℓ) ℓ ℓ hℓ1 hℓ1 rfl
            Finset.univ (by
              simp only [Finset.card_univ, show ℓ + ℓ - 2 = 2 * ℓ - 2 by omega]; exact le_rfl)
          let m : ℕ := Nat.ceil w₀
          have hm_ge : w₀ ≤ (m : ℝ) := Nat.le_ceil w₀
          have hℓ_ge : 8 / ξ ≤ (ℓ : ℝ) := Nat.le_ceil (8 / ξ)
          have hinv_ℓ : (1 : ℝ) / (ℓ : ℝ) ≤ ξ / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have := mul_le_mul_of_nonneg_right hℓ_ge hξ.le
            rw [div_mul_cancel₀ _ hξ.ne'] at this
            linarith
          have hlow_calc : ∀ J : SimpleGraph V, ∀ U : Finset V, U.card = ℓ * m →
              (crossEdges J U U : ℝ) ≤ ((ℓ : ℝ) + (ℓ : ℝ) ^ 2 * x₀) * (m : ℝ) ^ 2 →
              (crossEdges J U U : ℝ) ≤ (ξ / 4) * (U.card : ℝ) ^ 2 := fun J U hUc hUe ↦ by
            have h1 : ((ℓ : ℝ) + (ℓ : ℝ) ^ 2 * x₀) * (m : ℝ) ^ 2 =
                ((1 : ℝ) / (ℓ : ℝ) + x₀) * ((ℓ : ℝ) * (m : ℝ)) ^ 2 := by
              field_simp [(by positivity : (0 : ℝ) < (ℓ : ℝ)).ne']
            rw [hUc, Nat.cast_mul]
            calc (crossEdges J U U : ℝ)
                ≤ ((1 : ℝ) / (ℓ : ℝ) + x₀) * ((ℓ : ℝ) * (m : ℝ)) ^ 2 := h1 ▸ hUe
              _ ≤ (ξ / 4) * ((ℓ : ℝ) * (m : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_right (by dsimp [x₀]; linarith) (by positivity)
          have hU_size : ∀ U : Finset V, U.card = ℓ * m →
              0 < U.card ∧ δ * (Fintype.card V : ℝ) ≤ (U.card : ℝ) / 2 := fun U hUc ↦ by
            have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (lt_of_lt_of_le (by positivity) hsmall)
            refine ⟨by rw [hUc]; exact Nat.mul_pos hℓ1 hm1, ?_⟩
            have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
            have h1 : δ * (Fintype.card V : ℝ) = w₀ / (2 * (h : ℝ)) := by dsimp [δ, w₀]; ring
            have h2 : w₀ / (2 * (h : ℝ)) ≤ (m : ℝ) / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [show (0 : ℝ) ≤ w₀ by positivity]
            have h3 : (m : ℝ) / 2 ≤ ((ℓ * m : ℕ) : ℝ) / 2 := by
              push_cast
              have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
              nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
            rw [h1, hUc]; exact h2.trans h3
          rcases hram with ⟨U, _, hUc, hUe⟩ | ⟨U, _, hUc, hUe⟩
          · obtain ⟨hUpos, hUδ⟩ := hU_size U hUc
            obtain ⟨S, hSsp, hSc⟩ := rodl_sparse_of_low_edge G U hξ hUpos (hlow_calc G U hUc hUe)
            exact ⟨S, Or.inl hSsp, hUδ.trans hSc⟩
          · obtain ⟨hUpos, hUδ⟩ := hU_size U hUc
            obtain ⟨S, hSsp, hSc⟩ := rodl_sparse_of_low_edge Gᶜ U hξ hUpos (hlow_calc Gᶜ U hUc hUe)
            exact ⟨S, Or.inr (by rwa [compl_induce]), hUδ.trans hSc⟩

/-- **Rödl's Theorem.** For every finite graph `H` and every $\xi > 0$, there exists $\delta > 0$
such that every induced-`H`-free finite graph `G` admits a $\xi$-restricted vertex subset
$S \subseteq V(G)$ of size $|S| \ge \delta |V(G)|$. -/
theorem rodl_theorem.{u, v} {W : Type u} [Finite W] (H : SimpleGraph W) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type v} [Fintype V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree H →
      ∃ S : Finset V, (G.induce (S : Set V)).IsEpsRestricted ξ ∧
        δ * (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := rodl_theorem_uniform.{u, v} (Nat.card W) hξ
  exact ⟨δ, hδ, fun G hfree ↦ h H rfl G hfree⟩

end RodlTheorem

end SimpleGraph
