module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTriangleExtend

/-!
# Minimum-Degree Stability and Exact Turán Theorem for the Generalized Triangle

This module proves minimum-degree stability and the Frankl–Füredi / Keevash–Mubayi exact Turán
theorem for the 3-uniform generalized triangle `generalizedTriangle` (`F_5`), building on vertex
extendability (`GeneralizedTriangleExtend`) and classical edge-edit stability
(`GeneralizedTriangleStability`):

1. **Minimum-degree stability for `F_5`**:
   `isTripartite3_of_not_embeds_generalizedTriangle_minDegree_ge`.
2. **Exact Turán number and extremal uniqueness for `F_5`**:
   `exists_isIso_balancedTripartite3_of_not_embeds_generalizedTriangle`.

## Main declarations

- `TauCeti.UniformHypergraph.isTripartite3_of_not_embeds_generalizedTriangle_minDegree_ge`
- `TauCeti.UniformHypergraph.exists_isIso_balancedTripartite3_of_not_embeds_generalizedTriangle`

## References

- P. Frankl and Z. Füredi, *A new generalization of the Erdős–Ko–Rado theorem*, Combinatorica
  **3** (1983), 341–349.
- P. Keevash and D. Mubayi, *Stability theorems for cancellative hypergraphs*, J. Combin.
  Theory Ser. B **92** (2004), 163–175.
- X. Liu, D. Mubayi, and C. Reiher, *A unified approach to hypergraph stability*, J. Combin.
  Theory Ser. B **158** (2023), 36–62.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Induced Subtype Hypergraphs and Combinatorial Helpers -/

private lemma eq_triple_of_mem {V : Type*} [DecidableEq V] {e : Finset V} {a b c : V}
    (he3 : #e = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ e) (hb : b ∈ e) (hc : c ∈ e) : ({a, b, c} : Finset V) = e :=
  eq_of_subset_of_card_le
    (fun w hw ↦ by simp only [mem_insert, mem_singleton] at hw
                   rcases hw with rfl | rfl | rfl <;> assumption)
    (by rw [he3, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])

private lemma cast_choose_two_exact (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hreal : (2 * (n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)
  rcases n.eq_zero_or_pos with rfl | hn1; · simp
  push_cast [hn1] at hreal; linarith

private lemma cast_choose_three_exact (n : ℕ) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp
  · simp [show Nat.choose 1 3 = 0 by decide]
  · have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h1
      simp only [Nat.factorial] at h1; nlinarith
    have hreal : (6 * (n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [hn, (by omega : 1 ≤ n)] at hreal; linarith

private lemma mem_same_part_not_cross {V : Type*} [DecidableEq V] {U₁ U₂ U₃ e : Finset V}
    {u v : V} (hne : u ≠ v) (hu : u ∈ e) (hv : v ∈ e)
    (hsame : (u ∈ U₁ ∧ v ∈ U₁) ∨ (u ∈ U₂ ∧ v ∈ U₂) ∨ (u ∈ U₃ ∧ v ∈ U₃)) :
    ¬ IsCrossTriple U₁ U₂ U₃ e := fun hcr ↦ by
  rcases isCrossTriple_iff.mp hcr with ⟨h1, h2, h3⟩
  have hle : ∀ U : Finset V, u ∈ U → v ∈ U → #(e ∩ U) ≤ 1 → False := fun U huU hvU hU1 ↦ by
    have h2le := card_le_card (show ({u, v} : Finset V) ⊆ e ∩ U from fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_inter.mpr ⟨‹_›, ‹_›⟩)
    rw [card_pair hne] at h2le; omega
  rcases hsame with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩ | ⟨hu3, hv3⟩
  exacts [hle U₁ hu1 hv1 (by omega), hle U₂ hu2 hv2 (by omega), hle U₃ hu3 hv3 (by omega)]

private lemma third_part_of_cross {V : Type*} [DecidableEq V] {U₁ U₂ U₃ : Finset V}
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcr : IsCrossTriple U₁ U₂ U₃ {a, b, c}) :
    (c ∈ U₁ → a ∉ U₁ ∧ b ∉ U₁) ∧ (c ∈ U₂ → a ∉ U₂ ∧ b ∉ U₂) ∧ (c ∈ U₃ → a ∉ U₃ ∧ b ∉ U₃) ∧
      (a ∉ U₁ → b ∉ U₁ → c ∈ U₁) ∧ (a ∉ U₂ → b ∉ U₂ → c ∈ U₂) ∧
      (a ∉ U₃ → b ∉ U₃ → c ∈ U₃) := by
  have hnot : ∀ x : V, x ≠ c → x ∈ ({a, b, c} : Finset V) →
      ¬ (c ∈ U₁ ∧ x ∈ U₁) ∧ ¬ (c ∈ U₂ ∧ x ∈ U₂) ∧ ¬ (c ∈ U₃ ∧ x ∈ U₃) := fun x hxc hx ↦
    ⟨fun h ↦ mem_same_part_not_cross hxc.symm (by simp) hx (Or.inl h) hcr,
     fun h ↦ mem_same_part_not_cross hxc.symm (by simp) hx (Or.inr (Or.inl h)) hcr,
     fun h ↦ mem_same_part_not_cross hxc.symm (by simp) hx (Or.inr (Or.inr h)) hcr⟩
  have hca := hnot a hac (by simp); have hcb := hnot b hbc (by simp)
  have hU_mem : ∀ U : Finset V, #(({a, b, c} : Finset V) ∩ U) = 1 →
      a ∉ U → b ∉ U → c ∈ U := fun U hcard haU hbU ↦ by
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have hw_m := mem_inter.mp (hw.symm ▸ mem_singleton_self w)
    simp only [mem_insert, mem_singleton] at hw_m
    rcases hw_m.1 with rfl | rfl | rfl
    exacts [absurd hw_m.2 haU, absurd hw_m.2 hbU, hw_m.2]
  rcases isCrossTriple_iff.mp hcr with ⟨h1, h2, h3⟩
  exact ⟨fun hc ↦ ⟨fun ha ↦ hca.1 ⟨hc, ha⟩, fun hb ↦ hcb.1 ⟨hc, hb⟩⟩,
    fun hc ↦ ⟨fun ha ↦ hca.2.1 ⟨hc, ha⟩, fun hb ↦ hcb.2.1 ⟨hc, hb⟩⟩,
    fun hc ↦ ⟨fun ha ↦ hca.2.2 ⟨hc, ha⟩, fun hb ↦ hcb.2.2 ⟨hc, hb⟩⟩,
    hU_mem U₁ h1, hU_mem U₂ h2, hU_mem U₃ h3⟩

private lemma no_same_part_edge_of_miss_lt {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x y z : V} (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : ({x, y, z} : Finset V) ∈ H.edges)
    (hlt : #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
        #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) + #B + #C <
      #B * #C) : False := by
  let M₁ := (B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges
  let M₂ := (B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges
  let M₃ := (B ×ˢ C).filter fun p ↦ p.1 = z
  let M₄ := (B ×ˢ C).filter fun p ↦ p.2 = z
  have hM3 : #M₃ ≤ #C := card_le_card_of_injOn Prod.snd
    (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2)
    (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext
      ((mem_filter.mp (mem_coe.mp hp₁)).2.trans (mem_filter.mp (mem_coe.mp hp₂)).2.symm) hEq)
  have hM4 : #M₄ ≤ #B := card_le_card_of_injOn Prod.fst
    (fun p hp ↦ mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1)
    (fun _ hp₁ _ hp₂ hEq ↦ Prod.ext hEq
      ((mem_filter.mp (mem_coe.mp hp₁)).2.trans (mem_filter.mp (mem_coe.mp hp₂)).2.symm))
  have hne : ((B ×ˢ C) \ (M₁ ∪ M₂ ∪ M₃ ∪ M₄)).Nonempty := by
    rw [← card_pos]
    have hsub := card_sdiff_add_card_inter (B ×ˢ C) (M₁ ∪ M₂ ∪ M₃ ∪ M₄)
    have hinter := card_le_card (inter_subset_right (s₁ := B ×ˢ C) (s₂ := M₁ ∪ M₂ ∪ M₃ ∪ M₄))
    have hu1 := card_union_le (M₁ ∪ M₂ ∪ M₃) M₄
    have hu2 := card_union_le (M₁ ∪ M₂) M₃; have hu3 := card_union_le M₁ M₂
    have hM1 : #M₁ = #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) := rfl
    have hM2 : #M₂ = #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) := rfl
    rw [card_product] at hsub; omega
  rcases hne with ⟨⟨b, c⟩, hp⟩
  rcases mem_sdiff.mp hp with ⟨hpBC, hpNot⟩; rcases mem_product.mp hpBC with ⟨hbB, hcC⟩
  have hxbc : ({b, c, x} : Finset V) ∈ H.edges := by
    have hx' : ({x, b, c} : Finset V) ∈ H.edges := by
      by_contra hm
      exact hpNot (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hpBC, hm⟩))))
    convert hx' using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hybc : ({b, c, y} : Finset V) ∈ H.edges := by
    have hy' : ({y, b, c} : Finset V) ∈ H.edges := by
      by_contra hm
      exact hpNot (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨hpBC, hm⟩))))
    convert hy' using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
  have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp hBC hbB (by subst h; exact hcC)
  have hbx : b ≠ x := fun h ↦ Finset.disjoint_left.mp hAB hxA (by subst h; exact hbB)
  have hby : b ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hyA (by subst h; exact hbB)
  have hbz : b ≠ z := fun h ↦
    hpNot (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpBC, h⟩)))
  have hcx : c ≠ x := fun h ↦ Finset.disjoint_left.mp hAC hxA (by subst h; exact hcC)
  have hcy : c ≠ y := fun h ↦ Finset.disjoint_left.mp hAC hyA (by subst h; exact hcC)
  have hcz : c ≠ z := fun h ↦ hpNot (mem_union_right _ (mem_filter.mpr ⟨hpBC, h⟩))
  exact not_embeds_generalizedTriangle_elim hfree hbc hbx hby hbz hcx hcy hcz hxy hxz hyz
    hxbc hybc he

private lemma card_inter_le_one_of_miss_le {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    {A B C e : Finset V} {m : ℕ} (hm : (349999 : ℝ) ≤ (m : ℝ)) (heH : e ∈ H.edges)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (hBlo : (9 / 30 : ℝ) * (m : ℝ) ≤ (#B : ℝ)) (hClo : (9 / 30 : ℝ) * (m : ℝ) ≤ (#C : ℝ))
    (hBhi : (#B : ℝ) ≤ (11 / 30 : ℝ) * (m : ℝ)) (hChi : (#C : ℝ) ≤ (11 / 30 : ℝ) * (m : ℝ))
    (hmiss : ∀ u ∈ A, (#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
      (1 / 100 : ℝ) * (m : ℝ) ^ 2) : #(e ∩ A) ≤ 1 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #(e ∩ A))
  rcases mem_inter.mp hx with ⟨hxe, hxA⟩; rcases mem_inter.mp hy with ⟨hye, hyA⟩
  have hsub_xy : ({x, y} : Finset V) ⊆ e := fun w hw ↦ by
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  obtain ⟨z, hz⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hsub_xy, H.edge_card e heH, card_pair hxy] : #(e \ {x, y}) = 1)
  rcases mem_sdiff.mp (hz.symm ▸ mem_singleton_self z) with ⟨hze, hz_not⟩
  have hxz : x ≠ z := fun h ↦ hz_not (by subst h; simp)
  have hyz : y ≠ z := fun h ↦ hz_not (by subst h; simp)
  have he_eq := eq_triple_of_mem (H.edge_card e heH) hxy hxz hyz hxe hye hze
  have hlt_r : (#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) +
      (#((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) +
      (#B : ℝ) + (#C : ℝ) < (#B : ℝ) * (#C : ℝ) := by
    have := hmiss x hxA; have := hmiss y hyA; nlinarith
  exact no_same_part_edge_of_miss_lt hfree dAB dAC dBC hxA hyA hxy hxz hyz (he_eq ▸ heH)
    (by exact_mod_cast hlt_r)

private def subHypergraph {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (T : Finset V) : UniformHypergraph r ↥T where
  edges := (univ.powersetCard r).filter fun e ↦ e.map (Function.Embedding.subtype _) ∈ H.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma not_embeds_subHypergraph {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (hfree : ¬ F.Embeds H)
    (T : Finset V) : ¬ F.Embeds (subHypergraph H T) := by
  rw [embeds_iff]; rintro ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  refine hfree (embeds_iff.mpr ⟨Subtype.val ∘ f,
    isEmbed_iff.mpr ⟨Subtype.val_injective.comp hinj, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩)
  have heq : (e₀.image f).map (Function.Embedding.subtype _) = e₀.image (Subtype.val ∘ f) := by
    ext w; simp [Function.comp]
  exact heq ▸ (mem_filter.mp (hhom.image_mem he₀)).2

private lemma subtype_map_eq {V : Type*} [DecidableEq V] {T e : Finset V} (heT : e ⊆ T) :
    (e.subtype (· ∈ T)).map (Function.Embedding.subtype _) = e := by
  ext x; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, heT hx, hx, rfl⟩⟩

private lemma card_edges_subHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (T : Finset V) :
    #(subHypergraph H T).edges = #(H.induce T).edges :=
  card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _))
    (fun e he ↦ mem_induce_edges_iff.mpr ⟨(mem_filter.mp he).2, fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2⟩)
    (fun e₁ _ e₂ _ hEq ↦ by ext u; simpa [Finset.mem_map] using Finset.ext_iff.mp hEq u.1)
    (fun f hf ↦ by
      rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfT⟩; have hmap := subtype_map_eq hfT
      exact ⟨f.subtype (· ∈ T), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [← Finset.card_map (Function.Embedding.subtype _), hmap]; exact H.edge_card f hfH⟩,
        hmap.symm ▸ hfH⟩, hmap⟩)

private lemma degree_subHypergraph {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (T : Finset V) (u : ↥T) :
    (subHypergraph H T).degree u = (H.induce T).degree u.1 := by
  rw [degree_def, degree_def]
  refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _))
    (fun e he ↦ by
      rcases mem_incEdges_iff.mp he with ⟨heT, hue⟩
      exact mem_incEdges_iff.mpr ⟨mem_induce_edges_iff.mpr ⟨(mem_filter.mp heT).2, fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨w, _, rfl⟩; exact w.2⟩,
        Finset.mem_map.mpr ⟨u, hue, rfl⟩⟩)
    (fun e₁ _ e₂ _ hEq ↦ by ext w; simpa [Finset.mem_map] using Finset.ext_iff.mp hEq w.1)
    (fun f hf ↦ by
      rcases mem_incEdges_iff.mp hf with ⟨hfT, huf⟩
      rcases mem_induce_edges_iff.mp hfT with ⟨hfH, hfsub⟩; have hmap := subtype_map_eq hfsub
      exact ⟨f.subtype (· ∈ T), mem_incEdges_iff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by
          rw [← Finset.card_map (Function.Embedding.subtype _), hmap]; exact H.edge_card f hfH⟩,
        hmap.symm ▸ hfH⟩, mem_subtype.mpr huf⟩, hmap⟩)

private lemma push_subHypergraph_tripartition {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {T : Finset V} (htri : (subHypergraph H T).IsTripartite3) :
    ∃ Q₁ Q₂ Q₃ : Finset V, Disjoint Q₁ Q₂ ∧ Disjoint Q₁ Q₃ ∧ Disjoint Q₂ Q₃ ∧
      Q₁ ∪ Q₂ ∪ Q₃ = T ∧ ∀ e ∈ (H.induce T).edges, IsCrossTriple Q₁ Q₂ Q₃ e := by
  rcases isTripartite3_iff.mp htri with ⟨P₁, P₂, P₃, hPpart, hPcross⟩
  rcases isTripartition_iff.mp hPpart with ⟨d12, d13, d23, huP⟩
  let emb := Function.Embedding.subtype (· ∈ T)
  have hd : ∀ {A B : Finset ↥T}, Disjoint A B → Disjoint (A.map emb) (B.map emb) :=
    fun hAB ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_map.mp h1 with ⟨a, ha, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨b, hb, hEq⟩
      exact Finset.disjoint_left.mp hAB ha (emb.injective hEq ▸ hb)
  refine ⟨P₁.map emb, P₂.map emb, P₃.map emb, hd d12, hd d13, hd d23, ?_, fun e he ↦ ?_⟩
  · ext w
    simp only [emb, mem_union, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists]
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ((⟨_, hw, _, rfl⟩ | ⟨_, hw, _, rfl⟩) | ⟨_, hw, _, rfl⟩) <;> exact hw
    · have hm : (⟨w, hw⟩ : ↥T) ∈ P₁ ∪ P₂ ∪ P₃ := huP.symm ▸ mem_univ _
      simp only [mem_union] at hm; rcases hm with (h | h) | h
      exacts [Or.inl (Or.inl ⟨w, hw, h, rfl⟩), Or.inl (Or.inr ⟨w, hw, h, rfl⟩),
        Or.inr ⟨w, hw, h, rfl⟩]
  · rcases mem_induce_edges_iff.mp he with ⟨heH, heSub⟩; have hmap := subtype_map_eq heSub
    have he' : e.subtype (· ∈ T) ∈ (subHypergraph H T).edges :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [← Finset.card_map emb, hmap]; exact H.edge_card e heH⟩, hmap.symm ▸ heH⟩
    have hinter : ∀ P : Finset ↥T, #(e ∩ P.map emb) = #(e.subtype (· ∈ T) ∩ P) := fun P ↦
      card_bij (fun x hx ↦ ⟨x, heSub (mem_inter.mp hx).1⟩)
        (fun x hx ↦ by
          rcases mem_inter.mp hx with ⟨hxe, hxP⟩; rcases Finset.mem_map.mp hxP with ⟨y, hyP, hEq⟩
          have hyx : y = ⟨x, heSub hxe⟩ := Subtype.ext hEq
          exact mem_inter.mpr ⟨mem_subtype.mpr hxe, hyx ▸ hyP⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.1, mem_inter.mpr ⟨mem_subtype.mp (mem_inter.mp hy).1,
          Finset.mem_map.mpr ⟨y, (mem_inter.mp hy).2, rfl⟩⟩, Subtype.ext rfl⟩)
    rw [isCrossTriple_iff, hinter P₁, hinter P₂, hinter P₃]
    exact isCrossTriple_iff.mp (hPcross _ he')

private lemma degree_le_degree_induce_add {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {S : Finset V} {u : V} (huS : u ∈ S) :
    H.degree u ≤ (H.induce S).degree u + #(univ \ S) * Fintype.card V := by
  have hpart := (card_filter_add_card_filter_not (s := H.incEdges u) (fun e ↦ e ⊆ S)).symm
  have h1 : (H.incEdges u).filter (· ⊆ S) = (H.induce S).incEdges u := by
    ext e; simp [and_right_comm]
  have hsub : (H.incEdges u).filter (fun e ↦ ¬ e ⊆ S) ⊆
      (univ \ S).biUnion fun z ↦ H.edges.filter ({u, z} ⊆ ·) := fun e he ↦ by
    rcases mem_filter.mp he with ⟨he_inc, hnotS⟩; obtain ⟨z, hze, hzS⟩ := not_subset.mp hnotS
    exact mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨mem_univ z, hzS⟩, mem_filter.mpr
      ⟨(mem_incEdges_iff.mp he_inc).1, fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl; exacts [(mem_incEdges_iff.mp he_inc).2, hze]⟩⟩
  have h2 : #((H.incEdges u).filter fun e ↦ ¬ e ⊆ S) ≤ #(univ \ S) * Fintype.card V := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ z ∈ univ \ S, #(H.edges.filter ({u, z} ⊆ ·))
        ≤ ∑ _z ∈ univ \ S, Fintype.card V := sum_le_sum fun z hz ↦ by
          have huz : u ≠ z := fun h ↦ (mem_sdiff.mp hz).2 (h ▸ huS)
          have hco := H.codegree_pair_le_choose (by decide : 2 ≤ 3) huz
          rw [← codegree_def]; rw [Nat.choose_one_right] at hco; omega
      _ = #(univ \ S) * Fintype.card V := by rw [sum_const, smul_eq_mul]
  rw [degree_def, degree_def, ← h1]; omega

private lemma sum_filter_mem_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} (hE : ∀ e ∈ E, #e = 3) :
    ∑ v ∈ univ, #(E.filter (v ∈ ·)) = 3 * #E := by
  have h1 : ∀ v : V, #(E.filter (v ∈ ·)) = ∑ e ∈ E, if v ∈ e then 1 else 0 := fun v ↦ by
    rw [card_eq_sum_ones, sum_filter]
  simp_rw [h1]; rw [sum_comm]
  have h2 : ∀ e ∈ E, (∑ v : V, if v ∈ e then 1 else 0) = 3 := fun e he ↦ by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, hE e he]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma card_inter_add_eq_two_of_erase_subset {V : Type*} [DecidableEq V]
    {A B C e : Finset V} {v : V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C) (hve : v ∈ e) (he3 : #e = 3)
    (hsub : e.erase v ⊆ A ∪ B ∪ C) : #(e ∩ A) + #(e ∩ B) + #(e ∩ C) = 2 := by
  have hd1 : Disjoint (e ∩ A) (e ∩ B) := Disjoint.mono inter_subset_right inter_subset_right hAB
  have hd2 : Disjoint (e ∩ A ∪ e ∩ B) (e ∩ C) := disjoint_union_left.mpr
    ⟨Disjoint.mono inter_subset_right inter_subset_right hAC,
     Disjoint.mono inter_subset_right inter_subset_right hBC⟩
  have heq : (e ∩ A) ∪ (e ∩ B) ∪ (e ∩ C) = e.erase v := by
    ext w; simp only [mem_union, mem_inter, mem_erase]
    refine ⟨?_, fun ⟨hwv, hwe⟩ ↦ ?_⟩
    · rintro ((⟨hwe, hw⟩ | ⟨hwe, hw⟩) | ⟨hwe, hw⟩)
      exacts [⟨fun h ↦ hvA (h ▸ hw), hwe⟩, ⟨fun h ↦ hvB (h ▸ hw), hwe⟩, ⟨fun h ↦ hvC (h ▸ hw), hwe⟩]
    · have hw := hsub (mem_erase.mpr ⟨hwv, hwe⟩); simp only [mem_union] at hw; tauto
  rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, heq, card_erase_of_mem hve, he3]

private lemma card_miss_pairs_le_of_cross_induce {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S B C : Finset V} {x : V} (hxS : x ∉ S)
    (dBC : Disjoint B C) (hBS : B ⊆ S) (hCS : C ⊆ S)
    (hcr : ∀ e ∈ (H.induce (insert x S)).edges, x ∈ e → #(e ∩ B) = 1 ∧ #(e ∩ C) = 1) :
    #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
      (H.induce (insert x S)).degree x ≤ #B * #C := by
  have hdeg_le : (H.induce (insert x S)).degree x ≤
      #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∈ H.edges) := by
    rw [degree_def]
    refine (card_le_card (show (H.induce (insert x S)).incEdges x ⊆
        ((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∈ H.edges).image
          fun p ↦ ({x, p.1, p.2} : Finset V) from fun e he ↦ ?_)).trans card_image_le
    rcases mem_incEdges_iff.mp he with ⟨heInd, hxe⟩
    rcases mem_induce_edges_iff.mp heInd with ⟨heH, _⟩
    rcases hcr e heInd hxe with ⟨hB1, hC1⟩
    obtain ⟨b, hb⟩ := card_eq_one.mp hB1; obtain ⟨c, hc⟩ := card_eq_one.mp hC1
    have hb' := mem_inter.mp (hb.symm ▸ mem_singleton_self b)
    have hc' := mem_inter.mp (hc.symm ▸ mem_singleton_self c)
    have hxb : x ≠ b := fun h ↦ hxS (by subst h; exact hBS hb'.2)
    have hxc : x ≠ c := fun h ↦ hxS (by subst h; exact hCS hc'.2)
    have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp dBC hb'.2 (by subst h; exact hc'.2)
    have he_eq := eq_triple_of_mem (H.edge_card e heH) hxb hxc hbc hxe hb'.1 hc'.1
    exact mem_image.mpr ⟨(b, c), mem_filter.mpr
      ⟨mem_product.mpr ⟨hb'.2, hc'.2⟩, he_eq.symm ▸ heH⟩, he_eq⟩
  have hpart := card_filter_add_card_filter_not (s := B ×ˢ C)
    (fun p : V × V ↦ ({x, p.1, p.2} : Finset V) ∈ H.edges)
  rw [card_product] at hpart; omega

/-! ### 2. Minimum-Degree Stability for the Generalized Triangle -/

private lemma cross_avoid_of_subHypergraph_isTripartite3 {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S U₁' U₂' U₃' : Finset V} {v : V} (hvS : v ∉ S)
    (d12 : Disjoint U₁' U₂') (d13 : Disjoint U₁' U₃') (d23 : Disjoint U₂' U₃')
    (hS : U₁' ∪ U₂' ∪ U₃' = S)
    (hpart_miss : ∀ {A B C : Finset V},
      (A = U₁' ∧ B = U₂' ∧ C = U₃' ∨ A = U₂' ∧ B = U₁' ∧ C = U₃' ∨
       A = U₃' ∧ B = U₁' ∧ C = U₂') → A.Nonempty ∧
        ∀ x ∈ A, ∀ y ∈ A, #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
          #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) < #B * #C)
    (htri : (subHypergraph H (insert v S)).IsTripartite3) :
    (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
      #(e ∩ U₁') = 0 ∧ #(e ∩ U₂') = 1 ∧ #(e ∩ U₃') = 1) ∨
    (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
      #(e ∩ U₂') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₃') = 1) ∨
    (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
      #(e ∩ U₃') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₂') = 1) := by
  obtain ⟨Q₁, Q₂, Q₃, _, _, _, huQ, hQcr⟩ := push_subHypergraph_tripartition htri
  have hsameQ : ∀ {A B C : Finset V}, Disjoint A B → Disjoint A C → Disjoint B C →
      A ⊆ S → B ⊆ S → C ⊆ S →
      (∀ x ∈ A, ∀ y ∈ A, #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
        #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) < #B * #C) →
      ∀ x ∈ A, ∀ y ∈ A, (x ∈ Q₁ ↔ y ∈ Q₁) ∧ (x ∈ Q₂ ↔ y ∈ Q₂) ∧ (x ∈ Q₃ ↔ y ∈ Q₃) :=
    fun {A B C} dAB dAC dBC hAS hBS hCS hlt x hxA y hyA ↦ by
      let M₁ := (B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges
      let M₂ := (B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges
      have hne : ((B ×ˢ C) \ (M₁ ∪ M₂)).Nonempty := by
        rw [← card_pos]
        have hs := card_sdiff_add_card_inter (B ×ˢ C) (M₁ ∪ M₂)
        have hi := card_le_card (inter_subset_right (s₁ := B ×ˢ C) (s₂ := M₁ ∪ M₂))
        have hu := card_union_le M₁ M₂
        have hM1 : #M₁ = #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) := rfl
        have hM2 : #M₂ = #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) := rfl
        have := hlt x hxA y hyA; rw [card_product] at hs; omega
      rcases hne with ⟨⟨b, c⟩, hp⟩; rcases mem_sdiff.mp hp with ⟨hpBC, hpNot⟩
      rcases mem_product.mp hpBC with ⟨hbB, hcC⟩
      have hmem_ind : ∀ z ∈ A, ({z, b, c} : Finset V) ∈ H.edges →
          ({b, c, z} : Finset V) ∈ (H.induce (insert v S)).edges := fun z hzA hzH ↦ by
        refine mem_induce_edges_iff.mpr ⟨?_, fun w hw ↦ mem_insert_of_mem ?_⟩
        · convert hzH using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
        · simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl; exacts [hBS hbB, hCS hcC, hAS hzA]
      have hxbc := hmem_ind x hxA (by
        by_contra hm; exact hpNot (mem_union_left _ (mem_filter.mpr ⟨hpBC, hm⟩)))
      have hybc := hmem_ind y hyA (by
        by_contra hm; exact hpNot (mem_union_right _ (mem_filter.mpr ⟨hpBC, hm⟩)))
      have hbc : b ≠ c := fun h ↦ Finset.disjoint_left.mp dBC hbB (by subst h; exact hcC)
      have hbx : b ≠ x := fun h ↦ Finset.disjoint_left.mp dAB hxA (by subst h; exact hbB)
      have hcx : c ≠ x := fun h ↦ Finset.disjoint_left.mp dAC hxA (by subst h; exact hcC)
      have hby : b ≠ y := fun h ↦ Finset.disjoint_left.mp dAB hyA (by subst h; exact hbB)
      have hcy : c ≠ y := fun h ↦ Finset.disjoint_left.mp dAC hyA (by subst h; exact hcC)
      have tX := third_part_of_cross hbc hbx hcx (hQcr _ hxbc)
      have tY := third_part_of_cross hbc hby hcy (hQcr _ hybc)
      exact ⟨⟨fun hx1 ↦ tY.2.2.2.1 (tX.1 hx1).1 (tX.1 hx1).2,
              fun hy1 ↦ tX.2.2.2.1 (tY.1 hy1).1 (tY.1 hy1).2⟩,
             ⟨fun hx2 ↦ tY.2.2.2.2.1 (tX.2.1 hx2).1 (tX.2.1 hx2).2,
              fun hy2 ↦ tX.2.2.2.2.1 (tY.2.1 hy2).1 (tY.2.1 hy2).2⟩,
             ⟨fun hx3 ↦ tY.2.2.2.2.2 (tX.2.2.1 hx3).1 (tX.2.2.1 hx3).2,
              fun hy3 ↦ tX.2.2.2.2.2 (tY.2.2.1 hy3).1 (tY.2.2.1 hy3).2⟩⟩
  have h1S : U₁' ⊆ S := hS ▸ subset_union_left.trans subset_union_left
  have h2S : U₂' ⊆ S := hS ▸ subset_union_right.trans subset_union_left
  have h3S : U₃' ⊆ S := hS ▸ subset_union_right
  obtain ⟨⟨u₁, hu₁⟩, hm1⟩ := hpart_miss (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨-, hm2⟩ := hpart_miss (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  obtain ⟨-, hm3⟩ := hpart_miss (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  have hs1 := hsameQ d12 d13 d23 h1S h2S h3S hm1
  have hs2 := hsameQ d12.symm d23 d13 h2S h1S h3S hm2
  have hs3 := hsameQ d13.symm d23.symm d12 h3S h1S h2S hm3
  let M₀ := (U₂' ×ˢ U₃').filter fun p ↦ ({u₁, p.1, p.2} : Finset V) ∉ H.edges
  have hne0 : ((U₂' ×ˢ U₃') \ M₀).Nonempty := by
    rw [← card_pos]; have hs := card_sdiff_add_card_inter (U₂' ×ˢ U₃') M₀
    have hi := card_le_card (inter_subset_right (s₁ := U₂' ×ˢ U₃') (s₂ := M₀))
    have hM0 : #M₀ = #((U₂' ×ˢ U₃').filter fun p ↦ ({u₁, p.1, p.2} : Finset V) ∉ H.edges) := rfl
    have := hm1 u₁ hu₁ u₁ hu₁; rw [card_product] at hs; omega
  rcases hne0 with ⟨⟨u₂, u₃⟩, hp0⟩; rcases mem_sdiff.mp hp0 with ⟨hp23, hpNot0⟩
  rcases mem_product.mp hp23 with ⟨hu₂, hu₃⟩
  have he_base : ({u₁, u₂, u₃} : Finset V) ∈ (H.induce (insert v S)).edges := by
    refine mem_induce_edges_iff.mpr ⟨by by_contra hm; exact hpNot0 (mem_filter.mpr ⟨hp23, hm⟩),
      fun w hw ↦ mem_insert_of_mem ?_⟩
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl; exacts [h1S hu₁, h2S hu₂, h3S hu₃]
  have hle1 : ∀ {A : Finset V},
      (∀ x ∈ A, ∀ y ∈ A, (x ∈ Q₁ ↔ y ∈ Q₁) ∧ (x ∈ Q₂ ↔ y ∈ Q₂) ∧ (x ∈ Q₃ ↔ y ∈ Q₃)) →
      ∀ e ∈ (H.induce (insert v S)).edges, #(e ∩ A) ≤ 1 := fun {A} hs e he ↦ by
    by_contra hgt; obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < #(e ∩ A))
    rcases mem_inter.mp hx with ⟨hxe, hxA⟩; rcases mem_inter.mp hy with ⟨hye, hyA⟩
    have hEq := hs x hxA y hyA
    have hx_in : x ∈ Q₁ ∨ x ∈ Q₂ ∨ x ∈ Q₃ := by
      simpa [mem_union, or_assoc] using (huQ.symm ▸ (mem_induce_edges_iff.mp he).2 hxe :
        x ∈ Q₁ ∪ Q₂ ∪ Q₃)
    have hsame : (x ∈ Q₁ ∧ y ∈ Q₁) ∨ (x ∈ Q₂ ∧ y ∈ Q₂) ∨ (x ∈ Q₃ ∧ y ∈ Q₃) := by
      rcases hx_in with h1 | h2 | h3
      exacts [Or.inl ⟨h1, hEq.1.mp h1⟩, Or.inr (Or.inl ⟨h2, hEq.2.1.mp h2⟩),
        Or.inr (Or.inr ⟨h3, hEq.2.2.mp h3⟩)]
    exact mem_same_part_not_cross hxy hxe hye hsame (hQcr e he)
  have h1_le := hle1 hs1; have h2_le := hle1 hs2; have h3_le := hle1 hs3
  have step : ∀ {Q A B C : Finset V},
      (∀ e ∈ (H.induce (insert v S)).edges, #(e ∩ Q) = 1) → v ∈ Q →
      Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = S → A ⊆ Q →
      (∀ e ∈ (H.induce (insert v S)).edges, #(e ∩ B) ≤ 1 ∧ #(e ∩ C) ≤ 1) →
      ∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ A) = 0 ∧ #(e ∩ B) = 1 ∧ #(e ∩ C) = 1 :=
    fun {Q A B C} hQ1 hvQ dAB dAC dBC huABC hAQ hBC1 e he hve ↦ by
      rcases mem_induce_edges_iff.mp he with ⟨heH, heSub⟩
      have hv_not : v ∉ A ∧ v ∉ B ∧ v ∉ C := by
        have h : v ∉ A ∪ B ∪ C := huABC.symm ▸ hvS
        simp only [mem_union, not_or] at h; exact ⟨h.1.1, h.1.2, h.2⟩
      have hA0 : #(e ∩ A) = 0 := by
        by_contra hpos; obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
        rcases mem_inter.mp hx with ⟨hxe, hxA⟩
        have hxv : x ≠ v := fun h ↦ hv_not.1 (by subst h; exact hxA)
        have h2le := card_le_card (show ({x, v} : Finset V) ⊆ e ∩ Q from fun w hw ↦ by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          exacts [mem_inter.mpr ⟨hxe, hAQ hxA⟩, mem_inter.mpr ⟨hve, hvQ⟩])
        have := hQ1 e he; rw [card_pair hxv] at h2le; omega
      have hsum := card_inter_add_eq_two_of_erase_subset dAB dAC dBC hv_not.1 hv_not.2.1
        hv_not.2.2 hve (H.edge_card e heH) (huABC ▸ fun w hw ↦
          (mem_insert.mp (heSub (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1)
      have := hBC1 e he; omega
  have hu213 : U₂' ∪ U₁' ∪ U₃' = S := by ext z; rw [← hS]; simp only [mem_union]; tauto
  have hu312 : U₃' ∪ U₁' ∪ U₂' = S := by ext z; rw [← hS]; simp only [mem_union]; tauto
  have havoid_of_Q : ∀ {Q : Finset V},
      (∀ e ∈ (H.induce (insert v S)).edges, #(e ∩ Q) = 1) → v ∈ Q →
      #(({u₁, u₂, u₃} : Finset V) ∩ Q) = 1 →
      (∀ x ∈ U₁', u₁ ∈ Q → x ∈ Q) → (∀ x ∈ U₂', u₂ ∈ Q → x ∈ Q) → (∀ x ∈ U₃', u₃ ∈ Q → x ∈ Q) →
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₁') = 0 ∧ #(e ∩ U₂') = 1 ∧ #(e ∩ U₃') = 1) ∨
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₂') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₃') = 1) ∨
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₃') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₂') = 1) :=
    fun hQ1 hvQ hcQ hu1Q hu2Q hu3Q ↦ by
      obtain ⟨w, hw⟩ := card_eq_one.mp hcQ
      have hw_mem := mem_inter.mp (hw.symm ▸ mem_singleton_self w)
      simp only [mem_insert, mem_singleton] at hw_mem
      rcases hw_mem.1 with rfl | rfl | rfl
      · exact Or.inl (step hQ1 hvQ d12 d13 d23 hS (fun x hx ↦ hu1Q x hx hw_mem.2)
          fun e he ↦ ⟨h2_le e he, h3_le e he⟩)
      · exact Or.inr (Or.inl (step hQ1 hvQ d12.symm d23 d13 hu213 (fun x hx ↦ hu2Q x hx hw_mem.2)
          fun e he ↦ ⟨h1_le e he, h3_le e he⟩))
      · exact Or.inr (Or.inr (step hQ1 hvQ d13.symm d23.symm d12 hu312
          (fun x hx ↦ hu3Q x hx hw_mem.2) fun e he ↦ ⟨h1_le e he, h2_le e he⟩))
  rcases isCrossTriple_iff.mp (hQcr _ he_base) with ⟨c1, c2, c3⟩
  have hv_in : v ∈ Q₁ ∨ v ∈ Q₂ ∨ v ∈ Q₃ := by
    simpa [mem_union, or_assoc] using (huQ.symm ▸ mem_insert_self v S : v ∈ Q₁ ∪ Q₂ ∪ Q₃)
  rcases hv_in with hv1 | hv2 | hv3
  · exact havoid_of_Q (fun e he ↦ (isCrossTriple_iff.mp (hQcr e he)).1) hv1 c1
      (fun x hx ↦ (hs1 u₁ hu₁ x hx).1.mp) (fun x hx ↦ (hs2 u₂ hu₂ x hx).1.mp)
      (fun x hx ↦ (hs3 u₃ hu₃ x hx).1.mp)
  · exact havoid_of_Q (fun e he ↦ (isCrossTriple_iff.mp (hQcr e he)).2.1) hv2 c2
      (fun x hx ↦ (hs1 u₁ hu₁ x hx).2.1.mp) (fun x hx ↦ (hs2 u₂ hu₂ x hx).2.1.mp)
      (fun x hx ↦ (hs3 u₃ hu₃ x hx).2.1.mp)
  · exact havoid_of_Q (fun e he ↦ (isCrossTriple_iff.mp (hQcr e he)).2.2) hv3 c3
      (fun x hx ↦ (hs1 u₁ hu₁ x hx).2.2.mp) (fun x hx ↦ (hs2 u₂ hu₂ x hx).2.2.mp)
      (fun x hx ↦ (hs3 u₃ hu₃ x hx).2.2.mp)

private lemma subHypergraph_induce_erase_isTripartite3 {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {S U₁' U₂' U₃' : Finset V} {v : V} (hvS : v ∉ S)
    (d12' : Disjoint U₁' U₂') (d13' : Disjoint U₁' U₃') (d23' : Disjoint U₂' U₃')
    (huS : U₁' ∪ U₂' ∪ U₃' = S)
    (hS_cross : ∀ e ∈ (H.induce S).edges, IsCrossTriple U₁' U₂' U₃' e) :
    ((subHypergraph H (insert v S)).induce
      (univ.erase ⟨v, mem_insert_self v S⟩)).IsTripartite3 := by
  let T := insert v S
  let P₁ : Finset ↥T := univ.filter fun w ↦ w.1 ∈ U₁'
  let P₂ : Finset ↥T := univ.filter fun w ↦ w.1 ∈ U₂'
  let P₃ : Finset ↥T := insert ⟨v, mem_insert_self v S⟩ (univ.filter fun w ↦ w.1 ∈ U₃')
  have hv_notU : v ∉ U₁' ∧ v ∉ U₂' ∧ v ∉ U₃' := by
    have h : v ∉ U₁' ∪ U₂' ∪ U₃' := huS.symm ▸ hvS
    simp only [mem_union, not_or] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have hPpart : IsTripartition P₁ P₂ P₃ := isTripartition_iff.mpr
    ⟨Finset.disjoint_left.mpr fun w h1 h2 ↦
      Finset.disjoint_left.mp d12' (mem_filter.mp h1).2 (mem_filter.mp h2).2,
     Finset.disjoint_left.mpr fun w h1 h3 ↦ by
      rcases mem_insert.mp h3 with rfl | h3'
      exacts [hv_notU.1 (mem_filter.mp h1).2,
        Finset.disjoint_left.mp d13' (mem_filter.mp h1).2 (mem_filter.mp h3').2],
     Finset.disjoint_left.mpr fun w h2 h3 ↦ by
      rcases mem_insert.mp h3 with rfl | h3'
      exacts [hv_notU.2.1 (mem_filter.mp h2).2,
        Finset.disjoint_left.mp d23' (mem_filter.mp h2).2 (mem_filter.mp h3').2],
     by ext w; simp only [P₁, P₂, P₃, mem_union, mem_insert, mem_filter, mem_univ, true_and,
          iff_true]
        rcases mem_insert.mp w.2 with hwv | hwS
        · exact Or.inr (Or.inl (Subtype.ext hwv : w = ⟨v, mem_insert_self v S⟩))
        · have hwU := huS ▸ hwS; simp only [mem_union] at hwU; tauto⟩
  refine isTripartite3_iff.mpr ⟨P₁, P₂, P₃, hPpart, fun e' he' ↦ ?_⟩
  rcases mem_induce_edges_iff.mp he' with ⟨he'_sub, he'_er⟩
  have hv_not_e' : (⟨v, mem_insert_self v S⟩ : ↥T) ∉ e' :=
    fun h ↦ (mem_erase.mp (he'_er h)).1 rfl
  let e : Finset V := e'.map (Function.Embedding.subtype _)
  have he_in_S : e ∈ (H.induce S).edges :=
    mem_induce_edges_iff.mpr ⟨(mem_filter.mp he'_sub).2, fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨w, hwe', rfl⟩
      exact (mem_insert.mp w.2).resolve_left fun hwv ↦
        hv_not_e' ((Subtype.ext hwv : w = ⟨v, mem_insert_self v S⟩) ▸ hwe')⟩
  have hinter : ∀ U : Finset V, #(e' ∩ univ.filter fun w : ↥T ↦ w.1 ∈ U) = #(e ∩ U) :=
    fun U ↦ card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ mem_inter.mpr ⟨Finset.mem_map.mpr ⟨w, (mem_inter.mp hw).1, rfl⟩,
        (mem_filter.mp (mem_inter.mp hw).2).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ by
        rcases Finset.mem_map.mp (mem_inter.mp hx).1 with ⟨w, hwe', rfl⟩
        exact ⟨w, mem_inter.mpr ⟨hwe', mem_filter.mpr ⟨mem_univ w, (mem_inter.mp hx).2⟩⟩, rfl⟩)
  have hP3_eq : e' ∩ P₃ = e' ∩ univ.filter fun w : ↥T ↦ w.1 ∈ U₃' := by
    ext w; simp only [P₃, mem_inter, mem_insert]
    exact ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2.resolve_left fun h ↦ hv_not_e' (h ▸ hw1)⟩,
      fun ⟨hw1, hw2⟩ ↦ ⟨hw1, Or.inr hw2⟩⟩
  rw [isCrossTriple_iff, hP3_eq, hinter U₁', hinter U₂', hinter U₃']
  exact isCrossTriple_iff.mp (hS_cross e he_in_S)

private lemma isTripartite3_of_clean_core_and_Z {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hfree : ¬ generalizedTriangle.Embeds H)
    (hn_real : (1000000 : ℝ) ≤ (Fintype.card V : ℝ))
    {Z S U₁' U₂' U₃' : Finset V}
    (hSZ_disj : Disjoint S Z) (hSZ_union : S ∪ Z = univ)
    (d12' : Disjoint U₁' U₂') (d13' : Disjoint U₁' U₃') (d23' : Disjoint U₂' U₃')
    (huS : U₁' ∪ U₂' ∪ U₃' = S)
    (h1_lo : (9 / 30 : ℝ) * (Fintype.card V : ℝ) ≤ (#U₁' : ℝ))
    (h1_hi : (#U₁' : ℝ) ≤ (11 / 30 : ℝ) * (Fintype.card V : ℝ))
    (h2_lo : (9 / 30 : ℝ) * (Fintype.card V : ℝ) ≤ (#U₂' : ℝ))
    (h2_hi : (#U₂' : ℝ) ≤ (11 / 30 : ℝ) * (Fintype.card V : ℝ))
    (h3_lo : (9 / 30 : ℝ) * (Fintype.card V : ℝ) ≤ (#U₃' : ℝ))
    (h3_hi : (#U₃' : ℝ) ≤ (11 / 30 : ℝ) * (Fintype.card V : ℝ))
    (hm1 : ∀ u ∈ U₁', (#((U₂' ×ˢ U₃').filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
      (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2)
    (hm2 : ∀ u ∈ U₂', (#((U₁' ×ˢ U₃').filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
      (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2)
    (hm3 : ∀ u ∈ U₃', (#((U₁' ×ˢ U₂').filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
      (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2)
    (hB23 : (#U₂' : ℝ) * (#U₃' : ℝ) - ((1 / 9 - 3 / 1000000 : ℝ) * (Fintype.card V : ℝ) ^ 2) ≤
      (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2)
    (hB13 : (#U₁' : ℝ) * (#U₃' : ℝ) - ((1 / 9 - 3 / 1000000 : ℝ) * (Fintype.card V : ℝ) ^ 2) ≤
      (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2)
    (hB12 : (#U₁' : ℝ) * (#U₂' : ℝ) - ((1 / 9 - 3 / 1000000 : ℝ) * (Fintype.card V : ℝ) ^ 2) ≤
      (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2)
    (hdeg_Z : ∀ v ∈ Z,
      (1 / 9 - 3 / 1000000 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        ((H.induce (insert v S)).degree v : ℝ))
    (hZ_choice : ∀ v ∈ Z,
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₁') = 0 ∧ #(e ∩ U₂') = 1 ∧ #(e ∩ U₃') = 1) ∨
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₂') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₃') = 1) ∨
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₃') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₂') = 1)) :
    H.IsTripartite3 := by
  classical
  set n : ℕ := Fintype.card V
  have hn_ge_base : (349999 : ℝ) ≤ (n : ℝ) := by linarith
  have h1S : U₁' ⊆ S := huS ▸ subset_union_left.trans subset_union_left
  have h2S : U₂' ⊆ S := huS ▸ subset_union_right.trans subset_union_left
  have h3S : U₃' ⊆ S := huS ▸ subset_union_right
  let Z₁ := Z.filter fun v ↦ ∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
    #(e ∩ U₁') = 0 ∧ #(e ∩ U₂') = 1 ∧ #(e ∩ U₃') = 1
  let Z₂ := (Z \ Z₁).filter fun v ↦ ∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
    #(e ∩ U₂') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₃') = 1
  let Z₃ := (Z \ Z₁) \ Z₂
  have hZ₃_prop : ∀ v ∈ Z₃, ∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
      #(e ∩ U₃') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₂') = 1 := fun v hv ↦ by
    rcases mem_sdiff.mp hv with ⟨hv1, hv2⟩; rcases mem_sdiff.mp hv1 with ⟨hvZ, hn1⟩
    rcases hZ_choice v hvZ with c1 | c2 | c3
    exacts [absurd (mem_filter.mpr ⟨hvZ, c1⟩) hn1, absurd (mem_filter.mpr ⟨hv1, c2⟩) hv2, c3]
  let W₁ := U₁' ∪ Z₁; let W₂ := U₂' ∪ Z₂; let W₃ := U₃' ∪ Z₃
  have dZ12 : Disjoint Z₁ Z₂ := Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
  have dZ13 : Disjoint Z₁ Z₃ :=
    Disjoint.mono_right (sdiff_subset.trans Subset.rfl) disjoint_sdiff_self_right
  have hZ1_sub : Z₁ ⊆ Z := filter_subset _ _
  have hZ2_sub : Z₂ ⊆ Z := (filter_subset _ _).trans sdiff_subset
  have hZ3_sub : Z₃ ⊆ Z := sdiff_subset.trans sdiff_subset
  have dW12 : Disjoint W₁ W₂ := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨d12', Disjoint.mono h1S hZ2_sub hSZ_disj⟩,
     disjoint_union_right.mpr ⟨Disjoint.mono hZ1_sub h2S hSZ_disj.symm, dZ12⟩⟩
  have dW13 : Disjoint W₁ W₃ := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨d13', Disjoint.mono h1S hZ3_sub hSZ_disj⟩,
     disjoint_union_right.mpr ⟨Disjoint.mono hZ1_sub h3S hSZ_disj.symm, dZ13⟩⟩
  have dW23 : Disjoint W₂ W₃ := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨d23', Disjoint.mono h2S hZ3_sub hSZ_disj⟩,
     disjoint_union_right.mpr ⟨Disjoint.mono hZ2_sub h3S hSZ_disj.symm, disjoint_sdiff_self_right⟩⟩
  have hWpart : IsTripartition W₁ W₂ W₃ := by
    refine isTripartition_iff.mpr ⟨dW12, dW13, dW23, ?_⟩
    ext x; simp only [W₁, W₂, W₃, mem_union, mem_univ, iff_true]
    have hxSZ : x ∈ S ∪ Z := hSZ_union.symm ▸ mem_univ x
    rcases mem_union.mp hxSZ with hxS | hxZ
    · have hxU : x ∈ U₁' ∪ U₂' ∪ U₃' := huS.symm ▸ hxS
      simp only [mem_union] at hxU; tauto
    · by_cases hx1 : x ∈ Z₁; · left; left; right; exact hx1
      by_cases hx2 : x ∈ Z₂; · left; right; right; exact hx2
      right; right; exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxZ, hx1⟩, hx2⟩
  have hmiss_W : ∀ {U' Z' B C : Finset V}, Disjoint B C → B ⊆ S → C ⊆ S → Z' ⊆ Z →
      (#B : ℝ) * (#C : ℝ) - ((1 / 9 - 3 / 1000000 : ℝ) * (n : ℝ) ^ 2) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2 →
      (∀ u ∈ U', (#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2) →
      (∀ v ∈ Z', ∀ e ∈ (H.induce (insert v S)).edges, v ∈ e → #(e ∩ B) = 1 ∧ #(e ∩ C) = 1) →
      ∀ x ∈ U' ∪ Z', (#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2 :=
    fun {U' Z' B C} dBC hBS hCS hZ' hBprod hmU hcZ x hx ↦ by
      rcases mem_union.mp hx with hxU | hxZ'
      · exact hmU x hxU
      · have hxZ := hZ' hxZ'
        have hxS : x ∉ S := Finset.disjoint_right.mp hSZ_disj hxZ
        have h1 := card_miss_pairs_le_of_cross_induce hxS dBC hBS hCS (hcZ x hxZ')
        have h1r : ((#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
            (H.induce (insert x S)).degree x : ℕ) : ℝ) ≤ ((#B * #C : ℕ) : ℝ) := Nat.cast_le.mpr h1
        push_cast at h1r
        have h2 := hdeg_Z x hxZ
        linarith only [h1r, h2, hBprod]
  have hmW1 := hmiss_W d23' h2S h3S hZ1_sub hB23 hm1
    fun v hv e he hve ↦ ⟨((mem_filter.mp hv).2 e he hve).2.1, ((mem_filter.mp hv).2 e he hve).2.2⟩
  have hmW2 := hmiss_W d13' h1S h3S hZ2_sub hB13 hm2
    fun v hv e he hve ↦ ⟨((mem_filter.mp hv).2 e he hve).2.1, ((mem_filter.mp hv).2 e he hve).2.2⟩
  have hmW3 := hmiss_W d12' h1S h2S hZ3_sub hB12 hm3
    fun v hv e he hve ↦ ⟨(hZ₃_prop v hv e he hve).2.1, (hZ₃_prop v hv e he hve).2.2⟩
  refine isTripartite3_iff.mpr ⟨W₁, W₂, W₃, hWpart, fun e he ↦ ?_⟩
  have c1 := card_inter_le_one_of_miss_le hfree hn_ge_base he
    (Disjoint.mono_right subset_union_left dW12) (Disjoint.mono_right subset_union_left dW13) d23'
    h2_lo h3_lo h2_hi h3_hi hmW1
  have c2 := card_inter_le_one_of_miss_le hfree hn_ge_base he
    (Disjoint.mono_right subset_union_left dW12.symm) (Disjoint.mono_right subset_union_left dW23)
    d13' h1_lo h3_lo h1_hi h3_hi hmW2
  have c3 := card_inter_le_one_of_miss_le hfree hn_ge_base he
    (Disjoint.mono_right subset_union_left dW13.symm)
    (Disjoint.mono_right subset_union_left dW23.symm) d12' h1_lo h2_lo h1_hi h2_hi hmW3
  have hd1 : Disjoint (e ∩ W₁) (e ∩ W₂) := Disjoint.mono inter_subset_right inter_subset_right dW12
  have hd2 : Disjoint (e ∩ W₁ ∪ e ∩ W₂) (e ∩ W₃) := disjoint_union_left.mpr
    ⟨Disjoint.mono inter_subset_right inter_subset_right dW13,
     Disjoint.mono inter_subset_right inter_subset_right dW23⟩
  have heq : (e ∩ W₁) ∪ (e ∩ W₂) ∪ (e ∩ W₃) = e := by
    ext w; simp only [mem_union, mem_inter]
    exact ⟨by tauto, fun hwe ↦ by
      have hw : w ∈ W₁ ∪ W₂ ∪ W₃ := (isTripartition_iff.mp hWpart).2.2.2.symm ▸ mem_univ w
      simp only [mem_union] at hw; tauto⟩
  have hsum : #(e ∩ W₁) + #(e ∩ W₂) + #(e ∩ W₃) = 3 := by
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, heq, H.edge_card e he]
  rw [isCrossTriple_iff]; omega

universe u in
/-- **Minimum-degree stability for `F_5`**: there exist `N₀ : ℕ` and `ζ > 0` such that every
`F_5`-free 3-uniform hypergraph `H` on `|V| ≥ N₀` vertices with
`δ(H) ≥ (2 / 9 - ζ) * C(|V| - 1, 2)` is tripartite (`H.IsTripartite3`). -/
theorem isTripartite3_of_not_embeds_generalizedTriangle_minDegree_ge :
    ∃ N₀ : ℕ, ∃ ζ > 0, ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V],
      N₀ ≤ Fintype.card V →
      ∀ H : UniformHypergraph 3 V,
        ¬ generalizedTriangle.Embeds H →
        (2 / 9 - ζ) * (((Fintype.card V - 1).choose 2 : ℕ) : ℝ) ≤ (H.minDegree : ℝ) →
        H.IsTripartite3 := by
  obtain ⟨δ₁, hδ₁, N₁, hstab⟩ :=
    exists_tripartition_symmDiff_and_balance_of_not_embeds_generalizedTriangle.{u}
      ((1 / 10000000 : ℝ) ^ 2) (by norm_num)
  let ζ : ℝ := min (δ₁ / 2) (1 / 1000000)
  have hζ_pos : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ_le_δ : ζ ≤ δ₁ / 2 := min_le_left _ _
  have hζ_le_num : ζ ≤ 1 / 1000000 := min_le_right _ _
  refine ⟨max N₁ 1000000, ζ, hζ_pos, fun {V} _ _ _ hN H hfree hdeg ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans hN
  have hn_ge : 1000000 ≤ n := (le_max_right _ _).trans hN
  have hn_real : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_real]
  have hcard_ge : (2 / 9 - δ₁) * (n.choose 3 : ℝ) ≤ (#H.edges : ℝ) := by
    have hhand : (n : ℝ) * (H.minDegree : ℝ) ≤ 3 * (#H.edges : ℝ) := by
      exact_mod_cast H.card_mul_minDegree_le
    have h1 := (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg n)).trans hhand
    have hch : (n : ℝ) * (((n - 1).choose 2 : ℕ) : ℝ) = 3 * (n.choose 3 : ℝ) := by
      rw [cast_choose_two_exact (n - 1), cast_choose_three_exact n,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have h1' : (2 / 9 - ζ) * (3 * (n.choose 3 : ℝ)) ≤ 3 * (#H.edges : ℝ) := by
      calc (2 / 9 - ζ) * (3 * (n.choose 3 : ℝ))
          = (n : ℝ) * ((2 / 9 - ζ) * (((n - 1).choose 2 : ℕ) : ℝ)) := by rw [← hch]; ring
        _ ≤ 3 * (#H.edges : ℝ) := h1
    have h2 : (2 / 9 - δ₁) * (n.choose 3 : ℝ) ≤ (2 / 9 - ζ) * (n.choose 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ₁, hζ_le_δ]) (Nat.cast_nonneg _)
    linarith only [h1', h2]
  obtain ⟨U₁, U₂, U₃, hpart, hsd, hbal1, hbal2, hbal3⟩ := hstab hN₁ H hfree hcard_ge
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
  let missE : Finset (Finset V) :=
    ((univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)) \ H.edges
  have hmissE_le : (#missE : ℝ) ≤ (1 / 10000000 : ℝ) ^ 2 * (n : ℝ) ^ 3 :=
    (Nat.cast_le.mpr (card_le_card fun _ he ↦
      mem_symmDiff.mpr (Or.inr (mem_sdiff.mp he)))).trans hsd
  let Z : Finset V :=
    univ.filter fun v ↦ (1 / 10000000 : ℝ) * (n : ℝ) ^ 2 < (#(missE.filter (v ∈ ·)) : ℝ)
  have hZ_le : (#Z : ℝ) ≤ (3 / 10000000 : ℝ) * (n : ℝ) := by
    have hsum_Z : (#Z : ℝ) * ((1 / 10000000 : ℝ) * (n : ℝ) ^ 2) ≤
        ∑ v ∈ Z, (#(missE.filter (v ∈ ·)) : ℝ) := by
      calc (#Z : ℝ) * ((1 / 10000000 : ℝ) * (n : ℝ) ^ 2)
          = ∑ _v ∈ Z, (1 / 10000000 : ℝ) * (n : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Z, (#(missE.filter (v ∈ ·)) : ℝ) := sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2.le
    have hsub_sum : ∑ v ∈ Z, #(missE.filter (v ∈ ·)) ≤ 3 * #missE :=
      (sum_le_sum_of_subset (subset_univ Z)).trans_eq (sum_filter_mem_eq_three_mul fun _ he ↦
        (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp he).1).1).2)
    have hr : (∑ v ∈ Z, (#(missE.filter (v ∈ ·)) : ℝ)) ≤ 3 * (#missE : ℝ) := by
      exact_mod_cast hsub_sum
    have hZ1 : (#Z : ℝ) * ((1 / 10000000 : ℝ) * (n : ℝ) ^ 2) ≤
        3 * ((1 / 10000000 : ℝ) ^ 2 * (n : ℝ) ^ 3) := by linarith only [hsum_Z, hr, hmissE_le]
    nlinarith only [hZ1, sq_pos_of_pos hn_pos]
  let S : Finset V := univ \ Z
  have hSZ_comp : univ \ S = Z := by ext x; simp [S]
  have hS_ge : (1 - 3 / 10000000 : ℝ) * (n : ℝ) ≤ (#S : ℝ) := by
    have h1 : #S + #Z = n := by
      have := card_sdiff_add_card_inter univ Z
      rw [inter_eq_right.mpr (subset_univ Z), card_univ] at this; exact this
    have h1r : (#S : ℝ) + (#Z : ℝ) = (n : ℝ) := by exact_mod_cast h1
    linarith only [h1r, hZ_le]
  let U₁' := U₁ ∩ S; let U₂' := U₂ ∩ S; let U₃' := U₃ ∩ S
  have d12' : Disjoint U₁' U₂' := Disjoint.mono inter_subset_left inter_subset_left h12
  have d13' : Disjoint U₁' U₃' := Disjoint.mono inter_subset_left inter_subset_left h13
  have d23' : Disjoint U₂' U₃' := Disjoint.mono inter_subset_left inter_subset_left h23
  have huS : U₁' ∪ U₂' ∪ U₃' = S := by
    ext x; simp only [U₁', U₂', U₃', mem_union, mem_inter]
    have hx : x ∈ U₁ ∪ U₂ ∪ U₃ := hunion.symm ▸ mem_univ x; simp only [mem_union] at hx; tauto
  have hpart_bounds : ∀ {U : Finset V},
      |(#U : ℝ) - (n : ℝ) / 3| ≤ (1 / 10000000 : ℝ) ^ 2 * (n : ℝ) →
      (1 / 3 - 4 / 10000000 : ℝ) * (n : ℝ) ≤ (#(U ∩ S) : ℝ) ∧
        (#(U ∩ S) : ℝ) ≤ (1 / 3 + 1 / 10000000 : ℝ) * (n : ℝ) :=
    fun {U} hbal ↦ by
      rw [abs_le] at hbal
      have h1 : #(U \ S) ≤ #Z := card_le_card fun x hx ↦ by
        rcases mem_sdiff.mp hx with ⟨_, hxS⟩; simpa [S] using hxS
      have h2 := card_sdiff_add_card_inter U S
      have h3 : (#U : ℝ) ≤ (#(U ∩ S) : ℝ) + (#Z : ℝ) := by
        exact_mod_cast (by omega : #U ≤ #(U ∩ S) + #Z)
      have h4 : (#(U ∩ S) : ℝ) ≤ (#U : ℝ) := Nat.cast_le.mpr (card_le_card inter_subset_left)
      exact ⟨by linarith only [hbal.1, h3, hZ_le, hn_real],
        by linarith only [hbal.2, h4, hn_real]⟩
  obtain ⟨hU1'_lo, hU1'_hi⟩ := hpart_bounds hbal1
  obtain ⟨hU2'_lo, hU2'_hi⟩ := hpart_bounds hbal2
  obtain ⟨hU3'_lo, hU3'_hi⟩ := hpart_bounds hbal3
  have hmiss_S : ∀ {A B C : Finset V}, Disjoint A B → Disjoint A C → Disjoint B C →
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, IsCrossTriple U₁ U₂ U₃ {a, b, c}) → A ⊆ S →
      ∀ u ∈ A, (#((B ×ˢ C).filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 10000000 : ℝ) * (n : ℝ) ^ 2 := fun {A B C} dAB dAC dBC hcr huAS u huA ↦ by
    have huZ : u ∉ Z := (mem_sdiff.mp (huAS huA)).2
    have hle_u : (#(missE.filter (u ∈ ·)) : ℝ) ≤ (1 / 10000000 : ℝ) * (n : ℝ) ^ 2 := by
      by_contra hgt; exact huZ (mem_filter.mpr ⟨mem_univ u, not_le.mp hgt⟩)
    refine (Nat.cast_le.mpr ?_).trans hle_u
    refine card_le_card_of_injOn (fun p ↦ ({u, p.1, p.2} : Finset V)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    · rcases mem_filter.mp (mem_coe.mp hp) with ⟨hpBC, hpNot⟩
      rcases mem_product.mp hpBC with ⟨hbB, hcC⟩
      have hub : u ≠ p.1 := fun h ↦ Finset.disjoint_left.mp dAB huA (h ▸ hbB)
      have huc : u ≠ p.2 := fun h ↦ Finset.disjoint_left.mp dAC huA (h ▸ hcC)
      have hbc : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.mp dBC hbB (h ▸ hcC)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hcr u huA p.1 hbB p.2 hcC⟩, hpNot⟩, by simp⟩)
      rw [card_insert_of_notMem (by simp [hub, huc]), card_pair hbc]
    · rcases p₁ with ⟨b₁, c₁⟩; rcases p₂ with ⟨b₂, c₂⟩
      rcases mem_product.mp (mem_filter.mp (mem_coe.mp hp₁)).1 with ⟨hb1, hc1⟩
      rcases mem_product.mp (mem_filter.mp (mem_coe.mp hp₂)).1 with ⟨hb2, hc2⟩
      change ({u, b₁, c₁} : Finset V) = {u, b₂, c₂} at hEq
      have hb_eq : b₁ = b₂ := by
        have hm : b₁ ∈ ({u, b₂, c₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl
        exacts [absurd hb1 (Finset.disjoint_left.mp dAB huA), rfl,
          absurd hc2 (Finset.disjoint_left.mp dBC hb1)]
      have hc_eq : c₁ = c₂ := by
        have hm : c₁ ∈ ({u, b₂, c₂} : Finset V) := hEq ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl
        exacts [absurd hc1 (Finset.disjoint_left.mp dAC huA),
          absurd hb2 (Finset.disjoint_right.mp dBC hc1), rfl]
      exact Prod.ext hb_eq hc_eq
  have hcr123 : ∀ a ∈ U₁', ∀ b ∈ U₂', ∀ c ∈ U₃', IsCrossTriple U₁ U₂ U₃ {a, b, c} :=
    fun a ha b hb c hc ↦ (isCrossTriple_iff_exists_mem hpart).mpr
      ⟨a, (mem_inter.mp ha).1, b, (mem_inter.mp hb).1, c, (mem_inter.mp hc).1, rfl⟩
  have hmiss1' := hmiss_S d12' d13' d23' hcr123 inter_subset_right
  have hmiss2' := hmiss_S d12'.symm d23' d13'
    (fun b hb a ha c hc ↦ by
      have : ({b, a, c} : Finset V) = {a, b, c} := by
        ext w; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact hcr123 a ha b hb c hc) inter_subset_right
  have hmiss3' := hmiss_S d13'.symm d23'.symm d12'
    (fun c hc a ha b hb ↦ by
      have : ({c, a, b} : Finset V) = {a, b, c} := by
        ext w; simp only [mem_insert, mem_singleton]; tauto
      rw [this]; exact hcr123 a ha b hb c hc) inter_subset_right
  have hn_ge_base : (349999 : ℝ) ≤ (n : ℝ) := by linarith only [hn_real]
  have h1_lo : (9 / 30 : ℝ) * (n : ℝ) ≤ (#U₁' : ℝ) := by linarith only [hU1'_lo, hn_real]
  have h1_hi : (#U₁' : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) := by linarith only [hU1'_hi, hn_real]
  have h2_lo : (9 / 30 : ℝ) * (n : ℝ) ≤ (#U₂' : ℝ) := by linarith only [hU2'_lo, hn_real]
  have h2_hi : (#U₂' : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) := by linarith only [hU2'_hi, hn_real]
  have h3_lo : (9 / 30 : ℝ) * (n : ℝ) ≤ (#U₃' : ℝ) := by linarith only [hU3'_lo, hn_real]
  have h3_hi : (#U₃' : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) := by linarith only [hU3'_hi, hn_real]
  have hm1_100 : ∀ u ∈ U₁',
      (#((U₂' ×ˢ U₃').filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2 :=
    fun u hu ↦ (hmiss1' u hu).trans (by nlinarith only [sq_nonneg (n : ℝ)])
  have hm2_100 : ∀ u ∈ U₂',
      (#((U₁' ×ˢ U₃').filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2 :=
    fun u hu ↦ (hmiss2' u hu).trans (by nlinarith only [sq_nonneg (n : ℝ)])
  have hm3_100 : ∀ u ∈ U₃',
      (#((U₁' ×ˢ U₂').filter fun p ↦ ({u, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2 :=
    fun u hu ↦ (hmiss3' u hu).trans (by nlinarith only [sq_nonneg (n : ℝ)])
  have hS_cross : ∀ e ∈ (H.induce S).edges, IsCrossTriple U₁' U₂' U₃' e := fun e he ↦ by
    rcases mem_induce_edges_iff.mp he with ⟨heH, heS⟩
    have c1 := card_inter_le_one_of_miss_le hfree hn_ge_base heH d12' d13' d23'
      h2_lo h3_lo h2_hi h3_hi hm1_100
    have c2 := card_inter_le_one_of_miss_le hfree hn_ge_base heH d12'.symm d23' d13'
      h1_lo h3_lo h1_hi h3_hi hm2_100
    have c3 := card_inter_le_one_of_miss_le hfree hn_ge_base heH d13'.symm d23'.symm d12'
      h1_lo h2_lo h1_hi h2_hi hm3_100
    have hd1 : Disjoint (e ∩ U₁') (e ∩ U₂') :=
      Disjoint.mono inter_subset_right inter_subset_right d12'
    have hd2 : Disjoint (e ∩ U₁' ∪ e ∩ U₂') (e ∩ U₃') := disjoint_union_left.mpr
      ⟨Disjoint.mono inter_subset_right inter_subset_right d13',
       Disjoint.mono inter_subset_right inter_subset_right d23'⟩
    have heq : (e ∩ U₁') ∪ (e ∩ U₂') ∪ (e ∩ U₃') = e := by
      ext w; simp only [mem_union, mem_inter]
      exact ⟨by tauto, fun hwe ↦ by have hw := huS ▸ heS hwe; simp only [mem_union] at hw; tauto⟩
    have hsum : #(e ∩ U₁') + #(e ∩ U₂') + #(e ∩ U₃') = 3 := by
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, heq, H.edge_card e heH]
    rw [isCrossTriple_iff]; omega
  have hmin_real : (1 / 9 - 2 / 1000000 : ℝ) * (n : ℝ) ^ 2 ≤ (H.minDegree : ℝ) := by
    have hch : (((n - 1).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by
      rw [cast_choose_two_exact (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    have h1 : (2 / 9 - 1 / 1000000 : ℝ) * (((n - 1).choose 2 : ℕ) : ℝ) ≤ (H.minDegree : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hζ_le_num]) (Nat.cast_nonneg _)).trans hdeg
    have hprod_n : 1000000 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hn_real hn_pos.le
      linarith only [this, show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]
    have hexp : (2 / 9 - 1 / 1000000 : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) =
        (1 / 9 - 1 / 2000000 : ℝ) * (n : ℝ) ^ 2 - (2 / 9 - 1 / 1000000 : ℝ) * (3 / 2 * (n : ℝ) - 1)
      := by ring
    rw [hch, hexp] at h1; linarith only [h1, hprod_n, hn_real]
  have hdeg_in_T : ∀ v ∈ Z, ∀ u ∈ insert v S,
      (1 / 9 - 3 / 1000000 : ℝ) * (n : ℝ) ^ 2 ≤ ((H.induce (insert v S)).degree u : ℝ) :=
    fun v _ u huT ↦ by
      have h1 := degree_le_degree_induce_add H huT
      have hsdiff_le : #(univ \ insert v S) ≤ #Z :=
        (card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert v S))).trans_eq
          (congrArg card hSZ_comp)
      have hmin_u := H.minDegree_le_degree u
      have hle_nat : H.minDegree ≤ (H.induce (insert v S)).degree u + #Z * n :=
        hmin_u.trans (h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n hsdiff_le) _))
      have hr : (H.minDegree : ℝ) ≤ ((H.induce (insert v S)).degree u : ℝ) + (#Z : ℝ) * (n : ℝ) :=
        by exact_mod_cast hle_nat
      have hZn : (#Z : ℝ) * (n : ℝ) ≤ (3 / 10000000 : ℝ) * (n : ℝ) ^ 2 := by
        nlinarith only [hZ_le, hn_real]
      linarith only [hmin_real, hr, hZn]
  have hprod_bound : ∀ {B C : Finset V},
      (#B : ℝ) ≤ (1 / 3 + 1 / 10000000 : ℝ) * (n : ℝ) →
      (#C : ℝ) ≤ (1 / 3 + 1 / 10000000 : ℝ) * (n : ℝ) →
      (#B : ℝ) * (#C : ℝ) - ((1 / 9 - 3 / 1000000 : ℝ) * (n : ℝ) ^ 2) ≤
        (1 / 100 : ℝ) * (n : ℝ) ^ 2 := fun {B C} hBh hCh ↦ by
    have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ (#C : ℝ) := Nat.cast_nonneg _
    nlinarith only [hBh, hCh, hB0, hC0, sq_nonneg (n : ℝ)]
  have hmiss_pair_lt : ∀ {A B C : Finset V},
      (1 / 3 - 4 / 10000000 : ℝ) * (n : ℝ) ≤ (#A : ℝ) →
      (1 / 3 - 4 / 10000000 : ℝ) * (n : ℝ) ≤ (#B : ℝ) →
      (1 / 3 - 4 / 10000000 : ℝ) * (n : ℝ) ≤ (#C : ℝ) →
      (∀ x ∈ A, (#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) ≤
        (1 / 10000000 : ℝ) * (n : ℝ) ^ 2) →
      A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ A,
        #((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) +
          #((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) < #B * #C :=
    fun {A B C} hAl hBl hCl hmA ↦
      ⟨card_pos.mp (by exact_mod_cast (by linarith only [hAl, hn_real] : (0 : ℝ) < (#A : ℝ))),
       fun x hx y hy ↦ by
        have hmx := hmA x hx; have hmy := hmA y hy
        have hBC_lo : (1 / 10 : ℝ) * (n : ℝ) ^ 2 ≤ (#B : ℝ) * (#C : ℝ) := by
          nlinarith only [hBl, hCl, hn_real]
        exact_mod_cast (by nlinarith only [hmx, hmy, hBC_lo, sq_pos_of_pos hn_pos] :
          (#((B ×ˢ C).filter fun p ↦ ({x, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) +
            (#((B ×ˢ C).filter fun p ↦ ({y, p.1, p.2} : Finset V) ∉ H.edges) : ℝ) <
            (#B : ℝ) * (#C : ℝ))⟩
  have hZ_choice : ∀ v ∈ Z,
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₁') = 0 ∧ #(e ∩ U₂') = 1 ∧ #(e ∩ U₃') = 1) ∨
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₂') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₃') = 1) ∨
      (∀ e ∈ (H.induce (insert v S)).edges, v ∈ e →
        #(e ∩ U₃') = 0 ∧ #(e ∩ U₁') = 1 ∧ #(e ∩ U₂') = 1) :=
    fun v hvZ ↦ by
      have hvS : v ∉ S := fun h ↦ (mem_sdiff.mp h).2 hvZ
      let T := insert v S
      have : Nonempty ↥T := ⟨⟨v, mem_insert_self v S⟩⟩
      have hT_ge : 350000 ≤ Fintype.card ↥T := by
        rw [Fintype.card_coe, card_insert_of_notMem hvS]
        have hSr : (500000 : ℝ) ≤ (#S : ℝ) := by linarith only [hS_ge, hn_real]
        have hSn : 500000 ≤ #S := by exact_mod_cast hSr
        omega
      have hT_deg : (2 / 9 - 1 / 50000 : ℝ) * (((Fintype.card ↥T - 1).choose 2 : ℕ) : ℝ) ≤
          ((subHypergraph H T).minDegree : ℝ) := by
        obtain ⟨w₀, _, hw₀⟩ := mem_image.mp
          (min'_mem (univ.image (subHypergraph H T).degree) (univ_nonempty.image _))
        rw [minDegree_def, ← hw₀, degree_subHypergraph]
        have hw_ge := hdeg_in_T v hvZ w₀.1 w₀.2
        have hT_le : ((Fintype.card ↥T - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
          have : Fintype.card ↥T ≤ n := by
            rw [Fintype.card_coe]; exact (card_le_card (subset_univ T)).trans_eq card_univ
          exact_mod_cast (by omega : Fintype.card ↥T - 1 ≤ n)
        have hT0 : (0 : ℝ) ≤ ((Fintype.card ↥T - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hch_le : (((Fintype.card ↥T - 1).choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          rw [cast_choose_two_exact]; nlinarith only [hT_le, hT0, hn_real]
        nlinarith only [hw_ge, hch_le, sq_nonneg (n : ℝ)]
      have hT_tri := isTripartite3_of_induce_erase_isTripartite3_minDegree_ge_threshold
        hT_ge (subHypergraph H T) (not_embeds_subHypergraph hfree T) hT_deg
        ⟨v, mem_insert_self v S⟩
        (subHypergraph_induce_erase_isTripartite3 hvS d12' d13' d23' huS hS_cross)
      refine cross_avoid_of_subHypergraph_isTripartite3 hvS d12' d13' d23' huS ?_ hT_tri
      rintro A B C (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact hmiss_pair_lt hU1'_lo hU2'_lo hU3'_lo hmiss1'
      · exact hmiss_pair_lt hU2'_lo hU1'_lo hU3'_lo hmiss2'
      · exact hmiss_pair_lt hU3'_lo hU1'_lo hU2'_lo hmiss3'
  exact isTripartite3_of_clean_core_and_Z hfree hn_real disjoint_sdiff_self_left
    (sdiff_union_of_subset (subset_univ Z)) d12' d13' d23' huS h1_lo h1_hi h2_lo h2_hi h3_lo h3_hi
    hm1_100 hm2_100 hm3_100 (hprod_bound hU2'_hi hU3'_hi) (hprod_bound hU1'_hi hU3'_hi)
    (hprod_bound hU1'_hi hU2'_hi) (fun v hvZ ↦ hdeg_in_T v hvZ v (mem_insert_self v S)) hZ_choice

/-! ### 3. Exact Turán Number and Extremal Uniqueness -/

private lemma card_edges_induce_erase_mem {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {T : Finset V} {v : V} :
    #(H.induce (T.erase v)).edges + (H.induce T).degree v = #(H.induce T).edges := by
  have h1 : (H.induce T).edges.filter (· ⊆ T.erase v) = (H.induce (T.erase v)).edges := by
    ext e; simp only [mem_filter, mem_induce_edges_iff]
    exact ⟨fun ⟨⟨he, _⟩, hsub⟩ ↦ ⟨he, hsub⟩,
      fun ⟨he, hsub⟩ ↦ ⟨⟨he, hsub.trans (erase_subset v T)⟩, hsub⟩⟩
  have h2 : (H.induce T).edges.filter (fun e ↦ ¬ e ⊆ T.erase v) = (H.induce T).incEdges v := by
    ext e; simp only [mem_filter, mem_induce_edges_iff, mem_incEdges_iff, subset_erase]
    exact ⟨fun ⟨⟨he, heT⟩, hn⟩ ↦ ⟨⟨he, heT⟩, by by_contra hnv; exact hn ⟨heT, hnv⟩⟩,
      fun ⟨⟨he, heT⟩, hve⟩ ↦ ⟨⟨he, heT⟩, fun ⟨_, hnv⟩ ↦ hnv hve⟩⟩
  rw [← h1, degree_def, ← h2]
  exact card_filter_add_card_filter_not (fun e ↦ e ⊆ T.erase v)

private lemma exists_subset_peeled_degree_ge {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (c : ℝ) (T₀ : Finset V) :
    ∃ T ⊆ T₀, (∀ v ∈ T, c * (((#T - 1).choose 2 : ℕ) : ℝ) ≤ ((H.induce T).degree v : ℝ)) ∧
      (#(H.induce T₀).edges : ℝ) ≤
        (#(H.induce T).edges : ℝ) + ∑ j ∈ Ico #T #T₀, c * ((j.choose 2 : ℕ) : ℝ) := by
  suffices h : ∀ m : ℕ, ∀ T₀ : Finset V, #T₀ = m →
      ∃ T ⊆ T₀, (∀ v ∈ T, c * (((#T - 1).choose 2 : ℕ) : ℝ) ≤ ((H.induce T).degree v : ℝ)) ∧
        (#(H.induce T₀).edges : ℝ) ≤
          (#(H.induce T).edges : ℝ) + ∑ j ∈ Ico #T #T₀, c * ((j.choose 2 : ℕ) : ℝ) from
    h #T₀ T₀ rfl
  intro m; induction m with
  | zero =>
    exact fun T₀ h0 ↦
      ⟨T₀, Subset.rfl, fun v hv ↦ absurd hv (card_eq_zero.mp h0 ▸ notMem_empty v), by simp⟩
  | succ m ih =>
    intro T₀ hm
    by_cases hall : ∀ v ∈ T₀, c * (((#T₀ - 1).choose 2 : ℕ) : ℝ) ≤ ((H.induce T₀).degree v : ℝ)
    · exact ⟨T₀, Subset.rfl, hall, by simp⟩
    · push Not at hall; rcases hall with ⟨v, hvT₀, hvlt⟩
      have hcard_er : #(T₀.erase v) = m := by rw [card_erase_of_mem hvT₀, hm, Nat.add_sub_cancel]
      obtain ⟨T, hTsub, hTdeg, hTsum⟩ := ih (T₀.erase v) hcard_er
      have hsplit : (#(H.induce (T₀.erase v)).edges : ℝ) + ((H.induce T₀).degree v : ℝ) =
          (#(H.induce T₀).edges : ℝ) := by exact_mod_cast card_edges_induce_erase_mem H (v := v)
      have hIco : ∑ j ∈ Ico #T #T₀, c * ((j.choose 2 : ℕ) : ℝ) =
          ∑ j ∈ Ico #T #(T₀.erase v), c * ((j.choose 2 : ℕ) : ℝ) +
            c * (((#T₀ - 1).choose 2 : ℕ) : ℝ) := by
        rw [hm, hcard_er, Nat.add_sub_cancel, Finset.sum_Ico_succ_top
          ((card_le_card hTsub).trans_eq hcard_er)]
      exact ⟨T, hTsub.trans (erase_subset v T₀), hTdeg,
        by linarith only [hTsum, hsplit, hvlt, hIco]⟩

private lemma sum_Ico_choose_two (k n : ℕ) (hkn : k ≤ n) :
    (∑ j ∈ Ico k n, (j.choose 2 : ℝ)) = (n.choose 3 : ℝ) - (k.choose 3 : ℝ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k s), ih (Nat.le_add_right k s)]
    have hch : (((k + s + 1).choose 3 : ℕ) : ℝ) =
        (((k + s).choose 2 + (k + s).choose 3 : ℕ) : ℝ) :=
      congrArg Nat.cast (Nat.choose_succ_succ (k + s) 2)
    push_cast at hch; linarith only [hch]

/-- **Frankl–Füredi / Keevash–Mubayi exact Turán theorem for `F_5`**: there exists `N₀ : ℕ` such
that for every `n ≥ N₀`:
1. `singleTuranNumber generalizedTriangle n = balancedTripartiteCount n`, and
2. every `F_5`-free 3-uniform hypergraph `H` on `Fin n` with `#H.edges = balancedTripartiteCount n`
   is isomorphic to `balancedTripartite3 n`. -/
theorem exists_isIso_balancedTripartite3_of_not_embeds_generalizedTriangle :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      singleTuranNumber generalizedTriangle n = balancedTripartiteCount n ∧
      ∀ H : UniformHypergraph 3 (Fin n),
        ¬ generalizedTriangle.Embeds H →
        #H.edges = balancedTripartiteCount n →
        H.IsIso (balancedTripartite3 n) := by
  obtain ⟨N_deg, ζ, hζ_pos, hdeg_stab⟩ :=
    isTripartite3_of_not_embeds_generalizedTriangle_minDegree_ge.{0}
  let ζ' : ℝ := min ζ (1 / 18)
  have hζ'_pos : 0 < ζ' := lt_min hζ_pos (by norm_num)
  have hζ'_le_ζ : ζ' ≤ ζ := min_le_left _ _
  have hζ'_le_num : ζ' ≤ 1 / 18 := min_le_right _ _
  let C₁ : ℕ := ⌈300 / ζ'⌉₊ + 1
  let N₀ : ℕ := max (max (2 * N_deg + 10) 1000)
    (max (⌈2000 / ζ'⌉₊ + 1) (⌈(4 * (C₁ : ℝ) ^ 2 + 10) / ζ'⌉₊ + 1))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_Ndeg : 2 * N_deg + 10 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_1000 : 1000 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_2000_nat : ⌈2000 / ζ'⌉₊ ≤ n :=
    (Nat.le_succ _).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hn_2000 : 2000 / ζ' ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_2000_nat)
  have hn_C1_nat : ⌈(4 * (C₁ : ℝ) ^ 2 + 10) / ζ'⌉₊ ≤ n :=
    (Nat.le_succ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hn_C1 : (4 * (C₁ : ℝ) ^ 2 + 10) / ζ' ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hn_C1_nat)
  have hn_real : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1000
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_real]
  have hkey : ∀ H : UniformHypergraph 3 (Fin n), ¬ generalizedTriangle.Embeds H →
      balancedTripartiteCount n ≤ #H.edges → H.IsTripartite3 := fun H hfree hge ↦ by
    obtain ⟨T, hTsub, hTdeg, hTsum⟩ := exists_subset_peeled_degree_ge H (2 / 9 - ζ') univ
    rw [induce_univ, card_univ, Fintype.card_fin] at hTsum
    set k : ℕ := #T
    have hkn : k ≤ n := (card_le_card hTsub).trans_eq (by simp)
    rw [← mul_sum, sum_Ico_choose_two k n hkn] at hTsum
    have hHT_le : (#(H.induce T).edges : ℝ) ≤
        (2 / 9 : ℝ) * (k.choose 3 : ℝ) + 25 * (k : ℝ) ^ 2 := by
      rw [← card_edges_subHypergraph]
      simpa [Fintype.card_coe, k] using
        card_edges_le_two_ninths_choose_three_add_of_not_embeds_generalizedTriangle
          (subHypergraph H T) (not_embeds_subHypergraph hfree T)
    have hbal_lo : ((n : ℝ) ^ 3 - 3 * (n : ℝ) - 2) / 27 ≤ (#H.edges : ℝ) :=
      (balancedTripartiteCount_real_bounds n).1.trans (Nat.cast_le.mpr hge)
    have hn_ch3_lo : (n : ℝ) ^ 3 / 6 - (n : ℝ) ^ 2 / 2 ≤ (n.choose 3 : ℝ) := by
      rw [cast_choose_three_exact]; nlinarith only [hn_real, sq_nonneg (n : ℝ)]
    have hn_ch3_hi : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
      rw [cast_choose_three_exact]; nlinarith only [hn_real, sq_nonneg (n : ℝ)]
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiff_bound : ζ' * ((n.choose 3 : ℝ) - (k.choose 3 : ℝ)) ≤ 26 * (n : ℝ) ^ 2 := by
      have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hk_le_n, hk_nonneg, hn_real]
      nlinarith only [hbal_lo, hTsum, hHT_le, hn_ch3_hi, hk2, hn_real, sq_nonneg (n : ℝ)]
    have hk_half : (n : ℝ) / 2 ≤ (k : ℝ) := by
      by_contra hlt; push Not at hlt
      have hk_ch3 : (k.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 48 := by
        by_cases hk2 : (k : ℝ) < 2
        · have hk_lt2 : k < 2 := by exact_mod_cast hk2
          rw [Nat.choose_eq_zero_of_lt (by omega : k < 3), Nat.cast_zero]
          exact div_nonneg (pow_nonneg hn_pos.le 3) (by norm_num)
        · rw [cast_choose_three_exact]
          have h1 : 0 ≤ (k : ℝ) - 1 := by linarith only [hk2]
          have h2 : 0 ≤ (k : ℝ) - 2 := by linarith only [hk2]
          have hp1 : ((k : ℝ) - 1) * ((k : ℝ) - 2) ≤ ((n : ℝ) / 2) * ((n : ℝ) / 2) :=
            mul_le_mul (by linarith only [hlt]) (by linarith only [hlt]) h2
              (by linarith only [hn_pos])
          have hp2 : (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) - 2)) ≤
              ((n : ℝ) / 2) * (((n : ℝ) / 2) * ((n : ℝ) / 2)) :=
            mul_le_mul hlt.le hp1 (mul_nonneg h1 h2) (by linarith only [hn_pos])
          linarith only [hp2]
      have hgap : (n : ℝ) ^ 3 / 8 ≤ (n.choose 3 : ℝ) - (k.choose 3 : ℝ) := by
        nlinarith only [hn_ch3_lo, hk_ch3, hn_real, sq_nonneg (n : ℝ)]
      have h1 : ζ' * ((n : ℝ) ^ 3 / 8) ≤ 26 * (n : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left hgap hζ'_pos.le).trans hdiff_bound
      have h2 : 2000 ≤ (n : ℝ) * ζ' := (div_le_iff₀ hζ'_pos).mp hn_2000
      nlinarith only [h1, h2, sq_pos_of_pos hn_pos]
    have hk_Ndeg : N_deg ≤ Fintype.card ↥T := by
      rw [Fintype.card_coe]
      have hk_nat : n / 2 ≤ k := by
        exact_mod_cast ((Nat.cast_div_le (m := n) (n := 2)).trans hk_half :
          ((n / 2 : ℕ) : ℝ) ≤ (k : ℝ))
      omega
    have : Nonempty ↥T := by
      rw [← Fintype.card_pos_iff, Fintype.card_coe]
      exact Nat.pos_of_ne_zero fun h0 ↦ by simp [k, h0] at hk_half; linarith only [hk_half, hn_pos]
    set s : ℕ := n - k
    have hs_eq : (k : ℝ) + (s : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    have hch_diff_lo : (s : ℝ) * ((n : ℝ) ^ 2 / 10) ≤ (n.choose 3 : ℝ) - (k.choose 3 : ℝ) := by
      rw [← sum_Ico_choose_two k n hkn]
      calc (s : ℝ) * ((n : ℝ) ^ 2 / 10)
          = ∑ _j ∈ Ico k n, (n : ℝ) ^ 2 / 10 := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Ico k n, (j.choose 2 : ℝ) := sum_le_sum fun j hj ↦ by
            have hj_ge : (n : ℝ) / 2 ≤ (j : ℝ) :=
              hk_half.trans (by exact_mod_cast (mem_Ico.mp hj).1)
            rw [cast_choose_two_exact]
            nlinarith only [hj_ge, hn_real]
    have hs_le_C1 : (s : ℝ) ≤ (C₁ : ℝ) := by
      have h1 : ζ' * ((s : ℝ) * ((n : ℝ) ^ 2 / 10)) ≤ 26 * (n : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_left hch_diff_lo hζ'_pos.le).trans hdiff_bound
      have h3 : (s : ℝ) ≤ 300 / ζ' :=
        (le_div_iff₀ hζ'_pos).mpr (by nlinarith only [h1, sq_pos_of_pos hn_pos])
      have h4 : 300 / ζ' ≤ (C₁ : ℝ) := by
        dsimp [C₁]; push_cast; linarith only [Nat.le_ceil (300 / ζ')]
      exact h3.trans h4
    have hsub_min : (2 / 9 - ζ) * (((Fintype.card ↥T - 1).choose 2 : ℕ) : ℝ) ≤
        ((subHypergraph H T).minDegree : ℝ) := by
      obtain ⟨w₀, _, hw₀⟩ := mem_image.mp
        (min'_mem (univ.image (subHypergraph H T).degree) (univ_nonempty.image _))
      rw [minDegree_def, ← hw₀, degree_subHypergraph, Fintype.card_coe]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hζ'_le_ζ]) (Nat.cast_nonneg _)).trans
        (hTdeg w₀.1 w₀.2)
    have hT_tri : (subHypergraph H T).IsTripartite3 :=
      hdeg_stab hk_Ndeg (subHypergraph H T) (not_embeds_subHypergraph hfree T) hsub_min
    have hHT_cube : (#(H.induce T).edges : ℝ) ≤ (k : ℝ) ^ 3 / 27 := by
      rw [← card_edges_subHypergraph]
      have h1 := card_edges_le_balancedTripartiteCount_of_isTripartite3 hT_tri
      rw [Fintype.card_coe] at h1
      exact (Nat.cast_le.mpr h1).trans (balancedTripartiteCount_real_bounds k).2
    have hpeel_hi : (2 / 9 - ζ') * ((n.choose 3 : ℝ) - (k.choose 3 : ℝ)) ≤
        (s : ℝ) * (1 / 9 - ζ' / 2) * (n : ℝ) ^ 2 := by
      rw [← sum_Ico_choose_two k n hkn, mul_sum]
      have h29_pos : 0 ≤ 2 / 9 - ζ' := by linarith only [hζ'_le_num]
      calc ∑ j ∈ Ico k n, (2 / 9 - ζ') * (j.choose 2 : ℝ)
          ≤ ∑ _j ∈ Ico k n, (1 / 9 - ζ' / 2) * (n : ℝ) ^ 2 := sum_le_sum fun j hj ↦ by
            have hj_le : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_Ico.mp hj).2.le
            have hj_0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
            have hch_j : (j.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
              rw [cast_choose_two_exact]; nlinarith only [hj_le, hj_0, hn_real]
            exact (mul_le_mul_of_nonneg_left hch_j h29_pos).trans_eq (by ring)
        _ = (s : ℝ) * (1 / 9 - ζ' / 2) * (n : ℝ) ^ 2 := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    have hs_zero : s = 0 := by
      by_contra hs_ne
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hs_ne)
      have hk_cube : (k : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 - 3 * (s : ℝ) * (n : ℝ) ^ 2 +
          3 * (s : ℝ) ^ 2 * (n : ℝ) := by
        have hk_sub : (k : ℝ) = (n : ℝ) - (s : ℝ) := by linarith only [hs_eq]
        have hs3_0 : 0 ≤ (s : ℝ) ^ 3 := pow_nonneg hs_nonneg 3
        have hid : ((n : ℝ) - (s : ℝ)) ^ 3 + (s : ℝ) ^ 3 =
            (n : ℝ) ^ 3 - 3 * (s : ℝ) * (n : ℝ) ^ 2 + 3 * (s : ℝ) ^ 2 * (n : ℝ) := by ring
        rw [hk_sub]; linarith only [hid, hs3_0]
      have hineq : (s : ℝ) * (ζ' / 2) * (n : ℝ) ^ 2 ≤
          (s : ℝ) ^ 2 * (n : ℝ) / 9 + (3 * (n : ℝ) + 2) / 27 := by
        linarith only [hbal_lo, hTsum, hHT_cube, hk_cube, hpeel_hi]
      have hs2 : (s : ℝ) ^ 2 ≤ (C₁ : ℝ) * (s : ℝ) := by nlinarith only [hs_le_C1, hs_nonneg]
      have hC1_bound : 4 * (C₁ : ℝ) ^ 2 + 10 ≤ (n : ℝ) * ζ' := (div_le_iff₀ hζ'_pos).mp hn_C1
      have hC1_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) := by exact_mod_cast (Nat.succ_pos _)
      have hs_le_C12 : (s : ℝ) ^ 2 ≤ (C₁ : ℝ) ^ 2 * (s : ℝ) := by
        nlinarith only [hs2, hC1_ge1, hs_nonneg]
      have hmul_s : (s : ℝ) * (4 * (C₁ : ℝ) ^ 2 + 10) * (n : ℝ) ≤
          (s : ℝ) * ((n : ℝ) * ζ') * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1_bound hs_nonneg) hn_pos.le
      nlinarith only [hineq, hs_le_C12, hmul_s, hs_ge1, hn_real]
    have hT_univ : T = univ := eq_of_subset_of_card_le hTsub (by simp; omega)
    obtain ⟨Q₁, Q₂, Q₃, dQ12, dQ13, dQ23, huQ, hQcr⟩ := push_subHypergraph_tripartition hT_tri
    rw [hT_univ] at huQ; rw [hT_univ, induce_univ] at hQcr
    exact isTripartite3_iff.mpr ⟨Q₁, Q₂, Q₃, isTripartition_iff.mpr ⟨dQ12, dQ13, dQ23, huQ⟩, hQcr⟩
  refine ⟨le_antisymm ?_ ?_, fun H hfree hcard ↦
    isIso_balancedTripartite3_of_isTripartite3_card_edges_eq (hkey H hfree hcard.symm.le) hcard⟩
  · have hemp_free : ¬ generalizedTriangle.Embeds (empty 3 (Fin n)) := fun hemb ↦ by
      rcases (embeds_generalizedTriangle_iff _).mp hemb with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _⟩
      simp at h1
    obtain ⟨H, hHfree, hHcard⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hemp_free
    have hge : balancedTripartiteCount n ≤ #H.edges := by
      rw [hHcard, ← card_edges_balancedTripartite3 n]
      exact card_edges_le_singleTuranNumber (not_embeds_generalizedTriangle_balancedTripartite3 n)
    simpa [hHcard] using card_edges_le_balancedTripartiteCount_of_isTripartite3 (hkey H hHfree hge)
  · rw [← card_edges_balancedTripartite3 n]
    exact card_edges_le_singleTuranNumber (not_embeds_generalizedTriangle_balancedTripartite3 n)

end TauCeti.UniformHypergraph
